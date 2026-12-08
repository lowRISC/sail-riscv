/*=======================================================================================*/
/*  This Sail RISC-V architecture model, comprising all files and                        */
/*  directories except where otherwise noted is subject the BSD                          */
/*  two-clause license in the LICENSE file.                                              */
/*                                                                                       */
/*  SPDX-License-Identifier: BSD-2-Clause                                                */
/*=======================================================================================*/

/* ********************************************************************* */
/* This file specifies the compressed instructions in the 'C' extension. */

/* These instructions are only legal if misa[C] is true.  Instead of
 * checking this in every execute clause, we currently do the check in one place
 * in the fetch-execute logic.
 */

val decompress : ast -> option(ast)
scattered function decompress

/* ****************************************************************** */
union clause ast = C_NOP : unit

mapping clause encdec_compressed = C_NOP()
  <-> 0b000 @ 0b0 @ 0b00000 @ 0b00000 @ 0b01

function clause decompress C_NOP() = None()

mapping clause assembly = C_NOP() <-> "c.nop"

/* ****************************************************************** */

union clause ast = C_ADDI4SPN : (cregidx, bits(8))

mapping clause encdec_compressed = C_ADDI4SPN(rd, nz96 @ nz54 @ nz3 @ nz2)
      if nz96 @ nz54 @ nz3 @ nz2 != 0b00000000
  <-> 0b000 @ nz54 : bits(2) @ nz96 : bits(4) @ nz2 : bits(1) @ nz3 : bits(1) @ rd : cregidx @ 0b00
      if nz96 @ nz54 @ nz3 @ nz2 != 0b00000000

function clause decompress C_ADDI4SPN(rdc, nzimm) = {
  let imm : bits(12) = (0b00 @ nzimm @ 0b00);
  let rd = creg2reg_idx(rdc);
  Some(ITYPE(imm, sp, rd, RISCV_ADDI))
}

mapping clause assembly = C_ADDI4SPN(rdc, nzimm)
      if nzimm != 0b00000000
  <-> "c.addi4spn" ^ spc() ^ creg_name(rdc) ^ sep() ^ hex_bits_10(nzimm @ 0b00)
      if nzimm != 0b00000000

/* ****************************************************************** */
union clause ast = C_LW : (bits(5), cregidx, cregidx)

mapping clause encdec_compressed = C_LW(ui6 @ ui53 @ ui2, rs1, rd)
  <-> 0b010 @ ui53 : bits(3) @ rs1 : cregidx @ ui2 : bits(1) @ ui6 : bits(1) @ rd : cregidx @ 0b00

function clause decompress C_LW(uimm, rsc, rdc) = {
  let imm : bits(12) = zero_extend(uimm @ 0b00);
  let rd = creg2reg_idx(rdc);
  let rs = creg2reg_idx(rsc);
  Some(LOAD(imm, rs, rd, false, WORD, false, false))
}

mapping clause assembly = C_LW(uimm, rsc, rdc)
  <-> "c.lw" ^ spc() ^ creg_name(rdc) ^ sep() ^ creg_name(rsc) ^ sep() ^ hex_bits_7(uimm @ 0b00)

/* ****************************************************************** */
union clause ast = C_SW : (bits(5), cregidx, cregidx)

mapping clause encdec_compressed = C_SW(ui6 @ ui53 @ ui2, rs1, rs2)
  <-> 0b110 @ ui53 : bits(3) @ rs1 : cregidx @ ui2 : bits(1) @ ui6 : bits(1) @ rs2 : cregidx @ 0b00

function clause decompress C_SW(uimm, rsc1, rsc2) = {
  let imm : bits(12) = zero_extend(uimm @ 0b00);
  let rs1 = creg2reg_idx(rsc1);
  let rs2 = creg2reg_idx(rsc2);
  Some(STORE(imm, rs2, rs1, WORD, false, false))
}

mapping clause assembly = C_SW(uimm, rsc1, rsc2)
  <-> "c.sw" ^ spc() ^ creg_name(rsc1) ^ sep() ^ creg_name(rsc2) ^ sep() ^ hex_bits_7(uimm @ 0b00)

/* ****************************************************************** */
/* Compressed HINTs
 *
 * CHERIoT-Ibex decodes the HINT encodings below as a NOP
 * (https://github.com/microsoft/cheriot-ibex/pull/105). The register that
 * the encoding names is neither read nor written: it keeps its value and its
 * tag, and it is not checked against the RV32E register range. The register
 * fields are therefore matched as plain bits instead of through encdec_r.
 *
 * Each HINT clause is placed ahead of the instruction whose encoding space
 * it is carved out of (C_ADDI, C_SLLI, C_MV, C_ADD), which would otherwise
 * match it.
 */

/* c.addi rd, 0 with rd != x0 (rd == x0 is c.nop) */
union clause ast = C_ADDI_HINT : bits(5)

mapping clause encdec_compressed = C_ADDI_HINT(rsd)
      if rsd != 0b00000
  <-> 0b000 @ 0b0 @ rsd : bits(5) @ 0b00000 @ 0b01
      if rsd != 0b00000

function clause decompress C_ADDI_HINT(_) = None()

mapping clause assembly = C_ADDI_HINT(rsd)
      if rsd != 0b00000
  <-> "c.addi.hint." ^ hex_bits_5(rsd)
      if rsd != 0b00000

/* ****************************************************************** */
union clause ast = C_ADDI : (bits(6), regidx)

mapping clause encdec_compressed = C_ADDI(nzi5 @ nzi40, rsd)
  <-> 0b000 @ nzi5 : bits(1) @ encdec_r(rsd) @ nzi40 : bits(5) @ 0b01

function clause decompress C_ADDI(nzi, rsd) = {
  let imm : bits(12) = sign_extend(nzi);
  let dst : regidx = if nzi == 0b000000 then zreg else rsd;
  Some(ITYPE(imm, rsd, dst, RISCV_ADDI))
}

mapping clause assembly = C_ADDI(nzi, rsd)
  <-> "c.addi" ^ spc() ^ reg_name(rsd) ^ sep() ^ hex_bits_signed_6(nzi)

/* ****************************************************************** */
union clause ast = C_JAL : (bits(11))

mapping clause encdec_compressed = C_JAL(i11 @ i10 @ i98 @ i7 @ i6 @ i5 @ i4 @ i31)
  <-> 0b001 @ i11 : bits(1) @ i4 : bits(1) @ i98 : bits(2) @ i10 : bits(1) @ i6 : bits(1) @ i7 : bits(1) @ i31 : bits(3) @ i5 : bits(1) @ 0b01

function clause decompress C_JAL(imm) = Some(RISCV_JAL(sign_extend(imm @ 0b0), ra))

mapping clause assembly = C_JAL(imm)
  <-> "c.jal" ^ spc() ^ hex_bits_signed_12(imm @ 0b0)

/* ****************************************************************** */
union clause ast = C_LI : (bits(6), regidx)

mapping clause encdec_compressed = C_LI(imm5 @ imm40, rd)
  <-> 0b010 @ imm5 : bits(1) @ encdec_r(rd) @ imm40 : bits(5) @ 0b01

function clause decompress C_LI(imm, rd) = {
  let imm : bits(12) = sign_extend(imm);
  Some(ITYPE(imm, zreg, rd, RISCV_ADDI))
}

mapping clause assembly = C_LI(imm, rd)
  <-> "c.li" ^ spc() ^ reg_name(rd) ^ sep() ^ hex_bits_signed_6(imm)

/* ****************************************************************** */
union clause ast = C_ADDI16SP : (bits(6))

mapping clause encdec_compressed = C_ADDI16SP(nzi9 @ nzi87 @ nzi6 @ nzi5 @ nzi4)
      if nzi9 @ nzi87 @ nzi6 @ nzi5 @ nzi4 != 0b000000
  <-> 0b011 @ nzi9 : bits(1) @ /* x2 */ 0b00010 @ nzi4 : bits(1) @ nzi6 : bits(1) @ nzi87 : bits(2) @ nzi5 : bits(1) @ 0b01
      if nzi9 @ nzi87 @ nzi6 @ nzi5 @ nzi4 != 0b000000

function clause decompress C_ADDI16SP(imm) = {
  let imm : bits(12) = sign_extend(imm @ 0x0);
  Some(ITYPE(imm, sp, sp, RISCV_ADDI))
}

mapping clause assembly = C_ADDI16SP(imm)
      if imm != 0b000000
  <-> "c.addi16sp" ^ spc() ^ hex_bits_signed_6(imm)
      if imm != 0b000000

/* ****************************************************************** */
union clause ast = C_LUI : (bits(6), regidx)

mapping clause encdec_compressed = C_LUI(imm17 @ imm1612, rd)
      if imm17 @ imm1612 != 0b000000
  <-> 0b011 @ imm17 : bits(1) @ encdec_r(rd) @ imm1612 : bits(5) @ 0b01
      if imm17 @ imm1612 != 0b000000

function clause decompress C_LUI(imm, rd) = {
  let res : bits(20) = sign_extend(imm);
  Some(UTYPE(res, rd, RISCV_LUI))
}

mapping clause assembly = C_LUI(imm, rd)
      if rd != zreg & rd != sp & imm != 0b000000
  <-> "c.lui" ^ spc() ^ reg_name(rd) ^ sep() ^ hex_bits_signed_6(imm)
      if rd != zreg & rd != sp & imm != 0b000000

/* ****************************************************************** */
union clause ast = C_SRLI : (bits(6), cregidx)

mapping clause encdec_compressed = C_SRLI(nzui5 @ nzui40, rsd)
      if nzui5 == 0b0
  <-> 0b100 @ nzui5 : bits(1) @ 0b00 @ rsd : cregidx @ nzui40 : bits(5) @ 0b01
      if nzui5 == 0b0

function clause decompress C_SRLI(shamt, rsd) = {
  let rsd = creg2reg_idx(rsd);
  /* A zero shift amount is a HINT, which CHERIoT-Ibex decodes as a NOP */
  if shamt == 0b000000 then None() else Some(SHIFTIOP(shamt, rsd, rsd, RISCV_SRLI))
}

mapping clause assembly = C_SRLI(shamt, rsd)
      if shamt != 0b000000
  <-> "c.srli" ^ spc() ^ creg_name(rsd) ^ sep() ^ hex_bits_6(shamt)
      if shamt != 0b000000

/* ****************************************************************** */
union clause ast = C_SRAI : (bits(6), cregidx)

mapping clause encdec_compressed = C_SRAI(nzui5 @ nzui40, rsd)
      if nzui5 == 0b0
  <-> 0b100 @ nzui5 : bits(1) @ 0b01 @ rsd : cregidx @ nzui40 : bits(5) @ 0b01
      if nzui5 == 0b0

function clause decompress C_SRAI(shamt, rsd) = {
  let rsd = creg2reg_idx(rsd);
  /* A zero shift amount is a HINT, which CHERIoT-Ibex decodes as a NOP */
  if shamt == 0b000000 then None() else Some(SHIFTIOP(shamt, rsd, rsd, RISCV_SRAI))
}

mapping clause assembly = C_SRAI(shamt, rsd)
      if shamt != 0b000000
  <-> "c.srai" ^ spc() ^ creg_name(rsd) ^ sep() ^ hex_bits_6(shamt)
      if shamt != 0b000000

/* ****************************************************************** */
union clause ast = C_ANDI : (bits(6), cregidx)

mapping clause encdec_compressed = C_ANDI(i5 @ i40, rsd)
  <-> 0b100 @ i5 : bits(1) @ 0b10 @ rsd : cregidx @ i40 : bits(5) @ 0b01

function clause decompress C_ANDI(imm, rsd) = {
  let rsd = creg2reg_idx(rsd);
  Some(ITYPE(sign_extend(imm), rsd, rsd, RISCV_ANDI))
}

mapping clause assembly = C_ANDI(imm, rsd)
  <-> "c.andi" ^ spc() ^ creg_name(rsd) ^ sep() ^ hex_bits_signed_6(imm)

/* ****************************************************************** */
union clause ast = C_SUB : (cregidx, cregidx)

mapping clause encdec_compressed = C_SUB(rsd, rs2)
  <-> 0b100 @ 0b0 @ 0b11 @ rsd : cregidx @ 0b00 @ rs2 : cregidx @ 0b01

function clause decompress C_SUB(rsd, rs2) = {
  let rsd = creg2reg_idx(rsd);
  let rs2 = creg2reg_idx(rs2);
  Some(RTYPE(rs2, rsd, rsd, RISCV_SUB))
}

mapping clause assembly = C_SUB(rsd, rs2)
  <-> "c.sub" ^ spc() ^ creg_name(rsd) ^ sep() ^ creg_name(rs2)

/* ****************************************************************** */
union clause ast = C_XOR : (cregidx, cregidx)

mapping clause encdec_compressed = C_XOR(rsd, rs2)
  <-> 0b100 @ 0b0 @ 0b11 @ rsd : cregidx @ 0b01 @ rs2 : cregidx @ 0b01

function clause decompress C_XOR(rsd, rs2) = {
  let rsd = creg2reg_idx(rsd);
  let rs2 = creg2reg_idx(rs2);
  Some(RTYPE(rs2, rsd, rsd, RISCV_XOR))
}

mapping clause assembly = C_XOR(rsd, rs2)
  <-> "c.xor" ^ spc() ^ creg_name(rsd) ^ sep() ^ creg_name(rs2)

/* ****************************************************************** */
union clause ast = C_OR : (cregidx, cregidx)

mapping clause encdec_compressed = C_OR(rsd, rs2)
  <-> 0b100 @ 0b0 @ 0b11 @ rsd : cregidx @ 0b10 @ rs2 : cregidx @ 0b01

function clause decompress C_OR(rsd, rs2) = {
  let rsd = creg2reg_idx(rsd);
  let rs2 = creg2reg_idx(rs2);
  Some(RTYPE(rs2, rsd, rsd, RISCV_OR))
}

mapping clause assembly = C_OR(rsd, rs2)
  <-> "c.or" ^ spc() ^ creg_name(rsd) ^ sep() ^ creg_name(rs2)

/* ****************************************************************** */
union clause ast = C_AND : (cregidx, cregidx)

mapping clause encdec_compressed = C_AND(rsd, rs2)
  <-> 0b100 @ 0b0 @ 0b11 @ rsd : cregidx @ 0b11 @ rs2 : cregidx @ 0b01

function clause decompress C_AND(rsd, rs2) = {
  let rsd = creg2reg_idx(rsd);
  let rs2 = creg2reg_idx(rs2);
  Some(RTYPE(rs2, rsd, rsd, RISCV_AND))
}

mapping clause assembly = C_AND(rsd, rs2)
  <-> "c.and" ^ spc() ^ creg_name(rsd) ^ sep() ^ creg_name(rs2)

/* ****************************************************************** */
union clause ast = C_J : (bits(11))

mapping clause encdec_compressed = C_J(i11 @ i10 @ i98 @ i7 @ i6 @ i5 @ i4 @ i31)
  <-> 0b101 @ i11 : bits(1) @ i4 : bits(1) @ i98 : bits(2) @ i10 : bits(1) @ i6 : bits(1) @ i7 : bits(1) @ i31 : bits(3) @ i5 : bits(1) @ 0b01

function clause decompress C_J(imm) = Some(RISCV_JAL(sign_extend(imm @ 0b0), zreg))

mapping clause assembly = C_J(imm)
  <-> "c.j" ^ spc() ^ hex_bits_signed_11(imm)

/* ****************************************************************** */
union clause ast = C_BEQZ : (bits(8), cregidx)

mapping clause encdec_compressed = C_BEQZ(i8 @ i76 @ i5 @ i43 @ i21, rs)
  <-> 0b110 @ i8 : bits(1) @ i43 : bits(2) @ rs : cregidx @ i76 : bits(2) @ i21 : bits(2) @ i5 : bits(1) @ 0b01

function clause decompress C_BEQZ(imm, rs) = Some(BTYPE(sign_extend(imm @ 0b0), zreg, creg2reg_idx(rs), RISCV_BEQ))

mapping clause assembly = C_BEQZ(imm, rs)
  <-> "c.beqz" ^ spc() ^ creg_name(rs) ^ sep() ^ hex_bits_signed_8(imm)

/* ****************************************************************** */
union clause ast = C_BNEZ : (bits(8), cregidx)

mapping clause encdec_compressed = C_BNEZ(i8 @ i76 @ i5 @ i43 @ i21, rs)
  <-> 0b111 @ i8 : bits(1) @ i43 : bits(2) @ rs : cregidx @ i76 : bits(2) @ i21 : bits(2) @ i5 : bits(1) @ 0b01

function clause decompress C_BNEZ(imm, rs) = Some(BTYPE(sign_extend(imm @ 0b0), zreg, creg2reg_idx(rs), RISCV_BNE))

mapping clause assembly = C_BNEZ(imm, rs)
  <-> "c.bnez" ^ spc() ^ creg_name(rs) ^ sep() ^ hex_bits_signed_8(imm)

/* ****************************************************************** */
/* HINT: c.slli rd, 0 (any rd), see "Compressed HINTs" above */
union clause ast = C_SLLI_HINT : bits(5)

mapping clause encdec_compressed = C_SLLI_HINT(rsd)
  <-> 0b000 @ 0b0 @ rsd : bits(5) @ 0b00000 @ 0b10

function clause decompress C_SLLI_HINT(_) = None()

mapping clause assembly = C_SLLI_HINT(rsd)
  <-> "c.slli.hint." ^ hex_bits_5(rsd)

/* ****************************************************************** */
union clause ast = C_SLLI : (bits(6), regidx)

mapping clause encdec_compressed = C_SLLI(nzui5 @ nzui40, rsd)
      if nzui5 == 0b0
  <-> 0b000 @ nzui5 : bits(1) @ encdec_r(rsd) @ nzui40 : bits(5) @ 0b10
      if nzui5 == 0b0

function clause decompress C_SLLI(shamt, rsd) = Some(SHIFTIOP(shamt, rsd, rsd, RISCV_SLLI))

mapping clause assembly = C_SLLI(shamt, rsd)
      if shamt != 0b000000
  <-> "c.slli" ^ spc() ^ reg_name(rsd) ^ sep() ^ hex_bits_6(shamt)
      if shamt != 0b000000

/* ****************************************************************** */
union clause ast = C_LWSP : (bits(6), regidx)

mapping clause encdec_compressed = C_LWSP(ui76 @ ui5 @ ui42, rd)
      if rd != zreg
  <-> 0b010 @ ui5 : bits(1) @ encdec_r(rd) @ ui42 : bits(3) @ ui76 : bits(2) @ 0b10
      if rd != zreg

function clause decompress C_LWSP(uimm, rd) = {
  let imm : bits(12) = zero_extend(uimm @ 0b00);
  Some(LOAD(imm, sp, rd, false, WORD, false, false))
}

mapping clause assembly = C_LWSP(uimm, rd)
      if rd != zreg
  <-> "c.lwsp" ^ spc() ^ reg_name(rd) ^ sep() ^ hex_bits_6(uimm)
      if rd != zreg

/* ****************************************************************** */
union clause ast = C_SWSP : (bits(6), regidx)

mapping clause encdec_compressed = C_SWSP(ui76 @ ui52, rs2)
  <-> 0b110 @ ui52 : bits(4) @ ui76 : bits(2) @ encdec_r(rs2) @ 0b10

function clause decompress C_SWSP(uimm, rs2) = {
  let imm : bits(12) = zero_extend(uimm @ 0b00);
  Some(STORE(imm, rs2, sp, WORD, false, false))
}

mapping clause assembly = C_SWSP(uimm, rs2)
  <-> "c.swsp" ^ spc() ^ reg_name(rs2) ^ sep() ^ hex_bits_6(uimm)

/* ****************************************************************** */
union clause ast = C_JR : (regidx)

mapping clause encdec_compressed = C_JR(rs1)
      if rs1 != zreg
  <-> 0b100 @ 0b0 @ encdec_r(rs1) @ 0b00000 @ 0b10
      if rs1 != zreg

function clause decompress C_JR(rs1) = Some(RISCV_JALR(zero_extend(0b0), rs1, zreg))

mapping clause assembly = C_JR(rs1)
      if rs1 != zreg
  <-> "c.jr" ^ spc() ^ reg_name(rs1)
      if rs1 != zreg

/* ****************************************************************** */
union clause ast = C_JALR : (regidx)

mapping clause encdec_compressed = C_JALR(rs1)
      if rs1 != zreg
  <-> 0b100 @ 0b1 @ encdec_r(rs1) @ 0b00000 @ 0b10
      if rs1 != zreg

function clause decompress C_JALR(rs1) = Some(RISCV_JALR(zero_extend(0b0), rs1, ra))

mapping clause assembly = C_JALR(rs1)
      if rs1 != zreg
  <-> "c.jalr" ^ spc() ^ reg_name(rs1)
      if rs1 != zreg

/* ****************************************************************** */
/* HINT: c.mv x0, rs2 with rs2 != x0, see "Compressed HINTs" above */
union clause ast = C_MV_HINT : bits(5)

mapping clause encdec_compressed = C_MV_HINT(rs2)
      if rs2 != 0b00000
  <-> 0b100 @ 0b0 @ 0b00000 @ rs2 : bits(5) @ 0b10
      if rs2 != 0b00000

function clause decompress C_MV_HINT(_) = None()

mapping clause assembly = C_MV_HINT(rs2)
      if rs2 != 0b00000
  <-> "c.mv.hint." ^ hex_bits_5(rs2)
      if rs2 != 0b00000

/* ****************************************************************** */
union clause ast = C_MV : (regidx, regidx)

mapping clause encdec_compressed = C_MV(rd, rs2)
      if rs2 != zreg
  <-> 0b100 @ 0b0 @ encdec_r(rd) @ encdec_r(rs2) @ 0b10
      if rs2 != zreg

function clause decompress C_MV(rd, rs2) = Some(RTYPE(rs2, zreg, rd, RISCV_ADD))

mapping clause assembly = C_MV(rd, rs2)
      if rd != zreg & rs2 != zreg
  <-> "c.mv" ^ spc() ^ reg_name(rd) ^ sep() ^ reg_name(rs2)
      if rd != zreg & rs2 != zreg

/* ****************************************************************** */
union clause ast = C_EBREAK : unit

mapping clause encdec_compressed = C_EBREAK()
  <-> 0b100 @ 0b1 @ 0b00000 @ 0b00000 @ 0b10

function clause decompress C_EBREAK() = Some(EBREAK())

mapping clause assembly = C_EBREAK() <-> "c.ebreak"

/* ****************************************************************** */
/* HINT: c.add x0, rs2 with rs2 != x0, see "Compressed HINTs" above */
union clause ast = C_ADD_HINT : bits(5)

mapping clause encdec_compressed = C_ADD_HINT(rs2)
      if rs2 != 0b00000
  <-> 0b100 @ 0b1 @ 0b00000 @ rs2 : bits(5) @ 0b10
      if rs2 != 0b00000

function clause decompress C_ADD_HINT(_) = None()

mapping clause assembly = C_ADD_HINT(rs2)
      if rs2 != 0b00000
  <-> "c.add.hint." ^ hex_bits_5(rs2)
      if rs2 != 0b00000

/* ****************************************************************** */
union clause ast = C_ADD : (regidx, regidx)

mapping clause encdec_compressed = C_ADD(rsd, rs2)
      if rs2 != zreg
  <-> 0b100 @ 0b1 @ encdec_r(rsd) @ encdec_r(rs2) @ 0b10
      if rs2 != zreg

function clause decompress C_ADD(rsd, rs2) = Some(RTYPE(rs2, rsd, rsd, RISCV_ADD))

mapping clause assembly = C_ADD(rsd, rs2)
      if rs2 != zreg
  <-> "c.add" ^ spc() ^ reg_name(rsd) ^ sep() ^ reg_name(rs2)
      if rs2 != zreg
