import Spec.Sbpf

/-! compiler_regression.so: the build the theorems about `compiler_regression` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def compiler_regression : Prog where
  code := #[
    0x00000000000016bf, 0x0000000000006179, 0x0000000100d301a5, 0x00000000000062bf, 
    0x0000000800000207, 0x0000000000086371, 0x000000ff00030315, 0x00000000000063bf, 
    0x0000001000000307, 0x0000000000050005, 0x0000000000586379, 0x0000286700000307, 
    0xfffffff800000357, 0x000000000000320f, 0x00000000000023bf, 0xffffffff00000107, 
    0x00000000000c0115, 0x0000000000003271, 0x000000ff00030215, 0x00000000000032bf, 
    0x0000000800000207, 0x0000000000040005, 0x0000000000503279, 0x0000286700000207, 
    0xfffffff800000257, 0x000000000000320f, 0xffffffff00000107, 0x00000000000023bf, 
    0x00000000fff30005, 0x0000000000003179, 0x00000000000a6271, 0x0000000000b30215, 
    0x00000000000032bf, 0x0000000800000207, 0x000000000000120f, 0x0000000000306479, 
    0x0000000000002779, 0x00000001000008b7, 0x000000000001741d, 0x00000000000008b7, 
    0x000000000011745d, 0x0000000000386479, 0x0000000000082779, 0x000000000002741d, 
    0x00000000000008b7, 0x00000000000c0005, 0x0000000000406479, 0x0000000000102779, 
    0x000000000002741d, 0x00000000000008b7, 0x0000000000070005, 0x0000000000486479, 
    0x0000000000182279, 0x00000001000000b7, 0x000000000001241d, 0x00000000000000b7, 
    0x00000000000002bf, 0x00000000000028bf, 0x0000000000950815, 0x0000000000586279, 
    0x000000e000960255, 0x0000002a008f0155, 0x0000000000083161, 0x00000000000c3261, 
    0x0000000000103461, 0x0000000000143761, 0x0000000000183861, 0x00000000001c3961, 
    0x000000000000210c, 0x00000000000011bc, 0x000000000060167b, 0x000000000000741c, 
    0x00000000000044bc, 0x000000000068467b, 0x000000000000982c, 0x00000000000088bc, 
    0x000000000070867b, 0x0000000000203171, 0x0000000000213271, 0x000000000000120f, 
    0x000000000000120f, 0x000000000078267b, 0x000000000080067a, 0x000000000088067a, 
    0x000000000090067a, 0x000000000098067a, 0x0000000000a0067a, 0xffffffff00a8067a, 
    0xffffffff00b0067a, 0xffffffff00b8067a, 0xffffffff00c0067a, 0xabababab00c80662, 
    0xabababab00cc0662, 0xabababab00d00662, 0xabababab00d40662, 0xabababab00d80662, 
    0x0000000000223179, 0x00000000002a3279, 0x0000000100020135, 0x00000000000001b7, 
    0x0000000000010005, 0xffffffff00000107, 0x0000000000030215, 0x000003e8000003b7, 
    0x000000000000233f, 0x0000000000010005, 0x00000000000003b7, 0x000000000080167b, 
    0x0000000000030215, 0x000003e8000001b7, 0x000000000000219f, 0x0000000000010005, 
    0x000003e8000001b7, 0x00000000000013af, 0x000000000088367b, 0xffffffff000005b4, 
    0x000000000000525f, 0x0000000000030215, 0x000003e8000001b7, 0x000000000000213c, 
    0x0000000000010005, 0x00000000000001b7, 0x0000000000040215, 0x000003e8000000b7, 
    0x000000000000209c, 0x00000000000002bf, 0x0000000000010005, 0x000003e8000002b7, 
    0x00000000000021ac, 0x000000000090167b, 0x000000060098067a, 0x000000000000a7bf, 
    0xffffffe000000707, 0x000000000000a8bf, 0xffffffc000000807, 0x000000000000a9bf, 
    0xffffffb800000907, 0xffffffffffe00a7a, 0xffffffffffe80a7a, 0xfffffffffff00a7a, 
    0xfffffffffff80a7a, 0xffffffffffc00a7a, 0xffffffffffc80a7a, 0xffffffffffd00a7a, 
    0xffffffffffd80a7a, 0x00000000000071bf, 0x00000000000082bf, 0x00000020000003b7, 
    0x00000000000094bf, 0x5fdcde3100000085, 0x00000000ffb8a061, 0x00000000ff600a7b, 
    0x00000005ffff0a72, 0x00000008ffdf0a72, 0x00000000000071bf, 0x00000000000082bf, 
    0x00000020000003b7, 0x00000000000094bf, 0x5fdcde3100000085, 0x00000000ffb8a161, 
    0x00000000ff60a579, 0x0000000000e0567b, 0x0000000000e8167b, 0x000000000000a1bf, 
    0xffffff9000000107, 0xd56b5fe900000085, 0x00000000000001bf, 0x0000000000220155, 
    0x00000000ff90a179, 0x0000000000f0167b, 0x00000000ff98a179, 0x0000000000f8167b, 
    0x00000000ffa0a179, 0x000000000100167b, 0x00000000ffa8a179, 0x000000000108167b, 
    0x00000000ffb0a179, 0x000000000110167b, 0x000000000000a1bf, 0xffffff7000000107, 
    0x000000000000a2bf, 0xffffff6800000207, 0x00000061ff680a72, 0x00000062ff690a72, 
    0x000000000000a3bf, 0xffffff6c00000307, 0x00000063ff6c0a72, 0x00000000ff702a7b, 
    0x00000002ff780a7a, 0x00000000ff803a7b, 0x00000001ff880a7a, 0x00000000000063bf, 
    0x0000011800000307, 0x00000002000002b7, 0x11f49d8600000085, 0x00000000000001bf, 
    0x0000000000030115, 0x0000000000000018, 0x0000000200000000, 0x0000000000000095, 
    0x00000000000000b7, 0x0000000000000095, 0x0000000000000018, 0x0000001100000000, 
    0x0000000000000095, 0x0000000000000018, 0x0000000300000000, 0x0000000000000095, 
    0x0000000000000018, 0x0000001200000000, 0x0000000000000095, 0x0000000000000018, 
    0x0000000400000000, 0x0000000000000095, 0x0000000000000018, 0x0000000b00000000, 
    0x0000000000000095]
  ro := ⟨#[]⟩
  entry := 0

@[simp] theorem compiler_regression_entry : compiler_regression.entry = 0 := rfl

/-- The decoded instructions. -/
def compiler_regressionIs : Array Insn := #[
    .alu true 0xb0 6 (.reg 1),
    .load 8 1 6 0x0,
    .jmp true 0xa0 1 (.imm 0x1) 214,
    .alu true 0xb0 2 (.reg 6),
    .alu true 0x0 2 (.imm 0x8),
    .load 1 3 6 0x8,
    .jmp true 0x10 3 (.imm 0xff) 10,
    .alu true 0xb0 3 (.reg 6),
    .alu true 0x0 3 (.imm 0x10),
    .ja 15,
    .load 8 3 6 0x58,
    .alu true 0x0 3 (.imm 0x2867),
    .alu true 0x50 3 (.imm 0xfffffffffffffff8),
    .alu true 0x0 2 (.reg 3),
    .alu true 0xb0 3 (.reg 2),
    .alu true 0x0 1 (.imm 0xffffffffffffffff),
    .jmp true 0x10 1 (.imm 0x0) 29,
    .load 1 2 3 0x0,
    .jmp true 0x10 2 (.imm 0xff) 22,
    .alu true 0xb0 2 (.reg 3),
    .alu true 0x0 2 (.imm 0x8),
    .ja 26,
    .load 8 2 3 0x50,
    .alu true 0x0 2 (.imm 0x2867),
    .alu true 0x50 2 (.imm 0xfffffffffffffff8),
    .alu true 0x0 2 (.reg 3),
    .alu true 0x0 1 (.imm 0xffffffffffffffff),
    .alu true 0xb0 3 (.reg 2),
    .ja 16,
    .load 8 1 3 0x0,
    .load 1 2 6 0xa,
    .jmp true 0x10 2 (.imm 0x0) 211,
    .alu true 0xb0 2 (.reg 3),
    .alu true 0x0 2 (.imm 0x8),
    .alu true 0x0 2 (.reg 1),
    .load 8 4 6 0x30,
    .load 8 7 2 0x0,
    .alu true 0xb0 8 (.imm 0x1),
    .jmp true 0x10 4 (.reg 7) 40,
    .alu true 0xb0 8 (.imm 0x0),
    .jmp true 0x50 4 (.reg 7) 58,
    .load 8 4 6 0x38,
    .load 8 7 2 0x8,
    .jmp true 0x10 4 (.reg 7) 46,
    .alu true 0xb0 8 (.imm 0x0),
    .ja 58,
    .load 8 4 6 0x40,
    .load 8 7 2 0x10,
    .jmp true 0x10 4 (.reg 7) 51,
    .alu true 0xb0 8 (.imm 0x0),
    .ja 58,
    .load 8 4 6 0x48,
    .load 8 2 2 0x18,
    .alu true 0xb0 0 (.imm 0x1),
    .jmp true 0x10 4 (.reg 2) 56,
    .alu true 0xb0 0 (.imm 0x0),
    .alu true 0xb0 2 (.reg 0),
    .alu true 0xb0 8 (.reg 2),
    .jmp true 0x10 8 (.imm 0x0) 208,
    .load 8 2 6 0x58,
    .jmp true 0x50 2 (.imm 0xe0) 211,
    .jmp true 0x50 1 (.imm 0x2a) 205,
    .load 4 1 3 0x8,
    .load 4 2 3 0xc,
    .load 4 4 3 0x10,
    .load 4 7 3 0x14,
    .load 4 8 3 0x18,
    .load 4 9 3 0x1c,
    .alu false 0x0 1 (.reg 2),
    .alu false 0xb0 1 (.reg 1),
    .store 8 6 (.reg 1) 0x60,
    .alu false 0x10 4 (.reg 7),
    .alu false 0xb0 4 (.reg 4),
    .store 8 6 (.reg 4) 0x68,
    .alu false 0x20 8 (.reg 9),
    .alu false 0xb0 8 (.reg 8),
    .store 8 6 (.reg 8) 0x70,
    .load 1 1 3 0x20,
    .load 1 2 3 0x21,
    .alu true 0x0 2 (.reg 1),
    .alu true 0x0 2 (.reg 1),
    .store 8 6 (.reg 2) 0x78,
    .store 8 6 (.imm 0x0) 0x80,
    .store 8 6 (.imm 0x0) 0x88,
    .store 8 6 (.imm 0x0) 0x90,
    .store 8 6 (.imm 0x0) 0x98,
    .store 8 6 (.imm 0x0) 0xa0,
    .store 8 6 (.imm 0xffffffffffffffff) 0xa8,
    .store 8 6 (.imm 0xffffffffffffffff) 0xb0,
    .store 8 6 (.imm 0xffffffffffffffff) 0xb8,
    .store 8 6 (.imm 0xffffffffffffffff) 0xc0,
    .store 4 6 (.imm 0xffffffffabababab) 0xc8,
    .store 4 6 (.imm 0xffffffffabababab) 0xcc,
    .store 4 6 (.imm 0xffffffffabababab) 0xd0,
    .store 4 6 (.imm 0xffffffffabababab) 0xd4,
    .store 4 6 (.imm 0xffffffffabababab) 0xd8,
    .load 8 1 3 0x22,
    .load 8 2 3 0x2a,
    .jmp true 0x30 1 (.imm 0x1) 101,
    .alu true 0xb0 1 (.imm 0x0),
    .ja 102,
    .alu true 0x0 1 (.imm 0xffffffffffffffff),
    .jmp true 0x10 2 (.imm 0x0) 106,
    .alu true 0xb0 3 (.imm 0x3e8),
    .alu true 0x30 3 (.reg 2),
    .ja 107,
    .alu true 0xb0 3 (.imm 0x0),
    .store 8 6 (.reg 1) 0x80,
    .jmp true 0x10 2 (.imm 0x0) 112,
    .alu true 0xb0 1 (.imm 0x3e8),
    .alu true 0x90 1 (.reg 2),
    .ja 113,
    .alu true 0xb0 1 (.imm 0x3e8),
    .alu true 0xa0 3 (.reg 1),
    .store 8 6 (.reg 3) 0x88,
    .alu false 0xb0 5 (.imm 0xffffffffffffffff),
    .alu true 0x50 2 (.reg 5),
    .jmp true 0x10 2 (.imm 0x0) 121,
    .alu true 0xb0 1 (.imm 0x3e8),
    .alu false 0x30 1 (.reg 2),
    .ja 122,
    .alu true 0xb0 1 (.imm 0x0),
    .jmp true 0x10 2 (.imm 0x0) 127,
    .alu true 0xb0 0 (.imm 0x3e8),
    .alu false 0x90 0 (.reg 2),
    .alu true 0xb0 2 (.reg 0),
    .ja 128,
    .alu true 0xb0 2 (.imm 0x3e8),
    .alu false 0xa0 1 (.reg 2),
    .store 8 6 (.reg 1) 0x90,
    .store 8 6 (.imm 0x6) 0x98,
    .alu true 0xb0 7 (.reg 10),
    .alu true 0x0 7 (.imm 0xffffffffffffffe0),
    .alu true 0xb0 8 (.reg 10),
    .alu true 0x0 8 (.imm 0xffffffffffffffc0),
    .alu true 0xb0 9 (.reg 10),
    .alu true 0x0 9 (.imm 0xffffffffffffffb8),
    .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffe0,
    .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffe8,
    .store 8 10 (.imm 0xffffffffffffffff) 0xfffffffffffffff0,
    .store 8 10 (.imm 0xffffffffffffffff) 0xfffffffffffffff8,
    .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffc0,
    .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffc8,
    .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffd0,
    .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffd8,
    .alu true 0xb0 1 (.reg 7),
    .alu true 0xb0 2 (.reg 8),
    .alu true 0xb0 3 (.imm 0x20),
    .alu true 0xb0 4 (.reg 9),
    .syscall 0x5fdcde31,
    .load 4 0 10 0xffffffffffffffb8,
    .store 8 10 (.reg 0) 0xffffffffffffff60,
    .store 1 10 (.imm 0x5) 0xffffffffffffffff,
    .store 1 10 (.imm 0x8) 0xffffffffffffffdf,
    .alu true 0xb0 1 (.reg 7),
    .alu true 0xb0 2 (.reg 8),
    .alu true 0xb0 3 (.imm 0x20),
    .alu true 0xb0 4 (.reg 9),
    .syscall 0x5fdcde31,
    .load 4 1 10 0xffffffffffffffb8,
    .load 8 5 10 0xffffffffffffff60,
    .store 8 6 (.reg 5) 0xe0,
    .store 8 6 (.reg 1) 0xe8,
    .alu true 0xb0 1 (.reg 10),
    .alu true 0x0 1 (.imm 0xffffffffffffff90),
    .syscall 0xd56b5fe9,
    .alu true 0xb0 1 (.reg 0),
    .jmp true 0x50 1 (.imm 0x0) 202,
    .load 8 1 10 0xffffffffffffff90,
    .store 8 6 (.reg 1) 0xf0,
    .load 8 1 10 0xffffffffffffff98,
    .store 8 6 (.reg 1) 0xf8,
    .load 8 1 10 0xffffffffffffffa0,
    .store 8 6 (.reg 1) 0x100,
    .load 8 1 10 0xffffffffffffffa8,
    .store 8 6 (.reg 1) 0x108,
    .load 8 1 10 0xffffffffffffffb0,
    .store 8 6 (.reg 1) 0x110,
    .alu true 0xb0 1 (.reg 10),
    .alu true 0x0 1 (.imm 0xffffffffffffff70),
    .alu true 0xb0 2 (.reg 10),
    .alu true 0x0 2 (.imm 0xffffffffffffff68),
    .store 1 10 (.imm 0x61) 0xffffffffffffff68,
    .store 1 10 (.imm 0x62) 0xffffffffffffff69,
    .alu true 0xb0 3 (.reg 10),
    .alu true 0x0 3 (.imm 0xffffffffffffff6c),
    .store 1 10 (.imm 0x63) 0xffffffffffffff6c,
    .store 8 10 (.reg 2) 0xffffffffffffff70,
    .store 8 10 (.imm 0x2) 0xffffffffffffff78,
    .store 8 10 (.reg 3) 0xffffffffffffff80,
    .store 8 10 (.imm 0x1) 0xffffffffffffff88,
    .alu true 0xb0 3 (.reg 6),
    .alu true 0x0 3 (.imm 0x118),
    .alu true 0xb0 2 (.imm 0x2),
    .syscall 0x11f49d86,
    .alu true 0xb0 1 (.reg 0),
    .jmp true 0x10 1 (.imm 0x0) 200,
    .lddw 0 0x200000000,
    .bad,
    .exit,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .lddw 0 0x1100000000,
    .bad,
    .exit,
    .lddw 0 0x300000000,
    .bad,
    .exit,
    .lddw 0 0x1200000000,
    .bad,
    .exit,
    .lddw 0 0x400000000,
    .bad,
    .exit,
    .lddw 0 0xb00000000,
    .bad,
    .exit]

/-- The words decode to them (checked by evaluation). -/
theorem compiler_regression_insns : compiler_regression.insns = compiler_regressionIs := by decide +kernel

/-! Each instruction, for `simp` to find by its index. -/
@[simp high] theorem compiler_regressionIs_0 : compiler_regressionIs.getD 0 .bad = .alu true 0xb0 6 (.reg 1) := by decide +kernel
@[simp high] theorem compiler_regressionIs_1 : compiler_regressionIs.getD 1 .bad = .load 8 1 6 0x0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_2 : compiler_regressionIs.getD 2 .bad = .jmp true 0xa0 1 (.imm 0x1) 214 := by decide +kernel
@[simp high] theorem compiler_regressionIs_3 : compiler_regressionIs.getD 3 .bad = .alu true 0xb0 2 (.reg 6) := by decide +kernel
@[simp high] theorem compiler_regressionIs_4 : compiler_regressionIs.getD 4 .bad = .alu true 0x0 2 (.imm 0x8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_5 : compiler_regressionIs.getD 5 .bad = .load 1 3 6 0x8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_6 : compiler_regressionIs.getD 6 .bad = .jmp true 0x10 3 (.imm 0xff) 10 := by decide +kernel
@[simp high] theorem compiler_regressionIs_7 : compiler_regressionIs.getD 7 .bad = .alu true 0xb0 3 (.reg 6) := by decide +kernel
@[simp high] theorem compiler_regressionIs_8 : compiler_regressionIs.getD 8 .bad = .alu true 0x0 3 (.imm 0x10) := by decide +kernel
@[simp high] theorem compiler_regressionIs_9 : compiler_regressionIs.getD 9 .bad = .ja 15 := by decide +kernel
@[simp high] theorem compiler_regressionIs_10 : compiler_regressionIs.getD 10 .bad = .load 8 3 6 0x58 := by decide +kernel
@[simp high] theorem compiler_regressionIs_11 : compiler_regressionIs.getD 11 .bad = .alu true 0x0 3 (.imm 0x2867) := by decide +kernel
@[simp high] theorem compiler_regressionIs_12 : compiler_regressionIs.getD 12 .bad = .alu true 0x50 3 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_13 : compiler_regressionIs.getD 13 .bad = .alu true 0x0 2 (.reg 3) := by decide +kernel
@[simp high] theorem compiler_regressionIs_14 : compiler_regressionIs.getD 14 .bad = .alu true 0xb0 3 (.reg 2) := by decide +kernel
@[simp high] theorem compiler_regressionIs_15 : compiler_regressionIs.getD 15 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem compiler_regressionIs_16 : compiler_regressionIs.getD 16 .bad = .jmp true 0x10 1 (.imm 0x0) 29 := by decide +kernel
@[simp high] theorem compiler_regressionIs_17 : compiler_regressionIs.getD 17 .bad = .load 1 2 3 0x0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_18 : compiler_regressionIs.getD 18 .bad = .jmp true 0x10 2 (.imm 0xff) 22 := by decide +kernel
@[simp high] theorem compiler_regressionIs_19 : compiler_regressionIs.getD 19 .bad = .alu true 0xb0 2 (.reg 3) := by decide +kernel
@[simp high] theorem compiler_regressionIs_20 : compiler_regressionIs.getD 20 .bad = .alu true 0x0 2 (.imm 0x8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_21 : compiler_regressionIs.getD 21 .bad = .ja 26 := by decide +kernel
@[simp high] theorem compiler_regressionIs_22 : compiler_regressionIs.getD 22 .bad = .load 8 2 3 0x50 := by decide +kernel
@[simp high] theorem compiler_regressionIs_23 : compiler_regressionIs.getD 23 .bad = .alu true 0x0 2 (.imm 0x2867) := by decide +kernel
@[simp high] theorem compiler_regressionIs_24 : compiler_regressionIs.getD 24 .bad = .alu true 0x50 2 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_25 : compiler_regressionIs.getD 25 .bad = .alu true 0x0 2 (.reg 3) := by decide +kernel
@[simp high] theorem compiler_regressionIs_26 : compiler_regressionIs.getD 26 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem compiler_regressionIs_27 : compiler_regressionIs.getD 27 .bad = .alu true 0xb0 3 (.reg 2) := by decide +kernel
@[simp high] theorem compiler_regressionIs_28 : compiler_regressionIs.getD 28 .bad = .ja 16 := by decide +kernel
@[simp high] theorem compiler_regressionIs_29 : compiler_regressionIs.getD 29 .bad = .load 8 1 3 0x0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_30 : compiler_regressionIs.getD 30 .bad = .load 1 2 6 0xa := by decide +kernel
@[simp high] theorem compiler_regressionIs_31 : compiler_regressionIs.getD 31 .bad = .jmp true 0x10 2 (.imm 0x0) 211 := by decide +kernel
@[simp high] theorem compiler_regressionIs_32 : compiler_regressionIs.getD 32 .bad = .alu true 0xb0 2 (.reg 3) := by decide +kernel
@[simp high] theorem compiler_regressionIs_33 : compiler_regressionIs.getD 33 .bad = .alu true 0x0 2 (.imm 0x8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_34 : compiler_regressionIs.getD 34 .bad = .alu true 0x0 2 (.reg 1) := by decide +kernel
@[simp high] theorem compiler_regressionIs_35 : compiler_regressionIs.getD 35 .bad = .load 8 4 6 0x30 := by decide +kernel
@[simp high] theorem compiler_regressionIs_36 : compiler_regressionIs.getD 36 .bad = .load 8 7 2 0x0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_37 : compiler_regressionIs.getD 37 .bad = .alu true 0xb0 8 (.imm 0x1) := by decide +kernel
@[simp high] theorem compiler_regressionIs_38 : compiler_regressionIs.getD 38 .bad = .jmp true 0x10 4 (.reg 7) 40 := by decide +kernel
@[simp high] theorem compiler_regressionIs_39 : compiler_regressionIs.getD 39 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_40 : compiler_regressionIs.getD 40 .bad = .jmp true 0x50 4 (.reg 7) 58 := by decide +kernel
@[simp high] theorem compiler_regressionIs_41 : compiler_regressionIs.getD 41 .bad = .load 8 4 6 0x38 := by decide +kernel
@[simp high] theorem compiler_regressionIs_42 : compiler_regressionIs.getD 42 .bad = .load 8 7 2 0x8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_43 : compiler_regressionIs.getD 43 .bad = .jmp true 0x10 4 (.reg 7) 46 := by decide +kernel
@[simp high] theorem compiler_regressionIs_44 : compiler_regressionIs.getD 44 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_45 : compiler_regressionIs.getD 45 .bad = .ja 58 := by decide +kernel
@[simp high] theorem compiler_regressionIs_46 : compiler_regressionIs.getD 46 .bad = .load 8 4 6 0x40 := by decide +kernel
@[simp high] theorem compiler_regressionIs_47 : compiler_regressionIs.getD 47 .bad = .load 8 7 2 0x10 := by decide +kernel
@[simp high] theorem compiler_regressionIs_48 : compiler_regressionIs.getD 48 .bad = .jmp true 0x10 4 (.reg 7) 51 := by decide +kernel
@[simp high] theorem compiler_regressionIs_49 : compiler_regressionIs.getD 49 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_50 : compiler_regressionIs.getD 50 .bad = .ja 58 := by decide +kernel
@[simp high] theorem compiler_regressionIs_51 : compiler_regressionIs.getD 51 .bad = .load 8 4 6 0x48 := by decide +kernel
@[simp high] theorem compiler_regressionIs_52 : compiler_regressionIs.getD 52 .bad = .load 8 2 2 0x18 := by decide +kernel
@[simp high] theorem compiler_regressionIs_53 : compiler_regressionIs.getD 53 .bad = .alu true 0xb0 0 (.imm 0x1) := by decide +kernel
@[simp high] theorem compiler_regressionIs_54 : compiler_regressionIs.getD 54 .bad = .jmp true 0x10 4 (.reg 2) 56 := by decide +kernel
@[simp high] theorem compiler_regressionIs_55 : compiler_regressionIs.getD 55 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_56 : compiler_regressionIs.getD 56 .bad = .alu true 0xb0 2 (.reg 0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_57 : compiler_regressionIs.getD 57 .bad = .alu true 0xb0 8 (.reg 2) := by decide +kernel
@[simp high] theorem compiler_regressionIs_58 : compiler_regressionIs.getD 58 .bad = .jmp true 0x10 8 (.imm 0x0) 208 := by decide +kernel
@[simp high] theorem compiler_regressionIs_59 : compiler_regressionIs.getD 59 .bad = .load 8 2 6 0x58 := by decide +kernel
@[simp high] theorem compiler_regressionIs_60 : compiler_regressionIs.getD 60 .bad = .jmp true 0x50 2 (.imm 0xe0) 211 := by decide +kernel
@[simp high] theorem compiler_regressionIs_61 : compiler_regressionIs.getD 61 .bad = .jmp true 0x50 1 (.imm 0x2a) 205 := by decide +kernel
@[simp high] theorem compiler_regressionIs_62 : compiler_regressionIs.getD 62 .bad = .load 4 1 3 0x8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_63 : compiler_regressionIs.getD 63 .bad = .load 4 2 3 0xc := by decide +kernel
@[simp high] theorem compiler_regressionIs_64 : compiler_regressionIs.getD 64 .bad = .load 4 4 3 0x10 := by decide +kernel
@[simp high] theorem compiler_regressionIs_65 : compiler_regressionIs.getD 65 .bad = .load 4 7 3 0x14 := by decide +kernel
@[simp high] theorem compiler_regressionIs_66 : compiler_regressionIs.getD 66 .bad = .load 4 8 3 0x18 := by decide +kernel
@[simp high] theorem compiler_regressionIs_67 : compiler_regressionIs.getD 67 .bad = .load 4 9 3 0x1c := by decide +kernel
@[simp high] theorem compiler_regressionIs_68 : compiler_regressionIs.getD 68 .bad = .alu false 0x0 1 (.reg 2) := by decide +kernel
@[simp high] theorem compiler_regressionIs_69 : compiler_regressionIs.getD 69 .bad = .alu false 0xb0 1 (.reg 1) := by decide +kernel
@[simp high] theorem compiler_regressionIs_70 : compiler_regressionIs.getD 70 .bad = .store 8 6 (.reg 1) 0x60 := by decide +kernel
@[simp high] theorem compiler_regressionIs_71 : compiler_regressionIs.getD 71 .bad = .alu false 0x10 4 (.reg 7) := by decide +kernel
@[simp high] theorem compiler_regressionIs_72 : compiler_regressionIs.getD 72 .bad = .alu false 0xb0 4 (.reg 4) := by decide +kernel
@[simp high] theorem compiler_regressionIs_73 : compiler_regressionIs.getD 73 .bad = .store 8 6 (.reg 4) 0x68 := by decide +kernel
@[simp high] theorem compiler_regressionIs_74 : compiler_regressionIs.getD 74 .bad = .alu false 0x20 8 (.reg 9) := by decide +kernel
@[simp high] theorem compiler_regressionIs_75 : compiler_regressionIs.getD 75 .bad = .alu false 0xb0 8 (.reg 8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_76 : compiler_regressionIs.getD 76 .bad = .store 8 6 (.reg 8) 0x70 := by decide +kernel
@[simp high] theorem compiler_regressionIs_77 : compiler_regressionIs.getD 77 .bad = .load 1 1 3 0x20 := by decide +kernel
@[simp high] theorem compiler_regressionIs_78 : compiler_regressionIs.getD 78 .bad = .load 1 2 3 0x21 := by decide +kernel
@[simp high] theorem compiler_regressionIs_79 : compiler_regressionIs.getD 79 .bad = .alu true 0x0 2 (.reg 1) := by decide +kernel
@[simp high] theorem compiler_regressionIs_80 : compiler_regressionIs.getD 80 .bad = .alu true 0x0 2 (.reg 1) := by decide +kernel
@[simp high] theorem compiler_regressionIs_81 : compiler_regressionIs.getD 81 .bad = .store 8 6 (.reg 2) 0x78 := by decide +kernel
@[simp high] theorem compiler_regressionIs_82 : compiler_regressionIs.getD 82 .bad = .store 8 6 (.imm 0x0) 0x80 := by decide +kernel
@[simp high] theorem compiler_regressionIs_83 : compiler_regressionIs.getD 83 .bad = .store 8 6 (.imm 0x0) 0x88 := by decide +kernel
@[simp high] theorem compiler_regressionIs_84 : compiler_regressionIs.getD 84 .bad = .store 8 6 (.imm 0x0) 0x90 := by decide +kernel
@[simp high] theorem compiler_regressionIs_85 : compiler_regressionIs.getD 85 .bad = .store 8 6 (.imm 0x0) 0x98 := by decide +kernel
@[simp high] theorem compiler_regressionIs_86 : compiler_regressionIs.getD 86 .bad = .store 8 6 (.imm 0x0) 0xa0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_87 : compiler_regressionIs.getD 87 .bad = .store 8 6 (.imm 0xffffffffffffffff) 0xa8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_88 : compiler_regressionIs.getD 88 .bad = .store 8 6 (.imm 0xffffffffffffffff) 0xb0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_89 : compiler_regressionIs.getD 89 .bad = .store 8 6 (.imm 0xffffffffffffffff) 0xb8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_90 : compiler_regressionIs.getD 90 .bad = .store 8 6 (.imm 0xffffffffffffffff) 0xc0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_91 : compiler_regressionIs.getD 91 .bad = .store 4 6 (.imm 0xffffffffabababab) 0xc8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_92 : compiler_regressionIs.getD 92 .bad = .store 4 6 (.imm 0xffffffffabababab) 0xcc := by decide +kernel
@[simp high] theorem compiler_regressionIs_93 : compiler_regressionIs.getD 93 .bad = .store 4 6 (.imm 0xffffffffabababab) 0xd0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_94 : compiler_regressionIs.getD 94 .bad = .store 4 6 (.imm 0xffffffffabababab) 0xd4 := by decide +kernel
@[simp high] theorem compiler_regressionIs_95 : compiler_regressionIs.getD 95 .bad = .store 4 6 (.imm 0xffffffffabababab) 0xd8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_96 : compiler_regressionIs.getD 96 .bad = .load 8 1 3 0x22 := by decide +kernel
@[simp high] theorem compiler_regressionIs_97 : compiler_regressionIs.getD 97 .bad = .load 8 2 3 0x2a := by decide +kernel
@[simp high] theorem compiler_regressionIs_98 : compiler_regressionIs.getD 98 .bad = .jmp true 0x30 1 (.imm 0x1) 101 := by decide +kernel
@[simp high] theorem compiler_regressionIs_99 : compiler_regressionIs.getD 99 .bad = .alu true 0xb0 1 (.imm 0x0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_100 : compiler_regressionIs.getD 100 .bad = .ja 102 := by decide +kernel
@[simp high] theorem compiler_regressionIs_101 : compiler_regressionIs.getD 101 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem compiler_regressionIs_102 : compiler_regressionIs.getD 102 .bad = .jmp true 0x10 2 (.imm 0x0) 106 := by decide +kernel
@[simp high] theorem compiler_regressionIs_103 : compiler_regressionIs.getD 103 .bad = .alu true 0xb0 3 (.imm 0x3e8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_104 : compiler_regressionIs.getD 104 .bad = .alu true 0x30 3 (.reg 2) := by decide +kernel
@[simp high] theorem compiler_regressionIs_105 : compiler_regressionIs.getD 105 .bad = .ja 107 := by decide +kernel
@[simp high] theorem compiler_regressionIs_106 : compiler_regressionIs.getD 106 .bad = .alu true 0xb0 3 (.imm 0x0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_107 : compiler_regressionIs.getD 107 .bad = .store 8 6 (.reg 1) 0x80 := by decide +kernel
@[simp high] theorem compiler_regressionIs_108 : compiler_regressionIs.getD 108 .bad = .jmp true 0x10 2 (.imm 0x0) 112 := by decide +kernel
@[simp high] theorem compiler_regressionIs_109 : compiler_regressionIs.getD 109 .bad = .alu true 0xb0 1 (.imm 0x3e8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_110 : compiler_regressionIs.getD 110 .bad = .alu true 0x90 1 (.reg 2) := by decide +kernel
@[simp high] theorem compiler_regressionIs_111 : compiler_regressionIs.getD 111 .bad = .ja 113 := by decide +kernel
@[simp high] theorem compiler_regressionIs_112 : compiler_regressionIs.getD 112 .bad = .alu true 0xb0 1 (.imm 0x3e8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_113 : compiler_regressionIs.getD 113 .bad = .alu true 0xa0 3 (.reg 1) := by decide +kernel
@[simp high] theorem compiler_regressionIs_114 : compiler_regressionIs.getD 114 .bad = .store 8 6 (.reg 3) 0x88 := by decide +kernel
@[simp high] theorem compiler_regressionIs_115 : compiler_regressionIs.getD 115 .bad = .alu false 0xb0 5 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem compiler_regressionIs_116 : compiler_regressionIs.getD 116 .bad = .alu true 0x50 2 (.reg 5) := by decide +kernel
@[simp high] theorem compiler_regressionIs_117 : compiler_regressionIs.getD 117 .bad = .jmp true 0x10 2 (.imm 0x0) 121 := by decide +kernel
@[simp high] theorem compiler_regressionIs_118 : compiler_regressionIs.getD 118 .bad = .alu true 0xb0 1 (.imm 0x3e8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_119 : compiler_regressionIs.getD 119 .bad = .alu false 0x30 1 (.reg 2) := by decide +kernel
@[simp high] theorem compiler_regressionIs_120 : compiler_regressionIs.getD 120 .bad = .ja 122 := by decide +kernel
@[simp high] theorem compiler_regressionIs_121 : compiler_regressionIs.getD 121 .bad = .alu true 0xb0 1 (.imm 0x0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_122 : compiler_regressionIs.getD 122 .bad = .jmp true 0x10 2 (.imm 0x0) 127 := by decide +kernel
@[simp high] theorem compiler_regressionIs_123 : compiler_regressionIs.getD 123 .bad = .alu true 0xb0 0 (.imm 0x3e8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_124 : compiler_regressionIs.getD 124 .bad = .alu false 0x90 0 (.reg 2) := by decide +kernel
@[simp high] theorem compiler_regressionIs_125 : compiler_regressionIs.getD 125 .bad = .alu true 0xb0 2 (.reg 0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_126 : compiler_regressionIs.getD 126 .bad = .ja 128 := by decide +kernel
@[simp high] theorem compiler_regressionIs_127 : compiler_regressionIs.getD 127 .bad = .alu true 0xb0 2 (.imm 0x3e8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_128 : compiler_regressionIs.getD 128 .bad = .alu false 0xa0 1 (.reg 2) := by decide +kernel
@[simp high] theorem compiler_regressionIs_129 : compiler_regressionIs.getD 129 .bad = .store 8 6 (.reg 1) 0x90 := by decide +kernel
@[simp high] theorem compiler_regressionIs_130 : compiler_regressionIs.getD 130 .bad = .store 8 6 (.imm 0x6) 0x98 := by decide +kernel
@[simp high] theorem compiler_regressionIs_131 : compiler_regressionIs.getD 131 .bad = .alu true 0xb0 7 (.reg 10) := by decide +kernel
@[simp high] theorem compiler_regressionIs_132 : compiler_regressionIs.getD 132 .bad = .alu true 0x0 7 (.imm 0xffffffffffffffe0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_133 : compiler_regressionIs.getD 133 .bad = .alu true 0xb0 8 (.reg 10) := by decide +kernel
@[simp high] theorem compiler_regressionIs_134 : compiler_regressionIs.getD 134 .bad = .alu true 0x0 8 (.imm 0xffffffffffffffc0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_135 : compiler_regressionIs.getD 135 .bad = .alu true 0xb0 9 (.reg 10) := by decide +kernel
@[simp high] theorem compiler_regressionIs_136 : compiler_regressionIs.getD 136 .bad = .alu true 0x0 9 (.imm 0xffffffffffffffb8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_137 : compiler_regressionIs.getD 137 .bad = .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_138 : compiler_regressionIs.getD 138 .bad = .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_139 : compiler_regressionIs.getD 139 .bad = .store 8 10 (.imm 0xffffffffffffffff) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_140 : compiler_regressionIs.getD 140 .bad = .store 8 10 (.imm 0xffffffffffffffff) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_141 : compiler_regressionIs.getD 141 .bad = .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffc0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_142 : compiler_regressionIs.getD 142 .bad = .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_143 : compiler_regressionIs.getD 143 .bad = .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_144 : compiler_regressionIs.getD 144 .bad = .store 8 10 (.imm 0xffffffffffffffff) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_145 : compiler_regressionIs.getD 145 .bad = .alu true 0xb0 1 (.reg 7) := by decide +kernel
@[simp high] theorem compiler_regressionIs_146 : compiler_regressionIs.getD 146 .bad = .alu true 0xb0 2 (.reg 8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_147 : compiler_regressionIs.getD 147 .bad = .alu true 0xb0 3 (.imm 0x20) := by decide +kernel
@[simp high] theorem compiler_regressionIs_148 : compiler_regressionIs.getD 148 .bad = .alu true 0xb0 4 (.reg 9) := by decide +kernel
@[simp high] theorem compiler_regressionIs_149 : compiler_regressionIs.getD 149 .bad = .syscall 0x5fdcde31 := by decide +kernel
@[simp high] theorem compiler_regressionIs_150 : compiler_regressionIs.getD 150 .bad = .load 4 0 10 0xffffffffffffffb8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_151 : compiler_regressionIs.getD 151 .bad = .store 8 10 (.reg 0) 0xffffffffffffff60 := by decide +kernel
@[simp high] theorem compiler_regressionIs_152 : compiler_regressionIs.getD 152 .bad = .store 1 10 (.imm 0x5) 0xffffffffffffffff := by decide +kernel
@[simp high] theorem compiler_regressionIs_153 : compiler_regressionIs.getD 153 .bad = .store 1 10 (.imm 0x8) 0xffffffffffffffdf := by decide +kernel
@[simp high] theorem compiler_regressionIs_154 : compiler_regressionIs.getD 154 .bad = .alu true 0xb0 1 (.reg 7) := by decide +kernel
@[simp high] theorem compiler_regressionIs_155 : compiler_regressionIs.getD 155 .bad = .alu true 0xb0 2 (.reg 8) := by decide +kernel
@[simp high] theorem compiler_regressionIs_156 : compiler_regressionIs.getD 156 .bad = .alu true 0xb0 3 (.imm 0x20) := by decide +kernel
@[simp high] theorem compiler_regressionIs_157 : compiler_regressionIs.getD 157 .bad = .alu true 0xb0 4 (.reg 9) := by decide +kernel
@[simp high] theorem compiler_regressionIs_158 : compiler_regressionIs.getD 158 .bad = .syscall 0x5fdcde31 := by decide +kernel
@[simp high] theorem compiler_regressionIs_159 : compiler_regressionIs.getD 159 .bad = .load 4 1 10 0xffffffffffffffb8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_160 : compiler_regressionIs.getD 160 .bad = .load 8 5 10 0xffffffffffffff60 := by decide +kernel
@[simp high] theorem compiler_regressionIs_161 : compiler_regressionIs.getD 161 .bad = .store 8 6 (.reg 5) 0xe0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_162 : compiler_regressionIs.getD 162 .bad = .store 8 6 (.reg 1) 0xe8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_163 : compiler_regressionIs.getD 163 .bad = .alu true 0xb0 1 (.reg 10) := by decide +kernel
@[simp high] theorem compiler_regressionIs_164 : compiler_regressionIs.getD 164 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff90) := by decide +kernel
@[simp high] theorem compiler_regressionIs_165 : compiler_regressionIs.getD 165 .bad = .syscall 0xd56b5fe9 := by decide +kernel
@[simp high] theorem compiler_regressionIs_166 : compiler_regressionIs.getD 166 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_167 : compiler_regressionIs.getD 167 .bad = .jmp true 0x50 1 (.imm 0x0) 202 := by decide +kernel
@[simp high] theorem compiler_regressionIs_168 : compiler_regressionIs.getD 168 .bad = .load 8 1 10 0xffffffffffffff90 := by decide +kernel
@[simp high] theorem compiler_regressionIs_169 : compiler_regressionIs.getD 169 .bad = .store 8 6 (.reg 1) 0xf0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_170 : compiler_regressionIs.getD 170 .bad = .load 8 1 10 0xffffffffffffff98 := by decide +kernel
@[simp high] theorem compiler_regressionIs_171 : compiler_regressionIs.getD 171 .bad = .store 8 6 (.reg 1) 0xf8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_172 : compiler_regressionIs.getD 172 .bad = .load 8 1 10 0xffffffffffffffa0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_173 : compiler_regressionIs.getD 173 .bad = .store 8 6 (.reg 1) 0x100 := by decide +kernel
@[simp high] theorem compiler_regressionIs_174 : compiler_regressionIs.getD 174 .bad = .load 8 1 10 0xffffffffffffffa8 := by decide +kernel
@[simp high] theorem compiler_regressionIs_175 : compiler_regressionIs.getD 175 .bad = .store 8 6 (.reg 1) 0x108 := by decide +kernel
@[simp high] theorem compiler_regressionIs_176 : compiler_regressionIs.getD 176 .bad = .load 8 1 10 0xffffffffffffffb0 := by decide +kernel
@[simp high] theorem compiler_regressionIs_177 : compiler_regressionIs.getD 177 .bad = .store 8 6 (.reg 1) 0x110 := by decide +kernel
@[simp high] theorem compiler_regressionIs_178 : compiler_regressionIs.getD 178 .bad = .alu true 0xb0 1 (.reg 10) := by decide +kernel
@[simp high] theorem compiler_regressionIs_179 : compiler_regressionIs.getD 179 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff70) := by decide +kernel
@[simp high] theorem compiler_regressionIs_180 : compiler_regressionIs.getD 180 .bad = .alu true 0xb0 2 (.reg 10) := by decide +kernel
@[simp high] theorem compiler_regressionIs_181 : compiler_regressionIs.getD 181 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff68) := by decide +kernel
@[simp high] theorem compiler_regressionIs_182 : compiler_regressionIs.getD 182 .bad = .store 1 10 (.imm 0x61) 0xffffffffffffff68 := by decide +kernel
@[simp high] theorem compiler_regressionIs_183 : compiler_regressionIs.getD 183 .bad = .store 1 10 (.imm 0x62) 0xffffffffffffff69 := by decide +kernel
@[simp high] theorem compiler_regressionIs_184 : compiler_regressionIs.getD 184 .bad = .alu true 0xb0 3 (.reg 10) := by decide +kernel
@[simp high] theorem compiler_regressionIs_185 : compiler_regressionIs.getD 185 .bad = .alu true 0x0 3 (.imm 0xffffffffffffff6c) := by decide +kernel
@[simp high] theorem compiler_regressionIs_186 : compiler_regressionIs.getD 186 .bad = .store 1 10 (.imm 0x63) 0xffffffffffffff6c := by decide +kernel
@[simp high] theorem compiler_regressionIs_187 : compiler_regressionIs.getD 187 .bad = .store 8 10 (.reg 2) 0xffffffffffffff70 := by decide +kernel
@[simp high] theorem compiler_regressionIs_188 : compiler_regressionIs.getD 188 .bad = .store 8 10 (.imm 0x2) 0xffffffffffffff78 := by decide +kernel
@[simp high] theorem compiler_regressionIs_189 : compiler_regressionIs.getD 189 .bad = .store 8 10 (.reg 3) 0xffffffffffffff80 := by decide +kernel
@[simp high] theorem compiler_regressionIs_190 : compiler_regressionIs.getD 190 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffff88 := by decide +kernel
@[simp high] theorem compiler_regressionIs_191 : compiler_regressionIs.getD 191 .bad = .alu true 0xb0 3 (.reg 6) := by decide +kernel
@[simp high] theorem compiler_regressionIs_192 : compiler_regressionIs.getD 192 .bad = .alu true 0x0 3 (.imm 0x118) := by decide +kernel
@[simp high] theorem compiler_regressionIs_193 : compiler_regressionIs.getD 193 .bad = .alu true 0xb0 2 (.imm 0x2) := by decide +kernel
@[simp high] theorem compiler_regressionIs_194 : compiler_regressionIs.getD 194 .bad = .syscall 0x11f49d86 := by decide +kernel
@[simp high] theorem compiler_regressionIs_195 : compiler_regressionIs.getD 195 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_196 : compiler_regressionIs.getD 196 .bad = .jmp true 0x10 1 (.imm 0x0) 200 := by decide +kernel
@[simp high] theorem compiler_regressionIs_197 : compiler_regressionIs.getD 197 .bad = .lddw 0 0x200000000 := by decide +kernel
@[simp high] theorem compiler_regressionIs_198 : compiler_regressionIs.getD 198 .bad = .bad := by decide +kernel
@[simp high] theorem compiler_regressionIs_199 : compiler_regressionIs.getD 199 .bad = .exit := by decide +kernel
@[simp high] theorem compiler_regressionIs_200 : compiler_regressionIs.getD 200 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem compiler_regressionIs_201 : compiler_regressionIs.getD 201 .bad = .exit := by decide +kernel
@[simp high] theorem compiler_regressionIs_202 : compiler_regressionIs.getD 202 .bad = .lddw 0 0x1100000000 := by decide +kernel
@[simp high] theorem compiler_regressionIs_203 : compiler_regressionIs.getD 203 .bad = .bad := by decide +kernel
@[simp high] theorem compiler_regressionIs_204 : compiler_regressionIs.getD 204 .bad = .exit := by decide +kernel
@[simp high] theorem compiler_regressionIs_205 : compiler_regressionIs.getD 205 .bad = .lddw 0 0x300000000 := by decide +kernel
@[simp high] theorem compiler_regressionIs_206 : compiler_regressionIs.getD 206 .bad = .bad := by decide +kernel
@[simp high] theorem compiler_regressionIs_207 : compiler_regressionIs.getD 207 .bad = .exit := by decide +kernel
@[simp high] theorem compiler_regressionIs_208 : compiler_regressionIs.getD 208 .bad = .lddw 0 0x1200000000 := by decide +kernel
@[simp high] theorem compiler_regressionIs_209 : compiler_regressionIs.getD 209 .bad = .bad := by decide +kernel
@[simp high] theorem compiler_regressionIs_210 : compiler_regressionIs.getD 210 .bad = .exit := by decide +kernel
@[simp high] theorem compiler_regressionIs_211 : compiler_regressionIs.getD 211 .bad = .lddw 0 0x400000000 := by decide +kernel
@[simp high] theorem compiler_regressionIs_212 : compiler_regressionIs.getD 212 .bad = .bad := by decide +kernel
@[simp high] theorem compiler_regressionIs_213 : compiler_regressionIs.getD 213 .bad = .exit := by decide +kernel
@[simp high] theorem compiler_regressionIs_214 : compiler_regressionIs.getD 214 .bad = .lddw 0 0xb00000000 := by decide +kernel
@[simp high] theorem compiler_regressionIs_215 : compiler_regressionIs.getD 215 .bad = .bad := by decide +kernel
@[simp high] theorem compiler_regressionIs_216 : compiler_regressionIs.getD 216 .bad = .exit := by decide +kernel

end Spec.Built
