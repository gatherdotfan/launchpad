import Spec.Sbpf

/-! hashcheck.so: the build the theorems about `hashcheck` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def hashcheck : Prog where
  code := #[
    0x00000000000016bf, 0x0000000000006179, 0x00000001005e01a5, 0x00000000000062bf, 
    0x0000000800000207, 0x0000000000086371, 0x000000ff00030315, 0x00000000000063bf, 
    0x0000001000000307, 0x0000000000050005, 0x0000000000586379, 0x0000286700000307, 
    0xfffffff800000357, 0x000000000000320f, 0x00000000000023bf, 0xffffffff00000107, 
    0x00000000000c0115, 0x0000000000003271, 0x000000ff00030215, 0x00000000000032bf, 
    0x0000000800000207, 0x0000000000040005, 0x0000000000503279, 0x0000286700000207, 
    0xfffffff800000257, 0x000000000000320f, 0xffffffff00000107, 0x00000000000023bf, 
    0x00000000fff30005, 0x0000000000003179, 0x00000000000a6271, 0x00000000003e0215, 
    0x0000000800000307, 0x00000000000032bf, 0x000000000000120f, 0x0000000000306479, 
    0x0000000000002579, 0x00000001000007b7, 0x000000000001541d, 0x00000000000007b7, 
    0x000000000011545d, 0x0000000000386479, 0x0000000000082579, 0x000000000002541d, 
    0x00000000000007b7, 0x00000000000c0005, 0x0000000000406479, 0x0000000000102579, 
    0x000000000002541d, 0x00000000000007b7, 0x0000000000070005, 0x0000000000486479, 
    0x0000000000182279, 0x00000001000000b7, 0x000000000001241d, 0x00000000000000b7, 
    0x00000000000002bf, 0x00000000000027bf, 0x0000000000200715, 0x0000000000586279, 
    0x0000002800210255, 0x000000000000a2bf, 0xfffffff000000207, 0x00000000fff03a7b, 
    0x00000000fff81a7b, 0x00000000000063bf, 0x0000006000000307, 0x00000000000021bf, 
    0x00000001000002b7, 0x11f49d8600000085, 0x00000000000001bf, 0x0000000000100155, 
    0x000000000000a1bf, 0xffffffc800000107, 0xd56b5fe900000085, 0x00000000000001bf, 
    0x0000000000030115, 0x0000000000000018, 0x0000001100000000, 0x0000000000000095, 
    0x00000000ffc8a179, 0x000000000080167b, 0x0000000800000118, 0x0000000000000000, 
    0x00000019000002b7, 0x207559bd00000085, 0x00000000000000b7, 0x0000000000000095, 
    0x0000000000000018, 0x0000000200000000, 0x0000000000000095, 0x0000000000000018, 
    0x0000001200000000, 0x0000000000000095, 0x0000000000000018, 0x0000000400000000, 
    0x0000000000000095, 0x0000000000000018, 0x0000000b00000000, 0x0000000000000095]
  ro := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 108, 101, 97, 110, 45, 115, 118, 109, 58, 32, 115, 104, 97, 50, 53, 54, 43, 99, 108, 111, 99, 107, 32, 111, 107, 0, 0, 0, 0, 0, 0, 0]⟩
  entry := 0

@[simp] theorem hashcheck_entry : hashcheck.entry = 0 := rfl

/-- The decoded instructions. -/
def hashcheckIs : Array Insn := #[
    .alu true 0xb0 6 (.reg 1),
    .load 8 1 6 0x0,
    .jmp true 0xa0 1 (.imm 0x1) 97,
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
    .jmp true 0x10 2 (.imm 0x0) 94,
    .alu true 0x0 3 (.imm 0x8),
    .alu true 0xb0 2 (.reg 3),
    .alu true 0x0 2 (.reg 1),
    .load 8 4 6 0x30,
    .load 8 5 2 0x0,
    .alu true 0xb0 7 (.imm 0x1),
    .jmp true 0x10 4 (.reg 5) 40,
    .alu true 0xb0 7 (.imm 0x0),
    .jmp true 0x50 4 (.reg 5) 58,
    .load 8 4 6 0x38,
    .load 8 5 2 0x8,
    .jmp true 0x10 4 (.reg 5) 46,
    .alu true 0xb0 7 (.imm 0x0),
    .ja 58,
    .load 8 4 6 0x40,
    .load 8 5 2 0x10,
    .jmp true 0x10 4 (.reg 5) 51,
    .alu true 0xb0 7 (.imm 0x0),
    .ja 58,
    .load 8 4 6 0x48,
    .load 8 2 2 0x18,
    .alu true 0xb0 0 (.imm 0x1),
    .jmp true 0x10 4 (.reg 2) 56,
    .alu true 0xb0 0 (.imm 0x0),
    .alu true 0xb0 2 (.reg 0),
    .alu true 0xb0 7 (.reg 2),
    .jmp true 0x10 7 (.imm 0x0) 91,
    .load 8 2 6 0x58,
    .jmp true 0x50 2 (.imm 0x28) 94,
    .alu true 0xb0 2 (.reg 10),
    .alu true 0x0 2 (.imm 0xfffffffffffffff0),
    .store 8 10 (.reg 3) 0xfffffffffffffff0,
    .store 8 10 (.reg 1) 0xfffffffffffffff8,
    .alu true 0xb0 3 (.reg 6),
    .alu true 0x0 3 (.imm 0x60),
    .alu true 0xb0 1 (.reg 2),
    .alu true 0xb0 2 (.imm 0x1),
    .syscall 0x11f49d86,
    .alu true 0xb0 1 (.reg 0),
    .jmp true 0x50 1 (.imm 0x0) 88,
    .alu true 0xb0 1 (.reg 10),
    .alu true 0x0 1 (.imm 0xffffffffffffffc8),
    .syscall 0xd56b5fe9,
    .alu true 0xb0 1 (.reg 0),
    .jmp true 0x10 1 (.imm 0x0) 80,
    .lddw 0 0x1100000000,
    .bad,
    .exit,
    .load 8 1 10 0xffffffffffffffc8,
    .store 8 6 (.reg 1) 0x80,
    .lddw 1 0x8,
    .bad,
    .alu true 0xb0 2 (.imm 0x19),
    .syscall 0x207559bd,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .lddw 0 0x200000000,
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
theorem hashcheck_insns : hashcheck.insns = hashcheckIs := by decide +kernel

/-! Each instruction, for `simp` to find by its index. -/
@[simp high] theorem hashcheckIs_0 : hashcheckIs.getD 0 .bad = .alu true 0xb0 6 (.reg 1) := by decide +kernel
@[simp high] theorem hashcheckIs_1 : hashcheckIs.getD 1 .bad = .load 8 1 6 0x0 := by decide +kernel
@[simp high] theorem hashcheckIs_2 : hashcheckIs.getD 2 .bad = .jmp true 0xa0 1 (.imm 0x1) 97 := by decide +kernel
@[simp high] theorem hashcheckIs_3 : hashcheckIs.getD 3 .bad = .alu true 0xb0 2 (.reg 6) := by decide +kernel
@[simp high] theorem hashcheckIs_4 : hashcheckIs.getD 4 .bad = .alu true 0x0 2 (.imm 0x8) := by decide +kernel
@[simp high] theorem hashcheckIs_5 : hashcheckIs.getD 5 .bad = .load 1 3 6 0x8 := by decide +kernel
@[simp high] theorem hashcheckIs_6 : hashcheckIs.getD 6 .bad = .jmp true 0x10 3 (.imm 0xff) 10 := by decide +kernel
@[simp high] theorem hashcheckIs_7 : hashcheckIs.getD 7 .bad = .alu true 0xb0 3 (.reg 6) := by decide +kernel
@[simp high] theorem hashcheckIs_8 : hashcheckIs.getD 8 .bad = .alu true 0x0 3 (.imm 0x10) := by decide +kernel
@[simp high] theorem hashcheckIs_9 : hashcheckIs.getD 9 .bad = .ja 15 := by decide +kernel
@[simp high] theorem hashcheckIs_10 : hashcheckIs.getD 10 .bad = .load 8 3 6 0x58 := by decide +kernel
@[simp high] theorem hashcheckIs_11 : hashcheckIs.getD 11 .bad = .alu true 0x0 3 (.imm 0x2867) := by decide +kernel
@[simp high] theorem hashcheckIs_12 : hashcheckIs.getD 12 .bad = .alu true 0x50 3 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem hashcheckIs_13 : hashcheckIs.getD 13 .bad = .alu true 0x0 2 (.reg 3) := by decide +kernel
@[simp high] theorem hashcheckIs_14 : hashcheckIs.getD 14 .bad = .alu true 0xb0 3 (.reg 2) := by decide +kernel
@[simp high] theorem hashcheckIs_15 : hashcheckIs.getD 15 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem hashcheckIs_16 : hashcheckIs.getD 16 .bad = .jmp true 0x10 1 (.imm 0x0) 29 := by decide +kernel
@[simp high] theorem hashcheckIs_17 : hashcheckIs.getD 17 .bad = .load 1 2 3 0x0 := by decide +kernel
@[simp high] theorem hashcheckIs_18 : hashcheckIs.getD 18 .bad = .jmp true 0x10 2 (.imm 0xff) 22 := by decide +kernel
@[simp high] theorem hashcheckIs_19 : hashcheckIs.getD 19 .bad = .alu true 0xb0 2 (.reg 3) := by decide +kernel
@[simp high] theorem hashcheckIs_20 : hashcheckIs.getD 20 .bad = .alu true 0x0 2 (.imm 0x8) := by decide +kernel
@[simp high] theorem hashcheckIs_21 : hashcheckIs.getD 21 .bad = .ja 26 := by decide +kernel
@[simp high] theorem hashcheckIs_22 : hashcheckIs.getD 22 .bad = .load 8 2 3 0x50 := by decide +kernel
@[simp high] theorem hashcheckIs_23 : hashcheckIs.getD 23 .bad = .alu true 0x0 2 (.imm 0x2867) := by decide +kernel
@[simp high] theorem hashcheckIs_24 : hashcheckIs.getD 24 .bad = .alu true 0x50 2 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem hashcheckIs_25 : hashcheckIs.getD 25 .bad = .alu true 0x0 2 (.reg 3) := by decide +kernel
@[simp high] theorem hashcheckIs_26 : hashcheckIs.getD 26 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem hashcheckIs_27 : hashcheckIs.getD 27 .bad = .alu true 0xb0 3 (.reg 2) := by decide +kernel
@[simp high] theorem hashcheckIs_28 : hashcheckIs.getD 28 .bad = .ja 16 := by decide +kernel
@[simp high] theorem hashcheckIs_29 : hashcheckIs.getD 29 .bad = .load 8 1 3 0x0 := by decide +kernel
@[simp high] theorem hashcheckIs_30 : hashcheckIs.getD 30 .bad = .load 1 2 6 0xa := by decide +kernel
@[simp high] theorem hashcheckIs_31 : hashcheckIs.getD 31 .bad = .jmp true 0x10 2 (.imm 0x0) 94 := by decide +kernel
@[simp high] theorem hashcheckIs_32 : hashcheckIs.getD 32 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem hashcheckIs_33 : hashcheckIs.getD 33 .bad = .alu true 0xb0 2 (.reg 3) := by decide +kernel
@[simp high] theorem hashcheckIs_34 : hashcheckIs.getD 34 .bad = .alu true 0x0 2 (.reg 1) := by decide +kernel
@[simp high] theorem hashcheckIs_35 : hashcheckIs.getD 35 .bad = .load 8 4 6 0x30 := by decide +kernel
@[simp high] theorem hashcheckIs_36 : hashcheckIs.getD 36 .bad = .load 8 5 2 0x0 := by decide +kernel
@[simp high] theorem hashcheckIs_37 : hashcheckIs.getD 37 .bad = .alu true 0xb0 7 (.imm 0x1) := by decide +kernel
@[simp high] theorem hashcheckIs_38 : hashcheckIs.getD 38 .bad = .jmp true 0x10 4 (.reg 5) 40 := by decide +kernel
@[simp high] theorem hashcheckIs_39 : hashcheckIs.getD 39 .bad = .alu true 0xb0 7 (.imm 0x0) := by decide +kernel
@[simp high] theorem hashcheckIs_40 : hashcheckIs.getD 40 .bad = .jmp true 0x50 4 (.reg 5) 58 := by decide +kernel
@[simp high] theorem hashcheckIs_41 : hashcheckIs.getD 41 .bad = .load 8 4 6 0x38 := by decide +kernel
@[simp high] theorem hashcheckIs_42 : hashcheckIs.getD 42 .bad = .load 8 5 2 0x8 := by decide +kernel
@[simp high] theorem hashcheckIs_43 : hashcheckIs.getD 43 .bad = .jmp true 0x10 4 (.reg 5) 46 := by decide +kernel
@[simp high] theorem hashcheckIs_44 : hashcheckIs.getD 44 .bad = .alu true 0xb0 7 (.imm 0x0) := by decide +kernel
@[simp high] theorem hashcheckIs_45 : hashcheckIs.getD 45 .bad = .ja 58 := by decide +kernel
@[simp high] theorem hashcheckIs_46 : hashcheckIs.getD 46 .bad = .load 8 4 6 0x40 := by decide +kernel
@[simp high] theorem hashcheckIs_47 : hashcheckIs.getD 47 .bad = .load 8 5 2 0x10 := by decide +kernel
@[simp high] theorem hashcheckIs_48 : hashcheckIs.getD 48 .bad = .jmp true 0x10 4 (.reg 5) 51 := by decide +kernel
@[simp high] theorem hashcheckIs_49 : hashcheckIs.getD 49 .bad = .alu true 0xb0 7 (.imm 0x0) := by decide +kernel
@[simp high] theorem hashcheckIs_50 : hashcheckIs.getD 50 .bad = .ja 58 := by decide +kernel
@[simp high] theorem hashcheckIs_51 : hashcheckIs.getD 51 .bad = .load 8 4 6 0x48 := by decide +kernel
@[simp high] theorem hashcheckIs_52 : hashcheckIs.getD 52 .bad = .load 8 2 2 0x18 := by decide +kernel
@[simp high] theorem hashcheckIs_53 : hashcheckIs.getD 53 .bad = .alu true 0xb0 0 (.imm 0x1) := by decide +kernel
@[simp high] theorem hashcheckIs_54 : hashcheckIs.getD 54 .bad = .jmp true 0x10 4 (.reg 2) 56 := by decide +kernel
@[simp high] theorem hashcheckIs_55 : hashcheckIs.getD 55 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem hashcheckIs_56 : hashcheckIs.getD 56 .bad = .alu true 0xb0 2 (.reg 0) := by decide +kernel
@[simp high] theorem hashcheckIs_57 : hashcheckIs.getD 57 .bad = .alu true 0xb0 7 (.reg 2) := by decide +kernel
@[simp high] theorem hashcheckIs_58 : hashcheckIs.getD 58 .bad = .jmp true 0x10 7 (.imm 0x0) 91 := by decide +kernel
@[simp high] theorem hashcheckIs_59 : hashcheckIs.getD 59 .bad = .load 8 2 6 0x58 := by decide +kernel
@[simp high] theorem hashcheckIs_60 : hashcheckIs.getD 60 .bad = .jmp true 0x50 2 (.imm 0x28) 94 := by decide +kernel
@[simp high] theorem hashcheckIs_61 : hashcheckIs.getD 61 .bad = .alu true 0xb0 2 (.reg 10) := by decide +kernel
@[simp high] theorem hashcheckIs_62 : hashcheckIs.getD 62 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff0) := by decide +kernel
@[simp high] theorem hashcheckIs_63 : hashcheckIs.getD 63 .bad = .store 8 10 (.reg 3) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem hashcheckIs_64 : hashcheckIs.getD 64 .bad = .store 8 10 (.reg 1) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem hashcheckIs_65 : hashcheckIs.getD 65 .bad = .alu true 0xb0 3 (.reg 6) := by decide +kernel
@[simp high] theorem hashcheckIs_66 : hashcheckIs.getD 66 .bad = .alu true 0x0 3 (.imm 0x60) := by decide +kernel
@[simp high] theorem hashcheckIs_67 : hashcheckIs.getD 67 .bad = .alu true 0xb0 1 (.reg 2) := by decide +kernel
@[simp high] theorem hashcheckIs_68 : hashcheckIs.getD 68 .bad = .alu true 0xb0 2 (.imm 0x1) := by decide +kernel
@[simp high] theorem hashcheckIs_69 : hashcheckIs.getD 69 .bad = .syscall 0x11f49d86 := by decide +kernel
@[simp high] theorem hashcheckIs_70 : hashcheckIs.getD 70 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem hashcheckIs_71 : hashcheckIs.getD 71 .bad = .jmp true 0x50 1 (.imm 0x0) 88 := by decide +kernel
@[simp high] theorem hashcheckIs_72 : hashcheckIs.getD 72 .bad = .alu true 0xb0 1 (.reg 10) := by decide +kernel
@[simp high] theorem hashcheckIs_73 : hashcheckIs.getD 73 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffc8) := by decide +kernel
@[simp high] theorem hashcheckIs_74 : hashcheckIs.getD 74 .bad = .syscall 0xd56b5fe9 := by decide +kernel
@[simp high] theorem hashcheckIs_75 : hashcheckIs.getD 75 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem hashcheckIs_76 : hashcheckIs.getD 76 .bad = .jmp true 0x10 1 (.imm 0x0) 80 := by decide +kernel
@[simp high] theorem hashcheckIs_77 : hashcheckIs.getD 77 .bad = .lddw 0 0x1100000000 := by decide +kernel
@[simp high] theorem hashcheckIs_78 : hashcheckIs.getD 78 .bad = .bad := by decide +kernel
@[simp high] theorem hashcheckIs_79 : hashcheckIs.getD 79 .bad = .exit := by decide +kernel
@[simp high] theorem hashcheckIs_80 : hashcheckIs.getD 80 .bad = .load 8 1 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem hashcheckIs_81 : hashcheckIs.getD 81 .bad = .store 8 6 (.reg 1) 0x80 := by decide +kernel
@[simp high] theorem hashcheckIs_82 : hashcheckIs.getD 82 .bad = .lddw 1 0x8 := by decide +kernel
@[simp high] theorem hashcheckIs_83 : hashcheckIs.getD 83 .bad = .bad := by decide +kernel
@[simp high] theorem hashcheckIs_84 : hashcheckIs.getD 84 .bad = .alu true 0xb0 2 (.imm 0x19) := by decide +kernel
@[simp high] theorem hashcheckIs_85 : hashcheckIs.getD 85 .bad = .syscall 0x207559bd := by decide +kernel
@[simp high] theorem hashcheckIs_86 : hashcheckIs.getD 86 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem hashcheckIs_87 : hashcheckIs.getD 87 .bad = .exit := by decide +kernel
@[simp high] theorem hashcheckIs_88 : hashcheckIs.getD 88 .bad = .lddw 0 0x200000000 := by decide +kernel
@[simp high] theorem hashcheckIs_89 : hashcheckIs.getD 89 .bad = .bad := by decide +kernel
@[simp high] theorem hashcheckIs_90 : hashcheckIs.getD 90 .bad = .exit := by decide +kernel
@[simp high] theorem hashcheckIs_91 : hashcheckIs.getD 91 .bad = .lddw 0 0x1200000000 := by decide +kernel
@[simp high] theorem hashcheckIs_92 : hashcheckIs.getD 92 .bad = .bad := by decide +kernel
@[simp high] theorem hashcheckIs_93 : hashcheckIs.getD 93 .bad = .exit := by decide +kernel
@[simp high] theorem hashcheckIs_94 : hashcheckIs.getD 94 .bad = .lddw 0 0x400000000 := by decide +kernel
@[simp high] theorem hashcheckIs_95 : hashcheckIs.getD 95 .bad = .bad := by decide +kernel
@[simp high] theorem hashcheckIs_96 : hashcheckIs.getD 96 .bad = .exit := by decide +kernel
@[simp high] theorem hashcheckIs_97 : hashcheckIs.getD 97 .bad = .lddw 0 0xb00000000 := by decide +kernel
@[simp high] theorem hashcheckIs_98 : hashcheckIs.getD 98 .bad = .bad := by decide +kernel
@[simp high] theorem hashcheckIs_99 : hashcheckIs.getD 99 .bad = .exit := by decide +kernel

end Spec.Built
