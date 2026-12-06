import Spec.Sbpf

/-! counter.so: the build the theorems about `counter` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def counter : Prog where
  code := #[
    0x0000000000001279, 0x00000001006e02a5, 0x00000000000013bf, 0x0000000800000307, 
    0x0000000000081471, 0x000000ff00030415, 0x00000000000014bf, 0x0000001000000407, 
    0x0000000000050005, 0x0000000000581479, 0x0000286700000407, 0xfffffff800000457, 
    0x000000000000430f, 0x00000000000034bf, 0xffffffff00000207, 0x00000000000c0215, 
    0x0000000000004371, 0x000000ff00030315, 0x00000000000043bf, 0x0000000800000307, 
    0x0000000000040005, 0x0000000000504379, 0x0000286700000307, 0xfffffff800000357, 
    0x000000000000430f, 0xffffffff00000207, 0x00000000000034bf, 0x00000000fff30005, 
    0x0000000000004279, 0x00000000000a1371, 0x00000000004e0315, 0x00000000000043bf, 
    0x0000000800000307, 0x000000000000230f, 0x0000000000301579, 0x0000000000003679, 
    0x00000001000007b7, 0x000000000001651d, 0x00000000000007b7, 0x000000000011655d, 
    0x0000000000381579, 0x0000000000083679, 0x000000000002651d, 0x00000000000007b7, 
    0x00000000000c0005, 0x0000000000401579, 0x0000000000103679, 0x000000000002651d, 
    0x00000000000007b7, 0x0000000000070005, 0x0000000000481579, 0x0000000000183379, 
    0x00000001000000b7, 0x000000000001351d, 0x00000000000000b7, 0x00000000000003bf, 
    0x00000000000037bf, 0x0000000000300715, 0x0000000000581379, 0x0000000800310355, 
    0x0000000100030235, 0x0000000000000118, 0x0000000300000000, 0x0000000000280005, 
    0x0000000000084371, 0x0000000000230315, 0x0000000100180315, 0x00000002000c0315, 
    0x0000000300030315, 0x0000000000000118, 0x0000000300000000, 0x0000000000200005, 
    0x0000000000091371, 0x0000000000030315, 0x000000000060017a, 0x00000000000000b7, 
    0x0000000000000095, 0x0000000000000018, 0x0000000800000000, 0x0000000000000095, 
    0x0000000900030235, 0x0000000000000118, 0x0000000300000000, 0x0000000000140005, 
    0x0000000000094279, 0x0000000000601379, 0x000000000000320f, 0x000000000007232d, 
    0x000000000060217b, 0x00000000000000b7, 0x0000000000000095, 0x0000000000601279, 
    0x00000000000023bf, 0x0000000100000307, 0x00000000000332bd, 0x0000000000000018, 
    0x0000001800000000, 0x0000000000000095, 0x000000000060317b, 0x00000000000000b7, 
    0x0000000000000095, 0x000000000060017a, 0x00000000000000b7, 0x0000000000000095, 
    0x00000000000010bf, 0x0000000000000095, 0x0000000000000018, 0x0000001200000000, 
    0x0000000000000095, 0x0000000000000018, 0x0000000400000000, 0x0000000000000095, 
    0x0000000000000018, 0x0000000b00000000, 0x0000000000000095]
  ro := ⟨#[]⟩
  entry := 0

@[simp] theorem counter_entry : counter.entry = 0 := rfl

/-- The decoded instructions. -/
def counterIs : Array Insn := #[
    .load 8 2 1 0x0,
    .jmp true 0xa0 2 (.imm 0x1) 112,
    .alu true 0xb0 3 (.reg 1),
    .alu true 0x0 3 (.imm 0x8),
    .load 1 4 1 0x8,
    .jmp true 0x10 4 (.imm 0xff) 9,
    .alu true 0xb0 4 (.reg 1),
    .alu true 0x0 4 (.imm 0x10),
    .ja 14,
    .load 8 4 1 0x58,
    .alu true 0x0 4 (.imm 0x2867),
    .alu true 0x50 4 (.imm 0xfffffffffffffff8),
    .alu true 0x0 3 (.reg 4),
    .alu true 0xb0 4 (.reg 3),
    .alu true 0x0 2 (.imm 0xffffffffffffffff),
    .jmp true 0x10 2 (.imm 0x0) 28,
    .load 1 3 4 0x0,
    .jmp true 0x10 3 (.imm 0xff) 21,
    .alu true 0xb0 3 (.reg 4),
    .alu true 0x0 3 (.imm 0x8),
    .ja 25,
    .load 8 3 4 0x50,
    .alu true 0x0 3 (.imm 0x2867),
    .alu true 0x50 3 (.imm 0xfffffffffffffff8),
    .alu true 0x0 3 (.reg 4),
    .alu true 0x0 2 (.imm 0xffffffffffffffff),
    .alu true 0xb0 4 (.reg 3),
    .ja 15,
    .load 8 2 4 0x0,
    .load 1 3 1 0xa,
    .jmp true 0x10 3 (.imm 0x0) 109,
    .alu true 0xb0 3 (.reg 4),
    .alu true 0x0 3 (.imm 0x8),
    .alu true 0x0 3 (.reg 2),
    .load 8 5 1 0x30,
    .load 8 6 3 0x0,
    .alu true 0xb0 7 (.imm 0x1),
    .jmp true 0x10 5 (.reg 6) 39,
    .alu true 0xb0 7 (.imm 0x0),
    .jmp true 0x50 5 (.reg 6) 57,
    .load 8 5 1 0x38,
    .load 8 6 3 0x8,
    .jmp true 0x10 5 (.reg 6) 45,
    .alu true 0xb0 7 (.imm 0x0),
    .ja 57,
    .load 8 5 1 0x40,
    .load 8 6 3 0x10,
    .jmp true 0x10 5 (.reg 6) 50,
    .alu true 0xb0 7 (.imm 0x0),
    .ja 57,
    .load 8 5 1 0x48,
    .load 8 3 3 0x18,
    .alu true 0xb0 0 (.imm 0x1),
    .jmp true 0x10 5 (.reg 3) 55,
    .alu true 0xb0 0 (.imm 0x0),
    .alu true 0xb0 3 (.reg 0),
    .alu true 0xb0 7 (.reg 3),
    .jmp true 0x10 7 (.imm 0x0) 106,
    .load 8 3 1 0x58,
    .jmp true 0x50 3 (.imm 0x8) 109,
    .jmp true 0x30 2 (.imm 0x1) 64,
    .lddw 1 0x300000000,
    .bad,
    .ja 104,
    .load 1 3 4 0x8,
    .jmp true 0x10 3 (.imm 0x0) 101,
    .jmp true 0x10 3 (.imm 0x1) 91,
    .jmp true 0x10 3 (.imm 0x2) 80,
    .jmp true 0x10 3 (.imm 0x3) 72,
    .lddw 1 0x300000000,
    .bad,
    .ja 104,
    .load 1 3 1 0x9,
    .jmp true 0x10 3 (.imm 0x0) 77,
    .store 8 1 (.imm 0x0) 0x60,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .lddw 0 0x800000000,
    .bad,
    .exit,
    .jmp true 0x30 2 (.imm 0x9) 84,
    .lddw 1 0x300000000,
    .bad,
    .ja 104,
    .load 8 2 4 0x9,
    .load 8 3 1 0x60,
    .alu true 0x0 2 (.reg 3),
    .jmp true 0x20 3 (.reg 2) 95,
    .store 8 1 (.reg 2) 0x60,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .load 8 2 1 0x60,
    .alu true 0xb0 3 (.reg 2),
    .alu true 0x0 3 (.imm 0x1),
    .jmp true 0xb0 2 (.reg 3) 98,
    .lddw 0 0x1800000000,
    .bad,
    .exit,
    .store 8 1 (.reg 3) 0x60,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .store 8 1 (.imm 0x0) 0x60,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .alu true 0xb0 0 (.reg 1),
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
theorem counter_insns : counter.insns = counterIs := by decide +kernel

/-! Each instruction, for `simp` to find by its index. -/
@[simp high] theorem counterIs_0 : counterIs.getD 0 .bad = .load 8 2 1 0x0 := by decide +kernel
@[simp high] theorem counterIs_1 : counterIs.getD 1 .bad = .jmp true 0xa0 2 (.imm 0x1) 112 := by decide +kernel
@[simp high] theorem counterIs_2 : counterIs.getD 2 .bad = .alu true 0xb0 3 (.reg 1) := by decide +kernel
@[simp high] theorem counterIs_3 : counterIs.getD 3 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem counterIs_4 : counterIs.getD 4 .bad = .load 1 4 1 0x8 := by decide +kernel
@[simp high] theorem counterIs_5 : counterIs.getD 5 .bad = .jmp true 0x10 4 (.imm 0xff) 9 := by decide +kernel
@[simp high] theorem counterIs_6 : counterIs.getD 6 .bad = .alu true 0xb0 4 (.reg 1) := by decide +kernel
@[simp high] theorem counterIs_7 : counterIs.getD 7 .bad = .alu true 0x0 4 (.imm 0x10) := by decide +kernel
@[simp high] theorem counterIs_8 : counterIs.getD 8 .bad = .ja 14 := by decide +kernel
@[simp high] theorem counterIs_9 : counterIs.getD 9 .bad = .load 8 4 1 0x58 := by decide +kernel
@[simp high] theorem counterIs_10 : counterIs.getD 10 .bad = .alu true 0x0 4 (.imm 0x2867) := by decide +kernel
@[simp high] theorem counterIs_11 : counterIs.getD 11 .bad = .alu true 0x50 4 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem counterIs_12 : counterIs.getD 12 .bad = .alu true 0x0 3 (.reg 4) := by decide +kernel
@[simp high] theorem counterIs_13 : counterIs.getD 13 .bad = .alu true 0xb0 4 (.reg 3) := by decide +kernel
@[simp high] theorem counterIs_14 : counterIs.getD 14 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem counterIs_15 : counterIs.getD 15 .bad = .jmp true 0x10 2 (.imm 0x0) 28 := by decide +kernel
@[simp high] theorem counterIs_16 : counterIs.getD 16 .bad = .load 1 3 4 0x0 := by decide +kernel
@[simp high] theorem counterIs_17 : counterIs.getD 17 .bad = .jmp true 0x10 3 (.imm 0xff) 21 := by decide +kernel
@[simp high] theorem counterIs_18 : counterIs.getD 18 .bad = .alu true 0xb0 3 (.reg 4) := by decide +kernel
@[simp high] theorem counterIs_19 : counterIs.getD 19 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem counterIs_20 : counterIs.getD 20 .bad = .ja 25 := by decide +kernel
@[simp high] theorem counterIs_21 : counterIs.getD 21 .bad = .load 8 3 4 0x50 := by decide +kernel
@[simp high] theorem counterIs_22 : counterIs.getD 22 .bad = .alu true 0x0 3 (.imm 0x2867) := by decide +kernel
@[simp high] theorem counterIs_23 : counterIs.getD 23 .bad = .alu true 0x50 3 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem counterIs_24 : counterIs.getD 24 .bad = .alu true 0x0 3 (.reg 4) := by decide +kernel
@[simp high] theorem counterIs_25 : counterIs.getD 25 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem counterIs_26 : counterIs.getD 26 .bad = .alu true 0xb0 4 (.reg 3) := by decide +kernel
@[simp high] theorem counterIs_27 : counterIs.getD 27 .bad = .ja 15 := by decide +kernel
@[simp high] theorem counterIs_28 : counterIs.getD 28 .bad = .load 8 2 4 0x0 := by decide +kernel
@[simp high] theorem counterIs_29 : counterIs.getD 29 .bad = .load 1 3 1 0xa := by decide +kernel
@[simp high] theorem counterIs_30 : counterIs.getD 30 .bad = .jmp true 0x10 3 (.imm 0x0) 109 := by decide +kernel
@[simp high] theorem counterIs_31 : counterIs.getD 31 .bad = .alu true 0xb0 3 (.reg 4) := by decide +kernel
@[simp high] theorem counterIs_32 : counterIs.getD 32 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem counterIs_33 : counterIs.getD 33 .bad = .alu true 0x0 3 (.reg 2) := by decide +kernel
@[simp high] theorem counterIs_34 : counterIs.getD 34 .bad = .load 8 5 1 0x30 := by decide +kernel
@[simp high] theorem counterIs_35 : counterIs.getD 35 .bad = .load 8 6 3 0x0 := by decide +kernel
@[simp high] theorem counterIs_36 : counterIs.getD 36 .bad = .alu true 0xb0 7 (.imm 0x1) := by decide +kernel
@[simp high] theorem counterIs_37 : counterIs.getD 37 .bad = .jmp true 0x10 5 (.reg 6) 39 := by decide +kernel
@[simp high] theorem counterIs_38 : counterIs.getD 38 .bad = .alu true 0xb0 7 (.imm 0x0) := by decide +kernel
@[simp high] theorem counterIs_39 : counterIs.getD 39 .bad = .jmp true 0x50 5 (.reg 6) 57 := by decide +kernel
@[simp high] theorem counterIs_40 : counterIs.getD 40 .bad = .load 8 5 1 0x38 := by decide +kernel
@[simp high] theorem counterIs_41 : counterIs.getD 41 .bad = .load 8 6 3 0x8 := by decide +kernel
@[simp high] theorem counterIs_42 : counterIs.getD 42 .bad = .jmp true 0x10 5 (.reg 6) 45 := by decide +kernel
@[simp high] theorem counterIs_43 : counterIs.getD 43 .bad = .alu true 0xb0 7 (.imm 0x0) := by decide +kernel
@[simp high] theorem counterIs_44 : counterIs.getD 44 .bad = .ja 57 := by decide +kernel
@[simp high] theorem counterIs_45 : counterIs.getD 45 .bad = .load 8 5 1 0x40 := by decide +kernel
@[simp high] theorem counterIs_46 : counterIs.getD 46 .bad = .load 8 6 3 0x10 := by decide +kernel
@[simp high] theorem counterIs_47 : counterIs.getD 47 .bad = .jmp true 0x10 5 (.reg 6) 50 := by decide +kernel
@[simp high] theorem counterIs_48 : counterIs.getD 48 .bad = .alu true 0xb0 7 (.imm 0x0) := by decide +kernel
@[simp high] theorem counterIs_49 : counterIs.getD 49 .bad = .ja 57 := by decide +kernel
@[simp high] theorem counterIs_50 : counterIs.getD 50 .bad = .load 8 5 1 0x48 := by decide +kernel
@[simp high] theorem counterIs_51 : counterIs.getD 51 .bad = .load 8 3 3 0x18 := by decide +kernel
@[simp high] theorem counterIs_52 : counterIs.getD 52 .bad = .alu true 0xb0 0 (.imm 0x1) := by decide +kernel
@[simp high] theorem counterIs_53 : counterIs.getD 53 .bad = .jmp true 0x10 5 (.reg 3) 55 := by decide +kernel
@[simp high] theorem counterIs_54 : counterIs.getD 54 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem counterIs_55 : counterIs.getD 55 .bad = .alu true 0xb0 3 (.reg 0) := by decide +kernel
@[simp high] theorem counterIs_56 : counterIs.getD 56 .bad = .alu true 0xb0 7 (.reg 3) := by decide +kernel
@[simp high] theorem counterIs_57 : counterIs.getD 57 .bad = .jmp true 0x10 7 (.imm 0x0) 106 := by decide +kernel
@[simp high] theorem counterIs_58 : counterIs.getD 58 .bad = .load 8 3 1 0x58 := by decide +kernel
@[simp high] theorem counterIs_59 : counterIs.getD 59 .bad = .jmp true 0x50 3 (.imm 0x8) 109 := by decide +kernel
@[simp high] theorem counterIs_60 : counterIs.getD 60 .bad = .jmp true 0x30 2 (.imm 0x1) 64 := by decide +kernel
@[simp high] theorem counterIs_61 : counterIs.getD 61 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem counterIs_62 : counterIs.getD 62 .bad = .bad := by decide +kernel
@[simp high] theorem counterIs_63 : counterIs.getD 63 .bad = .ja 104 := by decide +kernel
@[simp high] theorem counterIs_64 : counterIs.getD 64 .bad = .load 1 3 4 0x8 := by decide +kernel
@[simp high] theorem counterIs_65 : counterIs.getD 65 .bad = .jmp true 0x10 3 (.imm 0x0) 101 := by decide +kernel
@[simp high] theorem counterIs_66 : counterIs.getD 66 .bad = .jmp true 0x10 3 (.imm 0x1) 91 := by decide +kernel
@[simp high] theorem counterIs_67 : counterIs.getD 67 .bad = .jmp true 0x10 3 (.imm 0x2) 80 := by decide +kernel
@[simp high] theorem counterIs_68 : counterIs.getD 68 .bad = .jmp true 0x10 3 (.imm 0x3) 72 := by decide +kernel
@[simp high] theorem counterIs_69 : counterIs.getD 69 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem counterIs_70 : counterIs.getD 70 .bad = .bad := by decide +kernel
@[simp high] theorem counterIs_71 : counterIs.getD 71 .bad = .ja 104 := by decide +kernel
@[simp high] theorem counterIs_72 : counterIs.getD 72 .bad = .load 1 3 1 0x9 := by decide +kernel
@[simp high] theorem counterIs_73 : counterIs.getD 73 .bad = .jmp true 0x10 3 (.imm 0x0) 77 := by decide +kernel
@[simp high] theorem counterIs_74 : counterIs.getD 74 .bad = .store 8 1 (.imm 0x0) 0x60 := by decide +kernel
@[simp high] theorem counterIs_75 : counterIs.getD 75 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem counterIs_76 : counterIs.getD 76 .bad = .exit := by decide +kernel
@[simp high] theorem counterIs_77 : counterIs.getD 77 .bad = .lddw 0 0x800000000 := by decide +kernel
@[simp high] theorem counterIs_78 : counterIs.getD 78 .bad = .bad := by decide +kernel
@[simp high] theorem counterIs_79 : counterIs.getD 79 .bad = .exit := by decide +kernel
@[simp high] theorem counterIs_80 : counterIs.getD 80 .bad = .jmp true 0x30 2 (.imm 0x9) 84 := by decide +kernel
@[simp high] theorem counterIs_81 : counterIs.getD 81 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem counterIs_82 : counterIs.getD 82 .bad = .bad := by decide +kernel
@[simp high] theorem counterIs_83 : counterIs.getD 83 .bad = .ja 104 := by decide +kernel
@[simp high] theorem counterIs_84 : counterIs.getD 84 .bad = .load 8 2 4 0x9 := by decide +kernel
@[simp high] theorem counterIs_85 : counterIs.getD 85 .bad = .load 8 3 1 0x60 := by decide +kernel
@[simp high] theorem counterIs_86 : counterIs.getD 86 .bad = .alu true 0x0 2 (.reg 3) := by decide +kernel
@[simp high] theorem counterIs_87 : counterIs.getD 87 .bad = .jmp true 0x20 3 (.reg 2) 95 := by decide +kernel
@[simp high] theorem counterIs_88 : counterIs.getD 88 .bad = .store 8 1 (.reg 2) 0x60 := by decide +kernel
@[simp high] theorem counterIs_89 : counterIs.getD 89 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem counterIs_90 : counterIs.getD 90 .bad = .exit := by decide +kernel
@[simp high] theorem counterIs_91 : counterIs.getD 91 .bad = .load 8 2 1 0x60 := by decide +kernel
@[simp high] theorem counterIs_92 : counterIs.getD 92 .bad = .alu true 0xb0 3 (.reg 2) := by decide +kernel
@[simp high] theorem counterIs_93 : counterIs.getD 93 .bad = .alu true 0x0 3 (.imm 0x1) := by decide +kernel
@[simp high] theorem counterIs_94 : counterIs.getD 94 .bad = .jmp true 0xb0 2 (.reg 3) 98 := by decide +kernel
@[simp high] theorem counterIs_95 : counterIs.getD 95 .bad = .lddw 0 0x1800000000 := by decide +kernel
@[simp high] theorem counterIs_96 : counterIs.getD 96 .bad = .bad := by decide +kernel
@[simp high] theorem counterIs_97 : counterIs.getD 97 .bad = .exit := by decide +kernel
@[simp high] theorem counterIs_98 : counterIs.getD 98 .bad = .store 8 1 (.reg 3) 0x60 := by decide +kernel
@[simp high] theorem counterIs_99 : counterIs.getD 99 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem counterIs_100 : counterIs.getD 100 .bad = .exit := by decide +kernel
@[simp high] theorem counterIs_101 : counterIs.getD 101 .bad = .store 8 1 (.imm 0x0) 0x60 := by decide +kernel
@[simp high] theorem counterIs_102 : counterIs.getD 102 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem counterIs_103 : counterIs.getD 103 .bad = .exit := by decide +kernel
@[simp high] theorem counterIs_104 : counterIs.getD 104 .bad = .alu true 0xb0 0 (.reg 1) := by decide +kernel
@[simp high] theorem counterIs_105 : counterIs.getD 105 .bad = .exit := by decide +kernel
@[simp high] theorem counterIs_106 : counterIs.getD 106 .bad = .lddw 0 0x1200000000 := by decide +kernel
@[simp high] theorem counterIs_107 : counterIs.getD 107 .bad = .bad := by decide +kernel
@[simp high] theorem counterIs_108 : counterIs.getD 108 .bad = .exit := by decide +kernel
@[simp high] theorem counterIs_109 : counterIs.getD 109 .bad = .lddw 0 0x400000000 := by decide +kernel
@[simp high] theorem counterIs_110 : counterIs.getD 110 .bad = .bad := by decide +kernel
@[simp high] theorem counterIs_111 : counterIs.getD 111 .bad = .exit := by decide +kernel
@[simp high] theorem counterIs_112 : counterIs.getD 112 .bad = .lddw 0 0xb00000000 := by decide +kernel
@[simp high] theorem counterIs_113 : counterIs.getD 113 .bad = .bad := by decide +kernel
@[simp high] theorem counterIs_114 : counterIs.getD 114 .bad = .exit := by decide +kernel

end Spec.Built
