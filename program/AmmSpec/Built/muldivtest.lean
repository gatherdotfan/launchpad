import Spec.Sbpf

/-! muldivtest.so: the build the theorems about `muldivtest` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def muldivtest : Prog where
  code := #[
    0x00000000000016bf, 0x0000000000606779, 0x0000000000686879, 0x0000000000706979, 
    0x0000000000220915, 0x00000000001e0715, 0x00000000001a0815, 0x00000000000071bf, 
    0x000000000000814f, 0xffffffff000005b4, 0x00000000000e51bd, 0x000000000000a4bf, 
    0xfffffff800000407, 0x00000000000071bf, 0x00000000000082bf, 0x00000000000093bf, 
    0x0000003800001085, 0x00000000000001bf, 0x0000000000030155, 0x00000000fff8a279, 
    0x00000000000001b7, 0x0000000000140005, 0x00000000000012bf, 0x00000001000001b7, 
    0x0000000000110005, 0x000000000000872f, 0x0000000000020915, 0x000000000000973f, 
    0x0000000000010005, 0x00000000000007b7, 0x00000000000001b7, 0x00000000000072bf, 
    0x0000000000090005, 0x00000000000001b7, 0x00000000000002b7, 0x0000000000060005, 
    0x00000000000001b7, 0x00000000000002b7, 0x0000000000030005, 0x00000001000001b7, 
    0x0000000000000218, 0x0000001800000000, 0x0000000000020115, 0x00000000000021bf, 
    0x0000000000030005, 0x000000000060267b, 0x00000000000000b7, 0x0000000000000095, 
    0x00000000000010bf, 0x0000000000000095, 0x0000000000020555, 0x00000000000031bf, 
    0x0000000000120005, 0x00000000000026bf, 0x0000003f00000677, 0x00000000000017bf, 
    0x0000003f00000777, 0x0000000100000167, 0x000000000000614f, 0x0000000100000267, 
    0x0000000100000367, 0x0000000000050755, 0x00000000000414bd, 0x00000000000056bf, 
    0xffffffff00000607, 0x00000000000065bf, 0x00000000ffef0005, 0x000000000000411f, 
    0x0000000100000347, 0xffffffff00000507, 0x00000000ffeb0005, 0x00000000000010bf, 
    0x0000000000000095, 0x00000000000036bf, 0x00000000000047bf, 0xffffffff000005b4, 
    0x00000000000013bf, 0x000000000000535f, 0x0000002000000177, 0x00000000000024bf, 
    0x000000000000545f, 0x0000002000000277, 0x00000000000038bf, 0x000000000000482f, 
    0x000000000000232f, 0x000000000000142f, 0x000000000000212f, 0x00000000000082bf, 
    0x0000002000000277, 0x00000000000039bf, 0x000000000000595f, 0x000000000000920f, 
    0x00000000000049bf, 0x000000000000595f, 0x000000000000920f, 0x000000000000585f, 
    0x00000000000029bf, 0x0000002000000967, 0x000000000000984f, 0x0000002000000377, 
    0x000000000000310f, 0x0000002000000477, 0x000000000000410f, 0x0000002000000277, 
    0x000000000000210f, 0x00000000000d0115, 0x00000000000361ad, 0x0000000000000018, 
    0x0000001800000000, 0x0000000000000095, 0x00000000000082bf, 0x00000000000003b7, 
    0x00000000000064bf, 0x00000040000005b7, 0xffffffbf00001085, 0x00000000000001bf, 
    0x000000000000177b, 0x00000000000000b7, 0x0000000000000095, 0x0000000000020615, 
    0x000000000000683f, 0x0000000000010005, 0x00000000000008b7, 0x000000000000877b, 
    0x00000000000000b7, 0x0000000000000095]
  ro := ⟨#[]⟩
  entry := 0

@[simp] theorem muldivtest_entry : muldivtest.entry = 0 := rfl

/-- The decoded instructions. -/
def muldivtestIs : Array Insn := #[
    .alu true 0xb0 6 (.reg 1),
    .load 8 7 6 0x60,
    .load 8 8 6 0x68,
    .load 8 9 6 0x70,
    .jmp true 0x10 9 (.imm 0x0) 39,
    .jmp true 0x10 7 (.imm 0x0) 36,
    .jmp true 0x10 8 (.imm 0x0) 33,
    .alu true 0xb0 1 (.reg 7),
    .alu true 0x40 1 (.reg 8),
    .alu false 0xb0 5 (.imm 0xffffffffffffffff),
    .jmp true 0xb0 1 (.reg 5) 25,
    .alu true 0xb0 4 (.reg 10),
    .alu true 0x0 4 (.imm 0xfffffffffffffff8),
    .alu true 0xb0 1 (.reg 7),
    .alu true 0xb0 2 (.reg 8),
    .alu true 0xb0 3 (.reg 9),
    .call 73,
    .alu true 0xb0 1 (.reg 0),
    .jmp true 0x50 1 (.imm 0x0) 22,
    .load 8 2 10 0xfffffffffffffff8,
    .alu true 0xb0 1 (.imm 0x0),
    .ja 42,
    .alu true 0xb0 2 (.reg 1),
    .alu true 0xb0 1 (.imm 0x1),
    .ja 42,
    .alu true 0x20 7 (.reg 8),
    .jmp true 0x10 9 (.imm 0x0) 29,
    .alu true 0x30 7 (.reg 9),
    .ja 30,
    .alu true 0xb0 7 (.imm 0x0),
    .alu true 0xb0 1 (.imm 0x0),
    .alu true 0xb0 2 (.reg 7),
    .ja 42,
    .alu true 0xb0 1 (.imm 0x0),
    .alu true 0xb0 2 (.imm 0x0),
    .ja 42,
    .alu true 0xb0 1 (.imm 0x0),
    .alu true 0xb0 2 (.imm 0x0),
    .ja 42,
    .alu true 0xb0 1 (.imm 0x1),
    .lddw 2 0x1800000000,
    .bad,
    .jmp true 0x10 1 (.imm 0x0) 45,
    .alu true 0xb0 1 (.reg 2),
    .ja 48,
    .store 8 6 (.reg 2) 0x60,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .alu true 0xb0 0 (.reg 1),
    .exit,
    .jmp true 0x50 5 (.imm 0x0) 53,
    .alu true 0xb0 1 (.reg 3),
    .ja 71,
    .alu true 0xb0 6 (.reg 2),
    .alu true 0x70 6 (.imm 0x3f),
    .alu true 0xb0 7 (.reg 1),
    .alu true 0x70 7 (.imm 0x3f),
    .alu true 0x60 1 (.imm 0x1),
    .alu true 0x40 1 (.reg 6),
    .alu true 0x60 2 (.imm 0x1),
    .alu true 0x60 3 (.imm 0x1),
    .jmp true 0x50 7 (.imm 0x0) 67,
    .jmp true 0xb0 4 (.reg 1) 67,
    .alu true 0xb0 6 (.reg 5),
    .alu true 0x0 6 (.imm 0xffffffffffffffff),
    .alu true 0xb0 5 (.reg 6),
    .ja 50,
    .alu true 0x10 1 (.reg 4),
    .alu true 0x40 3 (.imm 0x1),
    .alu true 0x0 5 (.imm 0xffffffffffffffff),
    .ja 50,
    .alu true 0xb0 0 (.reg 1),
    .exit,
    .alu true 0xb0 6 (.reg 3),
    .alu true 0xb0 7 (.reg 4),
    .alu false 0xb0 5 (.imm 0xffffffffffffffff),
    .alu true 0xb0 3 (.reg 1),
    .alu true 0x50 3 (.reg 5),
    .alu true 0x70 1 (.imm 0x20),
    .alu true 0xb0 4 (.reg 2),
    .alu true 0x50 4 (.reg 5),
    .alu true 0x70 2 (.imm 0x20),
    .alu true 0xb0 8 (.reg 3),
    .alu true 0x20 8 (.reg 4),
    .alu true 0x20 3 (.reg 2),
    .alu true 0x20 4 (.reg 1),
    .alu true 0x20 1 (.reg 2),
    .alu true 0xb0 2 (.reg 8),
    .alu true 0x70 2 (.imm 0x20),
    .alu true 0xb0 9 (.reg 3),
    .alu true 0x50 9 (.reg 5),
    .alu true 0x0 2 (.reg 9),
    .alu true 0xb0 9 (.reg 4),
    .alu true 0x50 9 (.reg 5),
    .alu true 0x0 2 (.reg 9),
    .alu true 0x50 8 (.reg 5),
    .alu true 0xb0 9 (.reg 2),
    .alu true 0x60 9 (.imm 0x20),
    .alu true 0x40 8 (.reg 9),
    .alu true 0x70 3 (.imm 0x20),
    .alu true 0x0 1 (.reg 3),
    .alu true 0x70 4 (.imm 0x20),
    .alu true 0x0 1 (.reg 4),
    .alu true 0x70 2 (.imm 0x20),
    .alu true 0x0 1 (.reg 2),
    .jmp true 0x10 1 (.imm 0x0) 119,
    .jmp true 0xa0 1 (.reg 6) 110,
    .lddw 0 0x1800000000,
    .bad,
    .exit,
    .alu true 0xb0 2 (.reg 8),
    .alu true 0xb0 3 (.imm 0x0),
    .alu true 0xb0 4 (.reg 6),
    .alu true 0xb0 5 (.imm 0x40),
    .call 50,
    .alu true 0xb0 1 (.reg 0),
    .store 8 7 (.reg 1) 0x0,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .jmp true 0x10 6 (.imm 0x0) 122,
    .alu true 0x30 8 (.reg 6),
    .ja 123,
    .alu true 0xb0 8 (.imm 0x0),
    .store 8 7 (.reg 8) 0x0,
    .alu true 0xb0 0 (.imm 0x0),
    .exit]

/-- The words decode to them (checked by evaluation). -/
theorem muldivtest_insns : muldivtest.insns = muldivtestIs := by decide +kernel

/-! Each instruction, for `simp` to find by its index. -/
@[simp high] theorem muldivtestIs_0 : muldivtestIs.getD 0 .bad = .alu true 0xb0 6 (.reg 1) := by decide +kernel
@[simp high] theorem muldivtestIs_1 : muldivtestIs.getD 1 .bad = .load 8 7 6 0x60 := by decide +kernel
@[simp high] theorem muldivtestIs_2 : muldivtestIs.getD 2 .bad = .load 8 8 6 0x68 := by decide +kernel
@[simp high] theorem muldivtestIs_3 : muldivtestIs.getD 3 .bad = .load 8 9 6 0x70 := by decide +kernel
@[simp high] theorem muldivtestIs_4 : muldivtestIs.getD 4 .bad = .jmp true 0x10 9 (.imm 0x0) 39 := by decide +kernel
@[simp high] theorem muldivtestIs_5 : muldivtestIs.getD 5 .bad = .jmp true 0x10 7 (.imm 0x0) 36 := by decide +kernel
@[simp high] theorem muldivtestIs_6 : muldivtestIs.getD 6 .bad = .jmp true 0x10 8 (.imm 0x0) 33 := by decide +kernel
@[simp high] theorem muldivtestIs_7 : muldivtestIs.getD 7 .bad = .alu true 0xb0 1 (.reg 7) := by decide +kernel
@[simp high] theorem muldivtestIs_8 : muldivtestIs.getD 8 .bad = .alu true 0x40 1 (.reg 8) := by decide +kernel
@[simp high] theorem muldivtestIs_9 : muldivtestIs.getD 9 .bad = .alu false 0xb0 5 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem muldivtestIs_10 : muldivtestIs.getD 10 .bad = .jmp true 0xb0 1 (.reg 5) 25 := by decide +kernel
@[simp high] theorem muldivtestIs_11 : muldivtestIs.getD 11 .bad = .alu true 0xb0 4 (.reg 10) := by decide +kernel
@[simp high] theorem muldivtestIs_12 : muldivtestIs.getD 12 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem muldivtestIs_13 : muldivtestIs.getD 13 .bad = .alu true 0xb0 1 (.reg 7) := by decide +kernel
@[simp high] theorem muldivtestIs_14 : muldivtestIs.getD 14 .bad = .alu true 0xb0 2 (.reg 8) := by decide +kernel
@[simp high] theorem muldivtestIs_15 : muldivtestIs.getD 15 .bad = .alu true 0xb0 3 (.reg 9) := by decide +kernel
@[simp high] theorem muldivtestIs_16 : muldivtestIs.getD 16 .bad = .call 73 := by decide +kernel
@[simp high] theorem muldivtestIs_17 : muldivtestIs.getD 17 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem muldivtestIs_18 : muldivtestIs.getD 18 .bad = .jmp true 0x50 1 (.imm 0x0) 22 := by decide +kernel
@[simp high] theorem muldivtestIs_19 : muldivtestIs.getD 19 .bad = .load 8 2 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem muldivtestIs_20 : muldivtestIs.getD 20 .bad = .alu true 0xb0 1 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_21 : muldivtestIs.getD 21 .bad = .ja 42 := by decide +kernel
@[simp high] theorem muldivtestIs_22 : muldivtestIs.getD 22 .bad = .alu true 0xb0 2 (.reg 1) := by decide +kernel
@[simp high] theorem muldivtestIs_23 : muldivtestIs.getD 23 .bad = .alu true 0xb0 1 (.imm 0x1) := by decide +kernel
@[simp high] theorem muldivtestIs_24 : muldivtestIs.getD 24 .bad = .ja 42 := by decide +kernel
@[simp high] theorem muldivtestIs_25 : muldivtestIs.getD 25 .bad = .alu true 0x20 7 (.reg 8) := by decide +kernel
@[simp high] theorem muldivtestIs_26 : muldivtestIs.getD 26 .bad = .jmp true 0x10 9 (.imm 0x0) 29 := by decide +kernel
@[simp high] theorem muldivtestIs_27 : muldivtestIs.getD 27 .bad = .alu true 0x30 7 (.reg 9) := by decide +kernel
@[simp high] theorem muldivtestIs_28 : muldivtestIs.getD 28 .bad = .ja 30 := by decide +kernel
@[simp high] theorem muldivtestIs_29 : muldivtestIs.getD 29 .bad = .alu true 0xb0 7 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_30 : muldivtestIs.getD 30 .bad = .alu true 0xb0 1 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_31 : muldivtestIs.getD 31 .bad = .alu true 0xb0 2 (.reg 7) := by decide +kernel
@[simp high] theorem muldivtestIs_32 : muldivtestIs.getD 32 .bad = .ja 42 := by decide +kernel
@[simp high] theorem muldivtestIs_33 : muldivtestIs.getD 33 .bad = .alu true 0xb0 1 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_34 : muldivtestIs.getD 34 .bad = .alu true 0xb0 2 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_35 : muldivtestIs.getD 35 .bad = .ja 42 := by decide +kernel
@[simp high] theorem muldivtestIs_36 : muldivtestIs.getD 36 .bad = .alu true 0xb0 1 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_37 : muldivtestIs.getD 37 .bad = .alu true 0xb0 2 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_38 : muldivtestIs.getD 38 .bad = .ja 42 := by decide +kernel
@[simp high] theorem muldivtestIs_39 : muldivtestIs.getD 39 .bad = .alu true 0xb0 1 (.imm 0x1) := by decide +kernel
@[simp high] theorem muldivtestIs_40 : muldivtestIs.getD 40 .bad = .lddw 2 0x1800000000 := by decide +kernel
@[simp high] theorem muldivtestIs_41 : muldivtestIs.getD 41 .bad = .bad := by decide +kernel
@[simp high] theorem muldivtestIs_42 : muldivtestIs.getD 42 .bad = .jmp true 0x10 1 (.imm 0x0) 45 := by decide +kernel
@[simp high] theorem muldivtestIs_43 : muldivtestIs.getD 43 .bad = .alu true 0xb0 1 (.reg 2) := by decide +kernel
@[simp high] theorem muldivtestIs_44 : muldivtestIs.getD 44 .bad = .ja 48 := by decide +kernel
@[simp high] theorem muldivtestIs_45 : muldivtestIs.getD 45 .bad = .store 8 6 (.reg 2) 0x60 := by decide +kernel
@[simp high] theorem muldivtestIs_46 : muldivtestIs.getD 46 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_47 : muldivtestIs.getD 47 .bad = .exit := by decide +kernel
@[simp high] theorem muldivtestIs_48 : muldivtestIs.getD 48 .bad = .alu true 0xb0 0 (.reg 1) := by decide +kernel
@[simp high] theorem muldivtestIs_49 : muldivtestIs.getD 49 .bad = .exit := by decide +kernel
@[simp high] theorem muldivtestIs_50 : muldivtestIs.getD 50 .bad = .jmp true 0x50 5 (.imm 0x0) 53 := by decide +kernel
@[simp high] theorem muldivtestIs_51 : muldivtestIs.getD 51 .bad = .alu true 0xb0 1 (.reg 3) := by decide +kernel
@[simp high] theorem muldivtestIs_52 : muldivtestIs.getD 52 .bad = .ja 71 := by decide +kernel
@[simp high] theorem muldivtestIs_53 : muldivtestIs.getD 53 .bad = .alu true 0xb0 6 (.reg 2) := by decide +kernel
@[simp high] theorem muldivtestIs_54 : muldivtestIs.getD 54 .bad = .alu true 0x70 6 (.imm 0x3f) := by decide +kernel
@[simp high] theorem muldivtestIs_55 : muldivtestIs.getD 55 .bad = .alu true 0xb0 7 (.reg 1) := by decide +kernel
@[simp high] theorem muldivtestIs_56 : muldivtestIs.getD 56 .bad = .alu true 0x70 7 (.imm 0x3f) := by decide +kernel
@[simp high] theorem muldivtestIs_57 : muldivtestIs.getD 57 .bad = .alu true 0x60 1 (.imm 0x1) := by decide +kernel
@[simp high] theorem muldivtestIs_58 : muldivtestIs.getD 58 .bad = .alu true 0x40 1 (.reg 6) := by decide +kernel
@[simp high] theorem muldivtestIs_59 : muldivtestIs.getD 59 .bad = .alu true 0x60 2 (.imm 0x1) := by decide +kernel
@[simp high] theorem muldivtestIs_60 : muldivtestIs.getD 60 .bad = .alu true 0x60 3 (.imm 0x1) := by decide +kernel
@[simp high] theorem muldivtestIs_61 : muldivtestIs.getD 61 .bad = .jmp true 0x50 7 (.imm 0x0) 67 := by decide +kernel
@[simp high] theorem muldivtestIs_62 : muldivtestIs.getD 62 .bad = .jmp true 0xb0 4 (.reg 1) 67 := by decide +kernel
@[simp high] theorem muldivtestIs_63 : muldivtestIs.getD 63 .bad = .alu true 0xb0 6 (.reg 5) := by decide +kernel
@[simp high] theorem muldivtestIs_64 : muldivtestIs.getD 64 .bad = .alu true 0x0 6 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem muldivtestIs_65 : muldivtestIs.getD 65 .bad = .alu true 0xb0 5 (.reg 6) := by decide +kernel
@[simp high] theorem muldivtestIs_66 : muldivtestIs.getD 66 .bad = .ja 50 := by decide +kernel
@[simp high] theorem muldivtestIs_67 : muldivtestIs.getD 67 .bad = .alu true 0x10 1 (.reg 4) := by decide +kernel
@[simp high] theorem muldivtestIs_68 : muldivtestIs.getD 68 .bad = .alu true 0x40 3 (.imm 0x1) := by decide +kernel
@[simp high] theorem muldivtestIs_69 : muldivtestIs.getD 69 .bad = .alu true 0x0 5 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem muldivtestIs_70 : muldivtestIs.getD 70 .bad = .ja 50 := by decide +kernel
@[simp high] theorem muldivtestIs_71 : muldivtestIs.getD 71 .bad = .alu true 0xb0 0 (.reg 1) := by decide +kernel
@[simp high] theorem muldivtestIs_72 : muldivtestIs.getD 72 .bad = .exit := by decide +kernel
@[simp high] theorem muldivtestIs_73 : muldivtestIs.getD 73 .bad = .alu true 0xb0 6 (.reg 3) := by decide +kernel
@[simp high] theorem muldivtestIs_74 : muldivtestIs.getD 74 .bad = .alu true 0xb0 7 (.reg 4) := by decide +kernel
@[simp high] theorem muldivtestIs_75 : muldivtestIs.getD 75 .bad = .alu false 0xb0 5 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem muldivtestIs_76 : muldivtestIs.getD 76 .bad = .alu true 0xb0 3 (.reg 1) := by decide +kernel
@[simp high] theorem muldivtestIs_77 : muldivtestIs.getD 77 .bad = .alu true 0x50 3 (.reg 5) := by decide +kernel
@[simp high] theorem muldivtestIs_78 : muldivtestIs.getD 78 .bad = .alu true 0x70 1 (.imm 0x20) := by decide +kernel
@[simp high] theorem muldivtestIs_79 : muldivtestIs.getD 79 .bad = .alu true 0xb0 4 (.reg 2) := by decide +kernel
@[simp high] theorem muldivtestIs_80 : muldivtestIs.getD 80 .bad = .alu true 0x50 4 (.reg 5) := by decide +kernel
@[simp high] theorem muldivtestIs_81 : muldivtestIs.getD 81 .bad = .alu true 0x70 2 (.imm 0x20) := by decide +kernel
@[simp high] theorem muldivtestIs_82 : muldivtestIs.getD 82 .bad = .alu true 0xb0 8 (.reg 3) := by decide +kernel
@[simp high] theorem muldivtestIs_83 : muldivtestIs.getD 83 .bad = .alu true 0x20 8 (.reg 4) := by decide +kernel
@[simp high] theorem muldivtestIs_84 : muldivtestIs.getD 84 .bad = .alu true 0x20 3 (.reg 2) := by decide +kernel
@[simp high] theorem muldivtestIs_85 : muldivtestIs.getD 85 .bad = .alu true 0x20 4 (.reg 1) := by decide +kernel
@[simp high] theorem muldivtestIs_86 : muldivtestIs.getD 86 .bad = .alu true 0x20 1 (.reg 2) := by decide +kernel
@[simp high] theorem muldivtestIs_87 : muldivtestIs.getD 87 .bad = .alu true 0xb0 2 (.reg 8) := by decide +kernel
@[simp high] theorem muldivtestIs_88 : muldivtestIs.getD 88 .bad = .alu true 0x70 2 (.imm 0x20) := by decide +kernel
@[simp high] theorem muldivtestIs_89 : muldivtestIs.getD 89 .bad = .alu true 0xb0 9 (.reg 3) := by decide +kernel
@[simp high] theorem muldivtestIs_90 : muldivtestIs.getD 90 .bad = .alu true 0x50 9 (.reg 5) := by decide +kernel
@[simp high] theorem muldivtestIs_91 : muldivtestIs.getD 91 .bad = .alu true 0x0 2 (.reg 9) := by decide +kernel
@[simp high] theorem muldivtestIs_92 : muldivtestIs.getD 92 .bad = .alu true 0xb0 9 (.reg 4) := by decide +kernel
@[simp high] theorem muldivtestIs_93 : muldivtestIs.getD 93 .bad = .alu true 0x50 9 (.reg 5) := by decide +kernel
@[simp high] theorem muldivtestIs_94 : muldivtestIs.getD 94 .bad = .alu true 0x0 2 (.reg 9) := by decide +kernel
@[simp high] theorem muldivtestIs_95 : muldivtestIs.getD 95 .bad = .alu true 0x50 8 (.reg 5) := by decide +kernel
@[simp high] theorem muldivtestIs_96 : muldivtestIs.getD 96 .bad = .alu true 0xb0 9 (.reg 2) := by decide +kernel
@[simp high] theorem muldivtestIs_97 : muldivtestIs.getD 97 .bad = .alu true 0x60 9 (.imm 0x20) := by decide +kernel
@[simp high] theorem muldivtestIs_98 : muldivtestIs.getD 98 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem muldivtestIs_99 : muldivtestIs.getD 99 .bad = .alu true 0x70 3 (.imm 0x20) := by decide +kernel
@[simp high] theorem muldivtestIs_100 : muldivtestIs.getD 100 .bad = .alu true 0x0 1 (.reg 3) := by decide +kernel
@[simp high] theorem muldivtestIs_101 : muldivtestIs.getD 101 .bad = .alu true 0x70 4 (.imm 0x20) := by decide +kernel
@[simp high] theorem muldivtestIs_102 : muldivtestIs.getD 102 .bad = .alu true 0x0 1 (.reg 4) := by decide +kernel
@[simp high] theorem muldivtestIs_103 : muldivtestIs.getD 103 .bad = .alu true 0x70 2 (.imm 0x20) := by decide +kernel
@[simp high] theorem muldivtestIs_104 : muldivtestIs.getD 104 .bad = .alu true 0x0 1 (.reg 2) := by decide +kernel
@[simp high] theorem muldivtestIs_105 : muldivtestIs.getD 105 .bad = .jmp true 0x10 1 (.imm 0x0) 119 := by decide +kernel
@[simp high] theorem muldivtestIs_106 : muldivtestIs.getD 106 .bad = .jmp true 0xa0 1 (.reg 6) 110 := by decide +kernel
@[simp high] theorem muldivtestIs_107 : muldivtestIs.getD 107 .bad = .lddw 0 0x1800000000 := by decide +kernel
@[simp high] theorem muldivtestIs_108 : muldivtestIs.getD 108 .bad = .bad := by decide +kernel
@[simp high] theorem muldivtestIs_109 : muldivtestIs.getD 109 .bad = .exit := by decide +kernel
@[simp high] theorem muldivtestIs_110 : muldivtestIs.getD 110 .bad = .alu true 0xb0 2 (.reg 8) := by decide +kernel
@[simp high] theorem muldivtestIs_111 : muldivtestIs.getD 111 .bad = .alu true 0xb0 3 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_112 : muldivtestIs.getD 112 .bad = .alu true 0xb0 4 (.reg 6) := by decide +kernel
@[simp high] theorem muldivtestIs_113 : muldivtestIs.getD 113 .bad = .alu true 0xb0 5 (.imm 0x40) := by decide +kernel
@[simp high] theorem muldivtestIs_114 : muldivtestIs.getD 114 .bad = .call 50 := by decide +kernel
@[simp high] theorem muldivtestIs_115 : muldivtestIs.getD 115 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem muldivtestIs_116 : muldivtestIs.getD 116 .bad = .store 8 7 (.reg 1) 0x0 := by decide +kernel
@[simp high] theorem muldivtestIs_117 : muldivtestIs.getD 117 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_118 : muldivtestIs.getD 118 .bad = .exit := by decide +kernel
@[simp high] theorem muldivtestIs_119 : muldivtestIs.getD 119 .bad = .jmp true 0x10 6 (.imm 0x0) 122 := by decide +kernel
@[simp high] theorem muldivtestIs_120 : muldivtestIs.getD 120 .bad = .alu true 0x30 8 (.reg 6) := by decide +kernel
@[simp high] theorem muldivtestIs_121 : muldivtestIs.getD 121 .bad = .ja 123 := by decide +kernel
@[simp high] theorem muldivtestIs_122 : muldivtestIs.getD 122 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_123 : muldivtestIs.getD 123 .bad = .store 8 7 (.reg 8) 0x0 := by decide +kernel
@[simp high] theorem muldivtestIs_124 : muldivtestIs.getD 124 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem muldivtestIs_125 : muldivtestIs.getD 125 .bad = .exit := by decide +kernel

end Spec.Built
