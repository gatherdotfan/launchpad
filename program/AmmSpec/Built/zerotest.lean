import Spec.Sbpf

/-! zerotest.so: the build the theorems about `zerotest` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def zerotest : Prog where
  code := #[
    0x00000000000016bf, 0x0000000000006179, 0x00000001002c01a5, 0x00000000000062bf, 
    0x0000000800000207, 0x0000000000086371, 0x000000ff00030315, 0x00000000000063bf, 
    0x0000001000000307, 0x0000000000050005, 0x0000000000586379, 0x0000286700000307, 
    0xfffffff800000357, 0x000000000000320f, 0x00000000000023bf, 0xffffffff00000107, 
    0x00000000000d0115, 0x0000000000003271, 0x000000ff00030215, 0x00000000000032bf, 
    0x0000000800000207, 0x0000000000050005, 0x0000000000503279, 0x0000286700000207, 
    0xfffffff800000257, 0x000000000000230f, 0x00000000000032bf, 0xffffffff00000107, 
    0x00000000000023bf, 0x00000000fff20005, 0x00000000000a6171, 0x00000000000c0115, 
    0x0000000000586179, 0x00000008000a01a5, 0x00000000000062bf, 0x0000006000000207, 
    0x00000000000013bf, 0x0000000300000377, 0x00000000000021bf, 0x00000000000002b7, 
    0x0000000900001085, 0x000000070060067a, 0x00000000000000b7, 0x0000000000000095, 
    0x0000000000000018, 0x0000000400000000, 0x0000000000000095, 0x0000000000000018, 
    0x0000000b00000000, 0x0000000000000095, 0x0000000000060315, 0x00000000000014bf, 
    0x000000000000240f, 0x000000000000047a, 0x0000000800000207, 0xffffffff00000307, 
    0x00000000fff90005, 0x00000000000000b7, 0x0000000000000095]
  ro := ⟨#[]⟩
  entry := 0

@[simp] theorem zerotest_entry : zerotest.entry = 0 := rfl

/-- The decoded instructions. -/
def zerotestIs : Array Insn := #[
    .alu true 0xb0 6 (.reg 1),
    .load 8 1 6 0x0,
    .jmp true 0xa0 1 (.imm 0x1) 47,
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
    .jmp true 0x10 1 (.imm 0x0) 30,
    .load 1 2 3 0x0,
    .jmp true 0x10 2 (.imm 0xff) 22,
    .alu true 0xb0 2 (.reg 3),
    .alu true 0x0 2 (.imm 0x8),
    .ja 27,
    .load 8 2 3 0x50,
    .alu true 0x0 2 (.imm 0x2867),
    .alu true 0x50 2 (.imm 0xfffffffffffffff8),
    .alu true 0x0 3 (.reg 2),
    .alu true 0xb0 2 (.reg 3),
    .alu true 0x0 1 (.imm 0xffffffffffffffff),
    .alu true 0xb0 3 (.reg 2),
    .ja 16,
    .load 1 1 6 0xa,
    .jmp true 0x10 1 (.imm 0x0) 44,
    .load 8 1 6 0x58,
    .jmp true 0xa0 1 (.imm 0x8) 44,
    .alu true 0xb0 2 (.reg 6),
    .alu true 0x0 2 (.imm 0x60),
    .alu true 0xb0 3 (.reg 1),
    .alu true 0x70 3 (.imm 0x3),
    .alu true 0xb0 1 (.reg 2),
    .alu true 0xb0 2 (.imm 0x0),
    .call 50,
    .store 8 6 (.imm 0x7) 0x60,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .lddw 0 0x400000000,
    .bad,
    .exit,
    .lddw 0 0xb00000000,
    .bad,
    .exit,
    .jmp true 0x10 3 (.imm 0x0) 57,
    .alu true 0xb0 4 (.reg 1),
    .alu true 0x0 4 (.reg 2),
    .store 8 4 (.imm 0x0) 0x0,
    .alu true 0x0 2 (.imm 0x8),
    .alu true 0x0 3 (.imm 0xffffffffffffffff),
    .ja 50,
    .alu true 0xb0 0 (.imm 0x0),
    .exit]

/-- The words decode to them (checked by evaluation). -/
theorem zerotest_insns : zerotest.insns = zerotestIs := by decide +kernel

/-! Each instruction, for `simp` to find by its index. -/
@[simp high] theorem zerotestIs_0 : zerotestIs.getD 0 .bad = .alu true 0xb0 6 (.reg 1) := by decide +kernel
@[simp high] theorem zerotestIs_1 : zerotestIs.getD 1 .bad = .load 8 1 6 0x0 := by decide +kernel
@[simp high] theorem zerotestIs_2 : zerotestIs.getD 2 .bad = .jmp true 0xa0 1 (.imm 0x1) 47 := by decide +kernel
@[simp high] theorem zerotestIs_3 : zerotestIs.getD 3 .bad = .alu true 0xb0 2 (.reg 6) := by decide +kernel
@[simp high] theorem zerotestIs_4 : zerotestIs.getD 4 .bad = .alu true 0x0 2 (.imm 0x8) := by decide +kernel
@[simp high] theorem zerotestIs_5 : zerotestIs.getD 5 .bad = .load 1 3 6 0x8 := by decide +kernel
@[simp high] theorem zerotestIs_6 : zerotestIs.getD 6 .bad = .jmp true 0x10 3 (.imm 0xff) 10 := by decide +kernel
@[simp high] theorem zerotestIs_7 : zerotestIs.getD 7 .bad = .alu true 0xb0 3 (.reg 6) := by decide +kernel
@[simp high] theorem zerotestIs_8 : zerotestIs.getD 8 .bad = .alu true 0x0 3 (.imm 0x10) := by decide +kernel
@[simp high] theorem zerotestIs_9 : zerotestIs.getD 9 .bad = .ja 15 := by decide +kernel
@[simp high] theorem zerotestIs_10 : zerotestIs.getD 10 .bad = .load 8 3 6 0x58 := by decide +kernel
@[simp high] theorem zerotestIs_11 : zerotestIs.getD 11 .bad = .alu true 0x0 3 (.imm 0x2867) := by decide +kernel
@[simp high] theorem zerotestIs_12 : zerotestIs.getD 12 .bad = .alu true 0x50 3 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem zerotestIs_13 : zerotestIs.getD 13 .bad = .alu true 0x0 2 (.reg 3) := by decide +kernel
@[simp high] theorem zerotestIs_14 : zerotestIs.getD 14 .bad = .alu true 0xb0 3 (.reg 2) := by decide +kernel
@[simp high] theorem zerotestIs_15 : zerotestIs.getD 15 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem zerotestIs_16 : zerotestIs.getD 16 .bad = .jmp true 0x10 1 (.imm 0x0) 30 := by decide +kernel
@[simp high] theorem zerotestIs_17 : zerotestIs.getD 17 .bad = .load 1 2 3 0x0 := by decide +kernel
@[simp high] theorem zerotestIs_18 : zerotestIs.getD 18 .bad = .jmp true 0x10 2 (.imm 0xff) 22 := by decide +kernel
@[simp high] theorem zerotestIs_19 : zerotestIs.getD 19 .bad = .alu true 0xb0 2 (.reg 3) := by decide +kernel
@[simp high] theorem zerotestIs_20 : zerotestIs.getD 20 .bad = .alu true 0x0 2 (.imm 0x8) := by decide +kernel
@[simp high] theorem zerotestIs_21 : zerotestIs.getD 21 .bad = .ja 27 := by decide +kernel
@[simp high] theorem zerotestIs_22 : zerotestIs.getD 22 .bad = .load 8 2 3 0x50 := by decide +kernel
@[simp high] theorem zerotestIs_23 : zerotestIs.getD 23 .bad = .alu true 0x0 2 (.imm 0x2867) := by decide +kernel
@[simp high] theorem zerotestIs_24 : zerotestIs.getD 24 .bad = .alu true 0x50 2 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem zerotestIs_25 : zerotestIs.getD 25 .bad = .alu true 0x0 3 (.reg 2) := by decide +kernel
@[simp high] theorem zerotestIs_26 : zerotestIs.getD 26 .bad = .alu true 0xb0 2 (.reg 3) := by decide +kernel
@[simp high] theorem zerotestIs_27 : zerotestIs.getD 27 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem zerotestIs_28 : zerotestIs.getD 28 .bad = .alu true 0xb0 3 (.reg 2) := by decide +kernel
@[simp high] theorem zerotestIs_29 : zerotestIs.getD 29 .bad = .ja 16 := by decide +kernel
@[simp high] theorem zerotestIs_30 : zerotestIs.getD 30 .bad = .load 1 1 6 0xa := by decide +kernel
@[simp high] theorem zerotestIs_31 : zerotestIs.getD 31 .bad = .jmp true 0x10 1 (.imm 0x0) 44 := by decide +kernel
@[simp high] theorem zerotestIs_32 : zerotestIs.getD 32 .bad = .load 8 1 6 0x58 := by decide +kernel
@[simp high] theorem zerotestIs_33 : zerotestIs.getD 33 .bad = .jmp true 0xa0 1 (.imm 0x8) 44 := by decide +kernel
@[simp high] theorem zerotestIs_34 : zerotestIs.getD 34 .bad = .alu true 0xb0 2 (.reg 6) := by decide +kernel
@[simp high] theorem zerotestIs_35 : zerotestIs.getD 35 .bad = .alu true 0x0 2 (.imm 0x60) := by decide +kernel
@[simp high] theorem zerotestIs_36 : zerotestIs.getD 36 .bad = .alu true 0xb0 3 (.reg 1) := by decide +kernel
@[simp high] theorem zerotestIs_37 : zerotestIs.getD 37 .bad = .alu true 0x70 3 (.imm 0x3) := by decide +kernel
@[simp high] theorem zerotestIs_38 : zerotestIs.getD 38 .bad = .alu true 0xb0 1 (.reg 2) := by decide +kernel
@[simp high] theorem zerotestIs_39 : zerotestIs.getD 39 .bad = .alu true 0xb0 2 (.imm 0x0) := by decide +kernel
@[simp high] theorem zerotestIs_40 : zerotestIs.getD 40 .bad = .call 50 := by decide +kernel
@[simp high] theorem zerotestIs_41 : zerotestIs.getD 41 .bad = .store 8 6 (.imm 0x7) 0x60 := by decide +kernel
@[simp high] theorem zerotestIs_42 : zerotestIs.getD 42 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem zerotestIs_43 : zerotestIs.getD 43 .bad = .exit := by decide +kernel
@[simp high] theorem zerotestIs_44 : zerotestIs.getD 44 .bad = .lddw 0 0x400000000 := by decide +kernel
@[simp high] theorem zerotestIs_45 : zerotestIs.getD 45 .bad = .bad := by decide +kernel
@[simp high] theorem zerotestIs_46 : zerotestIs.getD 46 .bad = .exit := by decide +kernel
@[simp high] theorem zerotestIs_47 : zerotestIs.getD 47 .bad = .lddw 0 0xb00000000 := by decide +kernel
@[simp high] theorem zerotestIs_48 : zerotestIs.getD 48 .bad = .bad := by decide +kernel
@[simp high] theorem zerotestIs_49 : zerotestIs.getD 49 .bad = .exit := by decide +kernel
@[simp high] theorem zerotestIs_50 : zerotestIs.getD 50 .bad = .jmp true 0x10 3 (.imm 0x0) 57 := by decide +kernel
@[simp high] theorem zerotestIs_51 : zerotestIs.getD 51 .bad = .alu true 0xb0 4 (.reg 1) := by decide +kernel
@[simp high] theorem zerotestIs_52 : zerotestIs.getD 52 .bad = .alu true 0x0 4 (.reg 2) := by decide +kernel
@[simp high] theorem zerotestIs_53 : zerotestIs.getD 53 .bad = .store 8 4 (.imm 0x0) 0x0 := by decide +kernel
@[simp high] theorem zerotestIs_54 : zerotestIs.getD 54 .bad = .alu true 0x0 2 (.imm 0x8) := by decide +kernel
@[simp high] theorem zerotestIs_55 : zerotestIs.getD 55 .bad = .alu true 0x0 3 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem zerotestIs_56 : zerotestIs.getD 56 .bad = .ja 50 := by decide +kernel
@[simp high] theorem zerotestIs_57 : zerotestIs.getD 57 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem zerotestIs_58 : zerotestIs.getD 58 .bad = .exit := by decide +kernel

end Spec.Built
