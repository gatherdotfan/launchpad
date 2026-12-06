import Spec.Sbpf

/-! walktest.so: the build the theorems about `walktest` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def walktest : Prog where
  code := #[
    0x0000000000001679, 0x00000004002806a5, 0x0000000800000107, 0x0000002900001085, 
    0x00000000000001bf, 0x0000002700001085, 0x00000000000001bf, 0x0000002500001085, 
    0x00000000000007bf, 0x00000000000071bf, 0x0000002200001085, 0x00000000000001bf, 
    0xfffffffc00000607, 0x00000000000068bf, 0x00000000000016bf, 0x0000000000060815, 
    0x00000000000061bf, 0x0000001b00001085, 0x00000000000001bf, 0xffffffff00000807, 
    0x00000000000016bf, 0x00000000fff90005, 0x0000000000006179, 0x00000008000f01a5, 
    0x0000000000086179, 0x0000000000027271, 0x0000000000090215, 0x0000000000487279, 
    0x000000000000210f, 0x00000000000312bd, 0x0000000000000018, 0x0000001800000000, 
    0x0000000000000095, 0x000000000048177b, 0x00000000000000b7, 0x0000000000000095, 
    0x0000000000000018, 0x0000000400000000, 0x0000000000000095, 0x0000000000000018, 
    0x0000000300000000, 0x0000000000000095, 0x0000000000000018, 0x0000000b00000000, 
    0x0000000000000095, 0x0000000000001271, 0x000000ff00040215, 0x00000000000012bf, 
    0x0000000800000207, 0x00000000000020bf, 0x0000000000000095, 0x0000000000501279, 
    0x0000286700000207, 0xfffffff800000257, 0x000000000000210f, 0x00000000000010bf, 
    0x0000000000000095]
  ro := ⟨#[]⟩
  entry := 0

@[simp] theorem walktest_entry : walktest.entry = 0 := rfl

/-- The decoded instructions. -/
def walktestIs : Array Insn := #[
    .load 8 6 1 0x0,
    .jmp true 0xa0 6 (.imm 0x4) 42,
    .alu true 0x0 1 (.imm 0x8),
    .call 45,
    .alu true 0xb0 1 (.reg 0),
    .call 45,
    .alu true 0xb0 1 (.reg 0),
    .call 45,
    .alu true 0xb0 7 (.reg 0),
    .alu true 0xb0 1 (.reg 7),
    .call 45,
    .alu true 0xb0 1 (.reg 0),
    .alu true 0x0 6 (.imm 0xfffffffffffffffc),
    .alu true 0xb0 8 (.reg 6),
    .alu true 0xb0 6 (.reg 1),
    .jmp true 0x10 8 (.imm 0x0) 22,
    .alu true 0xb0 1 (.reg 6),
    .call 45,
    .alu true 0xb0 1 (.reg 0),
    .alu true 0x0 8 (.imm 0xffffffffffffffff),
    .alu true 0xb0 6 (.reg 1),
    .ja 15,
    .load 8 1 6 0x0,
    .jmp true 0xa0 1 (.imm 0x8) 39,
    .load 8 1 6 0x8,
    .load 1 2 7 0x2,
    .jmp true 0x10 2 (.imm 0x0) 36,
    .load 8 2 7 0x48,
    .alu true 0x0 1 (.reg 2),
    .jmp true 0xb0 2 (.reg 1) 33,
    .lddw 0 0x1800000000,
    .bad,
    .exit,
    .store 8 7 (.reg 1) 0x48,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .lddw 0 0x400000000,
    .bad,
    .exit,
    .lddw 0 0x300000000,
    .bad,
    .exit,
    .lddw 0 0xb00000000,
    .bad,
    .exit,
    .load 1 2 1 0x0,
    .jmp true 0x10 2 (.imm 0xff) 51,
    .alu true 0xb0 2 (.reg 1),
    .alu true 0x0 2 (.imm 0x8),
    .alu true 0xb0 0 (.reg 2),
    .exit,
    .load 8 2 1 0x50,
    .alu true 0x0 2 (.imm 0x2867),
    .alu true 0x50 2 (.imm 0xfffffffffffffff8),
    .alu true 0x0 1 (.reg 2),
    .alu true 0xb0 0 (.reg 1),
    .exit]

/-- The words decode to them (checked by evaluation). -/
theorem walktest_insns : walktest.insns = walktestIs := by decide +kernel

/-! Each instruction, for `simp` to find by its index. -/
@[simp high] theorem walktestIs_0 : walktestIs.getD 0 .bad = .load 8 6 1 0x0 := by decide +kernel
@[simp high] theorem walktestIs_1 : walktestIs.getD 1 .bad = .jmp true 0xa0 6 (.imm 0x4) 42 := by decide +kernel
@[simp high] theorem walktestIs_2 : walktestIs.getD 2 .bad = .alu true 0x0 1 (.imm 0x8) := by decide +kernel
@[simp high] theorem walktestIs_3 : walktestIs.getD 3 .bad = .call 45 := by decide +kernel
@[simp high] theorem walktestIs_4 : walktestIs.getD 4 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem walktestIs_5 : walktestIs.getD 5 .bad = .call 45 := by decide +kernel
@[simp high] theorem walktestIs_6 : walktestIs.getD 6 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem walktestIs_7 : walktestIs.getD 7 .bad = .call 45 := by decide +kernel
@[simp high] theorem walktestIs_8 : walktestIs.getD 8 .bad = .alu true 0xb0 7 (.reg 0) := by decide +kernel
@[simp high] theorem walktestIs_9 : walktestIs.getD 9 .bad = .alu true 0xb0 1 (.reg 7) := by decide +kernel
@[simp high] theorem walktestIs_10 : walktestIs.getD 10 .bad = .call 45 := by decide +kernel
@[simp high] theorem walktestIs_11 : walktestIs.getD 11 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem walktestIs_12 : walktestIs.getD 12 .bad = .alu true 0x0 6 (.imm 0xfffffffffffffffc) := by decide +kernel
@[simp high] theorem walktestIs_13 : walktestIs.getD 13 .bad = .alu true 0xb0 8 (.reg 6) := by decide +kernel
@[simp high] theorem walktestIs_14 : walktestIs.getD 14 .bad = .alu true 0xb0 6 (.reg 1) := by decide +kernel
@[simp high] theorem walktestIs_15 : walktestIs.getD 15 .bad = .jmp true 0x10 8 (.imm 0x0) 22 := by decide +kernel
@[simp high] theorem walktestIs_16 : walktestIs.getD 16 .bad = .alu true 0xb0 1 (.reg 6) := by decide +kernel
@[simp high] theorem walktestIs_17 : walktestIs.getD 17 .bad = .call 45 := by decide +kernel
@[simp high] theorem walktestIs_18 : walktestIs.getD 18 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem walktestIs_19 : walktestIs.getD 19 .bad = .alu true 0x0 8 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem walktestIs_20 : walktestIs.getD 20 .bad = .alu true 0xb0 6 (.reg 1) := by decide +kernel
@[simp high] theorem walktestIs_21 : walktestIs.getD 21 .bad = .ja 15 := by decide +kernel
@[simp high] theorem walktestIs_22 : walktestIs.getD 22 .bad = .load 8 1 6 0x0 := by decide +kernel
@[simp high] theorem walktestIs_23 : walktestIs.getD 23 .bad = .jmp true 0xa0 1 (.imm 0x8) 39 := by decide +kernel
@[simp high] theorem walktestIs_24 : walktestIs.getD 24 .bad = .load 8 1 6 0x8 := by decide +kernel
@[simp high] theorem walktestIs_25 : walktestIs.getD 25 .bad = .load 1 2 7 0x2 := by decide +kernel
@[simp high] theorem walktestIs_26 : walktestIs.getD 26 .bad = .jmp true 0x10 2 (.imm 0x0) 36 := by decide +kernel
@[simp high] theorem walktestIs_27 : walktestIs.getD 27 .bad = .load 8 2 7 0x48 := by decide +kernel
@[simp high] theorem walktestIs_28 : walktestIs.getD 28 .bad = .alu true 0x0 1 (.reg 2) := by decide +kernel
@[simp high] theorem walktestIs_29 : walktestIs.getD 29 .bad = .jmp true 0xb0 2 (.reg 1) 33 := by decide +kernel
@[simp high] theorem walktestIs_30 : walktestIs.getD 30 .bad = .lddw 0 0x1800000000 := by decide +kernel
@[simp high] theorem walktestIs_31 : walktestIs.getD 31 .bad = .bad := by decide +kernel
@[simp high] theorem walktestIs_32 : walktestIs.getD 32 .bad = .exit := by decide +kernel
@[simp high] theorem walktestIs_33 : walktestIs.getD 33 .bad = .store 8 7 (.reg 1) 0x48 := by decide +kernel
@[simp high] theorem walktestIs_34 : walktestIs.getD 34 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem walktestIs_35 : walktestIs.getD 35 .bad = .exit := by decide +kernel
@[simp high] theorem walktestIs_36 : walktestIs.getD 36 .bad = .lddw 0 0x400000000 := by decide +kernel
@[simp high] theorem walktestIs_37 : walktestIs.getD 37 .bad = .bad := by decide +kernel
@[simp high] theorem walktestIs_38 : walktestIs.getD 38 .bad = .exit := by decide +kernel
@[simp high] theorem walktestIs_39 : walktestIs.getD 39 .bad = .lddw 0 0x300000000 := by decide +kernel
@[simp high] theorem walktestIs_40 : walktestIs.getD 40 .bad = .bad := by decide +kernel
@[simp high] theorem walktestIs_41 : walktestIs.getD 41 .bad = .exit := by decide +kernel
@[simp high] theorem walktestIs_42 : walktestIs.getD 42 .bad = .lddw 0 0xb00000000 := by decide +kernel
@[simp high] theorem walktestIs_43 : walktestIs.getD 43 .bad = .bad := by decide +kernel
@[simp high] theorem walktestIs_44 : walktestIs.getD 44 .bad = .exit := by decide +kernel
@[simp high] theorem walktestIs_45 : walktestIs.getD 45 .bad = .load 1 2 1 0x0 := by decide +kernel
@[simp high] theorem walktestIs_46 : walktestIs.getD 46 .bad = .jmp true 0x10 2 (.imm 0xff) 51 := by decide +kernel
@[simp high] theorem walktestIs_47 : walktestIs.getD 47 .bad = .alu true 0xb0 2 (.reg 1) := by decide +kernel
@[simp high] theorem walktestIs_48 : walktestIs.getD 48 .bad = .alu true 0x0 2 (.imm 0x8) := by decide +kernel
@[simp high] theorem walktestIs_49 : walktestIs.getD 49 .bad = .alu true 0xb0 0 (.reg 2) := by decide +kernel
@[simp high] theorem walktestIs_50 : walktestIs.getD 50 .bad = .exit := by decide +kernel
@[simp high] theorem walktestIs_51 : walktestIs.getD 51 .bad = .load 8 2 1 0x50 := by decide +kernel
@[simp high] theorem walktestIs_52 : walktestIs.getD 52 .bad = .alu true 0x0 2 (.imm 0x2867) := by decide +kernel
@[simp high] theorem walktestIs_53 : walktestIs.getD 53 .bad = .alu true 0x50 2 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem walktestIs_54 : walktestIs.getD 54 .bad = .alu true 0x0 1 (.reg 2) := by decide +kernel
@[simp high] theorem walktestIs_55 : walktestIs.getD 55 .bad = .alu true 0xb0 0 (.reg 1) := by decide +kernel
@[simp high] theorem walktestIs_56 : walktestIs.getD 56 .bad = .exit := by decide +kernel

end Spec.Built
