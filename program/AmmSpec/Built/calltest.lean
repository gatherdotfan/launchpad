import Spec.Sbpf

/-! calltest.so: the build the theorems about `calltest` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def calltest : Prog where
  code := #[
    0x00000000000016bf, 0x0000000000606179, 0x0000000400001085, 0x00000000000001bf, 
    0x000000000060167b, 0x00000000000000b7, 0x0000000000000095, 0x00000000fff01a7b, 
    0x0000000100000107, 0x00000000fff81a7b, 0x00000000fff0a279, 0x000000000000120f, 
    0x00000000000020bf, 0x0000000000000095]
  ro := ⟨#[]⟩
  entry := 0

@[simp] theorem calltest_entry : calltest.entry = 0 := rfl

/-- The decoded instructions. -/
def calltestIs : Array Insn := #[
    .alu true 0xb0 6 (.reg 1),
    .load 8 1 6 0x60,
    .call 7,
    .alu true 0xb0 1 (.reg 0),
    .store 8 6 (.reg 1) 0x60,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .store 8 10 (.reg 1) 0xfffffffffffffff0,
    .alu true 0x0 1 (.imm 0x1),
    .store 8 10 (.reg 1) 0xfffffffffffffff8,
    .load 8 2 10 0xfffffffffffffff0,
    .alu true 0x0 2 (.reg 1),
    .alu true 0xb0 0 (.reg 2),
    .exit]

/-- The words decode to them (checked by evaluation). -/
theorem calltest_insns : calltest.insns = calltestIs := by decide +kernel

/-! Each instruction, for `simp` to find by its index. -/
@[simp high] theorem calltestIs_0 : calltestIs.getD 0 .bad = .alu true 0xb0 6 (.reg 1) := by decide +kernel
@[simp high] theorem calltestIs_1 : calltestIs.getD 1 .bad = .load 8 1 6 0x60 := by decide +kernel
@[simp high] theorem calltestIs_2 : calltestIs.getD 2 .bad = .call 7 := by decide +kernel
@[simp high] theorem calltestIs_3 : calltestIs.getD 3 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem calltestIs_4 : calltestIs.getD 4 .bad = .store 8 6 (.reg 1) 0x60 := by decide +kernel
@[simp high] theorem calltestIs_5 : calltestIs.getD 5 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem calltestIs_6 : calltestIs.getD 6 .bad = .exit := by decide +kernel
@[simp high] theorem calltestIs_7 : calltestIs.getD 7 .bad = .store 8 10 (.reg 1) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem calltestIs_8 : calltestIs.getD 8 .bad = .alu true 0x0 1 (.imm 0x1) := by decide +kernel
@[simp high] theorem calltestIs_9 : calltestIs.getD 9 .bad = .store 8 10 (.reg 1) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem calltestIs_10 : calltestIs.getD 10 .bad = .load 8 2 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem calltestIs_11 : calltestIs.getD 11 .bad = .alu true 0x0 2 (.reg 1) := by decide +kernel
@[simp high] theorem calltestIs_12 : calltestIs.getD 12 .bad = .alu true 0xb0 0 (.reg 2) := by decide +kernel
@[simp high] theorem calltestIs_13 : calltestIs.getD 13 .bad = .exit := by decide +kernel

end Spec.Built
