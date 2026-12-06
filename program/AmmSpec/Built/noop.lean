import Spec.Sbpf

/-! noop.so: the build the theorems about `noop` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def noop : Prog where
  code := #[
    0x00000000000000b7, 0x0000000000000095]
  ro := ⟨#[]⟩
  entry := 0

@[simp] theorem noop_entry : noop.entry = 0 := rfl

/-- The decoded instructions. -/
def noopIs : Array Insn := #[
    .alu true 0xb0 0 (.imm 0x0),
    .exit]

/-- The words decode to them (checked by evaluation). -/
theorem noop_insns : noop.insns = noopIs := by decide +kernel

/-! Each instruction, for `simp` to find by its index. -/
@[simp high] theorem noopIs_0 : noopIs.getD 0 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem noopIs_1 : noopIs.getD 1 .bad = .exit := by decide +kernel

end Spec.Built
