import Spec.Sbpf

/-! vault.so: the build the theorems about `vault` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def vault : Prog where
  code := #[
    0x0000000000001279, 0x0000000300b002a5, 0x00000000000013bf, 0x0000000800000307, 
    0x0000000000081471, 0x000000ff00030415, 0x00000000000014bf, 0x0000001000000407, 
    0x0000000000050005, 0x0000000000581479, 0x0000286700000407, 0xfffffff800000457, 
    0x000000000000430f, 0x00000000000034bf, 0x0000000000004371, 0x000000ff00030315, 
    0x00000000000043bf, 0x0000000800000307, 0x0000000000040005, 0x0000000000504379, 
    0x0000286700000307, 0xfffffff800000357, 0x000000000000430f, 0x0000000000003571, 
    0x000000ff00030515, 0x00000000000035bf, 0x0000000800000507, 0x0000000000040005, 
    0x0000000000503579, 0x0000286700000507, 0xfffffff800000557, 0x000000000000350f, 
    0xfffffffd00000207, 0x00000000000c0215, 0x0000000000005671, 0x000000ff00030615, 
    0x00000000000056bf, 0x0000000800000607, 0x0000000000040005, 0x0000000000505679, 
    0x0000286700000607, 0xfffffff800000657, 0x000000000000560f, 0xffffffff00000207, 
    0x00000000000065bf, 0x00000000fff30005, 0x0000000000005279, 0x0000000000091671, 
    0x00000000007e0615, 0x0000000000024671, 0x0000000000790615, 0x0000000000023671, 
    0x0000000000030655, 0x0000000000000118, 0x0000000400000000, 0x0000000000720005, 
    0x00000000000056bf, 0x0000000800000607, 0x000000000000260f, 0x0000000000284779, 
    0x0000000000006879, 0x00000001000009b7, 0x000000000001871d, 0x00000000000009b7, 
    0x000000000011875d, 0x0000000000304779, 0x0000000000086879, 0x000000000002871d, 
    0x00000000000009b7, 0x00000000000c0005, 0x0000000000384779, 0x0000000000106879, 
    0x000000000002871d, 0x00000000000009b7, 0x0000000000070005, 0x0000000000404779, 
    0x0000000000186679, 0x00000001000000b7, 0x000000000001671d, 0x00000000000000b7, 
    0x00000000000006bf, 0x00000000000069bf, 0x0000000000030955, 0x0000000000000118, 
    0x0000001200000000, 0x0000000000540005, 0x0000000000084679, 0x0000000000083779, 
    0x00000001000008b7, 0x000000000001761d, 0x00000000000008b7, 0x000000000011765d, 
    0x0000000000104679, 0x0000000000103779, 0x000000000002761d, 0x00000000000008b7, 
    0x00000000000c0005, 0x0000000000184679, 0x0000000000183779, 0x000000000002761d, 
    0x00000000000008b7, 0x0000000000070005, 0x0000000000204679, 0x0000000000203779, 
    0x00000001000000b7, 0x000000000001761d, 0x00000000000000b7, 0x00000000000006bf, 
    0x00000000000068bf, 0x0000000000390855, 0x0000000000504679, 0x0000002000030615, 
    0x0000000000000118, 0x0000000400000000, 0x0000000000370005, 0x0000000000584679, 
    0x0000000000101779, 0x00000001000008b7, 0x000000000001761d, 0x00000000000008b7, 
    0x000000000011765d, 0x0000000000604679, 0x0000000000181779, 0x000000000002761d, 
    0x00000000000008b7, 0x00000000000c0005, 0x0000000000684679, 0x0000000000201779, 
    0x000000000002761d, 0x00000000000008b7, 0x0000000000070005, 0x0000000000704679, 
    0x0000000000281179, 0x00000001000000b7, 0x000000000001161d, 0x00000000000000b7, 
    0x00000000000001bf, 0x00000000000018bf, 0x0000000000030855, 0x0000000000000118, 
    0x0000001200000000, 0x00000000001c0005, 0x00000008001502a5, 0x0000000000085179, 
    0x0000000000484279, 0x00000000000f212d, 0x0000000000483579, 0x000000000000121f, 
    0x000000000000510f, 0x00000000000315bd, 0x0000000000000018, 0x0000001800000000, 
    0x0000000000000095, 0x000000000048247b, 0x000000000048137b, 0x0000000800000118, 
    0x0000000000000000, 0x0000001b000002b7, 0x207559bd00000085, 0x00000000000000b7, 
    0x0000000000000095, 0x0000000000000018, 0x0000000600000000, 0x0000000000000095, 
    0x0000000000000018, 0x0000000300000000, 0x0000000000000095, 0x0000000000000018, 
    0x0000000200000000, 0x0000000000000095, 0x00000000000010bf, 0x0000000000000095, 
    0x0000000000000018, 0x0000000400000000, 0x0000000000000095, 0x0000000000000018, 
    0x0000000800000000, 0x0000000000000095, 0x0000000000000018, 0x0000000b00000000, 
    0x0000000000000095]
  ro := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 108, 101, 97, 110, 45, 115, 118, 109, 58, 32, 118, 97, 117, 108, 116, 32, 116, 114, 97, 110, 115, 102, 101, 114, 32, 111, 107, 0, 0, 0, 0, 0]⟩
  entry := 0

@[simp] theorem vault_entry : vault.entry = 0 := rfl

/-- The decoded instructions. -/
def vaultIs : Array Insn := #[
    .load 8 2 1 0x0,
    .jmp true 0xa0 2 (.imm 0x3) 178,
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
    .load 1 3 4 0x0,
    .jmp true 0x10 3 (.imm 0xff) 19,
    .alu true 0xb0 3 (.reg 4),
    .alu true 0x0 3 (.imm 0x8),
    .ja 23,
    .load 8 3 4 0x50,
    .alu true 0x0 3 (.imm 0x2867),
    .alu true 0x50 3 (.imm 0xfffffffffffffff8),
    .alu true 0x0 3 (.reg 4),
    .load 1 5 3 0x0,
    .jmp true 0x10 5 (.imm 0xff) 28,
    .alu true 0xb0 5 (.reg 3),
    .alu true 0x0 5 (.imm 0x8),
    .ja 32,
    .load 8 5 3 0x50,
    .alu true 0x0 5 (.imm 0x2867),
    .alu true 0x50 5 (.imm 0xfffffffffffffff8),
    .alu true 0x0 5 (.reg 3),
    .alu true 0x0 2 (.imm 0xfffffffffffffffd),
    .jmp true 0x10 2 (.imm 0x0) 46,
    .load 1 6 5 0x0,
    .jmp true 0x10 6 (.imm 0xff) 39,
    .alu true 0xb0 6 (.reg 5),
    .alu true 0x0 6 (.imm 0x8),
    .ja 43,
    .load 8 6 5 0x50,
    .alu true 0x0 6 (.imm 0x2867),
    .alu true 0x50 6 (.imm 0xfffffffffffffff8),
    .alu true 0x0 6 (.reg 5),
    .alu true 0x0 2 (.imm 0xffffffffffffffff),
    .alu true 0xb0 5 (.reg 6),
    .ja 33,
    .load 8 2 5 0x0,
    .load 1 6 1 0x9,
    .jmp true 0x10 6 (.imm 0x0) 175,
    .load 1 6 4 0x2,
    .jmp true 0x10 6 (.imm 0x0) 172,
    .load 1 6 3 0x2,
    .jmp true 0x50 6 (.imm 0x0) 56,
    .lddw 1 0x400000000,
    .bad,
    .ja 170,
    .alu true 0xb0 6 (.reg 5),
    .alu true 0x0 6 (.imm 0x8),
    .alu true 0x0 6 (.reg 2),
    .load 8 7 4 0x28,
    .load 8 8 6 0x0,
    .alu true 0xb0 9 (.imm 0x1),
    .jmp true 0x10 7 (.reg 8) 64,
    .alu true 0xb0 9 (.imm 0x0),
    .jmp true 0x50 7 (.reg 8) 82,
    .load 8 7 4 0x30,
    .load 8 8 6 0x8,
    .jmp true 0x10 7 (.reg 8) 70,
    .alu true 0xb0 9 (.imm 0x0),
    .ja 82,
    .load 8 7 4 0x38,
    .load 8 8 6 0x10,
    .jmp true 0x10 7 (.reg 8) 75,
    .alu true 0xb0 9 (.imm 0x0),
    .ja 82,
    .load 8 7 4 0x40,
    .load 8 6 6 0x18,
    .alu true 0xb0 0 (.imm 0x1),
    .jmp true 0x10 7 (.reg 6) 80,
    .alu true 0xb0 0 (.imm 0x0),
    .alu true 0xb0 6 (.reg 0),
    .alu true 0xb0 9 (.reg 6),
    .jmp true 0x50 9 (.imm 0x0) 86,
    .lddw 1 0x1200000000,
    .bad,
    .ja 170,
    .load 8 6 4 0x8,
    .load 8 7 3 0x8,
    .alu true 0xb0 8 (.imm 0x1),
    .jmp true 0x10 6 (.reg 7) 91,
    .alu true 0xb0 8 (.imm 0x0),
    .jmp true 0x50 6 (.reg 7) 109,
    .load 8 6 4 0x10,
    .load 8 7 3 0x10,
    .jmp true 0x10 6 (.reg 7) 97,
    .alu true 0xb0 8 (.imm 0x0),
    .ja 109,
    .load 8 6 4 0x18,
    .load 8 7 3 0x18,
    .jmp true 0x10 6 (.reg 7) 102,
    .alu true 0xb0 8 (.imm 0x0),
    .ja 109,
    .load 8 6 4 0x20,
    .load 8 7 3 0x20,
    .alu true 0xb0 0 (.imm 0x1),
    .jmp true 0x10 6 (.reg 7) 107,
    .alu true 0xb0 0 (.imm 0x0),
    .alu true 0xb0 6 (.reg 0),
    .alu true 0xb0 8 (.reg 6),
    .jmp true 0x50 8 (.imm 0x0) 167,
    .load 8 6 4 0x50,
    .jmp true 0x10 6 (.imm 0x20) 115,
    .lddw 1 0x400000000,
    .bad,
    .ja 170,
    .load 8 6 4 0x58,
    .load 8 7 1 0x10,
    .alu true 0xb0 8 (.imm 0x1),
    .jmp true 0x10 6 (.reg 7) 120,
    .alu true 0xb0 8 (.imm 0x0),
    .jmp true 0x50 6 (.reg 7) 138,
    .load 8 6 4 0x60,
    .load 8 7 1 0x18,
    .jmp true 0x10 6 (.reg 7) 126,
    .alu true 0xb0 8 (.imm 0x0),
    .ja 138,
    .load 8 6 4 0x68,
    .load 8 7 1 0x20,
    .jmp true 0x10 6 (.reg 7) 131,
    .alu true 0xb0 8 (.imm 0x0),
    .ja 138,
    .load 8 6 4 0x70,
    .load 8 1 1 0x28,
    .alu true 0xb0 0 (.imm 0x1),
    .jmp true 0x10 6 (.reg 1) 136,
    .alu true 0xb0 0 (.imm 0x0),
    .alu true 0xb0 1 (.reg 0),
    .alu true 0xb0 8 (.reg 1),
    .jmp true 0x50 8 (.imm 0x0) 142,
    .lddw 1 0x1200000000,
    .bad,
    .ja 170,
    .jmp true 0xa0 2 (.imm 0x8) 164,
    .load 8 1 5 0x8,
    .load 8 2 4 0x48,
    .jmp true 0x20 1 (.reg 2) 161,
    .load 8 5 3 0x48,
    .alu true 0x10 2 (.reg 1),
    .alu true 0x0 1 (.reg 5),
    .jmp true 0xb0 5 (.reg 1) 153,
    .lddw 0 0x1800000000,
    .bad,
    .exit,
    .store 8 4 (.reg 2) 0x48,
    .store 8 3 (.reg 1) 0x48,
    .lddw 1 0x8,
    .bad,
    .alu true 0xb0 2 (.imm 0x1b),
    .syscall 0x207559bd,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .lddw 0 0x600000000,
    .bad,
    .exit,
    .lddw 0 0x300000000,
    .bad,
    .exit,
    .lddw 0 0x200000000,
    .bad,
    .exit,
    .alu true 0xb0 0 (.reg 1),
    .exit,
    .lddw 0 0x400000000,
    .bad,
    .exit,
    .lddw 0 0x800000000,
    .bad,
    .exit,
    .lddw 0 0xb00000000,
    .bad,
    .exit]

/-- The words decode to them (checked by evaluation). -/
theorem vault_insns : vault.insns = vaultIs := by decide +kernel

/-! Each instruction, for `simp` to find by its index. -/
@[simp high] theorem vaultIs_0 : vaultIs.getD 0 .bad = .load 8 2 1 0x0 := by decide +kernel
@[simp high] theorem vaultIs_1 : vaultIs.getD 1 .bad = .jmp true 0xa0 2 (.imm 0x3) 178 := by decide +kernel
@[simp high] theorem vaultIs_2 : vaultIs.getD 2 .bad = .alu true 0xb0 3 (.reg 1) := by decide +kernel
@[simp high] theorem vaultIs_3 : vaultIs.getD 3 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem vaultIs_4 : vaultIs.getD 4 .bad = .load 1 4 1 0x8 := by decide +kernel
@[simp high] theorem vaultIs_5 : vaultIs.getD 5 .bad = .jmp true 0x10 4 (.imm 0xff) 9 := by decide +kernel
@[simp high] theorem vaultIs_6 : vaultIs.getD 6 .bad = .alu true 0xb0 4 (.reg 1) := by decide +kernel
@[simp high] theorem vaultIs_7 : vaultIs.getD 7 .bad = .alu true 0x0 4 (.imm 0x10) := by decide +kernel
@[simp high] theorem vaultIs_8 : vaultIs.getD 8 .bad = .ja 14 := by decide +kernel
@[simp high] theorem vaultIs_9 : vaultIs.getD 9 .bad = .load 8 4 1 0x58 := by decide +kernel
@[simp high] theorem vaultIs_10 : vaultIs.getD 10 .bad = .alu true 0x0 4 (.imm 0x2867) := by decide +kernel
@[simp high] theorem vaultIs_11 : vaultIs.getD 11 .bad = .alu true 0x50 4 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem vaultIs_12 : vaultIs.getD 12 .bad = .alu true 0x0 3 (.reg 4) := by decide +kernel
@[simp high] theorem vaultIs_13 : vaultIs.getD 13 .bad = .alu true 0xb0 4 (.reg 3) := by decide +kernel
@[simp high] theorem vaultIs_14 : vaultIs.getD 14 .bad = .load 1 3 4 0x0 := by decide +kernel
@[simp high] theorem vaultIs_15 : vaultIs.getD 15 .bad = .jmp true 0x10 3 (.imm 0xff) 19 := by decide +kernel
@[simp high] theorem vaultIs_16 : vaultIs.getD 16 .bad = .alu true 0xb0 3 (.reg 4) := by decide +kernel
@[simp high] theorem vaultIs_17 : vaultIs.getD 17 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem vaultIs_18 : vaultIs.getD 18 .bad = .ja 23 := by decide +kernel
@[simp high] theorem vaultIs_19 : vaultIs.getD 19 .bad = .load 8 3 4 0x50 := by decide +kernel
@[simp high] theorem vaultIs_20 : vaultIs.getD 20 .bad = .alu true 0x0 3 (.imm 0x2867) := by decide +kernel
@[simp high] theorem vaultIs_21 : vaultIs.getD 21 .bad = .alu true 0x50 3 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem vaultIs_22 : vaultIs.getD 22 .bad = .alu true 0x0 3 (.reg 4) := by decide +kernel
@[simp high] theorem vaultIs_23 : vaultIs.getD 23 .bad = .load 1 5 3 0x0 := by decide +kernel
@[simp high] theorem vaultIs_24 : vaultIs.getD 24 .bad = .jmp true 0x10 5 (.imm 0xff) 28 := by decide +kernel
@[simp high] theorem vaultIs_25 : vaultIs.getD 25 .bad = .alu true 0xb0 5 (.reg 3) := by decide +kernel
@[simp high] theorem vaultIs_26 : vaultIs.getD 26 .bad = .alu true 0x0 5 (.imm 0x8) := by decide +kernel
@[simp high] theorem vaultIs_27 : vaultIs.getD 27 .bad = .ja 32 := by decide +kernel
@[simp high] theorem vaultIs_28 : vaultIs.getD 28 .bad = .load 8 5 3 0x50 := by decide +kernel
@[simp high] theorem vaultIs_29 : vaultIs.getD 29 .bad = .alu true 0x0 5 (.imm 0x2867) := by decide +kernel
@[simp high] theorem vaultIs_30 : vaultIs.getD 30 .bad = .alu true 0x50 5 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem vaultIs_31 : vaultIs.getD 31 .bad = .alu true 0x0 5 (.reg 3) := by decide +kernel
@[simp high] theorem vaultIs_32 : vaultIs.getD 32 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffffd) := by decide +kernel
@[simp high] theorem vaultIs_33 : vaultIs.getD 33 .bad = .jmp true 0x10 2 (.imm 0x0) 46 := by decide +kernel
@[simp high] theorem vaultIs_34 : vaultIs.getD 34 .bad = .load 1 6 5 0x0 := by decide +kernel
@[simp high] theorem vaultIs_35 : vaultIs.getD 35 .bad = .jmp true 0x10 6 (.imm 0xff) 39 := by decide +kernel
@[simp high] theorem vaultIs_36 : vaultIs.getD 36 .bad = .alu true 0xb0 6 (.reg 5) := by decide +kernel
@[simp high] theorem vaultIs_37 : vaultIs.getD 37 .bad = .alu true 0x0 6 (.imm 0x8) := by decide +kernel
@[simp high] theorem vaultIs_38 : vaultIs.getD 38 .bad = .ja 43 := by decide +kernel
@[simp high] theorem vaultIs_39 : vaultIs.getD 39 .bad = .load 8 6 5 0x50 := by decide +kernel
@[simp high] theorem vaultIs_40 : vaultIs.getD 40 .bad = .alu true 0x0 6 (.imm 0x2867) := by decide +kernel
@[simp high] theorem vaultIs_41 : vaultIs.getD 41 .bad = .alu true 0x50 6 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem vaultIs_42 : vaultIs.getD 42 .bad = .alu true 0x0 6 (.reg 5) := by decide +kernel
@[simp high] theorem vaultIs_43 : vaultIs.getD 43 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem vaultIs_44 : vaultIs.getD 44 .bad = .alu true 0xb0 5 (.reg 6) := by decide +kernel
@[simp high] theorem vaultIs_45 : vaultIs.getD 45 .bad = .ja 33 := by decide +kernel
@[simp high] theorem vaultIs_46 : vaultIs.getD 46 .bad = .load 8 2 5 0x0 := by decide +kernel
@[simp high] theorem vaultIs_47 : vaultIs.getD 47 .bad = .load 1 6 1 0x9 := by decide +kernel
@[simp high] theorem vaultIs_48 : vaultIs.getD 48 .bad = .jmp true 0x10 6 (.imm 0x0) 175 := by decide +kernel
@[simp high] theorem vaultIs_49 : vaultIs.getD 49 .bad = .load 1 6 4 0x2 := by decide +kernel
@[simp high] theorem vaultIs_50 : vaultIs.getD 50 .bad = .jmp true 0x10 6 (.imm 0x0) 172 := by decide +kernel
@[simp high] theorem vaultIs_51 : vaultIs.getD 51 .bad = .load 1 6 3 0x2 := by decide +kernel
@[simp high] theorem vaultIs_52 : vaultIs.getD 52 .bad = .jmp true 0x50 6 (.imm 0x0) 56 := by decide +kernel
@[simp high] theorem vaultIs_53 : vaultIs.getD 53 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem vaultIs_54 : vaultIs.getD 54 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_55 : vaultIs.getD 55 .bad = .ja 170 := by decide +kernel
@[simp high] theorem vaultIs_56 : vaultIs.getD 56 .bad = .alu true 0xb0 6 (.reg 5) := by decide +kernel
@[simp high] theorem vaultIs_57 : vaultIs.getD 57 .bad = .alu true 0x0 6 (.imm 0x8) := by decide +kernel
@[simp high] theorem vaultIs_58 : vaultIs.getD 58 .bad = .alu true 0x0 6 (.reg 2) := by decide +kernel
@[simp high] theorem vaultIs_59 : vaultIs.getD 59 .bad = .load 8 7 4 0x28 := by decide +kernel
@[simp high] theorem vaultIs_60 : vaultIs.getD 60 .bad = .load 8 8 6 0x0 := by decide +kernel
@[simp high] theorem vaultIs_61 : vaultIs.getD 61 .bad = .alu true 0xb0 9 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_62 : vaultIs.getD 62 .bad = .jmp true 0x10 7 (.reg 8) 64 := by decide +kernel
@[simp high] theorem vaultIs_63 : vaultIs.getD 63 .bad = .alu true 0xb0 9 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_64 : vaultIs.getD 64 .bad = .jmp true 0x50 7 (.reg 8) 82 := by decide +kernel
@[simp high] theorem vaultIs_65 : vaultIs.getD 65 .bad = .load 8 7 4 0x30 := by decide +kernel
@[simp high] theorem vaultIs_66 : vaultIs.getD 66 .bad = .load 8 8 6 0x8 := by decide +kernel
@[simp high] theorem vaultIs_67 : vaultIs.getD 67 .bad = .jmp true 0x10 7 (.reg 8) 70 := by decide +kernel
@[simp high] theorem vaultIs_68 : vaultIs.getD 68 .bad = .alu true 0xb0 9 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_69 : vaultIs.getD 69 .bad = .ja 82 := by decide +kernel
@[simp high] theorem vaultIs_70 : vaultIs.getD 70 .bad = .load 8 7 4 0x38 := by decide +kernel
@[simp high] theorem vaultIs_71 : vaultIs.getD 71 .bad = .load 8 8 6 0x10 := by decide +kernel
@[simp high] theorem vaultIs_72 : vaultIs.getD 72 .bad = .jmp true 0x10 7 (.reg 8) 75 := by decide +kernel
@[simp high] theorem vaultIs_73 : vaultIs.getD 73 .bad = .alu true 0xb0 9 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_74 : vaultIs.getD 74 .bad = .ja 82 := by decide +kernel
@[simp high] theorem vaultIs_75 : vaultIs.getD 75 .bad = .load 8 7 4 0x40 := by decide +kernel
@[simp high] theorem vaultIs_76 : vaultIs.getD 76 .bad = .load 8 6 6 0x18 := by decide +kernel
@[simp high] theorem vaultIs_77 : vaultIs.getD 77 .bad = .alu true 0xb0 0 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_78 : vaultIs.getD 78 .bad = .jmp true 0x10 7 (.reg 6) 80 := by decide +kernel
@[simp high] theorem vaultIs_79 : vaultIs.getD 79 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_80 : vaultIs.getD 80 .bad = .alu true 0xb0 6 (.reg 0) := by decide +kernel
@[simp high] theorem vaultIs_81 : vaultIs.getD 81 .bad = .alu true 0xb0 9 (.reg 6) := by decide +kernel
@[simp high] theorem vaultIs_82 : vaultIs.getD 82 .bad = .jmp true 0x50 9 (.imm 0x0) 86 := by decide +kernel
@[simp high] theorem vaultIs_83 : vaultIs.getD 83 .bad = .lddw 1 0x1200000000 := by decide +kernel
@[simp high] theorem vaultIs_84 : vaultIs.getD 84 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_85 : vaultIs.getD 85 .bad = .ja 170 := by decide +kernel
@[simp high] theorem vaultIs_86 : vaultIs.getD 86 .bad = .load 8 6 4 0x8 := by decide +kernel
@[simp high] theorem vaultIs_87 : vaultIs.getD 87 .bad = .load 8 7 3 0x8 := by decide +kernel
@[simp high] theorem vaultIs_88 : vaultIs.getD 88 .bad = .alu true 0xb0 8 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_89 : vaultIs.getD 89 .bad = .jmp true 0x10 6 (.reg 7) 91 := by decide +kernel
@[simp high] theorem vaultIs_90 : vaultIs.getD 90 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_91 : vaultIs.getD 91 .bad = .jmp true 0x50 6 (.reg 7) 109 := by decide +kernel
@[simp high] theorem vaultIs_92 : vaultIs.getD 92 .bad = .load 8 6 4 0x10 := by decide +kernel
@[simp high] theorem vaultIs_93 : vaultIs.getD 93 .bad = .load 8 7 3 0x10 := by decide +kernel
@[simp high] theorem vaultIs_94 : vaultIs.getD 94 .bad = .jmp true 0x10 6 (.reg 7) 97 := by decide +kernel
@[simp high] theorem vaultIs_95 : vaultIs.getD 95 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_96 : vaultIs.getD 96 .bad = .ja 109 := by decide +kernel
@[simp high] theorem vaultIs_97 : vaultIs.getD 97 .bad = .load 8 6 4 0x18 := by decide +kernel
@[simp high] theorem vaultIs_98 : vaultIs.getD 98 .bad = .load 8 7 3 0x18 := by decide +kernel
@[simp high] theorem vaultIs_99 : vaultIs.getD 99 .bad = .jmp true 0x10 6 (.reg 7) 102 := by decide +kernel
@[simp high] theorem vaultIs_100 : vaultIs.getD 100 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_101 : vaultIs.getD 101 .bad = .ja 109 := by decide +kernel
@[simp high] theorem vaultIs_102 : vaultIs.getD 102 .bad = .load 8 6 4 0x20 := by decide +kernel
@[simp high] theorem vaultIs_103 : vaultIs.getD 103 .bad = .load 8 7 3 0x20 := by decide +kernel
@[simp high] theorem vaultIs_104 : vaultIs.getD 104 .bad = .alu true 0xb0 0 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_105 : vaultIs.getD 105 .bad = .jmp true 0x10 6 (.reg 7) 107 := by decide +kernel
@[simp high] theorem vaultIs_106 : vaultIs.getD 106 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_107 : vaultIs.getD 107 .bad = .alu true 0xb0 6 (.reg 0) := by decide +kernel
@[simp high] theorem vaultIs_108 : vaultIs.getD 108 .bad = .alu true 0xb0 8 (.reg 6) := by decide +kernel
@[simp high] theorem vaultIs_109 : vaultIs.getD 109 .bad = .jmp true 0x50 8 (.imm 0x0) 167 := by decide +kernel
@[simp high] theorem vaultIs_110 : vaultIs.getD 110 .bad = .load 8 6 4 0x50 := by decide +kernel
@[simp high] theorem vaultIs_111 : vaultIs.getD 111 .bad = .jmp true 0x10 6 (.imm 0x20) 115 := by decide +kernel
@[simp high] theorem vaultIs_112 : vaultIs.getD 112 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem vaultIs_113 : vaultIs.getD 113 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_114 : vaultIs.getD 114 .bad = .ja 170 := by decide +kernel
@[simp high] theorem vaultIs_115 : vaultIs.getD 115 .bad = .load 8 6 4 0x58 := by decide +kernel
@[simp high] theorem vaultIs_116 : vaultIs.getD 116 .bad = .load 8 7 1 0x10 := by decide +kernel
@[simp high] theorem vaultIs_117 : vaultIs.getD 117 .bad = .alu true 0xb0 8 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_118 : vaultIs.getD 118 .bad = .jmp true 0x10 6 (.reg 7) 120 := by decide +kernel
@[simp high] theorem vaultIs_119 : vaultIs.getD 119 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_120 : vaultIs.getD 120 .bad = .jmp true 0x50 6 (.reg 7) 138 := by decide +kernel
@[simp high] theorem vaultIs_121 : vaultIs.getD 121 .bad = .load 8 6 4 0x60 := by decide +kernel
@[simp high] theorem vaultIs_122 : vaultIs.getD 122 .bad = .load 8 7 1 0x18 := by decide +kernel
@[simp high] theorem vaultIs_123 : vaultIs.getD 123 .bad = .jmp true 0x10 6 (.reg 7) 126 := by decide +kernel
@[simp high] theorem vaultIs_124 : vaultIs.getD 124 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_125 : vaultIs.getD 125 .bad = .ja 138 := by decide +kernel
@[simp high] theorem vaultIs_126 : vaultIs.getD 126 .bad = .load 8 6 4 0x68 := by decide +kernel
@[simp high] theorem vaultIs_127 : vaultIs.getD 127 .bad = .load 8 7 1 0x20 := by decide +kernel
@[simp high] theorem vaultIs_128 : vaultIs.getD 128 .bad = .jmp true 0x10 6 (.reg 7) 131 := by decide +kernel
@[simp high] theorem vaultIs_129 : vaultIs.getD 129 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_130 : vaultIs.getD 130 .bad = .ja 138 := by decide +kernel
@[simp high] theorem vaultIs_131 : vaultIs.getD 131 .bad = .load 8 6 4 0x70 := by decide +kernel
@[simp high] theorem vaultIs_132 : vaultIs.getD 132 .bad = .load 8 1 1 0x28 := by decide +kernel
@[simp high] theorem vaultIs_133 : vaultIs.getD 133 .bad = .alu true 0xb0 0 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_134 : vaultIs.getD 134 .bad = .jmp true 0x10 6 (.reg 1) 136 := by decide +kernel
@[simp high] theorem vaultIs_135 : vaultIs.getD 135 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_136 : vaultIs.getD 136 .bad = .alu true 0xb0 1 (.reg 0) := by decide +kernel
@[simp high] theorem vaultIs_137 : vaultIs.getD 137 .bad = .alu true 0xb0 8 (.reg 1) := by decide +kernel
@[simp high] theorem vaultIs_138 : vaultIs.getD 138 .bad = .jmp true 0x50 8 (.imm 0x0) 142 := by decide +kernel
@[simp high] theorem vaultIs_139 : vaultIs.getD 139 .bad = .lddw 1 0x1200000000 := by decide +kernel
@[simp high] theorem vaultIs_140 : vaultIs.getD 140 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_141 : vaultIs.getD 141 .bad = .ja 170 := by decide +kernel
@[simp high] theorem vaultIs_142 : vaultIs.getD 142 .bad = .jmp true 0xa0 2 (.imm 0x8) 164 := by decide +kernel
@[simp high] theorem vaultIs_143 : vaultIs.getD 143 .bad = .load 8 1 5 0x8 := by decide +kernel
@[simp high] theorem vaultIs_144 : vaultIs.getD 144 .bad = .load 8 2 4 0x48 := by decide +kernel
@[simp high] theorem vaultIs_145 : vaultIs.getD 145 .bad = .jmp true 0x20 1 (.reg 2) 161 := by decide +kernel
@[simp high] theorem vaultIs_146 : vaultIs.getD 146 .bad = .load 8 5 3 0x48 := by decide +kernel
@[simp high] theorem vaultIs_147 : vaultIs.getD 147 .bad = .alu true 0x10 2 (.reg 1) := by decide +kernel
@[simp high] theorem vaultIs_148 : vaultIs.getD 148 .bad = .alu true 0x0 1 (.reg 5) := by decide +kernel
@[simp high] theorem vaultIs_149 : vaultIs.getD 149 .bad = .jmp true 0xb0 5 (.reg 1) 153 := by decide +kernel
@[simp high] theorem vaultIs_150 : vaultIs.getD 150 .bad = .lddw 0 0x1800000000 := by decide +kernel
@[simp high] theorem vaultIs_151 : vaultIs.getD 151 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_152 : vaultIs.getD 152 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_153 : vaultIs.getD 153 .bad = .store 8 4 (.reg 2) 0x48 := by decide +kernel
@[simp high] theorem vaultIs_154 : vaultIs.getD 154 .bad = .store 8 3 (.reg 1) 0x48 := by decide +kernel
@[simp high] theorem vaultIs_155 : vaultIs.getD 155 .bad = .lddw 1 0x8 := by decide +kernel
@[simp high] theorem vaultIs_156 : vaultIs.getD 156 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_157 : vaultIs.getD 157 .bad = .alu true 0xb0 2 (.imm 0x1b) := by decide +kernel
@[simp high] theorem vaultIs_158 : vaultIs.getD 158 .bad = .syscall 0x207559bd := by decide +kernel
@[simp high] theorem vaultIs_159 : vaultIs.getD 159 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_160 : vaultIs.getD 160 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_161 : vaultIs.getD 161 .bad = .lddw 0 0x600000000 := by decide +kernel
@[simp high] theorem vaultIs_162 : vaultIs.getD 162 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_163 : vaultIs.getD 163 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_164 : vaultIs.getD 164 .bad = .lddw 0 0x300000000 := by decide +kernel
@[simp high] theorem vaultIs_165 : vaultIs.getD 165 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_166 : vaultIs.getD 166 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_167 : vaultIs.getD 167 .bad = .lddw 0 0x200000000 := by decide +kernel
@[simp high] theorem vaultIs_168 : vaultIs.getD 168 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_169 : vaultIs.getD 169 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_170 : vaultIs.getD 170 .bad = .alu true 0xb0 0 (.reg 1) := by decide +kernel
@[simp high] theorem vaultIs_171 : vaultIs.getD 171 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_172 : vaultIs.getD 172 .bad = .lddw 0 0x400000000 := by decide +kernel
@[simp high] theorem vaultIs_173 : vaultIs.getD 173 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_174 : vaultIs.getD 174 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_175 : vaultIs.getD 175 .bad = .lddw 0 0x800000000 := by decide +kernel
@[simp high] theorem vaultIs_176 : vaultIs.getD 176 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_177 : vaultIs.getD 177 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_178 : vaultIs.getD 178 .bad = .lddw 0 0xb00000000 := by decide +kernel
@[simp high] theorem vaultIs_179 : vaultIs.getD 179 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_180 : vaultIs.getD 180 .bad = .exit := by decide +kernel

end Spec.Built
