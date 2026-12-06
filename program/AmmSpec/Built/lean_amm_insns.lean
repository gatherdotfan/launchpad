import Spec.Insns
import AmmSpec.Built.lean_amm

/-! Each instruction of lean_amm.so, decoded one at a time (from the table scripts/spec-gen.mjs makes), for `simp`. -/

namespace Spec.Built

theorem lean_amm_size : lean_amm.code.size = 2759 := by decide +kernel

@[simp high] theorem lean_amm_0 : lean_amm.insns.getD 0 .bad = .load 8 6 1 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1 : lean_amm.insns.getD 1 .bad = .alu true 0xb0 7 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2 : lean_amm.insns.getD 2 .bad = .alu true 0x0 7 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_3 : lean_amm.insns.getD 3 .bad = .alu true 0xb0 8 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_4 : lean_amm.insns.getD 4 .bad = .alu true 0xb0 9 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_5 : lean_amm.insns.getD 5 .bad = .jmp true 0x10 9 (.imm 0x0) 12 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_6 : lean_amm.insns.getD 6 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_7 : lean_amm.insns.getD 7 .bad = .call 71 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_8 : lean_amm.insns.getD 8 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_9 : lean_amm.insns.getD 9 .bad = .alu true 0x0 9 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_10 : lean_amm.insns.getD 10 .bad = .alu true 0xb0 8 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_11 : lean_amm.insns.getD 11 .bad = .ja 5 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_12 : lean_amm.insns.getD 12 .bad = .load 8 9 8 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_13 : lean_amm.insns.getD 13 .bad = .jmp true 0x30 9 (.imm 0x1) 17 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_14 : lean_amm.insns.getD 14 .bad = .lddw 1 0x300000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_16 : lean_amm.insns.getD 16 .bad = .ja 69 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_17 : lean_amm.insns.getD 17 .bad = .alu true 0xb0 0 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_18 : lean_amm.insns.getD 18 .bad = .alu true 0x0 0 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_19 : lean_amm.insns.getD 19 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_20 : lean_amm.insns.getD 20 .bad = .alu true 0x0 0 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_21 : lean_amm.insns.getD 21 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_22 : lean_amm.insns.getD 22 .bad = .load 1 1 8 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_23 : lean_amm.insns.getD 23 .bad = .jmp true 0x10 1 (.imm 0x0) 59 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_24 : lean_amm.insns.getD 24 .bad = .jmp true 0x10 1 (.imm 0x1) 52 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_25 : lean_amm.insns.getD 25 .bad = .jmp true 0x10 1 (.imm 0x2) 45 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_26 : lean_amm.insns.getD 26 .bad = .jmp true 0x10 1 (.imm 0x3) 38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_27 : lean_amm.insns.getD 27 .bad = .jmp true 0x10 1 (.imm 0x4) 31 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_28 : lean_amm.insns.getD 28 .bad = .lddw 1 0x300000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_30 : lean_amm.insns.getD 30 .bad = .ja 69 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_31 : lean_amm.insns.getD 31 .bad = .jmp true 0x50 6 (.imm 0xc) 60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_32 : lean_amm.insns.getD 32 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_33 : lean_amm.insns.getD 33 .bad = .load 8 2 10 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_34 : lean_amm.insns.getD 34 .bad = .load 8 3 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_35 : lean_amm.insns.getD 35 .bad = .alu true 0xb0 4 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_36 : lean_amm.insns.getD 36 .bad = .call 604 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_37 : lean_amm.insns.getD 37 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_38 : lean_amm.insns.getD 38 .bad = .jmp true 0x50 6 (.imm 0xe) 60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_39 : lean_amm.insns.getD 39 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_40 : lean_amm.insns.getD 40 .bad = .load 8 2 10 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_41 : lean_amm.insns.getD 41 .bad = .load 8 3 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_42 : lean_amm.insns.getD 42 .bad = .alu true 0xb0 4 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_43 : lean_amm.insns.getD 43 .bad = .call 1116 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_44 : lean_amm.insns.getD 44 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_45 : lean_amm.insns.getD 45 .bad = .jmp true 0x50 6 (.imm 0xb) 60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_46 : lean_amm.insns.getD 46 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_47 : lean_amm.insns.getD 47 .bad = .load 8 2 10 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_48 : lean_amm.insns.getD 48 .bad = .load 8 3 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_49 : lean_amm.insns.getD 49 .bad = .alu true 0xb0 4 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_50 : lean_amm.insns.getD 50 .bad = .call 1451 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_51 : lean_amm.insns.getD 51 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_52 : lean_amm.insns.getD 52 .bad = .jmp true 0x50 6 (.imm 0xe) 60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_53 : lean_amm.insns.getD 53 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_54 : lean_amm.insns.getD 54 .bad = .load 8 2 10 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_55 : lean_amm.insns.getD 55 .bad = .load 8 3 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_56 : lean_amm.insns.getD 56 .bad = .alu true 0xb0 4 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_57 : lean_amm.insns.getD 57 .bad = .call 1962 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_58 : lean_amm.insns.getD 58 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_59 : lean_amm.insns.getD 59 .bad = .jmp true 0x10 6 (.imm 0xb) 63 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_60 : lean_amm.insns.getD 60 .bad = .lddw 0 0xb00000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_62 : lean_amm.insns.getD 62 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_63 : lean_amm.insns.getD 63 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_64 : lean_amm.insns.getD 64 .bad = .load 8 2 10 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_65 : lean_amm.insns.getD 65 .bad = .load 8 3 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_66 : lean_amm.insns.getD 66 .bad = .alu true 0xb0 4 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_67 : lean_amm.insns.getD 67 .bad = .call 2465 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_68 : lean_amm.insns.getD 68 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_69 : lean_amm.insns.getD 69 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_70 : lean_amm.insns.getD 70 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_71 : lean_amm.insns.getD 71 .bad = .load 1 2 1 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_72 : lean_amm.insns.getD 72 .bad = .jmp true 0x10 2 (.imm 0xff) 77 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_73 : lean_amm.insns.getD 73 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_74 : lean_amm.insns.getD 74 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_75 : lean_amm.insns.getD 75 .bad = .alu true 0xb0 0 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_76 : lean_amm.insns.getD 76 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_77 : lean_amm.insns.getD 77 .bad = .load 8 2 1 0x50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_78 : lean_amm.insns.getD 78 .bad = .alu true 0x0 2 (.imm 0x2867) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_79 : lean_amm.insns.getD 79 .bad = .alu true 0x50 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_80 : lean_amm.insns.getD 80 .bad = .alu true 0x0 1 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_81 : lean_amm.insns.getD 81 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_82 : lean_amm.insns.getD 82 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_83 : lean_amm.insns.getD 83 .bad = .alu true 0xb0 6 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_84 : lean_amm.insns.getD 84 .bad = .call 71 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_85 : lean_amm.insns.getD 85 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_86 : lean_amm.insns.getD 86 .bad = .load 1 2 1 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_87 : lean_amm.insns.getD 87 .bad = .jmp true 0x10 2 (.imm 0xff) 91 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_88 : lean_amm.insns.getD 88 .bad = .lddw 0 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_90 : lean_amm.insns.getD 90 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_91 : lean_amm.insns.getD 91 .bad = .store 8 6 (.reg 1) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_92 : lean_amm.insns.getD 92 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_93 : lean_amm.insns.getD 93 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_94 : lean_amm.insns.getD 94 .bad = .load 8 2 1 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_95 : lean_amm.insns.getD 95 .bad = .load 8 3 1 0x10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_96 : lean_amm.insns.getD 96 .bad = .load 8 4 1 0x18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_97 : lean_amm.insns.getD 97 .bad = .load 8 1 1 0x20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_98 : lean_amm.insns.getD 98 .bad = .lddw 5 0x93a165d7e1f6dd06 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_100 : lean_amm.insns.getD 100 .bad = .alu true 0xb0 6 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_101 : lean_amm.insns.getD 101 .bad = .jmp true 0x10 2 (.reg 5) 103 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_102 : lean_amm.insns.getD 102 .bad = .alu true 0xb0 6 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_103 : lean_amm.insns.getD 103 .bad = .lddw 5 0x93a165d7e1f6dd06 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_105 : lean_amm.insns.getD 105 .bad = .jmp true 0x50 2 (.reg 5) 127 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_106 : lean_amm.insns.getD 106 .bad = .lddw 5 0xac79ebce46e1cbd9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_108 : lean_amm.insns.getD 108 .bad = .alu true 0xb0 6 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_109 : lean_amm.insns.getD 109 .bad = .jmp true 0x10 3 (.reg 5) 111 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_110 : lean_amm.insns.getD 110 .bad = .alu true 0xb0 6 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_111 : lean_amm.insns.getD 111 .bad = .lddw 5 0xac79ebce46e1cbd9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_113 : lean_amm.insns.getD 113 .bad = .jmp true 0x50 3 (.reg 5) 127 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_114 : lean_amm.insns.getD 114 .bad = .lddw 5 0x91375b5fed85b41c := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_116 : lean_amm.insns.getD 116 .bad = .alu true 0xb0 6 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_117 : lean_amm.insns.getD 117 .bad = .jmp true 0x10 4 (.reg 5) 119 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_118 : lean_amm.insns.getD 118 .bad = .alu true 0xb0 6 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_119 : lean_amm.insns.getD 119 .bad = .lddw 5 0x91375b5fed85b41c := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_121 : lean_amm.insns.getD 121 .bad = .jmp true 0x50 4 (.reg 5) 127 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_122 : lean_amm.insns.getD 122 .bad = .lddw 5 0xa900ff7e85f58c3a := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_124 : lean_amm.insns.getD 124 .bad = .alu true 0xb0 6 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_125 : lean_amm.insns.getD 125 .bad = .jmp true 0x10 1 (.reg 5) 127 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_126 : lean_amm.insns.getD 126 .bad = .alu true 0xb0 6 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_127 : lean_amm.insns.getD 127 .bad = .lddw 5 0xde8f75eee1f6dd06 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_129 : lean_amm.insns.getD 129 .bad = .alu true 0xb0 7 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_130 : lean_amm.insns.getD 130 .bad = .jmp true 0x10 2 (.reg 5) 132 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_131 : lean_amm.insns.getD 131 .bad = .alu true 0xb0 7 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_132 : lean_amm.insns.getD 132 .bad = .lddw 5 0xde8f75eee1f6dd06 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_134 : lean_amm.insns.getD 134 .bad = .jmp true 0x50 2 (.reg 5) 162 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_135 : lean_amm.insns.getD 135 .bad = .lddw 5 0xdacd6ce4bc5d4218 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_137 : lean_amm.insns.getD 137 .bad = .alu true 0xb0 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_138 : lean_amm.insns.getD 138 .bad = .jmp true 0x10 3 (.reg 5) 140 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_139 : lean_amm.insns.getD 139 .bad = .alu true 0xb0 2 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_140 : lean_amm.insns.getD 140 .bad = .lddw 5 0xdacd6ce4bc5d4218 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_142 : lean_amm.insns.getD 142 .bad = .jmp true 0x10 3 (.reg 5) 145 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_143 : lean_amm.insns.getD 143 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_144 : lean_amm.insns.getD 144 .bad = .ja 162 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_145 : lean_amm.insns.getD 145 .bad = .lddw 5 0x270db9834dfc1ab6 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_147 : lean_amm.insns.getD 147 .bad = .alu true 0xb0 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_148 : lean_amm.insns.getD 148 .bad = .jmp true 0x10 4 (.reg 5) 150 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_149 : lean_amm.insns.getD 149 .bad = .alu true 0xb0 2 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_150 : lean_amm.insns.getD 150 .bad = .lddw 5 0x270db9834dfc1ab6 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_152 : lean_amm.insns.getD 152 .bad = .jmp true 0x10 4 (.reg 5) 155 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_153 : lean_amm.insns.getD 153 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_154 : lean_amm.insns.getD 154 .bad = .ja 162 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_155 : lean_amm.insns.getD 155 .bad = .lddw 5 0xfc8ba1d828f9bdfe := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_157 : lean_amm.insns.getD 157 .bad = .alu true 0xb0 0 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_158 : lean_amm.insns.getD 158 .bad = .jmp true 0x10 1 (.reg 5) 160 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_159 : lean_amm.insns.getD 159 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_160 : lean_amm.insns.getD 160 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_161 : lean_amm.insns.getD 161 .bad = .alu true 0xb0 7 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_162 : lean_amm.insns.getD 162 .bad = .jmp true 0x50 6 (.imm 0x0) 167 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_163 : lean_amm.insns.getD 163 .bad = .jmp true 0x50 7 (.imm 0x0) 167 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_164 : lean_amm.insns.getD 164 .bad = .lddw 0 0x700000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_166 : lean_amm.insns.getD 166 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_167 : lean_amm.insns.getD 167 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_168 : lean_amm.insns.getD 168 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_169 : lean_amm.insns.getD 169 .bad = .load 8 3 1 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_170 : lean_amm.insns.getD 170 .bad = .load 8 4 2 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_171 : lean_amm.insns.getD 171 .bad = .alu true 0xb0 5 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_172 : lean_amm.insns.getD 172 .bad = .jmp true 0x10 3 (.reg 4) 174 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_173 : lean_amm.insns.getD 173 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_174 : lean_amm.insns.getD 174 .bad = .jmp true 0x10 3 (.reg 4) 177 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_175 : lean_amm.insns.getD 175 .bad = .alu true 0xb0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_176 : lean_amm.insns.getD 176 .bad = .ja 193 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_177 : lean_amm.insns.getD 177 .bad = .load 8 3 1 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_178 : lean_amm.insns.getD 178 .bad = .load 8 4 2 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_179 : lean_amm.insns.getD 179 .bad = .jmp true 0x10 3 (.reg 4) 182 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_180 : lean_amm.insns.getD 180 .bad = .alu true 0xb0 1 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_181 : lean_amm.insns.getD 181 .bad = .ja 193 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_182 : lean_amm.insns.getD 182 .bad = .load 8 3 1 0x10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_183 : lean_amm.insns.getD 183 .bad = .load 8 4 2 0x10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_184 : lean_amm.insns.getD 184 .bad = .jmp true 0x10 3 (.reg 4) 187 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_185 : lean_amm.insns.getD 185 .bad = .alu true 0xb0 1 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_186 : lean_amm.insns.getD 186 .bad = .ja 193 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_187 : lean_amm.insns.getD 187 .bad = .load 8 1 1 0x18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_188 : lean_amm.insns.getD 188 .bad = .load 8 2 2 0x18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_189 : lean_amm.insns.getD 189 .bad = .alu true 0xb0 0 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_190 : lean_amm.insns.getD 190 .bad = .jmp true 0x10 1 (.reg 2) 192 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_191 : lean_amm.insns.getD 191 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_192 : lean_amm.insns.getD 192 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_193 : lean_amm.insns.getD 193 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_194 : lean_amm.insns.getD 194 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_195 : lean_amm.insns.getD 195 .bad = .load 8 2 1 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_196 : lean_amm.insns.getD 196 .bad = .load 8 3 1 0x10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_197 : lean_amm.insns.getD 197 .bad = .load 8 4 1 0x18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_198 : lean_amm.insns.getD 198 .bad = .load 8 1 1 0x20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_199 : lean_amm.insns.getD 199 .bad = .alu true 0x40 2 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_200 : lean_amm.insns.getD 200 .bad = .alu true 0x40 2 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_201 : lean_amm.insns.getD 201 .bad = .alu true 0x40 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_202 : lean_amm.insns.getD 202 .bad = .jmp true 0x10 2 (.imm 0x0) 206 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_203 : lean_amm.insns.getD 203 .bad = .lddw 0 0x700000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_205 : lean_amm.insns.getD 205 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_206 : lean_amm.insns.getD 206 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_207 : lean_amm.insns.getD 207 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_208 : lean_amm.insns.getD 208 .bad = .load 8 2 1 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_209 : lean_amm.insns.getD 209 .bad = .load 8 3 1 0x10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_210 : lean_amm.insns.getD 210 .bad = .load 8 4 1 0x18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_211 : lean_amm.insns.getD 211 .bad = .load 8 1 1 0x20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_212 : lean_amm.insns.getD 212 .bad = .lddw 5 0x93a165d7e1f6dd06 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_214 : lean_amm.insns.getD 214 .bad = .jmp true 0x50 2 (.reg 5) 226 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_215 : lean_amm.insns.getD 215 .bad = .lddw 5 0xac79ebce46e1cbd9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_217 : lean_amm.insns.getD 217 .bad = .jmp true 0x50 3 (.reg 5) 226 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_218 : lean_amm.insns.getD 218 .bad = .lddw 5 0x91375b5fed85b41c := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_220 : lean_amm.insns.getD 220 .bad = .jmp true 0x50 4 (.reg 5) 226 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_221 : lean_amm.insns.getD 221 .bad = .lddw 5 0xa900ff7e85f58c3a := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_223 : lean_amm.insns.getD 223 .bad = .jmp true 0x50 1 (.reg 5) 226 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_224 : lean_amm.insns.getD 224 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_225 : lean_amm.insns.getD 225 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_226 : lean_amm.insns.getD 226 .bad = .lddw 0 0x700000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_228 : lean_amm.insns.getD 228 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_229 : lean_amm.insns.getD 229 .bad = .load 8 3 2 0x50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_230 : lean_amm.insns.getD 230 .bad = .load 1 4 2 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_231 : lean_amm.insns.getD 231 .bad = .load 1 5 2 0x2 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_232 : lean_amm.insns.getD 232 .bad = .load 1 6 2 0x3 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_233 : lean_amm.insns.getD 233 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_234 : lean_amm.insns.getD 234 .bad = .alu true 0x0 7 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_235 : lean_amm.insns.getD 235 .bad = .store 8 1 (.reg 7) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_236 : lean_amm.insns.getD 236 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_237 : lean_amm.insns.getD 237 .bad = .alu true 0x0 7 (.imm 0x48) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_238 : lean_amm.insns.getD 238 .bad = .store 8 1 (.reg 7) 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_239 : lean_amm.insns.getD 239 .bad = .store 8 1 (.reg 3) 0x10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_240 : lean_amm.insns.getD 240 .bad = .alu true 0xb0 3 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_241 : lean_amm.insns.getD 241 .bad = .alu true 0x0 3 (.imm 0x58) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_242 : lean_amm.insns.getD 242 .bad = .store 8 1 (.reg 3) 0x18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_243 : lean_amm.insns.getD 243 .bad = .alu true 0x0 2 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_244 : lean_amm.insns.getD 244 .bad = .store 8 1 (.reg 2) 0x20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_245 : lean_amm.insns.getD 245 .bad = .store 8 1 (.imm 0x0) 0x28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_246 : lean_amm.insns.getD 246 .bad = .store 1 1 (.reg 4) 0x30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_247 : lean_amm.insns.getD 247 .bad = .store 1 1 (.reg 5) 0x31 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_248 : lean_amm.insns.getD 248 .bad = .store 1 1 (.reg 6) 0x32 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_249 : lean_amm.insns.getD 249 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_250 : lean_amm.insns.getD 250 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_251 : lean_amm.insns.getD 251 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_252 : lean_amm.insns.getD 252 .bad = .store 8 10 (.reg 4) 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_253 : lean_amm.insns.getD 253 .bad = .alu true 0xb0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_254 : lean_amm.insns.getD 254 .bad = .load 8 0 1 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_255 : lean_amm.insns.getD 255 .bad = .store 8 10 (.reg 0) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_256 : lean_amm.insns.getD 256 .bad = .load 8 0 1 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_257 : lean_amm.insns.getD 257 .bad = .store 8 10 (.reg 0) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_258 : lean_amm.insns.getD 258 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_259 : lean_amm.insns.getD 259 .bad = .alu true 0x0 0 (.imm 0xffffffffffffff38) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_260 : lean_amm.insns.getD 260 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_261 : lean_amm.insns.getD 261 .bad = .alu true 0xb0 8 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_262 : lean_amm.insns.getD 262 .bad = .alu true 0x0 8 (.imm 0xffffffffffffff60) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_263 : lean_amm.insns.getD 263 .bad = .alu true 0xb0 9 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_264 : lean_amm.insns.getD 264 .bad = .alu true 0x0 9 (.imm 0xffffffffffffff70) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_265 : lean_amm.insns.getD 265 .bad = .alu true 0xb0 7 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_266 : lean_amm.insns.getD 266 .bad = .alu true 0x0 7 (.imm 0xffffffffffffffa8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_267 : lean_amm.insns.getD 267 .bad = .store 4 10 (.imm 0x8) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_268 : lean_amm.insns.getD 268 .bad = .store 8 10 (.reg 3) 0xffffffffffffffac := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_269 : lean_amm.insns.getD 269 .bad = .alu true 0xb0 1 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_270 : lean_amm.insns.getD 270 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_271 : lean_amm.insns.getD 271 .bad = .store 8 10 (.reg 1) 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_272 : lean_amm.insns.getD 272 .bad = .store 1 10 (.imm 0x1) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_273 : lean_amm.insns.getD 273 .bad = .store 1 10 (.imm 0x1) 0xffffffffffffff69 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_274 : lean_amm.insns.getD 274 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_275 : lean_amm.insns.getD 275 .bad = .call 229 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_276 : lean_amm.insns.getD 276 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_277 : lean_amm.insns.getD 277 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_278 : lean_amm.insns.getD 278 .bad = .alu true 0x0 6 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_279 : lean_amm.insns.getD 279 .bad = .store 8 10 (.reg 6) 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_280 : lean_amm.insns.getD 280 .bad = .store 8 10 (.reg 8) 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_281 : lean_amm.insns.getD 281 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_282 : lean_amm.insns.getD 282 .bad = .store 8 10 (.reg 7) 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_283 : lean_amm.insns.getD 283 .bad = .store 8 10 (.imm 0xc) 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_284 : lean_amm.insns.getD 284 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_285 : lean_amm.insns.getD 285 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffc0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_286 : lean_amm.insns.getD 286 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_287 : lean_amm.insns.getD 287 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_288 : lean_amm.insns.getD 288 .bad = .load 8 0 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_289 : lean_amm.insns.getD 289 .bad = .store 4 10 (.reg 0) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_290 : lean_amm.insns.getD 290 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_291 : lean_amm.insns.getD 291 .bad = .alu true 0x0 3 (.imm 0xffffffffffffffbc) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_292 : lean_amm.insns.getD 292 .bad = .load 8 0 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_293 : lean_amm.insns.getD 293 .bad = .store 1 10 (.reg 0) 0xffffffffffffffbc := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_294 : lean_amm.insns.getD 294 .bad = .store 8 10 (.reg 1) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_295 : lean_amm.insns.getD 295 .bad = .store 8 10 (.imm 0x4) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_296 : lean_amm.insns.getD 296 .bad = .load 8 0 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_297 : lean_amm.insns.getD 297 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_298 : lean_amm.insns.getD 298 .bad = .store 8 10 (.imm 0x20) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_299 : lean_amm.insns.getD 299 .bad = .store 8 10 (.reg 3) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_300 : lean_amm.insns.getD 300 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_301 : lean_amm.insns.getD 301 .bad = .store 8 10 (.reg 2) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_302 : lean_amm.insns.getD 302 .bad = .store 8 10 (.imm 0x3) 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_303 : lean_amm.insns.getD 303 .bad = .load 8 1 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_304 : lean_amm.insns.getD 304 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_305 : lean_amm.insns.getD 305 .bad = .alu true 0xb0 3 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_306 : lean_amm.insns.getD 306 .bad = .alu true 0xb0 5 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_307 : lean_amm.insns.getD 307 .bad = .syscall 0xa22b9c85 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_308 : lean_amm.insns.getD 308 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_309 : lean_amm.insns.getD 309 .bad = .jmp true 0x10 1 (.imm 0x0) 312 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_310 : lean_amm.insns.getD 310 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_311 : lean_amm.insns.getD 311 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_312 : lean_amm.insns.getD 312 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_313 : lean_amm.insns.getD 313 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_314 : lean_amm.insns.getD 314 .bad = .jmp true 0x10 4 (.imm 0x0) 352 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_315 : lean_amm.insns.getD 315 .bad = .alu true 0xb0 6 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_316 : lean_amm.insns.getD 316 .bad = .alu true 0x0 6 (.imm 0x4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_317 : lean_amm.insns.getD 317 .bad = .alu true 0xb0 7 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_318 : lean_amm.insns.getD 318 .bad = .jmp true 0xa0 3 (.reg 6) 320 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_319 : lean_amm.insns.getD 319 .bad = .alu true 0xb0 7 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_320 : lean_amm.insns.getD 320 .bad = .jmp true 0x30 3 (.reg 6) 323 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_321 : lean_amm.insns.getD 321 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_322 : lean_amm.insns.getD 322 .bad = .ja 350 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_323 : lean_amm.insns.getD 323 .bad = .alu true 0xb0 7 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_324 : lean_amm.insns.getD 324 .bad = .alu true 0x0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_325 : lean_amm.insns.getD 325 .bad = .load 2 7 7 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_326 : lean_amm.insns.getD 326 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_327 : lean_amm.insns.getD 327 .bad = .alu true 0xb0 8 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_328 : lean_amm.insns.getD 328 .bad = .jmp true 0x10 7 (.reg 5) 330 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_329 : lean_amm.insns.getD 329 .bad = .alu true 0xb0 8 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_330 : lean_amm.insns.getD 330 .bad = .jmp true 0x50 7 (.imm 0x0) 333 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_331 : lean_amm.insns.getD 331 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_332 : lean_amm.insns.getD 332 .bad = .ja 350 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_333 : lean_amm.insns.getD 333 .bad = .jmp true 0x10 7 (.imm 0x3) 343 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_334 : lean_amm.insns.getD 334 .bad = .jmp true 0x10 7 (.imm 0x4) 343 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_335 : lean_amm.insns.getD 335 .bad = .jmp true 0x10 7 (.imm 0xa) 343 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_336 : lean_amm.insns.getD 336 .bad = .jmp true 0x10 7 (.imm 0x19) 343 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_337 : lean_amm.insns.getD 337 .bad = .jmp true 0x30 7 (.imm 0x12) 340 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_338 : lean_amm.insns.getD 338 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_339 : lean_amm.insns.getD 339 .bad = .ja 350 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_340 : lean_amm.insns.getD 340 .bad = .jmp true 0xb0 7 (.imm 0x17) 343 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_341 : lean_amm.insns.getD 341 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_342 : lean_amm.insns.getD 342 .bad = .ja 350 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_343 : lean_amm.insns.getD 343 .bad = .alu true 0x0 2 (.imm 0x2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_344 : lean_amm.insns.getD 344 .bad = .alu true 0x0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_345 : lean_amm.insns.getD 345 .bad = .load 2 2 2 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_346 : lean_amm.insns.getD 346 .bad = .alu true 0x0 6 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_347 : lean_amm.insns.getD 347 .bad = .alu true 0x0 4 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_348 : lean_amm.insns.getD 348 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_349 : lean_amm.insns.getD 349 .bad = .ja 314 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_350 : lean_amm.insns.getD 350 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_351 : lean_amm.insns.getD 351 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_352 : lean_amm.insns.getD 352 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_353 : lean_amm.insns.getD 353 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_354 : lean_amm.insns.getD 354 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_355 : lean_amm.insns.getD 355 .bad = .alu true 0xb0 7 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_356 : lean_amm.insns.getD 356 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_357 : lean_amm.insns.getD 357 .bad = .alu true 0x0 1 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_358 : lean_amm.insns.getD 358 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_359 : lean_amm.insns.getD 359 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_360 : lean_amm.insns.getD 360 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_361 : lean_amm.insns.getD 361 .bad = .jmp true 0x10 1 (.imm 0x0) 398 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_362 : lean_amm.insns.getD 362 .bad = .load 8 3 6 0x50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_363 : lean_amm.insns.getD 363 .bad = .jmp true 0x30 3 (.imm 0x52) 367 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_364 : lean_amm.insns.getD 364 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_366 : lean_amm.insns.getD 366 .bad = .ja 396 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_367 : lean_amm.insns.getD 367 .bad = .load 1 1 6 0x85 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_368 : lean_amm.insns.getD 368 .bad = .jmp true 0x50 1 (.imm 0x1) 393 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_369 : lean_amm.insns.getD 369 .bad = .jmp true 0xb0 3 (.imm 0x52) 389 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_370 : lean_amm.insns.getD 370 .bad = .jmp true 0x30 3 (.imm 0xa6) 374 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_371 : lean_amm.insns.getD 371 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_373 : lean_amm.insns.getD 373 .bad = .ja 396 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_374 : lean_amm.insns.getD 374 .bad = .load 1 1 6 0xfd := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_375 : lean_amm.insns.getD 375 .bad = .jmp true 0x10 1 (.imm 0x1) 379 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_376 : lean_amm.insns.getD 376 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_378 : lean_amm.insns.getD 378 .bad = .ja 396 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_379 : lean_amm.insns.getD 379 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_380 : lean_amm.insns.getD 380 .bad = .alu true 0x0 1 (.imm 0x58) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_381 : lean_amm.insns.getD 381 .bad = .alu true 0xb0 2 (.imm 0xa6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_382 : lean_amm.insns.getD 382 .bad = .alu true 0xb0 4 (.imm 0x40) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_383 : lean_amm.insns.getD 383 .bad = .call 314 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_384 : lean_amm.insns.getD 384 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_385 : lean_amm.insns.getD 385 .bad = .jmp true 0x50 1 (.imm 0x0) 389 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_386 : lean_amm.insns.getD 386 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_388 : lean_amm.insns.getD 388 .bad = .ja 396 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_389 : lean_amm.insns.getD 389 .bad = .load 1 1 6 0x84 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_390 : lean_amm.insns.getD 390 .bad = .store 8 7 (.reg 1) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_391 : lean_amm.insns.getD 391 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_392 : lean_amm.insns.getD 392 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_393 : lean_amm.insns.getD 393 .bad = .lddw 0 0xa00000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_395 : lean_amm.insns.getD 395 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_396 : lean_amm.insns.getD 396 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_397 : lean_amm.insns.getD 397 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_398 : lean_amm.insns.getD 398 .bad = .lddw 0 0x1200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_400 : lean_amm.insns.getD 400 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_401 : lean_amm.insns.getD 401 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_402 : lean_amm.insns.getD 402 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_403 : lean_amm.insns.getD 403 .bad = .alu true 0xb0 8 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_404 : lean_amm.insns.getD 404 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_405 : lean_amm.insns.getD 405 .bad = .alu true 0x0 1 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_406 : lean_amm.insns.getD 406 .bad = .alu true 0xb0 2 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_407 : lean_amm.insns.getD 407 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_408 : lean_amm.insns.getD 408 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_409 : lean_amm.insns.getD 409 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_410 : lean_amm.insns.getD 410 .bad = .jmp true 0x10 1 (.imm 0x0) 460 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_411 : lean_amm.insns.getD 411 .bad = .load 8 1 6 0x50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_412 : lean_amm.insns.getD 412 .bad = .jmp true 0x30 1 (.imm 0xa5) 416 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_413 : lean_amm.insns.getD 413 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_415 : lean_amm.insns.getD 415 .bad = .ja 458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_416 : lean_amm.insns.getD 416 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_417 : lean_amm.insns.getD 417 .bad = .alu true 0x0 1 (.imm 0x58) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_418 : lean_amm.insns.getD 418 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_419 : lean_amm.insns.getD 419 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_420 : lean_amm.insns.getD 420 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_421 : lean_amm.insns.getD 421 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_422 : lean_amm.insns.getD 422 .bad = .jmp true 0x50 1 (.imm 0x0) 426 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_423 : lean_amm.insns.getD 423 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_425 : lean_amm.insns.getD 425 .bad = .ja 458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_426 : lean_amm.insns.getD 426 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_427 : lean_amm.insns.getD 427 .bad = .alu true 0x0 1 (.imm 0x78) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_428 : lean_amm.insns.getD 428 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_429 : lean_amm.insns.getD 429 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_430 : lean_amm.insns.getD 430 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_431 : lean_amm.insns.getD 431 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_432 : lean_amm.insns.getD 432 .bad = .jmp true 0x50 1 (.imm 0x0) 436 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_433 : lean_amm.insns.getD 433 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_435 : lean_amm.insns.getD 435 .bad = .ja 458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_436 : lean_amm.insns.getD 436 .bad = .load 8 1 6 0x98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_437 : lean_amm.insns.getD 437 .bad = .jmp true 0x10 1 (.imm 0x0) 441 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_438 : lean_amm.insns.getD 438 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_440 : lean_amm.insns.getD 440 .bad = .ja 458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_441 : lean_amm.insns.getD 441 .bad = .load 4 1 6 0xa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_442 : lean_amm.insns.getD 442 .bad = .jmp true 0x10 1 (.imm 0x0) 446 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_443 : lean_amm.insns.getD 443 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_445 : lean_amm.insns.getD 445 .bad = .ja 458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_446 : lean_amm.insns.getD 446 .bad = .load 1 1 6 0xc4 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_447 : lean_amm.insns.getD 447 .bad = .jmp true 0x10 1 (.imm 0x1) 451 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_448 : lean_amm.insns.getD 448 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_450 : lean_amm.insns.getD 450 .bad = .ja 458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_451 : lean_amm.insns.getD 451 .bad = .load 4 1 6 0xd9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_452 : lean_amm.insns.getD 452 .bad = .jmp true 0x10 1 (.imm 0x0) 456 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_453 : lean_amm.insns.getD 453 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_455 : lean_amm.insns.getD 455 .bad = .ja 458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_456 : lean_amm.insns.getD 456 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_457 : lean_amm.insns.getD 457 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_458 : lean_amm.insns.getD 458 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_459 : lean_amm.insns.getD 459 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_460 : lean_amm.insns.getD 460 .bad = .lddw 0 0x1200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_462 : lean_amm.insns.getD 462 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_463 : lean_amm.insns.getD 463 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_464 : lean_amm.insns.getD 464 .bad = .alu true 0xb0 7 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_465 : lean_amm.insns.getD 465 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_466 : lean_amm.insns.getD 466 .bad = .alu true 0x0 1 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_467 : lean_amm.insns.getD 467 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_468 : lean_amm.insns.getD 468 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_469 : lean_amm.insns.getD 469 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_470 : lean_amm.insns.getD 470 .bad = .jmp true 0x10 1 (.imm 0x0) 510 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_471 : lean_amm.insns.getD 471 .bad = .load 8 1 6 0x50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_472 : lean_amm.insns.getD 472 .bad = .jmp true 0x10 1 (.imm 0x52) 476 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_473 : lean_amm.insns.getD 473 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_475 : lean_amm.insns.getD 475 .bad = .ja 508 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_476 : lean_amm.insns.getD 476 .bad = .load 4 1 6 0x58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_477 : lean_amm.insns.getD 477 .bad = .jmp true 0x10 1 (.imm 0x1) 481 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_478 : lean_amm.insns.getD 478 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_480 : lean_amm.insns.getD 480 .bad = .ja 508 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_481 : lean_amm.insns.getD 481 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_482 : lean_amm.insns.getD 482 .bad = .alu true 0x0 1 (.imm 0x5c) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_483 : lean_amm.insns.getD 483 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_484 : lean_amm.insns.getD 484 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_485 : lean_amm.insns.getD 485 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_486 : lean_amm.insns.getD 486 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_487 : lean_amm.insns.getD 487 .bad = .jmp true 0x50 1 (.imm 0x0) 491 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_488 : lean_amm.insns.getD 488 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_490 : lean_amm.insns.getD 490 .bad = .ja 508 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_491 : lean_amm.insns.getD 491 .bad = .load 8 1 6 0x7c := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_492 : lean_amm.insns.getD 492 .bad = .jmp true 0x10 1 (.imm 0x0) 496 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_493 : lean_amm.insns.getD 493 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_495 : lean_amm.insns.getD 495 .bad = .ja 508 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_496 : lean_amm.insns.getD 496 .bad = .load 1 1 6 0x85 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_497 : lean_amm.insns.getD 497 .bad = .jmp true 0x50 1 (.imm 0x1) 505 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_498 : lean_amm.insns.getD 498 .bad = .load 4 1 6 0x86 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_499 : lean_amm.insns.getD 499 .bad = .jmp true 0x10 1 (.imm 0x0) 503 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_500 : lean_amm.insns.getD 500 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_502 : lean_amm.insns.getD 502 .bad = .ja 508 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_503 : lean_amm.insns.getD 503 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_504 : lean_amm.insns.getD 504 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_505 : lean_amm.insns.getD 505 .bad = .lddw 0 0xa00000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_507 : lean_amm.insns.getD 507 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_508 : lean_amm.insns.getD 508 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_509 : lean_amm.insns.getD 509 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_510 : lean_amm.insns.getD 510 .bad = .lddw 0 0x1200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_512 : lean_amm.insns.getD 512 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_513 : lean_amm.insns.getD 513 .bad = .load 8 3 2 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_514 : lean_amm.insns.getD 514 .bad = .store 8 1 (.reg 3) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_515 : lean_amm.insns.getD 515 .bad = .load 8 3 2 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_516 : lean_amm.insns.getD 516 .bad = .store 8 1 (.reg 3) 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_517 : lean_amm.insns.getD 517 .bad = .load 8 3 2 0x10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_518 : lean_amm.insns.getD 518 .bad = .store 8 1 (.reg 3) 0x10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_519 : lean_amm.insns.getD 519 .bad = .load 8 2 2 0x18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_520 : lean_amm.insns.getD 520 .bad = .store 8 1 (.reg 2) 0x18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_521 : lean_amm.insns.getD 521 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_522 : lean_amm.insns.getD 522 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_523 : lean_amm.insns.getD 523 .bad = .store 8 10 (.reg 1) 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_524 : lean_amm.insns.getD 524 .bad = .alu true 0xb0 7 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_525 : lean_amm.insns.getD 525 .bad = .load 8 1 2 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_526 : lean_amm.insns.getD 526 .bad = .load 8 8 2 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_527 : lean_amm.insns.getD 527 .bad = .load 8 9 2 0x10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_528 : lean_amm.insns.getD 528 .bad = .load 8 6 2 0x18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_529 : lean_amm.insns.getD 529 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_530 : lean_amm.insns.getD 530 .bad = .alu true 0x0 0 (.imm 0xfffffffffffffea8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_531 : lean_amm.insns.getD 531 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_532 : lean_amm.insns.getD 532 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_533 : lean_amm.insns.getD 533 .bad = .alu true 0x0 0 (.imm 0xfffffffffffffed0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_534 : lean_amm.insns.getD 534 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_535 : lean_amm.insns.getD 535 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_536 : lean_amm.insns.getD 536 .bad = .alu true 0x0 0 (.imm 0xffffffffffffff10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_537 : lean_amm.insns.getD 537 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_538 : lean_amm.insns.getD 538 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_539 : lean_amm.insns.getD 539 .bad = .alu true 0x0 0 (.imm 0xfffffffffffffff0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_540 : lean_amm.insns.getD 540 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_541 : lean_amm.insns.getD 541 .bad = .store 1 10 (.imm 0xc) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_542 : lean_amm.insns.getD 542 .bad = .store 8 10 (.reg 3) 0xfffffffffffffff1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_543 : lean_amm.insns.getD 543 .bad = .store 1 10 (.reg 4) 0xfffffffffffffff9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_544 : lean_amm.insns.getD 544 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_545 : lean_amm.insns.getD 545 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_546 : lean_amm.insns.getD 546 .bad = .store 8 10 (.reg 2) 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_547 : lean_amm.insns.getD 547 .bad = .store 1 10 (.imm 0x1) 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_548 : lean_amm.insns.getD 548 .bad = .store 1 10 (.imm 0x0) 0xfffffffffffffed9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_549 : lean_amm.insns.getD 549 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_550 : lean_amm.insns.getD 550 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_551 : lean_amm.insns.getD 551 .bad = .store 8 10 (.reg 2) 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_552 : lean_amm.insns.getD 552 .bad = .store 1 10 (.imm 0x0) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_553 : lean_amm.insns.getD 553 .bad = .store 1 10 (.imm 0x0) 0xfffffffffffffee9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_554 : lean_amm.insns.getD 554 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_555 : lean_amm.insns.getD 555 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_556 : lean_amm.insns.getD 556 .bad = .store 8 10 (.reg 2) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_557 : lean_amm.insns.getD 557 .bad = .store 1 10 (.imm 0x1) 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_558 : lean_amm.insns.getD 558 .bad = .store 1 10 (.imm 0x0) 0xfffffffffffffef9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_559 : lean_amm.insns.getD 559 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_560 : lean_amm.insns.getD 560 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_561 : lean_amm.insns.getD 561 .bad = .store 8 10 (.reg 2) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_562 : lean_amm.insns.getD 562 .bad = .store 1 10 (.imm 0x0) 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_563 : lean_amm.insns.getD 563 .bad = .store 1 10 (.imm 0x1) 0xffffffffffffff09 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_564 : lean_amm.insns.getD 564 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_565 : lean_amm.insns.getD 565 .bad = .load 8 1 10 0xfffffffffffffe88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_566 : lean_amm.insns.getD 566 .bad = .call 229 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_567 : lean_amm.insns.getD 567 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_568 : lean_amm.insns.getD 568 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff48) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_569 : lean_amm.insns.getD 569 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_570 : lean_amm.insns.getD 570 .bad = .call 229 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_571 : lean_amm.insns.getD 571 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_572 : lean_amm.insns.getD 572 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff80) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_573 : lean_amm.insns.getD 573 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_574 : lean_amm.insns.getD 574 .bad = .call 229 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_575 : lean_amm.insns.getD 575 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_576 : lean_amm.insns.getD 576 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_577 : lean_amm.insns.getD 577 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_578 : lean_amm.insns.getD 578 .bad = .call 229 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_579 : lean_amm.insns.getD 579 .bad = .load 8 1 10 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_580 : lean_amm.insns.getD 580 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_581 : lean_amm.insns.getD 581 .bad = .store 8 10 (.reg 1) 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_582 : lean_amm.insns.getD 582 .bad = .load 8 0 10 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_583 : lean_amm.insns.getD 583 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_584 : lean_amm.insns.getD 584 .bad = .store 8 10 (.imm 0x4) 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_585 : lean_amm.insns.getD 585 .bad = .load 8 0 10 0xfffffffffffffe80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_586 : lean_amm.insns.getD 586 .bad = .store 8 10 (.reg 0) 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_587 : lean_amm.insns.getD 587 .bad = .store 8 10 (.imm 0xa) 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_588 : lean_amm.insns.getD 588 .bad = .jmp true 0x10 7 (.imm 0x0) 591 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_589 : lean_amm.insns.getD 589 .bad = .alu true 0xb0 1 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_590 : lean_amm.insns.getD 590 .bad = .ja 592 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_591 : lean_amm.insns.getD 591 .bad = .alu true 0xb0 1 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_592 : lean_amm.insns.getD 592 .bad = .load 8 2 10 0xfffffffffffffe88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_593 : lean_amm.insns.getD 593 .bad = .alu true 0xb0 3 (.imm 0x4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_594 : lean_amm.insns.getD 594 .bad = .alu true 0xb0 4 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_595 : lean_amm.insns.getD 595 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_596 : lean_amm.insns.getD 596 .bad = .load 8 1 10 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_597 : lean_amm.insns.getD 597 .bad = .syscall 0xa22b9c85 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_598 : lean_amm.insns.getD 598 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_599 : lean_amm.insns.getD 599 .bad = .jmp true 0x10 1 (.imm 0x0) 602 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_600 : lean_amm.insns.getD 600 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_601 : lean_amm.insns.getD 601 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_602 : lean_amm.insns.getD 602 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_603 : lean_amm.insns.getD 603 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_604 : lean_amm.insns.getD 604 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_605 : lean_amm.insns.getD 605 .bad = .store 8 10 (.reg 2) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_606 : lean_amm.insns.getD 606 .bad = .store 8 10 (.reg 3) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_607 : lean_amm.insns.getD 607 .bad = .jmp true 0xa0 4 (.imm 0x14) 899 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_608 : lean_amm.insns.getD 608 .bad = .load 1 1 6 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_609 : lean_amm.insns.getD 609 .bad = .jmp true 0x10 1 (.imm 0xff) 613 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_610 : lean_amm.insns.getD 610 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_612 : lean_amm.insns.getD 612 .bad = .ja 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_613 : lean_amm.insns.getD 613 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_614 : lean_amm.insns.getD 614 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_615 : lean_amm.insns.getD 615 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_616 : lean_amm.insns.getD 616 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_617 : lean_amm.insns.getD 617 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_618 : lean_amm.insns.getD 618 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_619 : lean_amm.insns.getD 619 .bad = .load 8 9 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_620 : lean_amm.insns.getD 620 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_621 : lean_amm.insns.getD 621 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_622 : lean_amm.insns.getD 622 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_623 : lean_amm.insns.getD 623 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_624 : lean_amm.insns.getD 624 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_625 : lean_amm.insns.getD 625 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_626 : lean_amm.insns.getD 626 .bad = .load 8 7 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_627 : lean_amm.insns.getD 627 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_628 : lean_amm.insns.getD 628 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_629 : lean_amm.insns.getD 629 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_630 : lean_amm.insns.getD 630 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_631 : lean_amm.insns.getD 631 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_632 : lean_amm.insns.getD 632 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_633 : lean_amm.insns.getD 633 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_634 : lean_amm.insns.getD 634 .bad = .store 8 10 (.reg 0) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_635 : lean_amm.insns.getD 635 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_636 : lean_amm.insns.getD 636 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_637 : lean_amm.insns.getD 637 .bad = .load 8 1 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_638 : lean_amm.insns.getD 638 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_639 : lean_amm.insns.getD 639 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_640 : lean_amm.insns.getD 640 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_641 : lean_amm.insns.getD 641 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_642 : lean_amm.insns.getD 642 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_643 : lean_amm.insns.getD 643 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_644 : lean_amm.insns.getD 644 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_645 : lean_amm.insns.getD 645 .bad = .load 8 1 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_646 : lean_amm.insns.getD 646 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_647 : lean_amm.insns.getD 647 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_648 : lean_amm.insns.getD 648 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_649 : lean_amm.insns.getD 649 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_650 : lean_amm.insns.getD 650 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_651 : lean_amm.insns.getD 651 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_652 : lean_amm.insns.getD 652 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_653 : lean_amm.insns.getD 653 .bad = .load 8 1 10 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_654 : lean_amm.insns.getD 654 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_655 : lean_amm.insns.getD 655 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_656 : lean_amm.insns.getD 656 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_657 : lean_amm.insns.getD 657 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_658 : lean_amm.insns.getD 658 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_659 : lean_amm.insns.getD 659 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_660 : lean_amm.insns.getD 660 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_661 : lean_amm.insns.getD 661 .bad = .load 8 1 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_662 : lean_amm.insns.getD 662 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_663 : lean_amm.insns.getD 663 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_664 : lean_amm.insns.getD 664 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_665 : lean_amm.insns.getD 665 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_666 : lean_amm.insns.getD 666 .bad = .store 8 10 (.reg 0) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_667 : lean_amm.insns.getD 667 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_668 : lean_amm.insns.getD 668 .bad = .call 71 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_669 : lean_amm.insns.getD 669 .bad = .alu true 0xb0 8 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_670 : lean_amm.insns.getD 670 .bad = .load 1 1 8 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_671 : lean_amm.insns.getD 671 .bad = .jmp true 0x10 1 (.imm 0xff) 679 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_672 : lean_amm.insns.getD 672 .bad = .jmp true 0x10 1 (.imm 0x7) 676 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_673 : lean_amm.insns.getD 673 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_675 : lean_amm.insns.getD 675 .bad = .ja 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_676 : lean_amm.insns.getD 676 .bad = .load 8 5 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_677 : lean_amm.insns.getD 677 .bad = .store 8 10 (.reg 5) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_678 : lean_amm.insns.getD 678 .bad = .ja 684 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_679 : lean_amm.insns.getD 679 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_680 : lean_amm.insns.getD 680 .bad = .call 94 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_681 : lean_amm.insns.getD 681 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_682 : lean_amm.insns.getD 682 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_683 : lean_amm.insns.getD 683 .bad = .store 8 10 (.reg 8) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_684 : lean_amm.insns.getD 684 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_685 : lean_amm.insns.getD 685 .bad = .call 71 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_686 : lean_amm.insns.getD 686 .bad = .store 8 10 (.reg 0) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_687 : lean_amm.insns.getD 687 .bad = .load 1 1 0 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_688 : lean_amm.insns.getD 688 .bad = .jmp true 0x10 1 (.imm 0xff) 700 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_689 : lean_amm.insns.getD 689 .bad = .jmp true 0x10 1 (.imm 0x7) 697 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_690 : lean_amm.insns.getD 690 .bad = .jmp true 0x10 1 (.imm 0x8) 694 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_691 : lean_amm.insns.getD 691 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_693 : lean_amm.insns.getD 693 .bad = .ja 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_694 : lean_amm.insns.getD 694 .bad = .load 8 5 10 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_695 : lean_amm.insns.getD 695 .bad = .store 8 10 (.reg 5) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_696 : lean_amm.insns.getD 696 .bad = .ja 706 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_697 : lean_amm.insns.getD 697 .bad = .load 8 5 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_698 : lean_amm.insns.getD 698 .bad = .store 8 10 (.reg 5) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_699 : lean_amm.insns.getD 699 .bad = .ja 706 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_700 : lean_amm.insns.getD 700 .bad = .load 8 1 10 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_701 : lean_amm.insns.getD 701 .bad = .call 94 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_702 : lean_amm.insns.getD 702 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_703 : lean_amm.insns.getD 703 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_704 : lean_amm.insns.getD 704 .bad = .load 8 5 10 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_705 : lean_amm.insns.getD 705 .bad = .store 8 10 (.reg 5) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_706 : lean_amm.insns.getD 706 .bad = .load 1 1 6 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_707 : lean_amm.insns.getD 707 .bad = .jmp true 0x10 1 (.imm 0x0) 894 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_708 : lean_amm.insns.getD 708 .bad = .load 1 1 6 0x2 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_709 : lean_amm.insns.getD 709 .bad = .jmp true 0x50 1 (.imm 0x0) 713 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_710 : lean_amm.insns.getD 710 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_712 : lean_amm.insns.getD 712 .bad = .ja 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_713 : lean_amm.insns.getD 713 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_714 : lean_amm.insns.getD 714 .bad = .alu true 0x0 1 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_715 : lean_amm.insns.getD 715 .bad = .load 8 2 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_716 : lean_amm.insns.getD 716 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_717 : lean_amm.insns.getD 717 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_718 : lean_amm.insns.getD 718 .bad = .jmp true 0x10 1 (.imm 0x0) 891 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_719 : lean_amm.insns.getD 719 .bad = .load 8 1 6 0x50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_720 : lean_amm.insns.getD 720 .bad = .jmp true 0x10 1 (.imm 0x100) 724 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_721 : lean_amm.insns.getD 721 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_723 : lean_amm.insns.getD 723 .bad = .ja 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_724 : lean_amm.insns.getD 724 .bad = .alu true 0xb0 8 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_725 : lean_amm.insns.getD 725 .bad = .alu true 0x0 8 (.imm 0x58) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_726 : lean_amm.insns.getD 726 .bad = .load 8 1 6 0x58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_727 : lean_amm.insns.getD 727 .bad = .jmp true 0x50 1 (.imm 0x0) 888 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_728 : lean_amm.insns.getD 728 .bad = .load 8 1 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_729 : lean_amm.insns.getD 729 .bad = .call 195 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_730 : lean_amm.insns.getD 730 .bad = .jmp true 0x50 0 (.imm 0x0) 898 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_731 : lean_amm.insns.getD 731 .bad = .load 8 1 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_732 : lean_amm.insns.getD 732 .bad = .call 208 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_733 : lean_amm.insns.getD 733 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_734 : lean_amm.insns.getD 734 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_735 : lean_amm.insns.getD 735 .bad = .load 8 0 10 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_736 : lean_amm.insns.getD 736 .bad = .load 1 0 0 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_737 : lean_amm.insns.getD 737 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_738 : lean_amm.insns.getD 738 .bad = .load 8 0 10 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_739 : lean_amm.insns.getD 739 .bad = .load 2 0 0 0x2 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_740 : lean_amm.insns.getD 740 .bad = .store 8 10 (.reg 0) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_741 : lean_amm.insns.getD 741 .bad = .jmp true 0xb0 0 (.imm 0x3e8) 745 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_742 : lean_amm.insns.getD 742 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_744 : lean_amm.insns.getD 744 .bad = .ja 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_745 : lean_amm.insns.getD 745 .bad = .alu true 0xb0 0 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_746 : lean_amm.insns.getD 746 .bad = .alu true 0x0 0 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_747 : lean_amm.insns.getD 747 .bad = .store 8 10 (.reg 0) 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_748 : lean_amm.insns.getD 748 .bad = .load 8 0 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_749 : lean_amm.insns.getD 749 .bad = .alu true 0x0 0 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_750 : lean_amm.insns.getD 750 .bad = .store 8 10 (.reg 0) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_751 : lean_amm.insns.getD 751 .bad = .load 8 1 10 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_752 : lean_amm.insns.getD 752 .bad = .load 8 2 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_753 : lean_amm.insns.getD 753 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_754 : lean_amm.insns.getD 754 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_755 : lean_amm.insns.getD 755 .bad = .jmp true 0x10 1 (.imm 0x0) 759 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_756 : lean_amm.insns.getD 756 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_758 : lean_amm.insns.getD 758 .bad = .ja 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_759 : lean_amm.insns.getD 759 .bad = .load 1 1 9 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_760 : lean_amm.insns.getD 760 .bad = .jmp true 0x10 1 (.imm 0x0) 764 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_761 : lean_amm.insns.getD 761 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_763 : lean_amm.insns.getD 763 .bad = .ja 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_764 : lean_amm.insns.getD 764 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_765 : lean_amm.insns.getD 765 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_766 : lean_amm.insns.getD 766 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_767 : lean_amm.insns.getD 767 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffe8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_768 : lean_amm.insns.getD 768 .bad = .store 8 10 (.reg 1) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_769 : lean_amm.insns.getD 769 .bad = .load 8 0 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_770 : lean_amm.insns.getD 770 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_771 : lean_amm.insns.getD 771 .bad = .load 8 1 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_772 : lean_amm.insns.getD 772 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_773 : lean_amm.insns.getD 773 .bad = .alu true 0xb0 4 (.imm 0x68747561) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_774 : lean_amm.insns.getD 774 .bad = .alu true 0xb0 5 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_775 : lean_amm.insns.getD 775 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_776 : lean_amm.insns.getD 776 .bad = .call 251 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_777 : lean_amm.insns.getD 777 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_778 : lean_amm.insns.getD 778 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_779 : lean_amm.insns.getD 779 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_780 : lean_amm.insns.getD 780 .bad = .alu true 0x0 3 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_781 : lean_amm.insns.getD 781 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_782 : lean_amm.insns.getD 782 .bad = .load 8 2 10 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_783 : lean_amm.insns.getD 783 .bad = .call 354 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_784 : lean_amm.insns.getD 784 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_785 : lean_amm.insns.getD 785 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_786 : lean_amm.insns.getD 786 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_787 : lean_amm.insns.getD 787 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_788 : lean_amm.insns.getD 788 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_789 : lean_amm.insns.getD 789 .bad = .alu true 0x0 3 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_790 : lean_amm.insns.getD 790 .bad = .load 8 1 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_791 : lean_amm.insns.getD 791 .bad = .load 8 2 10 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_792 : lean_amm.insns.getD 792 .bad = .call 354 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_793 : lean_amm.insns.getD 793 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_794 : lean_amm.insns.getD 794 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_795 : lean_amm.insns.getD 795 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_796 : lean_amm.insns.getD 796 .bad = .store 8 10 (.reg 0) 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_797 : lean_amm.insns.getD 797 .bad = .load 8 1 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_798 : lean_amm.insns.getD 798 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_799 : lean_amm.insns.getD 799 .bad = .load 8 3 10 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_800 : lean_amm.insns.getD 800 .bad = .alu true 0xb0 4 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_801 : lean_amm.insns.getD 801 .bad = .call 401 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_802 : lean_amm.insns.getD 802 .bad = .jmp true 0x50 0 (.imm 0x0) 898 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_803 : lean_amm.insns.getD 803 .bad = .load 8 1 10 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_804 : lean_amm.insns.getD 804 .bad = .load 8 2 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_805 : lean_amm.insns.getD 805 .bad = .load 8 3 10 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_806 : lean_amm.insns.getD 806 .bad = .alu true 0xb0 4 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_807 : lean_amm.insns.getD 807 .bad = .call 401 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_808 : lean_amm.insns.getD 808 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_809 : lean_amm.insns.getD 809 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_810 : lean_amm.insns.getD 810 .bad = .lddw 5 0x314d4d414e41454c := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_812 : lean_amm.insns.getD 812 .bad = .store 8 8 (.reg 5) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_813 : lean_amm.insns.getD 813 .bad = .load 8 5 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_814 : lean_amm.insns.getD 814 .bad = .store 1 8 (.reg 5) 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_815 : lean_amm.insns.getD 815 .bad = .load 8 5 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_816 : lean_amm.insns.getD 816 .bad = .store 1 8 (.reg 5) 0x9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_817 : lean_amm.insns.getD 817 .bad = .load 8 5 10 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_818 : lean_amm.insns.getD 818 .bad = .store 1 8 (.reg 5) 0xa := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_819 : lean_amm.insns.getD 819 .bad = .load 8 5 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_820 : lean_amm.insns.getD 820 .bad = .store 2 8 (.reg 5) 0xc := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_821 : lean_amm.insns.getD 821 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_822 : lean_amm.insns.getD 822 .bad = .alu true 0x0 1 (.imm 0x10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_823 : lean_amm.insns.getD 823 .bad = .load 8 2 10 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_824 : lean_amm.insns.getD 824 .bad = .call 513 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_825 : lean_amm.insns.getD 825 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_826 : lean_amm.insns.getD 826 .bad = .alu true 0x0 1 (.imm 0x30) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_827 : lean_amm.insns.getD 827 .bad = .load 8 2 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_828 : lean_amm.insns.getD 828 .bad = .call 513 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_829 : lean_amm.insns.getD 829 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_830 : lean_amm.insns.getD 830 .bad = .alu true 0x0 1 (.imm 0x50) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_831 : lean_amm.insns.getD 831 .bad = .load 8 2 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_832 : lean_amm.insns.getD 832 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_833 : lean_amm.insns.getD 833 .bad = .call 513 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_834 : lean_amm.insns.getD 834 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_835 : lean_amm.insns.getD 835 .bad = .alu true 0x0 1 (.imm 0x70) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_836 : lean_amm.insns.getD 836 .bad = .load 8 2 10 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_837 : lean_amm.insns.getD 837 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_838 : lean_amm.insns.getD 838 .bad = .call 513 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_839 : lean_amm.insns.getD 839 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_840 : lean_amm.insns.getD 840 .bad = .alu true 0x0 1 (.imm 0xb0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_841 : lean_amm.insns.getD 841 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_842 : lean_amm.insns.getD 842 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_843 : lean_amm.insns.getD 843 .bad = .call 513 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_844 : lean_amm.insns.getD 844 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_845 : lean_amm.insns.getD 845 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_846 : lean_amm.insns.getD 846 .bad = .load 8 1 10 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_847 : lean_amm.insns.getD 847 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_848 : lean_amm.insns.getD 848 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_849 : lean_amm.insns.getD 849 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_850 : lean_amm.insns.getD 850 .bad = .load 8 8 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_851 : lean_amm.insns.getD 851 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_852 : lean_amm.insns.getD 852 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_853 : lean_amm.insns.getD 853 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_854 : lean_amm.insns.getD 854 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_855 : lean_amm.insns.getD 855 .bad = .jmp true 0x50 0 (.imm 0x0) 898 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_856 : lean_amm.insns.getD 856 .bad = .load 8 1 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_857 : lean_amm.insns.getD 857 .bad = .load 1 2 8 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_858 : lean_amm.insns.getD 858 .bad = .jmp true 0x10 2 (.imm 0x0) 894 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_859 : lean_amm.insns.getD 859 .bad = .load 8 0 10 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_860 : lean_amm.insns.getD 860 .bad = .load 8 0 0 0x4 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_861 : lean_amm.insns.getD 861 .bad = .store 8 10 (.reg 0) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_862 : lean_amm.insns.getD 862 .bad = .load 8 9 10 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_863 : lean_amm.insns.getD 863 .bad = .load 8 9 9 0xc := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_864 : lean_amm.insns.getD 864 .bad = .jmp true 0xb0 0 (.imm 0x0) 885 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_865 : lean_amm.insns.getD 865 .bad = .jmp true 0xb0 9 (.imm 0x0) 885 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_866 : lean_amm.insns.getD 866 .bad = .load 1 4 6 0x61 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_867 : lean_amm.insns.getD 867 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_868 : lean_amm.insns.getD 868 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffc8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_869 : lean_amm.insns.getD 869 .bad = .store 8 10 (.reg 1) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_870 : lean_amm.insns.getD 870 .bad = .store 8 10 (.reg 7) 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_871 : lean_amm.insns.getD 871 .bad = .load 8 0 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_872 : lean_amm.insns.getD 872 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_873 : lean_amm.insns.getD 873 .bad = .store 8 10 (.reg 8) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_874 : lean_amm.insns.getD 874 .bad = .load 8 1 10 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_875 : lean_amm.insns.getD 875 .bad = .alu true 0xb0 3 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_876 : lean_amm.insns.getD 876 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_877 : lean_amm.insns.getD 877 .bad = .call 523 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_878 : lean_amm.insns.getD 878 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_879 : lean_amm.insns.getD 879 .bad = .jmp true 0x50 1 (.imm 0x0) 897 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_880 : lean_amm.insns.getD 880 .bad = .store 8 6 (.reg 9) 0x128 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_881 : lean_amm.insns.getD 881 .bad = .load 8 5 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_882 : lean_amm.insns.getD 882 .bad = .store 8 6 (.reg 5) 0x148 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_883 : lean_amm.insns.getD 883 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_884 : lean_amm.insns.getD 884 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_885 : lean_amm.insns.getD 885 .bad = .lddw 0 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_887 : lean_amm.insns.getD 887 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_888 : lean_amm.insns.getD 888 .bad = .lddw 0 0x900000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_890 : lean_amm.insns.getD 890 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_891 : lean_amm.insns.getD 891 .bad = .lddw 0 0x1200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_893 : lean_amm.insns.getD 893 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_894 : lean_amm.insns.getD 894 .bad = .lddw 0 0x800000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_896 : lean_amm.insns.getD 896 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_897 : lean_amm.insns.getD 897 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_898 : lean_amm.insns.getD 898 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_899 : lean_amm.insns.getD 899 .bad = .lddw 0 0x300000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_901 : lean_amm.insns.getD 901 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_902 : lean_amm.insns.getD 902 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_903 : lean_amm.insns.getD 903 .bad = .load 1 1 6 0x2 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_904 : lean_amm.insns.getD 904 .bad = .jmp true 0x10 1 (.imm 0x0) 924 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_905 : lean_amm.insns.getD 905 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_906 : lean_amm.insns.getD 906 .bad = .alu true 0x0 1 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_907 : lean_amm.insns.getD 907 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_908 : lean_amm.insns.getD 908 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_909 : lean_amm.insns.getD 909 .bad = .jmp true 0x10 1 (.imm 0x0) 921 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_910 : lean_amm.insns.getD 910 .bad = .load 8 1 6 0x50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_911 : lean_amm.insns.getD 911 .bad = .jmp true 0x50 1 (.imm 0x100) 924 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_912 : lean_amm.insns.getD 912 .bad = .load 8 1 6 0x58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_913 : lean_amm.insns.getD 913 .bad = .lddw 5 0x314d4d414e41454c := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_915 : lean_amm.insns.getD 915 .bad = .jmp true 0x10 1 (.reg 5) 919 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_916 : lean_amm.insns.getD 916 .bad = .lddw 0 0xa00000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_918 : lean_amm.insns.getD 918 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_919 : lean_amm.insns.getD 919 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_920 : lean_amm.insns.getD 920 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_921 : lean_amm.insns.getD 921 .bad = .lddw 0 0x1200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_923 : lean_amm.insns.getD 923 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_924 : lean_amm.insns.getD 924 .bad = .lddw 0 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_926 : lean_amm.insns.getD 926 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_927 : lean_amm.insns.getD 927 .bad = .alu true 0x0 1 (.imm 0x58) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_928 : lean_amm.insns.getD 928 .bad = .alu true 0x0 1 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_929 : lean_amm.insns.getD 929 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_930 : lean_amm.insns.getD 930 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_931 : lean_amm.insns.getD 931 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_932 : lean_amm.insns.getD 932 .bad = .jmp true 0x50 1 (.imm 0x0) 936 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_933 : lean_amm.insns.getD 933 .bad = .lddw 0 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_935 : lean_amm.insns.getD 935 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_936 : lean_amm.insns.getD 936 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_937 : lean_amm.insns.getD 937 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_938 : lean_amm.insns.getD 938 .bad = .jmp true 0x50 5 (.imm 0x0) 941 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_939 : lean_amm.insns.getD 939 .bad = .alu true 0xb0 1 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_940 : lean_amm.insns.getD 940 .bad = .ja 959 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_941 : lean_amm.insns.getD 941 .bad = .alu true 0xb0 6 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_942 : lean_amm.insns.getD 942 .bad = .alu true 0x70 6 (.imm 0x3f) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_943 : lean_amm.insns.getD 943 .bad = .alu true 0xb0 7 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_944 : lean_amm.insns.getD 944 .bad = .alu true 0x70 7 (.imm 0x3f) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_945 : lean_amm.insns.getD 945 .bad = .alu true 0x60 1 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_946 : lean_amm.insns.getD 946 .bad = .alu true 0x40 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_947 : lean_amm.insns.getD 947 .bad = .alu true 0x60 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_948 : lean_amm.insns.getD 948 .bad = .alu true 0x60 3 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_949 : lean_amm.insns.getD 949 .bad = .jmp true 0x50 7 (.imm 0x0) 955 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_950 : lean_amm.insns.getD 950 .bad = .jmp true 0xb0 4 (.reg 1) 955 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_951 : lean_amm.insns.getD 951 .bad = .alu true 0xb0 6 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_952 : lean_amm.insns.getD 952 .bad = .alu true 0x0 6 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_953 : lean_amm.insns.getD 953 .bad = .alu true 0xb0 5 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_954 : lean_amm.insns.getD 954 .bad = .ja 938 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_955 : lean_amm.insns.getD 955 .bad = .alu true 0x10 1 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_956 : lean_amm.insns.getD 956 .bad = .alu true 0x40 3 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_957 : lean_amm.insns.getD 957 .bad = .alu true 0x0 5 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_958 : lean_amm.insns.getD 958 .bad = .ja 938 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_959 : lean_amm.insns.getD 959 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_960 : lean_amm.insns.getD 960 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_961 : lean_amm.insns.getD 961 .bad = .alu true 0xb0 6 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_962 : lean_amm.insns.getD 962 .bad = .alu true 0xb0 7 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_963 : lean_amm.insns.getD 963 .bad = .alu false 0xb0 5 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_964 : lean_amm.insns.getD 964 .bad = .alu true 0xb0 3 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_965 : lean_amm.insns.getD 965 .bad = .alu true 0x50 3 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_966 : lean_amm.insns.getD 966 .bad = .alu true 0x70 1 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_967 : lean_amm.insns.getD 967 .bad = .alu true 0xb0 4 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_968 : lean_amm.insns.getD 968 .bad = .alu true 0x50 4 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_969 : lean_amm.insns.getD 969 .bad = .alu true 0x70 2 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_970 : lean_amm.insns.getD 970 .bad = .alu true 0xb0 8 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_971 : lean_amm.insns.getD 971 .bad = .alu true 0x20 8 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_972 : lean_amm.insns.getD 972 .bad = .alu true 0x20 3 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_973 : lean_amm.insns.getD 973 .bad = .alu true 0x20 4 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_974 : lean_amm.insns.getD 974 .bad = .alu true 0x20 1 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_975 : lean_amm.insns.getD 975 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_976 : lean_amm.insns.getD 976 .bad = .alu true 0x70 2 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_977 : lean_amm.insns.getD 977 .bad = .alu true 0xb0 9 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_978 : lean_amm.insns.getD 978 .bad = .alu true 0x50 9 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_979 : lean_amm.insns.getD 979 .bad = .alu true 0x0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_980 : lean_amm.insns.getD 980 .bad = .alu true 0xb0 9 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_981 : lean_amm.insns.getD 981 .bad = .alu true 0x50 9 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_982 : lean_amm.insns.getD 982 .bad = .alu true 0x0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_983 : lean_amm.insns.getD 983 .bad = .alu true 0x50 8 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_984 : lean_amm.insns.getD 984 .bad = .alu true 0xb0 9 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_985 : lean_amm.insns.getD 985 .bad = .alu true 0x60 9 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_986 : lean_amm.insns.getD 986 .bad = .alu true 0x40 8 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_987 : lean_amm.insns.getD 987 .bad = .alu true 0x70 3 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_988 : lean_amm.insns.getD 988 .bad = .alu true 0x0 1 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_989 : lean_amm.insns.getD 989 .bad = .alu true 0x70 4 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_990 : lean_amm.insns.getD 990 .bad = .alu true 0x0 1 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_991 : lean_amm.insns.getD 991 .bad = .alu true 0x70 2 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_992 : lean_amm.insns.getD 992 .bad = .alu true 0x0 1 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_993 : lean_amm.insns.getD 993 .bad = .jmp true 0x10 1 (.imm 0x0) 1007 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_994 : lean_amm.insns.getD 994 .bad = .jmp true 0xa0 1 (.reg 6) 998 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_995 : lean_amm.insns.getD 995 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_997 : lean_amm.insns.getD 997 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_998 : lean_amm.insns.getD 998 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_999 : lean_amm.insns.getD 999 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1000 : lean_amm.insns.getD 1000 .bad = .alu true 0xb0 4 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1001 : lean_amm.insns.getD 1001 .bad = .alu true 0xb0 5 (.imm 0x40) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1002 : lean_amm.insns.getD 1002 .bad = .call 938 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1003 : lean_amm.insns.getD 1003 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1004 : lean_amm.insns.getD 1004 .bad = .store 8 7 (.reg 1) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1005 : lean_amm.insns.getD 1005 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1006 : lean_amm.insns.getD 1006 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1007 : lean_amm.insns.getD 1007 .bad = .jmp true 0x10 6 (.imm 0x0) 1010 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1008 : lean_amm.insns.getD 1008 .bad = .alu true 0x30 8 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1009 : lean_amm.insns.getD 1009 .bad = .ja 1011 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1010 : lean_amm.insns.getD 1010 .bad = .alu true 0xb0 8 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1011 : lean_amm.insns.getD 1011 .bad = .store 8 7 (.reg 8) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1012 : lean_amm.insns.getD 1012 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1013 : lean_amm.insns.getD 1013 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1014 : lean_amm.insns.getD 1014 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1015 : lean_amm.insns.getD 1015 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1016 : lean_amm.insns.getD 1016 .bad = .alu true 0xb0 8 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1017 : lean_amm.insns.getD 1017 .bad = .alu true 0xb0 9 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1018 : lean_amm.insns.getD 1018 .bad = .jmp true 0x10 8 (.imm 0x0) 1051 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1019 : lean_amm.insns.getD 1019 .bad = .jmp true 0x10 6 (.imm 0x0) 1048 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1020 : lean_amm.insns.getD 1020 .bad = .jmp true 0x10 7 (.imm 0x0) 1045 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1021 : lean_amm.insns.getD 1021 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1022 : lean_amm.insns.getD 1022 .bad = .alu true 0x40 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1023 : lean_amm.insns.getD 1023 .bad = .alu false 0xb0 5 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1024 : lean_amm.insns.getD 1024 .bad = .jmp true 0xb0 1 (.reg 5) 1037 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1025 : lean_amm.insns.getD 1025 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1026 : lean_amm.insns.getD 1026 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1027 : lean_amm.insns.getD 1027 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1028 : lean_amm.insns.getD 1028 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1029 : lean_amm.insns.getD 1029 .bad = .alu true 0xb0 3 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1030 : lean_amm.insns.getD 1030 .bad = .call 961 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1031 : lean_amm.insns.getD 1031 .bad = .jmp true 0x50 0 (.imm 0x0) 1036 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1032 : lean_amm.insns.getD 1032 .bad = .load 8 1 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1033 : lean_amm.insns.getD 1033 .bad = .store 8 9 (.reg 1) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1034 : lean_amm.insns.getD 1034 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1035 : lean_amm.insns.getD 1035 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1036 : lean_amm.insns.getD 1036 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1037 : lean_amm.insns.getD 1037 .bad = .alu true 0x20 6 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1038 : lean_amm.insns.getD 1038 .bad = .jmp true 0x10 8 (.imm 0x0) 1041 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1039 : lean_amm.insns.getD 1039 .bad = .alu true 0x30 6 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1040 : lean_amm.insns.getD 1040 .bad = .ja 1042 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1041 : lean_amm.insns.getD 1041 .bad = .alu true 0xb0 6 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1042 : lean_amm.insns.getD 1042 .bad = .store 8 9 (.reg 6) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1043 : lean_amm.insns.getD 1043 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1044 : lean_amm.insns.getD 1044 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1045 : lean_amm.insns.getD 1045 .bad = .store 8 9 (.imm 0x0) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1046 : lean_amm.insns.getD 1046 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1047 : lean_amm.insns.getD 1047 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1048 : lean_amm.insns.getD 1048 .bad = .store 8 9 (.imm 0x0) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1049 : lean_amm.insns.getD 1049 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1050 : lean_amm.insns.getD 1050 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1051 : lean_amm.insns.getD 1051 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1053 : lean_amm.insns.getD 1053 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1054 : lean_amm.insns.getD 1054 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1055 : lean_amm.insns.getD 1055 .bad = .alu true 0xb0 7 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1056 : lean_amm.insns.getD 1056 .bad = .alu true 0xb0 8 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1057 : lean_amm.insns.getD 1057 .bad = .alu true 0xb0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1058 : lean_amm.insns.getD 1058 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1059 : lean_amm.insns.getD 1059 .bad = .alu true 0x0 0 (.imm 0xfffffffffffffef0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1060 : lean_amm.insns.getD 1060 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1061 : lean_amm.insns.getD 1061 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1062 : lean_amm.insns.getD 1062 .bad = .alu true 0x0 0 (.imm 0xffffffffffffff18) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1063 : lean_amm.insns.getD 1063 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1064 : lean_amm.insns.getD 1064 .bad = .alu true 0xb0 9 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1065 : lean_amm.insns.getD 1065 .bad = .alu true 0x0 9 (.imm 0xffffffffffffff48) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1066 : lean_amm.insns.getD 1066 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1067 : lean_amm.insns.getD 1067 .bad = .alu true 0x0 0 (.imm 0xfffffffffffffff0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1068 : lean_amm.insns.getD 1068 .bad = .store 8 10 (.reg 0) 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1069 : lean_amm.insns.getD 1069 .bad = .store 1 10 (.imm 0x8) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1070 : lean_amm.insns.getD 1070 .bad = .store 8 10 (.reg 1) 0xfffffffffffffff1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1071 : lean_amm.insns.getD 1071 .bad = .alu true 0xb0 1 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1072 : lean_amm.insns.getD 1072 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1073 : lean_amm.insns.getD 1073 .bad = .store 8 10 (.reg 1) 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1074 : lean_amm.insns.getD 1074 .bad = .store 1 10 (.imm 0x1) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1075 : lean_amm.insns.getD 1075 .bad = .store 1 10 (.imm 0x0) 0xffffffffffffff21 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1076 : lean_amm.insns.getD 1076 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1077 : lean_amm.insns.getD 1077 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1078 : lean_amm.insns.getD 1078 .bad = .store 8 10 (.reg 1) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1079 : lean_amm.insns.getD 1079 .bad = .store 1 10 (.imm 0x1) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1080 : lean_amm.insns.getD 1080 .bad = .store 1 10 (.imm 0x0) 0xffffffffffffff31 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1081 : lean_amm.insns.getD 1081 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1082 : lean_amm.insns.getD 1082 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1083 : lean_amm.insns.getD 1083 .bad = .store 8 10 (.reg 1) 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1084 : lean_amm.insns.getD 1084 .bad = .store 1 10 (.imm 0x0) 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1085 : lean_amm.insns.getD 1085 .bad = .store 1 10 (.imm 0x1) 0xffffffffffffff41 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1086 : lean_amm.insns.getD 1086 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1087 : lean_amm.insns.getD 1087 .bad = .call 229 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1088 : lean_amm.insns.getD 1088 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1089 : lean_amm.insns.getD 1089 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff80) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1090 : lean_amm.insns.getD 1090 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1091 : lean_amm.insns.getD 1091 .bad = .call 229 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1092 : lean_amm.insns.getD 1092 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1093 : lean_amm.insns.getD 1093 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1094 : lean_amm.insns.getD 1094 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1095 : lean_amm.insns.getD 1095 .bad = .call 229 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1096 : lean_amm.insns.getD 1096 .bad = .alu true 0x0 6 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1097 : lean_amm.insns.getD 1097 .bad = .store 8 10 (.reg 6) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1098 : lean_amm.insns.getD 1098 .bad = .load 8 0 10 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1099 : lean_amm.insns.getD 1099 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1100 : lean_amm.insns.getD 1100 .bad = .store 8 10 (.imm 0x3) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1101 : lean_amm.insns.getD 1101 .bad = .load 8 0 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1102 : lean_amm.insns.getD 1102 .bad = .store 8 10 (.reg 0) 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1103 : lean_amm.insns.getD 1103 .bad = .store 8 10 (.imm 0x9) 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1104 : lean_amm.insns.getD 1104 .bad = .load 8 1 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1105 : lean_amm.insns.getD 1105 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1106 : lean_amm.insns.getD 1106 .bad = .alu true 0xb0 3 (.imm 0x3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1107 : lean_amm.insns.getD 1107 .bad = .alu true 0xb0 4 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1108 : lean_amm.insns.getD 1108 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1109 : lean_amm.insns.getD 1109 .bad = .syscall 0xa22b9c85 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1110 : lean_amm.insns.getD 1110 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1111 : lean_amm.insns.getD 1111 .bad = .jmp true 0x10 1 (.imm 0x0) 1114 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1112 : lean_amm.insns.getD 1112 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1113 : lean_amm.insns.getD 1113 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1114 : lean_amm.insns.getD 1114 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1115 : lean_amm.insns.getD 1115 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1116 : lean_amm.insns.getD 1116 .bad = .store 8 10 (.reg 1) 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1117 : lean_amm.insns.getD 1117 .bad = .store 8 10 (.reg 2) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1118 : lean_amm.insns.getD 1118 .bad = .store 8 10 (.reg 3) 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1119 : lean_amm.insns.getD 1119 .bad = .jmp true 0xa0 4 (.imm 0x19) 1448 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1120 : lean_amm.insns.getD 1120 .bad = .load 1 1 1 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1121 : lean_amm.insns.getD 1121 .bad = .jmp true 0x50 1 (.imm 0xff) 1445 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1122 : lean_amm.insns.getD 1122 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1123 : lean_amm.insns.getD 1123 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1124 : lean_amm.insns.getD 1124 .bad = .load 8 1 10 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1125 : lean_amm.insns.getD 1125 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1126 : lean_amm.insns.getD 1126 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1127 : lean_amm.insns.getD 1127 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1128 : lean_amm.insns.getD 1128 .bad = .load 8 9 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1129 : lean_amm.insns.getD 1129 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1130 : lean_amm.insns.getD 1130 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1131 : lean_amm.insns.getD 1131 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1132 : lean_amm.insns.getD 1132 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1133 : lean_amm.insns.getD 1133 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1134 : lean_amm.insns.getD 1134 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1135 : lean_amm.insns.getD 1135 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1136 : lean_amm.insns.getD 1136 .bad = .store 8 10 (.reg 0) 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1137 : lean_amm.insns.getD 1137 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1138 : lean_amm.insns.getD 1138 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1139 : lean_amm.insns.getD 1139 .bad = .load 8 1 10 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1140 : lean_amm.insns.getD 1140 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1141 : lean_amm.insns.getD 1141 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1142 : lean_amm.insns.getD 1142 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1143 : lean_amm.insns.getD 1143 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1144 : lean_amm.insns.getD 1144 .bad = .store 8 10 (.reg 0) 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1145 : lean_amm.insns.getD 1145 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1146 : lean_amm.insns.getD 1146 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1147 : lean_amm.insns.getD 1147 .bad = .load 8 1 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1148 : lean_amm.insns.getD 1148 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1149 : lean_amm.insns.getD 1149 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1150 : lean_amm.insns.getD 1150 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1151 : lean_amm.insns.getD 1151 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1152 : lean_amm.insns.getD 1152 .bad = .store 8 10 (.reg 0) 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1153 : lean_amm.insns.getD 1153 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1154 : lean_amm.insns.getD 1154 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1155 : lean_amm.insns.getD 1155 .bad = .load 8 1 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1156 : lean_amm.insns.getD 1156 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1157 : lean_amm.insns.getD 1157 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1158 : lean_amm.insns.getD 1158 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1159 : lean_amm.insns.getD 1159 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1160 : lean_amm.insns.getD 1160 .bad = .store 8 10 (.reg 0) 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1161 : lean_amm.insns.getD 1161 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1162 : lean_amm.insns.getD 1162 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1163 : lean_amm.insns.getD 1163 .bad = .load 8 1 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1164 : lean_amm.insns.getD 1164 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1165 : lean_amm.insns.getD 1165 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1166 : lean_amm.insns.getD 1166 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1167 : lean_amm.insns.getD 1167 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1168 : lean_amm.insns.getD 1168 .bad = .store 8 10 (.reg 0) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1169 : lean_amm.insns.getD 1169 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1170 : lean_amm.insns.getD 1170 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1171 : lean_amm.insns.getD 1171 .bad = .load 8 1 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1172 : lean_amm.insns.getD 1172 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1173 : lean_amm.insns.getD 1173 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1174 : lean_amm.insns.getD 1174 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1175 : lean_amm.insns.getD 1175 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1176 : lean_amm.insns.getD 1176 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1177 : lean_amm.insns.getD 1177 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1178 : lean_amm.insns.getD 1178 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1179 : lean_amm.insns.getD 1179 .bad = .load 8 1 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1180 : lean_amm.insns.getD 1180 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1181 : lean_amm.insns.getD 1181 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1182 : lean_amm.insns.getD 1182 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1183 : lean_amm.insns.getD 1183 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1184 : lean_amm.insns.getD 1184 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1185 : lean_amm.insns.getD 1185 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1186 : lean_amm.insns.getD 1186 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1187 : lean_amm.insns.getD 1187 .bad = .load 8 1 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1188 : lean_amm.insns.getD 1188 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1189 : lean_amm.insns.getD 1189 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1190 : lean_amm.insns.getD 1190 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1191 : lean_amm.insns.getD 1191 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1192 : lean_amm.insns.getD 1192 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1193 : lean_amm.insns.getD 1193 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1194 : lean_amm.insns.getD 1194 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1195 : lean_amm.insns.getD 1195 .bad = .load 8 1 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1196 : lean_amm.insns.getD 1196 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1197 : lean_amm.insns.getD 1197 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1198 : lean_amm.insns.getD 1198 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1199 : lean_amm.insns.getD 1199 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1200 : lean_amm.insns.getD 1200 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1201 : lean_amm.insns.getD 1201 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1202 : lean_amm.insns.getD 1202 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1203 : lean_amm.insns.getD 1203 .bad = .load 8 1 10 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1204 : lean_amm.insns.getD 1204 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1205 : lean_amm.insns.getD 1205 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1206 : lean_amm.insns.getD 1206 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1207 : lean_amm.insns.getD 1207 .bad = .load 8 8 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1208 : lean_amm.insns.getD 1208 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1209 : lean_amm.insns.getD 1209 .bad = .call 71 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1210 : lean_amm.insns.getD 1210 .bad = .alu true 0xb0 7 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1211 : lean_amm.insns.getD 1211 .bad = .load 1 1 7 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1212 : lean_amm.insns.getD 1212 .bad = .jmp true 0x10 1 (.imm 0xff) 1216 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1213 : lean_amm.insns.getD 1213 .bad = .jmp true 0x50 1 (.imm 0xb) 1445 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1214 : lean_amm.insns.getD 1214 .bad = .store 8 10 (.reg 8) 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1215 : lean_amm.insns.getD 1215 .bad = .ja 1221 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1216 : lean_amm.insns.getD 1216 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1217 : lean_amm.insns.getD 1217 .bad = .call 94 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1218 : lean_amm.insns.getD 1218 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1219 : lean_amm.insns.getD 1219 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1220 : lean_amm.insns.getD 1220 .bad = .store 8 10 (.reg 7) 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1221 : lean_amm.insns.getD 1221 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1222 : lean_amm.insns.getD 1222 .bad = .call 71 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1223 : lean_amm.insns.getD 1223 .bad = .alu true 0xb0 7 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1224 : lean_amm.insns.getD 1224 .bad = .load 1 1 7 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1225 : lean_amm.insns.getD 1225 .bad = .jmp true 0x10 1 (.imm 0xff) 1233 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1226 : lean_amm.insns.getD 1226 .bad = .jmp true 0x10 1 (.imm 0xb) 1231 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1227 : lean_amm.insns.getD 1227 .bad = .jmp true 0x50 1 (.imm 0xc) 1445 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1228 : lean_amm.insns.getD 1228 .bad = .load 8 5 10 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1229 : lean_amm.insns.getD 1229 .bad = .store 8 10 (.reg 5) 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1230 : lean_amm.insns.getD 1230 .bad = .ja 1238 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1231 : lean_amm.insns.getD 1231 .bad = .store 8 10 (.reg 8) 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1232 : lean_amm.insns.getD 1232 .bad = .ja 1238 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1233 : lean_amm.insns.getD 1233 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1234 : lean_amm.insns.getD 1234 .bad = .call 94 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1235 : lean_amm.insns.getD 1235 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1236 : lean_amm.insns.getD 1236 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1237 : lean_amm.insns.getD 1237 .bad = .store 8 10 (.reg 7) 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1238 : lean_amm.insns.getD 1238 .bad = .load 8 1 10 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1239 : lean_amm.insns.getD 1239 .bad = .load 1 1 1 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1240 : lean_amm.insns.getD 1240 .bad = .jmp true 0x10 1 (.imm 0x0) 1440 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1241 : lean_amm.insns.getD 1241 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1242 : lean_amm.insns.getD 1242 .bad = .load 8 2 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1243 : lean_amm.insns.getD 1243 .bad = .call 902 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1244 : lean_amm.insns.getD 1244 .bad = .jmp true 0x50 0 (.imm 0x0) 1444 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1245 : lean_amm.insns.getD 1245 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1246 : lean_amm.insns.getD 1246 .bad = .call 208 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1247 : lean_amm.insns.getD 1247 .bad = .jmp true 0x50 0 (.imm 0x0) 1444 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1248 : lean_amm.insns.getD 1248 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1249 : lean_amm.insns.getD 1249 .bad = .load 8 2 10 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1250 : lean_amm.insns.getD 1250 .bad = .alu true 0xb0 3 (.imm 0xb0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1251 : lean_amm.insns.getD 1251 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1252 : lean_amm.insns.getD 1252 .bad = .jmp true 0x50 0 (.imm 0x0) 1444 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1253 : lean_amm.insns.getD 1253 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1254 : lean_amm.insns.getD 1254 .bad = .load 8 2 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1255 : lean_amm.insns.getD 1255 .bad = .alu true 0xb0 3 (.imm 0x10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1256 : lean_amm.insns.getD 1256 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1257 : lean_amm.insns.getD 1257 .bad = .jmp true 0x50 0 (.imm 0x0) 1444 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1258 : lean_amm.insns.getD 1258 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1259 : lean_amm.insns.getD 1259 .bad = .load 8 2 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1260 : lean_amm.insns.getD 1260 .bad = .alu true 0xb0 3 (.imm 0x30) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1261 : lean_amm.insns.getD 1261 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1262 : lean_amm.insns.getD 1262 .bad = .jmp true 0x50 0 (.imm 0x0) 1444 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1263 : lean_amm.insns.getD 1263 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1264 : lean_amm.insns.getD 1264 .bad = .load 8 2 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1265 : lean_amm.insns.getD 1265 .bad = .alu true 0xb0 3 (.imm 0x50) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1266 : lean_amm.insns.getD 1266 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1267 : lean_amm.insns.getD 1267 .bad = .jmp true 0x50 0 (.imm 0x0) 1444 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1268 : lean_amm.insns.getD 1268 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1269 : lean_amm.insns.getD 1269 .bad = .load 8 2 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1270 : lean_amm.insns.getD 1270 .bad = .alu true 0xb0 3 (.imm 0x70) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1271 : lean_amm.insns.getD 1271 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1272 : lean_amm.insns.getD 1272 .bad = .jmp true 0x50 0 (.imm 0x0) 1444 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1273 : lean_amm.insns.getD 1273 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1274 : lean_amm.insns.getD 1274 .bad = .load 8 2 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1275 : lean_amm.insns.getD 1275 .bad = .alu true 0xb0 3 (.imm 0x90) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1276 : lean_amm.insns.getD 1276 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1277 : lean_amm.insns.getD 1277 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1278 : lean_amm.insns.getD 1278 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1279 : lean_amm.insns.getD 1279 .bad = .load 8 7 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1280 : lean_amm.insns.getD 1280 .bad = .load 8 7 7 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1281 : lean_amm.insns.getD 1281 .bad = .load 8 0 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1282 : lean_amm.insns.getD 1282 .bad = .load 8 0 0 0x9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1283 : lean_amm.insns.getD 1283 .bad = .store 8 10 (.reg 0) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1284 : lean_amm.insns.getD 1284 .bad = .load 8 0 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1285 : lean_amm.insns.getD 1285 .bad = .load 8 0 0 0x11 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1286 : lean_amm.insns.getD 1286 .bad = .store 8 10 (.reg 0) 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1287 : lean_amm.insns.getD 1287 .bad = .load 8 1 9 0x140 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1288 : lean_amm.insns.getD 1288 .bad = .load 8 2 9 0x148 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1289 : lean_amm.insns.getD 1289 .bad = .jmp true 0x50 1 (.imm 0x0) 1437 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1290 : lean_amm.insns.getD 1290 .bad = .jmp true 0x50 2 (.imm 0x0) 1437 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1291 : lean_amm.insns.getD 1291 .bad = .load 8 0 9 0x128 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1292 : lean_amm.insns.getD 1292 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1293 : lean_amm.insns.getD 1293 .bad = .load 8 0 9 0x130 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1294 : lean_amm.insns.getD 1294 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1295 : lean_amm.insns.getD 1295 .bad = .load 8 6 9 0x138 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1296 : lean_amm.insns.getD 1296 .bad = .jmp true 0xb0 7 (.imm 0x0) 1437 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1297 : lean_amm.insns.getD 1297 .bad = .jmp true 0xb0 6 (.imm 0x3e8) 1437 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1298 : lean_amm.insns.getD 1298 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1299 : lean_amm.insns.getD 1299 .bad = .alu true 0x0 1 (.imm 0xfffffffffffffc18) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1300 : lean_amm.insns.getD 1300 .bad = .jmp true 0x20 7 (.reg 1) 1437 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1301 : lean_amm.insns.getD 1301 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1302 : lean_amm.insns.getD 1302 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1303 : lean_amm.insns.getD 1303 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1304 : lean_amm.insns.getD 1304 .bad = .load 8 2 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1305 : lean_amm.insns.getD 1305 .bad = .alu true 0xb0 3 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1306 : lean_amm.insns.getD 1306 .bad = .call 1014 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1307 : lean_amm.insns.getD 1307 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1308 : lean_amm.insns.getD 1308 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1309 : lean_amm.insns.getD 1309 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1310 : lean_amm.insns.getD 1310 .bad = .store 8 10 (.reg 0) 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1311 : lean_amm.insns.getD 1311 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1312 : lean_amm.insns.getD 1312 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1313 : lean_amm.insns.getD 1313 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1314 : lean_amm.insns.getD 1314 .bad = .load 8 2 10 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1315 : lean_amm.insns.getD 1315 .bad = .alu true 0xb0 3 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1316 : lean_amm.insns.getD 1316 .bad = .call 1014 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1317 : lean_amm.insns.getD 1317 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1318 : lean_amm.insns.getD 1318 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1319 : lean_amm.insns.getD 1319 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1320 : lean_amm.insns.getD 1320 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1321 : lean_amm.insns.getD 1321 .bad = .load 8 0 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1322 : lean_amm.insns.getD 1322 .bad = .load 8 5 10 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1323 : lean_amm.insns.getD 1323 .bad = .jmp true 0xb0 0 (.reg 5) 1327 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1324 : lean_amm.insns.getD 1324 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1326 : lean_amm.insns.getD 1326 .bad = .ja 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1327 : lean_amm.insns.getD 1327 .bad = .load 8 0 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1328 : lean_amm.insns.getD 1328 .bad = .load 8 5 10 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1329 : lean_amm.insns.getD 1329 .bad = .jmp true 0xb0 0 (.reg 5) 1333 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1330 : lean_amm.insns.getD 1330 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1332 : lean_amm.insns.getD 1332 .bad = .ja 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1333 : lean_amm.insns.getD 1333 .bad = .load 8 0 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1334 : lean_amm.insns.getD 1334 .bad = .load 8 5 10 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1335 : lean_amm.insns.getD 1335 .bad = .alu true 0x10 0 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1336 : lean_amm.insns.getD 1336 .bad = .store 8 10 (.reg 0) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1337 : lean_amm.insns.getD 1337 .bad = .load 8 0 10 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1338 : lean_amm.insns.getD 1338 .bad = .load 8 5 10 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1339 : lean_amm.insns.getD 1339 .bad = .alu true 0x10 0 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1340 : lean_amm.insns.getD 1340 .bad = .store 8 10 (.reg 0) 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1341 : lean_amm.insns.getD 1341 .bad = .alu true 0xb0 0 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1342 : lean_amm.insns.getD 1342 .bad = .alu true 0x10 0 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1343 : lean_amm.insns.getD 1343 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1344 : lean_amm.insns.getD 1344 .bad = .load 1 6 9 0x60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1345 : lean_amm.insns.getD 1345 .bad = .load 1 0 9 0x61 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1346 : lean_amm.insns.getD 1346 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1347 : lean_amm.insns.getD 1347 .bad = .load 1 0 9 0x62 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1348 : lean_amm.insns.getD 1348 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1349 : lean_amm.insns.getD 1349 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1350 : lean_amm.insns.getD 1350 .bad = .load 8 2 10 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1351 : lean_amm.insns.getD 1351 .bad = .load 8 3 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1352 : lean_amm.insns.getD 1352 .bad = .load 8 4 10 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1353 : lean_amm.insns.getD 1353 .bad = .alu true 0xb0 5 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1354 : lean_amm.insns.getD 1354 .bad = .call 1054 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1355 : lean_amm.insns.getD 1355 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1356 : lean_amm.insns.getD 1356 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1357 : lean_amm.insns.getD 1357 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1358 : lean_amm.insns.getD 1358 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff90) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1359 : lean_amm.insns.getD 1359 .bad = .load 8 0 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1360 : lean_amm.insns.getD 1360 .bad = .store 8 10 (.reg 0) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1361 : lean_amm.insns.getD 1361 .bad = .load 8 0 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1362 : lean_amm.insns.getD 1362 .bad = .store 8 10 (.reg 0) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1363 : lean_amm.insns.getD 1363 .bad = .load 8 0 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1364 : lean_amm.insns.getD 1364 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1365 : lean_amm.insns.getD 1365 .bad = .load 8 0 10 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1366 : lean_amm.insns.getD 1366 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1367 : lean_amm.insns.getD 1367 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1368 : lean_amm.insns.getD 1368 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffb0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1369 : lean_amm.insns.getD 1369 .bad = .store 4 10 (.imm 0x68747561) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1370 : lean_amm.insns.getD 1370 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1371 : lean_amm.insns.getD 1371 .bad = .alu true 0x0 3 (.imm 0xffffffffffffffb4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1372 : lean_amm.insns.getD 1372 .bad = .store 1 10 (.reg 6) 0xffffffffffffffb4 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1373 : lean_amm.insns.getD 1373 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1374 : lean_amm.insns.getD 1374 .bad = .alu true 0x0 4 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1375 : lean_amm.insns.getD 1375 .bad = .store 8 10 (.reg 1) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1376 : lean_amm.insns.getD 1376 .bad = .store 8 10 (.imm 0x4) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1377 : lean_amm.insns.getD 1377 .bad = .alu true 0xb0 7 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1378 : lean_amm.insns.getD 1378 .bad = .alu true 0x0 7 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1379 : lean_amm.insns.getD 1379 .bad = .store 8 10 (.reg 7) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1380 : lean_amm.insns.getD 1380 .bad = .store 8 10 (.imm 0x20) 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1381 : lean_amm.insns.getD 1381 .bad = .store 8 10 (.reg 3) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1382 : lean_amm.insns.getD 1382 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1383 : lean_amm.insns.getD 1383 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1384 : lean_amm.insns.getD 1384 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffe8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1385 : lean_amm.insns.getD 1385 .bad = .store 8 10 (.reg 4) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1386 : lean_amm.insns.getD 1386 .bad = .store 8 10 (.imm 0x3) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1387 : lean_amm.insns.getD 1387 .bad = .load 8 3 10 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1388 : lean_amm.insns.getD 1388 .bad = .load 8 4 10 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1389 : lean_amm.insns.getD 1389 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1390 : lean_amm.insns.getD 1390 .bad = .load 8 1 10 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1391 : lean_amm.insns.getD 1391 .bad = .call 523 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1392 : lean_amm.insns.getD 1392 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1393 : lean_amm.insns.getD 1393 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1394 : lean_amm.insns.getD 1394 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1395 : lean_amm.insns.getD 1395 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff28) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1396 : lean_amm.insns.getD 1396 .bad = .load 8 0 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1397 : lean_amm.insns.getD 1397 .bad = .store 8 10 (.reg 0) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1398 : lean_amm.insns.getD 1398 .bad = .load 8 0 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1399 : lean_amm.insns.getD 1399 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1400 : lean_amm.insns.getD 1400 .bad = .load 8 0 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1401 : lean_amm.insns.getD 1401 .bad = .store 8 10 (.reg 0) 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1402 : lean_amm.insns.getD 1402 .bad = .load 8 0 10 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1403 : lean_amm.insns.getD 1403 .bad = .store 8 10 (.reg 0) 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1404 : lean_amm.insns.getD 1404 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1405 : lean_amm.insns.getD 1405 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff48) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1406 : lean_amm.insns.getD 1406 .bad = .store 4 10 (.imm 0x68747561) 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1407 : lean_amm.insns.getD 1407 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1408 : lean_amm.insns.getD 1408 .bad = .alu true 0x0 3 (.imm 0xffffffffffffff4c) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1409 : lean_amm.insns.getD 1409 .bad = .store 1 10 (.reg 6) 0xffffffffffffff4c := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1410 : lean_amm.insns.getD 1410 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1411 : lean_amm.insns.getD 1411 .bad = .alu true 0x0 4 (.imm 0xffffffffffffff50) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1412 : lean_amm.insns.getD 1412 .bad = .store 8 10 (.reg 1) 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1413 : lean_amm.insns.getD 1413 .bad = .store 8 10 (.imm 0x4) 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1414 : lean_amm.insns.getD 1414 .bad = .store 8 10 (.reg 7) 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1415 : lean_amm.insns.getD 1415 .bad = .store 8 10 (.imm 0x20) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1416 : lean_amm.insns.getD 1416 .bad = .store 8 10 (.reg 3) 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1417 : lean_amm.insns.getD 1417 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1418 : lean_amm.insns.getD 1418 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1419 : lean_amm.insns.getD 1419 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff80) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1420 : lean_amm.insns.getD 1420 .bad = .store 8 10 (.reg 4) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1421 : lean_amm.insns.getD 1421 .bad = .store 8 10 (.imm 0x3) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1422 : lean_amm.insns.getD 1422 .bad = .load 8 3 10 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1423 : lean_amm.insns.getD 1423 .bad = .load 8 4 10 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1424 : lean_amm.insns.getD 1424 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1425 : lean_amm.insns.getD 1425 .bad = .load 8 1 10 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1426 : lean_amm.insns.getD 1426 .bad = .call 523 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1427 : lean_amm.insns.getD 1427 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1428 : lean_amm.insns.getD 1428 .bad = .jmp true 0x50 1 (.imm 0x0) 1443 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1429 : lean_amm.insns.getD 1429 .bad = .load 8 5 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1430 : lean_amm.insns.getD 1430 .bad = .store 8 9 (.reg 5) 0x128 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1431 : lean_amm.insns.getD 1431 .bad = .load 8 5 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1432 : lean_amm.insns.getD 1432 .bad = .store 8 9 (.reg 5) 0x130 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1433 : lean_amm.insns.getD 1433 .bad = .load 8 5 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1434 : lean_amm.insns.getD 1434 .bad = .store 8 9 (.reg 5) 0x138 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1435 : lean_amm.insns.getD 1435 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1436 : lean_amm.insns.getD 1436 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1437 : lean_amm.insns.getD 1437 .bad = .lddw 0 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1439 : lean_amm.insns.getD 1439 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1440 : lean_amm.insns.getD 1440 .bad = .lddw 0 0x800000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1442 : lean_amm.insns.getD 1442 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1443 : lean_amm.insns.getD 1443 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1444 : lean_amm.insns.getD 1444 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1445 : lean_amm.insns.getD 1445 .bad = .lddw 0 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1447 : lean_amm.insns.getD 1447 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1448 : lean_amm.insns.getD 1448 .bad = .lddw 0 0x300000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1450 : lean_amm.insns.getD 1450 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1451 : lean_amm.insns.getD 1451 .bad = .store 8 10 (.reg 1) 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1452 : lean_amm.insns.getD 1452 .bad = .store 8 10 (.reg 2) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1453 : lean_amm.insns.getD 1453 .bad = .store 8 10 (.reg 3) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1454 : lean_amm.insns.getD 1454 .bad = .jmp true 0xa0 4 (.imm 0x12) 1794 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1455 : lean_amm.insns.getD 1455 .bad = .load 1 1 1 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1456 : lean_amm.insns.getD 1456 .bad = .jmp true 0x50 1 (.imm 0xff) 1791 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1457 : lean_amm.insns.getD 1457 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1458 : lean_amm.insns.getD 1458 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1459 : lean_amm.insns.getD 1459 .bad = .load 8 1 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1460 : lean_amm.insns.getD 1460 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1461 : lean_amm.insns.getD 1461 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1462 : lean_amm.insns.getD 1462 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1463 : lean_amm.insns.getD 1463 .bad = .load 8 9 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1464 : lean_amm.insns.getD 1464 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1465 : lean_amm.insns.getD 1465 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1466 : lean_amm.insns.getD 1466 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1467 : lean_amm.insns.getD 1467 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1468 : lean_amm.insns.getD 1468 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1469 : lean_amm.insns.getD 1469 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1470 : lean_amm.insns.getD 1470 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1471 : lean_amm.insns.getD 1471 .bad = .store 8 10 (.reg 0) 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1472 : lean_amm.insns.getD 1472 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1473 : lean_amm.insns.getD 1473 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1474 : lean_amm.insns.getD 1474 .bad = .load 8 1 10 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1475 : lean_amm.insns.getD 1475 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1476 : lean_amm.insns.getD 1476 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1477 : lean_amm.insns.getD 1477 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1478 : lean_amm.insns.getD 1478 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1479 : lean_amm.insns.getD 1479 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1480 : lean_amm.insns.getD 1480 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1481 : lean_amm.insns.getD 1481 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1482 : lean_amm.insns.getD 1482 .bad = .load 8 1 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1483 : lean_amm.insns.getD 1483 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1484 : lean_amm.insns.getD 1484 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1485 : lean_amm.insns.getD 1485 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1486 : lean_amm.insns.getD 1486 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1487 : lean_amm.insns.getD 1487 .bad = .store 8 10 (.reg 0) 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1488 : lean_amm.insns.getD 1488 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1489 : lean_amm.insns.getD 1489 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1490 : lean_amm.insns.getD 1490 .bad = .load 8 1 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1491 : lean_amm.insns.getD 1491 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1492 : lean_amm.insns.getD 1492 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1493 : lean_amm.insns.getD 1493 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1494 : lean_amm.insns.getD 1494 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1495 : lean_amm.insns.getD 1495 .bad = .store 8 10 (.reg 0) 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1496 : lean_amm.insns.getD 1496 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1497 : lean_amm.insns.getD 1497 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1498 : lean_amm.insns.getD 1498 .bad = .load 8 1 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1499 : lean_amm.insns.getD 1499 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1500 : lean_amm.insns.getD 1500 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1501 : lean_amm.insns.getD 1501 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1502 : lean_amm.insns.getD 1502 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1503 : lean_amm.insns.getD 1503 .bad = .store 8 10 (.reg 0) 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1504 : lean_amm.insns.getD 1504 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1505 : lean_amm.insns.getD 1505 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1506 : lean_amm.insns.getD 1506 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1507 : lean_amm.insns.getD 1507 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1508 : lean_amm.insns.getD 1508 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1509 : lean_amm.insns.getD 1509 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1510 : lean_amm.insns.getD 1510 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1511 : lean_amm.insns.getD 1511 .bad = .store 8 10 (.reg 0) 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1512 : lean_amm.insns.getD 1512 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1513 : lean_amm.insns.getD 1513 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1514 : lean_amm.insns.getD 1514 .bad = .load 8 1 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1515 : lean_amm.insns.getD 1515 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1516 : lean_amm.insns.getD 1516 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1517 : lean_amm.insns.getD 1517 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1518 : lean_amm.insns.getD 1518 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1519 : lean_amm.insns.getD 1519 .bad = .store 8 10 (.reg 0) 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1520 : lean_amm.insns.getD 1520 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1521 : lean_amm.insns.getD 1521 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1522 : lean_amm.insns.getD 1522 .bad = .load 8 1 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1523 : lean_amm.insns.getD 1523 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1524 : lean_amm.insns.getD 1524 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1525 : lean_amm.insns.getD 1525 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1526 : lean_amm.insns.getD 1526 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1527 : lean_amm.insns.getD 1527 .bad = .store 8 10 (.reg 0) 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1528 : lean_amm.insns.getD 1528 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1529 : lean_amm.insns.getD 1529 .bad = .call 94 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1530 : lean_amm.insns.getD 1530 .bad = .jmp true 0x50 0 (.imm 0x0) 1790 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1531 : lean_amm.insns.getD 1531 .bad = .load 8 1 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1532 : lean_amm.insns.getD 1532 .bad = .call 71 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1533 : lean_amm.insns.getD 1533 .bad = .alu true 0xb0 8 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1534 : lean_amm.insns.getD 1534 .bad = .load 1 1 8 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1535 : lean_amm.insns.getD 1535 .bad = .jmp true 0x10 1 (.imm 0xff) 1540 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1536 : lean_amm.insns.getD 1536 .bad = .jmp true 0x50 1 (.imm 0x9) 1791 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1537 : lean_amm.insns.getD 1537 .bad = .load 8 5 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1538 : lean_amm.insns.getD 1538 .bad = .store 8 10 (.reg 5) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1539 : lean_amm.insns.getD 1539 .bad = .ja 1545 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1540 : lean_amm.insns.getD 1540 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1541 : lean_amm.insns.getD 1541 .bad = .call 94 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1542 : lean_amm.insns.getD 1542 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1543 : lean_amm.insns.getD 1543 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1544 : lean_amm.insns.getD 1544 .bad = .store 8 10 (.reg 8) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1545 : lean_amm.insns.getD 1545 .bad = .load 8 1 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1546 : lean_amm.insns.getD 1546 .bad = .load 1 1 1 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1547 : lean_amm.insns.getD 1547 .bad = .jmp true 0x10 1 (.imm 0x0) 1786 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1548 : lean_amm.insns.getD 1548 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1549 : lean_amm.insns.getD 1549 .bad = .load 8 2 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1550 : lean_amm.insns.getD 1550 .bad = .call 902 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1551 : lean_amm.insns.getD 1551 .bad = .jmp true 0x50 0 (.imm 0x0) 1790 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1552 : lean_amm.insns.getD 1552 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1553 : lean_amm.insns.getD 1553 .bad = .load 8 2 10 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1554 : lean_amm.insns.getD 1554 .bad = .alu true 0xb0 3 (.imm 0xb0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1555 : lean_amm.insns.getD 1555 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1556 : lean_amm.insns.getD 1556 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1557 : lean_amm.insns.getD 1557 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1558 : lean_amm.insns.getD 1558 .bad = .load 8 8 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1559 : lean_amm.insns.getD 1559 .bad = .load 1 8 8 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1560 : lean_amm.insns.getD 1560 .bad = .load 8 0 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1561 : lean_amm.insns.getD 1561 .bad = .load 8 0 0 0x2 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1562 : lean_amm.insns.getD 1562 .bad = .store 8 10 (.reg 0) 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1563 : lean_amm.insns.getD 1563 .bad = .load 8 0 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1564 : lean_amm.insns.getD 1564 .bad = .load 8 0 0 0xa := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1565 : lean_amm.insns.getD 1565 .bad = .store 8 10 (.reg 0) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1566 : lean_amm.insns.getD 1566 .bad = .load 8 0 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1567 : lean_amm.insns.getD 1567 .bad = .jmp true 0xb0 0 (.imm 0x0) 1783 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1568 : lean_amm.insns.getD 1568 .bad = .jmp true 0x20 8 (.imm 0x1) 1783 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1569 : lean_amm.insns.getD 1569 .bad = .alu true 0xb0 6 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1570 : lean_amm.insns.getD 1570 .bad = .alu true 0x0 6 (.imm 0x58) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1571 : lean_amm.insns.getD 1571 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1572 : lean_amm.insns.getD 1572 .bad = .alu true 0xb0 7 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1573 : lean_amm.insns.getD 1573 .bad = .jmp true 0x10 8 (.reg 5) 1575 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1574 : lean_amm.insns.getD 1574 .bad = .alu true 0xb0 7 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1575 : lean_amm.insns.getD 1575 .bad = .jmp true 0x10 8 (.imm 0x0) 1578 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1576 : lean_amm.insns.getD 1576 .bad = .alu true 0xb0 3 (.imm 0x30) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1577 : lean_amm.insns.getD 1577 .bad = .ja 1579 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1578 : lean_amm.insns.getD 1578 .bad = .alu true 0xb0 3 (.imm 0x10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1579 : lean_amm.insns.getD 1579 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1580 : lean_amm.insns.getD 1580 .bad = .load 8 2 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1581 : lean_amm.insns.getD 1581 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1582 : lean_amm.insns.getD 1582 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1583 : lean_amm.insns.getD 1583 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1584 : lean_amm.insns.getD 1584 .bad = .jmp true 0x10 8 (.imm 0x0) 1587 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1585 : lean_amm.insns.getD 1585 .bad = .alu true 0xb0 3 (.imm 0x10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1586 : lean_amm.insns.getD 1586 .bad = .ja 1588 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1587 : lean_amm.insns.getD 1587 .bad = .alu true 0xb0 3 (.imm 0x30) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1588 : lean_amm.insns.getD 1588 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1589 : lean_amm.insns.getD 1589 .bad = .load 8 2 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1590 : lean_amm.insns.getD 1590 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1591 : lean_amm.insns.getD 1591 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1592 : lean_amm.insns.getD 1592 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1593 : lean_amm.insns.getD 1593 .bad = .jmp true 0x10 8 (.imm 0x0) 1596 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1594 : lean_amm.insns.getD 1594 .bad = .alu true 0xb0 3 (.imm 0x70) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1595 : lean_amm.insns.getD 1595 .bad = .ja 1597 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1596 : lean_amm.insns.getD 1596 .bad = .alu true 0xb0 3 (.imm 0x50) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1597 : lean_amm.insns.getD 1597 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1598 : lean_amm.insns.getD 1598 .bad = .load 8 2 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1599 : lean_amm.insns.getD 1599 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1600 : lean_amm.insns.getD 1600 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1601 : lean_amm.insns.getD 1601 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1602 : lean_amm.insns.getD 1602 .bad = .jmp true 0x10 8 (.imm 0x0) 1605 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1603 : lean_amm.insns.getD 1603 .bad = .alu true 0xb0 3 (.imm 0x50) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1604 : lean_amm.insns.getD 1604 .bad = .ja 1606 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1605 : lean_amm.insns.getD 1605 .bad = .alu true 0xb0 3 (.imm 0x70) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1606 : lean_amm.insns.getD 1606 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1607 : lean_amm.insns.getD 1607 .bad = .load 8 2 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1608 : lean_amm.insns.getD 1608 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1609 : lean_amm.insns.getD 1609 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1610 : lean_amm.insns.getD 1610 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1611 : lean_amm.insns.getD 1611 .bad = .jmp true 0x10 8 (.imm 0x0) 1614 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1612 : lean_amm.insns.getD 1612 .bad = .alu true 0xb0 1 (.imm 0xd8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1613 : lean_amm.insns.getD 1613 .bad = .ja 1615 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1614 : lean_amm.insns.getD 1614 .bad = .alu true 0xb0 1 (.imm 0xd0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1615 : lean_amm.insns.getD 1615 .bad = .alu true 0xb0 0 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1616 : lean_amm.insns.getD 1616 .bad = .alu true 0x0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1617 : lean_amm.insns.getD 1617 .bad = .store 8 10 (.reg 0) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1618 : lean_amm.insns.getD 1618 .bad = .load 8 0 0 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1619 : lean_amm.insns.getD 1619 .bad = .store 8 10 (.reg 0) 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1620 : lean_amm.insns.getD 1620 .bad = .jmp true 0x50 7 (.imm 0x0) 1623 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1621 : lean_amm.insns.getD 1621 .bad = .alu true 0xb0 1 (.imm 0xd0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1622 : lean_amm.insns.getD 1622 .bad = .ja 1624 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1623 : lean_amm.insns.getD 1623 .bad = .alu true 0xb0 1 (.imm 0xd8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1624 : lean_amm.insns.getD 1624 .bad = .alu true 0xb0 0 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1625 : lean_amm.insns.getD 1625 .bad = .alu true 0x0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1626 : lean_amm.insns.getD 1626 .bad = .store 8 10 (.reg 0) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1627 : lean_amm.insns.getD 1627 .bad = .load 8 0 0 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1628 : lean_amm.insns.getD 1628 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1629 : lean_amm.insns.getD 1629 .bad = .jmp true 0x50 7 (.imm 0x0) 1632 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1630 : lean_amm.insns.getD 1630 .bad = .alu true 0xb0 1 (.imm 0xa) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1631 : lean_amm.insns.getD 1631 .bad = .ja 1633 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1632 : lean_amm.insns.getD 1632 .bad = .alu true 0xb0 1 (.imm 0x9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1633 : lean_amm.insns.getD 1633 .bad = .alu true 0x0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1634 : lean_amm.insns.getD 1634 .bad = .load 1 0 1 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1635 : lean_amm.insns.getD 1635 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1636 : lean_amm.insns.getD 1636 .bad = .jmp true 0x50 7 (.imm 0x0) 1639 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1637 : lean_amm.insns.getD 1637 .bad = .alu true 0xb0 1 (.imm 0x9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1638 : lean_amm.insns.getD 1638 .bad = .ja 1640 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1639 : lean_amm.insns.getD 1639 .bad = .alu true 0xb0 1 (.imm 0xa) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1640 : lean_amm.insns.getD 1640 .bad = .alu true 0x0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1641 : lean_amm.insns.getD 1641 .bad = .load 1 0 1 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1642 : lean_amm.insns.getD 1642 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1643 : lean_amm.insns.getD 1643 .bad = .load 2 1 6 0xc := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1644 : lean_amm.insns.getD 1644 .bad = .load 1 0 6 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1645 : lean_amm.insns.getD 1645 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1646 : lean_amm.insns.getD 1646 .bad = .jmp true 0x50 7 (.imm 0x0) 1649 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1647 : lean_amm.insns.getD 1647 .bad = .alu true 0xb0 2 (.imm 0xf0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1648 : lean_amm.insns.getD 1648 .bad = .ja 1650 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1649 : lean_amm.insns.getD 1649 .bad = .alu true 0xb0 2 (.imm 0xe8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1650 : lean_amm.insns.getD 1650 .bad = .alu true 0x0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1651 : lean_amm.insns.getD 1651 .bad = .load 8 2 2 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1652 : lean_amm.insns.getD 1652 .bad = .jmp true 0x50 7 (.imm 0x0) 1655 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1653 : lean_amm.insns.getD 1653 .bad = .alu true 0xb0 3 (.imm 0xe8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1654 : lean_amm.insns.getD 1654 .bad = .ja 1656 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1655 : lean_amm.insns.getD 1655 .bad = .alu true 0xb0 3 (.imm 0xf0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1656 : lean_amm.insns.getD 1656 .bad = .alu true 0x0 6 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1657 : lean_amm.insns.getD 1657 .bad = .load 8 3 6 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1658 : lean_amm.insns.getD 1658 .bad = .load 8 6 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1659 : lean_amm.insns.getD 1659 .bad = .alu true 0x0 6 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1660 : lean_amm.insns.getD 1660 .bad = .load 8 0 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1661 : lean_amm.insns.getD 1661 .bad = .jmp true 0x20 0 (.reg 6) 1780 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1662 : lean_amm.insns.getD 1662 .bad = .load 8 7 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1663 : lean_amm.insns.getD 1663 .bad = .alu true 0x0 7 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1664 : lean_amm.insns.getD 1664 .bad = .load 8 0 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1665 : lean_amm.insns.getD 1665 .bad = .jmp true 0x20 0 (.reg 7) 1780 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1666 : lean_amm.insns.getD 1666 .bad = .jmp true 0xb0 6 (.imm 0x0) 1777 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1667 : lean_amm.insns.getD 1667 .bad = .jmp true 0xb0 7 (.imm 0x0) 1777 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1668 : lean_amm.insns.getD 1668 .bad = .jmp true 0xb0 1 (.imm 0x3e8) 1672 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1669 : lean_amm.insns.getD 1669 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1671 : lean_amm.insns.getD 1671 .bad = .ja 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1672 : lean_amm.insns.getD 1672 .bad = .alu true 0xb0 2 (.imm 0x2710) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1673 : lean_amm.insns.getD 1673 .bad = .alu true 0x10 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1674 : lean_amm.insns.getD 1674 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1675 : lean_amm.insns.getD 1675 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1676 : lean_amm.insns.getD 1676 .bad = .load 8 1 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1677 : lean_amm.insns.getD 1677 .bad = .alu true 0xb0 3 (.imm 0x2710) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1678 : lean_amm.insns.getD 1678 .bad = .call 1014 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1679 : lean_amm.insns.getD 1679 .bad = .jmp true 0x50 0 (.imm 0x0) 1790 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1680 : lean_amm.insns.getD 1680 .bad = .load 8 1 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1681 : lean_amm.insns.getD 1681 .bad = .alu true 0xb0 3 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1682 : lean_amm.insns.getD 1682 .bad = .alu true 0x0 3 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1683 : lean_amm.insns.getD 1683 .bad = .jmp true 0x20 6 (.reg 3) 1780 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1684 : lean_amm.insns.getD 1684 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1685 : lean_amm.insns.getD 1685 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1686 : lean_amm.insns.getD 1686 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1687 : lean_amm.insns.getD 1687 .bad = .call 1014 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1688 : lean_amm.insns.getD 1688 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1689 : lean_amm.insns.getD 1689 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1690 : lean_amm.insns.getD 1690 .bad = .load 8 8 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1691 : lean_amm.insns.getD 1691 .bad = .jmp true 0x20 8 (.imm 0x0) 1695 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1692 : lean_amm.insns.getD 1692 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1694 : lean_amm.insns.getD 1694 .bad = .ja 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1695 : lean_amm.insns.getD 1695 .bad = .load 8 0 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1696 : lean_amm.insns.getD 1696 .bad = .jmp true 0xb0 0 (.reg 8) 1700 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1697 : lean_amm.insns.getD 1697 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1699 : lean_amm.insns.getD 1699 .bad = .ja 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1700 : lean_amm.insns.getD 1700 .bad = .jmp true 0xa0 8 (.reg 7) 1704 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1701 : lean_amm.insns.getD 1701 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1703 : lean_amm.insns.getD 1703 .bad = .ja 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1704 : lean_amm.insns.getD 1704 .bad = .load 8 5 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1705 : lean_amm.insns.getD 1705 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1706 : lean_amm.insns.getD 1706 .bad = .alu true 0x0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1707 : lean_amm.insns.getD 1707 .bad = .jmp true 0x20 6 (.reg 1) 1780 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1708 : lean_amm.insns.getD 1708 .bad = .load 8 5 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1709 : lean_amm.insns.getD 1709 .bad = .jmp true 0x30 8 (.reg 5) 1777 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1710 : lean_amm.insns.getD 1710 .bad = .load 8 6 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1711 : lean_amm.insns.getD 1711 .bad = .load 8 5 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1712 : lean_amm.insns.getD 1712 .bad = .alu true 0x0 6 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1713 : lean_amm.insns.getD 1713 .bad = .load 8 0 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1714 : lean_amm.insns.getD 1714 .bad = .jmp true 0x20 0 (.reg 6) 1780 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1715 : lean_amm.insns.getD 1715 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1716 : lean_amm.insns.getD 1716 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffd8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1717 : lean_amm.insns.getD 1717 .bad = .load 8 0 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1718 : lean_amm.insns.getD 1718 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1719 : lean_amm.insns.getD 1719 .bad = .load 8 0 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1720 : lean_amm.insns.getD 1720 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1721 : lean_amm.insns.getD 1721 .bad = .load 8 0 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1722 : lean_amm.insns.getD 1722 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1723 : lean_amm.insns.getD 1723 .bad = .load 8 0 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1724 : lean_amm.insns.getD 1724 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1725 : lean_amm.insns.getD 1725 .bad = .load 8 1 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1726 : lean_amm.insns.getD 1726 .bad = .load 8 3 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1727 : lean_amm.insns.getD 1727 .bad = .load 8 4 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1728 : lean_amm.insns.getD 1728 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1729 : lean_amm.insns.getD 1729 .bad = .call 523 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1730 : lean_amm.insns.getD 1730 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1731 : lean_amm.insns.getD 1731 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1732 : lean_amm.insns.getD 1732 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1733 : lean_amm.insns.getD 1733 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff70) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1734 : lean_amm.insns.getD 1734 .bad = .load 8 0 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1735 : lean_amm.insns.getD 1735 .bad = .store 8 10 (.reg 0) 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1736 : lean_amm.insns.getD 1736 .bad = .load 8 0 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1737 : lean_amm.insns.getD 1737 .bad = .store 8 10 (.reg 0) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1738 : lean_amm.insns.getD 1738 .bad = .load 8 0 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1739 : lean_amm.insns.getD 1739 .bad = .store 8 10 (.reg 0) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1740 : lean_amm.insns.getD 1740 .bad = .load 8 0 10 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1741 : lean_amm.insns.getD 1741 .bad = .store 8 10 (.reg 0) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1742 : lean_amm.insns.getD 1742 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1743 : lean_amm.insns.getD 1743 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff90) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1744 : lean_amm.insns.getD 1744 .bad = .store 4 10 (.imm 0x68747561) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1745 : lean_amm.insns.getD 1745 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1746 : lean_amm.insns.getD 1746 .bad = .alu true 0x0 3 (.imm 0xffffffffffffff94) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1747 : lean_amm.insns.getD 1747 .bad = .load 8 0 10 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1748 : lean_amm.insns.getD 1748 .bad = .store 1 10 (.reg 0) 0xffffffffffffff94 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1749 : lean_amm.insns.getD 1749 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1750 : lean_amm.insns.getD 1750 .bad = .alu true 0x0 4 (.imm 0xffffffffffffff98) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1751 : lean_amm.insns.getD 1751 .bad = .store 8 10 (.reg 1) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1752 : lean_amm.insns.getD 1752 .bad = .store 8 10 (.imm 0x4) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1753 : lean_amm.insns.getD 1753 .bad = .alu true 0x0 9 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1754 : lean_amm.insns.getD 1754 .bad = .store 8 10 (.reg 9) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1755 : lean_amm.insns.getD 1755 .bad = .store 8 10 (.imm 0x20) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1756 : lean_amm.insns.getD 1756 .bad = .store 8 10 (.reg 3) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1757 : lean_amm.insns.getD 1757 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1758 : lean_amm.insns.getD 1758 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1759 : lean_amm.insns.getD 1759 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffc8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1760 : lean_amm.insns.getD 1760 .bad = .store 8 10 (.reg 4) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1761 : lean_amm.insns.getD 1761 .bad = .store 8 10 (.imm 0x3) 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1762 : lean_amm.insns.getD 1762 .bad = .alu true 0xb0 3 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1763 : lean_amm.insns.getD 1763 .bad = .load 8 4 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1764 : lean_amm.insns.getD 1764 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1765 : lean_amm.insns.getD 1765 .bad = .load 8 1 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1766 : lean_amm.insns.getD 1766 .bad = .call 523 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1767 : lean_amm.insns.getD 1767 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1768 : lean_amm.insns.getD 1768 .bad = .jmp true 0x50 1 (.imm 0x0) 1789 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1769 : lean_amm.insns.getD 1769 .bad = .load 8 0 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1770 : lean_amm.insns.getD 1770 .bad = .store 8 0 (.reg 6) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1771 : lean_amm.insns.getD 1771 .bad = .load 8 1 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1772 : lean_amm.insns.getD 1772 .bad = .alu true 0x10 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1773 : lean_amm.insns.getD 1773 .bad = .load 8 0 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1774 : lean_amm.insns.getD 1774 .bad = .store 8 0 (.reg 1) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1775 : lean_amm.insns.getD 1775 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1776 : lean_amm.insns.getD 1776 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1777 : lean_amm.insns.getD 1777 .bad = .lddw 0 0x600000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1779 : lean_amm.insns.getD 1779 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1780 : lean_amm.insns.getD 1780 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1782 : lean_amm.insns.getD 1782 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1783 : lean_amm.insns.getD 1783 .bad = .lddw 0 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1785 : lean_amm.insns.getD 1785 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1786 : lean_amm.insns.getD 1786 .bad = .lddw 0 0x800000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1788 : lean_amm.insns.getD 1788 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1789 : lean_amm.insns.getD 1789 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1790 : lean_amm.insns.getD 1790 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1791 : lean_amm.insns.getD 1791 .bad = .lddw 0 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1793 : lean_amm.insns.getD 1793 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1794 : lean_amm.insns.getD 1794 .bad = .lddw 0 0x300000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1796 : lean_amm.insns.getD 1796 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1797 : lean_amm.insns.getD 1797 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1798 : lean_amm.insns.getD 1798 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1799 : lean_amm.insns.getD 1799 .bad = .alu true 0xb0 8 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1800 : lean_amm.insns.getD 1800 .bad = .alu true 0xb0 9 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1801 : lean_amm.insns.getD 1801 .bad = .jmp true 0x10 8 (.imm 0x0) 1853 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1802 : lean_amm.insns.getD 1802 .bad = .jmp true 0x10 6 (.imm 0x0) 1850 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1803 : lean_amm.insns.getD 1803 .bad = .jmp true 0x10 7 (.imm 0x0) 1847 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1804 : lean_amm.insns.getD 1804 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1805 : lean_amm.insns.getD 1805 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1806 : lean_amm.insns.getD 1806 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1807 : lean_amm.insns.getD 1807 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1808 : lean_amm.insns.getD 1808 .bad = .alu true 0xb0 3 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1809 : lean_amm.insns.getD 1809 .bad = .call 1014 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1810 : lean_amm.insns.getD 1810 .bad = .jmp true 0x50 0 (.imm 0x0) 1846 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1811 : lean_amm.insns.getD 1811 .bad = .load 8 1 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1812 : lean_amm.insns.getD 1812 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1813 : lean_amm.insns.getD 1813 .bad = .alu true 0x40 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1814 : lean_amm.insns.getD 1814 .bad = .alu false 0xb0 5 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1815 : lean_amm.insns.getD 1815 .bad = .jmp true 0xb0 2 (.reg 5) 1830 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1816 : lean_amm.insns.getD 1816 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1817 : lean_amm.insns.getD 1817 .bad = .alu true 0x20 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1818 : lean_amm.insns.getD 1818 .bad = .alu true 0xb0 3 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1819 : lean_amm.insns.getD 1819 .bad = .alu true 0x20 3 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1820 : lean_amm.insns.getD 1820 .bad = .jmp true 0x10 2 (.reg 3) 1827 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1821 : lean_amm.insns.getD 1821 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1822 : lean_amm.insns.getD 1822 .bad = .alu true 0x0 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1823 : lean_amm.insns.getD 1823 .bad = .jmp true 0x20 1 (.reg 2) 1853 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1824 : lean_amm.insns.getD 1824 .bad = .store 8 9 (.reg 2) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1825 : lean_amm.insns.getD 1825 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1826 : lean_amm.insns.getD 1826 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1827 : lean_amm.insns.getD 1827 .bad = .store 8 9 (.reg 1) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1828 : lean_amm.insns.getD 1828 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1829 : lean_amm.insns.getD 1829 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1830 : lean_amm.insns.getD 1830 .bad = .alu true 0x20 6 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1831 : lean_amm.insns.getD 1831 .bad = .jmp true 0x10 8 (.imm 0x0) 1836 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1832 : lean_amm.insns.getD 1832 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1833 : lean_amm.insns.getD 1833 .bad = .alu true 0x90 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1834 : lean_amm.insns.getD 1834 .bad = .jmp true 0x50 2 (.imm 0x0) 1837 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1835 : lean_amm.insns.getD 1835 .bad = .ja 1843 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1836 : lean_amm.insns.getD 1836 .bad = .jmp true 0x10 6 (.imm 0x0) 1843 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1837 : lean_amm.insns.getD 1837 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1838 : lean_amm.insns.getD 1838 .bad = .alu true 0x0 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1839 : lean_amm.insns.getD 1839 .bad = .jmp true 0x20 1 (.reg 2) 1853 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1840 : lean_amm.insns.getD 1840 .bad = .store 8 9 (.reg 2) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1841 : lean_amm.insns.getD 1841 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1842 : lean_amm.insns.getD 1842 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1843 : lean_amm.insns.getD 1843 .bad = .store 8 9 (.reg 1) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1844 : lean_amm.insns.getD 1844 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1845 : lean_amm.insns.getD 1845 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1846 : lean_amm.insns.getD 1846 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1847 : lean_amm.insns.getD 1847 .bad = .store 8 9 (.imm 0x0) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1848 : lean_amm.insns.getD 1848 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1849 : lean_amm.insns.getD 1849 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1850 : lean_amm.insns.getD 1850 .bad = .store 8 9 (.imm 0x0) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1851 : lean_amm.insns.getD 1851 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1852 : lean_amm.insns.getD 1852 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1853 : lean_amm.insns.getD 1853 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1855 : lean_amm.insns.getD 1855 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1856 : lean_amm.insns.getD 1856 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1857 : lean_amm.insns.getD 1857 .bad = .store 8 10 (.reg 4) 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1858 : lean_amm.insns.getD 1858 .bad = .load 8 1 2 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1859 : lean_amm.insns.getD 1859 .bad = .load 8 8 2 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1860 : lean_amm.insns.getD 1860 .bad = .load 8 9 2 0x10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1861 : lean_amm.insns.getD 1861 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1862 : lean_amm.insns.getD 1862 .bad = .alu true 0x0 0 (.imm 0xfffffffffffffef0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1863 : lean_amm.insns.getD 1863 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1864 : lean_amm.insns.getD 1864 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1865 : lean_amm.insns.getD 1865 .bad = .alu true 0x0 0 (.imm 0xffffffffffffff18) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1866 : lean_amm.insns.getD 1866 .bad = .store 8 10 (.reg 0) 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1867 : lean_amm.insns.getD 1867 .bad = .alu true 0xb0 7 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1868 : lean_amm.insns.getD 1868 .bad = .alu true 0x0 7 (.imm 0xffffffffffffff48) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1869 : lean_amm.insns.getD 1869 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1870 : lean_amm.insns.getD 1870 .bad = .alu true 0x0 0 (.imm 0xfffffffffffffff0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1871 : lean_amm.insns.getD 1871 .bad = .store 8 10 (.reg 0) 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1872 : lean_amm.insns.getD 1872 .bad = .store 1 10 (.imm 0x7) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1873 : lean_amm.insns.getD 1873 .bad = .store 8 10 (.reg 3) 0xfffffffffffffff1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1874 : lean_amm.insns.getD 1874 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1875 : lean_amm.insns.getD 1875 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1876 : lean_amm.insns.getD 1876 .bad = .store 8 10 (.reg 2) 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1877 : lean_amm.insns.getD 1877 .bad = .store 1 10 (.imm 0x1) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1878 : lean_amm.insns.getD 1878 .bad = .store 1 10 (.imm 0x0) 0xffffffffffffff21 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1879 : lean_amm.insns.getD 1879 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1880 : lean_amm.insns.getD 1880 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1881 : lean_amm.insns.getD 1881 .bad = .store 8 10 (.reg 2) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1882 : lean_amm.insns.getD 1882 .bad = .store 1 10 (.imm 0x1) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1883 : lean_amm.insns.getD 1883 .bad = .store 1 10 (.imm 0x0) 0xffffffffffffff31 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1884 : lean_amm.insns.getD 1884 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1885 : lean_amm.insns.getD 1885 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1886 : lean_amm.insns.getD 1886 .bad = .store 8 10 (.reg 2) 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1887 : lean_amm.insns.getD 1887 .bad = .store 1 10 (.imm 0x0) 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1888 : lean_amm.insns.getD 1888 .bad = .store 1 10 (.imm 0x1) 0xffffffffffffff41 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1889 : lean_amm.insns.getD 1889 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1890 : lean_amm.insns.getD 1890 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1891 : lean_amm.insns.getD 1891 .bad = .call 229 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1892 : lean_amm.insns.getD 1892 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1893 : lean_amm.insns.getD 1893 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff80) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1894 : lean_amm.insns.getD 1894 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1895 : lean_amm.insns.getD 1895 .bad = .call 229 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1896 : lean_amm.insns.getD 1896 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1897 : lean_amm.insns.getD 1897 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1898 : lean_amm.insns.getD 1898 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1899 : lean_amm.insns.getD 1899 .bad = .call 229 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1900 : lean_amm.insns.getD 1900 .bad = .alu true 0x0 6 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1901 : lean_amm.insns.getD 1901 .bad = .store 8 10 (.reg 6) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1902 : lean_amm.insns.getD 1902 .bad = .load 8 0 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1903 : lean_amm.insns.getD 1903 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1904 : lean_amm.insns.getD 1904 .bad = .store 8 10 (.imm 0x3) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1905 : lean_amm.insns.getD 1905 .bad = .load 8 0 10 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1906 : lean_amm.insns.getD 1906 .bad = .store 8 10 (.reg 0) 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1907 : lean_amm.insns.getD 1907 .bad = .store 8 10 (.imm 0x9) 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1908 : lean_amm.insns.getD 1908 .bad = .load 8 1 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1909 : lean_amm.insns.getD 1909 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1910 : lean_amm.insns.getD 1910 .bad = .alu true 0xb0 3 (.imm 0x3) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1911 : lean_amm.insns.getD 1911 .bad = .load 8 4 10 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1912 : lean_amm.insns.getD 1912 .bad = .alu true 0xb0 5 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1913 : lean_amm.insns.getD 1913 .bad = .syscall 0xa22b9c85 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1914 : lean_amm.insns.getD 1914 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1915 : lean_amm.insns.getD 1915 .bad = .jmp true 0x10 1 (.imm 0x0) 1918 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1916 : lean_amm.insns.getD 1916 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1917 : lean_amm.insns.getD 1917 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1918 : lean_amm.insns.getD 1918 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1919 : lean_amm.insns.getD 1919 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1920 : lean_amm.insns.getD 1920 .bad = .jmp true 0xb0 1 (.imm 0x1) 1960 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1921 : lean_amm.insns.getD 1921 .bad = .lddw 0 0x100000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1923 : lean_amm.insns.getD 1923 .bad = .jmp true 0xb0 0 (.reg 1) 1933 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1924 : lean_amm.insns.getD 1924 .bad = .jmp true 0x30 1 (.imm 0x10000) 1929 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1925 : lean_amm.insns.getD 1925 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1926 : lean_amm.insns.getD 1926 .bad = .alu true 0x70 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1927 : lean_amm.insns.getD 1927 .bad = .alu true 0x0 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1928 : lean_amm.insns.getD 1928 .bad = .ja 1943 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1929 : lean_amm.insns.getD 1929 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1930 : lean_amm.insns.getD 1930 .bad = .alu true 0x70 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1931 : lean_amm.insns.getD 1931 .bad = .alu true 0x0 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1932 : lean_amm.insns.getD 1932 .bad = .ja 1943 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1933 : lean_amm.insns.getD 1933 .bad = .lddw 0 0x1000000000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1935 : lean_amm.insns.getD 1935 .bad = .jmp true 0xb0 0 (.reg 1) 1940 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1936 : lean_amm.insns.getD 1936 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1937 : lean_amm.insns.getD 1937 .bad = .alu true 0x70 2 (.imm 0x10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1938 : lean_amm.insns.getD 1938 .bad = .alu true 0x0 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1939 : lean_amm.insns.getD 1939 .bad = .ja 1943 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1940 : lean_amm.insns.getD 1940 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1941 : lean_amm.insns.getD 1941 .bad = .alu true 0x70 2 (.imm 0x18) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1942 : lean_amm.insns.getD 1942 .bad = .alu true 0x0 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1943 : lean_amm.insns.getD 1943 .bad = .alu true 0xb0 3 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1944 : lean_amm.insns.getD 1944 .bad = .jmp true 0x50 3 (.imm 0x0) 1947 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1945 : lean_amm.insns.getD 1945 .bad = .alu true 0xb0 1 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1946 : lean_amm.insns.getD 1946 .bad = .ja 1960 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1947 : lean_amm.insns.getD 1947 .bad = .jmp true 0x10 2 (.imm 0x0) 1951 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1948 : lean_amm.insns.getD 1948 .bad = .alu true 0xb0 4 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1949 : lean_amm.insns.getD 1949 .bad = .alu true 0x30 4 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1950 : lean_amm.insns.getD 1950 .bad = .ja 1952 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1951 : lean_amm.insns.getD 1951 .bad = .alu true 0xb0 4 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1952 : lean_amm.insns.getD 1952 .bad = .alu true 0x0 4 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1953 : lean_amm.insns.getD 1953 .bad = .alu true 0x70 4 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1954 : lean_amm.insns.getD 1954 .bad = .jmp true 0x20 2 (.reg 4) 1957 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1955 : lean_amm.insns.getD 1955 .bad = .alu true 0xb0 1 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1956 : lean_amm.insns.getD 1956 .bad = .ja 1960 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1957 : lean_amm.insns.getD 1957 .bad = .alu true 0x0 3 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1958 : lean_amm.insns.getD 1958 .bad = .alu true 0xb0 2 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1959 : lean_amm.insns.getD 1959 .bad = .ja 1944 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1960 : lean_amm.insns.getD 1960 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1961 : lean_amm.insns.getD 1961 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1962 : lean_amm.insns.getD 1962 .bad = .store 8 10 (.reg 1) 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1963 : lean_amm.insns.getD 1963 .bad = .store 8 10 (.reg 2) 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1964 : lean_amm.insns.getD 1964 .bad = .store 8 10 (.reg 3) 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1965 : lean_amm.insns.getD 1965 .bad = .jmp true 0xa0 4 (.imm 0x19) 2462 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1966 : lean_amm.insns.getD 1966 .bad = .load 1 1 1 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1967 : lean_amm.insns.getD 1967 .bad = .jmp true 0x50 1 (.imm 0xff) 2459 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1968 : lean_amm.insns.getD 1968 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1969 : lean_amm.insns.getD 1969 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1970 : lean_amm.insns.getD 1970 .bad = .load 8 1 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1971 : lean_amm.insns.getD 1971 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1972 : lean_amm.insns.getD 1972 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1973 : lean_amm.insns.getD 1973 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1974 : lean_amm.insns.getD 1974 .bad = .load 8 9 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1975 : lean_amm.insns.getD 1975 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1976 : lean_amm.insns.getD 1976 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1977 : lean_amm.insns.getD 1977 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1978 : lean_amm.insns.getD 1978 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1979 : lean_amm.insns.getD 1979 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1980 : lean_amm.insns.getD 1980 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1981 : lean_amm.insns.getD 1981 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1982 : lean_amm.insns.getD 1982 .bad = .store 8 10 (.reg 0) 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1983 : lean_amm.insns.getD 1983 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1984 : lean_amm.insns.getD 1984 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1985 : lean_amm.insns.getD 1985 .bad = .load 8 1 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1986 : lean_amm.insns.getD 1986 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1987 : lean_amm.insns.getD 1987 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1988 : lean_amm.insns.getD 1988 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1989 : lean_amm.insns.getD 1989 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1990 : lean_amm.insns.getD 1990 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1991 : lean_amm.insns.getD 1991 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1992 : lean_amm.insns.getD 1992 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1993 : lean_amm.insns.getD 1993 .bad = .load 8 1 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1994 : lean_amm.insns.getD 1994 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1995 : lean_amm.insns.getD 1995 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1996 : lean_amm.insns.getD 1996 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1997 : lean_amm.insns.getD 1997 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1998 : lean_amm.insns.getD 1998 .bad = .store 8 10 (.reg 0) 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_1999 : lean_amm.insns.getD 1999 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2000 : lean_amm.insns.getD 2000 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2001 : lean_amm.insns.getD 2001 .bad = .load 8 1 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2002 : lean_amm.insns.getD 2002 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2003 : lean_amm.insns.getD 2003 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2004 : lean_amm.insns.getD 2004 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2005 : lean_amm.insns.getD 2005 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2006 : lean_amm.insns.getD 2006 .bad = .store 8 10 (.reg 0) 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2007 : lean_amm.insns.getD 2007 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2008 : lean_amm.insns.getD 2008 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2009 : lean_amm.insns.getD 2009 .bad = .load 8 1 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2010 : lean_amm.insns.getD 2010 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2011 : lean_amm.insns.getD 2011 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2012 : lean_amm.insns.getD 2012 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2013 : lean_amm.insns.getD 2013 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2014 : lean_amm.insns.getD 2014 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2015 : lean_amm.insns.getD 2015 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2016 : lean_amm.insns.getD 2016 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2017 : lean_amm.insns.getD 2017 .bad = .load 8 1 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2018 : lean_amm.insns.getD 2018 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2019 : lean_amm.insns.getD 2019 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2020 : lean_amm.insns.getD 2020 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2021 : lean_amm.insns.getD 2021 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2022 : lean_amm.insns.getD 2022 .bad = .store 8 10 (.reg 0) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2023 : lean_amm.insns.getD 2023 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2024 : lean_amm.insns.getD 2024 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2025 : lean_amm.insns.getD 2025 .bad = .load 8 1 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2026 : lean_amm.insns.getD 2026 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2027 : lean_amm.insns.getD 2027 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2028 : lean_amm.insns.getD 2028 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2029 : lean_amm.insns.getD 2029 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2030 : lean_amm.insns.getD 2030 .bad = .store 8 10 (.reg 0) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2031 : lean_amm.insns.getD 2031 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2032 : lean_amm.insns.getD 2032 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2033 : lean_amm.insns.getD 2033 .bad = .load 8 1 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2034 : lean_amm.insns.getD 2034 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2035 : lean_amm.insns.getD 2035 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2036 : lean_amm.insns.getD 2036 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2037 : lean_amm.insns.getD 2037 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2038 : lean_amm.insns.getD 2038 .bad = .store 8 10 (.reg 0) 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2039 : lean_amm.insns.getD 2039 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2040 : lean_amm.insns.getD 2040 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2041 : lean_amm.insns.getD 2041 .bad = .load 8 1 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2042 : lean_amm.insns.getD 2042 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2043 : lean_amm.insns.getD 2043 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2044 : lean_amm.insns.getD 2044 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2045 : lean_amm.insns.getD 2045 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2046 : lean_amm.insns.getD 2046 .bad = .store 8 10 (.reg 0) 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2047 : lean_amm.insns.getD 2047 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2048 : lean_amm.insns.getD 2048 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2049 : lean_amm.insns.getD 2049 .bad = .load 8 1 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2050 : lean_amm.insns.getD 2050 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2051 : lean_amm.insns.getD 2051 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2052 : lean_amm.insns.getD 2052 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2053 : lean_amm.insns.getD 2053 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2054 : lean_amm.insns.getD 2054 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2055 : lean_amm.insns.getD 2055 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2056 : lean_amm.insns.getD 2056 .bad = .call 71 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2057 : lean_amm.insns.getD 2057 .bad = .store 8 10 (.reg 0) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2058 : lean_amm.insns.getD 2058 .bad = .load 1 1 0 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2059 : lean_amm.insns.getD 2059 .bad = .jmp true 0x10 1 (.imm 0xff) 2064 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2060 : lean_amm.insns.getD 2060 .bad = .jmp true 0x50 1 (.imm 0xb) 2459 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2061 : lean_amm.insns.getD 2061 .bad = .load 8 5 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2062 : lean_amm.insns.getD 2062 .bad = .store 8 10 (.reg 5) 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2063 : lean_amm.insns.getD 2063 .bad = .ja 2070 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2064 : lean_amm.insns.getD 2064 .bad = .load 8 1 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2065 : lean_amm.insns.getD 2065 .bad = .call 94 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2066 : lean_amm.insns.getD 2066 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2067 : lean_amm.insns.getD 2067 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2068 : lean_amm.insns.getD 2068 .bad = .load 8 5 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2069 : lean_amm.insns.getD 2069 .bad = .store 8 10 (.reg 5) 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2070 : lean_amm.insns.getD 2070 .bad = .load 8 1 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2071 : lean_amm.insns.getD 2071 .bad = .call 71 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2072 : lean_amm.insns.getD 2072 .bad = .store 8 10 (.reg 0) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2073 : lean_amm.insns.getD 2073 .bad = .load 1 1 0 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2074 : lean_amm.insns.getD 2074 .bad = .jmp true 0x10 1 (.imm 0xff) 2083 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2075 : lean_amm.insns.getD 2075 .bad = .jmp true 0x10 1 (.imm 0xb) 2080 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2076 : lean_amm.insns.getD 2076 .bad = .jmp true 0x50 1 (.imm 0xc) 2459 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2077 : lean_amm.insns.getD 2077 .bad = .load 8 5 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2078 : lean_amm.insns.getD 2078 .bad = .store 8 10 (.reg 5) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2079 : lean_amm.insns.getD 2079 .bad = .ja 2087 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2080 : lean_amm.insns.getD 2080 .bad = .load 8 5 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2081 : lean_amm.insns.getD 2081 .bad = .store 8 10 (.reg 5) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2082 : lean_amm.insns.getD 2082 .bad = .ja 2087 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2083 : lean_amm.insns.getD 2083 .bad = .load 8 1 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2084 : lean_amm.insns.getD 2084 .bad = .call 94 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2085 : lean_amm.insns.getD 2085 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2086 : lean_amm.insns.getD 2086 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2087 : lean_amm.insns.getD 2087 .bad = .load 8 1 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2088 : lean_amm.insns.getD 2088 .bad = .load 1 1 1 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2089 : lean_amm.insns.getD 2089 .bad = .jmp true 0x10 1 (.imm 0x0) 2454 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2090 : lean_amm.insns.getD 2090 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2091 : lean_amm.insns.getD 2091 .bad = .load 8 2 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2092 : lean_amm.insns.getD 2092 .bad = .call 902 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2093 : lean_amm.insns.getD 2093 .bad = .jmp true 0x50 0 (.imm 0x0) 2458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2094 : lean_amm.insns.getD 2094 .bad = .load 8 1 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2095 : lean_amm.insns.getD 2095 .bad = .call 208 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2096 : lean_amm.insns.getD 2096 .bad = .jmp true 0x50 0 (.imm 0x0) 2458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2097 : lean_amm.insns.getD 2097 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2098 : lean_amm.insns.getD 2098 .bad = .load 8 2 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2099 : lean_amm.insns.getD 2099 .bad = .alu true 0xb0 3 (.imm 0xb0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2100 : lean_amm.insns.getD 2100 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2101 : lean_amm.insns.getD 2101 .bad = .jmp true 0x50 0 (.imm 0x0) 2458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2102 : lean_amm.insns.getD 2102 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2103 : lean_amm.insns.getD 2103 .bad = .load 8 2 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2104 : lean_amm.insns.getD 2104 .bad = .alu true 0xb0 3 (.imm 0x10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2105 : lean_amm.insns.getD 2105 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2106 : lean_amm.insns.getD 2106 .bad = .jmp true 0x50 0 (.imm 0x0) 2458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2107 : lean_amm.insns.getD 2107 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2108 : lean_amm.insns.getD 2108 .bad = .load 8 2 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2109 : lean_amm.insns.getD 2109 .bad = .alu true 0xb0 3 (.imm 0x30) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2110 : lean_amm.insns.getD 2110 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2111 : lean_amm.insns.getD 2111 .bad = .jmp true 0x50 0 (.imm 0x0) 2458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2112 : lean_amm.insns.getD 2112 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2113 : lean_amm.insns.getD 2113 .bad = .load 8 2 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2114 : lean_amm.insns.getD 2114 .bad = .alu true 0xb0 3 (.imm 0x50) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2115 : lean_amm.insns.getD 2115 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2116 : lean_amm.insns.getD 2116 .bad = .jmp true 0x50 0 (.imm 0x0) 2458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2117 : lean_amm.insns.getD 2117 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2118 : lean_amm.insns.getD 2118 .bad = .load 8 2 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2119 : lean_amm.insns.getD 2119 .bad = .alu true 0xb0 3 (.imm 0x70) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2120 : lean_amm.insns.getD 2120 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2121 : lean_amm.insns.getD 2121 .bad = .jmp true 0x50 0 (.imm 0x0) 2458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2122 : lean_amm.insns.getD 2122 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2123 : lean_amm.insns.getD 2123 .bad = .load 8 2 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2124 : lean_amm.insns.getD 2124 .bad = .alu true 0xb0 3 (.imm 0x90) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2125 : lean_amm.insns.getD 2125 .bad = .call 927 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2126 : lean_amm.insns.getD 2126 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2127 : lean_amm.insns.getD 2127 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2128 : lean_amm.insns.getD 2128 .bad = .load 8 8 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2129 : lean_amm.insns.getD 2129 .bad = .load 8 8 8 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2130 : lean_amm.insns.getD 2130 .bad = .load 8 7 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2131 : lean_amm.insns.getD 2131 .bad = .load 8 7 7 0x9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2132 : lean_amm.insns.getD 2132 .bad = .load 8 0 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2133 : lean_amm.insns.getD 2133 .bad = .load 8 0 0 0x11 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2134 : lean_amm.insns.getD 2134 .bad = .store 8 10 (.reg 0) 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2135 : lean_amm.insns.getD 2135 .bad = .jmp true 0xb0 8 (.imm 0x0) 2451 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2136 : lean_amm.insns.getD 2136 .bad = .jmp true 0xb0 7 (.imm 0x0) 2451 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2137 : lean_amm.insns.getD 2137 .bad = .load 8 1 9 0x140 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2138 : lean_amm.insns.getD 2138 .bad = .load 8 2 9 0x148 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2139 : lean_amm.insns.getD 2139 .bad = .jmp true 0x10 1 (.imm 0x0) 2143 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2140 : lean_amm.insns.getD 2140 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2142 : lean_amm.insns.getD 2142 .bad = .ja 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2143 : lean_amm.insns.getD 2143 .bad = .jmp true 0x10 2 (.imm 0x0) 2147 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2144 : lean_amm.insns.getD 2144 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2146 : lean_amm.insns.getD 2146 .bad = .ja 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2147 : lean_amm.insns.getD 2147 .bad = .load 8 0 9 0x128 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2148 : lean_amm.insns.getD 2148 .bad = .store 8 10 (.reg 0) 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2149 : lean_amm.insns.getD 2149 .bad = .load 8 0 9 0x130 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2150 : lean_amm.insns.getD 2150 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2151 : lean_amm.insns.getD 2151 .bad = .load 8 6 9 0x138 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2152 : lean_amm.insns.getD 2152 .bad = .load 1 0 9 0x60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2153 : lean_amm.insns.getD 2153 .bad = .store 8 10 (.reg 0) 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2154 : lean_amm.insns.getD 2154 .bad = .load 1 0 9 0x61 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2155 : lean_amm.insns.getD 2155 .bad = .store 8 10 (.reg 0) 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2156 : lean_amm.insns.getD 2156 .bad = .load 1 0 9 0x62 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2157 : lean_amm.insns.getD 2157 .bad = .store 8 10 (.reg 0) 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2158 : lean_amm.insns.getD 2158 .bad = .jmp true 0x10 6 (.imm 0x0) 2326 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2159 : lean_amm.insns.getD 2159 .bad = .jmp true 0x20 6 (.imm 0x0) 2163 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2160 : lean_amm.insns.getD 2160 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2162 : lean_amm.insns.getD 2162 .bad = .ja 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2163 : lean_amm.insns.getD 2163 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2164 : lean_amm.insns.getD 2164 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2165 : lean_amm.insns.getD 2165 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2166 : lean_amm.insns.getD 2166 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2167 : lean_amm.insns.getD 2167 .bad = .load 8 3 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2168 : lean_amm.insns.getD 2168 .bad = .call 1014 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2169 : lean_amm.insns.getD 2169 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2170 : lean_amm.insns.getD 2170 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2171 : lean_amm.insns.getD 2171 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2172 : lean_amm.insns.getD 2172 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2173 : lean_amm.insns.getD 2173 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2174 : lean_amm.insns.getD 2174 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2175 : lean_amm.insns.getD 2175 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2176 : lean_amm.insns.getD 2176 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2177 : lean_amm.insns.getD 2177 .bad = .load 8 3 10 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2178 : lean_amm.insns.getD 2178 .bad = .call 1014 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2179 : lean_amm.insns.getD 2179 .bad = .jmp true 0x50 0 (.imm 0x0) 2458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2180 : lean_amm.insns.getD 2180 .bad = .load 8 1 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2181 : lean_amm.insns.getD 2181 .bad = .load 8 0 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2182 : lean_amm.insns.getD 2182 .bad = .jmp true 0xb0 0 (.reg 1) 2185 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2183 : lean_amm.insns.getD 2183 .bad = .store 8 10 (.reg 1) 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2184 : lean_amm.insns.getD 2184 .bad = .ja 2185 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2185 : lean_amm.insns.getD 2185 .bad = .load 8 0 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2186 : lean_amm.insns.getD 2186 .bad = .jmp true 0x20 0 (.imm 0x0) 2190 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2187 : lean_amm.insns.getD 2187 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2189 : lean_amm.insns.getD 2189 .bad = .ja 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2190 : lean_amm.insns.getD 2190 .bad = .load 8 0 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2191 : lean_amm.insns.getD 2191 .bad = .load 8 5 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2192 : lean_amm.insns.getD 2192 .bad = .jmp true 0xb0 0 (.reg 5) 2196 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2193 : lean_amm.insns.getD 2193 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2195 : lean_amm.insns.getD 2195 .bad = .ja 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2196 : lean_amm.insns.getD 2196 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2197 : lean_amm.insns.getD 2197 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2198 : lean_amm.insns.getD 2198 .bad = .load 8 1 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2199 : lean_amm.insns.getD 2199 .bad = .load 8 2 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2200 : lean_amm.insns.getD 2200 .bad = .alu true 0xb0 3 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2201 : lean_amm.insns.getD 2201 .bad = .call 1797 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2202 : lean_amm.insns.getD 2202 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2203 : lean_amm.insns.getD 2203 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2204 : lean_amm.insns.getD 2204 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2205 : lean_amm.insns.getD 2205 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2206 : lean_amm.insns.getD 2206 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2207 : lean_amm.insns.getD 2207 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2208 : lean_amm.insns.getD 2208 .bad = .load 8 1 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2209 : lean_amm.insns.getD 2209 .bad = .load 8 2 10 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2210 : lean_amm.insns.getD 2210 .bad = .alu true 0xb0 3 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2211 : lean_amm.insns.getD 2211 .bad = .call 1797 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2212 : lean_amm.insns.getD 2212 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2213 : lean_amm.insns.getD 2213 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2214 : lean_amm.insns.getD 2214 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2215 : lean_amm.insns.getD 2215 .bad = .store 8 10 (.reg 0) 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2216 : lean_amm.insns.getD 2216 .bad = .load 8 0 10 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2217 : lean_amm.insns.getD 2217 .bad = .jmp true 0xb0 0 (.reg 8) 2221 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2218 : lean_amm.insns.getD 2218 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2220 : lean_amm.insns.getD 2220 .bad = .ja 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2221 : lean_amm.insns.getD 2221 .bad = .load 8 0 10 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2222 : lean_amm.insns.getD 2222 .bad = .jmp true 0xb0 0 (.reg 7) 2226 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2223 : lean_amm.insns.getD 2223 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2225 : lean_amm.insns.getD 2225 .bad = .ja 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2226 : lean_amm.insns.getD 2226 .bad = .load 8 0 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2227 : lean_amm.insns.getD 2227 .bad = .load 8 5 10 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2228 : lean_amm.insns.getD 2228 .bad = .alu true 0x0 0 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2229 : lean_amm.insns.getD 2229 .bad = .store 8 10 (.reg 0) 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2230 : lean_amm.insns.getD 2230 .bad = .load 8 0 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2231 : lean_amm.insns.getD 2231 .bad = .load 8 5 10 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2232 : lean_amm.insns.getD 2232 .bad = .jmp true 0x20 0 (.reg 5) 2323 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2233 : lean_amm.insns.getD 2233 .bad = .load 8 0 10 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2234 : lean_amm.insns.getD 2234 .bad = .load 8 5 10 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2235 : lean_amm.insns.getD 2235 .bad = .alu true 0x0 0 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2236 : lean_amm.insns.getD 2236 .bad = .store 8 10 (.reg 0) 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2237 : lean_amm.insns.getD 2237 .bad = .load 8 0 10 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2238 : lean_amm.insns.getD 2238 .bad = .load 8 5 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2239 : lean_amm.insns.getD 2239 .bad = .jmp true 0x20 0 (.reg 5) 2323 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2240 : lean_amm.insns.getD 2240 .bad = .load 8 5 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2241 : lean_amm.insns.getD 2241 .bad = .alu true 0xb0 0 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2242 : lean_amm.insns.getD 2242 .bad = .alu true 0x0 0 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2243 : lean_amm.insns.getD 2243 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2244 : lean_amm.insns.getD 2244 .bad = .alu true 0xb0 5 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2245 : lean_amm.insns.getD 2245 .bad = .jmp true 0x20 6 (.reg 5) 2323 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2246 : lean_amm.insns.getD 2246 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2247 : lean_amm.insns.getD 2247 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffd8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2248 : lean_amm.insns.getD 2248 .bad = .load 8 0 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2249 : lean_amm.insns.getD 2249 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2250 : lean_amm.insns.getD 2250 .bad = .load 8 0 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2251 : lean_amm.insns.getD 2251 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2252 : lean_amm.insns.getD 2252 .bad = .load 8 0 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2253 : lean_amm.insns.getD 2253 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2254 : lean_amm.insns.getD 2254 .bad = .load 8 0 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2255 : lean_amm.insns.getD 2255 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2256 : lean_amm.insns.getD 2256 .bad = .load 8 1 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2257 : lean_amm.insns.getD 2257 .bad = .load 8 3 10 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2258 : lean_amm.insns.getD 2258 .bad = .load 8 4 10 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2259 : lean_amm.insns.getD 2259 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2260 : lean_amm.insns.getD 2260 .bad = .call 523 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2261 : lean_amm.insns.getD 2261 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2262 : lean_amm.insns.getD 2262 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2263 : lean_amm.insns.getD 2263 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2264 : lean_amm.insns.getD 2264 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2265 : lean_amm.insns.getD 2265 .bad = .load 8 0 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2266 : lean_amm.insns.getD 2266 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2267 : lean_amm.insns.getD 2267 .bad = .load 8 0 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2268 : lean_amm.insns.getD 2268 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2269 : lean_amm.insns.getD 2269 .bad = .load 8 0 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2270 : lean_amm.insns.getD 2270 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2271 : lean_amm.insns.getD 2271 .bad = .load 8 0 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2272 : lean_amm.insns.getD 2272 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2273 : lean_amm.insns.getD 2273 .bad = .load 8 1 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2274 : lean_amm.insns.getD 2274 .bad = .load 8 3 10 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2275 : lean_amm.insns.getD 2275 .bad = .load 8 4 10 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2276 : lean_amm.insns.getD 2276 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2277 : lean_amm.insns.getD 2277 .bad = .call 523 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2278 : lean_amm.insns.getD 2278 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2279 : lean_amm.insns.getD 2279 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2280 : lean_amm.insns.getD 2280 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2281 : lean_amm.insns.getD 2281 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff58) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2282 : lean_amm.insns.getD 2282 .bad = .load 8 0 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2283 : lean_amm.insns.getD 2283 .bad = .store 8 10 (.reg 0) 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2284 : lean_amm.insns.getD 2284 .bad = .load 8 0 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2285 : lean_amm.insns.getD 2285 .bad = .store 8 10 (.reg 0) 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2286 : lean_amm.insns.getD 2286 .bad = .load 8 0 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2287 : lean_amm.insns.getD 2287 .bad = .store 8 10 (.reg 0) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2288 : lean_amm.insns.getD 2288 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2289 : lean_amm.insns.getD 2289 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff70) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2290 : lean_amm.insns.getD 2290 .bad = .store 4 10 (.imm 0x68747561) 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2291 : lean_amm.insns.getD 2291 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2292 : lean_amm.insns.getD 2292 .bad = .alu true 0x0 3 (.imm 0xffffffffffffff74) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2293 : lean_amm.insns.getD 2293 .bad = .load 8 0 10 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2294 : lean_amm.insns.getD 2294 .bad = .store 1 10 (.reg 0) 0xffffffffffffff74 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2295 : lean_amm.insns.getD 2295 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2296 : lean_amm.insns.getD 2296 .bad = .alu true 0x0 4 (.imm 0xffffffffffffff78) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2297 : lean_amm.insns.getD 2297 .bad = .store 8 10 (.reg 1) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2298 : lean_amm.insns.getD 2298 .bad = .store 8 10 (.imm 0x4) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2299 : lean_amm.insns.getD 2299 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2300 : lean_amm.insns.getD 2300 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2301 : lean_amm.insns.getD 2301 .bad = .store 8 10 (.reg 1) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2302 : lean_amm.insns.getD 2302 .bad = .store 8 10 (.imm 0x20) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2303 : lean_amm.insns.getD 2303 .bad = .store 8 10 (.reg 3) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2304 : lean_amm.insns.getD 2304 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2305 : lean_amm.insns.getD 2305 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2306 : lean_amm.insns.getD 2306 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffa8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2307 : lean_amm.insns.getD 2307 .bad = .store 8 10 (.reg 4) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2308 : lean_amm.insns.getD 2308 .bad = .store 8 10 (.imm 0x3) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2309 : lean_amm.insns.getD 2309 .bad = .load 8 3 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2310 : lean_amm.insns.getD 2310 .bad = .alu true 0xb0 4 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2311 : lean_amm.insns.getD 2311 .bad = .load 8 1 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2312 : lean_amm.insns.getD 2312 .bad = .call 1856 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2313 : lean_amm.insns.getD 2313 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2314 : lean_amm.insns.getD 2314 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2315 : lean_amm.insns.getD 2315 .bad = .load 8 5 10 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2316 : lean_amm.insns.getD 2316 .bad = .store 8 9 (.reg 5) 0x128 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2317 : lean_amm.insns.getD 2317 .bad = .load 8 5 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2318 : lean_amm.insns.getD 2318 .bad = .store 8 9 (.reg 5) 0x130 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2319 : lean_amm.insns.getD 2319 .bad = .load 8 5 10 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2320 : lean_amm.insns.getD 2320 .bad = .store 8 9 (.reg 5) 0x138 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2321 : lean_amm.insns.getD 2321 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2322 : lean_amm.insns.getD 2322 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2323 : lean_amm.insns.getD 2323 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2325 : lean_amm.insns.getD 2325 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2326 : lean_amm.insns.getD 2326 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2327 : lean_amm.insns.getD 2327 .bad = .alu true 0x0 3 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2328 : lean_amm.insns.getD 2328 .bad = .load 8 1 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2329 : lean_amm.insns.getD 2329 .bad = .load 8 2 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2330 : lean_amm.insns.getD 2330 .bad = .call 354 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2331 : lean_amm.insns.getD 2331 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2332 : lean_amm.insns.getD 2332 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2333 : lean_amm.insns.getD 2333 .bad = .load 8 6 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2334 : lean_amm.insns.getD 2334 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2335 : lean_amm.insns.getD 2335 .bad = .alu true 0x0 3 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2336 : lean_amm.insns.getD 2336 .bad = .load 8 1 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2337 : lean_amm.insns.getD 2337 .bad = .load 8 2 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2338 : lean_amm.insns.getD 2338 .bad = .call 354 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2339 : lean_amm.insns.getD 2339 .bad = .jmp true 0x50 0 (.imm 0x0) 2458 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2340 : lean_amm.insns.getD 2340 .bad = .load 8 1 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2341 : lean_amm.insns.getD 2341 .bad = .load 8 5 10 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2342 : lean_amm.insns.getD 2342 .bad = .jmp true 0x50 6 (.reg 5) 2459 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2343 : lean_amm.insns.getD 2343 .bad = .load 8 5 10 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2344 : lean_amm.insns.getD 2344 .bad = .jmp true 0x50 1 (.reg 5) 2459 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2345 : lean_amm.insns.getD 2345 .bad = .jmp true 0x10 8 (.imm 0x0) 2349 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2346 : lean_amm.insns.getD 2346 .bad = .alu true 0xb0 1 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2347 : lean_amm.insns.getD 2347 .bad = .alu true 0x30 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2348 : lean_amm.insns.getD 2348 .bad = .ja 2350 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2349 : lean_amm.insns.getD 2349 .bad = .alu true 0xb0 1 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2350 : lean_amm.insns.getD 2350 .bad = .jmp true 0xb0 7 (.reg 1) 2359 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2351 : lean_amm.insns.getD 2351 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2352 : lean_amm.insns.getD 2352 .bad = .call 1920 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2353 : lean_amm.insns.getD 2353 .bad = .alu true 0xb0 6 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2354 : lean_amm.insns.getD 2354 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2355 : lean_amm.insns.getD 2355 .bad = .call 1920 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2356 : lean_amm.insns.getD 2356 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2357 : lean_amm.insns.getD 2357 .bad = .alu true 0x20 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2358 : lean_amm.insns.getD 2358 .bad = .ja 2364 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2359 : lean_amm.insns.getD 2359 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2360 : lean_amm.insns.getD 2360 .bad = .alu true 0x20 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2361 : lean_amm.insns.getD 2361 .bad = .call 1920 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2362 : lean_amm.insns.getD 2362 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2363 : lean_amm.insns.getD 2363 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2364 : lean_amm.insns.getD 2364 .bad = .jmp true 0x20 6 (.imm 0x3e8) 2368 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2365 : lean_amm.insns.getD 2365 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2367 : lean_amm.insns.getD 2367 .bad = .ja 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2368 : lean_amm.insns.getD 2368 .bad = .alu true 0xb0 0 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2369 : lean_amm.insns.getD 2369 .bad = .alu true 0x0 0 (.imm 0xfffffffffffffc18) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2370 : lean_amm.insns.getD 2370 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2371 : lean_amm.insns.getD 2371 .bad = .load 8 0 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2372 : lean_amm.insns.getD 2372 .bad = .load 8 5 10 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2373 : lean_amm.insns.getD 2373 .bad = .jmp true 0xb0 0 (.reg 5) 2377 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2374 : lean_amm.insns.getD 2374 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2376 : lean_amm.insns.getD 2376 .bad = .ja 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2377 : lean_amm.insns.getD 2377 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2378 : lean_amm.insns.getD 2378 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffd8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2379 : lean_amm.insns.getD 2379 .bad = .load 8 0 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2380 : lean_amm.insns.getD 2380 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2381 : lean_amm.insns.getD 2381 .bad = .load 8 0 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2382 : lean_amm.insns.getD 2382 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2383 : lean_amm.insns.getD 2383 .bad = .load 8 0 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2384 : lean_amm.insns.getD 2384 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2385 : lean_amm.insns.getD 2385 .bad = .load 8 0 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2386 : lean_amm.insns.getD 2386 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2387 : lean_amm.insns.getD 2387 .bad = .load 8 1 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2388 : lean_amm.insns.getD 2388 .bad = .alu true 0xb0 3 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2389 : lean_amm.insns.getD 2389 .bad = .load 8 4 10 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2390 : lean_amm.insns.getD 2390 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2391 : lean_amm.insns.getD 2391 .bad = .call 523 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2392 : lean_amm.insns.getD 2392 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2393 : lean_amm.insns.getD 2393 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2394 : lean_amm.insns.getD 2394 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2395 : lean_amm.insns.getD 2395 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2396 : lean_amm.insns.getD 2396 .bad = .load 8 0 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2397 : lean_amm.insns.getD 2397 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2398 : lean_amm.insns.getD 2398 .bad = .load 8 0 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2399 : lean_amm.insns.getD 2399 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2400 : lean_amm.insns.getD 2400 .bad = .load 8 0 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2401 : lean_amm.insns.getD 2401 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2402 : lean_amm.insns.getD 2402 .bad = .load 8 0 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2403 : lean_amm.insns.getD 2403 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2404 : lean_amm.insns.getD 2404 .bad = .load 8 1 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2405 : lean_amm.insns.getD 2405 .bad = .alu true 0xb0 3 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2406 : lean_amm.insns.getD 2406 .bad = .load 8 4 10 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2407 : lean_amm.insns.getD 2407 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2408 : lean_amm.insns.getD 2408 .bad = .call 523 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2409 : lean_amm.insns.getD 2409 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2410 : lean_amm.insns.getD 2410 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2411 : lean_amm.insns.getD 2411 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2412 : lean_amm.insns.getD 2412 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff58) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2413 : lean_amm.insns.getD 2413 .bad = .load 8 0 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2414 : lean_amm.insns.getD 2414 .bad = .store 8 10 (.reg 0) 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2415 : lean_amm.insns.getD 2415 .bad = .load 8 0 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2416 : lean_amm.insns.getD 2416 .bad = .store 8 10 (.reg 0) 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2417 : lean_amm.insns.getD 2417 .bad = .load 8 0 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2418 : lean_amm.insns.getD 2418 .bad = .store 8 10 (.reg 0) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2419 : lean_amm.insns.getD 2419 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2420 : lean_amm.insns.getD 2420 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff70) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2421 : lean_amm.insns.getD 2421 .bad = .store 4 10 (.imm 0x68747561) 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2422 : lean_amm.insns.getD 2422 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2423 : lean_amm.insns.getD 2423 .bad = .alu true 0x0 3 (.imm 0xffffffffffffff74) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2424 : lean_amm.insns.getD 2424 .bad = .load 8 0 10 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2425 : lean_amm.insns.getD 2425 .bad = .store 1 10 (.reg 0) 0xffffffffffffff74 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2426 : lean_amm.insns.getD 2426 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2427 : lean_amm.insns.getD 2427 .bad = .alu true 0x0 4 (.imm 0xffffffffffffff78) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2428 : lean_amm.insns.getD 2428 .bad = .store 8 10 (.reg 1) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2429 : lean_amm.insns.getD 2429 .bad = .store 8 10 (.imm 0x4) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2430 : lean_amm.insns.getD 2430 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2431 : lean_amm.insns.getD 2431 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2432 : lean_amm.insns.getD 2432 .bad = .store 8 10 (.reg 1) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2433 : lean_amm.insns.getD 2433 .bad = .store 8 10 (.imm 0x20) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2434 : lean_amm.insns.getD 2434 .bad = .store 8 10 (.reg 3) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2435 : lean_amm.insns.getD 2435 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2436 : lean_amm.insns.getD 2436 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2437 : lean_amm.insns.getD 2437 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffa8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2438 : lean_amm.insns.getD 2438 .bad = .store 8 10 (.reg 4) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2439 : lean_amm.insns.getD 2439 .bad = .store 8 10 (.imm 0x3) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2440 : lean_amm.insns.getD 2440 .bad = .load 8 3 10 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2441 : lean_amm.insns.getD 2441 .bad = .alu true 0xb0 4 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2442 : lean_amm.insns.getD 2442 .bad = .load 8 1 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2443 : lean_amm.insns.getD 2443 .bad = .call 1856 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2444 : lean_amm.insns.getD 2444 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2445 : lean_amm.insns.getD 2445 .bad = .jmp true 0x50 1 (.imm 0x0) 2457 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2446 : lean_amm.insns.getD 2446 .bad = .store 8 9 (.reg 8) 0x128 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2447 : lean_amm.insns.getD 2447 .bad = .store 8 9 (.reg 7) 0x130 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2448 : lean_amm.insns.getD 2448 .bad = .store 8 9 (.reg 6) 0x138 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2449 : lean_amm.insns.getD 2449 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2450 : lean_amm.insns.getD 2450 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2451 : lean_amm.insns.getD 2451 .bad = .lddw 0 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2453 : lean_amm.insns.getD 2453 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2454 : lean_amm.insns.getD 2454 .bad = .lddw 0 0x800000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2456 : lean_amm.insns.getD 2456 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2457 : lean_amm.insns.getD 2457 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2458 : lean_amm.insns.getD 2458 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2459 : lean_amm.insns.getD 2459 .bad = .lddw 0 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2461 : lean_amm.insns.getD 2461 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2462 : lean_amm.insns.getD 2462 .bad = .lddw 0 0x300000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2464 : lean_amm.insns.getD 2464 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2465 : lean_amm.insns.getD 2465 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2466 : lean_amm.insns.getD 2466 .bad = .store 8 10 (.reg 2) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2467 : lean_amm.insns.getD 2467 .bad = .store 8 10 (.reg 3) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2468 : lean_amm.insns.getD 2468 .bad = .store 8 10 (.reg 4) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2469 : lean_amm.insns.getD 2469 .bad = .alu true 0xb0 0 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2470 : lean_amm.insns.getD 2470 .bad = .jmp true 0xa0 0 (.imm 0x4) 2756 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2471 : lean_amm.insns.getD 2471 .bad = .load 1 1 6 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2472 : lean_amm.insns.getD 2472 .bad = .jmp true 0x10 1 (.imm 0xff) 2476 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2473 : lean_amm.insns.getD 2473 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2475 : lean_amm.insns.getD 2475 .bad = .ja 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2476 : lean_amm.insns.getD 2476 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2477 : lean_amm.insns.getD 2477 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2478 : lean_amm.insns.getD 2478 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2479 : lean_amm.insns.getD 2479 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2480 : lean_amm.insns.getD 2480 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2481 : lean_amm.insns.getD 2481 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2482 : lean_amm.insns.getD 2482 .bad = .load 8 7 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2483 : lean_amm.insns.getD 2483 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2484 : lean_amm.insns.getD 2484 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2485 : lean_amm.insns.getD 2485 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2486 : lean_amm.insns.getD 2486 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2487 : lean_amm.insns.getD 2487 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2488 : lean_amm.insns.getD 2488 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2489 : lean_amm.insns.getD 2489 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2490 : lean_amm.insns.getD 2490 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2491 : lean_amm.insns.getD 2491 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2492 : lean_amm.insns.getD 2492 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2493 : lean_amm.insns.getD 2493 .bad = .load 8 1 10 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2494 : lean_amm.insns.getD 2494 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2495 : lean_amm.insns.getD 2495 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2496 : lean_amm.insns.getD 2496 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2497 : lean_amm.insns.getD 2497 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2498 : lean_amm.insns.getD 2498 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2499 : lean_amm.insns.getD 2499 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2500 : lean_amm.insns.getD 2500 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2501 : lean_amm.insns.getD 2501 .bad = .load 8 1 10 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2502 : lean_amm.insns.getD 2502 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2503 : lean_amm.insns.getD 2503 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2504 : lean_amm.insns.getD 2504 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2505 : lean_amm.insns.getD 2505 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2506 : lean_amm.insns.getD 2506 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2507 : lean_amm.insns.getD 2507 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2508 : lean_amm.insns.getD 2508 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2509 : lean_amm.insns.getD 2509 .bad = .load 8 1 10 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2510 : lean_amm.insns.getD 2510 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2511 : lean_amm.insns.getD 2511 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2512 : lean_amm.insns.getD 2512 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2513 : lean_amm.insns.getD 2513 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2514 : lean_amm.insns.getD 2514 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2515 : lean_amm.insns.getD 2515 .bad = .load 8 0 10 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2516 : lean_amm.insns.getD 2516 .bad = .jmp true 0x30 0 (.imm 0x4) 2520 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2517 : lean_amm.insns.getD 2517 .bad = .load 8 5 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2518 : lean_amm.insns.getD 2518 .bad = .store 8 10 (.reg 5) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2519 : lean_amm.insns.getD 2519 .bad = .ja 2527 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2520 : lean_amm.insns.getD 2520 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2521 : lean_amm.insns.getD 2521 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2522 : lean_amm.insns.getD 2522 .bad = .load 8 1 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2523 : lean_amm.insns.getD 2523 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2524 : lean_amm.insns.getD 2524 .bad = .jmp true 0x50 0 (.imm 0x0) 2755 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2525 : lean_amm.insns.getD 2525 .bad = .load 8 1 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2526 : lean_amm.insns.getD 2526 .bad = .store 8 10 (.reg 1) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2527 : lean_amm.insns.getD 2527 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2528 : lean_amm.insns.getD 2528 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2529 : lean_amm.insns.getD 2529 .bad = .load 8 1 10 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2530 : lean_amm.insns.getD 2530 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2531 : lean_amm.insns.getD 2531 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2532 : lean_amm.insns.getD 2532 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2533 : lean_amm.insns.getD 2533 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2534 : lean_amm.insns.getD 2534 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2535 : lean_amm.insns.getD 2535 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2536 : lean_amm.insns.getD 2536 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2537 : lean_amm.insns.getD 2537 .bad = .load 8 1 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2538 : lean_amm.insns.getD 2538 .bad = .call 83 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2539 : lean_amm.insns.getD 2539 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2540 : lean_amm.insns.getD 2540 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2541 : lean_amm.insns.getD 2541 .bad = .load 8 8 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2542 : lean_amm.insns.getD 2542 .bad = .load 8 0 10 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2543 : lean_amm.insns.getD 2543 .bad = .jmp true 0x30 0 (.imm 0x4) 2546 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2544 : lean_amm.insns.getD 2544 .bad = .store 8 10 (.imm 0x7) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2545 : lean_amm.insns.getD 2545 .bad = .ja 2547 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2546 : lean_amm.insns.getD 2546 .bad = .store 8 10 (.imm 0x8) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2547 : lean_amm.insns.getD 2547 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2548 : lean_amm.insns.getD 2548 .bad = .call 71 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2549 : lean_amm.insns.getD 2549 .bad = .store 8 10 (.reg 0) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2550 : lean_amm.insns.getD 2550 .bad = .load 1 1 0 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2551 : lean_amm.insns.getD 2551 .bad = .jmp true 0x10 1 (.imm 0xff) 2559 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2552 : lean_amm.insns.getD 2552 .bad = .load 8 5 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2553 : lean_amm.insns.getD 2553 .bad = .jmp true 0x10 1 (.reg 5) 2557 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2554 : lean_amm.insns.getD 2554 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2556 : lean_amm.insns.getD 2556 .bad = .ja 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2557 : lean_amm.insns.getD 2557 .bad = .store 8 10 (.reg 8) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2558 : lean_amm.insns.getD 2558 .bad = .ja 2565 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2559 : lean_amm.insns.getD 2559 .bad = .load 8 1 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2560 : lean_amm.insns.getD 2560 .bad = .call 94 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2561 : lean_amm.insns.getD 2561 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2562 : lean_amm.insns.getD 2562 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2563 : lean_amm.insns.getD 2563 .bad = .load 8 5 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2564 : lean_amm.insns.getD 2564 .bad = .store 8 10 (.reg 5) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2565 : lean_amm.insns.getD 2565 .bad = .load 8 1 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2566 : lean_amm.insns.getD 2566 .bad = .call 71 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2567 : lean_amm.insns.getD 2567 .bad = .store 8 10 (.reg 0) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2568 : lean_amm.insns.getD 2568 .bad = .load 1 1 0 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2569 : lean_amm.insns.getD 2569 .bad = .jmp true 0x10 1 (.imm 0xff) 2584 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2570 : lean_amm.insns.getD 2570 .bad = .load 8 5 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2571 : lean_amm.insns.getD 2571 .bad = .jmp true 0x10 1 (.reg 5) 2582 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2572 : lean_amm.insns.getD 2572 .bad = .load 8 2 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2573 : lean_amm.insns.getD 2573 .bad = .alu true 0x0 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2574 : lean_amm.insns.getD 2574 .bad = .alu true 0x50 2 (.imm 0xff) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2575 : lean_amm.insns.getD 2575 .bad = .jmp true 0x10 1 (.reg 2) 2579 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2576 : lean_amm.insns.getD 2576 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2578 : lean_amm.insns.getD 2578 .bad = .ja 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2579 : lean_amm.insns.getD 2579 .bad = .load 8 5 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2580 : lean_amm.insns.getD 2580 .bad = .store 8 10 (.reg 5) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2581 : lean_amm.insns.getD 2581 .bad = .ja 2590 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2582 : lean_amm.insns.getD 2582 .bad = .store 8 10 (.reg 8) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2583 : lean_amm.insns.getD 2583 .bad = .ja 2590 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2584 : lean_amm.insns.getD 2584 .bad = .load 8 1 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2585 : lean_amm.insns.getD 2585 .bad = .call 94 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2586 : lean_amm.insns.getD 2586 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2587 : lean_amm.insns.getD 2587 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2588 : lean_amm.insns.getD 2588 .bad = .load 8 5 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2589 : lean_amm.insns.getD 2589 .bad = .store 8 10 (.reg 5) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2590 : lean_amm.insns.getD 2590 .bad = .load 1 1 6 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2591 : lean_amm.insns.getD 2591 .bad = .jmp true 0x10 1 (.imm 0x0) 2751 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2592 : lean_amm.insns.getD 2592 .bad = .load 1 1 6 0x2 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2593 : lean_amm.insns.getD 2593 .bad = .jmp true 0x50 1 (.imm 0x0) 2597 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2594 : lean_amm.insns.getD 2594 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2596 : lean_amm.insns.getD 2596 .bad = .ja 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2597 : lean_amm.insns.getD 2597 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2598 : lean_amm.insns.getD 2598 .bad = .alu true 0x0 1 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2599 : lean_amm.insns.getD 2599 .bad = .load 8 2 10 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2600 : lean_amm.insns.getD 2600 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2601 : lean_amm.insns.getD 2601 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2602 : lean_amm.insns.getD 2602 .bad = .jmp true 0x10 1 (.imm 0x0) 2748 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2603 : lean_amm.insns.getD 2603 .bad = .load 8 1 6 0x50 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2604 : lean_amm.insns.getD 2604 .bad = .jmp true 0x10 1 (.imm 0x100) 2608 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2605 : lean_amm.insns.getD 2605 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2607 : lean_amm.insns.getD 2607 .bad = .ja 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2608 : lean_amm.insns.getD 2608 .bad = .alu true 0xb0 9 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2609 : lean_amm.insns.getD 2609 .bad = .alu true 0x0 9 (.imm 0x58) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2610 : lean_amm.insns.getD 2610 .bad = .load 8 1 6 0x58 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2611 : lean_amm.insns.getD 2611 .bad = .jmp true 0x50 1 (.imm 0x0) 2745 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2612 : lean_amm.insns.getD 2612 .bad = .load 8 1 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2613 : lean_amm.insns.getD 2613 .bad = .call 195 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2614 : lean_amm.insns.getD 2614 .bad = .jmp true 0x50 0 (.imm 0x0) 2755 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2615 : lean_amm.insns.getD 2615 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2616 : lean_amm.insns.getD 2616 .bad = .call 208 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2617 : lean_amm.insns.getD 2617 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2618 : lean_amm.insns.getD 2618 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2619 : lean_amm.insns.getD 2619 .bad = .load 8 0 10 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2620 : lean_amm.insns.getD 2620 .bad = .load 1 0 0 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2621 : lean_amm.insns.getD 2621 .bad = .store 8 10 (.reg 0) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2622 : lean_amm.insns.getD 2622 .bad = .load 8 0 10 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2623 : lean_amm.insns.getD 2623 .bad = .load 2 0 0 0x2 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2624 : lean_amm.insns.getD 2624 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2625 : lean_amm.insns.getD 2625 .bad = .jmp true 0xb0 0 (.imm 0x3e8) 2629 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2626 : lean_amm.insns.getD 2626 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2628 : lean_amm.insns.getD 2628 .bad = .ja 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2629 : lean_amm.insns.getD 2629 .bad = .load 8 0 10 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2630 : lean_amm.insns.getD 2630 .bad = .alu true 0x0 0 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2631 : lean_amm.insns.getD 2631 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2632 : lean_amm.insns.getD 2632 .bad = .load 8 0 10 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2633 : lean_amm.insns.getD 2633 .bad = .alu true 0x0 0 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2634 : lean_amm.insns.getD 2634 .bad = .store 8 10 (.reg 0) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2635 : lean_amm.insns.getD 2635 .bad = .load 8 1 10 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2636 : lean_amm.insns.getD 2636 .bad = .load 8 2 10 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2637 : lean_amm.insns.getD 2637 .bad = .call 169 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2638 : lean_amm.insns.getD 2638 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2639 : lean_amm.insns.getD 2639 .bad = .jmp true 0x10 1 (.imm 0x0) 2643 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2640 : lean_amm.insns.getD 2640 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2642 : lean_amm.insns.getD 2642 .bad = .ja 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2643 : lean_amm.insns.getD 2643 .bad = .load 1 1 7 0x1 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2644 : lean_amm.insns.getD 2644 .bad = .jmp true 0x10 1 (.imm 0x0) 2648 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2645 : lean_amm.insns.getD 2645 .bad = .lddw 1 0x200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2647 : lean_amm.insns.getD 2647 .bad = .ja 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2648 : lean_amm.insns.getD 2648 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2649 : lean_amm.insns.getD 2649 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2650 : lean_amm.insns.getD 2650 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2651 : lean_amm.insns.getD 2651 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffe8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2652 : lean_amm.insns.getD 2652 .bad = .store 8 10 (.reg 1) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2653 : lean_amm.insns.getD 2653 .bad = .load 8 0 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2654 : lean_amm.insns.getD 2654 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2655 : lean_amm.insns.getD 2655 .bad = .load 8 1 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2656 : lean_amm.insns.getD 2656 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2657 : lean_amm.insns.getD 2657 .bad = .alu true 0xb0 4 (.imm 0x68747561) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2658 : lean_amm.insns.getD 2658 .bad = .alu true 0xb0 5 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2659 : lean_amm.insns.getD 2659 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2660 : lean_amm.insns.getD 2660 .bad = .call 251 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2661 : lean_amm.insns.getD 2661 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2662 : lean_amm.insns.getD 2662 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2663 : lean_amm.insns.getD 2663 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2664 : lean_amm.insns.getD 2664 .bad = .alu true 0x0 3 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2665 : lean_amm.insns.getD 2665 .bad = .load 8 1 10 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2666 : lean_amm.insns.getD 2666 .bad = .load 8 2 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2667 : lean_amm.insns.getD 2667 .bad = .call 354 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2668 : lean_amm.insns.getD 2668 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2669 : lean_amm.insns.getD 2669 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2670 : lean_amm.insns.getD 2670 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2671 : lean_amm.insns.getD 2671 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2672 : lean_amm.insns.getD 2672 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2673 : lean_amm.insns.getD 2673 .bad = .alu true 0x0 3 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2674 : lean_amm.insns.getD 2674 .bad = .load 8 1 10 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2675 : lean_amm.insns.getD 2675 .bad = .load 8 2 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2676 : lean_amm.insns.getD 2676 .bad = .call 354 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2677 : lean_amm.insns.getD 2677 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2678 : lean_amm.insns.getD 2678 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2679 : lean_amm.insns.getD 2679 .bad = .load 8 0 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2680 : lean_amm.insns.getD 2680 .bad = .store 8 10 (.reg 0) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2681 : lean_amm.insns.getD 2681 .bad = .load 8 1 10 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2682 : lean_amm.insns.getD 2682 .bad = .load 8 2 10 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2683 : lean_amm.insns.getD 2683 .bad = .load 8 3 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2684 : lean_amm.insns.getD 2684 .bad = .alu true 0xb0 4 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2685 : lean_amm.insns.getD 2685 .bad = .call 401 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2686 : lean_amm.insns.getD 2686 .bad = .jmp true 0x50 0 (.imm 0x0) 2755 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2687 : lean_amm.insns.getD 2687 .bad = .load 8 1 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2688 : lean_amm.insns.getD 2688 .bad = .load 8 2 10 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2689 : lean_amm.insns.getD 2689 .bad = .load 8 3 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2690 : lean_amm.insns.getD 2690 .bad = .alu true 0xb0 4 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2691 : lean_amm.insns.getD 2691 .bad = .call 401 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2692 : lean_amm.insns.getD 2692 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2693 : lean_amm.insns.getD 2693 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2694 : lean_amm.insns.getD 2694 .bad = .load 8 0 10 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2695 : lean_amm.insns.getD 2695 .bad = .jmp true 0xa0 0 (.imm 0x4) 2702 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2696 : lean_amm.insns.getD 2696 .bad = .load 8 1 10 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2697 : lean_amm.insns.getD 2697 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2698 : lean_amm.insns.getD 2698 .bad = .alu true 0xb0 3 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2699 : lean_amm.insns.getD 2699 .bad = .call 463 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2700 : lean_amm.insns.getD 2700 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2701 : lean_amm.insns.getD 2701 .bad = .jmp true 0x50 1 (.imm 0x0) 2754 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2702 : lean_amm.insns.getD 2702 .bad = .lddw 5 0x314d4d414e41454c := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2704 : lean_amm.insns.getD 2704 .bad = .store 8 9 (.reg 5) 0x0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2705 : lean_amm.insns.getD 2705 .bad = .load 8 5 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2706 : lean_amm.insns.getD 2706 .bad = .store 1 9 (.reg 5) 0x8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2707 : lean_amm.insns.getD 2707 .bad = .load 8 5 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2708 : lean_amm.insns.getD 2708 .bad = .store 1 9 (.reg 5) 0x9 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2709 : lean_amm.insns.getD 2709 .bad = .load 8 5 10 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2710 : lean_amm.insns.getD 2710 .bad = .store 1 9 (.reg 5) 0xa := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2711 : lean_amm.insns.getD 2711 .bad = .load 8 5 10 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2712 : lean_amm.insns.getD 2712 .bad = .store 2 9 (.reg 5) 0xc := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2713 : lean_amm.insns.getD 2713 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2714 : lean_amm.insns.getD 2714 .bad = .alu true 0x0 1 (.imm 0x10) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2715 : lean_amm.insns.getD 2715 .bad = .load 8 2 10 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2716 : lean_amm.insns.getD 2716 .bad = .call 513 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2717 : lean_amm.insns.getD 2717 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2718 : lean_amm.insns.getD 2718 .bad = .alu true 0x0 1 (.imm 0x30) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2719 : lean_amm.insns.getD 2719 .bad = .load 8 2 10 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2720 : lean_amm.insns.getD 2720 .bad = .call 513 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2721 : lean_amm.insns.getD 2721 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2722 : lean_amm.insns.getD 2722 .bad = .alu true 0x0 1 (.imm 0x50) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2723 : lean_amm.insns.getD 2723 .bad = .load 8 2 10 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2724 : lean_amm.insns.getD 2724 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2725 : lean_amm.insns.getD 2725 .bad = .call 513 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2726 : lean_amm.insns.getD 2726 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2727 : lean_amm.insns.getD 2727 .bad = .alu true 0x0 1 (.imm 0x70) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2728 : lean_amm.insns.getD 2728 .bad = .load 8 2 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2729 : lean_amm.insns.getD 2729 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2730 : lean_amm.insns.getD 2730 .bad = .call 513 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2731 : lean_amm.insns.getD 2731 .bad = .load 8 0 10 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2732 : lean_amm.insns.getD 2732 .bad = .jmp true 0xa0 0 (.imm 0x4) 2738 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2733 : lean_amm.insns.getD 2733 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2734 : lean_amm.insns.getD 2734 .bad = .alu true 0x0 1 (.imm 0xe8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2735 : lean_amm.insns.getD 2735 .bad = .load 8 2 10 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2736 : lean_amm.insns.getD 2736 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2737 : lean_amm.insns.getD 2737 .bad = .call 513 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2738 : lean_amm.insns.getD 2738 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2739 : lean_amm.insns.getD 2739 .bad = .alu true 0x0 1 (.imm 0xb0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2740 : lean_amm.insns.getD 2740 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2741 : lean_amm.insns.getD 2741 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2742 : lean_amm.insns.getD 2742 .bad = .call 513 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2743 : lean_amm.insns.getD 2743 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2744 : lean_amm.insns.getD 2744 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2745 : lean_amm.insns.getD 2745 .bad = .lddw 0 0x900000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2747 : lean_amm.insns.getD 2747 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2748 : lean_amm.insns.getD 2748 .bad = .lddw 0 0x1200000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2750 : lean_amm.insns.getD 2750 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2751 : lean_amm.insns.getD 2751 .bad = .lddw 0 0x800000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2753 : lean_amm.insns.getD 2753 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2754 : lean_amm.insns.getD 2754 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2755 : lean_amm.insns.getD 2755 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2756 : lean_amm.insns.getD 2756 .bad = .lddw 0 0x300000000 := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel
@[simp high] theorem lean_amm_2758 : lean_amm.insns.getD 2758 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_amm_size]; decide)]; decide +kernel

end Spec.Built
