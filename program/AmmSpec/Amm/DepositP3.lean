import AmmSpec.Amm.DepositP4f

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- The deposit's source after its accounts are checked (`LeanAmm.deposit`'s text from there). -/
def drest3 (a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB ix : UInt64) : SolanaM Unit := do
  let maxA ← loadU64 ix 1
  let maxB ← loadU64 ix 9
  let minShares ← loadU64 ix 17
  SolanaM.require (maxA > 0 && maxB > 0) Err.invalidArgument
  let d := AccountView.dataPtr c1
  SolanaM.require ((← loadU64 d offVirtA) == 0 && (← loadU64 d offVirtB) == 0) Err.invalidArgument
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let supply ← loadU64 d offShares
  let bump ← loadU8 d offBump
  let decA ← loadU8 d offDecA
  let decB ← loadU8 d offDecB
  if supply == 0 then
    SolanaM.require ((← checkMint c3 pA) == decA && (← checkMint c4 pB) == decB) Err.invalidAccountData
    let shares := firstShares maxA maxB
    SolanaM.require (shares > locked) Err.invalidArgument
    SolanaM.require (shares - locked >= minShares) Err.invalidArgument
    tokenTransferChecked pA c7 c3 c5 a0 maxA decA
    tokenTransferChecked pB c8 c4 c6 a0 maxB decB
    tokenMintToSigned c11 c9 c10 c2 (shares - locked) tagAuth (AccountView.keyPtr c1) bump
    storeU64 d offResA maxA
    storeU64 d offResB maxB
    storeU64 d offShares shares
  else
    let (shares, payA, payB, newA, newB, newSupply) ← depositStep maxA maxB resA resB supply minShares
    tokenTransferChecked pA c7 c3 c5 a0 payA decA
    tokenTransferChecked pB c8 c4 c6 a0 payB decB
    tokenMintToSigned c11 c9 c10 c2 shares tagAuth (AccountView.keyPtr c1) bump
    storeU64 d offResA newA
    storeU64 d offResB newB
    storeU64 d offShares newSupply

end

set_option maxHeartbeats 8000000 in
/-- The deposit from 2128 (its accounts checked) to its end, against `drest3`. -/
theorem dphase3 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB ix : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hK : CpiKeepsLens s.cpiHandler) (htA : tokenProg s pA = true) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11) (hpA : InInput pA) (hpB : InInput pB)
    (hl0 : (s.readU64 (a0 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl5 : (s.readU64 (c5 + 80)).toNat ≤ 10485760) (hl6 : (s.readU64 (c6 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760) (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7) (hg7 : Gap s c7 c8) (hg8 : Gap s c8 c9) (hg9 : Gap s c9 c10)
    (hix : InInput ix) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942488 = a0) (s1 : E.readU64 8589942600 = ix) (s2 : E.readU64 8589942592 = c2)
    (s3 : E.readU64 8589942512 = c3) (s4 : E.readU64 8589942536 = c4) (s5 : E.readU64 8589942584 = c5)
    (s6 : E.readU64 8589942576 = c6) (s7 : E.readU64 8589942568 = c7) (s8 : E.readU64 8589942560 = c8)
    (s9 : E.readU64 8589942552 = c9) (s10 : E.readU64 8589942544 = c10) (s11 : E.readU64 8589942504 = c11)
    (s12 : E.readU64 8589942520 = pA) (s13 : E.readU64 8589942528 = pB)
    (h : Halts is ⟨rg, 2128, [f], E⟩ o) :
    Fin f o (drest3 a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB ix s) := by
  unfold drest3
  have E8 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU8 (c + k) = s.readU8 (c + k) := fun c k hc hk =>
    readU8_agree hag (inIn_add hc k hk).1
  have E64 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU64 (c + k) = s.readU64 (c + k) := fun c k hc hk =>
    readU64_agree hag (inIn_add hc k hk).1 (by have := inIn_add hc k hk; omega)
  sstep [UInt64.add_assoc, UInt64.reduceAdd, LeanAmm.offShares]
  iterate 7 bstep [r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, E64]
  generalize hmA : s.readU64 (ix + 1) = maxA at *
  generalize hmB : s.readU64 (ix + 9) = maxB at *
  generalize hms : s.readU64 (ix + 17) = minShares at *
  have pos : ∀ x : UInt64, x ≠ 0 → 0 < x := fun x hx => by
    rw [UInt64.lt_iff_toNat_lt]; have : x.toNat ≠ 0 := fun e => hx (UInt64.toNat_inj.mp (by simpa using e))
    simp; omega
  by_cases ha0 : maxA = 0
  case pos =>
    iterate 2 bstep [ha0]
    have : ¬ 0 < maxA := by rw [ha0]; exact UInt64.lt_irrefl 0
    sstep [this]
    exact fin_exit (pc := 2453) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  have ha0' := pos _ ha0
  bstep [ha0, ha0']
  by_cases hb0 : maxB = 0
  case pos =>
    iterate 2 bstep [hb0]
    have : ¬ 0 < maxB := by rw [hb0]; exact UInt64.lt_irrefl 0
    sstep [ha0', this]
    exact fin_exit (pc := 2453) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  have hb0' := pos _ hb0
  sstep [ha0', hb0']
  iterate 3 bstep [hb0, hb0', r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, E64]
  generalize hvA : s.readU64 (c1 + 320) = virtA at *
  generalize hvB : s.readU64 (c1 + 328) = virtB at *
  by_cases hva : virtA = 0
  case neg =>
    iterate 4 bstep [hva]
    have : (virtA == 0) = false := by simpa using hva
    sstep [this]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  bstep [hva]
  by_cases hvb : virtB = 0
  case neg =>
    iterate 4 bstep [hvb]
    have : (virtB == 0) = false := by simpa using hvb
    sstep [hva, this, beq_self_eq_true]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hva, hvb, beq_self_eq_true, Bool.and_self]
  iterate 12 bstep [hvb, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, E64, E8]
  generalize hrA : s.readU64 (c1 + 296) = resA at *
  generalize hrB : s.readU64 (c1 + 304) = resB at *
  generalize hsu : s.readU64 (c1 + 312) = supply at *
  by_cases hs0 : supply = 0
  · sstep [hs0, beq_self_eq_true]
    bstep [hs0]
    have key := dphase4f (s := s) (maxA := maxA) (maxB := maxB) (minShares := minShares)
      (bump := s.readU8 (c1 + 96)) (decA := s.readU8 (c1 + 97)) (decB := s.readU8 (c1 + 98))
      hH hK htA (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hpB hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hpA hpB ha0 hl3 hl4
      (by simp [set_apply]) (by simp [set_apply]) (by simp [set_apply, r9]) (by simp [set_apply, r10])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s2]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s8]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s9]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s10]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s11]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s12]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) h
    unfold drest4f at key
    sstep_at key
    exact key
  · sstep [hs0]
    bstep [hs0]
    have key := dphase4n (s := s) (maxA := maxA) (maxB := maxB) (minShares := minShares) (resA := resA)
      (resB := resB) (supply := supply)
      (bump := s.readU8 (c1 + 96)) (decA := s.readU8 (c1 + 97)) (decB := s.readU8 (c1 + 98))
      hH hK htA (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hpB hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hs0
      (by simp [set_apply]) (by simp [set_apply]) (by simp [set_apply]) (by simp [set_apply, r9]) (by simp [set_apply, r10])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s2]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s8]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s9]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s10]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s11]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s12]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) h
    unfold drest4n at key
    sstep_at key
    exact key

end Spec.Amm
