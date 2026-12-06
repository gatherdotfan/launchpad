import Spec.Auto
import AmmSpec.Built.walktest
import RefProgs.WalkTest

/-! walktest: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem walktest_walk_15 : SkipCallFact Built.walktestIs 15 22 8 6 45 2 := by
  simp [SkipCallFact, SkipCallAt, NextFnAt]
theorem walktest_ncall_3 : NextCallAt Built.walktestIs 3 45 2 := by simp [NextCallAt, NextFnAt]
theorem walktest_ncall_5 : NextCallAt Built.walktestIs 5 45 2 := by simp [NextCallAt, NextFnAt]
theorem walktest_ncall_7 : NextCallAt Built.walktestIs 7 45 2 := by simp [NextCallAt, NextFnAt]
theorem walktest_ncall_10 : NextCallAt Built.walktestIs 10 45 2 := by simp [NextCallAt, NextFnAt]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem walktest_refines : Refines Built.walktest RefProgs.WalkTest.entrypoint := by
  refine_auto walktest RefProgs.WalkTest [walktest_walk_15, walktest_ncall_3, walktest_ncall_5, walktest_ncall_7, walktest_ncall_10]
    []

end Spec.Auto
