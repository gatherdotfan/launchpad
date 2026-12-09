import LeanAmm.Math
import LeanAmm.Verify
import Launchpad.Verify
import LaunchpadProofs.Graduate
import LaunchpadProofs.Admin
import LaunchpadProofs.Sweep
import LaunchpadProofs.Claim
import LaunchpadProofs.Buy
import LaunchpadProofs.Sell
import LaunchpadProofs.Swap
import LaunchpadProofs.Liquidity
import LaunchpadProofs.OpenPool
import LaunchpadProofs.InitConfig
import LaunchpadProofs.Buyback
import LaunchpadProofs.LaunchMain
import LaunchpadProofs.Witness
-- What each theorem rests on. LeanAmm.Math: Lean's own axioms (propext, Quot.sound), no sorry.
-- LeanAmm.Verify: those, Classical.choice, and lean-svm's specification of its 128-bit multiply-and-
-- divide, whose bit-level lemmas lean-svm proved with bv_decide (a SAT solver whose certificates Lean
-- checks by running compiled code: the `_native.bv_decide.ax_*` entries). No sorry anywhere.
#print axioms LeanAmm.Math.swap_keeps_k
#print axioms LeanAmm.Math.swap_never_drains
#print axioms LeanAmm.Math.deposit_pays_for_shares
#print axioms LeanAmm.Math.deposit_keeps_share_value
#print axioms LeanAmm.Math.deposit_within_max
#print axioms LeanAmm.Math.deposit_within_max_b
#print axioms LeanAmm.Math.payout_at_most_worth
#print axioms LeanAmm.Math.payout_within_reserve
#print axioms LeanAmm.Math.withdrawal_keeps_share_value
-- The program's own arithmetic (LeanAmm.Verify), as lean-svm runs it
#print axioms LeanAmm.Verify.swapStep_ok
#print axioms LeanAmm.Verify.depositStep_ok
#print axioms LeanAmm.Verify.withdrawStep_ok
-- The launchpad's own arithmetic (Launchpad.Verify), as lean-svm runs it
#print axioms Launchpad.Verify.feeSplit_ok
#print axioms Launchpad.Verify.surcharge_zero
#print axioms Launchpad.Verify.surcharge_le
#print axioms Launchpad.Verify.surcharge_antitone
#print axioms Launchpad.Verify.curveSellStep_ok
#print axioms Launchpad.Verify.curveBuyStep_ok
-- The launchpad's whole instructions, from the entrypoint, for every input (LaunchpadProofs)
#print axioms LaunchpadProofs.checkPool_ok
#print axioms LaunchpadProofs.checkConfig_ok
#print axioms LaunchpadProofs.addAt_ok
#print axioms LaunchpadProofs.graduate_ok
#print axioms LaunchpadProofs.entrypoint_graduate
#print axioms LaunchpadProofs.entrypoint_updateParams
#print axioms LaunchpadProofs.entrypoint_setRole
#print axioms LaunchpadProofs.entrypoint_setLeanPool
#print axioms LaunchpadProofs.entrypoint_sweep
#print axioms LaunchpadProofs.entrypoint_claim
#print axioms LaunchpadProofs.curveBuy_ok
#print axioms LaunchpadProofs.entrypoint_buy
#print axioms LaunchpadProofs.entrypoint_sell
#print axioms LaunchpadProofs.swapStep_ok
#print axioms LaunchpadProofs.entrypoint_swap
#print axioms LaunchpadProofs.depositStep_ok
#print axioms LaunchpadProofs.withdrawStep_ok
#print axioms LaunchpadProofs.liquidityAccounts_ok
#print axioms LaunchpadProofs.deposit_ok
#print axioms LaunchpadProofs.withdraw_ok
#print axioms LaunchpadProofs.entrypoint_deposit
#print axioms LaunchpadProofs.entrypoint_withdraw
#print axioms LaunchpadProofs.checkVault_ok
#print axioms LaunchpadProofs.checkLpMint_ok
#print axioms LaunchpadProofs.openPool_ok
#print axioms LaunchpadProofs.entrypoint_openPool
-- Calls: the program's call helper, and the System program's Allocate and Assign
#print axioms LaunchpadProofs.cpiExec_ok
#print axioms LaunchpadProofs.invoke_ok
#print axioms LaunchpadProofs.defaultCpiHandler_allocate
#print axioms LaunchpadProofs.defaultCpiHandler_assign
-- InitConfig, whole
#print axioms LaunchpadProofs.createConfig_ok
#print axioms LaunchpadProofs.checkWsolAccount_keys
#print axioms LaunchpadProofs.initConfig_ok
#print axioms LaunchpadProofs.initLayout_of
#print axioms LaunchpadProofs.entrypoint_initConfig
-- BuybackAndBurn, whole
#print axioms LaunchpadProofs.currentTime_ok
#print axioms LaunchpadProofs.kc_transferSigned
#print axioms LaunchpadProofs.kc_burnSigned
#print axioms LaunchpadProofs.buybackTail_ok
#print axioms LaunchpadProofs.sysInvoke_burnCheckedX
#print axioms LaunchpadProofs.burnSigned_ok
#print axioms LaunchpadProofs.buybackFx_ok
#print axioms LaunchpadProofs.buybackAndBurn_ok
#print axioms LaunchpadProofs.buybackLayout_nd
#print axioms LaunchpadProofs.entrypoint_buybackAndBurn
-- Launch, whole
#print axioms LaunchpadProofs.metadataInit_ok
#print axioms LaunchpadProofs.metadataFreeze_ok
#print axioms LaunchpadProofs.revokeMint_ok
#print axioms LaunchpadProofs.writeLaunchPool_ok
#print axioms LaunchpadProofs.checkLaunchMint_ok
#print axioms LaunchpadProofs.curveBuyL_ok
#print axioms LaunchpadProofs.PoolRecord.transport
#print axioms LaunchpadProofs.launch_ok
#print axioms LaunchpadProofs.launchLayout_nd
#print axioms LaunchpadProofs.entrypoint_launch
#print axioms LaunchpadProofs.Witness.witH_all
#print axioms LaunchpadProofs.Witness.witFast_eq
