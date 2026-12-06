import LeanSVM

/-!
# The smallest program with an internal call that uses the stack

`helper` is `@[noinline]`: lean-svm compiles it as a function of its own, reached by `call`. It takes a buffer
from the stack, writes two words, reads them back and returns their sum. The entrypoint reads the first account's
first data word, passes it through `helper`, and writes the result back.
-/

namespace RefProgs.CallTest

open LeanSVM

@[noinline] def helper (x : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 16
  storeU64 buf 0 x
  storeU64 buf 8 (x + 1)
  let a ← loadU64 buf 0
  let b ← loadU64 buf 8
  return a + b

def entrypoint (input : Ptr) : SolanaM Unit := do
  let acc := Input.firstAccount input
  let v ← AccountView.readDataU64 acc 0
  let r ← helper v
  AccountView.writeDataU64 acc 0 r

end RefProgs.CallTest
