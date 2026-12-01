import PrimorialRangeVerifier

/-!
# Explicit inverse witnesses for the inherited ECPP checker

This changes only witness generation. The unchanged `rough_sound` theorem
checks the discriminant inverse and every scalar-addition inverse used.
-/

namespace PrimorialRange.FastReplay
open PrimorialRange.ECPP

def traceWithInverse (n a x y q batchInverse : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 batchInverse []

def compactCheck (n a x y q discriminantInverse batchInverse : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  checkRough n a b x y discriminantInverse q
    (traceWithInverse n a x y q batchInverse)

theorem compact_sound (n a x y q discriminantInverse batchInverse : ℕ)
    (hq : q.Prime)
    (h : compactCheck n a x y q discriminantInverse batchInverse = true) : n.Prime :=
  rough_sound hq h

end PrimorialRange.FastReplay
