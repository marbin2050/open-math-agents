import Mathlib

/-!
An additional all-parameter congruence obstruction for the A056777
squarefree-three / p^4 q branch. The cubic and the mod-nine restriction
precede this note; see desk notes 32693 and 93754. This file does not
prove the remaining conjecture.
-/

namespace JumpQuartic

def twiceSum {R : Type*} [CommRing R] (p q : R) : R :=
  q * (p^2+p+1) + 2*p^3+p^2+p+1

def twicePair {R : Type*} [CommRing R] (p q : R) : R :=
  q * (2*p^3+p^2+p+1) + 2*p^4+p^2+p-1

def constantTerm {R : Type*} [CommRing R] (p q : R) : R := p^4*q+12

def scaledDiscriminant {R : Type*} [CommRing R] (L E Z : R) : R :=
  L^2*E^2-8*E^3-8*L^3*Z-432*Z^2+72*L*E*Z

theorem discriminant_square {R : Type*} [CommRing R] (a b c : R) :
    scaledDiscriminant (2*(a+b+c)) (2*(a*b+a*c+b*c)) (a*b*c) =
      (4*(a-b)*(a-c)*(b-c))^2 := by
  unfold scaledDiscriminant
  ring

theorem discriminant_mod27 (P Q : ZMod 27) :
    scaledDiscriminant (twiceSum (7+9*P) (2+3*Q))
      (twicePair (7+9*P) (2+3*Q)) (constantTerm (7+9*P) (2+3*Q)) =
      9*(2*P+Q^2+Q+1) := by
  unfold scaledDiscriminant twiceSum twicePair constantTerm
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

private theorem residue_table :
    ∀ P : Fin 3, ∀ Q : Fin 9, ∀ r : ZMod 27,
      scaledDiscriminant (twiceSum (7+9*(P.val:ZMod 27)) (2+3*(Q.val:ZMod 27)))
        (twicePair (7+9*(P.val:ZMod 27)) (2+3*(Q.val:ZMod 27)))
        (constantTerm (7+9*(P.val:ZMod 27)) (2+3*(Q.val:ZMod 27))) = r^2 →
      (P.val=1 → Q.val%3≠1) ∧ (P.val=2 → Q.val%3=1) := by
  intro P Q r h
  rw [discriminant_mod27] at h
  have small : ∀ P : Fin 3, ∀ Q : Fin 9, ∀ r : ZMod 27,
      9*(2*(P.val:ZMod 27)+(Q.val:ZMod 27)^2+Q.val+1)=r^2 →
      (P.val=1 → Q.val%3≠1) ∧ (P.val=2 → Q.val%3=1) := by
    decide +kernel
  exact small P Q r h

/-- Three integral roots force additional restrictions beyond p = 7 mod 9.
No primality, positivity or magnitude assumptions on the roots are needed. -/
theorem mod_twenty_seven {p q : ℕ} {a b c : ℤ}
    (hp : p%9=7) (hq : q%3=2)
    (hL : 2*(a+b+c)=twiceSum (p:ℤ) q)
    (hE : 2*(a*b+a*c+b*c)=twicePair (p:ℤ) q)
    (hZ : a*b*c=constantTerm (p:ℤ) q) :
    (p%27=16 → q%9≠5) ∧ (p%27=25 → q%9=5) := by
  let P : Fin 3 := ⟨p%27/9, by omega⟩
  let Q : Fin 9 := ⟨q%27/3, by omega⟩
  have hp9 : p%27%9=p%9 := Nat.mod_mod_of_dvd p (by decide)
  have hq3 : q%27%3=q%3 := Nat.mod_mod_of_dvd q (by decide)
  have hq9 : q%27%9=q%9 := Nat.mod_mod_of_dvd q (by decide)
  have hP : p%27=7+9*P.val := by dsimp [P]; omega
  have hQ : q%27=2+3*Q.val := by dsimp [Q]; omega
  have hp' : (p:ZMod 27)=7+9*(P.val:ZMod 27) := by
    calc
      _ = ((p%27:ℕ):ZMod 27) := by simp
      _ = _ := by rw [hP]; push_cast; rfl
  have hq' : (q:ZMod 27)=2+3*(Q.val:ZMod 27) := by
    calc
      _ = ((q%27:ℕ):ZMod 27) := by simp
      _ = _ := by rw [hQ]; push_cast; rfl
  have h := discriminant_square a b c
  rw [hL,hE,hZ] at h
  have hz := congrArg (fun z : ℤ => (z:ZMod 27)) h
  simp only [scaledDiscriminant,twiceSum,twicePair,constantTerm] at hz
  push_cast at hz
  rw [hp',hq'] at hz
  have ht := residue_table P Q (4*((a:ZMod 27)-b)*(a-c)*(b-c)) hz
  constructor
  · intro h16 h5
    have hP1 : P.val=1 := by omega
    have hQ1 : Q.val%3=1 := by omega
    exact ht.1 hP1 hQ1
  · intro h25
    have hP2 : P.val=2 := by omega
    have hQ1 := ht.2 hP2
    omega

end JumpQuartic
