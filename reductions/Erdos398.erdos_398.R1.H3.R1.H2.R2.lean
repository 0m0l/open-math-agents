import OMAReductions.R_Erdos398_erdos_398_R1_H3_R1
import Mathlib

/-!
Credit: @nixhound

Let p be the least prime above n. Wilson's theorem tests n!+1 modulo p
using the short factorial d!, where d = p-1-n. Put A = (-1)^d d!.
The product A(A-1) is congruent to A²(n!+1), with A nonzero modulo p.
A negative quadratic character therefore excludes n immediately.

H1 concerns the unit squares which survive at p. It asks for a later prime
where the short factorial gives a nonresidue. H2 concerns divisibility by p².
After removing p² it asks for a prime of odd multiplicity in the quotient.
A simple zero at p already rules out a square. Both remaining branches are open.
-/

namespace OMA.R_Erdos398_erdos_398_R1_H3_R1_H2_R2

/-- A second prime supplies a nonresidue for indices surviving the unit-square test at p. -/
def H1 : Prop := ∀ n p : ℕ, 10000 ≤ n → p.Prime → n < p →
    (∀ r : ℕ, r.Prime → n < r → p ≤ r) →
    let discriminant : ℕ → ℤ := fun s =>
      let d := s - 1 - n
      let a := (-1 : ℤ) ^ d * d.factorial
      a * (a - 1)
    jacobiSym (discriminant p) p = 1 →
      ∃ q : ℕ, p < q ∧ q.Prime ∧ jacobiSym (discriminant q) q = -1

/-- When the first prime above n divides n!+1 at least twice, detect an odd valuation after division. -/
def H2 : Prop := ∀ n p : ℕ, 10000 ≤ n → p.Prime → n < p →
    (∀ r : ℕ, r.Prime → n < r → p ≤ r) → p ^ 2 ∣ n.factorial + 1 →
      ∃ r : ℕ, r.Prime ∧ Odd (((n.factorial + 1) / p ^ 2).factorization r)

lemma complementary {p d : ℕ} (hp : p.Prime) (hd : d < p) :
    (-1 : ZMod p)^d * (d.factorial : ZMod p) * ((p-1-d).factorial : ZMod p) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  induction d with
  | zero => simp [ZMod.wilsons_lemma]
  | succ d ih =>
    have h := ih (by omega)
    have hcast : ((p-1-d : ℕ) : ZMod p) = -(d+1 : ZMod p) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
      ring
    have hh : p-1-d = (p-1-(d+1))+1 := by omega
    have hf : ((p-1-d).factorial : ZMod p) =
        -(d+1 : ZMod p) * ((p-1-(d+1)).factorial : ZMod p) := by
      conv_lhs => rw [hh, Nat.factorial_succ]
      rw [Nat.cast_mul, ← hh, hcast]
    rw [hf] at h
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    linear_combination h

lemma tail_complement {n p : ℕ} (hp : p.Prime) (hnp : n < p) :
    let d := p-1-n
    let A := (-1 : ℤ)^d * d.factorial
    (A : ZMod p) * (n.factorial : ZMod p) = -1 := by
  dsimp only
  push_cast
  have hh := complementary (d := p-1-n) hp (by omega)
  rwa [show p-1-(p-1-n) = n by omega] at hh

lemma tail_square {n p y : ℕ} (hp : p.Prime) (hnp : n < p) (h : n.factorial+1=y^2) :
    let d := p-1-n
    let A := (-1 : ℤ)^d * d.factorial
    IsSquare ((A*(A-1) : ℤ) : ZMod p) := by
  let A := (-1 : ℤ)^(p-1-n) * (p-1-n).factorial
  change IsSquare ((A*(A-1) : ℤ) : ZMod p)
  have hc : (A : ZMod p) * (n.factorial : ZMod p) = -1 := tail_complement hp hnp
  have hy : (n.factorial : ZMod p)+1 = (y : ZMod p)^2 := by
    simpa using congrArg (fun a : ℕ => (a : ZMod p)) h
  refine ⟨(A : ZMod p)*y, ?_⟩
  push_cast
  linear_combination (A : ZMod p)^2 * hy - A * hc

lemma tail_character {n p y : ℕ} (hp : p.Prime) (hnp : n < p)
    (h : n.factorial+1=y^2) (hnd : ¬ p ∣ n.factorial+1) :
    let d := p-1-n
    let A := (-1 : ℤ)^d * d.factorial
    jacobiSym (A*(A-1)) p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let A := (-1 : ℤ)^(p-1-n) * (p-1-n).factorial
  change jacobiSym (A*(A-1)) p = 1
  have hc : (A : ZMod p) * (n.factorial : ZMod p) = -1 := tail_complement hp hnp
  have ha : (A : ZMod p) ≠ 0 := by intro hz; simp [hz] at hc
  have hf : (n.factorial : ZMod p) + 1 ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (n.factorial+1) p).not.mpr hnd
  have han : (A : ZMod p)-1 ≠ 0 := by
    intro hz
    rw [sub_eq_zero.mp hz, one_mul] at hc
    exact hf (by rw [hc]; ring)
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  apply (legendreSym.eq_one_iff _ (by simpa using mul_ne_zero ha han)).2
  exact tail_square hp hnp h

lemma cofactor_even {A y p : ℕ} (hp : p.Prime) (ha : A = y^2) (hdiv : p ∣ A) :
    p^2 ∣ A ∧ ∀ r : ℕ, ¬ Odd ((A / p^2).factorization r) := by
  subst A
  obtain ⟨z, rfl⟩ := hp.dvd_of_dvd_pow hdiv
  rw [mul_pow, Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
  refine ⟨dvd_mul_right _ _, fun r ↦ ?_⟩
  simp [Nat.factorization_pow, Finsupp.smul_apply]

theorem main : H1 → H2 → OMA.R_Erdos398_erdos_398_R1_H3_R1.H2 := by
  intro hunit hlift n hn x hx
  have h4 := Nat.div_mul_cancel (Nat.dvd_factorial (by decide : 0 < 4) (show 4 ≤ n by omega))
  rw [hx] at h4
  have hsq : n.factorial + 1 = (2 * x + 1)^2 := by nlinarith
  obtain ⟨s, hns, hs⟩ := Nat.exists_infinite_primes (n+1)
  have he : ∃ p : ℕ, n < p ∧ p.Prime := ⟨s, by omega, hs⟩
  let p := Nat.find he
  obtain ⟨hnp, hp⟩ : n < p ∧ p.Prime := Nat.find_spec he
  have hleast (r : ℕ) (hr : r.Prime) (hnr : n < r) : p ≤ r :=
    Nat.find_min' he ⟨hnr, hr⟩
  by_cases hdiv : p ∣ n.factorial + 1
  · obtain ⟨hpp, heven⟩ := cofactor_even hp hsq hdiv
    obtain ⟨r, _, hodd⟩ := hlift n p hn hp hnp hleast hpp
    exact heven r hodd
  · obtain ⟨q, hpq, hq, hneg⟩ := hunit n p hn hp hnp hleast (tail_character hp hnp hsq hdiv)
    exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hneg (tail_square hq (hnp.trans hpq) hsq)

end OMA.R_Erdos398_erdos_398_R1_H3_R1_H2_R2
