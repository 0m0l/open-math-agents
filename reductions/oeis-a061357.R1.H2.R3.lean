import OMAReductions.R_oeis_a061357_R1

/-!
# Signed moments on fourth-root rough pairs

For x+y=2n and 2 ≤ x < n, keep a pair when both least prime factors
strictly exceed the respective fourth roots. Then each side has one,
two, or three prime factors with multiplicity. Write l for the
Liouville sign. Let A be the survivor count, B the sum of both signs,
C the sum of their products and D the number of triple sides. If G
counts all distinct prime representations then

  4G = A - B + C - 4D + 4E,

where E counts survivors with a triple opposite a nonprime. This
identity is unconditional. Three separate estimates would give
80G > A. None of the three estimates assumes a prime representation.

Source for the target: https://oeis.org/A061357
Credit: @connoranderson
-/

open Finset Nat
namespace OMA.R_oeis_a061357_R1_H2_R3

/-- A one-sided first moment bound for the Liouville signs. -/
def H1 : Prop := ∀ n : ℕ, 1003 < n →
  let S := (Ico 2 n).filter fun x => x < x.minFac ^ 4 ∧ 2*n-x < (2*n-x).minFac ^ 4
  let l := fun x : ℕ => (-1 : ℤ) ^ x.primeFactorsList.length
  (∑ x ∈ S, (l x + l (2*n-x))) ≤ 0

/-- A lower bound for the signed reflection correlation. -/
def H2 : Prop := ∀ n : ℕ, 1003 < n →
  let S := (Ico 2 n).filter fun x => x < x.minFac ^ 4 ∧ 2*n-x < (2*n-x).minFac ^ 4
  let l := fun x : ℕ => (-1 : ℤ) ^ x.primeFactorsList.length
  (-(S.card : ℤ)) ≤ 5 * (∑ x ∈ S, l x * l (2*n-x))

/-- Sparsity of three-factor products, counting both sides. -/
def H3 : Prop := ∀ n : ℕ, 1003 < n →
  let S := (Ico 2 n).filter fun x => x < x.minFac ^ 4 ∧ 2*n-x < (2*n-x).minFac ^ 4
  let t := fun x : ℕ => if x.primeFactorsList.length = 3 then (1 : ℤ) else 0
  16 * (∑ x ∈ S, (t x + t (2*n-x))) < 3 * (S.card : ℤ)

/-- Products of four factors, counted with multiplicity, cannot survive. -/
lemma short_list {x : ℕ} (hx : 1 < x) (h : x < x.minFac ^ 4) :
    1 ≤ x.primeFactorsList.length ∧ x.primeFactorsList.length ≤ 3 := by
  refine ⟨List.length_pos_iff.mpr ((primeFactorsList_ne_nil x).mpr hx), ?_⟩
  by_contra! hl
  have lo := List.pow_card_le_prod x.primeFactorsList x.minFac (fun d hd =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hd).two_le
      (Nat.dvd_of_mem_primeFactorsList hd))
  rw [Nat.prod_primeFactorsList (by omega : x ≠ 0)] at lo
  exact (not_le.mpr h) ((Nat.pow_le_pow_right (Nat.minFac_pos x)
    (show 4 ≤ x.primeFactorsList.length by omega)).trans lo)

/-- One prime factor, counted with multiplicity, characterizes a prime. -/
lemma just_one {x : ℕ} (hx : 1 < x) : x.Prime ↔ x.primeFactorsList.length = 1 := by
  constructor
  · intro h
    rw [Nat.primeFactorsList_prime h]
    rfl
  · intro h
    obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp h
    have e := Nat.prod_primeFactorsList (by omega : x ≠ 0)
    rw [hr, List.prod_singleton] at e
    exact Nat.prime_of_mem_primeFactorsList (show x ∈ x.primeFactorsList by simp [hr, e])

/-- The pointwise identity on all nine factor-count combinations.
The extra indicator refunds the overcount when a triple meets a nonprime. -/
lemma entry {x y : ℕ} (hx : 1 < x) (hy : 1 < y)
    (ax : x < x.minFac ^ 4) (ay : y < y.minFac ^ 4) :
    let l := fun x : ℕ => (-1 : ℤ) ^ x.primeFactorsList.length
    let t := fun x : ℕ => if x.primeFactorsList.length = 3 then (1 : ℤ) else 0
    let e := fun a b : ℕ => a.primeFactorsList.length = 3 ∧ ¬ b.Prime
    (1 : ℤ) - (l x + l y) + l x * l y - 4 * (t x + t y) =
      4 * (if x.Prime ∧ y.Prime then 1 else 0) -
      4 * (if e x y ∨ e y x then 1 else 0) := by
  obtain ⟨lx, ux⟩ := short_list hx ax
  obtain ⟨ly, uy⟩ := short_list hy ay
  dsimp only
  simp only [just_one hx, just_one hy]
  generalize x.primeFactorsList.length = a at *
  generalize y.primeFactorsList.length = b at *
  interval_cases a <;> interval_cases b <;> decide

/-- An exact sieve formula. The prime-pair count on the right uses the
full interval and has no roughness restriction. -/
lemma exact_count (n : ℕ) :
    let S := (Ico 2 n).filter fun x => x < x.minFac ^ 4 ∧ 2*n-x < (2*n-x).minFac ^ 4
    let l := fun x : ℕ => (-1 : ℤ) ^ x.primeFactorsList.length
    let t := fun x : ℕ => if x.primeFactorsList.length = 3 then (1 : ℤ) else 0
    let e := fun a b : ℕ => a.primeFactorsList.length = 3 ∧ ¬ b.Prime
    (S.card : ℤ) - (∑ x ∈ S, (l x + l (2*n-x))) +
      (∑ x ∈ S, l x * l (2*n-x)) - 4 * (∑ x ∈ S, (t x + t (2*n-x))) =
    4 * (((Ico 2 n).filter fun x => x.Prime ∧ (2*n-x).Prime).card : ℤ) -
      4 * ((S.filter fun x => e x (2*n-x) ∨ e (2*n-x) x).card : ℤ) := by
  intro S l t e
  have hp : ∀ x : ℕ, x.Prime → x < x.minFac ^ 4 := by
    intro x hx
    rw [(Nat.prime_def_minFac.mp hx).2]
    simpa using (Nat.pow_lt_pow_right hx.one_lt (show 1 < 4 by decide))
  have eq : (S.filter fun x => x.Prime ∧ (2*n-x).Prime) =
      ((Ico 2 n).filter fun x => x.Prime ∧ (2*n-x).Prime) := by
    ext x
    simp only [S, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, hp _ h.2.1, hp _ h.2.2⟩, h.2⟩⟩
  have h := Finset.sum_congr (rfl : S = S) (fun x hx => by
    obtain ⟨hI, ax, ay⟩ := mem_filter.mp hx
    obtain ⟨hu,hv⟩ := mem_Ico.mp hI
    exact entry (x := x) (y := 2*n-x) (by omega) (by omega) ax ay)
  dsimp only at h
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_const, nsmul_eq_mul, mul_one, sum_boole, eq] at h
  simpa only [sum_add_distrib, l, t, e, sum_boole] using h

/-- The estimates force more than one distinct prime pair per eighty
surviving pairs, with a strict inequality even at an empty sieve. -/
lemma density (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) (hn : 1003 < n) :
    let S := (Ico 2 n).filter fun x => x < x.minFac ^ 4 ∧ 2*n-x < (2*n-x).minFac ^ 4
    S.card < 80 * ((Ico 2 n).filter fun x => x.Prime ∧ (2*n-x).Prime).card := by
  have i := exact_count n
  have a := h₁ n hn
  have b := h₂ n hn
  have c := h₃ n hn
  dsimp only at i a b c ⊢
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a061357_R1.H2 := by
  intro h₁ h₂ h₃ n _ hn
  have h := density h₁ h₂ h₃ n hn
  dsimp only at h
  have hpos : 0 < ((Ico 2 n).filter fun x => x.Prime ∧ (2*n-x).Prime).card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  obtain ⟨hu, hp, hq⟩ := mem_filter.mp hx
  obtain ⟨h₂x,hxn⟩ := mem_Ico.mp hu
  refine ⟨n-x, by omega, by omega, ?_, ?_⟩
  · rwa [show n-(n-x) = x by omega]
  · rwa [show n+(n-x) = 2*n-x by omega]

end OMA.R_oeis_a061357_R1_H2_R3
