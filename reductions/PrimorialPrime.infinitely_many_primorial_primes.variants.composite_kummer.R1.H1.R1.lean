import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1
import Mathlib

/-!
# Composite Kummer numbers via quadratic switches and higher characters

Let q_j be the prime of index j, starting at zero, and P_n the product of
the first n primes. Work with 2N ≤ j < 3N. On N ≤ n < 2N, a quadratic
nonresidue q_n modulo q_j switches the quadratic character between P_n
and P_(n+1). Both endpoints lie in [N,2N]. Cauchy–Schwarz turns H1 into
at least N²/4 switches, so the two low-order characters contribute at
least N²/4 in total. H2 bounds the negative contribution of the other
characters on arbitrarily large blocks. Orthogonality then forces a
1-residue. Bertrand's postulate and a lower bound for P_n ensure that
q_j² ≤ P_n−1 eventually.

H1 is a quadratic mean-square estimate involving only individual primes.
H2 concerns character sums of primorials. The two estimates are hypotheses.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1_H1_R1

namespace PrimorialPrime

theorem kummer_prime_window (n j : ℕ) (hn : 2048 ≤ n) (hnj : n ≤ j) (hj : j < 3 * n) :
    let p := Nat.nth Nat.Prime j
    p * p ≤ Nat.kthPrimorial n - 1 ∧ p.Prime ∧ p.Coprime (Nat.kthPrimorial n) := by
  have hp : Nat.Prime (Nat.nth Nat.Prime j) := Nat.prime_nth_prime j
  have hdiv : ∀ k ≤ j, ¬ Nat.nth Nat.Prime j ∣ Nat.kthPrimorial k := by
    intro k
    induction k with
    | zero => simp [hp.ne_one]
    | succ k ih =>
      intro hkj
      rw [Nat.kthPrimorial_succ, hp.dvd_mul]
      refine not_or.mpr ⟨ih (by omega), ?_⟩
      exact Nat.not_dvd_of_pos_of_lt (Nat.prime_nth_prime k).pos
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : k < j))
  have hupper : ∀ k : ℕ, Nat.nth Nat.Prime k ≤ 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨q, hq, hlt, hle⟩ :=
        Nat.exists_prime_lt_and_le_two_mul _ (Nat.prime_nth_prime k).ne_zero
      have hnext : Nat.nth Nat.Prime (k + 1) ≤ q := by
        by_contra! h
        exact (not_le_of_gt hlt) (Nat.le_nth_of_lt_nth_succ h hq)
      calc
        Nat.nth Nat.Prime (k + 1) ≤ q := hnext
        _ ≤ 2 * Nat.nth Nat.Prime k := hle
        _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 + 1) := by rw [pow_succ (2 : ℕ) (k + 1), Nat.mul_comm]
  have hlower : ∀ k : ℕ, 2 ^ (8 * k) ≤ Nat.kthPrimorial (256 + k) := by
    intro k
    induction k with
    | zero =>
      simpa using (show 1 ≤ Nat.kthPrimorial 256 from
        Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos)
    | succ k ih =>
      have hfactor : 2 ^ 8 ≤ Nat.nth Nat.Prime (256 + k) :=
        (show 256 ≤ 256 + k by omega).trans (Nat.le_nth fun hf => (hf.not_infinite
          Nat.infinite_setOfPred_prime).elim)
      calc
        2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 2 ^ 8 := by rw [Nat.mul_add, Nat.mul_one, pow_add]
        _ ≤ Nat.kthPrimorial (256 + k) * Nat.nth Nat.Prime (256 + k) := Nat.mul_le_mul ih hfactor
        _ = Nat.kthPrimorial (256 + (k + 1)) := (Nat.kthPrimorial_succ (256 + k)).symm
  have hpow : 2 ^ (8 * (n - 256)) ≤ Nat.kthPrimorial n := by
    simpa [Nat.add_sub_of_le (by omega : 256 ≤ n)] using hlower (n - 256)
  have hsquare : Nat.nth Nat.Prime j * Nat.nth Nat.Prime j < Nat.kthPrimorial n := by
    calc
      Nat.nth Nat.Prime j * Nat.nth Nat.Prime j ≤ 2 ^ (j + 1) * 2 ^ (j + 1) :=
        Nat.mul_le_mul (hupper j) (hupper j)
      _ = 2 ^ (j + 1 + (j + 1)) := (pow_add _ _ _).symm
      _ < 2 ^ (8 * (n - 256)) := (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ))) (by omega)
      _ ≤ Nat.kthPrimorial n := hpow
  exact ⟨by omega, hp, hp.coprime_iff_not_dvd.mpr (hdiv n hnj)⟩

end PrimorialPrime

open scoped BigOperators
open Finset

namespace PrimorialPrime

/-- The signed row sums control how often a relation holds in the rank window. -/
theorem kummer_count_of_variance (N : ℕ) (V : ℕ → ℕ → Prop) [DecidableRel V]
    (hvar : 4 * ∑ j ∈ Ico (2 * N) (3 * N),
      (∑ n ∈ Ico N (2 * N), if V n j then (-1 : ℝ) else 1) ^ 2 ≤ (N : ℝ) ^ 3) :
    N * N ≤ 4 * ∑ j ∈ Ico (2 * N) (3 * N),
      ((Ico N (2 * N)).filter (fun n => V n j)).card := by
  let I := Ico N (2 * N)
  let J := Ico (2 * N) (3 * N)
  let C (j : ℕ) := (I.filter (fun n => V n j)).card
  let B (j : ℕ) := ∑ n ∈ I, if V n j then (-1 : ℝ) else 1
  let S : ℝ := ∑ j ∈ J, B j
  have hI : I.card = N := by
    dsimp [I]
    rw [Nat.card_Ico]
    omega
  have hJ : J.card = N := by
    dsimp [J]
    rw [Nat.card_Ico]
    omega
  have hB (j : ℕ) : B j = (N : ℝ) - 2 * (C j : ℝ) := by
    calc
      B j = ∑ n ∈ I, ((1 : ℝ) - 2 * (if V n j then 1 else 0)) := by
        apply sum_congr rfl
        intro n _
        split_ifs <;> norm_num
      _ = (N : ℝ) - 2 * (C j : ℝ) := by
        rw [sum_sub_distrib, ← mul_sum, sum_boole]
        simp [hI, C]
  have hS : S = (N : ℝ) ^ 2 - 2 * ((∑ j ∈ J, C j : ℕ) : ℝ) := by
    dsimp only [S]
    simp_rw [hB]
    rw [sum_sub_distrib, ← mul_sum, sum_const, hJ, nsmul_eq_mul, Nat.cast_sum, pow_two]
  have hCS : S ^ 2 ≤ (N : ℝ) * ∑ j ∈ J, B j ^ 2 := by
    simpa [S, hJ] using sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) B
  change 4 * (∑ j ∈ J, B j ^ 2) ≤ (N : ℝ) ^ 3 at hvar
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hSsq : (2 * S) ^ 2 ≤ ((N : ℝ) ^ 2) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hvar hN
    nlinarith only [hCS, hm]
  have hSle : 2 * S ≤ (N : ℝ) ^ 2 :=
    (abs_le_of_sq_le_sq' hSsq (sq_nonneg _)).2
  have hC : (N : ℝ) ^ 2 ≤ 4 * ((∑ j ∈ J, C j : ℕ) : ℝ) := by
    linarith only [hS, hSle]
  change N * N ≤ 4 * ∑ j ∈ J, C j
  exact_mod_cast (show (N : ℝ) * (N : ℝ) ≤ 4 * ((∑ j ∈ J, C j : ℕ) : ℝ) by
    simpa only [pow_two] using hC)

open Classical in
theorem kummer_nonsquare_count_of_variance (N : ℕ)
    (hvar : 4 * ∑ j ∈ Ico (2 * N) (3 * N),
      (∑ n ∈ Ico N (2 * N),
        if ¬ IsSquare ((Nat.nth Nat.Prime n : ℕ) : ZMod (Nat.nth Nat.Prime j))
        then (-1 : ℝ) else 1) ^ 2 ≤ (N : ℝ) ^ 3) :
    N * N ≤ 4 * ∑ j ∈ Ico (2 * N) (3 * N),
      ((Ico N (2 * N)).filter (fun n =>
        ¬ IsSquare ((Nat.nth Nat.Prime n : ℕ) : ZMod (Nat.nth Nat.Prime j)))).card :=
  kummer_count_of_variance N
    (fun n j => ¬ IsSquare ((Nat.nth Nat.Prime n : ℕ) : ZMod (Nat.nth Nat.Prime j))) hvar

end PrimorialPrime

open scoped BigOperators Classical

theorem kummer_count_le_twice
    (N : ℕ) (V S : ℕ → ℕ → Prop)
    (h : ∀ j ∈ Finset.Ico (2 * N) (3 * N), ∀ n ∈ Finset.Ico N (2 * N),
      V n j → S n j ∨ S (n + 1) j) :
    (∑ j ∈ Finset.Ico (2 * N) (3 * N), ((Finset.Ico N (2 * N)).filter (fun n => V n j)).card)
      ≤ 2 * ∑ j ∈ Finset.Ico (2 * N) (3 * N),
        ((Finset.Icc N (2 * N)).filter (fun n => S n j)).card := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  let a := (Finset.Ico N (2 * N)).filter (fun n => S n j)
  let b := (Finset.Ico N (2 * N)).filter (fun n => S (n + 1) j)
  let c := (Finset.Icc N (2 * N)).filter (fun n => S n j)
  have ha : a ⊆ c := by
    intro n hn
    change n ∈ (Finset.Ico N (2 * N)).filter (fun n => S n j) at hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    change n ∈ (Finset.Icc N (2 * N)).filter (fun n => S n j)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn.1.1, hn.1.2.le⟩, hn.2⟩
  have hb : b.image (fun n => n + 1) ⊆ c := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    change n ∈ (Finset.Ico N (2 * N)).filter (fun n => S (n + 1) j) at hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    change n + 1 ∈ (Finset.Icc N (2 * N)).filter (fun n => S n j)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have hcard : b.card ≤ c.card := by
    rw [← Finset.card_image_of_injective b (f := fun n => n + 1)
      (by intro n m hnm; exact Nat.add_right_cancel hnm)]
    exact Finset.card_le_card hb
  have hv : (Finset.Ico N (2 * N)).filter (fun n => V n j) ⊆ a ∪ b := by
    intro n hn
    obtain ⟨hni, hnv⟩ := Finset.mem_filter.mp hn
    rcases h j hj n hni hnv with hs | hs
    · exact Finset.mem_union_left b (Finset.mem_filter.mpr ⟨hni, hs⟩)
    · exact Finset.mem_union_right a (Finset.mem_filter.mpr ⟨hni, hs⟩)
  calc
    _ ≤ (a ∪ b).card := Finset.card_le_card hv
    _ ≤ a.card + b.card := Finset.card_union_le a b
    _ ≤ c.card + c.card := Nat.add_le_add (Finset.card_le_card ha) hcard
    _ = _ := (two_mul _).symm

open scoped BigOperators Classical

theorem kummer_isSquare_mul_iff_not {p : ℕ} (hp : p.Prime) {a b : ZMod p}
    (ha : a ≠ 0) (hb : ¬ IsSquare b) :
    IsSquare (a * b) ↔ ¬ IsSquare a := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hb0 : b ≠ 0 := fun h => hb (h ▸ IsSquare.zero)
  have hχb : quadraticChar (ZMod p) b = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr hb
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha hb0), map_mul, hχb,
    ← quadraticChar_one_iff_isSquare ha, ← quadraticChar_eq_neg_one_iff_not_one ha]
  constructor <;> intro h <;> linarith

theorem kummer_isSquare_or_mul {p : ℕ} (hp : p.Prime) {a b : ZMod p}
    (ha : a ≠ 0) (hb : ¬ IsSquare b) : IsSquare a ∨ IsSquare (a * b) := by
  by_cases h : IsSquare a
  · exact Or.inl h
  · exact Or.inr ((kummer_isSquare_mul_iff_not hp ha hb).mpr h)

section
variable {p : ℕ} [hp : Fact p.Prime]


private theorem kummer_quadraticChar_sq : ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ^ 2 = 1 :=
  ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).sq_eq_one

private theorem kummer_quadraticChar_eval {a : ZMod p} :
    ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) a = (quadraticChar (ZMod p) a : ℂ) := rfl

private theorem kummer_character_sq_eval {χ : DirichletCharacter ℂ p} (hχ : χ ^ 2 = 1)
    {a : ZMod p} (ha : a ≠ 0) : χ a ^ 2 = 1 := by
  rw [← MulChar.pow_apply' χ two_ne_zero, hχ, MulChar.one_apply ha.isUnit]

private theorem kummer_character_eq_on_square {χ : DirichletCharacter ℂ p} (hχ : χ ^ 2 = 1)
    {a : ZMod p} (ha : a ≠ 0) (hs : IsSquare a) : χ a = 1 := by
  obtain ⟨r, rfl⟩ := hs
  rw [map_mul, ← pow_two]
  exact kummer_character_sq_eval hχ (fun h => ha (by simp [h]))

private theorem kummer_character_eq_on_nonsquare {χ : DirichletCharacter ℂ p} (hχ : χ ^ 2 = 1)
    {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : χ a = χ b := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ IsSquare.zero)
  have hs := (kummer_isSquare_mul_iff_not hp.out ha0 hb).mpr ha
  have hm : χ a * χ b = 1 := by
    rw [← map_mul]
    exact kummer_character_eq_on_square hχ (mul_ne_zero ha0 hb0) hs
  calc
    χ a = χ a * (χ b * χ b) := by rw [← pow_two, kummer_character_sq_eval hχ hb0, mul_one]
    _ = χ b := by rw [← mul_assoc, hm, one_mul]

private theorem kummer_quadraticChar_classify (hp2 : p ≠ 2)
    {χ : DirichletCharacter ℂ p} (hχ : χ ^ 2 = 1) :
    χ = 1 ∨ χ = ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) := by
  have hp2' : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp2
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare hp2'
  have hb0 : b ≠ 0 := fun h => hb (h ▸ IsSquare.zero)
  rcases sq_eq_one_iff.mp (kummer_character_sq_eval hχ hb0) with h | h
  · left
    rw [MulChar.ext_iff]
    intro a
    rw [MulChar.one_apply_coe]
    by_cases hs : IsSquare (a : ZMod p)
    · exact kummer_character_eq_on_square hχ a.ne_zero hs
    · exact (kummer_character_eq_on_nonsquare hχ hs hb).trans h
  · right
    rw [MulChar.ext_iff]
    intro a
    rw [kummer_quadraticChar_eval]
    by_cases hs : IsSquare (a : ZMod p)
    · rw [(quadraticChar_one_iff_isSquare a.ne_zero).mpr hs, Int.cast_one]
      exact kummer_character_eq_on_square hχ a.ne_zero hs
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs, Int.cast_neg, Int.cast_one]
      exact (kummer_character_eq_on_nonsquare hχ hs hb).trans h

theorem kummer_quadratic_re_sum (hp2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) :
    (∑ χ ∈ (Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ ^ 2 = 1)), (χ a).re) =
      if IsSquare a then (2 : ℝ) else 0 := by
  have hp2' : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp2
  have hne : ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
      (quadraticChar_ne_one hp2')
  have hf : Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ ^ 2 = 1) =
      {1, ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))} := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact kummer_quadraticChar_classify hp2
    · rintro (rfl | rfl)
      · exact one_pow _
      · exact kummer_quadraticChar_sq
  rw [hf, Finset.sum_insert (by simpa using hne.symm), Finset.sum_singleton,
    MulChar.one_apply ha.isUnit, kummer_quadraticChar_eval]
  by_cases hs : IsSquare a
  · simp [(quadraticChar_one_iff_isSquare ha).mpr hs, hs]
    norm_num
  · simp [quadraticChar_neg_one_iff_not_isSquare.mpr hs, hs]

end

open scoped BigOperators

theorem kummer_fourier_orthogonality (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) :
    (∑ χ : DirichletCharacter ℂ p, (χ a).re) =
      if a = 1 then (↑(p - 1) : ℝ) else 0 := by
  classical
  have h := congrArg Complex.re (DirichletCharacter.sum_characters_eq ℂ a)
  rw [Complex.re_sum, Nat.totient_prime hp.out] at h
  split_ifs at h ⊢ <;> simpa using h

theorem kummer_fourier_split (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ ^ 2 = 1), (χ a).re) +
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ ^ 2 ≠ 1), (χ a).re) =
      if a = 1 then (↑(p - 1) : ℝ) else 0 := by
  classical
  rw [Finset.sum_filter_add_sum_filter_not]
  exact kummer_fourier_orthogonality p a

namespace PrimorialPrime

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem kummer_nth_prime_twentyOne : Nat.nth Nat.Prime 21 = 79 :=
  Nat.nth_count (show Nat.Prime 79 by decide)

theorem kummer_primorial_ten : Nat.kthPrimorial 10 = 6469693230 := by
  norm_num [Nat.kthPrimorial_succ]

/-- The zero-based prime index 21 lies in the second block for N = 8.
At n = 10 this prime divides the primorial minus one. -/
theorem kummer_block_eight_witness :
    8 ≤ (10 : ℕ) ∧ 10 < 2 * 8 ∧ 2 * 8 ≤ (21 : ℕ) ∧ 21 < 3 * 8 ∧
      let p := Nat.nth Nat.Prime 21
      p.Prime ∧ p * p ≤ Nat.kthPrimorial 10 - 1 ∧
        Nat.kthPrimorial 10 % p = 1 ∧ p ∣ Nat.kthPrimorial 10 - 1 ∧
          (Nat.kthPrimorial 10 : ZMod p) = 1 := by
  rw [kummer_nth_prime_twentyOne, kummer_primorial_ten]
  decide

end PrimorialPrime

open scoped BigOperators Classical

/-- A quadratic mean-square estimate for the prime factors themselves.
The inner sum measures the residue/nonresidue imbalance between two
disjoint blocks of primes with indices starting at zero. -/
def H1 : Prop :=
  let V := fun n j : ℕ => ¬ IsSquare ((Nat.nth Nat.Prime n : ℕ) : ZMod (Nat.nth Nat.Prime j))
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    4 * (∑ j ∈ Finset.Ico (2*N) (3*N),
      (∑ n ∈ Finset.Ico N (2*N), if V n j then (-1:ℝ) else 1)^2) ≤ (N:ℝ)^3

/-- A one-sided lower bound on the remaining character contribution on
arbitrarily large blocks. Only characters whose square is nontrivial occur. -/
def H2 : Prop :=
  let A := fun n j : ℕ =>
    let q := Nat.nth Nat.Prime j
    letI : Fact q.Prime := ⟨Nat.prime_nth_prime j⟩
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ^ 2 ≠ 1),
      (χ (Nat.kthPrimorial n : ZMod q)).re
  ∀ B : ℕ, ∃ N ≥ B,
    -(N:ℝ)^2 < 4 * (∑ j ∈ Finset.Ico (2*N) (3*N), ∑ n ∈ Finset.Icc N (2*N), A n j)

private theorem sum_indicator_two (I : Finset ℕ) (S : ℕ → Prop) :
    (∑ n ∈ I, if S n then (2 : ℝ) else 0) = 2 * ((I.filter S).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp [mul_comm]

theorem main : H1 → H2 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1.H1 := by
  intro low high
  let V := fun n j : ℕ => ¬ IsSquare ((Nat.nth Nat.Prime n : ℕ) : ZMod (Nat.nth Nat.Prime j))
  let S := fun n j : ℕ => IsSquare ((Nat.kthPrimorial n : ℕ) : ZMod (Nat.nth Nat.Prime j))
  let A := fun n j : ℕ =>
    let q := Nat.nth Nat.Prime j
    letI : Fact q.Prime := ⟨Nat.prime_nth_prime j⟩
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ^ 2 ≠ 1),
      (χ (Nat.kthPrimorial n : ZMod q)).re
  obtain ⟨N₀, hlo⟩ := low
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hN, hhi⟩ := high (max (max N₀ 2048) (B+1))
  have hsmall : 2048 ≤ N := ((le_max_right N₀ 2048).trans (le_max_left _ _)).trans hN
  have hlarge : B < N := (le_max_right (max N₀ 2048) (B+1)).trans hN
  have hN₀ : N₀ ≤ N := ((le_max_left N₀ 2048).trans (le_max_left _ _)).trans hN
  let J := Finset.Ico (2*N) (3*N)
  let I := Finset.Icc N (2*N)
  change -(N:ℝ)^2 < 4 * (∑ j ∈ J, ∑ n ∈ I, A n j) at hhi
  have win {j n : ℕ} (hj : j ∈ J) (hn : n ∈ I) :
      let p := Nat.nth Nat.Prime j
      p * p ≤ Nat.kthPrimorial n - 1 ∧ p.Prime ∧ p.Coprime (Nat.kthPrimorial n) := by
    have hh := Finset.mem_Ico.mp hj
    have hh' := Finset.mem_Icc.mp hn
    exact PrimorialPrime.kummer_prime_window n j (by omega) (by omega) (by omega)
  have nz {j n : ℕ} (hj : j ∈ J) (hn : n ∈ I) :
      (Nat.kthPrimorial n : ZMod (Nat.nth Nat.Prime j)) ≠ 0 := by
    have w := win hj hn
    exact fun h => (w.2.1.coprime_iff_not_dvd.mp w.2.2) ((ZMod.natCast_eq_zero_iff ..).mp h)
  have vcount : N*N ≤ 4 * ∑ j ∈ J, ((Finset.Ico N (2*N)).filter (fun n => V n j)).card :=
    PrimorialPrime.kummer_nonsquare_count_of_variance N (hlo N hN₀)
  have cover := kummer_count_le_twice N V S (by
    intro j hj n hn hv
    have hn' : n ∈ I := Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hn).1,(Finset.mem_Ico.mp hn).2.le⟩
    have hs := kummer_isSquare_or_mul (Nat.prime_nth_prime j) (nz hj hn') hv
    simpa only [S,Nat.kthPrimorial_succ,Nat.cast_mul] using hs)
  have hcover : (∑ j ∈ J, ((Finset.Ico N (2*N)).filter (fun n => V n j)).card) ≤
      2 * ∑ j ∈ J, (I.filter (fun n => S n j)).card := by
    dsimp only [J,I]
    convert! cover using 1
    congr! 4
  have budget : N*N ≤ 8 * ∑ j ∈ J, (I.filter (fun n => S n j)).card := by omega
  have hit : ∃ j ∈ J, ∃ n ∈ I, (Nat.kthPrimorial n : ZMod (Nat.nth Nat.Prime j)) = 1 := by
    by_contra! miss
    have row (j : ℕ) (hj : j ∈ J) :
        (∑ n ∈ I, A n j) = -(2 * ((I.filter (fun n => S n j)).card : ℝ)) := by
      rw [← sum_indicator_two, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      let p := Nat.nth Nat.Prime j
      let _ : Fact p.Prime := ⟨Nat.prime_nth_prime j⟩
      have hj₂ : p ≠ 2 := by
        have hidx : j ≤ p := Nat.le_nth fun hf => (hf.not_infinite Nat.infinite_setOfPred_prime).elim
        have := (Finset.mem_Ico.mp hj).1
        omega
      have hh := kummer_fourier_split p (Nat.kthPrimorial n : ZMod p)
      rw [kummer_quadratic_re_sum hj₂ (nz hj hn), if_neg (miss j hj n hn)] at hh
      by_cases hs : S n j
      · rw [if_pos (show IsSquare (Nat.kthPrimorial n : ZMod p) from hs)] at hh
        rw [if_pos hs]
        exact eq_neg_of_add_eq_zero_right hh
      · rw [if_neg (show ¬ IsSquare (Nat.kthPrimorial n : ZMod p) from hs)] at hh
        rw [if_neg hs]
        exact eq_neg_of_add_eq_zero_right hh
    have ht : (∑ j ∈ J, ∑ n ∈ I, A n j) =
        -(2 * ((∑ j ∈ J, (I.filter (fun n => S n j)).card : ℕ) : ℝ)) := by
      simp only [Nat.cast_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl row
    have hb : (N:ℝ)*(N:ℝ) ≤ 8 * ((∑ j ∈ J, (I.filter (fun n => S n j)).card : ℕ) : ℝ) := by
      exact_mod_cast budget
    rw [ht] at hhi
    nlinarith
  obtain ⟨j,hj,n,hn,h⟩ := hit
  let p := Nat.nth Nat.Prime j
  have w := win hj hn
  have hp : 1 < p := w.2.1.one_lt
  have hm := congrArg (ZMod.val : ZMod p → ℕ) h
  have hr : Nat.kthPrimorial n % p = 1 := by
    simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] using hm
  exact ⟨n, ⟨p, w.2.1, w.1, hr⟩, hlarge.trans_le (Finset.mem_Icc.mp hn).1⟩

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1_H1_R1
