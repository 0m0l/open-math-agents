import FormalConjectures.ErdosProblems.«302»
import Mathlib

/-!
# An explicit series for the limiting density in Erdős 302

The sieve, pruning and smooth-part decomposition below are adapted from
Faruk Eren Çıracıoğlu, https://github.com/erenciracioglu-dotcom/erdos-302-limit-exists
(commit 327ba0ba1424e611b9ab139f991ca8b8ba7e303d, Apache-2.0, PALOMAR-2026-11-29-000077).
This single-file port targets Lean 4.33.1. The original existence theorem is also due
independently to Dmitry Khanukov (2026). The problem definitions are from the
Formal Conjectures authors (Copyright 2026 The Formal Conjectures Authors,
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0).

The new part after limit_exists_of_mf identifies the constant by an absolutely
convergent series of computable rationals. For cutoff K use only primes < 2K
and ratios u/v with 0 < u < v < K. In each smooth-number hypergraph, weight
the increments of the independence number by 1/n and stop at n = J², where
J = 4 · 2^(number of allowed primes) · 2^K. Multiplying by the density of
rough integers gives the truncated density to within 2^(-K) by a dyadic
tail estimate. Adding 2 · 2^(-K) produces decreasing upper bounds, whose
successive differences give the series. These finite computations grow very
quickly. The formula gives an exact value, without a practical decimal estimate.
-/

namespace S302

/-
# Erdős Problem 302: definitions, the parametrization of the triples, and a "largest free subset" API

`NoUnitFractionTriple` and `IsMaxNoTripleCard` are copied from
`FormalConjectures/ErdosProblems/302.lean` (formal-conjectures, Apache-2.0).
-/

/-- A finite set of positive integers with no solution of `1/a = 1/b + 1/c` in distinct elements. -/
def NoUnitFractionTriple (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c

/-- `m` is the largest size of a subset of `{1, …, N}` without a unit fraction triple. -/
def IsMaxNoTripleCard (N m : ℕ) : Prop :=
  IsGreatest {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k} m

/-- `(a, b, c) = (d u v, d u (u + v), d v (u + v))` with `0 < d`, `0 < u < v`, `gcd u v = 1`. -/
def Trip (a b c : ℕ) : Prop :=
  ∃ d u v : ℕ, 0 < d ∧ 0 < u ∧ u < v ∧ Nat.Coprime u v ∧
    a = d * u * v ∧ b = d * u * (u + v) ∧ c = d * v * (u + v)

/-- A triple whose parameter `v` is smaller than `K`. -/
def TripLt (K a b c : ℕ) : Prop :=
  ∃ d u v : ℕ, 0 < d ∧ 0 < u ∧ u < v ∧ v < K ∧ Nat.Coprime u v ∧
    a = d * u * v ∧ b = d * u * (u + v) ∧ c = d * v * (u + v)

/-- No triple inside `A`. -/
def FreeAll (A : Finset ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ Trip a b c

/-- No triple with parameter `v < K` inside `A`. -/
def FreeLt (K : ℕ) (A : Finset ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ TripLt K a b c

theorem TripLt.trip {K a b c : ℕ} (h : TripLt K a b c) : Trip a b c := by
  obtain ⟨d, u, v, hd, hu, huv, -, hcop, ha, hb, hc⟩ := h
  exact ⟨d, u, v, hd, hu, huv, hcop, ha, hb, hc⟩

theorem FreeAll.freeLt {A : Finset ℕ} (h : FreeAll A) (K : ℕ) : FreeLt K A :=
  fun a ha b hb c hc ht => h a ha b hb c hc ht.trip

theorem freeAll_empty : FreeAll ∅ := fun a ha => by simp at ha

theorem freeLt_empty (K : ℕ) : FreeLt K ∅ := fun a ha => by simp at ha

theorem FreeLt.subset {K : ℕ} {A B : Finset ℕ} (h : FreeLt K A) (hBA : B ⊆ A) : FreeLt K B :=
  fun a ha b hb c hc => h a (hBA ha) b (hBA hb) c (hBA hc)

theorem FreeAll.subset {A B : Finset ℕ} (h : FreeAll A) (hBA : B ⊆ A) : FreeAll B :=
  fun a ha b hb c hc => h a (hBA ha) b (hBA hb) c (hBA hc)

/-- The elements of a triple are positive and increasing. -/
theorem Trip.lt_lt {a b c : ℕ} (h : Trip a b c) : 0 < a ∧ a < b ∧ b < c := by
  obtain ⟨d, u, v, hd, hu, huv, -, rfl, rfl, rfl⟩ := h
  have hv : 0 < v := lt_trans hu huv
  have hdu : 0 < d * u := Nat.mul_pos hd hu
  refine ⟨Nat.mul_pos hdu hv, ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left (by omega) hdu
  · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left huv hd) (by omega)

/-- A triple solves `1/a = 1/b + 1/c`. -/
theorem Trip.eq {a b c : ℕ} (h : Trip a b c) :
    (1 : ℚ) / a = (1 : ℚ) / b + (1 : ℚ) / c := by
  obtain ⟨d, u, v, hd, hu, huv, -, rfl, rfl, rfl⟩ := h
  have hv : 0 < v := lt_trans hu huv
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have huv' : (u : ℚ) + v ≠ 0 := by
    have : (0 : ℚ) < (u : ℚ) + v := by
      have h1 : (0 : ℚ) < u := by exact_mod_cast hu
      have h2 : (0 : ℚ) < v := by exact_mod_cast hv
      linarith
    exact this.ne'
  push_cast
  rw [div_add_div _ _ (mul_ne_zero (mul_ne_zero hd' hu') huv')
    (mul_ne_zero (mul_ne_zero hd' hv') huv'),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hd' hu') hv')
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hd' hu') huv')
        (mul_ne_zero (mul_ne_zero hd' hv') huv'))]
  ring

/-- Every solution of `1/a = 1/b + 1/c` in positive integers with `b < c` is a triple. -/
theorem trip_of_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b < c)
    (h : (1 : ℚ) / a = (1 : ℚ) / b + (1 : ℚ) / c) : Trip a b c := by
  have hnat : b * c = a * (b + c) := by
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [div_add_div _ _ hb' hc', div_eq_div_iff ha' (mul_ne_zero hb' hc')] at h
    have h2 : (b : ℚ) * c = a * (b + c) := by linear_combination h
    exact_mod_cast h2
  obtain ⟨g, u, v, hg, hcop, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left c hb)
  have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  have huv : u < v := lt_of_mul_lt_mul_right hbc (Nat.zero_le g)
  have hv : 0 < v := lt_trans hu huv
  have key : g * (u * v) = a * (u + v) := by
    have h3 : g * (u * v) * g = a * (u + v) * g := by
      calc g * (u * v) * g = u * g * (v * g) := by ring
        _ = a * (u * g + v * g) := hnat
        _ = a * (u + v) * g := by ring
    exact Nat.eq_of_mul_eq_mul_right hg h3
  have hcop' : Nat.Coprime (u + v) (u * v) :=
    Nat.Coprime.mul_right (Nat.coprime_self_add_left.mpr hcop.symm)
      (Nat.coprime_add_self_left.mpr hcop)
  have hdvd : (u + v) ∣ g := by
    have h4 : (u + v) ∣ g * (u * v) := by
      rw [key]
      exact dvd_mul_left _ _
    exact hcop'.dvd_of_dvd_mul_right h4
  obtain ⟨d, rfl⟩ := hdvd
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hg)
  have hsum : 0 < u + v := by omega
  have ha_eq : a = d * u * v := by
    have h5 : a * (u + v) = d * u * v * (u + v) := by
      rw [← key]
      ring
    exact Nat.eq_of_mul_eq_mul_right hsum h5
  exact ⟨d, u, v, hd, hu, huv, hcop, ha_eq, by ring, by ring⟩

/-- For sets of positive integers, the condition of formal-conjectures says that there is no
triple. -/
theorem noUnitFractionTriple_iff_freeAll {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) :
    NoUnitFractionTriple A ↔ FreeAll A := by
  constructor
  · intro h a ha b hb c hc ht
    obtain ⟨-, hab, hbc⟩ := ht.lt_lt
    exact h a ha b hb c hc hab.ne (hab.trans hbc).ne hbc.ne ht.eq
  · intro h a ha b hb c hc _ _ hbc heq
    rcases lt_or_gt_of_ne hbc with hlt | hgt
    · exact h a ha b hb c hc (trip_of_eq (hpos a ha) (hpos b hb) (hpos c hc) hlt heq)
    · exact h a ha c hc b hb
        (trip_of_eq (hpos a ha) (hpos c hc) (hpos b hb) hgt (by rw [heq, add_comm]))

/- ## Largest subset with a property -/

open Classical in
/-- The largest cardinality of a subset of `V` with the property `P`. -/
noncomputable def mf (P : Finset ℕ → Prop) (V : Finset ℕ) : ℕ :=
  (V.powerset.filter P).sup Finset.card

theorem le_mf {P : Finset ℕ → Prop} {A V : Finset ℕ} (hA : A ⊆ V) (hP : P A) :
    A.card ≤ mf P V := by
  classical
  unfold mf
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hP⟩)

theorem mf_le {P : Finset ℕ → Prop} {V : Finset ℕ} {n : ℕ}
    (h : ∀ A ⊆ V, P A → A.card ≤ n) : mf P V ≤ n := by
  classical
  unfold mf
  refine Finset.sup_le fun A hA => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  exact h A hA.1 hA.2

theorem mf_le_card (P : Finset ℕ → Prop) (V : Finset ℕ) : mf P V ≤ V.card :=
  mf_le fun _ hA _ => Finset.card_le_card hA

theorem exists_mf {P : Finset ℕ → Prop} (h0 : P ∅) (V : Finset ℕ) :
    ∃ A ⊆ V, P A ∧ A.card = mf P V := by
  classical
  have hne : (V.powerset.filter P).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset V, h0⟩⟩
  obtain ⟨A, hA, hAeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  refine ⟨A, hA.1, hA.2, ?_⟩
  unfold mf
  exact hAeq.symm

theorem mf_mono {P : Finset ℕ → Prop} {V W : Finset ℕ} (h : V ⊆ W) : mf P V ≤ mf P W :=
  mf_le fun _ hA hP => le_mf (hA.trans h) hP

theorem mf_mono_prop {P Q : Finset ℕ → Prop} (hPQ : ∀ A, P A → Q A) (V : Finset ℕ) :
    mf P V ≤ mf Q V :=
  mf_le fun A hA hP => le_mf hA (hPQ A hP)

theorem mf_eq_of_isGreatest {P : Finset ℕ → Prop} (h0 : P ∅) {V : Finset ℕ} {m : ℕ}
    (h : IsGreatest {k | ∃ A ⊆ V, P A ∧ A.card = k} m) : m = mf P V := by
  apply le_antisymm
  · obtain ⟨A, hA, hP, rfl⟩ := h.1
    exact le_mf hA hP
  · obtain ⟨A, hA, hP, hcard⟩ := exists_mf h0 V
    exact h.2 ⟨A, hA, hP, hcard⟩

/-- The extremal function of the problem is `mf FreeAll` on `{1, …, N}`. -/
theorem f_eq_mf (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) (N : ℕ) :
    f N = mf FreeAll (Finset.Icc 1 N) := by
  apply mf_eq_of_isGreatest freeAll_empty
  have hS : {k | ∃ A ⊆ Finset.Icc 1 N, FreeAll A ∧ A.card = k} =
      {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k} := by
    ext k
    constructor
    · rintro ⟨A, hA, hP, rfl⟩
      exact ⟨A, hA, (noUnitFractionTriple_iff_freeAll
        (fun a ha => (Finset.mem_Icc.mp (hA ha)).1)).mpr hP, rfl⟩
    · rintro ⟨A, hA, hP, rfl⟩
      exact ⟨A, hA, (noUnitFractionTriple_iff_freeAll
        (fun a ha => (Finset.mem_Icc.mp (hA ha)).1)).mp hP, rfl⟩
  rw [hS]
  exact hf N

/-- Fewer forbidden triples allow larger sets. -/
theorem mf_freeAll_le_mf_freeLt (K : ℕ) (V : Finset ℕ) : mf FreeAll V ≤ mf (FreeLt K) V :=
  mf_mono_prop (fun _ h => h.freeLt K) V

end S302

namespace S302

open Finset

/-
# Bonferroni's inequalities with weights and an abstract form of Brun's pure sieve
-/

section Bonferroni

variable {ι : Type*} [DecidableEq ι]

/-- The `k`-th elementary symmetric sum of the numbers `x i`, `i ∈ s`. -/
noncomputable def esum (s : Finset ι) (x : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ T ∈ s.powersetCard k, ∏ i ∈ T, x i

/-- The alternating sum of the first `n` elementary symmetric sums. -/
noncomputable def altsum (s : Finset ι) (x : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * esum s x k

omit [DecidableEq ι] in
theorem esum_zero (s : Finset ι) (x : ι → ℝ) : esum s x 0 = 1 := by
  simp [esum]

omit [DecidableEq ι] in
theorem esum_empty_succ (x : ι → ℝ) (k : ℕ) : esum (∅ : Finset ι) x (k + 1) = 0 := by
  have h : (∅ : Finset ι).powersetCard (k + 1) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  rw [esum, h, Finset.sum_empty]

omit [DecidableEq ι] in
theorem esum_nonneg {s : Finset ι} {x : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ x i) (k : ℕ) :
    0 ≤ esum s x k := by
  unfold esum
  exact Finset.sum_nonneg fun T hT =>
    Finset.prod_nonneg fun i hi => h0 i ((Finset.mem_powersetCard.mp hT).1 hi)

theorem esum_insert_succ {s : Finset ι} {a : ι} (ha : a ∉ s) (x : ι → ℝ) (k : ℕ) :
    esum (insert a s) x (k + 1) = esum s x (k + 1) + x a * esum s x k := by
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro T hT hT'
    obtain ⟨T₀, -, rfl⟩ := Finset.mem_image.mp hT'
    exact ha ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self a T₀))
  have hinj : ∀ T₁ ∈ s.powersetCard k, ∀ T₂ ∈ s.powersetCard k,
      insert a T₁ = insert a T₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ h
    have h1 : a ∉ T₁ := fun h' => ha ((Finset.mem_powersetCard.mp hT₁).1 h')
    have h2 : a ∉ T₂ := fun h' => ha ((Finset.mem_powersetCard.mp hT₂).1 h')
    have h3 := congrArg (fun T => T.erase a) h
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h3
  unfold esum
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
  rw [Finset.prod_insert haT]

omit [DecidableEq ι] in
theorem altsum_zero (s : Finset ι) (x : ι → ℝ) : altsum s x 0 = 0 := by
  simp [altsum]

theorem altsum_insert_succ {s : Finset ι} {a : ι} (ha : a ∉ s) (x : ι → ℝ) (n : ℕ) :
    altsum (insert a s) x (n + 1) = altsum s x (n + 1) - x a * altsum s x n := by
  unfold altsum
  rw [Finset.sum_range_succ' (fun k => (-1 : ℝ) ^ k * esum (insert a s) x k) n,
    Finset.sum_range_succ' (fun k => (-1 : ℝ) ^ k * esum s x k) n]
  simp only [esum_zero, pow_zero, mul_one]
  have hterm : ∀ k ∈ range n, (-1 : ℝ) ^ (k + 1) * esum (insert a s) x (k + 1)
      = (-1 : ℝ) ^ (k + 1) * esum s x (k + 1) - x a * ((-1 : ℝ) ^ k * esum s x k) := by
    intro k _
    rw [esum_insert_succ ha, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Bonferroni's inequalities with weights, in a form without a case distinction on the parity
of `n`: the truncation error has the sign `(-1) ^ (n + 1)` and is at most the first omitted
term. -/
theorem bonferroni (s : Finset ι) (x : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ x i) → (∀ i ∈ s, x i ≤ 1) → ∀ n : ℕ,
      0 ≤ (-1 : ℝ) ^ (n + 1) * (altsum s x n - ∏ i ∈ s, (1 - x i)) ∧
        (-1 : ℝ) ^ (n + 1) * (altsum s x n - ∏ i ∈ s, (1 - x i)) ≤ esum s x n := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ n
    cases n with
    | zero => norm_num [altsum_zero, esum_zero]
    | succ n =>
      have hA : altsum (∅ : Finset ι) x (n + 1) = 1 := by
        unfold altsum
        rw [Finset.sum_range_succ']
        simp [esum_zero, esum_empty_succ]
      rw [hA, esum_empty_succ]
      simp
  | insert a s ha ih =>
    intro h0 h1 n
    have h0' : ∀ i ∈ s, 0 ≤ x i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, x i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hxa0 : 0 ≤ x a := h0 a (Finset.mem_insert_self a s)
    have hxa1 : x a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - x i) :=
      Finset.prod_nonneg fun i hi => by linarith [h1' i hi]
    have hP1 : ∏ i ∈ s, (1 - x i) ≤ 1 :=
      Finset.prod_le_one (fun i hi => by linarith [h1' i hi])
        (fun i hi => by linarith [h0' i hi])
    rw [Finset.prod_insert ha]
    cases n with
    | zero =>
      have hQ0 : 0 ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) := mul_nonneg (by linarith) hP0
      have hQ1 : (1 - x a) * ∏ i ∈ s, (1 - x i) ≤ 1 := by
        calc (1 - x a) * ∏ i ∈ s, (1 - x i) ≤ 1 * 1 :=
              mul_le_mul (by linarith) hP1 hP0 (by norm_num)
          _ = 1 := by norm_num
      simp only [altsum_zero, esum_zero, zero_add, pow_one]
      constructor <;> linarith
    | succ n =>
      obtain ⟨-, ih2⟩ := ih h0' h1' (n + 1)
      obtain ⟨ih1', -⟩ := ih h0' h1' (n + 1)
      obtain ⟨ih3, ih4⟩ := ih h0' h1' n
      rw [altsum_insert_succ ha, esum_insert_succ ha]
      have key : (-1 : ℝ) ^ (n + 1 + 1) *
          (altsum s x (n + 1) - x a * altsum s x n - (1 - x a) * ∏ i ∈ s, (1 - x i))
          = (-1 : ℝ) ^ (n + 1 + 1) * (altsum s x (n + 1) - ∏ i ∈ s, (1 - x i))
            + x a * ((-1 : ℝ) ^ (n + 1) * (altsum s x n - ∏ i ∈ s, (1 - x i))) := by
        ring
      rw [key]
      have m1 := mul_nonneg hxa0 ih3
      have m2 := mul_le_mul_of_nonneg_left ih4 hxa0
      constructor <;> linarith

theorem prod_le_altsum_of_odd {s : Finset ι} {x : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) {n : ℕ} (hn : Odd n) :
    ∏ i ∈ s, (1 - x i) ≤ altsum s x n := by
  have h := (bonferroni s x h0 h1 n).1
  rw [Even.neg_one_pow hn.add_one, one_mul] at h
  linarith

theorem altsum_le_of_odd {s : Finset ι} {x : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) {n : ℕ} (hn : Odd n) :
    altsum s x n ≤ ∏ i ∈ s, (1 - x i) + esum s x n := by
  have h := (bonferroni s x h0 h1 n).2
  rw [Even.neg_one_pow hn.add_one, one_mul] at h
  linarith

private theorem bern (L y : ℝ) (hL : 0 ≤ L) (hy : 0 ≤ y) (n : ℕ) :
    L ^ (n + 1) + ((n : ℝ) + 1) * y * L ^ n ≤ (y + L) ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.cast_zero, mul_one, one_mul]
    linarith
  | succ n ih =>
    have hyL : 0 ≤ y + L := add_nonneg hy hL
    have h1 := mul_le_mul_of_nonneg_right ih hyL
    have h2 : 0 ≤ ((n : ℝ) + 1) * y * y * L ^ n := by positivity
    have e1 : (L ^ (n + 1) + ((n : ℝ) + 1) * y * L ^ n) * (y + L)
        = L ^ (n + 1 + 1) + (((n : ℝ) + 1) + 1) * y * L ^ (n + 1)
          + ((n : ℝ) + 1) * y * y * L ^ n := by ring
    have e2 : (y + L) ^ (n + 1) * (y + L) = (y + L) ^ (n + 1 + 1) := by ring
    rw [e1, e2] at h1
    push_cast
    linarith

/-- An elementary symmetric sum of nonnegative numbers is at most `Λ ^ n / n !`, where `Λ` is
their sum. -/
theorem esum_le_pow_div_factorial (s : Finset ι) (y : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ y i) → ∀ n : ℕ, esum s y n ≤ (∑ i ∈ s, y i) ^ n / (n.factorial : ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ n
    cases n with
    | zero => simp [esum_zero]
    | succ n =>
      rw [esum_empty_succ, Finset.sum_empty]
      positivity
  | insert a s ha ih =>
    intro h0 n
    have h0' : ∀ i ∈ s, 0 ≤ y i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hya : 0 ≤ y a := h0 a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha]
    cases n with
    | zero => simp [esum_zero]
    | succ n =>
      rw [esum_insert_succ ha]
      have e1 := ih h0' (n + 1)
      have e2 := ih h0' n
      have hL0 : 0 ≤ ∑ i ∈ s, y i := Finset.sum_nonneg h0'
      have hb := bern (∑ i ∈ s, y i) (y a) hL0 hya n
      have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
      have hf : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have m := mul_le_mul_of_nonneg_left e2 hya
      have step : (∑ i ∈ s, y i) ^ (n + 1) / ((n + 1).factorial : ℝ)
          + y a * ((∑ i ∈ s, y i) ^ n / (n.factorial : ℝ))
          = ((∑ i ∈ s, y i) ^ (n + 1) + ((n : ℝ) + 1) * y a * (∑ i ∈ s, y i) ^ n)
            / ((n + 1).factorial : ℝ) := by
        rw [hf]
        field_simp
      calc esum s y (n + 1) + y a * esum s y n
          ≤ (∑ i ∈ s, y i) ^ (n + 1) / ((n + 1).factorial : ℝ)
            + y a * ((∑ i ∈ s, y i) ^ n / (n.factorial : ℝ)) := by linarith
        _ = ((∑ i ∈ s, y i) ^ (n + 1) + ((n : ℝ) + 1) * y a * (∑ i ∈ s, y i) ^ n)
            / ((n + 1).factorial : ℝ) := step
        _ ≤ (y a + ∑ i ∈ s, y i) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          apply div_le_div_of_nonneg_right hb
          positivity

/-- `Λ ^ n / n !` is at most `exp (-n)` as soon as `n ≥ e² Λ`. -/
theorem pow_div_factorial_le_exp_neg {L : ℝ} (hL : 0 ≤ L) {n : ℕ}
    (h : Real.exp 2 * L ≤ n) : L ^ n / (n.factorial : ℝ) ≤ Real.exp (-(n : ℝ)) := by
  have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have he2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  -- `n ^ n / n ! ≤ exp n`
  have h1 : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  -- `L ≤ n / e²`
  have h2 : L ≤ (n : ℝ) * Real.exp (-2) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ he2]
    linarith
  have h3 : L ^ n ≤ ((n : ℝ) * Real.exp (-2)) ^ n := pow_le_pow_left₀ hL h2 n
  have h4 : ((n : ℝ) * Real.exp (-2)) ^ n = (n : ℝ) ^ n * Real.exp (-(2 * (n : ℝ))) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  calc L ^ n / (n.factorial : ℝ)
      ≤ ((n : ℝ) ^ n * Real.exp (-(2 * (n : ℝ)))) / (n.factorial : ℝ) := by
        rw [← h4]
        exact div_le_div_of_nonneg_right h3 hfpos.le
    _ = ((n : ℝ) ^ n / (n.factorial : ℝ)) * Real.exp (-(2 * (n : ℝ))) := by ring
    _ ≤ Real.exp n * Real.exp (-(2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring

end Bonferroni

end S302

namespace S302

open Finset

/-
# Brun's pure sieve in an abstract form

`Ω` is a finite "box", `D p ω` says that the prime `p` divides the value at `ω`. If the number
of `ω` with `D p ω` for all `p ∈ T` is `V * ∏ p ∈ T, ν p` up to an error `R`, for all sets `T`
of fewer than `n` primes, then the sum of the weights `(1 - w) ^ #{p ∈ Ps : D p ω}` is at most
`V * (∏ p ∈ Ps, (1 - w ν p) + e_n(w ν))` plus `R` times the number of sets `T`.
-/

theorem abstract_sieve {α : Type*} (Ω : Finset α) (Ps : Finset ℕ) (D : ℕ → α → Prop)
    [∀ p, DecidablePred (D p)]
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ν : ℕ → ℝ)
    (hν0 : ∀ p ∈ Ps, 0 ≤ ν p) (hν1 : ∀ p ∈ Ps, ν p ≤ 1)
    (V R : ℝ) (hV : 0 ≤ V) (n : ℕ) (hn : Odd n)
    (hcount : ∀ T ⊆ Ps, T.card < n →
      |((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p| ≤ R) :
    ∑ ω ∈ Ω, (1 - w) ^ (Ps.filter (fun p => D p ω)).card ≤
      V * (∏ p ∈ Ps, (1 - w * ν p) + esum Ps (fun p => w * ν p) n)
        + R * ∑ k ∈ range n, ((Ps.powersetCard k).card : ℝ) := by
  classical
  -- pointwise Bonferroni
  have hpt : ∀ ω ∈ Ω, (1 - w) ^ (Ps.filter (fun p => D p ω)).card
      ≤ altsum Ps (fun p => if D p ω then w else 0) n := by
    intro ω _
    have e : (1 - w) ^ (Ps.filter (fun p => D p ω)).card
        = ∏ p ∈ Ps, (1 - (if D p ω then w else 0)) := by
      have h1 : ∀ p ∈ Ps, (1 - (if D p ω then w else 0) : ℝ)
          = if D p ω then (1 - w) else 1 := by
        intro p _
        by_cases h : D p ω <;> simp [h]
      rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
        mul_one]
    rw [e]
    refine prod_le_altsum_of_odd (fun p _ => ?_) (fun p _ => ?_) hn
    · by_cases h : D p ω <;> simp [h, hw0]
    · by_cases h : D p ω <;> simp [h, hw1]
  -- the elementary symmetric sums of the indicator weights
  have hes : ∀ ω, ∀ k, esum Ps (fun p => if D p ω then w else 0) k
      = ∑ T ∈ Ps.powersetCard k, if (∀ p ∈ T, D p ω) then w ^ k else 0 := by
    intro ω k
    unfold esum
    refine Finset.sum_congr rfl fun T hT => ?_
    show (∏ p ∈ T, if D p ω then w else 0) = _
    rw [Finset.prod_ite_zero, Finset.prod_const, (Finset.mem_powersetCard.mp hT).2]
  -- summing over the box
  have hk : ∀ k, ∑ ω ∈ Ω, (-1 : ℝ) ^ k * esum Ps (fun p => if D p ω then w else 0) k
      = ∑ T ∈ Ps.powersetCard k,
          (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) := by
    intro k
    calc ∑ ω ∈ Ω, (-1 : ℝ) ^ k * esum Ps (fun p => if D p ω then w else 0) k
        = (-1 : ℝ) ^ k * ∑ ω ∈ Ω, ∑ T ∈ Ps.powersetCard k,
            (if (∀ p ∈ T, D p ω) then w ^ k else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by rw [hes]
      _ = (-1 : ℝ) ^ k * ∑ T ∈ Ps.powersetCard k, ∑ ω ∈ Ω,
            (if (∀ p ∈ T, D p ω) then w ^ k else 0) := by
          rw [Finset.sum_comm]
      _ = (-1 : ℝ) ^ k * ∑ T ∈ Ps.powersetCard k,
            w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ T ∈ Ps.powersetCard k,
            (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ => by ring
  have hsum : ∑ ω ∈ Ω, altsum Ps (fun p => if D p ω then w else 0) n
      = ∑ k ∈ range n, ∑ T ∈ Ps.powersetCard k,
          (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) := by
    unfold altsum
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hk k
  -- the main term
  have hV' : V * altsum Ps (fun p => w * ν p) n
      = ∑ k ∈ range n, ∑ T ∈ Ps.powersetCard k,
          (-1 : ℝ) ^ k * w ^ k * (V * ∏ p ∈ T, ν p) := by
    unfold altsum esum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hT).2]
    ring
  -- comparison term by term
  have hterm : ∀ k ∈ range n, ∀ T ∈ Ps.powersetCard k,
      (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ)
        ≤ (-1 : ℝ) ^ k * w ^ k * (V * ∏ p ∈ T, ν p) + R := by
    intro k hk' T hT
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hc := hcount T hTsub (by rw [hTcard]; exact Finset.mem_range.mp hk')
    have habs : |(-1 : ℝ) ^ k * w ^ k| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg hw0 k)]
      exact pow_le_one₀ hw0 hw1
    have h1 : (-1 : ℝ) ^ k * w ^ k *
        (((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p) ≤ R := by
      calc (-1 : ℝ) ^ k * w ^ k *
            (((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p)
          ≤ |(-1 : ℝ) ^ k * w ^ k *
            (((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p)| :=
            le_abs_self _
        _ = |(-1 : ℝ) ^ k * w ^ k| *
            |((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p| :=
            abs_mul _ _
        _ ≤ 1 * R := mul_le_mul habs hc (abs_nonneg _) zero_le_one
        _ = R := one_mul R
    have h2 : (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ)
        = (-1 : ℝ) ^ k * w ^ k *
            (((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p)
          + (-1 : ℝ) ^ k * w ^ k * (V * ∏ p ∈ T, ν p) := by ring
    rw [h2]
    linarith
  have hb : altsum Ps (fun p => w * ν p) n
      ≤ ∏ p ∈ Ps, (1 - w * ν p) + esum Ps (fun p => w * ν p) n :=
    altsum_le_of_odd (s := Ps) (x := fun p => w * ν p)
      (fun p hp => mul_nonneg hw0 (hν0 p hp))
      (fun p hp => by
        calc w * ν p ≤ 1 * 1 := mul_le_mul hw1 (hν1 p hp) (hν0 p hp) zero_le_one
          _ = 1 := one_mul 1) hn
  calc ∑ ω ∈ Ω, (1 - w) ^ (Ps.filter (fun p => D p ω)).card
      ≤ ∑ ω ∈ Ω, altsum Ps (fun p => if D p ω then w else 0) n := Finset.sum_le_sum hpt
    _ = ∑ k ∈ range n, ∑ T ∈ Ps.powersetCard k,
          (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) := hsum
    _ ≤ ∑ k ∈ range n, ∑ T ∈ Ps.powersetCard k,
          ((-1 : ℝ) ^ k * w ^ k * (V * ∏ p ∈ T, ν p) + R) :=
        Finset.sum_le_sum fun k hk' => Finset.sum_le_sum fun T hT => hterm k hk' T hT
    _ = V * altsum Ps (fun p => w * ν p) n
          + R * ∑ k ∈ range n, ((Ps.powersetCard k).card : ℝ) := by
        rw [hV', Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ V * (∏ p ∈ Ps, (1 - w * ν p) + esum Ps (fun p => w * ν p) n)
          + R * ∑ k ∈ range n, ((Ps.powersetCard k).card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hb hV
        linarith

end S302

namespace S302

open Finset

/-
# Mertens' second theorem with a bounded error

`∑ p ≤ n, 1 / p = log log n + O(1)`, with the coefficient `1` of `log log n` on both sides.
The proof goes through Mertens' first theorem (from Legendre's formula for `n !` and Chebyshev's
bound `θ n ≤ n log 4`) and Abel summation against the weights `1 / log k`, done by induction.
-/

/- ## Abel summation against `1 / log k` -/

private theorem one_sub_div_le_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - a / b ≤ Real.log b - Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [inv_div, Real.log_div hb.ne' ha.ne'] at h
  exact h

private theorem log_cast_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast hn)

private theorem abel_upper_aux (a : ℕ → ℝ) (C : ℝ)
    (hS : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Icc 2 n, a k ≤ Real.log n + C) (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 2 n, a k / Real.log k - (∑ k ∈ Icc 2 n, a k) / Real.log n
      ≤ C * (1 / Real.log 2 - 1 / Real.log n) + Real.log (Real.log n)
        - Real.log (Real.log 2) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hL : 0 < Real.log (n : ℝ) := log_cast_pos hn
    have hL' : 0 < Real.log ((n + 1 : ℕ) : ℝ) := log_cast_pos (by omega)
    have hLL' : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    have hd : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hL hLL')
    have hSd := mul_le_mul_of_nonneg_right (hS n hn) hd
    have hcancel : Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) = 1 := mul_one_div_cancel hL.ne'
    have e1 : (Real.log (n : ℝ) + C) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        = (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ))
          + C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      calc (Real.log (n : ℝ) + C) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
          = Real.log (n : ℝ) * (1 / Real.log (n : ℝ))
            - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)
            + C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
        _ = _ := by rw [hcancel]
    have key := one_sub_div_le_log_sub hL hL'
    rw [Finset.sum_Icc_succ_top (a := 2) (b := n) (by omega),
      Finset.sum_Icc_succ_top (a := 2) (b := n) (by omega)]
    have e2 : ∑ k ∈ Icc 2 n, a k / Real.log k + a (n + 1) / Real.log ((n + 1 : ℕ) : ℝ)
          - (∑ k ∈ Icc 2 n, a k + a (n + 1)) / Real.log ((n + 1 : ℕ) : ℝ)
        = (∑ k ∈ Icc 2 n, a k / Real.log k - (∑ k ∈ Icc 2 n, a k) / Real.log (n : ℝ))
          + (∑ k ∈ Icc 2 n, a k)
            * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
    rw [e2]
    have e3 : C * (1 / Real.log 2 - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        = C * (1 / Real.log 2 - 1 / Real.log (n : ℝ))
          + C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
    rw [e3]
    rw [e1] at hSd
    linarith

private theorem abel_lower_aux (a : ℕ → ℝ) (C : ℝ)
    (hS : ∀ n : ℕ, 2 ≤ n → Real.log n - C ≤ ∑ k ∈ Icc 2 n, a k) (n : ℕ) (hn : 2 ≤ n) :
    -(C * (1 / Real.log 2 - 1 / Real.log n)) + Real.log (Real.log ((n + 1 : ℕ) : ℝ))
        - Real.log (Real.log 3)
      ≤ ∑ k ∈ Icc 2 n, a k / Real.log k - (∑ k ∈ Icc 2 n, a k) / Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hL : 0 < Real.log (n : ℝ) := log_cast_pos hn
    have hL' : 0 < Real.log ((n + 1 : ℕ) : ℝ) := log_cast_pos (by omega)
    have hL'' : 0 < Real.log ((n + 1 + 1 : ℕ) : ℝ) := log_cast_pos (by omega)
    have hLL' : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    have hd : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hL hLL')
    have hSd := mul_le_mul_of_nonneg_right (hS n hn) hd
    have hcancel : Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) = 1 := mul_one_div_cancel hL.ne'
    have e1 : (Real.log (n : ℝ) - C) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        = (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ))
          - C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      calc (Real.log (n : ℝ) - C) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
          = Real.log (n : ℝ) * (1 / Real.log (n : ℝ))
            - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)
            - C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
        _ = _ := by rw [hcancel]
    -- concavity of the logarithm: `log (n+2) - log (n+1) ≤ log (n+1) - log n`
    have hconc : Real.log ((n + 1 + 1 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)
        ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn2 : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by positivity
      have hmul : (n : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := by
        push_cast
        nlinarith
      have h1 := Real.log_le_log (mul_pos hn0 hn2) hmul
      rw [Real.log_mul hn0.ne' hn2.ne', Real.log_pow] at h1
      push_cast at h1 ⊢
      linarith
    -- `1 - L / L' ≥ log L'' - log L'`
    have key : Real.log (Real.log ((n + 1 + 1 : ℕ) : ℝ)) - Real.log (Real.log ((n + 1 : ℕ) : ℝ))
        ≤ 1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hL'' hL')
      rw [Real.log_div hL''.ne' hL'.ne'] at h1
      have h2 : Real.log ((n + 1 + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) - 1
          ≤ 1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
        have h3 := div_le_div_of_nonneg_right hconc hL'.le
        rw [sub_div, sub_div, div_self hL'.ne'] at h3
        linarith
      linarith
    rw [Finset.sum_Icc_succ_top (a := 2) (b := n) (by omega),
      Finset.sum_Icc_succ_top (a := 2) (b := n) (by omega)]
    have e2 : ∑ k ∈ Icc 2 n, a k / Real.log k + a (n + 1) / Real.log ((n + 1 : ℕ) : ℝ)
          - (∑ k ∈ Icc 2 n, a k + a (n + 1)) / Real.log ((n + 1 : ℕ) : ℝ)
        = (∑ k ∈ Icc 2 n, a k / Real.log k - (∑ k ∈ Icc 2 n, a k) / Real.log (n : ℝ))
          + (∑ k ∈ Icc 2 n, a k)
            * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
    rw [e2]
    have e3 : C * (1 / Real.log 2 - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        = C * (1 / Real.log 2 - 1 / Real.log (n : ℝ))
          + C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
    rw [e3]
    rw [e1] at hSd
    linarith

/-- Abel summation against `1 / log k`: an upper bound for the partial sums gives an upper bound
with the main term `log log n`. -/
theorem abel_log_upper (a : ℕ → ℝ) (C : ℝ)
    (hS : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Icc 2 n, a k ≤ Real.log n + C) (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 2 n, a k / Real.log k
      ≤ Real.log (Real.log n) + (1 + C / Real.log 2 - Real.log (Real.log 2)) := by
  have h := abel_upper_aux a C hS n hn
  have hL : 0 < Real.log (n : ℝ) := log_cast_pos hn
  have h1 : (∑ k ∈ Icc 2 n, a k) / Real.log n ≤ 1 + C / Real.log n := by
    have := div_le_div_of_nonneg_right (hS n hn) hL.le
    rwa [add_div, div_self hL.ne'] at this
  have e : C * (1 / Real.log 2 - 1 / Real.log n) = C / Real.log 2 - C / Real.log n := by ring
  rw [e] at h
  linarith

/-- Abel summation against `1 / log k`: a lower bound for the partial sums gives a lower bound
with the main term `log log n`. -/
theorem abel_log_lower (a : ℕ → ℝ) (C : ℝ)
    (hS : ∀ n : ℕ, 2 ≤ n → Real.log n - C ≤ ∑ k ∈ Icc 2 n, a k) (n : ℕ) (hn : 2 ≤ n) :
    Real.log (Real.log n) + (1 - C / Real.log 2 - Real.log (Real.log 3))
      ≤ ∑ k ∈ Icc 2 n, a k / Real.log k := by
  have h := abel_lower_aux a C hS n hn
  have hL : 0 < Real.log (n : ℝ) := log_cast_pos hn
  have h1 : 1 - C / Real.log n ≤ (∑ k ∈ Icc 2 n, a k) / Real.log n := by
    have := div_le_div_of_nonneg_right (hS n hn) hL.le
    rwa [sub_div, div_self hL.ne'] at this
  have hmono : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log ((n + 1 : ℕ) : ℝ)) :=
    Real.log_le_log hL (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
  have e : C * (1 / Real.log 2 - 1 / Real.log n) = C / Real.log 2 - C / Real.log n := by ring
  rw [e] at h
  linarith

/- ## Mertens' first theorem -/

private theorem log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ)
      = ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨(hpp.dvd_factorial).mp hdvd, hpp⟩
  · intro p _
    simp

private theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p n))]
  by_cases h : p ≤ n
  · have h1 : 1 ∈ Finset.Ico 1 (Nat.log p n).succ := by
      rw [Finset.mem_Ico]
      exact ⟨le_rfl, Nat.succ_lt_succ (Nat.log_pos hp.one_lt h)⟩
    calc n / p = n / p ^ 1 := by rw [pow_one]
      _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n).succ, n / p ^ i :=
          Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
  · rw [Nat.div_eq_of_lt (not_le.mp h)]
    exact Nat.zero_le _

/-- Mertens' first theorem, upper bound: `∑ p ≤ n, log p / p ≤ log n + log 4`. -/
theorem mertens_one_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p
      ≤ Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    refine mul_le_mul_of_nonneg_right ?_ hlog
    have h2 : ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := by
      exact_mod_cast div_le_factorization_factorial hpp n
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have h3 : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n p).symm
    have h4 : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt n hpp.pos
    have h5 : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hp0]
      have e : (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + p := by ring
      rw [e]
      linarith
    linarith
  have h5 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast n.factorial_pos) hle
      _ = n * Real.log n := Real.log_pow n n
  have h6 : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have h7 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p
      = n * ∑ p ∈ Nat.primesLE n, Real.log p / p - ∑ p ∈ Nat.primesLE n, Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have h8 : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p
      ≤ n * (Real.log n + Real.log 4) := by
    rw [h7] at h1
    linarith
  exact le_of_mul_le_mul_left h8 hn0

/-- Mertens' first theorem, lower bound: `log n - 1 ≤ ∑ p ≤ n, log p / (p - 1)`. -/
theorem mertens_one_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - 1 ≤ ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log (n.factorial : ℝ)
      ≤ ∑ p ∈ Nat.primesLE n, ((n : ℝ) / ((p : ℝ) - 1)) * Real.log p := by
    rw [log_factorial_eq]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    refine mul_le_mul_of_nonneg_right ?_ hlog
    have h2 : n.factorial.factorization p ≤ n / (p - 1) :=
      Nat.factorization_factorial_le_div_pred hpp n
    calc (n.factorial.factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (n : ℝ) / ((p : ℝ) - 1) := by rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  have h2 : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    have hl := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have hp : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith [Real.log_natCast_nonneg n]
  have h3 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / ((p : ℝ) - 1)) * Real.log p
      = n * ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have h4 : (n : ℝ) * (Real.log n - 1)
      ≤ n * ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) := by
    rw [h3] at h1
    linarith
  exact le_of_mul_le_mul_left h4 hn0

/- ## Mertens' second theorem -/

private theorem sum_Icc_prime (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Icc 2 n, (if k.Prime then f k else 0) = ∑ p ∈ Nat.primesLE n, f p := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨⟨h3.two_le, h2⟩, h3⟩

private theorem tele (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 2 n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (a := 2) (b := n) (by omega), ih]
    push_cast
    ring

/-- `∑ p ≤ n, (1 / (p - 1) - 1 / p) ≤ 1`. -/
theorem sum_primesLE_inv_pred_sub_inv_le_one (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 := by
  rw [← sum_Icc_prime n (fun k => (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ))]
  calc ∑ k ∈ Icc 2 n, (if k.Prime then (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) else 0)
      ≤ ∑ k ∈ Icc 2 n, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hnn : 0 ≤ (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
        by_cases hp : k.Prime
        · simp only [hp, ↓reduceIte, le_refl]
        · simp only [hp, ↓reduceIte]
          exact hnn
    _ = 1 - 1 / (n : ℝ) := tele n hn
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
        linarith

/-- Mertens' second theorem, upper bound. -/
theorem mertens_upper : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p ≤ Real.log (Real.log n) + C := by
  refine ⟨1 + Real.log 4 / Real.log 2 - Real.log (Real.log 2), fun n hn => ?_⟩
  have hS : ∀ m : ℕ, 2 ≤ m →
      ∑ k ∈ Icc 2 m, (if k.Prime then Real.log k / k else 0) ≤ Real.log m + Real.log 4 := by
    intro m hm
    rw [sum_Icc_prime m (fun k => Real.log k / k)]
    exact mertens_one_upper m (by omega)
  have h := abel_log_upper (fun k => if k.Prime then Real.log k / k else 0) (Real.log 4) hS n hn
  have e : ∑ k ∈ Icc 2 n, (if k.Prime then Real.log k / k else 0) / Real.log k
      = ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p := by
    rw [← sum_Icc_prime n (fun k => (1 : ℝ) / k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : k.Prime
    · have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [hp, ↓reduceIte]
      rw [div_right_comm, div_self hlk]
    · simp only [hp, ↓reduceIte, zero_div]
  rw [← e]
  exact h

/-- Mertens' second theorem, lower bound. -/
theorem mertens_lower : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    Real.log (Real.log n) - C ≤ ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p := by
  refine ⟨1 / Real.log 2 + Real.log (Real.log 3), fun n hn => ?_⟩
  have hS : ∀ m : ℕ, 2 ≤ m → Real.log m - 1
      ≤ ∑ k ∈ Icc 2 m, (if k.Prime then Real.log k / ((k : ℝ) - 1) else 0) := by
    intro m hm
    rw [sum_Icc_prime m (fun k => Real.log k / ((k : ℝ) - 1))]
    exact mertens_one_lower m (by omega)
  have h := abel_log_lower (fun k => if k.Prime then Real.log k / ((k : ℝ) - 1) else 0) 1 hS n hn
  have e : ∑ k ∈ Icc 2 n, (if k.Prime then Real.log k / ((k : ℝ) - 1) else 0) / Real.log k
      = ∑ p ∈ Nat.primesLE n, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [← sum_Icc_prime n (fun k => (1 : ℝ) / ((k : ℝ) - 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : k.Prime
    · have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [hp, ↓reduceIte]
      rw [div_right_comm, div_self hlk]
    · simp only [hp, ↓reduceIte, zero_div]
  rw [e] at h
  -- `∑ 1 / (p - 1) ≤ ∑ 1 / p + 1`
  have hdiff : ∑ p ∈ Nat.primesLE n, (1 : ℝ) / ((p : ℝ) - 1)
      ≤ ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p + 1 := by
    have h1 := sum_primesLE_inv_pred_sub_inv_le_one n hn
    rw [Finset.sum_sub_distrib] at h1
    linarith
  linarith

end S302

namespace S302

open Finset

/-
# Prime factors below a bound, an exponential moment, and "good" integers

`OmegaLe X n` counts the prime factors `p ≤ X` of `n` with multiplicity. The moment bound
`∑ n ≤ N, t ^ OmegaLe X n ≤ N ∏ p ≤ X, (1 + (t - 1) / (p - t))` holds for every `N` without an
error term; with Mertens' theorem it shows that integers with too many small prime factors are
rare, uniformly in `N`.
-/

/-- The number of prime factors of `n` in the set `Q`, counted with multiplicity. -/
def OmegaIn (Q : Finset ℕ) (n : ℕ) : ℕ := ∑ q ∈ Q, n.factorization q

/-- The number of prime factors `p ≤ X` of `n`, counted with multiplicity. -/
def OmegaLe (X n : ℕ) : ℕ := OmegaIn (Nat.primesLE X) n

/-- The number of distinct primes `p ≤ Z` dividing `n`. -/
def omegaLe (Z n : ℕ) : ℕ := ((Nat.primesLE Z).filter (fun p => p ∣ n)).card

theorem OmegaIn_mul (Q : Finset ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    OmegaIn Q (m * n) = OmegaIn Q m + OmegaIn Q n := by
  unfold OmegaIn
  rw [Nat.factorization_mul hm hn, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => Finsupp.add_apply _ _ q

theorem OmegaLe_mul (X : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    OmegaLe X (m * n) = OmegaLe X m + OmegaLe X n :=
  OmegaIn_mul _ hm hn

theorem OmegaLe_mono {X Y : ℕ} (h : X ≤ Y) (n : ℕ) : OmegaLe X n ≤ OmegaLe Y n := by
  unfold OmegaLe OmegaIn
  exact Finset.sum_le_sum_of_subset (Nat.primesLE_mono h)

theorem omegaLe_le_OmegaLe (Z : ℕ) {n : ℕ} (hn : n ≠ 0) : omegaLe Z n ≤ OmegaLe Z n := by
  unfold omegaLe OmegaLe OmegaIn
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun p hp => ?_
  by_cases h : p ∣ n
  · simp only [h, ↓reduceIte]
    exact (Nat.prime_of_mem_primesLE hp).factorization_pos_of_dvd hn h
  · simp only [h, ↓reduceIte]
    exact Nat.zero_le _

theorem omegaLe_mono {Z X : ℕ} (h : Z ≤ X) (n : ℕ) : omegaLe Z n ≤ omegaLe X n := by
  unfold omegaLe
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Nat.primesLE_mono h))

/- ## The exponential moment -/

private theorem sum_filter_dvd (p : ℕ) (hp : 0 < p) (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), f n = ∑ m ∈ Icc 1 (N / p), f (p * m) := by
  have himg : (Icc 1 N).filter (fun n => p ∣ n) = (Icc 1 (N / p)).image (fun m => p * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, m, rfl⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
      · exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact h2)
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hp h1, ?_⟩, dvd_mul_right p m⟩
      calc p * m ≤ p * (N / p) := Nat.mul_le_mul_left p h2
        _ ≤ N := Nat.mul_div_le N p
  rw [himg, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left hp hab

private theorem fact_mul_self {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (p * m).factorization p = m.factorization p + 1 := by
  rw [Nat.factorization_mul hp.ne_zero hm, Finsupp.add_apply, hp.factorization_self, add_comm]

private theorem fact_mul_other {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hm : m ≠ 0) : (p * m).factorization q = m.factorization q := by
  rw [Nat.factorization_mul hp.ne_zero hm, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)), zero_add]

private theorem OmegaIn_insert {Q : Finset ℕ} {p : ℕ} (hpQ : p ∉ Q) (n : ℕ) :
    OmegaIn (insert p Q) n = n.factorization p + OmegaIn Q n := by
  unfold OmegaIn
  rw [Finset.sum_insert hpQ]

private theorem OmegaIn_mul_prime {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {p : ℕ}
    (hp : p.Prime) (hpQ : p ∉ Q) {m : ℕ} (hm : m ≠ 0) :
    OmegaIn Q (p * m) = OmegaIn Q m := by
  unfold OmegaIn
  refine Finset.sum_congr rfl fun q hq => ?_
  exact fact_mul_other hp (hQ q hq) (fun h => hpQ (h ▸ hq)) hm

/-- Splitting the integers `n ≤ N` according to whether `p` divides `n`. -/
private theorem moment_rec (t : ℝ) {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {p : ℕ}
    (hp : p.Prime) (hpQ : p ∉ Q) (N : ℕ) :
    ∑ n ∈ Icc 1 N, t ^ OmegaIn (insert p Q) n + ∑ n ∈ Icc 1 (N / p), t ^ OmegaIn Q n
      = ∑ n ∈ Icc 1 N, t ^ OmegaIn Q n
        + t * ∑ n ∈ Icc 1 (N / p), t ^ OmegaIn (insert p Q) n := by
  have s1 := Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun n => p ∣ n)
    (fun n => t ^ OmegaIn (insert p Q) n)
  have s2 := Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun n => p ∣ n)
    (fun n => t ^ OmegaIn Q n)
  have hA : ∑ n ∈ (Icc 1 N).filter (fun n => ¬ p ∣ n), t ^ OmegaIn (insert p Q) n
      = ∑ n ∈ (Icc 1 N).filter (fun n => ¬ p ∣ n), t ^ OmegaIn Q n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [OmegaIn_insert hpQ,
      Nat.factorization_eq_zero_of_not_dvd (Finset.mem_filter.mp hn).2, zero_add]
  have hB : ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), t ^ OmegaIn (insert p Q) n
      = t * ∑ m ∈ Icc 1 (N / p), t ^ OmegaIn (insert p Q) m := by
    rw [sum_filter_dvd p hp.pos N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    rw [OmegaIn_insert hpQ, OmegaIn_insert hpQ, fact_mul_self hp hm0,
      OmegaIn_mul_prime hQ hp hpQ hm0, ← pow_succ']
    congr 1
    omega
  have hC : ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), t ^ OmegaIn Q n
      = ∑ m ∈ Icc 1 (N / p), t ^ OmegaIn Q m := by
    rw [sum_filter_dvd p hp.pos N]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    rw [OmegaIn_mul_prime hQ hp hpQ hm0]
  linarith [s1, s2, hA, hB, hC]

/-- The exponential moment of `OmegaIn Q`: no error term, every `N`. -/
theorem moment_bound (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t < 2) (Q : Finset ℕ) :
    (∀ q ∈ Q, q.Prime) → ∀ N : ℕ,
      ∑ n ∈ Icc 1 N, t ^ OmegaIn Q n ≤ N * ∏ q ∈ Q, (1 + (t - 1) / ((q : ℝ) - t)) := by
  induction Q using Finset.induction_on with
  | empty =>
    intro _ N
    simp [OmegaIn]
  | insert p Q hpQ ih =>
    intro hQ' N
    have hp : p.Prime := hQ' p (Finset.mem_insert_self p Q)
    have hQ : ∀ q ∈ Q, q.Prime := fun q hq => hQ' q (Finset.mem_insert_of_mem hq)
    have ihQ := ih hQ
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpt : (0 : ℝ) < (p : ℝ) - t := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have ha0 : 0 ≤ (t - 1) / ((p : ℝ) - t) := div_nonneg (by linarith) hpt.le
    have hap : (t - 1) / ((p : ℝ) - t) * ((p : ℝ) - t) = t - 1 := div_mul_cancel₀ _ hpt.ne'
    have hc0 : 0 ≤ ∏ q ∈ Q, (1 + (t - 1) / ((q : ℝ) - t)) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).two_le
      have : 0 ≤ (t - 1) / ((q : ℝ) - t) := div_nonneg (by linarith) (by linarith)
      linarith
    rw [Finset.prod_insert hpQ]
    generalize hc : ∏ q ∈ Q, (1 + (t - 1) / ((q : ℝ) - t)) = c at ihQ hc0 ⊢
    generalize ha : (t - 1) / ((p : ℝ) - t) = a at ha0 hap ⊢
    have ht0 : 0 ≤ t := by linarith
    have hΔ : ∀ N : ℕ, ∑ n ∈ Icc 1 N, t ^ OmegaIn (insert p Q) n
        ≤ ∑ n ∈ Icc 1 N, t ^ OmegaIn Q n + c * a * N := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N IH =>
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · have hlt : N / p < N := Nat.div_lt_self hN hp.one_lt
          have h1 := IH (N / p) hlt
          have h2 := ihQ (N / p)
          have hrec := moment_rec t hQ hp hpQ N
          have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
          have hk0 : (0 : ℝ) ≤ ((N / p : ℕ) : ℝ) := Nat.cast_nonneg _
          have e1 := mul_le_mul_of_nonneg_left h1 ht0
          have e2 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ t - 1)
          have hcap : 0 ≤ c * a * (p : ℝ) := by positivity
          have e3 := mul_le_mul_of_nonneg_left hdiv hcap
          have e4 : c * a * (p : ℝ) * ((N : ℝ) / p) = c * a * N := by
            field_simp
          have e5 : (t - 1) * (((N / p : ℕ) : ℝ) * c) + t * (c * a * ((N / p : ℕ) : ℝ))
              = c * a * (p : ℝ) * ((N / p : ℕ) : ℝ) := by
            linear_combination (-(((N / p : ℕ) : ℝ) * c)) * hap
          linarith
    have h3 := hΔ N
    have h4 := ihQ N
    have e6 : (N : ℝ) * ((1 + a) * c) = (N : ℝ) * c + c * a * N := by ring
    rw [e6]
    linarith

/-- With Mertens' theorem the product in `moment_bound` is `O((log X) ^ (t - 1))`. -/
theorem prod_moment_le (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t ≤ 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∏ p ∈ Nat.primesLE X, (1 + (t - 1) / ((p : ℝ) - t))
        ≤ C * Real.exp ((t - 1) * Real.log (Real.log X)) := by
  obtain ⟨C₀, hC₀⟩ := mertens_upper
  refine ⟨Real.exp ((t - 1) * (C₀ + 3)), Real.exp_pos _, fun X hX => ?_⟩
  have ht0 : 0 ≤ t - 1 := by linarith
  -- one factor
  have hfac : ∀ p ∈ Nat.primesLE X, (t - 1) / ((p : ℝ) - t)
      ≤ (t - 1) * (1 / (p : ℝ) + 3 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hpt : (0 : ℝ) < (p : ℝ) - t := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have h1 : 1 / ((p : ℝ) - t) ≤ 3 / ((p : ℝ) - 1) - 2 / (p : ℝ) := by
      rw [div_sub_div _ _ hp1.ne' hp0.ne', div_le_div_iff₀ hpt (mul_pos hp1 hp0)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (p : ℝ) - 2) (by linarith : (0 : ℝ) ≤ 3 - t)]
    have h2 : 3 / ((p : ℝ) - 1) - 2 / (p : ℝ)
        = 1 / (p : ℝ) + 3 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by ring
    calc (t - 1) / ((p : ℝ) - t) = (t - 1) * (1 / ((p : ℝ) - t)) := by ring
      _ ≤ (t - 1) * (3 / ((p : ℝ) - 1) - 2 / (p : ℝ)) := mul_le_mul_of_nonneg_left h1 ht0
      _ = _ := by rw [h2]
  have hsum : ∑ p ∈ Nat.primesLE X, (t - 1) / ((p : ℝ) - t)
      ≤ (t - 1) * (Real.log (Real.log X) + C₀ + 3) := by
    calc ∑ p ∈ Nat.primesLE X, (t - 1) / ((p : ℝ) - t)
        ≤ ∑ p ∈ Nat.primesLE X,
            (t - 1) * (1 / (p : ℝ) + 3 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) :=
          Finset.sum_le_sum hfac
      _ = (t - 1) * (∑ p ∈ Nat.primesLE X, 1 / (p : ℝ)
            + 3 * ∑ p ∈ Nat.primesLE X, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (t - 1) * (Real.log (Real.log X) + C₀ + 3) := by
          apply mul_le_mul_of_nonneg_left _ ht0
          have h1 := hC₀ X hX
          have h2 := sum_primesLE_inv_pred_sub_inv_le_one X hX
          linarith
  calc ∏ p ∈ Nat.primesLE X, (1 + (t - 1) / ((p : ℝ) - t))
      ≤ ∏ p ∈ Nat.primesLE X, Real.exp ((t - 1) / ((p : ℝ) - t)) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
          have : 0 ≤ (t - 1) / ((p : ℝ) - t) := div_nonneg ht0 (by linarith)
          linarith
        · linarith [Real.add_one_le_exp ((t - 1) / ((p : ℝ) - t))]
    _ = Real.exp (∑ p ∈ Nat.primesLE X, (t - 1) / ((p : ℝ) - t)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((t - 1) * (Real.log (Real.log X) + C₀ + 3)) := Real.exp_le_exp.mpr hsum
    _ = Real.exp ((t - 1) * (C₀ + 3)) * Real.exp ((t - 1) * Real.log (Real.log X)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/- ## Good integers -/

/-- `n` has at most `(101/100) m log 2` prime factors below `2 ^ 2 ^ (m + 1)`, for every
`m ≥ M`. -/
def Good (M n : ℕ) : Prop :=
  ∀ m : ℕ, M ≤ m → (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ) ≤ 101 / 100 * (m * Real.log 2)

/-- At the scale `2 ^ j` a good integer has at most `(101/100) log j` prime factors. -/
theorem Good.omega_le {M n m j : ℕ} (h : Good M n) (hm : M ≤ m) (hj1 : 2 ^ m ≤ j)
    (hj2 : j ≤ 2 ^ (m + 1)) : (OmegaLe (2 ^ j) n : ℝ) ≤ 101 / 100 * Real.log j := by
  have h1 : OmegaLe (2 ^ j) n ≤ OmegaLe (2 ^ 2 ^ (m + 1)) n :=
    OmegaLe_mono (Nat.pow_le_pow_right (by norm_num) hj2) n
  have h2 := h m hm
  have h3 : (m : ℝ) * Real.log 2 ≤ Real.log j := by
    have hle : ((2 : ℝ) ^ m) ≤ j := by exact_mod_cast hj1
    calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := (Real.log_pow 2 m).symm
      _ ≤ Real.log j := Real.log_le_log (by positivity) hle
  have h4 : (OmegaLe (2 ^ j) n : ℝ) ≤ (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ) := by
    exact_mod_cast h1
  linarith

/-- Markov's inequality for the exponential moment at one checkpoint. -/
private theorem bad_at (C : ℝ) (hC0 : 0 < C)
    (hC : ∀ X : ℕ, 2 ≤ X →
      ∏ p ∈ Nat.primesLE X, (1 + ((101 / 100 : ℝ) - 1) / ((p : ℝ) - 101 / 100))
        ≤ C * Real.exp (((101 / 100 : ℝ) - 1) * Real.log (Real.log X)))
    (m N : ℕ) :
    (((Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
        < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))).card : ℝ)
      ≤ C * Real.exp (1 / 100 * Real.log 2)
        * Real.exp (-(Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100))) ^ m * N := by
  have hlt0 : 0 ≤ Real.log (101 / 100) := Real.log_nonneg (by norm_num)
  have hexp : Real.exp (Real.log (101 / 100)) = 101 / 100 := Real.exp_log (by norm_num)
  have hpow : ∀ k : ℕ, ((101 / 100 : ℝ)) ^ k = Real.exp (k * Real.log (101 / 100)) := by
    intro k
    rw [Real.exp_nat_mul, hexp]
  have hX : 2 ≤ 2 ^ 2 ^ (m + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hLL : Real.log (Real.log ((2 ^ 2 ^ (m + 1) : ℕ) : ℝ)) ≤ ((m : ℝ) + 1) * Real.log 2 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2' : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have e1 : Real.log ((2 ^ 2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) * Real.log 2 := by
      have h : ((2 ^ 2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ (m + 1) : ℕ) := by norm_cast
      rw [h, Real.log_pow]
      norm_cast
    rw [e1, Real.log_mul (by positivity) hl2.ne', Real.log_pow]
    have := Real.log_nonpos hl2.le hl2'
    push_cast
    linarith
  have hmarkov : (((Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
        < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))).card : ℝ)
      ≤ Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
        * ∑ n ∈ Icc 1 N, (101 / 100 : ℝ) ^ OmegaLe (2 ^ 2 ^ (m + 1)) n := by
    rw [Finset.mul_sum]
    calc (((Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
          < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))).card : ℝ)
        = ∑ n ∈ (Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
          < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ)), (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ (Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
          < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ)),
            Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
              * (101 / 100 : ℝ) ^ OmegaLe (2 ^ 2 ^ (m + 1)) n := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn' := (Finset.mem_filter.mp hn).2
          rw [hpow, ← Real.exp_add]
          apply Real.one_le_exp
          have := mul_nonneg (by linarith : (0 : ℝ) ≤ (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ)
            - 101 / 100 * (m * Real.log 2)) hlt0
          linarith
      _ ≤ ∑ n ∈ Icc 1 N, Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
              * (101 / 100 : ℝ) ^ OmegaLe (2 ^ 2 ^ (m + 1)) n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
  have hmom : ∑ n ∈ Icc 1 N, (101 / 100 : ℝ) ^ OmegaLe (2 ^ 2 ^ (m + 1)) n
      ≤ N * (C * Real.exp (((101 / 100 : ℝ) - 1)
          * Real.log (Real.log ((2 ^ 2 ^ (m + 1) : ℕ) : ℝ)))) := by
    have h1 := moment_bound (101 / 100) (by norm_num) (by norm_num)
      (Nat.primesLE (2 ^ 2 ^ (m + 1))) (fun q hq => Nat.prime_of_mem_primesLE hq) N
    have h2 := hC (2 ^ 2 ^ (m + 1)) hX
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N))
  have hstep : Real.exp (((101 / 100 : ℝ) - 1)
        * Real.log (Real.log ((2 ^ 2 ^ (m + 1) : ℕ) : ℝ)))
      ≤ Real.exp (1 / 100 * (((m : ℝ) + 1) * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have h100 : ((101 / 100 : ℝ) - 1) = 1 / 100 := by norm_num
    rw [h100]
    linarith
  have hexpeq : Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
        * Real.exp (1 / 100 * (((m : ℝ) + 1) * Real.log 2))
      = Real.exp (1 / 100 * Real.log 2)
        * Real.exp (-(Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100))) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (((Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
        < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))).card : ℝ)
      ≤ Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
        * ∑ n ∈ Icc 1 N, (101 / 100 : ℝ) ^ OmegaLe (2 ^ 2 ^ (m + 1)) n := hmarkov
    _ ≤ Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
        * (N * (C * Real.exp (1 / 100 * (((m : ℝ) + 1) * Real.log 2)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        refine hmom.trans ?_
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        exact mul_le_mul_of_nonneg_left hstep hC0.le
    _ = C * (Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
        * Real.exp (1 / 100 * (((m : ℝ) + 1) * Real.log 2))) * N := by ring
    _ = C * (Real.exp (1 / 100 * Real.log 2)
        * Real.exp (-(Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100))) ^ m) * N := by
        rw [hexpeq]
    _ = C * Real.exp (1 / 100 * Real.log 2)
        * Real.exp (-(Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100))) ^ m * N := by
        ring

open Classical in
/-- Integers that are not good are rare, uniformly in `N`. -/
theorem bad_count : ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ M N : ℕ,
    (((Icc 1 N).filter (fun n => ¬ Good M n)).card : ℝ) ≤ ε M * N := by
  obtain ⟨C, hC0, hC⟩ := prod_moment_le (101 / 100) (by norm_num) (by norm_num)
  have hδ0 : 0 < Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : (1 : ℝ) / 101 < Real.log (101 / 100) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 101)
        (by norm_num)
      have e : (1 : ℝ) / (1 - 1 / 101) = 101 / 100 := by norm_num
      rw [e] at h
      exact h
    apply mul_pos hl2
    linarith
  set r : ℝ := Real.exp (-(Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100))) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    calc r < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  set K : ℝ := C * Real.exp (1 / 100 * Real.log 2) with hK
  have hK0 : 0 ≤ K := mul_nonneg hC0.le (Real.exp_pos _).le
  refine ⟨fun M => K * (r ^ M / (1 - r)), ?_, fun M N => ?_⟩
  · have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    have h2 := (h1.div_const (1 - r)).const_mul K
    simpa using h2
  · have hw : ∀ n ∈ (Icc 1 N).filter (fun n => ¬ Good M n), ∃ m : ℕ, M ≤ m ∧
        (101 / 100 * (m * Real.log 2) : ℝ) < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ) := by
      intro n hn
      have h := (Finset.mem_filter.mp hn).2
      unfold Good at h
      push Not at h
      exact h
    choose! w hw1 hw2 using hw
    have hsub : (Icc 1 N).filter (fun n => ¬ Good M n)
        ⊆ (((Icc 1 N).filter (fun n => ¬ Good M n)).image w).biUnion
          (fun m => (Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
            < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))) := by
      intro n hn
      rw [Finset.mem_biUnion]
      exact ⟨w n, Finset.mem_image_of_mem w hn,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hw2 n hn⟩⟩
    have hcard : ((((Icc 1 N).filter (fun n => ¬ Good M n)).card : ℕ) : ℝ)
        ≤ ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, K * r ^ m * N := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_biUnion_le
        (s := ((Icc 1 N).filter (fun n => ¬ Good M n)).image w)
        (t := fun m => (Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
            < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ)))
      have h3 : ((((Icc 1 N).filter (fun n => ¬ Good M n)).card : ℕ) : ℝ)
          ≤ ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w,
            ((((Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
              < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))).card : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h2
      exact h3.trans (Finset.sum_le_sum fun m _ => bad_at C hC0 hC m N)
    have hS : ∀ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, M ≤ m := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      exact hw1 n hn
    have hgeo : ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, r ^ m
        ≤ r ^ M / (1 - r) := by
      have hsub2 : ((Icc 1 N).filter (fun n => ¬ Good M n)).image w
          ⊆ Finset.Ico M ((((Icc 1 N).filter (fun n => ¬ Good M n)).image w).sup id + 1) := by
        intro m hm
        rw [Finset.mem_Ico]
        exact ⟨hS m hm, Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)⟩
      calc ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, r ^ m
          ≤ ∑ m ∈ Finset.Ico M
              ((((Icc 1 N).filter (fun n => ¬ Good M n)).image w).sup id + 1), r ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
        _ ≤ r ^ M / (1 - r) := geom_sum_Ico_le_of_lt_one hr0.le hr1
    calc ((((Icc 1 N).filter (fun n => ¬ Good M n)).card : ℕ) : ℝ)
        ≤ ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, K * r ^ m * N := hcard
      _ = K * N * ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, r ^ m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ K * N * (r ^ M / (1 - r)) := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = K * (r ^ M / (1 - r)) * N := by ring

end S302

namespace S302

open Finset

/-
# Sums of periodic functions

Elementary counting for functions `ℕ → ℝ` that are invariant under `x ↦ x + q`:
sums over blocks, over windows `[1, Y]`, and the "Chinese remainder" product formula for two
coprime periods. Everything is stated for sums of real functions, so no residue rings are needed.
-/

/-- Invariance under adding `q` gives invariance under adding multiples of `q`. -/
theorem periodic_mul_add (f : ℕ → ℝ) (q : ℕ) (hf : ∀ x, f (x + q) = f x) (k j : ℕ) :
    f (q * k + j) = f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : q * (k + 1) + j = (q * k + j) + q := by ring
    rw [h, hf, ih]

/-- A `q`-periodic function has the same sum over every window of length `q`. -/
theorem sum_range_shift (f : ℕ → ℝ) (q : ℕ) (hf : ∀ x, f (x + q) = f x) (a : ℕ) :
    ∑ j ∈ range q, f (a + j) = ∑ j ∈ range q, f j := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : ∑ j ∈ range (q + 1), f (a + j) = ∑ j ∈ range q, f (a + j) + f (a + q) :=
      Finset.sum_range_succ _ _
    have h2 : ∑ j ∈ range (q + 1), f (a + j) = ∑ j ∈ range q, f (a + (j + 1)) + f (a + 0) :=
      Finset.sum_range_succ' _ _
    have h3 : ∑ j ∈ range q, f (a + 1 + j) = ∑ j ∈ range q, f (a + (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ring
    have h4 : f (a + q) = f a := hf a
    have h5 : f (a + 0) = f a := by simp
    rw [h3]
    linarith

/-- Splitting `range (a * b)` into `b` blocks of length `a`. -/
theorem sum_range_mul_block (h : ℕ → ℝ) (a b : ℕ) :
    ∑ x ∈ range (a * b), h x = ∑ k ∈ range b, ∑ i ∈ range a, h (a * k + i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mul_add_one, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The sum of a `q`-periodic function over `k` full periods. -/
theorem sum_range_mul_periodic (f : ℕ → ℝ) (q : ℕ) (hf : ∀ x, f (x + q) = f x) (k : ℕ) :
    ∑ x ∈ range (q * k), f x = k * ∑ j ∈ range q, f j := by
  rw [sum_range_mul_block]
  have h : ∀ k' ∈ range k, ∑ i ∈ range q, f (q * k' + i) = ∑ j ∈ range q, f j := by
    intro k' _
    apply Finset.sum_congr rfl
    intro i _
    exact periodic_mul_add f q hf k' i
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A nonnegative `q`-periodic function summed over `[1, Y]`: between `⌊Y/q⌋` and `⌊Y/q⌋ + 1`
full periods. -/
theorem sum_Icc_periodic_bounds (f : ℕ → ℝ) (q : ℕ) (hq : 0 < q) (hf : ∀ x, f (x + q) = f x)
    (h0 : ∀ x, 0 ≤ f x) (Y : ℕ) :
    ((Y / q : ℕ) : ℝ) * ∑ j ∈ range q, f j ≤ ∑ x ∈ Icc 1 Y, f x ∧
      ∑ x ∈ Icc 1 Y, f x ≤ (((Y / q : ℕ) : ℝ) + 1) * ∑ j ∈ range q, f j := by
  have hwin : ∀ m : ℕ, ∑ x ∈ Ico 1 (1 + q * m), f x = (m : ℝ) * ∑ j ∈ range q, f j := by
    intro m
    have hg : ∀ x, f (1 + (x + q)) = f (1 + x) := by
      intro x
      have h : 1 + (x + q) = (1 + x) + q := by ring
      rw [h, hf]
    have e1 : ∑ x ∈ Ico 1 (1 + q * m), f x = ∑ k ∈ range (q * m), f (1 + k) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have e2 : ∑ k ∈ range (q * m), f (1 + k) = (m : ℝ) * ∑ j ∈ range q, f (1 + j) :=
      sum_range_mul_periodic (fun x => f (1 + x)) q hg m
    have e3 : ∑ j ∈ range q, f (1 + j) = ∑ j ∈ range q, f j := sum_range_shift f q hf 1
    rw [e1, e2, e3]
  constructor
  · rw [← hwin]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_Icc]
      have h := Nat.mul_div_le Y q
      omega
    · intro x _ _
      exact h0 x
  · have h1 : ((Y / q : ℕ) : ℝ) + 1 = ((Y / q + 1 : ℕ) : ℝ) := by norm_num
    rw [h1, ← hwin]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_Ico]
      have h := Nat.lt_mul_div_succ Y hq
      omega
    · intro x _ _
      exact h0 x

/-- If `a` and `b` are coprime and `g` is `b`-periodic, then `k ↦ i + a * k` runs through a
full period of `g`. -/
theorem sum_range_coprime_shift (g : ℕ → ℝ) (a b i : ℕ) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hg : ∀ x, g (x + b) = g x) :
    ∑ k ∈ range b, g (i + a * k) = ∑ y ∈ range b, g y := by
  have hmod : ∀ x, g (x % b) = g x := by
    intro x
    have h := periodic_mul_add g b hg (x / b) (x % b)
    rw [Nat.div_add_mod] at h
    exact h.symm
  have hinj : ∀ k ∈ range b, ∀ k' ∈ range b,
      (i + a * k) % b = (i + a * k') % b → k = k' := by
    intro k hk k' hk' h
    have h1 : i + a * k ≡ i + a * k' [MOD b] := h
    have h2 : a * k ≡ a * k' [MOD b] := Nat.ModEq.add_left_cancel' i h1
    have h3 : k ≡ k' [MOD b] := Nat.ModEq.cancel_left_of_coprime hab.symm h2
    exact Nat.ModEq.eq_of_lt_of_lt h3 (mem_range.mp hk) (mem_range.mp hk')
  have himg : (range b).image (fun k => (i + a * k) % b) = range b := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨k, _, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ hb)
    · have hc : ((range b).image (fun k => (i + a * k) % b)).card = (range b).card := by
        apply Finset.card_image_of_injOn
        intro k hk k' hk' h
        exact hinj k (Finset.mem_coe.mp hk) k' (Finset.mem_coe.mp hk') h
      exact hc.ge
  calc ∑ k ∈ range b, g (i + a * k) = ∑ k ∈ range b, g ((i + a * k) % b) :=
        Finset.sum_congr rfl (fun k _ => (hmod _).symm)
    _ = ∑ y ∈ (range b).image (fun k => (i + a * k) % b), g y :=
        (Finset.sum_image hinj).symm
    _ = ∑ y ∈ range b, g y := by rw [himg]

/-- Product formula for two coprime periods (one variable). -/
theorem sum_range_mul_coprime (f g : ℕ → ℝ) (a b : ℕ) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hf : ∀ x, f (x + a) = f x) (hg : ∀ x, g (x + b) = g x) :
    ∑ x ∈ range (a * b), f x * g x = (∑ x ∈ range a, f x) * ∑ y ∈ range b, g y := by
  have h1 : ∀ k ∈ range b, ∑ i ∈ range a, f (a * k + i) * g (a * k + i)
      = ∑ i ∈ range a, f i * g (i + a * k) := by
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    rw [periodic_mul_add f a hf k i, add_comm (a * k) i]
  have h2 : ∀ i ∈ range a, ∑ k ∈ range b, f i * g (i + a * k) = f i * ∑ y ∈ range b, g y := by
    intro i _
    rw [← Finset.mul_sum, sum_range_coprime_shift g a b i hb hab hg]
  calc ∑ x ∈ range (a * b), f x * g x
      = ∑ k ∈ range b, ∑ i ∈ range a, f (a * k + i) * g (a * k + i) :=
        sum_range_mul_block (fun x => f x * g x) a b
    _ = ∑ k ∈ range b, ∑ i ∈ range a, f i * g (i + a * k) := Finset.sum_congr rfl h1
    _ = ∑ i ∈ range a, ∑ k ∈ range b, f i * g (i + a * k) := Finset.sum_comm
    _ = ∑ i ∈ range a, f i * ∑ y ∈ range b, g y := Finset.sum_congr rfl h2
    _ = (∑ x ∈ range a, f x) * ∑ y ∈ range b, g y := (Finset.sum_mul _ _ _).symm

/-- Product formula for two coprime periods (two variables). -/
theorem sum_range_mul_coprime₂ (F G : ℕ → ℕ → ℝ) (a b : ℕ) (hb : 0 < b)
    (hab : Nat.Coprime a b)
    (hF1 : ∀ u v, F (u + a) v = F u v) (hF2 : ∀ u v, F u (v + a) = F u v)
    (hG1 : ∀ u v, G (u + b) v = G u v) (hG2 : ∀ u v, G u (v + b) = G u v) :
    ∑ u ∈ range (a * b), ∑ v ∈ range (a * b), F u v * G u v =
      (∑ u ∈ range a, ∑ v ∈ range a, F u v) * ∑ u ∈ range b, ∑ v ∈ range b, G u v := by
  have h1 : ∀ u ∈ range (a * b), ∑ v ∈ range (a * b), F u v * G u v =
      (∑ v ∈ range a, F u v) * ∑ v ∈ range b, G u v := by
    intro u _
    exact sum_range_mul_coprime (F u) (G u) a b hb hab (hF2 u) (hG2 u)
  have hf : ∀ u, ∑ v ∈ range a, F (u + a) v = ∑ v ∈ range a, F u v :=
    fun u => Finset.sum_congr rfl (fun v _ => hF1 u v)
  have hg : ∀ u, ∑ v ∈ range b, G (u + b) v = ∑ v ∈ range b, G u v :=
    fun u => Finset.sum_congr rfl (fun v _ => hG1 u v)
  calc ∑ u ∈ range (a * b), ∑ v ∈ range (a * b), F u v * G u v
      = ∑ u ∈ range (a * b), (∑ v ∈ range a, F u v) * ∑ v ∈ range b, G u v :=
        Finset.sum_congr rfl h1
    _ = (∑ u ∈ range a, ∑ v ∈ range a, F u v) * ∑ u ∈ range b, ∑ v ∈ range b, G u v :=
        sum_range_mul_coprime (fun u => ∑ v ∈ range a, F u v) (fun u => ∑ v ∈ range b, G u v)
          a b hb hab hf hg

/-- Two-variable version of `sum_Icc_periodic_bounds`. -/
theorem sum_Icc_periodic_bounds₂ (F : ℕ → ℕ → ℝ) (q : ℕ) (hq : 0 < q)
    (hF1 : ∀ u v, F (u + q) v = F u v) (hF2 : ∀ u v, F u (v + q) = F u v)
    (h0 : ∀ u v, 0 ≤ F u v) (Y : ℕ) :
    ((Y / q : ℕ) : ℝ) ^ 2 * (∑ u ∈ range q, ∑ v ∈ range q, F u v) ≤
        ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v ∧
      ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v ≤
        (((Y / q : ℕ) : ℝ) + 1) ^ 2 * ∑ u ∈ range q, ∑ v ∈ range q, F u v := by
  have hk0 : (0 : ℝ) ≤ ((Y / q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs0 : ∀ u, 0 ≤ ∑ v ∈ range q, F u v := fun u => Finset.sum_nonneg (fun v _ => h0 u v)
  have hsper : ∀ u, ∑ v ∈ range q, F (u + q) v = ∑ v ∈ range q, F u v :=
    fun u => Finset.sum_congr rfl (fun v _ => hF1 u v)
  have hin : ∀ u, ((Y / q : ℕ) : ℝ) * ∑ v ∈ range q, F u v ≤ ∑ v ∈ Icc 1 Y, F u v ∧
      ∑ v ∈ Icc 1 Y, F u v ≤ (((Y / q : ℕ) : ℝ) + 1) * ∑ v ∈ range q, F u v :=
    fun u => sum_Icc_periodic_bounds (F u) q hq (hF2 u) (h0 u) Y
  have hout : ((Y / q : ℕ) : ℝ) * (∑ u ∈ range q, ∑ v ∈ range q, F u v)
        ≤ ∑ u ∈ Icc 1 Y, ∑ v ∈ range q, F u v ∧
      ∑ u ∈ Icc 1 Y, ∑ v ∈ range q, F u v
        ≤ (((Y / q : ℕ) : ℝ) + 1) * ∑ u ∈ range q, ∑ v ∈ range q, F u v :=
    sum_Icc_periodic_bounds (fun u => ∑ v ∈ range q, F u v) q hq hsper hs0 Y
  constructor
  · calc ((Y / q : ℕ) : ℝ) ^ 2 * (∑ u ∈ range q, ∑ v ∈ range q, F u v)
        = ((Y / q : ℕ) : ℝ) * (((Y / q : ℕ) : ℝ) * ∑ u ∈ range q, ∑ v ∈ range q, F u v) := by
          ring
      _ ≤ ((Y / q : ℕ) : ℝ) * ∑ u ∈ Icc 1 Y, ∑ v ∈ range q, F u v :=
          mul_le_mul_of_nonneg_left hout.1 hk0
      _ = ∑ u ∈ Icc 1 Y, ((Y / q : ℕ) : ℝ) * ∑ v ∈ range q, F u v := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v := Finset.sum_le_sum (fun u _ => (hin u).1)
  · calc ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v
        ≤ ∑ u ∈ Icc 1 Y, (((Y / q : ℕ) : ℝ) + 1) * ∑ v ∈ range q, F u v :=
          Finset.sum_le_sum (fun u _ => (hin u).2)
      _ = (((Y / q : ℕ) : ℝ) + 1) * ∑ u ∈ Icc 1 Y, ∑ v ∈ range q, F u v :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (((Y / q : ℕ) : ℝ) + 1)
            * ((((Y / q : ℕ) : ℝ) + 1) * ∑ u ∈ range q, ∑ v ∈ range q, F u v) :=
          mul_le_mul_of_nonneg_left hout.2 (by linarith)
      _ = (((Y / q : ℕ) : ℝ) + 1) ^ 2 * ∑ u ∈ range q, ∑ v ∈ range q, F u v := by ring

/-- Counting in a box: for `F` with values in `[0, 1]` and period `q` in both variables, the sum
over `[1, Y]²` is `(Y / q)² · S` up to `2 Y q + q²`, where `S` is the sum over one period. -/
theorem box_count_periodic (F : ℕ → ℕ → ℝ) (q : ℕ) (hq : 0 < q)
    (hF1 : ∀ u v, F (u + q) v = F u v) (hF2 : ∀ u v, F u (v + q) = F u v)
    (h0 : ∀ u v, 0 ≤ F u v) (h1 : ∀ u v, F u v ≤ 1) (Y : ℕ) :
    |∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v
        - ((Y : ℝ) / q) ^ 2 * ∑ u ∈ range q, ∑ v ∈ range q, F u v|
      ≤ 2 * (Y : ℝ) * q + (q : ℝ) ^ 2 := by
  have hS0 : 0 ≤ ∑ u ∈ range q, ∑ v ∈ range q, F u v :=
    Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => h0 u v))
  have hSle : ∑ u ∈ range q, ∑ v ∈ range q, F u v ≤ (q : ℝ) ^ 2 := by
    calc ∑ u ∈ range q, ∑ v ∈ range q, F u v ≤ ∑ u ∈ range q, ∑ v ∈ range q, (1 : ℝ) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => h1 u v))
      _ = (q : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          ring
  obtain ⟨hlo, hhi⟩ := sum_Icc_periodic_bounds₂ F q hq hF1 hF2 h0 Y
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := hqR.ne'
  have hk0 : (0 : ℝ) ≤ ((Y / q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk1 : ((Y / q : ℕ) : ℝ) ≤ (Y : ℝ) / q := Nat.cast_div_le
  have hk2 : (Y : ℝ) / q < ((Y / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hqR]
    have h := Nat.lt_mul_div_succ Y hq
    have h2 : (Y : ℝ) < ((q * (Y / q + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith
  have hy0 : (0 : ℝ) ≤ (Y : ℝ) / q := div_nonneg (Nat.cast_nonneg _) hqR.le
  have hYq : (Y : ℝ) = ((Y : ℝ) / q) * q := by field_simp
  generalize (∑ u ∈ range q, ∑ v ∈ range q, F u v) = S at hS0 hSle hlo hhi ⊢
  generalize (∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v) = N at hlo hhi ⊢
  generalize ((Y / q : ℕ) : ℝ) = k at hk0 hk1 hk2 hlo hhi
  generalize (Y : ℝ) / q = y at hk1 hk2 hy0 hYq ⊢
  have e1 : k ^ 2 * S ≤ y ^ 2 * S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk0 hk1 2) hS0
  have e2 : y ^ 2 * S ≤ (k + 1) ^ 2 * S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hk2.le 2) hS0
  have e3 : (2 * k + 1) * S ≤ (2 * y + 1) * (q : ℝ) ^ 2 :=
    mul_le_mul (by linarith) hSle hS0 (by linarith)
  have e4 : (2 * y + 1) * (q : ℝ) ^ 2 = 2 * (Y : ℝ) * q + (q : ℝ) ^ 2 := by
    rw [hYq]
    ring
  rw [abs_le]
  constructor
  · nlinarith [e1, e2, e3, e4, hlo, hhi]
  · nlinarith [e1, e2, e3, e4, hlo, hhi]

end S302

namespace S302

open Finset

/-
# The one-dimensional sieve, and counting the sets of primes

`sieve1` is the abstract sieve for the divisors of `d ∈ [1, D]`: the number of `d` divisible by
all primes of `T` is `⌊D / ∏ T⌋`, so the local densities are `1 / p` and the error is `1`.
-/

theorem card_primesLE_le (Z : ℕ) : (Nat.primesLE Z).card ≤ Z := by
  have hsub : Nat.primesLE Z ⊆ Icc 1 Z := by
    intro p hp
    obtain ⟨h1, h2⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨h2.one_le, h1⟩
  calc (Nat.primesLE Z).card ≤ (Icc 1 Z).card := Finset.card_le_card hsub
    _ = Z := by simp

/-- The number of sets of fewer than `n` primes `≤ Z` is at most `Z ^ n`. -/
theorem sum_card_powersetCard_le (Z n : ℕ) (hZ : 2 ≤ Z) :
    ∑ k ∈ range n, (((Nat.primesLE Z).powersetCard k).card : ℝ) ≤ (Z : ℝ) ^ n := by
  have h1 : ∀ k ∈ range n, ((Nat.primesLE Z).powersetCard k).card ≤ Z ^ k := by
    intro k _
    rw [Finset.card_powersetCard]
    calc (Nat.primesLE Z).card.choose k ≤ (Nat.primesLE Z).card ^ k := Nat.choose_le_pow _ _
      _ ≤ Z ^ k := Nat.pow_le_pow_left (card_primesLE_le Z) k
  have h2 : ∑ k ∈ range n, Z ^ k ≤ Z ^ n := by
    rw [Nat.geomSum_eq hZ n]
    calc (Z ^ n - 1) / (Z - 1) ≤ Z ^ n - 1 := Nat.div_le_self _ _
      _ ≤ Z ^ n := Nat.sub_le _ _
  have h3 : ∑ k ∈ range n, ((Nat.primesLE Z).powersetCard k).card ≤ Z ^ n :=
    (Finset.sum_le_sum h1).trans h2
  exact_mod_cast h3

theorem abs_cast_div_sub_le_one (D q : ℕ) (hq : 0 < q) :
    |((D / q : ℕ) : ℝ) - (D : ℝ) * (1 / (q : ℝ))| ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((D / q : ℕ) : ℝ) ≤ (D : ℝ) / q := Nat.cast_div_le
  have h2 : (D : ℝ) / q < ((D / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hqR]
    have h := Nat.lt_mul_div_succ D hq
    have h3 : (D : ℝ) < ((q * (D / q + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h3
    linarith
  rw [mul_one_div, abs_le]
  constructor <;> linarith

/-- The number of `d ∈ [1, D]` divisible by all primes of `T`. -/
theorem card_filter_forall_dvd (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (D : ℕ) :
    ((Icc 1 D).filter (fun d => ∀ p ∈ T, p ∣ d)).card = D / ∏ x ∈ T, x := by
  have hfilter : (Icc 1 D).filter (fun d => ∀ p ∈ T, p ∣ d)
      = (Ioc 0 D).filter (fun d => (∏ x ∈ T, x) ∣ d) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      exact ⟨⟨by omega, h2⟩, Finset.prod_primes_dvd d (fun p hp => (hT p hp).prime) h⟩
    · rintro ⟨⟨h1, h2⟩, h⟩
      exact ⟨⟨by omega, h2⟩, fun p hp => (Finset.dvd_prod_of_mem (fun x => x) hp).trans h⟩
  rw [hfilter, Nat.Ioc_filter_dvd_card_eq_div]

/-- The one-dimensional sieve bound. -/
theorem sieve1 (Z D n : ℕ) (hn : Odd n) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe Z d ≤
      (D : ℝ) * (∏ p ∈ Nat.primesLE Z, (1 - w * (1 / (p : ℝ)))
          + esum (Nat.primesLE Z) (fun p => w * (1 / (p : ℝ))) n)
        + ∑ k ∈ range n, (((Nat.primesLE Z).powersetCard k).card : ℝ) := by
  have hcount : ∀ T ⊆ Nat.primesLE Z, T.card < n →
      |(((Icc 1 D).filter (fun d => ∀ p ∈ T, p ∣ d)).card : ℝ)
        - (D : ℝ) * ∏ p ∈ T, (1 / (p : ℝ))| ≤ 1 := by
    intro T hT _
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hT hp)
    have hq0 : 0 < ∏ x ∈ T, x := Finset.prod_pos (fun x hx => (hTp x hx).pos)
    have hprod : ∏ p ∈ T, (1 / (p : ℝ)) = 1 / ((∏ x ∈ T, x : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [card_filter_forall_dvd T hTp D, hprod]
    exact abs_cast_div_sub_le_one D _ hq0
  have h := abstract_sieve (Icc 1 D) (Nat.primesLE Z) (fun p d => p ∣ d) w hw0 hw1
    (fun p => 1 / (p : ℝ))
    (fun p _ => one_div_nonneg.mpr (Nat.cast_nonneg p))
    (fun p hp => by
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
      show 1 / (p : ℝ) ≤ 1
      rw [div_le_one (by linarith)]
      exact h1)
    (D : ℝ) 1 (Nat.cast_nonneg D) n hn hcount
  rw [one_mul] at h
  exact h

end S302

namespace S302

open Finset

/-
# The two-dimensional sieve for `u * v * (u + v)`

For a finite set `T` of primes, the pairs `(u, v)` with `p ∣ u * v * (u + v)` for all `p ∈ T`
have density `∏ p ∈ T, (3 p - 2) / p ^ 2`. On one period `[0, q)²`, `q = ∏ T`, the count is
exactly `∏ p ∈ T, (3 p - 2)`; in a box `[1, Y]²` it is the density times `Y²` up to
`2 Y q + q²`.
-/

/-- Indicator of `p ∣ u * v * (u + v)`. -/
noncomputable def ind3 (p u v : ℕ) : ℝ := if p ∣ u * v * (u + v) then 1 else 0

theorem ind3_nonneg (p u v : ℕ) : 0 ≤ ind3 p u v := by
  unfold ind3
  split_ifs <;> norm_num

theorem ind3_le_one (p u v : ℕ) : ind3 p u v ≤ 1 := by
  unfold ind3
  split_ifs <;> norm_num

theorem ind3_add_mul_left (p u v m : ℕ) : ind3 p (u + p * m) v = ind3 p u v := by
  have h : u + p * m ≡ u [MOD p] := Nat.add_mul_mod_self_left u p m
  have h2 : (u + p * m) * v * (u + p * m + v) ≡ u * v * (u + v) [MOD p] :=
    (h.mul_right v).mul (h.add_right v)
  unfold ind3
  exact if_congr (h2.dvd_iff dvd_rfl) rfl rfl

theorem ind3_add_mul_right (p u v m : ℕ) : ind3 p u (v + p * m) = ind3 p u v := by
  have h : v + p * m ≡ v [MOD p] := Nat.add_mul_mod_self_left v p m
  have h2 : u * (v + p * m) * (u + (v + p * m)) ≡ u * v * (u + v) [MOD p] :=
    (h.mul_left u).mul (h.add_left u)
  unfold ind3
  exact if_congr (h2.dvd_iff dvd_rfl) rfl rfl

theorem ind3_periodic_left (p u v : ℕ) : ind3 p (u + p) v = ind3 p u v := by
  simpa using ind3_add_mul_left p u v 1

theorem ind3_periodic_right (p u v : ℕ) : ind3 p u (v + p) = ind3 p u v := by
  simpa using ind3_add_mul_right p u v 1

/-- The count on one period for a single prime: `3 p - 2`. -/
theorem sum_ind3_prime (p : ℕ) (hp : p.Prime) :
    ∑ u ∈ range p, ∑ v ∈ range p, ind3 p u v = 3 * (p : ℝ) - 2 := by
  have hp2 := hp.two_le
  have h0 : ∑ v ∈ range p, ind3 p 0 v = (p : ℝ) := by
    have h : ∀ v ∈ range p, ind3 p 0 v = 1 := by
      intro v _
      unfold ind3
      simp
    rw [Finset.sum_congr rfl h]
    simp
  have h1 : ∀ u ∈ range (p - 1), ∑ v ∈ range p, ind3 p (u + 1) v = 2 := by
    intro u hu
    have hu' : u + 1 < p := by
      have := mem_range.mp hu
      omega
    have hset : (range p).filter (fun v => p ∣ (u + 1) * v * (u + 1 + v))
        = {0, p - (u + 1)} := by
      ext v
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hv, hd⟩
        rcases (Nat.Prime.dvd_mul hp).mp hd with hd1 | hd2
        · rcases (Nat.Prime.dvd_mul hp).mp hd1 with hd3 | hd4
          · exfalso
            have := Nat.eq_zero_of_dvd_of_lt hd3 hu'
            omega
          · left
            exact Nat.eq_zero_of_dvd_of_lt hd4 hv
        · right
          obtain ⟨c, hc⟩ := hd2
          rcases c with _ | _ | c
          · omega
          · omega
          · exfalso
            have : p * 2 ≤ p * (c + 1 + 1) := Nat.mul_le_mul_left p (by omega)
            omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, by simp⟩
        · refine ⟨by omega, ?_⟩
          have h : u + 1 + (p - (u + 1)) = p := by omega
          rw [h]
          exact dvd_mul_left p _
    have hne : (0 : ℕ) ≠ p - (u + 1) := by omega
    unfold ind3
    rw [Finset.sum_boole, hset, Finset.card_pair hne]
    norm_num
  have hp1 : p = (p - 1) + 1 := by omega
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_pred (by omega : 0 < p)
  calc ∑ u ∈ range p, ∑ v ∈ range p, ind3 p u v
      = ∑ u ∈ range ((p - 1) + 1), ∑ v ∈ range p, ind3 p u v := by rw [← hp1]
    _ = ∑ u ∈ range (p - 1), ∑ v ∈ range p, ind3 p (u + 1) v + ∑ v ∈ range p, ind3 p 0 v :=
        Finset.sum_range_succ' _ _
    _ = ∑ u ∈ range (p - 1), (2 : ℝ) + (p : ℝ) := by rw [Finset.sum_congr rfl h1, h0]
    _ = 3 * (p : ℝ) - 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcast]
        ring

/-- Indicator that every prime of `T` divides `u * v * (u + v)`. -/
noncomputable def H3 (T : Finset ℕ) (u v : ℕ) : ℝ := ∏ p ∈ T, ind3 p u v

theorem H3_nonneg (T : Finset ℕ) (u v : ℕ) : 0 ≤ H3 T u v :=
  Finset.prod_nonneg (fun p _ => ind3_nonneg p u v)

theorem H3_le_one (T : Finset ℕ) (u v : ℕ) : H3 T u v ≤ 1 :=
  Finset.prod_le_one (fun p _ => ind3_nonneg p u v) (fun p _ => ind3_le_one p u v)

theorem H3_eq_ite (T : Finset ℕ) (u v : ℕ) :
    H3 T u v = if ∀ p ∈ T, p ∣ u * v * (u + v) then 1 else 0 := by
  unfold H3 ind3
  rw [Finset.prod_ite_zero]
  simp

theorem H3_periodic_left (T : Finset ℕ) (u v : ℕ) :
    H3 T (u + ∏ x ∈ T, x) v = H3 T u v := by
  unfold H3
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨m, hm⟩ : p ∣ ∏ x ∈ T, x := Finset.dvd_prod_of_mem (fun x => x) hp
  rw [hm, ind3_add_mul_left]

theorem H3_periodic_right (T : Finset ℕ) (u v : ℕ) :
    H3 T u (v + ∏ x ∈ T, x) = H3 T u v := by
  unfold H3
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨m, hm⟩ : p ∣ ∏ x ∈ T, x := Finset.dvd_prod_of_mem (fun x => x) hp
  rw [hm, ind3_add_mul_right]

/-- The count on one period `[0, q)²`, `q = ∏ T`: exactly `∏ p ∈ T, (3 p - 2)`. -/
theorem sum_H3 (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ u ∈ range (∏ x ∈ T, x), ∑ v ∈ range (∏ x ∈ T, x), H3 T u v
      = ∏ p ∈ T, (3 * (p : ℝ) - 2) := by
  induction T using Finset.induction_on with
  | empty => simp [H3]
  | insert p T hpT ih =>
    have hp : p.Prime := hT p (mem_insert_self p T)
    have hT' : ∀ x ∈ T, x.Prime := fun x hx => hT x (mem_insert_of_mem hx)
    have hq : 0 < ∏ x ∈ T, x := Finset.prod_pos (fun x hx => (hT' x hx).pos)
    have hcop : Nat.Coprime p (∏ x ∈ T, x) := by
      apply Nat.Coprime.prod_right
      intro x hx
      refine (Nat.coprime_primes hp (hT' x hx)).mpr ?_
      rintro rfl
      exact hpT hx
    have hH : ∀ u v, H3 (insert p T) u v = ind3 p u v * H3 T u v := by
      intro u v
      unfold H3
      exact Finset.prod_insert hpT
    have hprodN : ∏ x ∈ insert p T, x = p * ∏ x ∈ T, x := Finset.prod_insert hpT
    have hprodR : ∏ x ∈ insert p T, (3 * (x : ℝ) - 2)
        = (3 * (p : ℝ) - 2) * ∏ x ∈ T, (3 * (x : ℝ) - 2) := Finset.prod_insert hpT
    rw [hprodN, hprodR]
    simp only [hH]
    rw [sum_range_mul_coprime₂ (ind3 p) (H3 T) p (∏ x ∈ T, x) hq hcop
      (ind3_periodic_left p) (ind3_periodic_right p)
      (H3_periodic_left T) (H3_periodic_right T), sum_ind3_prime p hp, ih hT']

/-- The local density `(3 p - 2) / p ^ 2` of pairs with `p ∣ u * v * (u + v)`. -/
noncomputable def nu3 (p : ℕ) : ℝ := (3 * (p : ℝ) - 2) / (p : ℝ) ^ 2

/-- Counting in the box `[1, Y]²`. -/
theorem box_count_H3 (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (Y : ℕ) :
    |∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, H3 T u v - (Y : ℝ) ^ 2 * ∏ p ∈ T, nu3 p|
      ≤ 2 * (Y : ℝ) * ((∏ x ∈ T, x : ℕ) : ℝ) + (((∏ x ∈ T, x : ℕ) : ℝ)) ^ 2 := by
  have hq0 : 0 < ∏ x ∈ T, x := Finset.prod_pos (fun x hx => (hT x hx).pos)
  have hbox := box_count_periodic (H3 T) (∏ x ∈ T, x) hq0 (H3_periodic_left T)
    (H3_periodic_right T) (H3_nonneg T) (H3_le_one T) Y
  have hmain : (Y : ℝ) ^ 2 * ∏ p ∈ T, nu3 p
      = ((Y : ℝ) / ((∏ x ∈ T, x : ℕ) : ℝ)) ^ 2
          * ∑ u ∈ range (∏ x ∈ T, x), ∑ v ∈ range (∏ x ∈ T, x), H3 T u v := by
    unfold nu3
    rw [sum_H3 T hT, Finset.prod_div_distrib, Finset.prod_pow, Nat.cast_prod]
    ring
  rw [hmain]
  exact hbox

theorem nu3_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ nu3 p := by
  unfold nu3
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  apply div_nonneg _ (pow_pos hp0 2).le
  linarith

theorem nu3_le_one {p : ℕ} (hp : p.Prime) : nu3 p ≤ 1 := by
  unfold nu3
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  rw [div_le_one (pow_pos hp0 2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (by linarith : (1 : ℝ) ≤ p))]

/-- The two-dimensional sieve bound. -/
theorem sieve2 (Z Y n : ℕ) (hZ : 1 ≤ Z) (hn : Odd n) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe Z (u * v * (u + v)) ≤
      (Y : ℝ) ^ 2 * (∏ p ∈ Nat.primesLE Z, (1 - w * nu3 p)
          + esum (Nat.primesLE Z) (fun p => w * nu3 p) n)
        + (2 * (Y : ℝ) * (Z : ℝ) ^ (n - 1) + ((Z : ℝ) ^ (n - 1)) ^ 2)
            * ∑ k ∈ range n, (((Nat.primesLE Z).powersetCard k).card : ℝ) := by
  have hcount : ∀ T ⊆ Nat.primesLE Z, T.card < n →
      |(((Icc 1 Y ×ˢ Icc 1 Y).filter
            (fun ω : ℕ × ℕ => ∀ p ∈ T, p ∣ ω.1 * ω.2 * (ω.1 + ω.2))).card : ℝ)
        - (Y : ℝ) ^ 2 * ∏ p ∈ T, nu3 p|
        ≤ 2 * (Y : ℝ) * (Z : ℝ) ^ (n - 1) + ((Z : ℝ) ^ (n - 1)) ^ 2 := by
    intro T hT hcard
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hT hp)
    have e1 : ∑ ω ∈ Icc 1 Y ×ˢ Icc 1 Y,
          (if ∀ p ∈ T, p ∣ ω.1 * ω.2 * (ω.1 + ω.2) then (1 : ℝ) else 0)
        = (((Icc 1 Y ×ˢ Icc 1 Y).filter
            (fun ω : ℕ × ℕ => ∀ p ∈ T, p ∣ ω.1 * ω.2 * (ω.1 + ω.2))).card : ℝ) := by
      rw [Finset.sum_boole]
    have e2 : ∑ ω ∈ Icc 1 Y ×ˢ Icc 1 Y,
          (if ∀ p ∈ T, p ∣ ω.1 * ω.2 * (ω.1 + ω.2) then (1 : ℝ) else 0)
        = ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, H3 T u v := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact (H3_eq_ite T u v).symm
    rw [← e1, e2]
    have hb := box_count_H3 T hTp Y
    have hZR : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
    have hq : ((∏ x ∈ T, x : ℕ) : ℝ) ≤ (Z : ℝ) ^ (n - 1) := by
      calc ((∏ x ∈ T, x : ℕ) : ℝ) = ∏ x ∈ T, (x : ℝ) := Nat.cast_prod _ _
        _ ≤ ∏ _x ∈ T, (Z : ℝ) := by
            refine Finset.prod_le_prod (fun x _ => Nat.cast_nonneg x) (fun x hx => ?_)
            exact_mod_cast (Nat.mem_primesLE.mp (hT hx)).1
        _ = (Z : ℝ) ^ T.card := Finset.prod_const _
        _ ≤ (Z : ℝ) ^ (n - 1) := pow_le_pow_right₀ hZR (by omega)
    have hq0 : (0 : ℝ) ≤ ((∏ x ∈ T, x : ℕ) : ℝ) := Nat.cast_nonneg _
    have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    refine hb.trans ?_
    have h1 : 2 * (Y : ℝ) * ((∏ x ∈ T, x : ℕ) : ℝ) ≤ 2 * (Y : ℝ) * (Z : ℝ) ^ (n - 1) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 : (((∏ x ∈ T, x : ℕ) : ℝ)) ^ 2 ≤ ((Z : ℝ) ^ (n - 1)) ^ 2 :=
      pow_le_pow_left₀ hq0 hq 2
    linarith
  have h := abstract_sieve (Icc 1 Y ×ˢ Icc 1 Y) (Nat.primesLE Z)
    (fun p (ω : ℕ × ℕ) => p ∣ ω.1 * ω.2 * (ω.1 + ω.2)) w hw0 hw1 nu3
    (fun p hp => nu3_nonneg (Nat.prime_of_mem_primesLE hp))
    (fun p hp => nu3_le_one (Nat.prime_of_mem_primesLE hp))
    ((Y : ℝ) ^ 2) (2 * (Y : ℝ) * (Z : ℝ) ^ (n - 1) + ((Z : ℝ) ^ (n - 1)) ^ 2)
    (by positivity) n hn hcount
  rw [Finset.sum_product] at h
  exact h

end S302

namespace S302

open Finset

/-
# Sieve bounds at a scale

At scale `s` the sieve uses the primes up to `ZZ s = 2 ^ ii s` and the truncation level
`nn s = 2 (⌊log₂ s⌋ + 1)² + 1`, where `ii s = ⌊s / (4 nn s)⌋`. Then `(ZZ s) ^ (nn s) ≤ 2 ^ (s / 4)`,
so all error terms of the sieve are negligible in boxes of side `≥ 2 ^ s`, while
`log (ZZ s) ≥ s / (48 (log₂ s + 1)²)` keeps almost the full saving `s ^ (-κ w)`.
-/

/- ## Products and sums over primes for a density `ν p = κ / p + O(1 / p²)` -/

theorem prod_sum_bounds (ν : ℕ → ℝ) (κ c : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hν0 : ∀ p : ℕ, p.Prime → 0 ≤ ν p) (hν1 : ∀ p : ℕ, p.Prime → ν p ≤ 1)
    (hup : ∀ p : ℕ, p.Prime → ν p ≤ κ / p)
    (hlo : ∀ p : ℕ, p.Prime → κ / p - c * (1 / ((p : ℝ) - 1) - 1 / p) ≤ ν p) :
    ∃ C₁ : ℝ, ∀ Z : ℕ, 2 ≤ Z → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      ∏ p ∈ Nat.primesLE Z, (1 - w * ν p)
          ≤ Real.exp (-(w * κ) * Real.log (Real.log Z) + C₁) ∧
        ∑ p ∈ Nat.primesLE Z, w * ν p ≤ κ * Real.log (Real.log Z) + C₁ := by
  obtain ⟨Cu, hCu⟩ := mertens_upper
  obtain ⟨Cl, hCl⟩ := mertens_lower
  refine ⟨κ * (|Cu| + |Cl|) + c, ?_⟩
  intro Z hZ w hw0 hw1
  have hpr : ∀ p ∈ Nat.primesLE Z, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hsum_up : ∑ p ∈ Nat.primesLE Z, ν p ≤ κ * (Real.log (Real.log Z) + Cu) := by
    calc ∑ p ∈ Nat.primesLE Z, ν p ≤ ∑ p ∈ Nat.primesLE Z, κ * ((1 : ℝ) / p) := by
          apply Finset.sum_le_sum
          intro p hp
          have h := hup p (hpr p hp)
          rw [mul_one_div]
          exact h
      _ = κ * ∑ p ∈ Nat.primesLE Z, (1 : ℝ) / p := (Finset.mul_sum _ _ _).symm
      _ ≤ κ * (Real.log (Real.log Z) + Cu) := mul_le_mul_of_nonneg_left (hCu Z hZ) hκ
  have hsum_lo : κ * (Real.log (Real.log Z) - Cl) - c ≤ ∑ p ∈ Nat.primesLE Z, ν p := by
    have h1 := sum_primesLE_inv_pred_sub_inv_le_one Z hZ
    calc κ * (Real.log (Real.log Z) - Cl) - c
        ≤ κ * ∑ p ∈ Nat.primesLE Z, (1 : ℝ) / p
            - c * ∑ p ∈ Nat.primesLE Z, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
          have h2 := mul_le_mul_of_nonneg_left (hCl Z hZ) hκ
          have h3 := mul_le_mul_of_nonneg_left h1 hc
          linarith
      _ = ∑ p ∈ Nat.primesLE Z,
            (κ * ((1 : ℝ) / p) - c * ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ p ∈ Nat.primesLE Z, ν p := by
          apply Finset.sum_le_sum
          intro p hp
          have h := hlo p (hpr p hp)
          rw [mul_one_div]
          exact h
  have hν0s : 0 ≤ ∑ p ∈ Nat.primesLE Z, ν p :=
    Finset.sum_nonneg (fun p hp => hν0 p (hpr p hp))
  have habsu := le_abs_self Cu
  have habsl := le_abs_self Cl
  have habsu0 := abs_nonneg Cu
  have habsl0 := abs_nonneg Cl
  constructor
  · have hprod : ∏ p ∈ Nat.primesLE Z, (1 - w * ν p)
        ≤ Real.exp (-(w * ∑ p ∈ Nat.primesLE Z, ν p)) := by
      calc ∏ p ∈ Nat.primesLE Z, (1 - w * ν p)
          ≤ ∏ p ∈ Nat.primesLE Z, Real.exp (-(w * ν p)) := by
            refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
            · have h1 := hν1 p (hpr p hp)
              have h0 := hν0 p (hpr p hp)
              have h2 : w * ν p ≤ 1 * 1 := mul_le_mul hw1 h1 h0 zero_le_one
              linarith
            · have h := Real.add_one_le_exp (-(w * ν p))
              linarith
        _ = Real.exp (∑ p ∈ Nat.primesLE Z, -(w * ν p)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-(w * ∑ p ∈ Nat.primesLE Z, ν p)) := by
            rw [Finset.sum_neg_distrib, Finset.mul_sum]
    refine hprod.trans (Real.exp_le_exp.mpr ?_)
    have h1 : w * (κ * (Real.log (Real.log Z) - Cl) - c) ≤ w * ∑ p ∈ Nat.primesLE Z, ν p :=
      mul_le_mul_of_nonneg_left hsum_lo hw0
    have h2 : w * (κ * Cl + c) ≤ κ * |Cl| + c := by
      have h3 : κ * Cl + c ≤ κ * |Cl| + c := by
        have h := mul_le_mul_of_nonneg_left habsl hκ
        linarith
      have h4 : 0 ≤ κ * |Cl| + c := by positivity
      calc w * (κ * Cl + c) ≤ w * (κ * |Cl| + c) := mul_le_mul_of_nonneg_left h3 hw0
        _ ≤ 1 * (κ * |Cl| + c) := mul_le_mul_of_nonneg_right hw1 h4
        _ = κ * |Cl| + c := one_mul _
    have h5 : 0 ≤ κ * |Cu| := mul_nonneg hκ habsu0
    nlinarith [h1, h2, h5]
  · calc ∑ p ∈ Nat.primesLE Z, w * ν p = w * ∑ p ∈ Nat.primesLE Z, ν p :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 1 * ∑ p ∈ Nat.primesLE Z, ν p := mul_le_mul_of_nonneg_right hw1 hν0s
      _ = ∑ p ∈ Nat.primesLE Z, ν p := one_mul _
      _ ≤ κ * (Real.log (Real.log Z) + Cu) := hsum_up
      _ ≤ κ * Real.log (Real.log Z) + (κ * (|Cu| + |Cl|) + c) := by
          have h1 := mul_le_mul_of_nonneg_left habsu hκ
          have h2 : 0 ≤ κ * |Cl| := mul_nonneg hκ habsl0
          nlinarith [h1, h2]

/- ## The parameters at scale `s` -/

/-- `Lg s = ⌊log₂ s⌋ + 1`, so that `2 ^ (Lg s - 1) ≤ s < 2 ^ Lg s` for `s ≥ 1`. -/
def Lg (s : ℕ) : ℕ := Nat.log 2 s + 1

/-- The (odd) truncation level of the sieve at scale `s`. -/
def nn (s : ℕ) : ℕ := 2 * Lg s ^ 2 + 1

/-- The exponent of the sieving limit at scale `s`. -/
def ii (s : ℕ) : ℕ := s / (4 * nn s)

/-- The sieving limit at scale `s`. -/
def ZZ (s : ℕ) : ℕ := 2 ^ ii s

theorem nn_odd (s : ℕ) : Odd (nn s) := ⟨Lg s ^ 2, rfl⟩

theorem one_le_Lg (s : ℕ) : 1 ≤ Lg s := by
  unfold Lg
  omega

theorem one_le_ZZ (s : ℕ) : 1 ≤ ZZ s := by
  unfold ZZ
  exact Nat.one_le_two_pow

theorem ii_le (s : ℕ) : ii s ≤ s := Nat.div_le_self _ _

theorem ZZ_le (s : ℕ) : ZZ s ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (ii_le s)

theorem two_le_ZZ {s : ℕ} (hi : 1 ≤ ii s) : 2 ≤ ZZ s := by
  unfold ZZ
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ ii s := Nat.pow_le_pow_right (by norm_num) hi

theorem ZZ_pow_nn_le (s : ℕ) : ZZ s ^ nn s ≤ 2 ^ (s / 4) := by
  unfold ZZ
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  unfold ii
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.div_mul_le_self _ _

theorem lt_two_pow_Lg (s : ℕ) : s < 2 ^ Lg s := Nat.lt_pow_succ_log_self (by norm_num) s

theorem two_pow_Lg_le {s : ℕ} (hs : 1 ≤ s) : 2 ^ (Lg s - 1) ≤ s := by
  unfold Lg
  rw [Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 (by omega)

theorem pos_of_one_le_ii {s : ℕ} (hi : 1 ≤ ii s) : 1 ≤ s := by
  by_contra h
  have h0 : s = 0 := by omega
  rw [h0] at hi
  simp [ii] at hi

theorem eight_mul_sq_le_two_pow (m : ℕ) (hm : 10 ≤ m) : 8 * (m + 1) ^ 2 + 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    have h3 : 10 * 10 ≤ m * m := Nat.mul_le_mul hm hm
    rw [h2]
    nlinarith [ih, hm, h3]

theorem one_le_ii {s : ℕ} (hL : 10 ≤ Nat.log 2 s) : 1 ≤ ii s := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp at hL
  have h1 : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 hs
  have h2 := eight_mul_sq_le_two_pow (Nat.log 2 s) hL
  have h3 : 4 * nn s ≤ s := by
    unfold nn Lg
    linarith
  have h4 : 0 < 4 * nn s := by
    unfold nn
    positivity
  unfold ii
  exact (Nat.le_div_iff_mul_le h4).mpr (by omega)

/- ## Real estimates for the parameters -/

theorem exp_two_le : Real.exp 2 ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h3 := Real.exp_pos 1
  rw [h2]
  nlinarith

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_two_lt_d9
  linarith

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

theorem log_le_Lg {s : ℕ} (hs : 1 ≤ s) : Real.log s ≤ Lg s := by
  have h1 : (s : ℝ) ≤ (2 : ℝ) ^ Lg s := by exact_mod_cast (lt_two_pow_Lg s).le
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h2 : Real.log s ≤ Real.log ((2 : ℝ) ^ Lg s) := Real.log_le_log hs0 h1
  rw [Real.log_pow] at h2
  have h4 : (0 : ℝ) ≤ Lg s := Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_left log_two_le_one h4
  linarith

theorem Lg_le {s : ℕ} (hs : 1 ≤ s) : (Lg s : ℝ) ≤ 2 * Real.log s + 1 := by
  have h1 : ((2 : ℝ) ^ (Lg s - 1)) ≤ (s : ℝ) := by exact_mod_cast two_pow_Lg_le hs
  have h2 : Real.log ((2 : ℝ) ^ (Lg s - 1)) ≤ Real.log s := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h4 : ((Lg s - 1 : ℕ) : ℝ) = (Lg s : ℝ) - 1 := Nat.cast_pred (one_le_Lg s)
  rw [h4] at h2
  have h5 : (0 : ℝ) ≤ (Lg s : ℝ) - 1 := by
    have h : (1 : ℝ) ≤ Lg s := by exact_mod_cast one_le_Lg s
    linarith
  have h6 := mul_le_mul_of_nonneg_left half_le_log_two h5
  linarith

theorem Lg_le_rpow (ε : ℝ) (hε : 0 < ε) (s : ℕ) (hs : 1 ≤ s) :
    (Lg s : ℝ) ≤ (2 / ε + 1) * (s : ℝ) ^ ε := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 := Lg_le hs
  have h2 : Real.log s ≤ (s : ℝ) ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have h3 : (1 : ℝ) ≤ (s : ℝ) ^ ε := Real.one_le_rpow hs1 hε.le
  have h4 : (2 / ε + 1) * (s : ℝ) ^ ε = 2 * ((s : ℝ) ^ ε / ε) + (s : ℝ) ^ ε := by ring
  rw [h4]
  linarith

theorem Lg_pow_le (γ : ℝ) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 1 ≤ s → (48 * (Lg s : ℝ) ^ 2) ^ 3 ≤ c * (s : ℝ) ^ γ := by
  have hε : 0 < γ / 6 := by positivity
  refine ⟨48 ^ 3 * (2 / (γ / 6) + 1) ^ 6, by positivity, ?_⟩
  intro s hs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 := Lg_le_rpow (γ / 6) hε s hs
  have hL0 : (0 : ℝ) ≤ Lg s := Nat.cast_nonneg _
  have h2 : (Lg s : ℝ) ^ 6 ≤ ((2 / (γ / 6) + 1) * (s : ℝ) ^ (γ / 6)) ^ 6 :=
    pow_le_pow_left₀ hL0 h1 6
  have h3 : ((s : ℝ) ^ (γ / 6)) ^ 6 = (s : ℝ) ^ γ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    congr 1
    push_cast
    ring
  calc (48 * (Lg s : ℝ) ^ 2) ^ 3 = 48 ^ 3 * (Lg s : ℝ) ^ 6 := by ring
    _ ≤ 48 ^ 3 * ((2 / (γ / 6) + 1) * (s : ℝ) ^ (γ / 6)) ^ 6 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 48 ^ 3 * (2 / (γ / 6) + 1) ^ 6 * ((s : ℝ) ^ (γ / 6)) ^ 6 := by ring
    _ = 48 ^ 3 * (2 / (γ / 6) + 1) ^ 6 * (s : ℝ) ^ γ := by rw [h3]

theorem log_ZZ_eq (s : ℕ) : Real.log (ZZ s) = (ii s : ℝ) * Real.log 2 := by
  unfold ZZ
  push_cast
  rw [Real.log_pow]

/-- `log (ZZ s) ≥ s / (48 (Lg s)²)` once `ii s ≥ 1`. -/
theorem log_ZZ_ge {s : ℕ} (hi : 1 ≤ ii s) :
    (s : ℝ) / (48 * (Lg s : ℝ) ^ 2) ≤ Real.log (ZZ s) := by
  have hLR : (1 : ℝ) ≤ Lg s := by exact_mod_cast one_le_Lg s
  have hL2 : (1 : ℝ) ≤ (Lg s : ℝ) ^ 2 := one_le_pow₀ hLR
  have hn0 : 0 < 4 * nn s := by
    unfold nn
    positivity
  have h1 : s < 4 * nn s * (ii s + 1) := Nat.lt_mul_div_succ s hn0
  have h2 : (s : ℝ) < 4 * (2 * (Lg s : ℝ) ^ 2 + 1) * ((ii s : ℝ) + 1) := by
    have h : (s : ℝ) < ((4 * nn s * (ii s + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    unfold nn at h
    push_cast at h
    exact h
  have hiR : (1 : ℝ) ≤ ii s := by exact_mod_cast hi
  have hA : 2 * (Lg s : ℝ) ^ 2 + 1 ≤ 3 * (Lg s : ℝ) ^ 2 := by linarith
  have hB : (ii s : ℝ) + 1 ≤ 2 * (ii s : ℝ) := by linarith
  have hC : 4 * (2 * (Lg s : ℝ) ^ 2 + 1) * ((ii s : ℝ) + 1)
      ≤ 4 * (3 * (Lg s : ℝ) ^ 2) * (2 * (ii s : ℝ)) := by gcongr
  have h4 : (s : ℝ) ≤ 24 * (Lg s : ℝ) ^ 2 * (ii s : ℝ) := by
    have h : 4 * (3 * (Lg s : ℝ) ^ 2) * (2 * (ii s : ℝ)) = 24 * (Lg s : ℝ) ^ 2 * (ii s : ℝ) := by
      ring
    linarith
  have h6 : (ii s : ℝ) * (1 / 2) * (48 * (Lg s : ℝ) ^ 2)
      ≤ (ii s : ℝ) * Real.log 2 * (48 * (Lg s : ℝ) ^ 2) := by
    have h := half_le_log_two
    gcongr
  have hpos : (0 : ℝ) < 48 * (Lg s : ℝ) ^ 2 := by linarith
  rw [log_ZZ_eq, div_le_iff₀ hpos]
  have h7 : (ii s : ℝ) * (1 / 2) * (48 * (Lg s : ℝ) ^ 2) = 24 * (Lg s : ℝ) ^ 2 * (ii s : ℝ) := by
    ring
  linarith

/-- The main term at scale `s`. -/
theorem exp_neg_loglog_le {s : ℕ} (hi : 1 ≤ ii s) (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a ≤ 3) :
    Real.exp (-a * Real.log (Real.log (ZZ s))) ≤ (48 * (Lg s : ℝ) ^ 2) ^ 3 * (s : ℝ) ^ (-a) := by
  have hs : 1 ≤ s := pos_of_one_le_ii hi
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hLR : (1 : ℝ) ≤ Lg s := by exact_mod_cast one_le_Lg s
  have hL2 : (1 : ℝ) ≤ (Lg s : ℝ) ^ 2 := one_le_pow₀ hLR
  have hB1 : (1 : ℝ) ≤ 48 * (Lg s : ℝ) ^ 2 := by linarith
  have hB0 : (0 : ℝ) < 48 * (Lg s : ℝ) ^ 2 := by linarith
  have hx := log_ZZ_ge hi
  have hx0 : 0 < (s : ℝ) / (48 * (Lg s : ℝ) ^ 2) := div_pos hs0 hB0
  have h1 : Real.log ((s : ℝ) / (48 * (Lg s : ℝ) ^ 2)) ≤ Real.log (Real.log (ZZ s)) :=
    Real.log_le_log hx0 hx
  rw [Real.log_div hs0.ne' hB0.ne'] at h1
  have hlogB : 0 ≤ Real.log (48 * (Lg s : ℝ) ^ 2) := Real.log_nonneg hB1
  have h2 : -a * Real.log (Real.log (ZZ s))
      ≤ Real.log s * (-a) + ((3 : ℕ) : ℝ) * Real.log (48 * (Lg s : ℝ) ^ 2) := by
    have h3 := mul_le_mul_of_nonneg_left h1 ha0
    have h4 := mul_le_mul_of_nonneg_right ha3 hlogB
    push_cast
    linarith
  calc Real.exp (-a * Real.log (Real.log (ZZ s)))
      ≤ Real.exp (Real.log s * (-a) + ((3 : ℕ) : ℝ) * Real.log (48 * (Lg s : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr h2
    _ = Real.exp (Real.log s * (-a))
          * Real.exp (((3 : ℕ) : ℝ) * Real.log (48 * (Lg s : ℝ) ^ 2)) := Real.exp_add _ _
    _ = (s : ℝ) ^ (-a) * (48 * (Lg s : ℝ) ^ 2) ^ 3 := by
        rw [← Real.rpow_def_of_pos hs0, Real.exp_nat_mul, Real.exp_log hB0]
    _ = (48 * (Lg s : ℝ) ^ 2) ^ 3 * (s : ℝ) ^ (-a) := mul_comm _ _

/-- The tail term at scale `s`. -/
theorem exp_neg_nn_le {s : ℕ} (hs : 1 ≤ s) : Real.exp (-(nn s : ℝ)) ≤ 1 / (s : ℝ) ^ 2 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : (s : ℝ) ≤ Real.exp (Lg s) := by
    have h2 : (s : ℝ) ≤ (2 : ℝ) ^ Lg s := by exact_mod_cast (lt_two_pow_Lg s).le
    have h3 : (2 : ℝ) ^ Lg s ≤ Real.exp 1 ^ Lg s := by
      apply pow_le_pow_left₀ (by norm_num)
      have h := Real.exp_one_gt_d9
      linarith
    have h4 : Real.exp 1 ^ Lg s = Real.exp (Lg s) := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  have h5 : (s : ℝ) ^ 2 ≤ Real.exp (nn s) := by
    calc (s : ℝ) ^ 2 ≤ Real.exp (Lg s) ^ 2 := pow_le_pow_left₀ hs0.le h1 2
      _ = Real.exp (2 * (Lg s : ℝ)) := by
          rw [← Real.exp_nat_mul]
          norm_num
      _ ≤ Real.exp (nn s) := by
          apply Real.exp_le_exp.mpr
          have h : 2 * Lg s ≤ nn s := by
            have h' := Nat.le_self_pow (two_ne_zero) (Lg s)
            unfold nn
            omega
          exact_mod_cast h
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos hs0 2) h5

theorem one_div_sq_le_rpow {s : ℕ} (hs : 1 ≤ s) (a : ℝ) (ha2 : a ≤ 2) :
    1 / (s : ℝ) ^ 2 ≤ (s : ℝ) ^ (-a) := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have h1 : (s : ℝ) ^ (-(2 : ℝ)) ≤ (s : ℝ) ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have h2 : (s : ℝ) ^ (-(2 : ℝ)) = 1 / (s : ℝ) ^ 2 := by
    rw [Real.rpow_neg hs0, Real.rpow_two, one_div]
  rw [← h2]
  exact h1

/-- The truncation level is large enough for the tail bound of the sieve. -/
theorem exp_two_mul_le_nn {s : ℕ} (hi : 1 ≤ ii s) (κ C₁ : ℝ) (hκ0 : 0 ≤ κ) (hκ3 : κ ≤ 3)
    (hL : 12 + 4 * |C₁| ≤ (Lg s : ℝ)) :
    Real.exp 2 * (κ * Real.log (Real.log (ZZ s)) + C₁) ≤ nn s := by
  have hs : 1 ≤ s := pos_of_one_le_ii hi
  have hiR : (1 : ℝ) ≤ ii s := by exact_mod_cast hi
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hZpos : 0 < Real.log (ZZ s) := by
    rw [log_ZZ_eq]
    positivity
  have hZle : Real.log (ZZ s) ≤ s := by
    rw [log_ZZ_eq]
    have h1 : (ii s : ℝ) ≤ s := by exact_mod_cast ii_le s
    have h2 := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg (ii s) : (0 : ℝ) ≤ ii s)
    linarith
  have hx : Real.log (Real.log (ZZ s)) ≤ Lg s :=
    (Real.log_le_log hZpos hZle).trans (log_le_Lg hs)
  have hL0 : (0 : ℝ) ≤ Lg s := Nat.cast_nonneg _
  have hκx : κ * Real.log (Real.log (ZZ s)) ≤ 3 * (Lg s : ℝ) := by
    rcases le_total 0 (Real.log (Real.log (ZZ s))) with h | h
    · have h1 := mul_le_mul_of_nonneg_right hκ3 h
      linarith
    · have h1 := mul_nonneg hκ0 (neg_nonneg.mpr h)
      linarith
  have habs := le_abs_self C₁
  have habs0 := abs_nonneg C₁
  have hn : (nn s : ℝ) = 2 * (Lg s : ℝ) ^ 2 + 1 := by
    unfold nn
    push_cast
    ring
  have h8 := exp_two_le
  have hpos := Real.exp_pos 2
  rw [hn]
  rcases le_total (κ * Real.log (Real.log (ZZ s)) + C₁) 0 with hneg | hneg
  · have h : Real.exp 2 * (κ * Real.log (Real.log (ZZ s)) + C₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le hneg
    have h' := sq_nonneg (Lg s : ℝ)
    linarith
  · have h1 : Real.exp 2 * (κ * Real.log (Real.log (ZZ s)) + C₁)
        ≤ 8 * (3 * (Lg s : ℝ) + |C₁|) := by
      calc Real.exp 2 * (κ * Real.log (Real.log (ZZ s)) + C₁)
          ≤ 8 * (κ * Real.log (Real.log (ZZ s)) + C₁) := mul_le_mul_of_nonneg_right h8 hneg
        _ ≤ 8 * (3 * (Lg s : ℝ) + |C₁|) := by linarith
    have h2 : (12 + 4 * |C₁|) * (Lg s : ℝ) ≤ (Lg s : ℝ) * (Lg s : ℝ) :=
      mul_le_mul_of_nonneg_right hL hL0
    have h3 : (1 : ℝ) ≤ Lg s := by linarith
    have h4 : 4 * |C₁| * 1 ≤ 4 * |C₁| * (Lg s : ℝ) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith [h1, h2, h4]

/-- All requirements at scale `s`, for `s` large. -/
theorem scale_bound (κ w γ C₁ : ℝ) (hκ0 : 0 ≤ κ) (hκ3 : κ ≤ 3) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hγ : 0 < γ) (ha2 : κ * w - γ ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
      1 ≤ ii s ∧
      Real.exp 2 * (κ * Real.log (Real.log (ZZ s)) + C₁) ≤ nn s ∧
      Real.exp (-(w * κ) * Real.log (Real.log (ZZ s)) + C₁) + Real.exp (-(nn s : ℝ))
          + 48 / (s : ℝ) ^ 2 ≤ C * (s : ℝ) ^ (-(κ * w - γ)) := by
  obtain ⟨c, hc0, hc⟩ := Lg_pow_le γ hγ
  refine ⟨Real.exp C₁ * c + 49, by positivity, 2 ^ (max 10 ⌈12 + 4 * |C₁|⌉₊),
    Nat.one_le_two_pow, ?_⟩
  intro s hs
  have hlog : max 10 ⌈12 + 4 * |C₁|⌉₊ ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by norm_num) hs
  have h10 : 10 ≤ Nat.log 2 s := le_trans (le_max_left _ _) hlog
  have hi : 1 ≤ ii s := one_le_ii h10
  have hs1 : 1 ≤ s := pos_of_one_le_ii hi
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hLg : 12 + 4 * |C₁| ≤ (Lg s : ℝ) := by
    have h1 : 12 + 4 * |C₁| ≤ (⌈12 + 4 * |C₁|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈12 + 4 * |C₁|⌉₊ ≤ Lg s := by
      have h := le_trans (le_max_right 10 ⌈12 + 4 * |C₁|⌉₊) hlog
      unfold Lg
      omega
    have h3 : (⌈12 + 4 * |C₁|⌉₊ : ℝ) ≤ (Lg s : ℝ) := by exact_mod_cast h2
    linarith
  refine ⟨hi, exp_two_mul_le_nn hi κ C₁ hκ0 hκ3 hLg, ?_⟩
  have ha : 0 ≤ w * κ := mul_nonneg hw0 hκ0
  have ha3 : w * κ ≤ 3 := by
    have h := mul_le_mul hw1 hκ3 hκ0 zero_le_one
    linarith
  have hmain : Real.exp (-(w * κ) * Real.log (Real.log (ZZ s)) + C₁)
      ≤ Real.exp C₁ * c * (s : ℝ) ^ (-(κ * w - γ)) := by
    have h1 := exp_neg_loglog_le hi (w * κ) ha ha3
    have h2 := hc s hs1
    have hpow : (s : ℝ) ^ γ * (s : ℝ) ^ (-(w * κ)) = (s : ℝ) ^ (-(κ * w - γ)) := by
      rw [← Real.rpow_add hs0]
      congr 1
      ring
    have hrp : 0 ≤ (s : ℝ) ^ (-(w * κ)) := (Real.rpow_pos_of_pos hs0 _).le
    calc Real.exp (-(w * κ) * Real.log (Real.log (ZZ s)) + C₁)
        = Real.exp C₁ * Real.exp (-(w * κ) * Real.log (Real.log (ZZ s))) := by
          rw [← Real.exp_add, add_comm C₁]
      _ ≤ Real.exp C₁ * ((48 * (Lg s : ℝ) ^ 2) ^ 3 * (s : ℝ) ^ (-(w * κ))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp C₁ * (c * (s : ℝ) ^ γ * (s : ℝ) ^ (-(w * κ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hrp) (Real.exp_pos _).le
      _ = Real.exp C₁ * c * (s : ℝ) ^ (-(κ * w - γ)) := by
          rw [← hpow]
          ring
  have htail := exp_neg_nn_le hs1
  have hsq := one_div_sq_le_rpow hs1 (κ * w - γ) ha2
  have h48 : 48 / (s : ℝ) ^ 2 = 48 * (1 / (s : ℝ) ^ 2) := by ring
  rw [h48]
  nlinarith [hmain, htail, hsq]

/- ## Error terms -/

theorem W_ge_one (s : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ (s / 4) := one_le_pow₀ (by norm_num)

theorem le_four_mul_W (s : ℕ) : (s : ℝ) ≤ 4 * (2 : ℝ) ^ (s / 4) := by
  have h1 : ∀ k : ℕ, k < 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  have h2 : s < 4 * 2 ^ (s / 4) := by
    have h := h1 (s / 4)
    omega
  exact_mod_cast h2.le

theorem W_pow_four_le (s : ℕ) : ((2 : ℝ) ^ (s / 4)) ^ 4 ≤ (2 : ℝ) ^ s := by
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Error term of the one-dimensional sieve. -/
theorem err1_le (D W T s : ℝ) (hs : 0 < s) (hW1 : 1 ≤ W) (hsW : s ≤ 4 * W) (hWD : W ^ 4 ≤ D)
    (hT : T ≤ W) : T ≤ D * (48 / s ^ 2) := by
  have hW0 : 0 < W := by linarith
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  have h3 : s ^ 2 ≤ 16 * W ^ 2 := by
    have h := pow_le_pow_left₀ hs.le hsW 2
    nlinarith [h]
  have h4 : W * s ^ 2 ≤ 48 * D := by
    have h5 : W * s ^ 2 ≤ W * (16 * W ^ 2) := mul_le_mul_of_nonneg_left h3 hW0.le
    have h6 : W ^ 3 ≤ W ^ 4 := pow_le_pow_right₀ hW1 (by norm_num)
    have h7 : 0 ≤ W ^ 4 := pow_nonneg hW0.le 4
    nlinarith [h5, h6, h7, hWD]
  rw [show D * (48 / s ^ 2) = 48 * D / s ^ 2 by ring, le_div_iff₀ hs2]
  calc T * s ^ 2 ≤ W * s ^ 2 := mul_le_mul_of_nonneg_right hT hs2.le
    _ ≤ 48 * D := h4

/-- Error term of the two-dimensional sieve. -/
theorem err2_le (Y W Q T s : ℝ) (hs : 0 < s) (hW1 : 1 ≤ W) (hsW : s ≤ 4 * W) (hWY : W ^ 4 ≤ Y)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ W) (hT0 : 0 ≤ T) (hT : T ≤ W) :
    (2 * Y * Q + Q ^ 2) * T ≤ Y ^ 2 * (48 / s ^ 2) := by
  have hW0 : 0 < W := by linarith
  have hY0 : 0 ≤ Y := le_trans (pow_nonneg hW0.le 4) hWY
  have hWleY : W ≤ Y := le_trans (le_self_pow₀ hW1 (by norm_num)) hWY
  have h1 : (2 * Y * Q + Q ^ 2) * T ≤ (2 * Y * W + W ^ 2) * W := by
    have hA : 2 * Y * Q + Q ^ 2 ≤ 2 * Y * W + W ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 2 * Y)
      have h' := pow_le_pow_left₀ hQ0 hQ 2
      linarith
    exact mul_le_mul hA hT hT0 (by positivity)
  have h2 : (2 * Y * W + W ^ 2) * W ≤ 3 * Y * W ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hWleY (sq_nonneg W)
    nlinarith [h]
  have h3 : s ^ 2 ≤ 16 * W ^ 2 := by
    have h := pow_le_pow_left₀ hs.le hsW 2
    nlinarith [h]
  have h4 : 3 * Y * W ^ 2 * s ^ 2 ≤ 48 * Y ^ 2 := by
    have h5 : 3 * Y * W ^ 2 * s ^ 2 ≤ 3 * Y * W ^ 2 * (16 * W ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : Y * W ^ 4 ≤ Y * Y := mul_le_mul_of_nonneg_left hWY hY0
    nlinarith [h5, h6]
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  rw [show Y ^ 2 * (48 / s ^ 2) = 48 * Y ^ 2 / s ^ 2 by ring, le_div_iff₀ hs2]
  calc (2 * Y * Q + Q ^ 2) * T * s ^ 2 ≤ 3 * Y * W ^ 2 * s ^ 2 :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hs2.le
    _ ≤ 48 * Y ^ 2 := h4

/- ## The density of the two-dimensional sieve -/

theorem inv_sq_le (x : ℝ) (hx : 2 ≤ x) : 1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  rw [div_sub_div _ _ hx1.ne' hx0.ne', div_le_div_iff₀ (pow_pos hx0 2) (mul_pos hx1 hx0)]
  nlinarith [hx0]

theorem nu3_eq {p : ℕ} (hp : 0 < (p : ℝ)) : nu3 p = 3 / (p : ℝ) - 2 / (p : ℝ) ^ 2 := by
  unfold nu3
  rw [sub_div]
  congr 1
  rw [pow_two, mul_div_mul_right _ _ hp.ne']

theorem nu3_le_div {p : ℕ} (hp : p.Prime) : nu3 p ≤ 3 / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [nu3_eq hp0]
  have h : 0 ≤ 2 / (p : ℝ) ^ 2 := by positivity
  linarith

theorem nu3_ge {p : ℕ} (hp : p.Prime) :
    3 / (p : ℝ) - 2 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ nu3 p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [nu3_eq hp0]
  have h := inv_sq_le (p : ℝ) hp2
  have h2 : 2 / (p : ℝ) ^ 2 = 2 * (1 / (p : ℝ) ^ 2) := by ring
  rw [h2]
  linarith

/- ## The packaged bounds -/

/-- One-dimensional sieve at scale `s`: a saving `s ^ (-(w - γ))`. -/
theorem sieve1_scale (w γ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hγ : 0 < γ) (ha0 : 0 ≤ w - γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ D : ℕ, 2 ^ s ≤ D →
      ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe (ZZ s) d ≤ C * (D : ℝ) * (s : ℝ) ^ (-(w - γ)) := by
  obtain ⟨C₁, hC₁⟩ := prod_sum_bounds (fun p => 1 / (p : ℝ)) 1 0 (by norm_num) (by norm_num)
    (fun p _ => one_div_nonneg.mpr (Nat.cast_nonneg p))
    (fun p hp => by
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
      show 1 / (p : ℝ) ≤ 1
      rw [div_le_one (by linarith)]
      exact h1)
    (fun p _ => le_refl _)
    (fun p _ => by
      show 1 / (p : ℝ) - 0 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 / (p : ℝ)
      rw [zero_mul, sub_zero])
  obtain ⟨C, hC0, s₀, hs₀, hsc⟩ :=
    scale_bound 1 w γ C₁ (by norm_num) (by norm_num) hw0 hw1 hγ (by linarith)
  have hs₀R : (1 : ℝ) ≤ s₀ := by exact_mod_cast hs₀
  have hpow0 : 0 ≤ (s₀ : ℝ) ^ (w - γ) := Real.rpow_nonneg (by linarith) _
  refine ⟨C + (s₀ : ℝ) ^ (w - γ), by linarith, ?_⟩
  intro s hs D hD
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hrp : 0 < (s : ℝ) ^ (-(w - γ)) := Real.rpow_pos_of_pos hs0 _
  rcases le_total s₀ s with hss | hss
  · obtain ⟨hi, hb, hc⟩ := hsc s hss
    have e : (1 : ℝ) * w - γ = w - γ := by ring
    rw [e] at hc
    have hZ2 : 2 ≤ ZZ s := two_le_ZZ hi
    obtain ⟨hP, hΛ⟩ := hC₁ (ZZ s) hZ2 w hw0 hw1
    have hsieve := sieve1 (ZZ s) D (nn s) (nn_odd s) w hw0 hw1
    have hy0 : ∀ p ∈ Nat.primesLE (ZZ s), 0 ≤ w * (1 / (p : ℝ)) :=
      fun p _ => mul_nonneg hw0 (one_div_nonneg.mpr (Nat.cast_nonneg p))
    have htail : esum (Nat.primesLE (ZZ s)) (fun p => w * (1 / (p : ℝ))) (nn s)
        ≤ Real.exp (-(nn s : ℝ)) := by
      refine (esum_le_pow_div_factorial _ _ hy0 (nn s)).trans ?_
      apply pow_div_factorial_le_exp_neg (Finset.sum_nonneg hy0)
      calc Real.exp 2 * ∑ p ∈ Nat.primesLE (ZZ s), w * (1 / (p : ℝ))
          ≤ Real.exp 2 * (1 * Real.log (Real.log (ZZ s)) + C₁) :=
            mul_le_mul_of_nonneg_left hΛ (Real.exp_pos 2).le
        _ ≤ nn s := hb
    have hT := sum_card_powersetCard_le (ZZ s) (nn s) hZ2
    have hZW : ((ZZ s : ℕ) : ℝ) ^ nn s ≤ (2 : ℝ) ^ (s / 4) := by
      exact_mod_cast ZZ_pow_nn_le s
    have hWD : ((2 : ℝ) ^ (s / 4)) ^ 4 ≤ (D : ℝ) := by
      have h1 := W_pow_four_le s
      have h2 : (2 : ℝ) ^ s ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    have herr := err1_le (D : ℝ) ((2 : ℝ) ^ (s / 4))
      (∑ k ∈ range (nn s), (((Nat.primesLE (ZZ s)).powersetCard k).card : ℝ)) (s : ℝ)
      hs0 (W_ge_one s) (le_four_mul_W s) hWD (hT.trans hZW)
    calc ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe (ZZ s) d
        ≤ (D : ℝ) * (∏ p ∈ Nat.primesLE (ZZ s), (1 - w * (1 / (p : ℝ)))
              + esum (Nat.primesLE (ZZ s)) (fun p => w * (1 / (p : ℝ))) (nn s))
            + ∑ k ∈ range (nn s), (((Nat.primesLE (ZZ s)).powersetCard k).card : ℝ) := hsieve
      _ ≤ (D : ℝ) * (Real.exp (-(w * 1) * Real.log (Real.log (ZZ s)) + C₁)
              + Real.exp (-(nn s : ℝ))) + (D : ℝ) * (48 / (s : ℝ) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left (add_le_add hP htail) hD0
          linarith
      _ = (D : ℝ) * (Real.exp (-(w * 1) * Real.log (Real.log (ZZ s)) + C₁)
              + Real.exp (-(nn s : ℝ)) + 48 / (s : ℝ) ^ 2) := by ring
      _ ≤ (D : ℝ) * (C * (s : ℝ) ^ (-(w - γ))) := mul_le_mul_of_nonneg_left hc hD0
      _ ≤ (C + (s₀ : ℝ) ^ (w - γ)) * (D : ℝ) * (s : ℝ) ^ (-(w - γ)) := by
          have h2 : 0 ≤ (s₀ : ℝ) ^ (w - γ) * ((D : ℝ) * (s : ℝ) ^ (-(w - γ))) :=
            mul_nonneg hpow0 (mul_nonneg hD0 hrp.le)
          nlinarith [h2]
  · have htriv : ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe (ZZ s) d ≤ (D : ℝ) := by
      calc ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe (ZZ s) d ≤ ∑ d ∈ Icc 1 D, (1 : ℝ) :=
            Finset.sum_le_sum (fun d _ => pow_le_one₀ (by linarith) (by linarith))
        _ = (D : ℝ) := by simp
    have hone : 1 ≤ (s₀ : ℝ) ^ (w - γ) * (s : ℝ) ^ (-(w - γ)) := by
      have hsle : (s : ℝ) ≤ s₀ := by exact_mod_cast hss
      have h1 : (s : ℝ) ^ (w - γ) ≤ (s₀ : ℝ) ^ (w - γ) := Real.rpow_le_rpow hs0.le hsle ha0
      have h2 : 0 < (s : ℝ) ^ (w - γ) := Real.rpow_pos_of_pos hs0 _
      rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, le_div_iff₀ h2]
      linarith
    calc ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe (ZZ s) d ≤ (D : ℝ) := htriv
      _ ≤ (C + (s₀ : ℝ) ^ (w - γ)) * (D : ℝ) * (s : ℝ) ^ (-(w - γ)) := by
          have h3 := mul_le_mul_of_nonneg_left hone hD0
          have h4 : 0 ≤ C * ((D : ℝ) * (s : ℝ) ^ (-(w - γ))) :=
            mul_nonneg hC0.le (mul_nonneg hD0 hrp.le)
          nlinarith [h3, h4]

/-- Two-dimensional sieve at scale `s`: a saving `s ^ (-(3 w - γ))`. -/
theorem sieve2_scale (w γ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hγ : 0 < γ)
    (ha0 : 0 ≤ 3 * w - γ) (ha2 : 3 * w - γ ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ Y : ℕ, 2 ^ s ≤ Y →
      ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe (ZZ s) (u * v * (u + v))
        ≤ C * (Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * w - γ)) := by
  obtain ⟨C₁, hC₁⟩ := prod_sum_bounds nu3 3 2 (by norm_num) (by norm_num)
    (fun p hp => nu3_nonneg hp) (fun p hp => nu3_le_one hp)
    (fun p hp => nu3_le_div hp) (fun p hp => nu3_ge hp)
  obtain ⟨C, hC0, s₀, hs₀, hsc⟩ :=
    scale_bound 3 w γ C₁ (by norm_num) (by norm_num) hw0 hw1 hγ ha2
  have hs₀R : (1 : ℝ) ≤ s₀ := by exact_mod_cast hs₀
  have hpow0 : 0 ≤ (s₀ : ℝ) ^ (3 * w - γ) := Real.rpow_nonneg (by linarith) _
  refine ⟨C + (s₀ : ℝ) ^ (3 * w - γ), by linarith, ?_⟩
  intro s hs Y hY
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  have hY2 : (0 : ℝ) ≤ (Y : ℝ) ^ 2 := by positivity
  have hrp : 0 < (s : ℝ) ^ (-(3 * w - γ)) := Real.rpow_pos_of_pos hs0 _
  rcases le_total s₀ s with hss | hss
  · obtain ⟨hi, hb, hc⟩ := hsc s hss
    have hZ2 : 2 ≤ ZZ s := two_le_ZZ hi
    obtain ⟨hP, hΛ⟩ := hC₁ (ZZ s) hZ2 w hw0 hw1
    have hsieve := sieve2 (ZZ s) Y (nn s) (one_le_ZZ s) (nn_odd s) w hw0 hw1
    have hy0 : ∀ p ∈ Nat.primesLE (ZZ s), 0 ≤ w * nu3 p :=
      fun p hp => mul_nonneg hw0 (nu3_nonneg (Nat.prime_of_mem_primesLE hp))
    have htail : esum (Nat.primesLE (ZZ s)) (fun p => w * nu3 p) (nn s)
        ≤ Real.exp (-(nn s : ℝ)) := by
      refine (esum_le_pow_div_factorial _ _ hy0 (nn s)).trans ?_
      apply pow_div_factorial_le_exp_neg (Finset.sum_nonneg hy0)
      calc Real.exp 2 * ∑ p ∈ Nat.primesLE (ZZ s), w * nu3 p
          ≤ Real.exp 2 * (3 * Real.log (Real.log (ZZ s)) + C₁) :=
            mul_le_mul_of_nonneg_left hΛ (Real.exp_pos 2).le
        _ ≤ nn s := hb
    have hT := sum_card_powersetCard_le (ZZ s) (nn s) hZ2
    have hT0 : (0 : ℝ) ≤ ∑ k ∈ range (nn s), (((Nat.primesLE (ZZ s)).powersetCard k).card : ℝ) :=
      Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _)
    have hZR : (1 : ℝ) ≤ ZZ s := by exact_mod_cast one_le_ZZ s
    have hZW : ((ZZ s : ℕ) : ℝ) ^ nn s ≤ (2 : ℝ) ^ (s / 4) := by
      exact_mod_cast ZZ_pow_nn_le s
    have hQ : ((ZZ s : ℕ) : ℝ) ^ (nn s - 1) ≤ (2 : ℝ) ^ (s / 4) :=
      (pow_le_pow_right₀ hZR (Nat.sub_le _ _)).trans hZW
    have hQ0 : (0 : ℝ) ≤ ((ZZ s : ℕ) : ℝ) ^ (nn s - 1) := by positivity
    have hWY : ((2 : ℝ) ^ (s / 4)) ^ 4 ≤ (Y : ℝ) := by
      have h1 := W_pow_four_le s
      have h2 : (2 : ℝ) ^ s ≤ (Y : ℝ) := by exact_mod_cast hY
      linarith
    have herr := err2_le (Y : ℝ) ((2 : ℝ) ^ (s / 4)) (((ZZ s : ℕ) : ℝ) ^ (nn s - 1))
      (∑ k ∈ range (nn s), (((Nat.primesLE (ZZ s)).powersetCard k).card : ℝ)) (s : ℝ)
      hs0 (W_ge_one s) (le_four_mul_W s) hWY hQ0 hQ hT0 (hT.trans hZW)
    calc ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe (ZZ s) (u * v * (u + v))
        ≤ (Y : ℝ) ^ 2 * (∏ p ∈ Nat.primesLE (ZZ s), (1 - w * nu3 p)
              + esum (Nat.primesLE (ZZ s)) (fun p => w * nu3 p) (nn s))
            + (2 * (Y : ℝ) * ((ZZ s : ℕ) : ℝ) ^ (nn s - 1)
                + (((ZZ s : ℕ) : ℝ) ^ (nn s - 1)) ^ 2)
              * ∑ k ∈ range (nn s), (((Nat.primesLE (ZZ s)).powersetCard k).card : ℝ) :=
          hsieve
      _ ≤ (Y : ℝ) ^ 2 * (Real.exp (-(w * 3) * Real.log (Real.log (ZZ s)) + C₁)
              + Real.exp (-(nn s : ℝ))) + (Y : ℝ) ^ 2 * (48 / (s : ℝ) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left (add_le_add hP htail) hY2
          linarith
      _ = (Y : ℝ) ^ 2 * (Real.exp (-(w * 3) * Real.log (Real.log (ZZ s)) + C₁)
              + Real.exp (-(nn s : ℝ)) + 48 / (s : ℝ) ^ 2) := by ring
      _ ≤ (Y : ℝ) ^ 2 * (C * (s : ℝ) ^ (-(3 * w - γ))) := mul_le_mul_of_nonneg_left hc hY2
      _ ≤ (C + (s₀ : ℝ) ^ (3 * w - γ)) * (Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * w - γ)) := by
          have h2 : 0 ≤ (s₀ : ℝ) ^ (3 * w - γ) * ((Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * w - γ))) :=
            mul_nonneg hpow0 (mul_nonneg hY2 hrp.le)
          nlinarith [h2]
  · have h1Y : ∑ v ∈ Icc 1 Y, (1 : ℝ) = (Y : ℝ) := by simp
    have htriv : ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe (ZZ s) (u * v * (u + v))
        ≤ (Y : ℝ) ^ 2 := by
      calc ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe (ZZ s) (u * v * (u + v))
          ≤ ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 : ℝ) :=
            Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ =>
              pow_le_one₀ (by linarith) (by linarith)))
        _ = ∑ u ∈ Icc 1 Y, (Y : ℝ) := Finset.sum_congr rfl (fun u _ => h1Y)
        _ = (Y : ℝ) * (Y : ℝ) := by simp
        _ = (Y : ℝ) ^ 2 := by ring
    have hone : 1 ≤ (s₀ : ℝ) ^ (3 * w - γ) * (s : ℝ) ^ (-(3 * w - γ)) := by
      have hsle : (s : ℝ) ≤ s₀ := by exact_mod_cast hss
      have h1 : (s : ℝ) ^ (3 * w - γ) ≤ (s₀ : ℝ) ^ (3 * w - γ) :=
        Real.rpow_le_rpow hs0.le hsle ha0
      have h2 : 0 < (s : ℝ) ^ (3 * w - γ) := Real.rpow_pos_of_pos hs0 _
      rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, le_div_iff₀ h2]
      linarith
    calc ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe (ZZ s) (u * v * (u + v))
        ≤ (Y : ℝ) ^ 2 := htriv
      _ ≤ (C + (s₀ : ℝ) ^ (3 * w - γ)) * (Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * w - γ)) := by
          have h3 := mul_le_mul_of_nonneg_left hone hY2
          have h4 : 0 ≤ C * ((Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * w - γ))) :=
            mul_nonneg hC0.le (mul_nonneg hY2 hrp.le)
          nlinarith [h3, h4]

end S302

namespace S302

open Finset

/-
# Few triples with three good vertices

A triple is `(d u v, d u (u + v), d v (u + v))`. If the three vertices are good, then
`3 Ω(d) + 2 Ω(u v (u + v))` is at most `3.03 log j` for the primes up to `2 ^ j`, where
`2 ^ j ≤ v < 2 ^ (j + 1)`. Weighting by `(2 / 3)` to that power and applying the two sieves
shows that the number of such triples with `v ≥ 2 ^ 2 ^ M` and largest vertex `≤ N` is at most
`ε M * N` with `ε M → 0`.
-/

/- ## Small tools -/

theorem log_three_halves_le : Real.log (3 / 2) ≤ 5 / 12 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 12)
  norm_num at h
  linarith

theorem two_thirds_pow (n : ℕ) :
    (2 / 3 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log (3 / 2))) := by
  have h : (2 / 3 : ℝ) = Real.exp (-Real.log (3 / 2)) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  rw [h, ← Real.exp_nat_mul]
  congr 1
  ring

/-- The weight is at least `1` when `3 a + 2 b ≤ τ`. -/
theorem one_le_weight (τ : ℝ) (a b : ℕ) (h : 3 * (a : ℝ) + 2 * (b : ℝ) ≤ τ) :
    1 ≤ Real.exp (τ * Real.log (3 / 2)) * ((8 / 27 : ℝ) ^ a * (4 / 9 : ℝ) ^ b) := by
  have hL : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h1 : (8 / 27 : ℝ) ^ a * (4 / 9 : ℝ) ^ b = (2 / 3 : ℝ) ^ (3 * a + 2 * b) := by
    rw [pow_add, pow_mul, pow_mul]
    norm_num
  rw [h1, two_thirds_pow, ← Real.exp_add]
  apply Real.one_le_exp
  have h2 := mul_nonneg (sub_nonneg.mpr h) hL.le
  push_cast
  linarith

theorem OmegaLe_vertices (X d u v : ℕ) (hd : d ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    OmegaLe X (d * u * v) + OmegaLe X (d * u * (u + v)) + OmegaLe X (d * v * (u + v))
      = 3 * OmegaLe X d + 2 * OmegaLe X (u * v * (u + v)) := by
  have huv : u + v ≠ 0 := by omega
  rw [OmegaLe_mul X (mul_ne_zero hd hu) hv, OmegaLe_mul X (mul_ne_zero hd hu) huv,
    OmegaLe_mul X (mul_ne_zero hd hv) huv, OmegaLe_mul X (mul_ne_zero hu hv) huv,
    OmegaLe_mul X hd hu, OmegaLe_mul X hd hv, OmegaLe_mul X hu hv]
  ring

/-- Three good vertices force few small prime factors of `d` and of `u v (u + v)`. -/
theorem good_weight {M j d u v Z₁ Z₂ : ℕ} (hj : 2 ^ M ≤ j) (hd : d ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) (hZ₁ : Z₁ ≤ 2 ^ j) (hZ₂ : Z₂ ≤ 2 ^ j)
    (ha : Good M (d * u * v)) (hb : Good M (d * u * (u + v)))
    (hc : Good M (d * v * (u + v))) :
    3 * (omegaLe Z₁ d : ℝ) + 2 * (omegaLe Z₂ (u * v * (u + v)) : ℝ)
      ≤ 303 / 100 * Real.log j := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    have h := Nat.one_le_two_pow (n := M)
    omega
  have hm : M ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by norm_num) hj
  have hj1 : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 hj0
  have hj2 : j ≤ 2 ^ (Nat.log 2 j + 1) := (Nat.lt_pow_succ_log_self (by norm_num) j).le
  have h1 := ha.omega_le hm hj1 hj2
  have h2 := hb.omega_le hm hj1 hj2
  have h3 := hc.omega_le hm hj1 hj2
  have hsum := OmegaLe_vertices (2 ^ j) d u v hd hu hv
  have huv : u * v * (u + v) ≠ 0 := mul_ne_zero (mul_ne_zero hu hv) (by omega)
  have hω₁ : omegaLe Z₁ d ≤ OmegaLe (2 ^ j) d :=
    (omegaLe_le_OmegaLe Z₁ hd).trans (OmegaLe_mono hZ₁ d)
  have hω₂ : omegaLe Z₂ (u * v * (u + v)) ≤ OmegaLe (2 ^ j) (u * v * (u + v)) :=
    (omegaLe_le_OmegaLe Z₂ huv).trans (OmegaLe_mono hZ₂ _)
  have hsumR : (OmegaLe (2 ^ j) (d * u * v) : ℝ) + (OmegaLe (2 ^ j) (d * u * (u + v)) : ℝ)
      + (OmegaLe (2 ^ j) (d * v * (u + v)) : ℝ)
      = 3 * (OmegaLe (2 ^ j) d : ℝ) + 2 * (OmegaLe (2 ^ j) (u * v * (u + v)) : ℝ) := by
    exact_mod_cast hsum
  have hω₁R : (omegaLe Z₁ d : ℝ) ≤ (OmegaLe (2 ^ j) d : ℝ) := by exact_mod_cast hω₁
  have hω₂R : (omegaLe Z₂ (u * v * (u + v)) : ℝ) ≤ (OmegaLe (2 ^ j) (u * v * (u + v)) : ℝ) := by
    exact_mod_cast hω₂
  linarith

theorem rpow_neg_le_two_mul {x y b : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ 2 * x)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : x ^ (-b) ≤ 2 * y ^ (-b) := by
  have h1 : y ^ b ≤ (2 * x) ^ b := Real.rpow_le_rpow hy.le hyx hb0
  have h2 : (2 * x) ^ b = (2 : ℝ) ^ b * x ^ b := Real.mul_rpow (by norm_num) hx.le
  have h3 : (2 : ℝ) ^ b ≤ 2 := by
    calc (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1
      _ = 2 := Real.rpow_one 2
  have hxb : 0 < x ^ b := Real.rpow_pos_of_pos hx b
  have hyb : 0 < y ^ b := Real.rpow_pos_of_pos hy b
  have h4 := mul_le_mul_of_nonneg_right h3 hxb.le
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ hxb hyb]
  linarith

theorem rpow_neg_le_rpow_neg {x y b : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hb0 : 0 ≤ b) :
    y ^ (-b) ≤ x ^ (-b) := by
  have h1 : x ^ b ≤ y ^ b := Real.rpow_le_rpow hx.le hxy hb0
  have hxb : 0 < x ^ b := Real.rpow_pos_of_pos hx b
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  exact inv_anti₀ hxb h1

theorem card_le_weighted {α : Type*} (F Box : Finset α) (W : α → ℝ) (hsub : F ⊆ Box)
    (hW0 : ∀ t ∈ Box, 0 ≤ W t) (hW1 : ∀ t ∈ F, 1 ≤ W t) :
    (F.card : ℝ) ≤ ∑ t ∈ Box, W t := by
  calc (F.card : ℝ) = ∑ t ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ F, W t := Finset.sum_le_sum hW1
    _ ≤ ∑ t ∈ Box, W t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ => hW0 t ht)

theorem sum_box_weight (A : Finset ℕ) (B : Finset (ℕ × ℕ)) (E : ℝ) (f : ℕ → ℝ)
    (g : ℕ × ℕ → ℝ) :
    ∑ t ∈ A ×ˢ B, E * (f t.1 * g t.2) = E * ((∑ d ∈ A, f d) * ∑ p ∈ B, g p) := by
  rw [Finset.sum_mul_sum, Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]

theorem assemble_fiber {card E S₁ S₂ D Y2 P R Nr jr C₁ C₂ : ℝ} (hE : 0 ≤ E) (hS₂0 : 0 ≤ S₂)
    (hC₁0 : 0 < C₁) (hC₂0 : 0 < C₂) (hD0 : 0 ≤ D) (hY0 : 0 ≤ Y2) (hP0 : 0 ≤ P) (hR0 : 0 ≤ R)
    (hcard : card ≤ E * (S₁ * S₂)) (h1 : S₁ ≤ (2 * C₁ + 1) * D * P) (h2 : S₂ ≤ C₂ * Y2 * R)
    (hDY : D * Y2 ≤ 4 * Nr) (hER : E * R ≤ jr) :
    card ≤ 4 * (2 * C₁ + 1) * C₂ * Nr * jr * P := by
  have hA : 0 ≤ (2 * C₁ + 1) * D * P := by positivity
  have h3 : S₁ * S₂ ≤ (2 * C₁ + 1) * D * P * (C₂ * Y2 * R) := mul_le_mul h1 h2 hS₂0 hA
  have h4 : E * (S₁ * S₂) ≤ E * ((2 * C₁ + 1) * D * P * (C₂ * Y2 * R)) :=
    mul_le_mul_of_nonneg_left h3 hE
  have h5 : E * ((2 * C₁ + 1) * D * P * (C₂ * Y2 * R))
      = (2 * C₁ + 1) * C₂ * P * ((D * Y2) * (E * R)) := by ring
  have hK : 0 ≤ (2 * C₁ + 1) * C₂ * P := by positivity
  have hER0 : 0 ≤ E * R := mul_nonneg hE hR0
  have hN0 : 0 ≤ 4 * Nr := le_trans (mul_nonneg hD0 hY0) hDY
  have h6 : (D * Y2) * (E * R) ≤ (4 * Nr) * jr := mul_le_mul hDY hER hER0 hN0
  have h7 := mul_le_mul_of_nonneg_left h6 hK
  calc card ≤ E * (S₁ * S₂) := hcard
    _ ≤ E * ((2 * C₁ + 1) * D * P * (C₂ * Y2 * R)) := h4
    _ = (2 * C₁ + 1) * C₂ * P * ((D * Y2) * (E * R)) := h5
    _ ≤ (2 * C₁ + 1) * C₂ * P * ((4 * Nr) * jr) := h7
    _ = 4 * (2 * C₁ + 1) * C₂ * Nr * jr * P := by ring

/- ## The triples -/

open Classical in
/-- The triples `(d, u, v)` with `u < v`, `2 ^ 2 ^ M ≤ v`, whose vertices `d u v`,
`d u (u + v)`, `d v (u + v)` are good, the largest being at most `N`. -/
noncomputable def TS (M N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter (fun t =>
    t.2.1 < t.2.2 ∧ 2 ^ 2 ^ M ≤ t.2.2 ∧ t.1 * t.2.2 * (t.2.1 + t.2.2) ≤ N ∧
      Good M (t.1 * t.2.1 * t.2.2) ∧ Good M (t.1 * t.2.1 * (t.2.1 + t.2.2)) ∧
      Good M (t.1 * t.2.2 * (t.2.1 + t.2.2)))

theorem mem_TS {M N d u v : ℕ} : (d, u, v) ∈ TS M N ↔
    ((1 ≤ d ∧ d ≤ N) ∧ (1 ≤ u ∧ u ≤ N) ∧ 1 ≤ v ∧ v ≤ N) ∧ u < v ∧ 2 ^ 2 ^ M ≤ v ∧
      d * v * (u + v) ≤ N ∧ Good M (d * u * v) ∧ Good M (d * u * (u + v)) ∧
      Good M (d * v * (u + v)) := by
  unfold TS
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

/-- The triples with `2 ^ j ≤ v < 2 ^ (j + 1)`. -/
theorem fiber_bound_aux (C₁ C₂ : ℝ) (hC₁0 : 0 < C₁) (hC₂0 : 0 < C₂)
    (hC₁ : ∀ s : ℕ, 1 ≤ s → ∀ D : ℕ, 2 ^ s ≤ D →
      ∑ d ∈ Icc 1 D, (8 / 27 : ℝ) ^ omegaLe (ZZ s) d
        ≤ C₁ * (D : ℝ) * (s : ℝ) ^ (-(19 / 27 - 1 / 100 : ℝ)))
    (hC₂ : ∀ s : ℕ, 1 ≤ s → ∀ Y : ℕ, 2 ^ s ≤ Y →
      ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (4 / 9 : ℝ) ^ omegaLe (ZZ s) (u * v * (u + v))
        ≤ C₂ * (Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * (5 / 9) - 1 / 100 : ℝ)))
    (M N j lam : ℕ) (hj : 2 ^ M ≤ j) (hjl : 2 * j ≤ lam) (hlam : 2 ^ lam ≤ N) :
    (((TS M N).filter (fun t => Nat.log 2 t.2.2 = j)).card : ℝ)
      ≤ 4 * (2 * C₁ + 1) * C₂ * (N : ℝ) * (j : ℝ) ^ (-(3 / 8 : ℝ))
          * (1 + ((min j (lam - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = min j (lam - 2 * j) := ⟨_, rfl⟩
  rw [← hs]
  have hs1 : s ≤ j := by
    rw [hs]
    exact min_le_left _ _
  have hs2 : s ≤ lam - 2 * j := by
    rw [hs]
    exact min_le_right _ _
  have hj1 : 1 ≤ j := le_trans Nat.one_le_two_pow hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj0 : (0 : ℝ) < j := by linarith
  have h4 : (4 : ℕ) ^ j = 2 ^ (2 * j) := by
    rw [pow_mul]
    norm_num
  have h4pos : 0 < (4 : ℕ) ^ j := by positivity
  have hD : 2 ^ s ≤ N / 4 ^ j := by
    rw [Nat.le_div_iff_mul_le h4pos, h4, ← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlam
  have hZ₁ : ZZ s ≤ 2 ^ j := (ZZ_le s).trans (Nat.pow_le_pow_right (by norm_num) hs1)
  have hZ₂ : ZZ j ≤ 2 ^ j := ZZ_le j
  -- the fibre lies in a box
  have hsub : (TS M N).filter (fun t => Nat.log 2 t.2.2 = j)
      ⊆ Icc 1 (N / 4 ^ j) ×ˢ (Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1))) := by
    rintro ⟨d, u, v⟩ ht
    obtain ⟨hTS, hlog⟩ := Finset.mem_filter.mp ht
    have hlog' : Nat.log 2 v = j := hlog
    obtain ⟨⟨⟨hd1, hdN⟩, ⟨hu1, huN⟩, hv1, hvN⟩, huv, hK, hcN, hga, hgb, hgc⟩ := mem_TS.mp hTS
    have hv0 : v ≠ 0 := by omega
    have hvlo : 2 ^ j ≤ v := by
      rw [← hlog']
      exact Nat.pow_log_le_self 2 hv0
    have hvhi : v < 2 ^ (j + 1) := by
      rw [← hlog']
      exact Nat.lt_pow_succ_log_self (by norm_num) v
    have hdD : d ≤ N / 4 ^ j := by
      rw [Nat.le_div_iff_mul_le h4pos]
      calc d * 4 ^ j = d * (2 ^ j * 2 ^ j) := by rw [h4, two_mul, pow_add]
        _ ≤ d * (v * (u + v)) := Nat.mul_le_mul_left d (Nat.mul_le_mul hvlo (by omega))
        _ = d * v * (u + v) := (mul_assoc d v (u + v)).symm
        _ ≤ N := hcN
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hd1, hdD⟩, ⟨hu1, by omega⟩, hv1, by omega⟩
  -- the weight is at least one on the fibre
  have hW1 : ∀ t ∈ (TS M N).filter (fun t => Nat.log 2 t.2.2 = j),
      1 ≤ Real.exp (303 / 100 * Real.log j * Real.log (3 / 2))
        * ((8 / 27 : ℝ) ^ omegaLe (ZZ s) t.1
          * (4 / 9 : ℝ) ^ omegaLe (ZZ j) (t.2.1 * t.2.2 * (t.2.1 + t.2.2))) := by
    rintro ⟨d, u, v⟩ ht
    obtain ⟨hTS, -⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨⟨hd1, hdN⟩, ⟨hu1, huN⟩, hv1, hvN⟩, huv, hK, hcN, hga, hgb, hgc⟩ := mem_TS.mp hTS
    have hw := good_weight hj (by omega : d ≠ 0) (by omega : u ≠ 0) (by omega : v ≠ 0)
      hZ₁ hZ₂ hga hgb hgc
    exact one_le_weight _ _ _ hw
  have hcard := card_le_weighted ((TS M N).filter (fun t => Nat.log 2 t.2.2 = j))
    (Icc 1 (N / 4 ^ j) ×ˢ (Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1))))
    (fun t => Real.exp (303 / 100 * Real.log j * Real.log (3 / 2))
        * ((8 / 27 : ℝ) ^ omegaLe (ZZ s) t.1
          * (4 / 9 : ℝ) ^ omegaLe (ZZ j) (t.2.1 * t.2.2 * (t.2.1 + t.2.2))))
    hsub (fun t _ => by positivity) hW1
  have hcard2 := hcard.trans_eq (sum_box_weight (Icc 1 (N / 4 ^ j))
    (Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1)))
    (Real.exp (303 / 100 * Real.log j * Real.log (3 / 2)))
    (fun d => (8 / 27 : ℝ) ^ omegaLe (ZZ s) d)
    (fun p => (4 / 9 : ℝ) ^ omegaLe (ZZ j) (p.1 * p.2 * (p.1 + p.2))))
  -- the one-dimensional sum
  have hD0 : (0 : ℝ) ≤ ((N / 4 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hS₁ : ∑ d ∈ Icc 1 (N / 4 ^ j), (8 / 27 : ℝ) ^ omegaLe (ZZ s) d
      ≤ (2 * C₁ + 1) * ((N / 4 ^ j : ℕ) : ℝ) * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · have htriv : ∑ d ∈ Icc 1 (N / 4 ^ j), (8 / 27 : ℝ) ^ omegaLe (ZZ s) d
          ≤ ((N / 4 ^ j : ℕ) : ℝ) := by
        calc ∑ d ∈ Icc 1 (N / 4 ^ j), (8 / 27 : ℝ) ^ omegaLe (ZZ s) d
            ≤ ∑ d ∈ Icc 1 (N / 4 ^ j), (1 : ℝ) :=
              Finset.sum_le_sum (fun d _ => pow_le_one₀ (by norm_num) (by norm_num))
          _ = ((N / 4 ^ j : ℕ) : ℝ) := by simp
      have h1 : (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [hs0]
        norm_num
      rw [h1]
      have h2 := mul_nonneg hC₁0.le hD0
      linarith
    · have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs0
      have h1 := hC₁ s hs0 (N / 4 ^ j) hD
      have h2 : (s : ℝ) ^ (-(19 / 27 - 1 / 100 : ℝ)) ≤ (s : ℝ) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hsR (by norm_num)
      have h3 : (s : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) :=
        rpow_neg_le_two_mul (by linarith) (by linarith) (by linarith) (by norm_num)
          (by norm_num)
      have hP0 : 0 ≤ (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg (by linarith) _
      have h4 : C₁ * ((N / 4 ^ j : ℕ) : ℝ) * (s : ℝ) ^ (-(19 / 27 - 1 / 100 : ℝ))
          ≤ C₁ * ((N / 4 ^ j : ℕ) : ℝ) * (2 * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (mul_nonneg hC₁0.le hD0)
      have h5 : 0 ≤ ((N / 4 ^ j : ℕ) : ℝ) * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) :=
        mul_nonneg hD0 hP0
      linarith
  -- the two-dimensional sum
  have hS₂ : ∑ p ∈ Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1)),
        (4 / 9 : ℝ) ^ omegaLe (ZZ j) (p.1 * p.2 * (p.1 + p.2))
      ≤ C₂ * (((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2 * (j : ℝ) ^ (-(3 * (5 / 9) - 1 / 100 : ℝ)) := by
    have h := hC₂ j hj1 (2 ^ (j + 1)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have he : ∑ p ∈ Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1)),
          (4 / 9 : ℝ) ^ omegaLe (ZZ j) (p.1 * p.2 * (p.1 + p.2))
        = ∑ u ∈ Icc 1 (2 ^ (j + 1)), ∑ v ∈ Icc 1 (2 ^ (j + 1)),
          (4 / 9 : ℝ) ^ omegaLe (ZZ j) (u * v * (u + v)) := Finset.sum_product _ _ _
    rw [he]
    exact h
  have hS₂0 : 0 ≤ ∑ p ∈ Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1)),
        (4 / 9 : ℝ) ^ omegaLe (ZZ j) (p.1 * p.2 * (p.1 + p.2)) :=
    Finset.sum_nonneg (fun p _ => by positivity)
  -- the factor from the weight
  have hER : Real.exp (303 / 100 * Real.log j * Real.log (3 / 2))
      * (j : ℝ) ^ (-(3 * (5 / 9) - 1 / 100 : ℝ)) ≤ (j : ℝ) ^ (-(3 / 8 : ℝ)) := by
    have hE : Real.exp (303 / 100 * Real.log j * Real.log (3 / 2))
        = (j : ℝ) ^ (303 / 100 * Real.log (3 / 2)) := by
      rw [Real.rpow_def_of_pos hj0]
      congr 1
      ring
    rw [hE, ← Real.rpow_add hj0]
    apply Real.rpow_le_rpow_of_exponent_le hjR
    have h := log_three_halves_le
    linarith
  -- sizes
  have hDY : ((N / 4 ^ j : ℕ) : ℝ) * (((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2 ≤ 4 * (N : ℝ) := by
    have h2 : (2 ^ (j + 1)) ^ 2 = 4 * 4 ^ j := by
      calc (2 ^ (j + 1)) ^ 2 = 2 ^ (2 * j + 2) := by
            rw [← pow_mul]
            congr 1
            ring
        _ = 2 ^ (2 * j) * 2 ^ 2 := pow_add 2 (2 * j) 2
        _ = 4 * 4 ^ j := by
            rw [h4]
            ring
    have h1 : N / 4 ^ j * (2 ^ (j + 1)) ^ 2 ≤ 4 * N := by
      rw [h2]
      calc N / 4 ^ j * (4 * 4 ^ j) = 4 * (N / 4 ^ j * 4 ^ j) := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self N (4 ^ j))
    exact_mod_cast h1
  exact assemble_fiber (Real.exp_pos _).le hS₂0 hC₁0 hC₂0 hD0 (by positivity)
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hj0.le _) hcard2 hS₁ hS₂ hDY hER

theorem fiber_bound : ∃ C : ℝ, 0 < C ∧ ∀ M N j : ℕ, 2 ^ M ≤ j → 2 * j ≤ Nat.log 2 N →
    (((TS M N).filter (fun t => Nat.log 2 t.2.2 = j)).card : ℝ)
      ≤ C * (N : ℝ) * (j : ℝ) ^ (-(3 / 8 : ℝ))
          * (1 + ((min j (Nat.log 2 N - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := sieve1_scale (19 / 27) (1 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂0, hC₂⟩ := sieve2_scale (5 / 9) (1 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have e1 : (1 - 19 / 27 : ℝ) = 8 / 27 := by norm_num
  have e2 : (1 - 5 / 9 : ℝ) = 4 / 9 := by norm_num
  rw [e1] at hC₁
  rw [e2] at hC₂
  refine ⟨4 * (2 * C₁ + 1) * C₂, by positivity, ?_⟩
  intro M N j hj hjN
  have hj1 : 1 ≤ j := le_trans Nat.one_le_two_pow hj
  have hN : N ≠ 0 := by
    rintro rfl
    simp at hjN
    omega
  exact fiber_bound_aux C₁ C₂ hC₁0 hC₂0 hC₁ hC₂ M N j (Nat.log 2 N) hj hjN
    (Nat.pow_log_le_self 2 hN)

/- ## Summation over the scales -/

/-- `ζ(49/48)`, as a sum over all natural numbers (the term for `0` vanishes). -/
noncomputable def Zeta : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-(49 / 48 : ℝ))

theorem summable_zeta : Summable (fun k : ℕ => (k : ℝ) ^ (-(49 / 48 : ℝ))) :=
  Real.summable_nat_rpow.mpr (by norm_num)

theorem zeta_nonneg : 0 ≤ Zeta :=
  tsum_nonneg (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _)

theorem sum_comp_le_zeta (S : Finset ℕ) (φ : ℕ → ℕ)
    (hφ : ∀ a ∈ S, ∀ b ∈ S, φ a = φ b → a = b) :
    ∑ j ∈ S, ((φ j : ℕ) : ℝ) ^ (-(49 / 48 : ℝ)) ≤ Zeta := by
  have h : ∑ k ∈ S.image φ, (k : ℝ) ^ (-(49 / 48 : ℝ))
      = ∑ j ∈ S, ((φ j : ℕ) : ℝ) ^ (-(49 / 48 : ℝ)) := Finset.sum_image hφ
  rw [← h]
  exact summable_zeta.sum_le_tsum _ (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _)

theorem scale_sum_le (J lam : ℕ) (hJ : 1 ≤ J) :
    ∑ j ∈ Icc J (lam / 2), (j : ℝ) ^ (-(3 / 8 : ℝ))
        * (1 + ((min j (lam - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ))
      ≤ 4 * Zeta * (J : ℝ) ^ (-(1 / 48 : ℝ)) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hterm : ∀ j ∈ Icc J (lam / 2), (j : ℝ) ^ (-(3 / 8 : ℝ))
        * (1 + ((min j (lam - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ))
      ≤ 2 * (J : ℝ) ^ (-(1 / 48 : ℝ)) * ((((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
          + (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))) := by
    intro j hj
    obtain ⟨hjJ, hjl⟩ := Finset.mem_Icc.mp hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hJ hjJ
    have hj0 : (0 : ℝ) < j := by linarith
    have hJj : (J : ℝ) ≤ j := by exact_mod_cast hjJ
    obtain ⟨s, hs⟩ : ∃ s : ℕ, s = min j (lam - 2 * j) := ⟨_, rfl⟩
    rw [← hs]
    have hs0 : (0 : ℝ) < 1 + (s : ℝ) := by positivity
    have hsj : 1 + (s : ℝ) ≤ 2 * (j : ℝ) := by
      have h1 : s ≤ j := by
        rw [hs]
        exact min_le_left _ _
      have h2 : (s : ℝ) ≤ j := by exact_mod_cast h1
      linarith
    have e1 : (j : ℝ) ^ (-(3 / 8 : ℝ))
        = (j : ℝ) ^ (-(1 / 48 : ℝ)) * (j : ℝ) ^ (-(17 / 48 : ℝ)) := by
      rw [← Real.rpow_add hj0]
      congr 1
      norm_num
    have b1 : (j : ℝ) ^ (-(1 / 48 : ℝ)) ≤ (J : ℝ) ^ (-(1 / 48 : ℝ)) :=
      rpow_neg_le_rpow_neg hJ0 hJj (by norm_num)
    have b2 : (j : ℝ) ^ (-(17 / 48 : ℝ)) ≤ 2 * (1 + (s : ℝ)) ^ (-(17 / 48 : ℝ)) :=
      rpow_neg_le_two_mul hj0 hs0 hsj (by norm_num) (by norm_num)
    have e2 : (1 + (s : ℝ)) ^ (-(17 / 48 : ℝ)) * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ))
        = (1 + (s : ℝ)) ^ (-(49 / 48 : ℝ)) := by
      rw [← Real.rpow_add hs0]
      congr 1
      norm_num
    have hn1 : 0 ≤ (((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hn2 : 0 ≤ (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have b3 : (1 + (s : ℝ)) ^ (-(49 / 48 : ℝ)) ≤ (((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
        + (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ)) := by
      rcases min_choice j (lam - 2 * j) with h | h
      · have h' : (1 + (s : ℝ)) = ((1 + j : ℕ) : ℝ) := by
          rw [hs, h, Nat.cast_add, Nat.cast_one]
        rw [h']
        linarith
      · have h' : (1 + (s : ℝ)) = ((1 + (lam - 2 * j) : ℕ) : ℝ) := by
          rw [hs, h, Nat.cast_add, Nat.cast_one]
        rw [h']
        linarith
    have hP0 : 0 ≤ (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hs0.le _
    have hJp : 0 ≤ (J : ℝ) ^ (-(1 / 48 : ℝ)) := Real.rpow_nonneg hJ0.le _
    have hj17 : 0 ≤ (j : ℝ) ^ (-(17 / 48 : ℝ)) := Real.rpow_nonneg hj0.le _
    calc (j : ℝ) ^ (-(3 / 8 : ℝ)) * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ))
        = (j : ℝ) ^ (-(1 / 48 : ℝ)) * (j : ℝ) ^ (-(17 / 48 : ℝ))
            * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) := by rw [e1]
      _ ≤ (J : ℝ) ^ (-(1 / 48 : ℝ)) * (2 * (1 + (s : ℝ)) ^ (-(17 / 48 : ℝ)))
            * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul b1 b2 hj17 hJp) hP0
      _ = 2 * (J : ℝ) ^ (-(1 / 48 : ℝ))
            * ((1 + (s : ℝ)) ^ (-(17 / 48 : ℝ)) * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ))) := by ring
      _ = 2 * (J : ℝ) ^ (-(1 / 48 : ℝ)) * (1 + (s : ℝ)) ^ (-(49 / 48 : ℝ)) := by rw [e2]
      _ ≤ 2 * (J : ℝ) ^ (-(1 / 48 : ℝ)) * ((((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
            + (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))) :=
          mul_le_mul_of_nonneg_left b3 (by positivity)
  have hT1 : ∑ j ∈ Icc J (lam / 2), (((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ)) ≤ Zeta :=
    sum_comp_le_zeta _ (fun j => 1 + j) (fun a _ b _ h => by
      have h' : 1 + a = 1 + b := h
      omega)
  have hT2 : ∑ j ∈ Icc J (lam / 2), (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
      ≤ Zeta :=
    sum_comp_le_zeta _ (fun j => 1 + (lam - 2 * j)) (fun a ha b hb h => by
      have h' : 1 + (lam - 2 * a) = 1 + (lam - 2 * b) := h
      have ha' := (Finset.mem_Icc.mp ha).2
      have hb' := (Finset.mem_Icc.mp hb).2
      omega)
  calc ∑ j ∈ Icc J (lam / 2), (j : ℝ) ^ (-(3 / 8 : ℝ))
          * (1 + ((min j (lam - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ))
      ≤ ∑ j ∈ Icc J (lam / 2), 2 * (J : ℝ) ^ (-(1 / 48 : ℝ))
          * ((((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
            + (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))) := Finset.sum_le_sum hterm
    _ = 2 * (J : ℝ) ^ (-(1 / 48 : ℝ))
          * (∑ j ∈ Icc J (lam / 2), (((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
            + ∑ j ∈ Icc J (lam / 2), (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (J : ℝ) ^ (-(1 / 48 : ℝ)) * (Zeta + Zeta) :=
        mul_le_mul_of_nonneg_left (add_le_add hT1 hT2) (by positivity)
    _ = 4 * Zeta * (J : ℝ) ^ (-(1 / 48 : ℝ)) := by ring

/- ## The count of triples -/

/-- The number of triples with three good vertices and `v ≥ 2 ^ 2 ^ M` is `≤ ε M * N`. -/
theorem triples_count : ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ M N : ℕ, ((TS M N).card : ℝ) ≤ ε M * N := by
  obtain ⟨C, hC0, hC⟩ := fiber_bound
  refine ⟨fun M => C * (4 * Zeta) * ((2 : ℝ) ^ (-(1 / 48 : ℝ))) ^ M, ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 48 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have h1 : (2 : ℝ) ^ (-(1 / 48 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (C * (4 * Zeta))
    rw [mul_zero] at h
    exact h
  · intro M N
    have hfib : (TS M N).card = ∑ j ∈ Icc (2 ^ M) (Nat.log 2 N / 2),
        ((TS M N).filter (fun t => Nat.log 2 t.2.2 = j)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      rintro ⟨d, u, v⟩ ht
      obtain ⟨⟨⟨hd1, hdN⟩, ⟨hu1, huN⟩, hv1, hvN⟩, huv, hK, hcN, hga, hgb, hgc⟩ :=
        mem_TS.mp (Finset.mem_coe.mp ht)
      have hv0 : v ≠ 0 := by omega
      have h1 : 2 ^ M ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by norm_num) hK
      have hvlo : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 hv0
      have h2 : 2 ^ (2 * Nat.log 2 v) ≤ N := by
        calc 2 ^ (2 * Nat.log 2 v) = 2 ^ Nat.log 2 v * 2 ^ Nat.log 2 v := by
              rw [two_mul, pow_add]
          _ ≤ v * (u + v) := Nat.mul_le_mul hvlo (by omega)
          _ ≤ d * (v * (u + v)) := Nat.le_mul_of_pos_left _ (by omega)
          _ = d * v * (u + v) := (mul_assoc d v (u + v)).symm
          _ ≤ N := hcN
      have h3 : 2 * Nat.log 2 v ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h2
      have h4 : Nat.log 2 v ≤ Nat.log 2 N / 2 := by omega
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h4⟩)
    have hsum : ((TS M N).card : ℝ) ≤ ∑ j ∈ Icc (2 ^ M) (Nat.log 2 N / 2),
        C * (N : ℝ) * (j : ℝ) ^ (-(3 / 8 : ℝ))
          * (1 + ((min j (Nat.log 2 N - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := by
      rw [hfib, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact hC M N j h1 (by omega)
    have hsc := scale_sum_le (2 ^ M) (Nat.log 2 N) Nat.one_le_two_pow
    have hCN : 0 ≤ C * (N : ℝ) := by positivity
    have hpow : (((2 ^ M : ℕ) : ℝ)) ^ (-(1 / 48 : ℝ)) = ((2 : ℝ) ^ (-(1 / 48 : ℝ))) ^ M := by
      have h2 : (0 : ℝ) ≤ 2 := by norm_num
      calc (((2 ^ M : ℕ) : ℝ)) ^ (-(1 / 48 : ℝ))
          = ((2 : ℝ) ^ (M : ℝ)) ^ (-(1 / 48 : ℝ)) := by
            rw [Real.rpow_natCast]
            norm_num
        _ = (2 : ℝ) ^ ((M : ℝ) * (-(1 / 48 : ℝ))) := (Real.rpow_mul h2 _ _).symm
        _ = (2 : ℝ) ^ ((-(1 / 48 : ℝ)) * (M : ℝ)) := by rw [mul_comm]
        _ = ((2 : ℝ) ^ (-(1 / 48 : ℝ))) ^ (M : ℝ) := Real.rpow_mul h2 _ _
        _ = ((2 : ℝ) ^ (-(1 / 48 : ℝ))) ^ M := Real.rpow_natCast _ _
    calc ((TS M N).card : ℝ)
        ≤ ∑ j ∈ Icc (2 ^ M) (Nat.log 2 N / 2), C * (N : ℝ) * (j : ℝ) ^ (-(3 / 8 : ℝ))
            * (1 + ((min j (Nat.log 2 N - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := hsum
      _ = C * (N : ℝ) * ∑ j ∈ Icc (2 ^ M) (Nat.log 2 N / 2), (j : ℝ) ^ (-(3 / 8 : ℝ))
            * (1 + ((min j (Nat.log 2 N - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ C * (N : ℝ) * (4 * Zeta * (((2 ^ M : ℕ) : ℝ)) ^ (-(1 / 48 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsc hCN
      _ = C * (4 * Zeta) * ((2 : ℝ) ^ (-(1 / 48 : ℝ))) ^ M * N := by
          rw [hpow]
          ring

end S302

namespace S302

open Finset

/-
# Pruning

A set `A ⊆ {1, …, N}` without triples of parameter `v < 2 ^ 2 ^ M` becomes free of all triples
after removing its elements that are not good and, for every remaining triple (all of whose
vertices are good, and whose parameter is `≥ 2 ^ 2 ^ M`), the vertex `d u v`.
-/

open Classical in
theorem bad_set : ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ M N : ℕ,
    ∃ Bad : Finset ℕ, (∀ n ∈ Icc 1 N, n ∉ Bad → Good M n) ∧ (Bad.card : ℝ) ≤ ε M * N := by
  obtain ⟨ε, hε, h⟩ := bad_count
  refine ⟨ε, hε, fun M N => ⟨(Icc 1 N).filter (fun n => ¬ Good M n), ?_, ?_⟩⟩
  · intro n hn hnb
    by_contra hg
    exact hnb (Finset.mem_filter.mpr ⟨hn, hg⟩)
  · convert h M N

/-- The full problem and the problem restricted to parameters `v < 2 ^ 2 ^ M` differ by at most
`ε M * N`, uniformly in `N`. -/
theorem pruning : ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ M N : ℕ,
    (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N) : ℝ) ≤ (mf FreeAll (Icc 1 N) : ℝ) + ε M * N := by
  obtain ⟨ε₁, hε₁, hbad⟩ := bad_set
  obtain ⟨ε₃, hε₃, htri⟩ := triples_count
  refine ⟨fun M => ε₁ M + ε₃ M, ?_, ?_⟩
  · have h := hε₁.add hε₃
    rw [add_zero] at h
    exact h
  · intro M N
    show (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N) : ℝ)
      ≤ (mf FreeAll (Icc 1 N) : ℝ) + (ε₁ M + ε₃ M) * N
    obtain ⟨Bad, hBad, hBadcard⟩ := hbad M N
    obtain ⟨A, hAsub, hAfree, hAcard⟩ := exists_mf (freeLt_empty (2 ^ 2 ^ M)) (Icc 1 N)
    have hfree : FreeAll ((A \ Bad) \ (TS M N).image (fun t => t.1 * t.2.1 * t.2.2)) := by
      intro a ha b hb c hc htrip
      obtain ⟨ha1, haR⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨haA, haB⟩ := Finset.mem_sdiff.mp ha1
      obtain ⟨hb1, -⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨hbA, hbB⟩ := Finset.mem_sdiff.mp hb1
      obtain ⟨hc1, -⟩ := Finset.mem_sdiff.mp hc
      obtain ⟨hcA, hcB⟩ := Finset.mem_sdiff.mp hc1
      obtain ⟨d, u, v, hd, hu, huv, hcop, rfl, rfl, rfl⟩ := htrip
      have hK : 2 ^ 2 ^ M ≤ v := by
        by_contra hlt
        exact hAfree _ haA _ hbA _ hcA
          ⟨d, u, v, hd, hu, huv, by omega, hcop, rfl, rfl, rfl⟩
      have hga := hBad _ (hAsub haA) haB
      have hgb := hBad _ (hAsub hbA) hbB
      have hgc := hBad _ (hAsub hcA) hcB
      have hcN : d * v * (u + v) ≤ N := (Finset.mem_Icc.mp (hAsub hcA)).2
      have hv : 0 < v := lt_trans hu huv
      have hdN : d ≤ N := by
        calc d = d * 1 := (mul_one d).symm
          _ ≤ d * (v * (u + v)) := Nat.mul_le_mul_left d (Nat.mul_pos hv (by omega))
          _ = d * v * (u + v) := (mul_assoc d v (u + v)).symm
          _ ≤ N := hcN
      have hvN : v ≤ N := by
        calc v ≤ v * (u + v) := Nat.le_mul_of_pos_right v (by omega)
          _ ≤ d * (v * (u + v)) := Nat.le_mul_of_pos_left _ hd
          _ = d * v * (u + v) := (mul_assoc d v (u + v)).symm
          _ ≤ N := hcN
      have hmem : (d, u, v) ∈ TS M N :=
        mem_TS.mpr ⟨⟨⟨hd, hdN⟩, ⟨hu, by omega⟩, hv, hvN⟩, huv, hK, hcN, hga, hgb, hgc⟩
      exact haR (Finset.mem_image.mpr ⟨(d, u, v), hmem, rfl⟩)
    have hB : ((A \ Bad) \ (TS M N).image (fun t => t.1 * t.2.1 * t.2.2)).card
        ≤ mf FreeAll (Icc 1 N) :=
      le_mf (fun x hx => hAsub (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1) hfree
    have h1 : A.card ≤ (A \ Bad).card + Bad.card := Finset.card_le_card_sdiff_add_card
    have h2 : (A \ Bad).card
        ≤ ((A \ Bad) \ (TS M N).image (fun t => t.1 * t.2.1 * t.2.2)).card
          + ((TS M N).image (fun t => t.1 * t.2.1 * t.2.2)).card :=
      Finset.card_le_card_sdiff_add_card
    have h3 : ((TS M N).image (fun t => t.1 * t.2.1 * t.2.2)).card ≤ (TS M N).card :=
      Finset.card_image_le
    have h4 : mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N)
        ≤ mf FreeAll (Icc 1 N) + (TS M N).card + Bad.card := by
      rw [← hAcard]
      omega
    have h5 : (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N) : ℝ)
        ≤ (mf FreeAll (Icc 1 N) : ℝ) + ((TS M N).card : ℝ) + (Bad.card : ℝ) := by
      exact_mod_cast h4
    have h6 := htri M N
    linarith

end S302

namespace S302

open Finset

/-
# Smooth and rough parts, and the decomposition of the truncated problem

Fix `K` and put `k = 2 K`. Every `n ≥ 1` is `sm k n * rg k n`, where `sm k n` is the product of
the prime powers `p ^ v_p(n)` with `p < k`, and `rg k n` is coprime to all primes below `k`.
In a triple `(d u v, d u (u + v), d v (u + v))` with `v < K` the numbers `u`, `v`, `u + v` are
smaller than `k`, so the three elements have the same rough part. Hence the problem on
`{1, …, N}` splits into independent problems on the classes of equal rough part, and the class
of `r` is `r` times the smooth numbers up to `N / r`.
-/

/- ## The smooth part -/

/-- The `k`-smooth part of `n`: the product of the prime powers `p ^ v_p(n)` with `p < k`. -/
noncomputable def sm (k n : ℕ) : ℕ :=
  (n.factorization.filter (fun p => p < k)).prod (fun p e => p ^ e)

theorem factorization_sm (k n : ℕ) :
    (sm k n).factorization = n.factorization.filter (fun p => p < k) := by
  unfold sm
  apply Nat.factorization_prod_pow_eq_self_of_le_factorization (n := n)
  intro p
  simp only [Finsupp.filter_apply]
  split <;> simp

theorem factorization_sm_apply (k n p : ℕ) :
    (sm k n).factorization p = if p < k then n.factorization p else 0 := by
  rw [factorization_sm, Finsupp.filter_apply]

theorem sm_ne_zero (k n : ℕ) : sm k n ≠ 0 := by
  unfold sm
  rw [Finsupp.prod_ne_zero_iff]
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp.1).ne_zero

theorem sm_pos (k n : ℕ) : 0 < sm k n := Nat.pos_of_ne_zero (sm_ne_zero k n)

theorem sm_dvd (k : ℕ) {n : ℕ} (hn : n ≠ 0) : sm k n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (sm_ne_zero k n) hn]
  refine Finsupp.le_def.mpr (fun p => ?_)
  rw [factorization_sm_apply]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem sm_mul (k : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sm k (a * b) = sm k a * sm k b := by
  apply Nat.eq_of_factorization_eq (sm_ne_zero k _)
    (mul_ne_zero (sm_ne_zero k a) (sm_ne_zero k b))
  intro p
  rw [Nat.factorization_mul (sm_ne_zero k a) (sm_ne_zero k b), Finsupp.add_apply,
    factorization_sm_apply, factorization_sm_apply, factorization_sm_apply,
    Nat.factorization_mul ha hb, Finsupp.add_apply]
  split_ifs <;> rfl

theorem sm_eq_self {k n : ℕ} (hn : n ≠ 0) (h : ∀ p : ℕ, p.Prime → p ∣ n → p < k) :
    sm k n = n := by
  apply Nat.eq_of_factorization_eq (sm_ne_zero k n) hn
  intro p
  rw [factorization_sm_apply]
  split_ifs with hp
  · rfl
  · by_contra hne
    have hpn : p ∣ n := Nat.dvd_of_factorization_pos (Ne.symm hne)
    have hpp : p.Prime := by
      by_contra hnp
      exact hne (Nat.factorization_eq_zero_of_not_prime n hnp).symm
    exact hp (h p hpp hpn)

theorem sm_of_lt {k u : ℕ} (hu : u ≠ 0) (huk : u < k) : sm k u = u :=
  sm_eq_self hu
    (fun _ _ hpu => lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hpu) huk)

theorem sm_sm (k n : ℕ) : sm k (sm k n) = sm k n := by
  apply sm_eq_self (sm_ne_zero k n)
  intro p hp hpn
  have h1 := hp.factorization_pos_of_dvd (sm_ne_zero k n) hpn
  rw [factorization_sm_apply] at h1
  split_ifs at h1 with hlt
  · exact hlt
  · exact absurd h1 (lt_irrefl 0)

/- ## The rough part -/

/-- The `k`-rough part of `n`. -/
noncomputable def rg (k n : ℕ) : ℕ := n / sm k n

theorem sm_mul_rg (k : ℕ) {n : ℕ} (hn : n ≠ 0) : sm k n * rg k n = n :=
  Nat.mul_div_cancel' (sm_dvd k hn)

theorem rg_ne_zero (k : ℕ) {n : ℕ} (hn : n ≠ 0) : rg k n ≠ 0 := by
  intro h
  have h1 := sm_mul_rg k hn
  rw [h, mul_zero] at h1
  exact hn h1.symm

theorem rg_dvd (k : ℕ) {n : ℕ} (hn : n ≠ 0) : rg k n ∣ n :=
  Dvd.intro_left _ (sm_mul_rg k hn)

theorem rg_mul_smooth (k : ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hys : sm k y = y) :
    rg k (x * y) = rg k x := by
  unfold rg
  rw [sm_mul k hx hy, hys, Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero hy)]

/-- The product of the primes below `k`. -/
def Q (k : ℕ) : ℕ := ∏ p ∈ Nat.primesBelow k, p

theorem Q_pos (k : ℕ) : 0 < Q k :=
  Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primesBelow hp).pos)

theorem not_dvd_of_coprime_Q {k r p : ℕ} (hr : Nat.Coprime r (Q k)) (hp : p.Prime)
    (hpk : p < k) : ¬ p ∣ r := by
  intro hpr
  have hpQ : p ∣ Q k :=
    Finset.dvd_prod_of_mem (fun x => x) (Nat.mem_primesBelow.mpr ⟨hpk, hp⟩)
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hr hpr hpQ)

theorem coprime_Q_of_not_dvd {k r : ℕ} (h : ∀ p : ℕ, p.Prime → p < k → ¬ p ∣ r) :
    Nat.Coprime r (Q k) := by
  unfold Q
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  obtain ⟨hpk, hpp⟩ := Nat.mem_primesBelow.mp hp
  exact ((Nat.Prime.coprime_iff_not_dvd hpp).mpr (h p hpp hpk)).symm

theorem coprime_of_lt {k r u : ℕ} (hr : Nat.Coprime r (Q k)) (hu : u ≠ 0) (huk : u < k) :
    Nat.Coprime r u := by
  apply Nat.coprime_of_dvd
  intro p hp hpr hpu
  exact not_dvd_of_coprime_Q hr hp
    (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hpu) huk) hpr

theorem sm_of_coprime_Q {k r : ℕ} (_hr0 : r ≠ 0) (hr : Nat.Coprime r (Q k)) : sm k r = 1 := by
  apply Nat.eq_of_factorization_eq (sm_ne_zero k r) one_ne_zero
  intro p
  rw [factorization_sm_apply, Nat.factorization_one, Finsupp.zero_apply]
  split_ifs with hpk
  · by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_coprime_Q hr hp hpk)
    · exact Nat.factorization_eq_zero_of_not_prime r hp
  · rfl

theorem rg_mul_of_coprime {k r s : ℕ} (hr0 : r ≠ 0) (hr : Nat.Coprime r (Q k)) (hs0 : s ≠ 0)
    (hs : sm k s = s) : rg k (r * s) = r := by
  unfold rg
  rw [sm_mul k hr0 hs0, sm_of_coprime_Q hr0 hr, hs, one_mul,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hs0)]

theorem rg_coprime_Q (k : ℕ) {n : ℕ} (hn : n ≠ 0) : Nat.Coprime (rg k n) (Q k) := by
  apply coprime_Q_of_not_dvd
  intro p hp hpk hpr
  have h1 := hp.factorization_pos_of_dvd (rg_ne_zero k hn) hpr
  have h2 : (rg k n).factorization p = n.factorization p - (sm k n).factorization p := by
    unfold rg
    rw [Nat.factorization_div (sm_dvd k hn), Finsupp.tsub_apply]
  rw [h2, factorization_sm_apply] at h1
  simp only [hpk, ↓reduceIte] at h1
  omega

/- ## Triples and rough parts -/

/-- The three elements of a triple with parameter `v < K` have the same `2 K`-rough part. -/
theorem TripLt.rg_eq {K a b c : ℕ} (h : TripLt K a b c) :
    rg (2 * K) a = rg (2 * K) b ∧ rg (2 * K) b = rg (2 * K) c := by
  obtain ⟨d, u, v, hd, hu, huv, hvK, -, rfl, rfl, rfl⟩ := h
  have hd0 : d ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  have huv0 : u + v ≠ 0 := by omega
  have su : sm (2 * K) u = u := sm_of_lt hu0 (by omega)
  have sv : sm (2 * K) v = v := sm_of_lt hv0 (by omega)
  have suv : sm (2 * K) (u + v) = u + v := sm_of_lt huv0 (by omega)
  have s1 : sm (2 * K) (u * v) = u * v := by rw [sm_mul _ hu0 hv0, su, sv]
  have s2 : sm (2 * K) (u * (u + v)) = u * (u + v) := by rw [sm_mul _ hu0 huv0, su, suv]
  have s3 : sm (2 * K) (v * (u + v)) = v * (u + v) := by rw [sm_mul _ hv0 huv0, sv, suv]
  have e1 : rg (2 * K) (d * u * v) = rg (2 * K) d := by
    rw [mul_assoc d u v]
    exact rg_mul_smooth _ hd0 (mul_ne_zero hu0 hv0) s1
  have e2 : rg (2 * K) (d * u * (u + v)) = rg (2 * K) d := by
    rw [mul_assoc d u (u + v)]
    exact rg_mul_smooth _ hd0 (mul_ne_zero hu0 huv0) s2
  have e3 : rg (2 * K) (d * v * (u + v)) = rg (2 * K) d := by
    rw [mul_assoc d v (u + v)]
    exact rg_mul_smooth _ hd0 (mul_ne_zero hv0 huv0) s3
  exact ⟨e1.trans e2.symm, e2.trans e3.symm⟩

/-- Multiplying a set by a rough number does not create or destroy triples. -/
theorem freeLt_image_mul {K r : ℕ} (hr : 0 < r) (hcop : Nat.Coprime r (Q (2 * K)))
    (A : Finset ℕ) : FreeLt K (A.image (fun s => r * s)) ↔ FreeLt K A := by
  constructor
  · intro h a ha b hb c hc ht
    obtain ⟨d, u, v, hd, hu, huv, hvK, hc', rfl, rfl, rfl⟩ := ht
    refine h (r * (d * u * v)) (Finset.mem_image_of_mem _ ha) (r * (d * u * (u + v)))
      (Finset.mem_image_of_mem _ hb) (r * (d * v * (u + v))) (Finset.mem_image_of_mem _ hc) ?_
    exact ⟨r * d, u, v, Nat.mul_pos hr hd, hu, huv, hvK, hc', by ring, by ring, by ring⟩
  · intro h x hx y hy z hz ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d, u, v, hd, hu, huv, hvK, hc', h1, h2, h3⟩ := ht
    have h1' : r * a = d * u * v := h1
    have h2' : r * b = d * u * (u + v) := h2
    have h3' : r * c = d * v * (u + v) := h3
    have hu0 : u ≠ 0 := by omega
    have hv0 : v ≠ 0 := by omega
    have hcu : Nat.Coprime r u := coprime_of_lt hcop hu0 (by omega)
    have hcv : Nat.Coprime r v := coprime_of_lt hcop hv0 (by omega)
    have hrd : r ∣ d := by
      apply Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.mul_right hcu hcv)
      rw [← mul_assoc, ← h1']
      exact dvd_mul_right r a
    obtain ⟨d', rfl⟩ := hrd
    have hd' : 0 < d' := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      simp at hd
    refine h a ha b hb c hc ⟨d', u, v, hd', hu, huv, hvK, hc', ?_, ?_, ?_⟩
    · apply Nat.eq_of_mul_eq_mul_left hr
      rw [h1']
      ring
    · apply Nat.eq_of_mul_eq_mul_left hr
      rw [h2']
      ring
    · apply Nat.eq_of_mul_eq_mul_left hr
      rw [h3']
      ring

/- ## The largest free subset of an image and of a disjoint union -/

theorem mf_image (P P' : Finset ℕ → Prop) (V : Finset ℕ) (φ : ℕ → ℕ)
    (hφ : Function.Injective φ) (hP : ∀ A : Finset ℕ, P (A.image φ) ↔ P' A) :
    mf P (V.image φ) = mf P' V := by
  apply le_antisymm
  · apply mf_le
    intro B hB hPB
    have hBeq : (V.filter (fun x => φ x ∈ B)).image φ = B := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp (hB hy)
        exact ⟨x, ⟨hxV, hy⟩, rfl⟩
    have hP' : P' (V.filter (fun x => φ x ∈ B)) := (hP _).mp (by rw [hBeq]; exact hPB)
    calc B.card = ((V.filter (fun x => φ x ∈ B)).image φ).card := by rw [hBeq]
      _ = (V.filter (fun x => φ x ∈ B)).card := Finset.card_image_of_injective _ hφ
      _ ≤ mf P' V := le_mf (Finset.filter_subset _ _) hP'
  · apply mf_le
    intro A hA hPA
    calc A.card = (A.image φ).card := (Finset.card_image_of_injective _ hφ).symm
      _ ≤ mf P (V.image φ) := le_mf (Finset.image_subset_image hA) ((hP A).mpr hPA)

theorem mf_biUnion (P : Finset ℕ → Prop) (h0 : P ∅)
    (hsub : ∀ A B : Finset ℕ, P A → B ⊆ A → P B)
    (I : Finset ℕ) (V : ℕ → Finset ℕ) (c : ℕ → ℕ)
    (hc : ∀ i ∈ I, ∀ x ∈ V i, c x = i)
    (hloc : ∀ A : Finset ℕ, A ⊆ I.biUnion V →
      (∀ i ∈ I, P (A.filter (fun x => c x = i))) → P A) :
    mf P (I.biUnion V) = ∑ i ∈ I, mf P (V i) := by
  apply le_antisymm
  · apply mf_le
    intro A hA hPA
    have hmaps : Set.MapsTo c (A : Set ℕ) (I : Set ℕ) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (hA (Finset.mem_coe.mp hx))
      rw [hc i hi x hxi]
      exact Finset.mem_coe.mpr hi
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_le_sum
    intro i _
    apply le_mf
    · intro x hx
      obtain ⟨hxA, hxi⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (hA hxA)
      have hji : j = i := (hc j hj x hxj).symm.trans hxi
      rw [← hji]
      exact hxj
    · exact hsub A _ hPA (Finset.filter_subset _ _)
  · choose! Af hAf using fun i => exists_mf h0 (V i)
    have hB : (I.biUnion Af).card = ∑ i ∈ I, (Af i).card := by
      apply Finset.card_biUnion
      intro i hi j hj hij
      show Disjoint (Af i) (Af j)
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      exact hij ((hc i (Finset.mem_coe.mp hi) x ((hAf i).1 hxi)).symm.trans
        (hc j (Finset.mem_coe.mp hj) x ((hAf j).1 hxj)))
    have hPB : P (I.biUnion Af) := by
      apply hloc
      · exact Finset.biUnion_mono (fun i _ => (hAf i).1)
      · intro i _
        apply hsub (Af i) _ (hAf i).2.1
        intro x hx
        obtain ⟨hxB, hxi⟩ := Finset.mem_filter.mp hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxB
        have hji : j = i := (hc j hj x ((hAf j).1 hxj)).symm.trans hxi
        rw [← hji]
        exact hxj
    calc ∑ i ∈ I, mf P (V i) = ∑ i ∈ I, (Af i).card :=
          Finset.sum_congr rfl (fun i _ => (hAf i).2.2.symm)
      _ = (I.biUnion Af).card := hB.symm
      _ ≤ mf P (I.biUnion V) := le_mf (Finset.biUnion_mono (fun i _ => (hAf i).1)) hPB

/- ## The decomposition -/

/-- The `k`-smooth numbers in `[1, m]`. -/
noncomputable def Sm (k m : ℕ) : Finset ℕ := (Icc 1 m).filter (fun n => sm k n = n)

theorem mem_Sm {k m n : ℕ} : n ∈ Sm k m ↔ (1 ≤ n ∧ n ≤ m) ∧ sm k n = n := by
  unfold Sm
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem Sm_mono (k : ℕ) {m m' : ℕ} (h : m ≤ m') : Sm k m ⊆ Sm k m' := by
  intro n hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Sm.mp hn
  exact mem_Sm.mpr ⟨⟨h1, h2.trans h⟩, h3⟩

theorem card_Sm_le (k m : ℕ) : (Sm k m).card ≤ 2 ^ (Nat.primesBelow k).card * Nat.sqrt m := by
  refine (Finset.card_le_card ?_).trans (Nat.smoothNumbersUpTo_card_le m k)
  intro n hn
  obtain ⟨⟨h1, h2⟩, hsm⟩ := mem_Sm.mp hn
  have hn0 : n ≠ 0 := by omega
  rw [Nat.mem_smoothNumbersUpTo]
  refine ⟨h2, Nat.mem_smoothNumbers'.mpr ?_⟩
  intro p hp hpn
  have h3 := hp.factorization_pos_of_dvd hn0 hpn
  rw [← hsm, factorization_sm_apply] at h3
  split_ifs at h3 with hlt
  · exact hlt
  · exact absurd h3 (lt_irrefl 0)

/-- `{1, …, N}` is the union of the classes `r * Sm (N / r)`, `r` rough. -/
theorem Icc_eq_biUnion (K N : ℕ) :
    Icc 1 N = ((Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K)))).biUnion
      (fun r => (Sm (2 * K) (N / r)).image (fun s => r * s)) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, mem_Sm]
  constructor
  · rintro ⟨hn1, hnN⟩
    have hn0 : n ≠ 0 := by omega
    have hmul := sm_mul_rg (2 * K) hn0
    have hr0 := rg_ne_zero (2 * K) hn0
    have hr0' : 0 < rg (2 * K) n := Nat.pos_of_ne_zero hr0
    have hrle : rg (2 * K) n ≤ n := Nat.le_of_dvd (by omega) (rg_dvd (2 * K) hn0)
    refine ⟨rg (2 * K) n, ⟨⟨hr0', by omega⟩, rg_coprime_Q (2 * K) hn0⟩, sm (2 * K) n,
      ⟨⟨sm_pos _ _, ?_⟩, sm_sm _ _⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le hr0', hmul]
      exact hnN
    · rw [mul_comm]
      exact hmul
  · rintro ⟨r, ⟨⟨hr1, hrN⟩, -⟩, s, ⟨⟨hs1, hsN⟩, -⟩, rfl⟩
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hsN
    refine ⟨Nat.mul_pos hr1 hs1, ?_⟩
    rw [mul_comm]
    exact h

/-- The truncated problem on `{1, …, N}` splits according to the rough part. -/
theorem mf_decomp (K N : ℕ) :
    mf (FreeLt K) (Icc 1 N)
      = ∑ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
          mf (FreeLt K) (Sm (2 * K) (N / r)) := by
  have hc : ∀ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
      ∀ x ∈ (Sm (2 * K) (N / r)).image (fun s => r * s), rg (2 * K) x = r := by
    intro r hr x hx
    obtain ⟨hr1, hcop⟩ := Finset.mem_filter.mp hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨hs1, -⟩, hsm⟩ := mem_Sm.mp hs
    have hr0 : r ≠ 0 := by
      have := (Finset.mem_Icc.mp hr1).1
      omega
    exact rg_mul_of_coprime hr0 hcop (by omega) hsm
  have hloc : ∀ A : Finset ℕ,
      A ⊆ ((Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K)))).biUnion
        (fun r => (Sm (2 * K) (N / r)).image (fun s => r * s)) →
      (∀ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
        FreeLt K (A.filter (fun x => rg (2 * K) x = r))) → FreeLt K A := by
    intro A hA hfil a ha b hb c hc' ht
    obtain ⟨hab, hbc⟩ := ht.rg_eq
    obtain ⟨r, hr, har⟩ := Finset.mem_biUnion.mp (hA ha)
    have hra : rg (2 * K) a = r := hc r hr a har
    exact hfil r hr a (Finset.mem_filter.mpr ⟨ha, hra⟩)
      b (Finset.mem_filter.mpr ⟨hb, hab.symm.trans hra⟩)
      c (Finset.mem_filter.mpr ⟨hc', hbc.symm.trans (hab.symm.trans hra)⟩) ht
  have hstep := mf_biUnion (FreeLt K) (freeLt_empty K) (fun _ _ hA hBA => hA.subset hBA)
    ((Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))))
    (fun r => (Sm (2 * K) (N / r)).image (fun s => r * s)) (rg (2 * K)) hc hloc
  calc mf (FreeLt K) (Icc 1 N)
      = mf (FreeLt K) (((Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K)))).biUnion
          (fun r => (Sm (2 * K) (N / r)).image (fun s => r * s))) :=
        congrArg (mf (FreeLt K)) (Icc_eq_biUnion K N)
    _ = ∑ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
          mf (FreeLt K) ((Sm (2 * K) (N / r)).image (fun s => r * s)) := hstep
    _ = ∑ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
          mf (FreeLt K) (Sm (2 * K) (N / r)) := by
        apply Finset.sum_congr rfl
        intro r hr
        obtain ⟨hr1, hcop⟩ := Finset.mem_filter.mp hr
        have hr0 : 0 < r := (Finset.mem_Icc.mp hr1).1
        exact mf_image (FreeLt K) (FreeLt K) _ (fun s => r * s)
          (fun x y h => Nat.eq_of_mul_eq_mul_left hr0 h)
          (fun A => freeLt_image_mul hr0 hcop A)

end S302

namespace S302

open Finset

/-
# The truncated problem has a limit

Fix `K`. By `mf_decomp`, `g N = mf (FreeLt K) (Icc 1 N)` is the sum of `hT K (N / r)` over the
rough numbers `r ≤ N`, where `hT K m` is the largest free set of smooth numbers up to `m`.
Writing `hT K m` as the sum of its increments `HT K n` and exchanging the sums,
`g N = ∑ n ≤ N, HT K n * #{r ≤ N / n rough}`. The number of rough `r ≤ x` is `ρ x + O(1)`, and
`hT K N = O(√N)`, so `g N / N = ρ ∑ n ≤ N, HT K n / n + O(1 / √N)`. The partial sums are
monotone and bounded, hence convergent.
-/

/- ## Increments -/

/-- The largest set of `2 K`-smooth numbers up to `m` without triples of parameter `< K`. -/
noncomputable def hT (K m : ℕ) : ℕ := mf (FreeLt K) (Sm (2 * K) m)

theorem hT_mono (K : ℕ) {m m' : ℕ} (h : m ≤ m') : hT K m ≤ hT K m' :=
  mf_mono (Sm_mono _ h)

theorem Sm_zero (k : ℕ) : Sm k 0 = ∅ := by
  unfold Sm
  rw [Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), Finset.filter_empty]

theorem hT_zero (K : ℕ) : hT K 0 = 0 := by
  have h := mf_le_card (FreeLt K) (Sm (2 * K) 0)
  rw [Sm_zero, Finset.card_empty] at h
  exact Nat.le_zero.mp h

theorem hT_le (K m : ℕ) : hT K m ≤ 2 ^ (Nat.primesBelow (2 * K)).card * Nat.sqrt m :=
  (mf_le_card _ _).trans (card_Sm_le _ _)

/-- The increments of `hT K`. -/
noncomputable def HT (K n : ℕ) : ℕ := hT K n - hT K (n - 1)

theorem sum_HT (K m : ℕ) : ∑ n ∈ Icc 1 m, HT K n = hT K m := by
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), Finset.sum_empty, hT_zero]
  | succ m ih =>
    have hm : hT K m ≤ hT K (m + 1) := hT_mono K (Nat.le_succ m)
    rw [Finset.sum_Icc_succ_top (a := 1) (b := m) (by omega), ih]
    unfold HT
    rw [Nat.add_sub_cancel]
    omega

/- ## Rough numbers in an interval -/

/-- The number of `r ∈ [1, x]` coprime to all primes below `2 K`. -/
def Rc (K x : ℕ) : ℕ := ((Icc 1 x).filter (fun r => Nat.Coprime r (Q (2 * K)))).card

/-- The truncated problem as a sum over the increments. -/
theorem g_eq_sum (K N : ℕ) :
    mf (FreeLt K) (Icc 1 N) = ∑ n ∈ Icc 1 N, HT K n * Rc K (N / n) := by
  have h1 : ∀ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
      mf (FreeLt K) (Sm (2 * K) (N / r)) = ∑ n ∈ Icc 1 (N / r), HT K n :=
    fun r _ => (sum_HT K (N / r)).symm
  have hswap : ∀ (r n : ℕ), r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))) ∧
      n ∈ Icc 1 (N / r) ↔
      r ∈ (Icc 1 (N / n)).filter (fun r => Nat.Coprime r (Q (2 * K))) ∧ n ∈ Icc 1 N := by
    intro r n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hr1, hrN⟩, hcop⟩, hn1, hnr⟩
      have h := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hnr
      have h' : r * n ≤ N := by
        rw [mul_comm]
        exact h
      exact ⟨⟨⟨hr1, (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr h'⟩, hcop⟩, hn1,
        hnr.trans (Nat.div_le_self N r)⟩
    · rintro ⟨⟨⟨hr1, hrn⟩, hcop⟩, hn1, hnN⟩
      have h := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mp hrn
      have h' : n * r ≤ N := by
        rw [mul_comm]
        exact h
      exact ⟨⟨⟨hr1, hrn.trans (Nat.div_le_self N n)⟩, hcop⟩, hn1,
        (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr h'⟩
  rw [mf_decomp, Finset.sum_congr rfl h1, Finset.sum_comm' hswap]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_const, smul_eq_mul]
  exact mul_comm _ _

/-- Indicator of being coprime to all primes below `2 K`. -/
noncomputable def iota (K r : ℕ) : ℝ := if Nat.Coprime r (Q (2 * K)) then 1 else 0

theorem iota_nonneg (K r : ℕ) : 0 ≤ iota K r := by
  unfold iota
  split_ifs <;> norm_num

theorem iota_le_one (K r : ℕ) : iota K r ≤ 1 := by
  unfold iota
  split_ifs <;> norm_num

theorem iota_periodic (K r : ℕ) : iota K (r + Q (2 * K)) = iota K r := by
  unfold iota
  exact if_congr Nat.coprime_add_self_left rfl rfl

theorem Rc_cast (K x : ℕ) : (Rc K x : ℝ) = ∑ r ∈ Icc 1 x, iota K r := by
  unfold Rc iota
  rw [Finset.sum_boole]

/-- The number of rough residues in one period. -/
noncomputable def phiQ (K : ℕ) : ℝ := ∑ j ∈ range (Q (2 * K)), iota K j

/-- The density of the rough numbers. -/
noncomputable def rho (K : ℕ) : ℝ := phiQ K / (Q (2 * K) : ℝ)

theorem phiQ_nonneg (K : ℕ) : 0 ≤ phiQ K :=
  Finset.sum_nonneg (fun j _ => iota_nonneg K j)

theorem phiQ_le (K : ℕ) : phiQ K ≤ (Q (2 * K) : ℝ) := by
  unfold phiQ
  calc ∑ j ∈ range (Q (2 * K)), iota K j ≤ ∑ _j ∈ range (Q (2 * K)), (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => iota_le_one K j)
    _ = (Q (2 * K) : ℝ) := by simp

theorem phiQ_pos (K : ℕ) : 0 < phiQ K := by
  have hQ := Q_pos (2 * K)
  have h := (sum_Icc_periodic_bounds (iota K) (Q (2 * K)) hQ (iota_periodic K)
    (iota_nonneg K) 1).2
  have h1 : ∑ r ∈ Icc 1 1, iota K r = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    unfold iota
    simp
  have h' : (1 : ℝ) ≤ (((1 / Q (2 * K) : ℕ) : ℝ) + 1) * phiQ K := le_of_eq_of_le h1.symm h
  have h2 : ((1 / Q (2 * K) : ℕ) : ℝ) ≤ 1 := by
    have h3 : 1 / Q (2 * K) ≤ 1 := Nat.div_le_self 1 _
    exact_mod_cast h3
  have h3 := phiQ_nonneg K
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3]

theorem rho_pos (K : ℕ) : 0 < rho K :=
  div_pos (phiQ_pos K) (by exact_mod_cast Q_pos (2 * K))

theorem rho_le_one (K : ℕ) : rho K ≤ 1 := by
  unfold rho
  rw [div_le_one (by exact_mod_cast Q_pos (2 * K))]
  exact phiQ_le K

/-- The rough numbers up to `x`: `ρ x` up to an error `≤ φ`. -/
theorem Rc_bounds (K x : ℕ) : |(Rc K x : ℝ) - rho K * x| ≤ phiQ K := by
  have hQ := Q_pos (2 * K)
  have hQR : (0 : ℝ) < (Q (2 * K) : ℝ) := by exact_mod_cast hQ
  have hb := sum_Icc_periodic_bounds (iota K) (Q (2 * K)) hQ (iota_periodic K)
    (iota_nonneg K) x
  have hlo : ((x / Q (2 * K) : ℕ) : ℝ) * phiQ K ≤ (Rc K x : ℝ) := by
    rw [Rc_cast]
    exact hb.1
  have hhi : (Rc K x : ℝ) ≤ (((x / Q (2 * K) : ℕ) : ℝ) + 1) * phiQ K := by
    rw [Rc_cast]
    exact hb.2
  have hφ0 := phiQ_nonneg K
  have hk1 : ((x / Q (2 * K) : ℕ) : ℝ) ≤ (x : ℝ) / (Q (2 * K) : ℝ) := Nat.cast_div_le
  have hk2 : (x : ℝ) / (Q (2 * K) : ℝ) < ((x / Q (2 * K) : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hQR]
    have h := Nat.lt_mul_div_succ x hQ
    have h2 : (x : ℝ) < ((Q (2 * K) * (x / Q (2 * K) + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith
  have hρ : rho K * x = (x : ℝ) / (Q (2 * K) : ℝ) * phiQ K := by
    unfold rho
    ring
  have e1 := mul_nonneg (sub_nonneg.mpr hk1) hφ0
  have e2 : 0 ≤ (((x / Q (2 * K) : ℕ) : ℝ) + 1 - (x : ℝ) / (Q (2 * K) : ℝ)) * phiQ K :=
    mul_nonneg (by linarith) hφ0
  rw [hρ, abs_le]
  constructor
  · nlinarith [e1, e2, hlo, hhi]
  · nlinarith [e1, e2, hlo, hhi]

theorem Rc_div_bound (K N n : ℕ) (hn : 1 ≤ n) :
    |(Rc K (N / n) : ℝ) - rho K * ((N : ℝ) / n)| ≤ (Q (2 * K) : ℝ) + 1 := by
  have h1 := Rc_bounds K (N / n)
  have hφ := phiQ_le K
  have hρ0 := (rho_pos K).le
  have hρ1 := rho_le_one K
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hk1 : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
  have hk2 : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hnR]
    have h := Nat.lt_mul_div_succ N hn
    have h2 : (N : ℝ) < ((n * (N / n + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith
  have hδ0 : 0 ≤ rho K * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) :=
    mul_nonneg hρ0 (sub_nonneg.mpr hk1)
  have hδ1 : rho K * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) ≤ 1 := by
    calc rho K * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) ≤ 1 * 1 :=
          mul_le_mul hρ1 (by linarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1
  rw [abs_le] at h1 ⊢
  constructor
  · nlinarith [h1.1, h1.2, hδ0, hδ1]
  · nlinarith [h1.1, h1.2, hδ0, hδ1]

/- ## The main comparison -/

/-- The partial sums `∑ n ≤ N, HT K n / n`. -/
noncomputable def PT (K N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, (HT K n : ℝ) / n

theorem PT_mono (K : ℕ) : Monotone (PT K) := by
  intro a b hab
  unfold PT
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
  intro n _ _
  positivity

theorem PT_zero (K : ℕ) : PT K 0 = 0 := by
  unfold PT
  rw [Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), Finset.sum_empty]

theorem g_sub_le (K N : ℕ) :
    |(mf (FreeLt K) (Icc 1 N) : ℝ) - rho K * N * PT K N|
      ≤ ((Q (2 * K) : ℝ) + 1) * hT K N := by
  have h1 : (mf (FreeLt K) (Icc 1 N) : ℝ)
      = ∑ n ∈ Icc 1 N, (HT K n : ℝ) * (Rc K (N / n) : ℝ) := by
    rw [g_eq_sum K N, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Nat.cast_mul]
  have h2 : rho K * N * PT K N
      = ∑ n ∈ Icc 1 N, (HT K n : ℝ) * (rho K * ((N : ℝ) / n)) := by
    unfold PT
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have h3 : ∑ n ∈ Icc 1 N, (HT K n : ℝ) = (hT K N : ℝ) := by
    exact_mod_cast sum_HT K N
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc |∑ n ∈ Icc 1 N, ((HT K n : ℝ) * (Rc K (N / n) : ℝ)
          - (HT K n : ℝ) * (rho K * ((N : ℝ) / n)))|
      ≤ ∑ n ∈ Icc 1 N, |(HT K n : ℝ) * (Rc K (N / n) : ℝ)
          - (HT K n : ℝ) * (rho K * ((N : ℝ) / n))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N, (HT K n : ℝ) * ((Q (2 * K) : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hb := Rc_div_bound K N n hn1
        have hH : (0 : ℝ) ≤ (HT K n : ℝ) := Nat.cast_nonneg _
        rw [← mul_sub, abs_mul, abs_of_nonneg hH]
        exact mul_le_mul_of_nonneg_left hb hH
    _ = ((Q (2 * K) : ℝ) + 1) * hT K N := by
        rw [← Finset.sum_mul, h3]
        ring

/-- The constant in the error term. -/
noncomputable def BT (K : ℕ) : ℝ :=
  ((Q (2 * K) : ℝ) + 1) * (2 : ℝ) ^ (Nat.primesBelow (2 * K)).card

theorem BT_nonneg (K : ℕ) : 0 ≤ BT K := by
  unfold BT
  positivity

theorem g_div_sub_le (K N : ℕ) (hN : 1 ≤ N) :
    |(mf (FreeLt K) (Icc 1 N) : ℝ) / N - rho K * PT K N| ≤ BT K / Real.sqrt N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNR.ne'
  have h1 := g_sub_le K N
  have h2 : (hT K N : ℝ) ≤ (2 : ℝ) ^ (Nat.primesBelow (2 * K)).card * Real.sqrt N := by
    have h3 : hT K N ≤ 2 ^ (Nat.primesBelow (2 * K)).card * Nat.sqrt N := hT_le K N
    have h4 : (hT K N : ℝ) ≤ (2 : ℝ) ^ (Nat.primesBelow (2 * K)).card * (Nat.sqrt N : ℝ) := by
      exact_mod_cast h3
    have h5 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
    have h6 : (0 : ℝ) ≤ (2 : ℝ) ^ (Nat.primesBelow (2 * K)).card := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    linarith
  have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNR.le
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hQ0 : (0 : ℝ) ≤ (Q (2 * K) : ℝ) + 1 := by positivity
  have h7 : (mf (FreeLt K) (Icc 1 N) : ℝ) / N - rho K * PT K N
      = ((mf (FreeLt K) (Icc 1 N) : ℝ) - rho K * N * PT K N) / N := by
    rw [sub_div]
    congr 1
    rw [eq_div_iff hN0]
    ring
  rw [h7, abs_div, abs_of_pos hNR, div_le_div_iff₀ hNR hs0]
  calc |(mf (FreeLt K) (Icc 1 N) : ℝ) - rho K * N * PT K N| * Real.sqrt N
      ≤ (((Q (2 * K) : ℝ) + 1) * hT K N) * Real.sqrt N :=
        mul_le_mul_of_nonneg_right h1 hs0.le
    _ ≤ (((Q (2 * K) : ℝ) + 1) * ((2 : ℝ) ^ (Nat.primesBelow (2 * K)).card * Real.sqrt N))
          * Real.sqrt N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hQ0) hs0.le
    _ = ((Q (2 * K) : ℝ) + 1) * (2 : ℝ) ^ (Nat.primesBelow (2 * K)).card
          * (Real.sqrt N * Real.sqrt N) := by ring
    _ = BT K * N := by
        rw [hs]
        rfl

/-- The partial sums are bounded. -/
theorem PT_le (K N : ℕ) : PT K N ≤ (1 + BT K) / rho K := by
  have hρ := rho_pos K
  have hB := BT_nonneg K
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · rw [h0, PT_zero]
    exact div_nonneg (by linarith) hρ.le
  · have hNR : (1 : ℝ) ≤ N := by exact_mod_cast h0
    have h1 := g_div_sub_le K N h0
    have h2 : (mf (FreeLt K) (Icc 1 N) : ℝ) / N ≤ 1 := by
      rw [div_le_one (by linarith)]
      have h3 : mf (FreeLt K) (Icc 1 N) ≤ N := by
        have h4 := mf_le_card (FreeLt K) (Icc 1 N)
        simpa using h4
      exact_mod_cast h3
    have h3 : BT K / Real.sqrt N ≤ BT K := by
      apply div_le_self hB
      rw [Real.one_le_sqrt]
      exact hNR
    have h4 := (abs_le.mp h1).1
    rw [le_div_iff₀ hρ]
    linarith

/-- The truncated problem has a limit. -/
theorem truncated_limit (K : ℕ) : ∃ c : ℝ,
    Filter.Tendsto (fun N : ℕ => (mf (FreeLt K) (Icc 1 N) : ℝ) / N) Filter.atTop (nhds c) := by
  have hbdd : BddAbove (Set.range (PT K)) := by
    refine ⟨(1 + BT K) / rho K, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact PT_le K N
  have hPlim := tendsto_atTop_ciSup (PT_mono K) hbdd
  have hB : Filter.Tendsto (fun N : ℕ => BT K / Real.sqrt N) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hBneg : Filter.Tendsto (fun N : ℕ => -(BT K / Real.sqrt N)) Filter.atTop (nhds 0) := by
    have h := hB.neg
    rw [neg_zero] at h
    exact h
  have he : Filter.Tendsto
      (fun N : ℕ => (mf (FreeLt K) (Icc 1 N) : ℝ) / N - rho K * PT K N)
      Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hBneg hB
    · rw [Filter.eventually_atTop]
      exact ⟨1, fun N hN => (abs_le.mp (g_div_sub_le K N hN)).1⟩
    · rw [Filter.eventually_atTop]
      exact ⟨1, fun N hN => (abs_le.mp (g_div_sub_le K N hN)).2⟩
  refine ⟨rho K * (⨆ i, PT K i) + 0, ?_⟩
  have h := (hPlim.const_mul (rho K)).add he
  refine h.congr (fun N => ?_)
  ring

end S302

namespace S302

open Finset

/-
# Erdős problem 302: the limit of `f(N) / N` exists

`f N` is the largest size of a subset of `{1, …, N}` without distinct `a, b, c` with
`1 / a = 1 / b + 1 / c`. For every `M`, the problem restricted to triples of parameter
`v < 2 ^ 2 ^ M` has a limit (`truncated_limit`), and it differs from the full problem by at most
`ε M * N` for all `N`, with `ε M → 0` (`pruning`). Hence `f N / N` is a Cauchy sequence.
-/

theorem limit_exists_of_mf :
    ∃ c : ℝ, Filter.Tendsto (fun N : ℕ => (mf FreeAll (Icc 1 N) : ℝ) / N) Filter.atTop
      (nhds c) := by
  obtain ⟨ε, hε, hprune⟩ := pruning
  choose c hc using fun M : ℕ => truncated_limit (2 ^ 2 ^ M)
  have hclose : ∀ M N : ℕ, |(mf FreeAll (Icc 1 N) : ℝ) / N
      - (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N) : ℝ) / N| ≤ ε M := by
    intro M N
    have h1 : (mf FreeAll (Icc 1 N) : ℝ) ≤ (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N) : ℝ) := by
      exact_mod_cast mf_freeAll_le_mf_freeLt (2 ^ 2 ^ M) (Icc 1 N)
    have h2 := hprune M N
    have hε0 : 0 ≤ ε M := by
      have h3 := hprune M 1
      have h4 : (mf FreeAll (Icc 1 1) : ℝ) ≤ (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 1) : ℝ) := by
        exact_mod_cast mf_freeAll_le_mf_freeLt (2 ^ 2 ^ M) (Icc 1 1)
      simp only [Nat.cast_one, mul_one] at h3
      linarith
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0]
      simpa using hε0
    · have hNR : (0 : ℝ) < N := by exact_mod_cast h0
      have h5 := mul_nonneg hε0 hNR.le
      rw [← sub_div, abs_div, abs_of_pos hNR, div_le_iff₀ hNR, abs_le]
      constructor
      · linarith
      · linarith
  have hcau : CauchySeq (fun N : ℕ => (mf FreeAll (Icc 1 N) : ℝ) / N) := by
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    obtain ⟨M, hM⟩ := (hε.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3))).exists
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff'.mp (hc M).cauchySeq (δ / 3) (by positivity)
    refine ⟨N₀, fun n hn => ?_⟩
    have h1 := abs_le.mp (hclose M n)
    have h2 := abs_le.mp (hclose M N₀)
    have h3 : |(mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 n) : ℝ) / n
        - (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N₀) : ℝ) / N₀| < δ / 3 := by
      have h := hN₀ n hn
      rwa [Real.dist_eq] at h
    have h3' := abs_lt.mp h3
    show dist ((mf FreeAll (Icc 1 n) : ℝ) / n) ((mf FreeAll (Icc 1 N₀) : ℝ) / N₀) < δ
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]
    · linarith [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]
  exact cauchySeq_tendsto_of_complete hcau

end S302


/- The additional argument below gives a series with nonnegative rational
terms for the deficit from an explicit upper bound. Each term only needs
finite hypergraphs on smooth numbers. First we give executable definitions. -/
namespace S302

open Filter Finset
open scoped Topology

def vertices (k m : ℕ) : Finset ℕ :=
  (Icc 1 m).filter fun n => ∀ p ∈ n.primeFactors, p < k

theorem vertices_eq (k m : ℕ) : vertices k m = Sm k m := by
  ext n
  rw [vertices, mem_filter, mem_Icc, mem_Sm]
  refine and_congr_right fun ⟨h1, _⟩ => ?_
  have hn : n ≠ 0 := by omega
  constructor
  · exact fun h => sm_eq_self hn fun p hp hd => h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)
  · intro h p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have ht := hp.factorization_pos_of_dvd hn hd
    rw [← h, factorization_sm_apply] at ht
    split_ifs at ht with hh
    · exact hh
    · exact absurd ht (lt_irrefl 0)

def rankAt (K m : ℕ) : ℕ :=
  ((vertices (2 * K) m).powerset.filter fun A =>
    ∀ d ∈ Icc 1 m, ∀ u ∈ Ico 1 K, ∀ v ∈ Ioo u K, Nat.Coprime u v →
      d*u*v ∈ A → d*u*(u+v) ∈ A → d*v*(u+v) ∉ A).sup Finset.card

theorem rankAt_eq (K m : ℕ) : rankAt K m = hT K m := by
  unfold rankAt hT mf
  rw [vertices_eq]
  congr 1
  ext A
  simp only [mem_filter, mem_powerset]
  refine and_congr_right fun hA => ?_
  constructor
  · rintro h a ha b hb c hc ⟨d,u,v,hd,hu,huv,hv,hcop,rfl,rfl,rfl⟩
    have hdm : d ≤ m := calc
      d ≤ d*u := Nat.le_mul_of_pos_right _ hu
      _ ≤ d*u*v := Nat.le_mul_of_pos_right _ (hu.trans huv)
      _ ≤ m := (mem_Sm.mp (hA ha)).1.2
    exact h d (mem_Icc.mpr ⟨hd,hdm⟩) u (mem_Ico.mpr ⟨hu,huv.trans hv⟩)
      v (mem_Ioo.mpr ⟨huv,hv⟩) hcop ha hb hc
  · intro h d hd u hu v hv hcop ha hb hc
    exact h _ ha _ hb _ hc ⟨d,u,v,(mem_Icc.mp hd).1,(mem_Ico.mp hu).1,
      (mem_Ioo.mp hv).1,(mem_Ioo.mp hv).2,hcop,rfl,rfl,rfl⟩

def scale (K : ℕ) := 2 ^ (Nat.primesBelow (2 * K)).card
def radius (K : ℕ) := 4 * scale K * 2 ^ K

def upper (K : ℕ) : ℚ :=
  ((∑ j ∈ range (Q (2*K)), if Nat.Coprime j (Q (2*K)) then (1 : ℚ) else 0) / Q (2*K)) *
  (∑ n ∈ Icc 1 ((radius K)^2), ((rankAt K n - rankAt K (n-1) : ℕ) : ℚ) / n) +
  2 * (1/2 : ℚ)^K

theorem upper_eq (K : ℕ) :
    (upper K : ℝ) = rho K * PT K ((radius K)^2) + 2 * (1/2 : ℝ)^K := by
  simp [upper, rho, phiQ, iota, PT, HT, rankAt_eq]

/- On a block from J² to (2J)², bound the sum of all increments by the
number of smooth integers up to (2J)², and all denominators below by J². -/
theorem block_le (K J : ℕ) (hj : 0 < J) :
    PT K ((2 * J)^2) - PT K (J^2) ≤ 2 * (scale K : ℝ) / J := by
  have hs : Icc 1 (J^2) ⊆ Icc 1 ((2 * J)^2) :=
    Icc_subset_Icc_right (Nat.pow_le_pow_left (by omega) _)
  rw [PT, PT, ← sum_sdiff_eq_sub hs]
  calc
    _ ≤ ∑ n ∈ Icc 1 ((2*J)^2) \ Icc 1 (J^2), (HT K n : ℝ) / (J : ℝ)^2 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn, hne⟩ := mem_sdiff.mp hn
      have h : J^2 ≤ n := le_of_not_ge fun h => hne (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, h⟩)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast h)
    _ ≤ ∑ n ∈ Icc 1 ((2*J)^2), (HT K n : ℝ) / (J : ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)
    _ ≤ ((scale K * (2 * J) : ℕ) : ℝ) / (J : ℝ)^2 := by
      rw [← sum_div, ← Nat.cast_sum, sum_HT]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := hT_le K ((2*J)^2)
      rw [Nat.sqrt_eq'] at h
      exact_mod_cast h
    _ = _ := by push_cast; field_simp

theorem PT_tail (K J N : ℕ) (hj : 0 < J) :
    PT K N ≤ PT K (J^2) + 4 * (scale K : ℝ) / J := by
  have h : ∀ t : ℕ, PT K ((2^t * J)^2) + 4 * (scale K : ℝ) / (↑(2^t * J : ℕ)) ≤
      PT K (J^2) + 4 * (scale K : ℝ) / J := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ' (2 : ℕ) t, mul_assoc (2 : ℕ) (2^t) J]
      apply le_trans _ ih
      have hpos : 0 < 2^t * J := by positivity
      have he : 4 * (scale K : ℝ) / ↑(2 * (2^t * J) : ℕ) =
          2 * (scale K : ℝ) / ↑(2^t * J : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [he, show 4 * (scale K : ℝ) / ↑(2^t * J : ℕ) =
          2 * (scale K : ℝ) / ↑(2^t * J : ℕ) + 2 * (scale K : ℝ) / ↑(2^t * J : ℕ) by ring,
        ← add_assoc]
      exact add_le_add (sub_le_iff_le_add'.mp (block_le K _ hpos)) le_rfl
  have hN : N ≤ (2^N * J)^2 := calc
    N ≤ 2^N := (Nat.lt_two_pow_self).le
    _ ≤ 2^N * J := Nat.le_mul_of_pos_right _ hj
    _ ≤ (2^N * J)^2 := Nat.le_self_pow (by decide) _
  exact (PT_mono K hN).trans ((le_add_of_nonneg_right (by positivity)).trans (h N))


theorem upper_bounds (K : ℕ) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => (mf (FreeLt K) (Icc 1 N) : ℝ) / N) atTop (𝓝 x)) :
    x + (1/2 : ℝ)^K ≤ (upper K : ℝ) ∧ (upper K : ℝ) ≤ x + 2 * (1/2 : ℝ)^K := by
  have hB : Filter.Tendsto (fun N : ℕ => BT K / Real.sqrt N) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hBneg : Filter.Tendsto (fun N : ℕ => -(BT K / Real.sqrt N)) Filter.atTop (nhds 0) := by
    have h := hB.neg
    rw [neg_zero] at h
    exact h
  have he : Filter.Tendsto
      (fun N : ℕ => (mf (FreeLt K) (Icc 1 N) : ℝ) / N - rho K * PT K N)
      Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hBneg hB
    · rw [Filter.eventually_atTop]
      exact ⟨1, fun N hN => (abs_le.mp (g_div_sub_le K N hN)).1⟩
    · rw [Filter.eventually_atTop]
      exact ⟨1, fun N hN => (abs_le.mp (g_div_sub_le K N hN)).2⟩

  have ht : Tendsto (fun n => rho K * PT K n) atTop (𝓝 x) := by
    simpa using hx.sub he
  have hp : 0 < scale K := by unfold scale; positivity
  have hj : 0 < radius K := by unfold radius; positivity
  have htail : 4 * (scale K : ℝ) / radius K = (1/2 : ℝ)^K := by
    unfold radius
    push_cast
    rw [div_pow, one_pow]
    field_simp
  have hl : rho K * PT K ((radius K)^2) ≤ x :=
    ge_of_tendsto ht <| (eventually_ge_atTop ((radius K)^2)).mono fun n hn =>
      mul_le_mul_of_nonneg_left (PT_mono K hn) (rho_pos K).le
  have hu : x ≤ rho K * PT K ((radius K)^2) + (1/2 : ℝ)^K := by
    apply le_of_tendsto ht
    refine Eventually.of_forall fun n => ?_
    have hh := PT_tail K (radius K) n hj
    rw [htail] at hh
    apply le_trans (mul_le_mul_of_nonneg_left hh (rho_pos K).le)
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (rho_le_one K))
  rw [upper_eq]
  constructor <;> linarith

/- Uniform pruning bounds the error of the whole series, including the part
coming from discarding triples with large parameters. -/
theorem series_estimate (x : ℝ)
    (hx : Tendsto (fun N : ℕ => (mf FreeAll (Icc 1 N) : ℝ) / N) atTop (𝓝 x)) :
    Antitone (fun K => (upper K : ℝ)) ∧
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ M K : ℕ, 2 ^ 2 ^ M ≤ K →
      x ≤ (upper K : ℝ) ∧ (upper K : ℝ) ≤ x + ε M + 2 * (1/2 : ℝ)^K := by
  choose c hc using truncated_limit
  have ha : Antitone c := by
    intro i j hij
    refine le_of_tendsto_of_tendsto' (hc j) (hc i) fun n => ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply Nat.cast_le.mpr
    apply mf_mono_prop
    rintro A h a ha b hb d hd ⟨r,u,v,hr,hu,huv,hv,hcop,he⟩
    exact h a ha b hb d hd ⟨r,u,v,hr,hu,huv,hv.trans_le hij,hcop,he⟩
  have hb := fun K => upper_bounds K (hc K)
  constructor
  · apply antitone_nat_of_succ_le
    intro k
    have h := (hb (k + 1)).2
    rw [pow_succ] at h
    linarith [(hb k).1, ha (Nat.le_succ k)]
  obtain ⟨ε, hε, hp⟩ := pruning
  refine ⟨ε, hε, fun m k hmk => ?_⟩
  have hl : x ≤ c k := by
    refine le_of_tendsto_of_tendsto' hx (hc k) fun n => ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (mf_freeAll_le_mf_freeLt k _))
      (Nat.cast_nonneg n)
  have hu : c (2 ^ 2 ^ m) ≤ x + ε m := by
    refine le_of_tendsto_of_tendsto (hc _) (hx.add_const (ε m)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    exact hp m n
  exact ⟨hl.trans ((le_add_of_nonneg_right (by positivity)).trans (hb k).1),
    (hb k).2.trans (add_le_add ((ha hmk).trans hu) le_rfl)⟩

theorem series_sum (x : ℝ)
    (hx : Tendsto (fun N : ℕ => (mf FreeAll (Icc 1 N) : ℝ) / N) atTop (𝓝 x)) :
    HasSum (fun k : ℕ => (upper k : ℝ) - (upper (k+1) : ℝ)) ((upper 0 : ℝ) - x) := by
  obtain ⟨ha, ε, hε, hb⟩ := series_estimate x hx
  have ht : Tendsto (fun k => (upper k : ℝ)) atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨m, hm⟩ := (hε.eventually (gt_mem_nhds (half_pos hδ))).exists
    have hd : Tendsto (fun k : ℕ => 2 * (1/2 : ℝ)^k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul 2
    filter_upwards [eventually_ge_atTop (2 ^ 2 ^ m),
      hd.eventually (gt_mem_nhds (half_pos hδ))] with k hk hdk
    obtain ⟨hl, hu⟩ := hb m k hk
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sub_nonneg.mpr (ha (Nat.le_succ k)))]
  simp_rw [sum_range_sub' (fun k => (upper k : ℝ))]
  exact ht.const_sub _

end S302

/-- An absolutely convergent series of explicit rationals, using only
finite counts on numbers with prime factors below twice the index. -/
noncomputable def OMA.answer : ℝ :=
  (S302.upper 0 : ℝ) - ∑' k : ℕ, ((S302.upper k : ℝ) - (S302.upper (k+1) : ℝ))

theorem OMA.solution : Erdos302.erdos_302.parts.i.answer = OMA.answer → type_of% @Erdos302.erdos_302.parts.i := by
  intro ha f hf
  obtain ⟨x, hx⟩ := S302.limit_exists_of_mf
  rw [ha, OMA.answer, (S302.series_sum x hx).tsum_eq, sub_sub_cancel]
  exact hx.congr (fun N => by rw [S302.f_eq_mf f hf N])
