import FormalConjectures.ErdosProblems.«587»

/-! # Interval reduction for Erdős Problem 587
Credit: @bigdegenenergy
-/

namespace OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R2

open Filter
open scoped BigOperators

/-- Consecutive intervals satisfy a cube-root bound with no logarithmic loss. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (∀ S ⊆ A, S ≠ ⊥ → ¬ IsSquare (∑ n ∈ S, n)) →
    (∃ a b : ℕ, A = Finset.Icc a b) → A.card ^ 3 ≤ 512 * N

/-- The remaining bound, restricted to admissible sets which are not intervals. -/
def H2 : Prop :=
  ∃ (O : ℕ) (C : ℝ), 0 < O ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ S ⊆ A, S ≠ ⊥ → ¬ IsSquare (∑ n ∈ S, n)) →
      (¬ ∃ a b : ℕ, A = Finset.Icc a b) →
      (A.card : ℝ) ≤ C * Real.nthRoot 3 N * (N : ℝ).log ^ O

/-- For an offset `d = r*q + t`, shift each of the first `r` elements by `q`,
    and shift the last `t` elements one extra step. -/
lemma interval_sums (a k r d : ℕ) (hr : 0 < r) (hrk : r ≤ k)
    (hd : d ≤ r * (k - r)) :
    ∃ S : Finset ℕ, S ⊆ Finset.Ico a (a + k) ∧ S ≠ ⊥ ∧
      ∑ n ∈ S, n = (∑ i ∈ Finset.range r, (a + i)) + d := by
  let q := d / r
  let t := d % r
  have ht : t < r := Nat.mod_lt _ hr
  have hdiv : r * q + t = d := by
    simpa [q, t, Nat.add_comm] using Nat.mod_add_div d r
  have hq : q ≤ k - r := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h hr
    omega
  have hq' (h : q = k - r) : t = 0 := by
    rw [h] at hdiv
    omega
  let cut := r - t
  have hcut : cut + t = r := by dsimp [cut]; omega
  let g (i : ℕ) : ℕ := if i < cut then 0 else 1
  let f (i : ℕ) := a + i + q + g i
  have hf : StrictMono f := by
    intro i j hij
    change i < j at hij
    dsimp [f, g]
    split <;> split <;> omega
  refine ⟨(Finset.range r).image f, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    have hi' := Finset.mem_range.mp hi
    apply Finset.mem_Ico.mpr
    change a ≤ a + i + q + g i ∧ a + i + q + g i < a + k
    constructor
    · exact (Nat.le_add_right a i).trans
        ((Nat.le_add_right (a + i) q).trans (Nat.le_add_right (a + i + q) (g i)))
    · dsimp [g]
      split
      · omega
      · have hlt : q < k - r := by
          by_contra! h
          have ht0 := hq' (by omega)
          dsimp [cut] at *
          omega
        omega
  · intro hempty
    have hmem : f 0 ∈ (Finset.range r).image f :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr, rfl⟩
    rw [hempty] at hmem
    simp at hmem
  · have hg₁ : (∑ i ∈ Finset.range cut, g i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact if_pos (Finset.mem_range.mp hi)
    have hg₂ : (∑ i ∈ Finset.range t, g (cut + i)) = t := by
      have he (i : ℕ) : g (cut + i) = 1 := by
        dsimp [g]
        exact if_neg (by omega)
      simp [he]
    have hg : (∑ i ∈ Finset.range r, g i) = t := by
      rw [← hcut, Finset.sum_range_add, hg₁, hg₂, zero_add]
    rw [Finset.sum_image (fun _ _ _ _ h => hf.injective h)]
    change (∑ i ∈ Finset.range r, (a + i + q + g i)) = _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hg]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_assoc, Nat.cast_id, hdiv]

/-- The covered interval must end before the next square above its left endpoint. -/
theorem interval_case : H1 := by
  intro N A hN hA hfree hinterval
  obtain ⟨a, b, hab⟩ := hinterval
  let k := A.card
  change k ^ 3 ≤ 512 * N
  by_cases hk : k < 2
  · have h : k ≤ 1 := by omega
    have hh : k ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left h 3
    omega
  let r := k / 2
  have hr : 0 < r := by dsimp [r]; omega
  have hrk : r ≤ k - r := by dsimp [r]; omega
  have hkr : k ≤ 3 * r := by dsimp [r] at *; omega
  have hcard : k = b + 1 - a := by simp [k, hab, Nat.card_Icc]
  have hI : A = Finset.Ico a (a + k) := by
    rw [hab]
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hmem {i : ℕ} (hi : i < r) : a + i ∈ Finset.Icc 1 N := by
    apply hA
    rw [hI, Finset.mem_Ico]
    omega
  let L := ∑ i ∈ Finset.range r, (a + i)
  have hL : L ≤ r * N := by
    calc
      L ≤ ∑ _i ∈ Finset.range r, N :=
        Finset.sum_le_sum fun _ hi => (Finset.mem_Icc.mp (hmem (Finset.mem_range.mp hi))).2
      _ = r * N := by simp
  have hLpos : 0 < L := by
    have ha : 1 ≤ a := by simpa using (Finset.mem_Icc.mp (hmem hr)).1
    have h : a + 0 ≤ L :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (a + i)) (Finset.mem_range.mpr hr)
    omega
  let x := Nat.sqrt L
  have hx : 0 < x := Nat.sqrt_pos.mpr hLpos
  have hxlo : x ^ 2 ≤ L := Nat.sqrt_le' L
  have hxhi : L < (x + 1) ^ 2 := Nat.lt_succ_sqrt' L
  have hgap : L + r * (k - r) < (x + 1) ^ 2 := by
    by_contra! h
    let d := (x + 1) ^ 2 - L
    have hd : d ≤ r * (k - r) := by dsimp [d]; omega
    obtain ⟨S, hS, hne, hsum⟩ := interval_sums a k r d hr (by omega) hd
    apply hfree S (hI.symm ▸ hS) hne
    refine ⟨x + 1, ?_⟩
    change (∑ n ∈ S, n) = (x + 1) * (x + 1)
    rw [hsum]
    change L + d = (x + 1) * (x + 1)
    dsimp [d]
    rw [Nat.add_sub_of_le hxhi.le, pow_two]
  have ht : r ^ 2 ≤ r * (k - r) := by
    simpa [pow_two] using Nat.mul_le_mul_left r hrk
  have hrx : r ^ 2 ≤ 4 * x := by nlinarith
  have hh : r ^ 2 * (r ^ 2) ≤ (4 * x) * (4 * x) := Nat.mul_le_mul hrx hrx
  have hfin : r * r ^ 3 ≤ r * (16 * N) := by
    have hupper := Nat.mul_le_mul_left 16 (hxlo.trans hL)
    nlinarith only [hh, hupper]
  have hc : r ^ 3 ≤ 16 * N := Nat.le_of_mul_le_mul_left hfin hr
  calc
    k ^ 3 ≤ (3 * r) ^ 3 := Nat.pow_le_pow_left hkr 3
    _ = 27 * r ^ 3 := by ring
    _ ≤ 512 * N := by omega

/-- The supremum is attained. Use the interval bound on interval maximizers,
    absorbing its constant since eventually `log N ≥ 1`. -/
theorem main : H1 → H2 → type_of% @Erdos587.erdos_587.variants.nguyen_vu := by
  classical
  intro h1 h2
  obtain ⟨O, C, hO, hC, hrest⟩ := h2
  refine ⟨O, hO, max C 8, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ).log :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hrest, hlog, eventually_ge_atTop (1 : ℕ)] with N hrestN hlogN hN
  let F := (Finset.Icc 1 N).powerset.filter fun A =>
    ∀ S ⊆ A, S ≠ ⊥ → ¬ IsSquare (∑ n ∈ S, n)
  have hF : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro S hS hne
    exact (hne (Finset.subset_empty.mp hS)).elim
  obtain ⟨A, hAmem, hmax⟩ := F.exists_mem_eq_sup hF Finset.card
  obtain ⟨hAsub, hAfree⟩ := Finset.mem_filter.mp hAmem
  change ((F.sup Finset.card : ℕ) : ℝ) ≤ _
  rw [hmax]
  have hn : 0 ≤ (N : ℝ) := by positivity
  have hroot : 0 ≤ Real.nthRoot 3 N := by
    rw [Real.nthRoot_of_nonneg hn]
    positivity
  have hp : 1 ≤ (N : ℝ).log ^ O := one_le_pow₀ hlogN
  by_cases hI : ∃ a b : ℕ, A = Finset.Icc a b
  · have hcube : (A.card : ℝ) ^ 3 ≤ 512 * (N : ℝ) := by
      exact_mod_cast h1 N A (by omega) (Finset.mem_powerset.mp hAsub) hAfree hI
    have hpow : (Real.nthRoot 3 N) ^ (3 : ℕ) = (N : ℝ) :=
      Real.pow_nthRoot _ (Or.inl ⟨by decide, hn⟩)
    have hbound : (A.card : ℝ) ≤ 8 * Real.nthRoot 3 N := by
      apply le_of_not_gt
      intro h
      have hlt := pow_lt_pow_left₀ h (mul_nonneg (by norm_num) hroot)
        (by decide : (3 : ℕ) ≠ 0)
      rw [mul_pow, hpow] at hlt
      norm_num at hlt
      exact (not_lt_of_ge hcube) hlt
    calc
      (A.card : ℝ) ≤ 8 * Real.nthRoot 3 N := hbound
      _ ≤ max C 8 * Real.nthRoot 3 N := mul_le_mul_of_nonneg_right (le_max_right _ _) hroot
      _ ≤ max C 8 * Real.nthRoot 3 N * (N : ℝ).log ^ O :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) hroot) hp
  · exact (hrestN A (Finset.mem_powerset.mp hAsub) hAfree hI).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hroot)
        (le_trans zero_le_one hp))

end OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R2
