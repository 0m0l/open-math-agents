import OMAStatements.S_mo_470186
import Mathlib

open OMA.S_mo_470186 in
theorem OMA.aux_count {ι : Type} (lam : ι → ℝ) (h : PolyCount lam) :
    ∃ d : ℕ, Summable (fun i => ((1 + |lam i|) ^ (d + 2))⁻¹) := by
  obtain ⟨C, d, hC⟩ := h
  refine ⟨d, ?_⟩
  have hC0 : 0 ≤ C := by
    have := (hC 0 le_rfl).2
    simp only [add_zero, one_pow, mul_one] at this
    exact le_trans (Nat.cast_nonneg _) this
  have hs : Summable (fun j : ℕ => (C * 2 ^ d) * (((j : ℝ) + 1) ^ 2)⁻¹) := by
    apply Summable.mul_left
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa [one_div] using this
  have hg : ∀ i, 0 ≤ ((1 + |lam i|) ^ (d + 2))⁻¹ := fun i => by positivity
  apply summable_of_sum_le hg (c := ∑' j : ℕ, (C * 2 ^ d) * (((j : ℝ) + 1) ^ 2)⁻¹)
  intro u
  classical
  let f : ι → ℕ := fun i => ⌊|lam i|⌋₊
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := u.image f)
    (fun i hi => Finset.mem_image_of_mem f hi)]
  refine le_trans ?_ (hs.sum_le_tsum (u.image f) (fun j _ => ?_))
  · apply Finset.sum_le_sum
    intro j _
    have hfin := (hC ((j:ℝ) + 1) (by positivity)).1
    have hcard := (hC ((j:ℝ) + 1) (by positivity)).2
    calc ∑ i ∈ u with f i = j, ((1 + |lam i|) ^ (d + 2))⁻¹
        ≤ ∑ i ∈ u with f i = j, (((j : ℝ) + 1) ^ (d + 2))⁻¹ := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [Finset.mem_filter] at hi
          have : (j : ℝ) ≤ |lam i| := by
            rw [← hi.2]; exact Nat.floor_le (abs_nonneg _)
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
      _ = ((u.filter (fun i => f i = j)).card : ℝ) * (((j : ℝ) + 1) ^ (d + 2))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * (1 + ((j : ℝ) + 1)) ^ d) * (((j : ℝ) + 1) ^ (d + 2))⁻¹ := by
          gcongr
          refine le_trans ?_ hcard
          have hsub : ((u.filter (fun i => f i = j) : Finset ι) : Set ι) ⊆
              {i | |lam i| ≤ (j:ℝ) + 1} := by
            intro i hi
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi ⊢
            have := Nat.lt_floor_add_one (|lam i|)
            have h2 : ⌊|lam i|⌋₊ = j := hi.2
            rw [h2] at this
            linarith
          have := Set.ncard_le_ncard hsub hfin
          rw [Set.ncard_coe_finset] at this
          exact_mod_cast this
      _ ≤ (C * 2 ^ d) * (((j : ℝ) + 1) ^ 2)⁻¹ := by
          have hj : (0:ℝ) < (j:ℝ) + 1 := by positivity
          rw [pow_add, mul_inv, ← mul_assoc]
          gcongr ?_ * _
          rw [mul_assoc, ← div_eq_mul_inv, ← div_pow]
          gcongr
          rw [div_le_iff₀ hj]; linarith
  · positivity

open OMA.S_mo_470186 in
theorem OMA.aux_pos {ι : Type} (lam c : ι → ℝ) (hP : PolyCount lam) (hR : RapidDecay lam c)
    (k : ℕ) : Summable (fun i => lam i ^ (2 * k) * c i ^ 2) := by
  obtain ⟨d, hd⟩ := OMA.aux_count lam hP
  obtain ⟨C, hC⟩ := hR (k + d + 2)
  refine Summable.of_nonneg_of_le (fun i => by rw [pow_mul]; positivity) (fun i => ?_) (hd.mul_left (C ^ 2))
  set x := 1 + |lam i| with hx
  have hx1 : 1 ≤ x := by have := abs_nonneg (lam i); linarith
  have hx0 : 0 < x := by linarith
  have h1 : lam i ^ (2 * k) ≤ x ^ (2 * k) := by
    rw [pow_mul, pow_mul, ← sq_abs]
    gcongr
    linarith
  have h2 : 0 ≤ |c i| * x ^ (k + d + 2) := by positivity
  have h3 : (|c i| * x ^ (k + d + 2)) ^ 2 ≤ C ^ 2 := by
    have := hC i
    exact pow_le_pow_left₀ h2 this 2
  have h4 : x ^ (2 * k) * x ^ (d + 2) ≤ x ^ (2 * (k + d + 2)) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hx1 (by omega)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc lam i ^ (2 * k) * c i ^ 2 * x ^ (d + 2)
      ≤ x ^ (2 * k) * c i ^ 2 * x ^ (d + 2) := by gcongr
    _ = c i ^ 2 * (x ^ (2 * k) * x ^ (d + 2)) := by ring
    _ ≤ c i ^ 2 * x ^ (2 * (k + d + 2)) := by gcongr
    _ = (|c i| * x ^ (k + d + 2)) ^ 2 := by rw [mul_pow, sq_abs, ← pow_mul, mul_comm (k + d + 2)]
    _ ≤ C ^ 2 := h3

theorem OMA.aux_frac (j : ℕ) (i : Fin (4 ^ j)) :
    0 ≤ (i : ℝ) / 4 ^ j ∧ (i : ℝ) / 4 ^ j < 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  exact_mod_cast i.isLt

theorem OMA.aux_floor (j : ℕ) (i : Fin (4 ^ j)) : ⌊(j : ℝ) + (i : ℝ) / 4 ^ j⌋₊ = j := by
  obtain ⟨h0, h1⟩ := OMA.aux_frac j i
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

open OMA.S_mo_470186 in
theorem OMA.aux_neg : ∃ (ι : Type) (lam c : ι → ℝ), Function.Injective lam ∧
      (∀ R : ℝ, {i | |lam i| ≤ R}.Finite) ∧ Summable (fun i => c i ^ 2) ∧
      RapidDecay lam c ∧ ¬ Summable (fun i => lam i ^ 2 * c i ^ 2) := by
  let lam : (Σ j : ℕ, Fin (4 ^ j)) → ℝ := fun p => (p.1 : ℝ) + (p.2 : ℝ) / 4 ^ p.1
  let c : (Σ j : ℕ, Fin (4 ^ j)) → ℝ := fun p => 1 / (((p.1 : ℝ) + 1) * 2 ^ p.1)
  have hlam0 : ∀ p, (p.1 : ℝ) ≤ lam p ∧ lam p < p.1 + 1 := fun p => by
    obtain ⟨h0, h1⟩ := OMA.aux_frac p.1 p.2
    simp only [lam]; constructor <;> linarith
  have h4 : ∀ j : ℕ, (4 : ℝ) ^ j = (2 ^ j) ^ 2 := fun j => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨_, lam, c, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, i⟩ ⟨j', i'⟩ h
    have hj : j = j' := by
      have := congrArg (fun x : ℝ => ⌊x⌋₊) h
      simpa [lam, OMA.aux_floor] using this
    subst hj
    have : (i : ℝ) = (i' : ℝ) := by
      simp only [lam] at h
      have h' : (i : ℝ) / 4 ^ j = (i' : ℝ) / 4 ^ j := by linarith
      field_simp at h'
      exact h'
    have : i = i' := Fin.ext (by exact_mod_cast this)
    subst this; rfl
  · intro R
    refine Set.Finite.subset
      ((Finset.range (⌊R⌋₊ + 1)).sigma (fun j => (Finset.univ : Finset (Fin (4 ^ j))))).finite_toSet
      ?_
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_sigma, Finset.coe_range, Finset.coe_univ, Set.mem_sigma_iff,
      Set.mem_Iio, Set.mem_univ, and_true]
    have h1 := (hlam0 p).1
    have : (p.1 : ℝ) ≤ R := le_trans h1 (le_trans (le_abs_self _) hp)
    have := Nat.le_floor this
    omega
  · rw [summable_sigma_of_nonneg (fun p => by positivity)]
    refine ⟨fun j => Summable.of_finite, ?_⟩
    have : (fun j : ℕ => ∑' i : Fin (4 ^ j), c ⟨j, i⟩ ^ 2) = fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by
      funext j
      rw [tsum_fintype]
      simp only [c]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [h4]
      field_simp
    rw [this]
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  · intro k
    have ht := (tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_two : (1 : ℝ) < 2))
    obtain ⟨B, hB⟩ := ht.bddAbove_range
    refine ⟨4 * B, fun p => ?_⟩
    have hB' := hB (Set.mem_range_self (p.1 + 2))
    obtain ⟨h1, h2⟩ := hlam0 p
    have habs : |lam p| = lam p := abs_of_nonneg (le_trans (Nat.cast_nonneg _) h1)
    have hc : |c p| = c p := abs_of_nonneg (by positivity)
    rw [habs, hc]
    have hx : 1 + lam p ≤ (p.1 : ℝ) + 2 := by linarith
    have hcp : c p ≤ 1 / 2 ^ p.1 := by
      simp only [c]
      gcongr
      have : (0:ℝ) ≤ p.1 := Nat.cast_nonneg _
      nlinarith [pow_pos (two_pos : (0:ℝ) < 2) p.1]
    calc c p * (1 + lam p) ^ k ≤ 1 / 2 ^ p.1 * ((p.1 : ℝ) + 2) ^ k := by
          gcongr
      _ = 4 * (((p.1 + 2 : ℕ) : ℝ) ^ k / 2 ^ (p.1 + 2)) := by
          push_cast; rw [pow_add]; field_simp; norm_num
      _ ≤ 4 * B := by gcongr
  · intro hs
    rw [summable_sigma_of_nonneg (fun p => by positivity)] at hs
    have ht := hs.2.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 4)))
    have hlt := hN (N + 1) (by omega)
    apply absurd hlt
    rw [not_lt, tsum_fintype]
    set j := N + 1 with hj
    have hj1 : (1 : ℝ) ≤ j := by simp [hj]
    calc (1 : ℝ) / 4 ≤ ∑ _i : Fin (4 ^ j), (j : ℝ) ^ 2 * (1 / (((j : ℝ) + 1) * 2 ^ j)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rw [h4, div_pow, mul_pow, one_pow]
          rw [show ((2:ℝ) ^ j) ^ 2 * ((j : ℝ) ^ 2 * (1 / (((j:ℝ) + 1) ^ 2 * (2 ^ j) ^ 2)))
              = (j : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2 by field_simp]
          rw [le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ ∑ i : Fin (4 ^ j), lam ⟨j, i⟩ ^ 2 * c ⟨j, i⟩ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have := (hlam0 ⟨j, i⟩).1
          simp only [c]
          gcongr

theorem OMA.solution : type_of% @OMA.S_mo_470186.main :=
  ⟨OMA.aux_neg, fun _ lam c hP hR k => OMA.aux_pos lam c hP hR k⟩
