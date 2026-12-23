import OMAStatements.S_mo_403768

/-!
# Proof for mo-403768: Geometric characterisation of polynomials between normed spaces

We prove `OMA.S_mo_403768.main` with center `x = 0` and
`T i := (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0`:
1. Every curve in `segmentCurves Y m` agrees on `[0, 1]` with a polynomial
   `t ↦ ∑ k ∈ Finset.range (m + 1), t ^ k • c k`.
2. Applying this to the affine ray `t ↦ t • y` and equating `i`-th derivatives
   at `t = 0` inside `[0, 1]` (via `uniqueDiffOn_Icc_zero_one` and
   `ContinuousLinearMap.iteratedFDeriv_comp_right`) identifies each `c i` with
   `T i (fun _ => y)` for all `i ≤ n`.
3. Evaluating at `t = 1` gives `f y = ∑ i ∈ Finset.range (n + 1), T i (fun _ => y - 0)`.
-/

namespace OMA.P_mo_403768

open scoped BigOperators ContDiff
open OMA.S_mo_403768

private lemma segmentCurves_eq_polySum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ∀ (m : ℕ) (b : Set.Icc (0 : ℝ) 1 → Y), b ∈ segmentCurves Y m →
      ∃ c : ℕ → Y, ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        b ⟨t, ht⟩ = ∑ k ∈ Finset.range (m + 1), t ^ k • c k := by
  intro m
  induction m with
  | zero =>
    intro b hb
    rcases hb with ⟨v, rfl⟩
    refine ⟨fun _ => v, fun t _ => ?_⟩
    simp
  | succ m ih =>
    intro b hb
    rcases hb with ⟨l, hl, r, hr, rfl⟩
    obtain ⟨cL, hL⟩ := ih l hl
    obtain ⟨cR, hR⟩ := ih r hr
    let cL' : ℕ → Y := fun k => if k ≤ m then cL k else 0
    let cR' : ℕ → Y := fun k => if k ≤ m then cR k else 0
    let c : ℕ → Y := fun k => match k with
      | 0 => cL' 0
      | j + 1 => cL' (j + 1) + (cR' j - cL' j)
    refine ⟨c, fun t ht => ?_⟩
    dsimp only
    rw [hL t ht, hR t ht]
    have hcL : ∑ k ∈ Finset.range (m + 1), t ^ k • cL k =
        ∑ k ∈ Finset.range (m + 1), t ^ k • cL' k :=
      Finset.sum_congr rfl fun k hk => by
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [cL', hkm]
    have hcR : ∑ k ∈ Finset.range (m + 1), t ^ k • cR k =
        ∑ k ∈ Finset.range (m + 1), t ^ k • cR' k :=
      Finset.sum_congr rfl fun k hk => by
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [cR', hkm]
    rw [hcL, hcR]
    set SL := ∑ k ∈ Finset.range (m + 1), t ^ k • cL' k
    set SR := ∑ k ∈ Finset.range (m + 1), t ^ k • cR' k
    have hsplit : (1 - t) • SL + t • SR = SL + t • (SR - SL) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hSL : SL = cL' 0 + ∑ j ∈ Finset.range (m + 1), t ^ (j + 1) • cL' (j + 1) := by
      have hzero : cL' (m + 1) = 0 := by simp [cL']
      have h1 : SL = ∑ k ∈ Finset.range (m + 2), t ^ k • cL' k := by
        rw [Finset.sum_range_succ, hzero, smul_zero, add_zero]
      rw [h1, Finset.sum_range_succ']
      simp [add_comm]
    have hSR_SL : t • (SR - SL) =
        ∑ j ∈ Finset.range (m + 1), t ^ (j + 1) • (cR' j - cL' j) := by
      have hsub : SR - SL = ∑ j ∈ Finset.range (m + 1), (t ^ j • cR' j - t ^ j • cL' j) := by
        dsimp only [SR, SL]
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [hsub, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_sub, smul_smul, pow_succ']
    have hRHS : ∑ k ∈ Finset.range (m + 2), t ^ k • c k =
        cL' 0 + ∑ j ∈ Finset.range (m + 1),
          (t ^ (j + 1) • cL' (j + 1) + t ^ (j + 1) • (cR' j - cL' j)) := by
      rw [Finset.sum_range_succ', pow_zero, one_smul]
      dsimp only [c]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_add]
    change (1 - t) • SL + t • SR = ∑ k ∈ Finset.range (m + 2), t ^ k • c k
    rw [hsplit, hSR_SL, hSL, hRHS, Finset.sum_add_distrib, add_assoc]

private lemma iteratedDeriv_polySum_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (c : ℕ → Y) {i : ℕ} (hi : i ≤ n) :
    iteratedDeriv i (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), t ^ k • c k) 0 =
      (i.factorial : ℝ) • c i := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ContDiffAt ℝ i (fun t : ℝ => t ^ k • c k) 0 := fun k _ =>
    (((contDiff_id.pow k).smul contDiff_const).of_le le_top).contDiffAt
  have hfn : (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), t ^ k • c k) =
      ∑ k ∈ Finset.range (n + 1), fun t : ℝ => t ^ k • c k := by
    ext t
    simp
  rw [hfn, iteratedDeriv_sum hterm]
  rw [Finset.sum_eq_single i]
  · have hpow : ContDiffAt ℝ i (fun t : ℝ => t ^ i) 0 :=
      ((contDiff_id.pow i).of_le le_top).contDiffAt
    rw [iteratedDeriv_smul_const hpow (c i), iteratedDeriv_fun_pow_zero, if_pos rfl]
  · intro k _ hki
    have hpow : ContDiffAt ℝ i (fun t : ℝ => t ^ k) 0 :=
      ((contDiff_id.pow k).of_le le_top).contDiffAt
    rw [iteratedDeriv_smul_const hpow (c k), iteratedDeriv_fun_pow_zero, if_neg hki.symm,
      Nat.cast_zero, zero_smul]
  · intro habs
    exact absurd (Finset.mem_range.mpr (by omega)) habs

private lemma iteratedDeriv_ray_zero {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {f : X → Y} (hf : ContDiff ℝ (n : ℕ∞ω) f) (y : X) {i : ℕ} (hi : i ≤ n) :
    iteratedDeriv i (fun t : ℝ => f (t • y)) 0 =
      iteratedFDeriv ℝ i f 0 (fun _ => y) := by
  let γ : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  have hγ_fn : (f ∘ γ) = fun t : ℝ => f (t • y) := rfl
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right γ hf 0
    (by exact_mod_cast hi : (i : ℕ∞ω) ≤ (n : ℕ∞ω))
  rw [← hγ_fn, iteratedDeriv_eq_iteratedFDeriv, hcomp]
  have h0 : γ 0 = 0 := map_zero γ
  have h1 : γ 1 = y := by simp [γ]
  simp [h0, h1]

end OMA.P_mo_403768

open scoped BigOperators ContDiff
open OMA.S_mo_403768 OMA.P_mo_403768

/-- Full proof of `OMA.S_mo_403768.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_403768.main := by
  intro X Y _ _ _ _ n f hf hseg
  let T : (i : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin i => X) Y :=
    fun i => (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0
  refine ⟨0, T, fun y => ?_⟩
  let γ : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  let b : Set.Icc (0 : ℝ) 1 → X := fun t => (1 - t.val) • 0 + t.val • y
  have hb_mem : b ∈ segmentCurves X 1 :=
    ⟨fun _ => 0, ⟨0, rfl⟩, fun _ => y, ⟨y, rfl⟩, rfl⟩
  obtain ⟨c, hc⟩ := segmentCurves_eq_polySum n (f ∘ b) (hseg b hb_mem)
  let P : ℝ → Y := fun t => ∑ k ∈ Finset.range (n + 1), t ^ k • c k
  have hEqOn : Set.EqOn (fun t : ℝ => f (t • y)) P (Set.Icc 0 1) := by
    intro t ht
    have hbt : b ⟨t, ht⟩ = t • y := by simp [b]
    simpa [Function.comp_apply, hbt] using hc t ht
  have hci : ∀ i ≤ n, c i = T i (fun _ => y) := by
    intro i hi
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hf_smooth : ContDiffAt ℝ i (fun t : ℝ => f (t • y)) 0 := by
      have hfn : (fun t : ℝ => f (t • y)) = f ∘ γ := rfl
      rw [hfn]
      exact ((hf.of_le (by exact_mod_cast hi)).comp (γ.contDiff.of_le le_top)).contDiffAt
    have hP_smooth : ContDiffAt ℝ i P 0 :=
      ((ContDiff.sum fun k _ => ((contDiff_id.pow k).smul contDiff_const)).of_le le_top).contDiffAt
    have hderiv_eq : iteratedDeriv i (fun t : ℝ => f (t • y)) 0 = iteratedDeriv i P 0 := by
      rw [← iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hf_smooth h0_mem,
        ← iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hP_smooth h0_mem]
      exact iteratedDerivWithin_congr hEqOn h0_mem
    rw [iteratedDeriv_ray_zero hf y hi, iteratedDeriv_polySum_zero n c hi] at hderiv_eq
    have hfact_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    calc c i = (i.factorial : ℝ)⁻¹ • ((i.factorial : ℝ) • c i) :=
          (inv_smul_smul₀ hfact_ne (c i)).symm
      _ = (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0 (fun _ => y) := by rw [← hderiv_eq]
      _ = T i (fun _ => y) := rfl
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfy : f y = P 1 := by
    simpa using hEqOn h1_mem
  rw [hfy]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp [hci i hin]
