import OMAStatements.S_mo_416078
import Mathlib

namespace OMA.W2321

open OMA.S_mo_416078

noncomputable def wcomp : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ (ℤ →₀ ℂ)) :=
  Finsupp.lsum ℂ (fun i : ℤ => (Finsupp.lsingle i).comp (Finsupp.lsingle i))

theorem wcomp_single (k : ℤ) (c : ℂ) :
    wcomp (Finsupp.single k c) = Finsupp.single k (Finsupp.single k c) := by
  simp [wcomp]

theorem wcomp_apply (v : ℤ →₀ ℂ) (i : ℤ) : wcomp v i = Finsupp.single i (v i) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single k c =>
    rw [wcomp_single]
    by_cases h : k = i
    · subst h; simp
    · simp [h]

noncomputable def W : Weights (ℤ →₀ ℂ) where
  comp := wcomp
  total := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ha, hb]
    | single k c =>
      rw [wcomp_single, Finsupp.sum_single_index rfl]
  proj := by
    intro v i j
    rw [wcomp_apply, wcomp_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [Finsupp.single_apply, Ne.symm h, h]

noncomputable def fsum : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.lsum ℂ (fun _ : ℤ => LinearMap.id)

theorem key (E : Weights ((ℤ →₀ ℂ) →ₗ[ℂ] ℂ))
    (hE : ∀ (t : ℂˣ) (f : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ) (v : ℤ →₀ ℂ), act E t f (act W t v) = f v) : False := by
  set F := E.comp fsum with hF
  set S := F.support
  let j : ℤ := 1 + ∑ i ∈ S, |i|
  have hj : ∀ i ∈ S, 1 ≤ i + j := by
    intro i hi
    have : |i| ≤ ∑ i ∈ S, |i| := Finset.single_le_sum (f := fun i => |i|) (fun _ _ => abs_nonneg _) hi
    have := neg_abs_le i
    simp only [j]; omega
  let c : ℤ → ℂ := fun i => F i (Finsupp.single j 1)
  let g : ℂ → ℂ := fun z => ∑ i ∈ S, z ^ ((i + j).toNat) * c i
  have hg : Continuous g := by
    apply continuous_finsetSum; intro i _
    exact (continuous_pow _).mul continuous_const
  have hg0 : g 0 = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have : (i + j).toNat ≠ 0 := by have := hj i hi; omega
    simp [zero_pow this]
  have hg1 : ∀ z : ℂ, z ≠ 0 → g z = 1 := by
    intro z hz
    have h := hE (Units.mk0 z hz) fsum (Finsupp.single j 1)
    have hW : act W (Units.mk0 z hz) (Finsupp.single j 1) = z ^ j • Finsupp.single j 1 := by
      simp only [act]
      rw [show W.comp (Finsupp.single j 1) = wcomp (Finsupp.single j 1) from rfl, wcomp_single,
        Finsupp.sum_single_index (by simp)]
      simp
    rw [hW, map_smul] at h
    have hf : fsum (Finsupp.single j 1) = 1 := by simp [fsum]
    rw [hf] at h
    simp only [act, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
      Units.val_mk0, smul_eq_mul] at h
    rw [← hF] at h
    rw [← h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hij := hj i hi
    have e : (z : ℂ) ^ ((i + j).toNat) = z ^ j * z ^ i := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ hz, mul_comm]
    rw [e]; simp only [c]; ring
  have ht : Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hg1 z hz).symm
  have ht2 : Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds (g 0)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique ht2 ht
  rw [hg0] at this
  exact zero_ne_one this

end OMA.W2321

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416078.main) := by
  intro h
  obtain ⟨E, hE⟩ := h (ℤ →₀ ℂ) OMA.W2321.W
  exact OMA.W2321.key E hE
