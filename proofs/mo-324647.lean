import OMAStatements.S_mo_324647
import Mathlib

open OMA.S_mo_324647 Module.End in
theorem OMA.solution : type_of% @OMA.S_mo_324647.main := by
  intro H _ _ _ K hK hS x z ε hx hε
  have hTS : (K : H →ₗ[ℂ] H).IsSymmetric := hS
  have hfam := hTS.orthogonalFamily_eigenspaces
  have hmemP : ∀ μ v, eigenComponent K μ v ∈ eigenspace (K : H →ₗ[ℂ] H) μ := by
    intro μ v
    exact Submodule.starProjection_apply_mem _ v
  have hPK : ∀ μ v, eigenComponent K μ (K v) = μ • eigenComponent K μ v := by
    intro μ v
    unfold eigenComponent
    set E := eigenspace (K : H →ₗ[ℂ] H) μ
    have hp : E.starProjection v ∈ E := Submodule.starProjection_apply_mem _ v
    have hq : v - E.starProjection v ∈ Eᗮ := E.sub_starProjection_mem_orthogonal v
    have hKp : K (E.starProjection v) = μ • E.starProjection v := mem_eigenspace_iff.mp hp
    have hKq : K (v - E.starProjection v) ∈ Eᗮ :=
      hTS.invariant_orthogonalComplement_eigenspace μ _ hq
    apply E.eq_starProjection_of_mem_orthogonal (E.smul_mem μ hp)
    have : K v - μ • E.starProjection v = K (v - E.starProjection v) := by rw [map_sub, hKp]
    rw [this]; exact hKq
  have hPy : ∀ μ, eigenComponent K μ (K x - z • x) = (μ - z) • eigenComponent K μ x := by
    intro μ
    have h1 : eigenComponent K μ (K x - z • x) =
        eigenComponent K μ (K x) - z • eigenComponent K μ x := by
      unfold eigenComponent; rw [map_sub, map_smul]
    rw [h1, hPK, sub_smul]
  have hPP : ∀ μ u, inner ℂ (eigenComponent K μ u) u =
      inner ℂ (eigenComponent K μ u) (eigenComponent K μ u) := by
    intro μ u
    have h0 : inner ℂ (eigenComponent K μ u) (u - eigenComponent K μ u) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hmemP μ u)
        (Submodule.sub_starProjection_mem_orthogonal u)
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0
  have bessel : ∀ (s : Finset ℂ) (u : H), ∑ μ ∈ s, ‖eigenComponent K μ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    intro s u
    let l : ∀ μ, eigenspace (K : H →ₗ[ℂ] H) μ := fun μ => ⟨eigenComponent K μ u, hmemP μ u⟩
    have hw : ‖∑ μ ∈ s, eigenComponent K μ u‖ ^ 2 = ∑ μ ∈ s, ‖eigenComponent K μ u‖ ^ 2 :=
      hfam.norm_sum l s
    have hww : inner ℂ (∑ μ ∈ s, eigenComponent K μ u) (∑ μ ∈ s, eigenComponent K μ u) =
        ∑ μ ∈ s, inner ℂ (eigenComponent K μ u) (eigenComponent K μ u) :=
      hfam.inner_sum l l s
    have hwu : inner ℂ (∑ μ ∈ s, eigenComponent K μ u) u =
        ∑ μ ∈ s, inner ℂ (eigenComponent K μ u) (eigenComponent K μ u) := by
      rw [sum_inner]; exact Finset.sum_congr rfl (fun μ _ => hPP μ u)
    set w := ∑ μ ∈ s, eigenComponent K μ u
    have hre : ‖w‖ ^ 2 ≤ ‖w‖ * ‖u‖ := by
      have h1 : ‖w‖ ^ 2 = RCLike.re (inner ℂ w u) := by
        rw [hwu, ← hww, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      rw [h1]; exact re_inner_le_norm w u
    rw [← hw]
    have hle : ‖w‖ ≤ ‖u‖ := by
      by_contra hc; push Not at hc
      nlinarith [norm_nonneg u, norm_nonneg w]
    exact pow_le_pow_left₀ (norm_nonneg w) hle 2
  refine ⟨fun δ hδ => ?_, fun δ hδ => ?_⟩
  · apply tsum_le_of_sum_le' (by positivity)
    intro s
    calc ∑ μ ∈ s, (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0)
        ≤ ∑ μ ∈ s, ‖eigenComponent K μ (K x - z • x)‖ ^ 2 / δ ^ 2 := by
          apply Finset.sum_le_sum; intro μ _
          rw [hPy, norm_smul]
          split_ifs with h
          · rw [le_div_iff₀ (by positivity)]
            have h2 : δ ^ 2 ≤ ‖μ - z‖ ^ 2 := pow_le_pow_left₀ hδ.le h 2
            have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖eigenComponent K μ x‖)
            nlinarith [h3]
          · positivity
      _ = (∑ μ ∈ s, ‖eigenComponent K μ (K x - z • x)‖ ^ 2) / δ ^ 2 := by rw [Finset.sum_div]
      _ ≤ ‖K x - z • x‖ ^ 2 / δ ^ 2 := by gcongr; exact bessel s _
      _ ≤ ε ^ 2 / δ ^ 2 := by gcongr
      _ = (ε / δ) ^ 2 := by rw [div_pow]
  · by_contra hcon
    push Not at hcon
    have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) hε
    have hδ0 : 0 < δ := lt_of_le_of_lt hε0 hδ
    let F : Submodule ℂ H := ⨆ (μ : {μ : ℂ // δ ≤ ‖μ - z‖}), eigenspace (K : H →ₗ[ℂ] H) μ.1
    have hfam' := hfam.comp
      (Subtype.val_injective : Function.Injective (Subtype.val : {μ : ℂ // δ ≤ ‖μ - z‖} → ℂ))
    have hG1 : ∀ u ∈ F, δ * ‖u‖ ≤ ‖K u - z • u‖ := by
      intro u hu
      obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ u).mp hu
      let l : ∀ i : {μ : ℂ // δ ≤ ‖μ - z‖}, eigenspace (K : H →ₗ[ℂ] H) i.1 :=
        fun i => ⟨f i, hf i⟩
      let l2 : ∀ i : {μ : ℂ // δ ≤ ‖μ - z‖}, eigenspace (K : H →ₗ[ℂ] H) i.1 :=
        fun i => ⟨(i.1 - z) • f i, Submodule.smul_mem _ _ (hf i)⟩
      have e1 : ‖∑ i ∈ f.support, f i‖ ^ 2 = ∑ i ∈ f.support, ‖f i‖ ^ 2 :=
        hfam'.norm_sum l f.support
      have e2 : ‖∑ i ∈ f.support, (i.1 - z) • f i‖ ^ 2 =
          ∑ i ∈ f.support, ‖(i.1 - z) • f i‖ ^ 2 :=
        hfam'.norm_sum l2 f.support
      have hKsum : K (∑ i ∈ f.support, f i) - z • (∑ i ∈ f.support, f i) =
          ∑ i ∈ f.support, (i.1 - z) • f i := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [sub_smul]
        congr 1
        exact mem_eigenspace_iff.mp (hf i)
      simp only [Finsupp.sum]
      rw [hKsum]
      have hsq : (δ * ‖∑ i ∈ f.support, f i‖) ^ 2 ≤ ‖∑ i ∈ f.support, (i.1 - z) • f i‖ ^ 2 := by
        rw [mul_pow, e1, e2, Finset.mul_sum]
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_smul, mul_pow]
        have h2 : δ ^ 2 ≤ ‖i.1 - z‖ ^ 2 := pow_le_pow_left₀ hδ0.le i.2 2
        exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq
    have hG2 : ∀ u ∈ Fᗮᗮ, δ * ‖u‖ ≤ ‖K u - z • u‖ := by
      rw [Submodule.orthogonal_orthogonal_eq_closure]
      intro u hu
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hu
      have hcl : IsClosed {u : H | δ * ‖u‖ ≤ ‖K u - z • u‖} :=
        isClosed_le (by fun_prop) (by fun_prop)
      exact closure_minimal (fun u hu => hG1 u hu) hcl hu
    obtain ⟨a', ha', a, ha, hxa⟩ := Fᗮ.exists_add_mem_mem_orthogonal x
    have hall : ∀ μ, ∀ v ∈ eigenspace (K : H →ₗ[ℂ] H) μ, inner ℂ v a' = 0 := by
      intro μ v hv
      by_cases hμ : δ ≤ ‖μ - z‖
      · have hvF : v ∈ F := Submodule.mem_iSup_of_mem (⟨μ, hμ⟩ : {μ : ℂ // δ ≤ ‖μ - z‖}) hv
        exact (Submodule.mem_orthogonal _ _).mp ha' v hvF
      · push Not at hμ
        have hFle : F ≤ (eigenspace (K : H →ₗ[ℂ] H) μ)ᗮ := by
          refine iSup_le (fun ν => ?_)
          have hne : ν.1 ≠ μ := by
            intro h; have := ν.2; rw [h] at this; linarith
          exact (hfam.isOrtho hne).le
        have hvF : v ∈ Fᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          exact Submodule.inner_left_of_mem_orthogonal hv (hFle hu)
        have h1 : inner ℂ v x = 0 := hcon μ v hμ (mem_eigenspace_iff.mp hv)
        rw [hxa, inner_add_right] at h1
        have h2 : inner ℂ v a = 0 := (Submodule.mem_orthogonal _ _).mp ha v hvF
        rw [h2, add_zero] at h1
        exact h1
    have hmem : a' ∈ (⨆ μ, eigenspace (K : H →ₗ[ℂ] H) μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      exact Submodule.iSup_induction _ (motive := fun u => inner ℂ u a' = 0) hu
        (fun μ v hv => hall μ v hv) (inner_zero_left _)
        (fun u1 u2 h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK hS] at hmem
    have ha'0 : a' = 0 := (Submodule.mem_bot ℂ).mp hmem
    have hxF : x ∈ Fᗮᗮ := by rw [hxa, ha'0, zero_add]; exact ha
    have := hG2 x hxF
    rw [hx, mul_one] at this
    linarith

