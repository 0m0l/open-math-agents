import OMAStatements.S_mo_405753
import Mathlib
-- Credit: @pankajarm

open Module in
theorem OMA.S_mo_405753.lin_aux {N : ℕ} (f g : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) (c : ℂ)
    (hc : c ≠ 0) (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = c • x)
    (hfg : ∀ x, f (g x) = - g (f x)) :
    2 * finrank ℂ (LinearMap.ker (f - 1)) = N := by
  set P := LinearMap.ker (f - 1)
  set M := LinearMap.ker (f + 1)
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := hg x
    rw [hx, map_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_left hc
  have hPM : P.map g ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : f x = x := by simpa [P, sub_eq_zero] using hx
    show (f + 1) (g x) = 0
    simp [hfg, hx']
  have hMP : M.map g ≤ P := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : f x = -x := by simpa [M, add_eq_zero_iff_eq_neg] using hx
    show (f - 1) (g x) = 0
    simp [hfg, hx']
  have h1 : finrank ℂ P ≤ finrank ℂ M := by
    rw [(Submodule.equivMapOfInjective g hinj P).finrank_eq]
    exact Submodule.finrank_mono hPM
  have h2 : finrank ℂ M ≤ finrank ℂ P := by
    rw [(Submodule.equivMapOfInjective g hinj M).finrank_eq]
    exact Submodule.finrank_mono hMP
  have hinf : P ⊓ M = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    simp only [P, M, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.add_apply, Module.End.one_apply, sub_eq_zero, add_eq_zero_iff_eq_neg] at hx1 hx2
    rw [hx1] at hx2
    simp only [Submodule.mem_bot]
    have : (2 : ℂ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [hx2]; simp
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have hsup : P ⊔ M = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (2⁻¹ : ℂ) • (x + f x) + (2⁻¹ : ℂ) • (x - f x) := by
      rw [← smul_add]; rw [add_add_sub_cancel, ← two_smul ℂ x, smul_smul]; simp
    rw [hx]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · simp only [P, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_add, hf]
      abel
    · simp only [M, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, map_sub, hf]
      abel
  have := Submodule.finrank_sup_add_finrank_inf_eq P M
  rw [hinf, hsup, finrank_bot, finrank_top, Module.finrank_fin_fun] at this
  omega

theorem OMA.S_mo_405753.ortho_aux (n : ℕ) (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ w : Fin n → ℝ, w ≠ 0 ∧ ∑ i, v i * w i = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨l, hl⟩ : ∃ l : Fin n, l ≠ k := by
    by_cases h : k.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  refine ⟨Pi.single k (v l) - Pi.single l (v k), fun h => hk ?_, ?_⟩
  · have := congrFun h l
    simp [hl] at this
    exact this
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp [Pi.single_apply, mul_comm]

theorem OMA.S_mo_405753.aux (n N : ℕ) (hn : 3 ≤ n)
    (ρ : CliffordAlgebra (OMA.S_mo_405753.Q n) →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ) (v : Fin n → ℝ)
    (hv : ∑ i, v i ^ 2 = 1) :
    2 * Module.finrank ℂ
        (LinearMap.ker (Matrix.toLin' (ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) v) - 1))) = N := by
  have hQ : ∀ u : Fin n → ℝ, OMA.S_mo_405753.Q n u = ∑ i, u i ^ 2 := by
    intro u; simp [QuadraticMap.weightedSumSquares_apply, sq]
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨w, hw0, hvw⟩ := OMA.S_mo_405753.ortho_aux n (by omega) v hv0
  have hQw : 0 < OMA.S_mo_405753.Q n w := by
    rw [hQ]
    obtain ⟨l, hl⟩ : ∃ l, w l ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => w i ^ 2)
      (fun i _ => sq_nonneg (w i)) (Finset.mem_univ l))
  have hpol : QuadraticMap.polar (OMA.S_mo_405753.Q n) v w = 0 := by
    simp only [QuadraticMap.polar, hQ, Pi.add_apply, add_sq, Finset.sum_add_distrib]
    have : ∑ i, 2 * v i * w i = 2 * ∑ i, v i * w i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hvw]; ring
  set Mv := ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) v)
  set Tw := ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) w)
  have hMM : Mv * Mv = 1 := by
    rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes, hQ, hv]; simp
  have hTT : Tw * Tw = algebraMap ℝ _ (OMA.S_mo_405753.Q n w) := by
    rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes]
  have hMT : Mv * Tw + Tw * Mv = 0 := by
    rw [← map_mul ρ, ← map_mul ρ, ← map_add ρ, CliffordAlgebra.ι_mul_ι_add_swap, AlgHom.commutes, hpol]
    simp
  rw [map_sub, Matrix.toLin'_one]
  refine OMA.S_mo_405753.lin_aux _ (Matrix.toLin' Tw) ((OMA.S_mo_405753.Q n w : ℝ) : ℂ)
    (by exact_mod_cast hQw.ne') ?_ ?_ ?_
  · intro x
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hMM]; simp
  · intro x
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hTT, Matrix.toLin'_apply,
      Algebra.algebraMap_eq_smul_one]
    ext i
    simp [Matrix.smul_mulVec, Complex.real_smul]
  · intro x
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
      eq_neg_of_add_eq_zero_left hMT]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_405753.main := OMA.S_mo_405753.aux
