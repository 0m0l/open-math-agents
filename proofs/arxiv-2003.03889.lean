import OMAStatements.S_arxiv_2003_03889

open OMA.S_arxiv_2003_03889 Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_03889.main := by
  classical
  intro s D M tL tR h hnull
  rcases h with ⟨hm, hsbp, hd, hl, hr⟩
  have hone : (1 : Fin s → ℝ) ≠ 0 := by
    intro e
    rw [e, dotProduct_zero] at hl
    norm_num at hl
  have repr : ∀ v : Fin s → ℝ, ∃ w : Fin s → ℝ, tL ⬝ᵥ w = 0 ∧ D *ᵥ w = D *ᵥ v := by
    intro v
    refine ⟨v - (tL ⬝ᵥ v) • 1, ?_, ?_⟩
    · rw [dotProduct_sub, dotProduct_smul, hl]
      simp
    · rw [mulVec_sub, mulVec_smul, hd]
      simp
  have bij : Set.BijOn (fun v => D *ᵥ v) {v | tL ⬝ᵥ v = 0} (Set.range fun v => D *ᵥ v) := by
    refine ⟨fun v hv => ⟨v, rfl⟩, ?_, ?_⟩
    · intro v hv w hw he
      change D *ᵥ v = D *ᵥ w at he
      have hk : v - w ∈ LinearMap.ker D.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_sub, he, sub_self]
      rw [NullspaceConsistent] at hnull
      rw [hnull, Submodule.mem_span_singleton] at hk
      obtain ⟨a, ha⟩ := hk
      change tL ⬝ᵥ v = 0 at hv
      change tL ⬝ᵥ w = 0 at hw
      have eq := congrArg (fun z => tL ⬝ᵥ z) ha
      rw [dotProduct_smul, hl, dotProduct_sub, hv, hw] at eq
      have az : a = 0 := by simpa using eq
      rw [az, zero_smul] at ha
      exact sub_eq_zero.mp ha.symm
    · intro y hy
      obtain ⟨v, rfl⟩ := hy
      obtain ⟨w, hw, he⟩ := repr v
      exact ⟨w, hw, he⟩
  refine ⟨bij, ?_⟩
  intro o ho hao
  have hs : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hm.isHermitian)
  have sym : ∀ x y : Fin s → ℝ, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    intro x y
    simpa only [hs] using dotProduct_transpose_mulVec M x y
  have pos : ∀ x : Fin s → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) := by
    intro x hx
    simpa using hm.dotProduct_mulVec_pos hx
  let q := o ⬝ᵥ (M *ᵥ o)
  have hq : 0 < q := pos o ho
  have hdet := (M.isUnit_iff_isUnit_det).mp hm.isUnit
  have hz : Dᵀ *ᵥ (M *ᵥ o) = 0 := by
    rw [adjoint, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec] at hao
    have hh := congrArg (fun v => M *ᵥ v) hao
    change M *ᵥ (M⁻¹ *ᵥ (Dᵀ *ᵥ (M *ᵥ o))) = M *ᵥ 0 at hh
    rw [mulVec_zero, mulVec_mulVec, M.mul_nonsing_inv hdet, one_mulVec] at hh
    exact hh
  have orth : ∀ v : Fin s → ℝ, o ⬝ᵥ (M *ᵥ (D *ᵥ v)) = 0 := by
    intro v
    rw [sym o, dotProduct_comm (D *ᵥ v), ← dotProduct_transpose_mulVec D, hz, dotProduct_zero]
  let L : (Fin s → ℝ) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ o).comp M.mulVecLin
  have hL : ∀ v, L v = o ⬝ᵥ (M *ᵥ v) := fun v => rfl
  have hsur : Function.Surjective L := by
    intro r
    refine ⟨(r / q) • o, ?_⟩
    rw [map_smul, hL]
    change r / q * q = r
    field_simp
  have hrank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self] at hrank
  have drank := D.mulVecLin.finrank_range_add_finrank_ker
  rw [NullspaceConsistent] at hnull
  rw [hnull, finrank_span_singleton hone] at drank
  have eqker : LinearMap.range D.mulVecLin = LinearMap.ker L := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro v ⟨w, rfl⟩
      exact LinearMap.mem_ker.mpr (orth w)
    · omega
  have range_iff (v : Fin s → ℝ) : v ∈ Set.range (fun w => D *ᵥ w) ↔ L v = 0 := by
    change v ∈ LinearMap.range D.mulVecLin ↔ _
    rw [eqker, LinearMap.mem_ker]
  let F := filter M o
  have hF (v : Fin s → ℝ) : F *ᵥ v = v - ((1 / q) * L v) • o := by
    rw [show F = 1 - (1 / q) • (vecMulVec o o * M) from rfl,
      sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, hL]
    rw [op_smul_eq_smul, smul_smul]
  have hFL (v : Fin s → ℝ) : L (F *ᵥ v) = 0 := by
    rw [hF, map_sub, map_smul]
    change L v - (1 / q * L v) * q = 0
    field_simp
    <;> ring
  have fix (v : Fin s → ℝ) : F *ᵥ v = v ↔ L v = 0 := by
    constructor
    · intro e
      simpa only [e] using hFL v
    · intro e
      rw [hF, e, mul_zero, zero_smul, sub_zero]
  have idem : F * F = F := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec]
    exact (fix _).mpr (hFL v)
  have self : M * F = Fᵀ * M := by
    have hov : o ᵥ* M = M *ᵥ o := by rw [← mulVec_transpose, hs]
    simp only [F, filter, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, transpose_sub, transpose_one, transpose_smul,
      transpose_mul, transpose_vecMulVec, hs, Matrix.mul_assoc]
  have psemi (v : Fin s → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ (F *ᵥ v)) := by
    have e : (F *ᵥ v) ⬝ᵥ (M *ᵥ (F *ᵥ v)) = v ⬝ᵥ (M *ᵥ (F *ᵥ v)) := by
      rw [dotProduct_comm (F *ᵥ v), ← dotProduct_transpose_mulVec F,
        mulVec_mulVec (F *ᵥ v) Fᵀ M, ← self, ← mulVec_mulVec,
        mulVec_mulVec v F F, idem]
    rw [← e]
    by_cases hv : F *ᵥ v = 0
    · simp [hv]
    · exact (pos _ hv).le
  refine ⟨⟨idem, self, fun v => (fix v).trans (range_iff v).symm, psemi⟩, ?_⟩
  intro J hJ
  have hj (f : Fin s → ℝ) : D *ᵥ J (F *ᵥ f) = F *ᵥ f := by
    obtain ⟨v, hv⟩ := (range_iff _).mpr (hFL f)
    obtain ⟨w, hw, he⟩ := repr v
    have hw' : D *ᵥ w = F *ᵥ f := he.trans hv
    rw [← hw', hJ w hw]
  refine ⟨hj, ?_⟩
  intro u₀ f u hu
  rw [hu, mulVec_add, mulVec_smul, hd, smul_zero, zero_add, hj]
