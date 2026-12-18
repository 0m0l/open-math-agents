import OMAStatements.S_mo_464419
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213W2G

open scoped ENNReal

abbrev E := lp (fun _ : ℕ => ℝ) 2

def shf (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | (n + 1) => f n

theorem shf_zero (f : ℕ → ℝ) : shf f 0 = 0 := rfl
theorem shf_succ (f : ℕ → ℝ) (n : ℕ) : shf f (n + 1) = f n := rfl

theorem two_pos' : 0 < ((2 : ℝ≥0∞)).toReal := by norm_num

theorem shf_mem (f : E) : Memℓp (shf f) 2 := by
  rw [memℓp_gen_iff two_pos']
  have h := (memℓp_gen_iff two_pos').1 (lp.memℓp f)
  exact (summable_nat_add_iff 1).1 h

noncomputable def shiftL : E →ₗ[ℝ] E where
  toFun f := ⟨shf f, shf_mem f⟩
  map_add' f g := by
    ext n
    change shf (⇑(f + g)) n = shf (⇑f) n + shf (⇑g) n
    rw [lp.coeFn_add]
    cases n
    · simp only [shf_zero, add_zero]
    · simp only [shf_succ, Pi.add_apply]
  map_smul' c f := by
    ext n
    cases n <;> simp [shf_zero, shf_succ, Pi.smul_apply]

theorem shiftL_apply (f : E) (n : ℕ) : (shiftL f : ℕ → ℝ) n = shf f n := rfl

theorem shiftL_norm (f : E) : ‖shiftL f‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow two_pos', lp.norm_eq_tsum_rpow two_pos']
  congr 1
  have h := (memℓp_gen_iff two_pos').1 (lp.memℓp (shiftL f))
  rw [h.tsum_eq_zero_add]
  simp [shiftL_apply, shf]

noncomputable def S : E →ₗᵢ[ℝ] E := ⟨shiftL, shiftL_norm⟩

theorem S_apply (f : E) (n : ℕ) : (S f : ℕ → ℝ) n = shf f n := rfl

abbrev Sph := Metric.sphere (0 : E) 1

noncomputable def e0 : E := lp.single 2 0 1

theorem e0_norm : ‖e0‖ = 1 := by
  simp [e0, lp.norm_single]

theorem e0_apply (n : ℕ) : (e0 : ℕ → ℝ) n = if n = 0 then 1 else 0 := by
  simp only [e0, lp.single_apply, Pi.single_apply]

theorem zero_of_coords (x : E) (h : ∀ n, (x : ℕ → ℝ) n = 0) : x = 0 := by
  ext n; simpa using h n

theorem sph_ne (x : Sph) : (x : E) ≠ 0 := by
  intro h
  have := x.2
  rw [mem_sphere_zero_iff_norm, h, norm_zero] at this
  exact zero_ne_one this

noncomputable def nrm {X : Type*} [TopologicalSpace X] (v : C(X, E)) (hv : ∀ p, v p ≠ 0) :
    C(X, Sph) where
  toFun p := ⟨‖v p‖⁻¹ • v p, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv p))]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (v.continuous.norm.inv₀ fun p => norm_ne_zero_iff.2 (hv p)).smul v.continuous

theorem nrm_apply {X : Type*} [TopologicalSpace X] (v : C(X, E)) (hv : ∀ p, v p ≠ 0) (p : X) :
    ((nrm v hv p : Sph) : E) = ‖v p‖⁻¹ • v p := rfl

theorem nrm_unit {X : Type*} [TopologicalSpace X] (v : C(X, E)) (hv : ∀ p, v p ≠ 0) (p : X)
    (h : ‖v p‖ = 1) : ((nrm v hv p : Sph) : E) = v p := by
  rw [nrm_apply, h, inv_one, one_smul]

theorem S_mem (x : Sph) : S x ∈ Sph := by
  rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map]
  exact mem_sphere_zero_iff_norm.1 x.2

noncomputable def Ssph : C(Sph, Sph) where
  toFun x := ⟨S x, S_mem x⟩
  continuous_toFun := (S.continuous.comp continuous_subtype_val).subtype_mk fun x => S_mem x

theorem Ssph_apply (x : Sph) : ((Ssph x : Sph) : E) = S x := rfl

noncomputable def v1 : C(unitInterval × Sph, E) where
  toFun p := (1 - (p.1 : ℝ)) • (p.2 : E) + (p.1 : ℝ) • S p.2
  continuous_toFun := by
    have h1 : Continuous fun p : unitInterval × Sph => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : unitInterval × Sph => (p.2 : E) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h1).smul h2).add (h1.smul (S.continuous.comp h2))

noncomputable def v2 : C(unitInterval × Sph, E) where
  toFun p := (1 - (p.1 : ℝ)) • S p.2 + (p.1 : ℝ) • e0
  continuous_toFun := by
    have h1 : Continuous fun p : unitInterval × Sph => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : unitInterval × Sph => (p.2 : E) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h1).smul (S.continuous.comp h2)).add (h1.smul continuous_const)

theorem v1_ne (p : unitInterval × Sph) : v1 p ≠ 0 := by
  intro h
  obtain ⟨t, x⟩ := p
  have hc : ∀ n, (1 - (t : ℝ)) * (x : E) n + (t : ℝ) * shf (x : E) n = 0 := by
    intro n
    have := congrArg (fun f : E => (f : ℕ → ℝ) n) h
    simpa only [v1, ContinuousMap.coe_mk, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, S_apply, lp.coeFn_zero, Pi.zero_apply] using this
  apply sph_ne x
  apply zero_of_coords
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rcases eq_or_lt_of_le ht1 with h1 | h1
  · intro n
    have := hc (n + 1)
    rw [h1, shf_succ] at this
    simpa using this
  · have hpos : 0 < 1 - (t : ℝ) := by linarith
    intro n
    induction n with
    | zero =>
      have := hc 0
      rw [shf_zero, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    | succ n ih =>
      have := hc (n + 1)
      rw [shf_succ, ih, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'

theorem v2_ne (p : unitInterval × Sph) : v2 p ≠ 0 := by
  intro h
  obtain ⟨t, x⟩ := p
  have hc : ∀ n, (1 - (t : ℝ)) * shf (x : E) n + (t : ℝ) * (e0 : ℕ → ℝ) n = 0 := by
    intro n
    have := congrArg (fun f : E => (f : ℕ → ℝ) n) h
    simpa only [v2, ContinuousMap.coe_mk, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, S_apply, lp.coeFn_zero, Pi.zero_apply] using this
  have ht0 : (t : ℝ) = 0 := by
    have := hc 0
    simpa [shf_zero, e0_apply] using this
  apply sph_ne x
  apply zero_of_coords
  intro n
  have := hc (n + 1)
  simpa [ht0, shf_succ, e0_apply] using this

theorem unit_x (x : Sph) : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2

noncomputable def hom1 : ContinuousMap.Homotopy (ContinuousMap.id Sph) Ssph where
  toContinuousMap := nrm v1 v1_ne
  map_zero_left x := by
    apply Subtype.ext
    show ((nrm v1 v1_ne ((0 : unitInterval), x) : Sph) : E) = x
    rw [nrm_unit]
    · simp [v1]
    · simp [v1]
  map_one_left x := by
    apply Subtype.ext
    simp only [ContinuousMap.toFun_eq_coe, Ssph_apply]
    rw [nrm_unit]
    · simp [v1]
    · simp [v1]

noncomputable def hom2 : ContinuousMap.Homotopy Ssph
    (ContinuousMap.const Sph (⟨e0, mem_sphere_zero_iff_norm.2 e0_norm⟩ : Sph)) where
  toContinuousMap := nrm v2 v2_ne
  map_zero_left x := by
    apply Subtype.ext
    simp only [ContinuousMap.toFun_eq_coe, Ssph_apply]
    rw [nrm_unit]
    · simp [v2]
    · simp [v2]
  map_one_left x := by
    apply Subtype.ext
    show ((nrm v2 v2_ne ((1 : unitInterval), x) : Sph) : E) = e0
    rw [nrm_unit]
    · simp [v2]
    · simp [v2, e0_norm]

theorem solution' : ContractibleSpace (Metric.sphere (0 : lp (fun _ : ℕ => ℝ) 2) 1) := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨_, ContinuousMap.Homotopic.trans (Nonempty.intro hom1) (Nonempty.intro hom2)⟩

end OMA.X213W2G

theorem OMA.solution : type_of% @OMA.S_mo_464419.main := OMA.X213W2G.solution'
