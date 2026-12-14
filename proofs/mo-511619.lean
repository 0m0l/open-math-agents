-- Credit: @lastguru-net
import OMAStatements.S_mo_511619
import Mathlib.Tactic

/-!
For the two-dimensional Clifford action, identify a unit vector with its
complex coordinate z. A +i eigenvector is (z,i), so the spinor cross-ratio
reduces to the ordinary cross-ratio of four points on the unit circle.
Reflection replaces each z by its inverse and preserves this ratio. But any
future Lorentz action inducing that reflection has determinant -1.
-/

open scoped Manifold ContDiff ComplexConjugate BigOperators
open OMA.S_mo_511619

namespace OMA.Spin511619

noncomputable section

private abbrev E := Euclidean 2
private abbrev S := Spinors 1
private abbrev U := Sphere 2
private abbrev ii := Complex.I

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 :=
  (show ∀ j : Fin 2, j = 0 ∨ j = 1 from by decide) i

private def coord (i : Fin 2) : E →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap

private def e (i : Fin 2) : E := EuclideanSpace.single i 1

@[simp] private theorem coord_apply (i : Fin 2) (x : E) : coord i x = x i := rfl
@[simp] private theorem e_apply (i j : Fin 2) : e i j = if j = i then 1 else 0 := by
  exact PiLp.single_apply 2 ℝ i 1 j

private def z (x : E) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * ii

@[simp] private theorem z_e₀ : z (e 0) = 1 := by simp [z]
@[simp] private theorem z_e₁ : z (e 1) = ii := by simp [z]

private theorem z_norm (x : E) : z x * conj (z x) = ((‖x‖^2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  congr 1
  exact Complex.normSq_add_mul_I _ _

private def Pauli (w : ℂ) : Module.End ℂ S where
  toFun s := ![w*s 1, -(conj w)*s 0]
  map_add' s t := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c s := by ext i; fin_cases i <;> simp <;> ring

@[simp] private theorem Pauli_zero (w : ℂ) (s : S) : Pauli w s 0 = w*s 1 := rfl
@[simp] private theorem Pauli_one (w : ℂ) (s : S) : Pauli w s 1 = -(conj w)*s 0 := rfl

private def act : E →ₗ[ℝ] Module.End ℂ S where
  toFun x := Pauli (z x)
  map_add' x y := by
    ext s i
    fin_cases i <;> simp [z, add_mul] <;> ring
  map_smul' a x := by
    ext s i
    fin_cases i <;> simp [z] <;> ring

private theorem act_apply (x : E) : act x = Pauli (z x) := rfl

private theorem act_sq (x : E) :
    act x * act x = (-((‖x‖^2 : ℝ) : ℂ)) • 1 := by
  apply LinearMap.ext
  intro s
  funext i
  rw [act_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]
  have hi := fin_two i
  rcases hi with rfl | rfl <;>
    simp only [Pauli_zero, Pauli_one, Pi.smul_apply, smul_eq_mul] <;> rw [← z_norm] <;> ring

private def c₀ : S := ![1, 0]
private def c₁ : S := ![0, 1]

private theorem act_irreducible (W : Submodule ℂ S)
    (hW : ∀ v, ∀ s ∈ W, act v s ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨s, hs, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have h₀ : act (e 0) s ∈ W := hW _ _ hs
  have h₁ : act (e 1) s ∈ W := hW _ _ hs
  -- Linear combinations of the two Clifford matrices isolate the two coordinates.
  have hup : (2*s 1) • c₀ ∈ W := by
    have hh := W.add_mem h₀ (W.smul_mem (-ii) h₁)
    convert hh using 1
    funext i
    have hi := fin_two i
    rcases hi with rfl | rfl
    · simp [act_apply,c₀,ii]
      ring_nf
      simp [Complex.I_sq]
      ring
    · simp [act_apply,c₀,ii]
      ring_nf
      simp [Complex.I_sq]
  have hlo : (-(2*s 0)) • c₁ ∈ W := by
    have hh := W.add_mem h₀ (W.smul_mem ii h₁)
    convert hh using 1
    funext i
    have hi := fin_two i
    rcases hi with rfl | rfl
    · simp [act_apply,c₁,ii]
      ring_nf
      simp [Complex.I_sq]
    · simp [act_apply,c₁,ii]
      ring_nf
      simp [Complex.I_sq]
      ring
  have hc : c₀ ∈ W ∧ c₁ ∈ W := by
    by_cases h : s 1 = 0
    · have h' : s 0 ≠ 0 := by
        intro h'
        apply hne
        ext i
        fin_cases i <;> assumption
      have hw₁ : c₁ ∈ W := by
        have hh := W.smul_mem (-(2*s 0))⁻¹ hlo
        have hn : -(2*s 0) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) h')
        rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at hh
      refine ⟨?_,hw₁⟩
      convert hW (e 0) c₁ hw₁ using 1
      ext i
      fin_cases i <;> simp [act_apply,c₀,c₁]
    · have hw₀ : c₀ ∈ W := by
        have hh := W.smul_mem (2*s 1)⁻¹ hup
        have hn : 2*s 1 ≠ 0 := mul_ne_zero (by norm_num) h
        rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at hh
      refine ⟨hw₀,?_⟩
      convert W.neg_mem (hW (e 0) c₀ hw₀) using 1
      ext i
      fin_cases i <;> simp [act_apply,c₀,c₁]
  apply Submodule.eq_top_iff'.mpr
  intro t
  convert W.add_mem (W.smul_mem (t 0) hc.1) (W.smul_mem (t 1) hc.2) using 1
  ext i
  fin_cases i <;> simp [c₀,c₁]

private theorem isSpin : IsSpinAction act := ⟨act_sq, act_irreducible⟩

private theorem unit_norm (v : U) : ‖(v : E)‖ = 1 := by
  exact norm_eq_of_mem_sphere v

private theorem unit_z (v : U) : z v.val * conj (z v.val) = 1 := by
  rw [z_norm, unit_norm]
  norm_num

private theorem z_ne_zero (v : U) : z v.val ≠ 0 := by
  intro h
  have := unit_z v
  rw [h,zero_mul] at this
  norm_num at this

private theorem conj_z (v : U) : conj (z v.val) = (z v.val)⁻¹ := by
  calc
    conj (z v.val) = (z v.val * conj (z v.val)) * (z v.val)⁻¹ := by
      rw [mul_comm (z v.val),mul_assoc,mul_inv_cancel₀ (z_ne_zero v),mul_one]
    _ = _ := by rw [unit_z,one_mul]

private def eigenvec (v : U) : S := ![z v.val, ii]

private theorem eigenvec_mem (v : U) : eigenvec v ∈ (act v.val).eigenspace ii := by
  apply Module.End.mem_eigenspace_iff.mpr
  funext i
  fin_cases i
  · simp [eigenvec, act_apply, mul_comm]
  · simp [eigenvec, act_apply, mul_comm, unit_z, Complex.I_mul_I]

private def eigenvecSub (v : U) : (act v.val).eigenspace ii := ⟨eigenvec v, eigenvec_mem v⟩

private def eigEquiv (v : U) : ℂ ≃ₗ[ℂ] (act v.val).eigenspace ii where
  toFun c := c • eigenvecSub v
  map_add' c d := add_smul c d _
  map_smul' c d := by simp [smul_smul]
  invFun x := x.val 1 / ii
  left_inv c := by simp [eigenvecSub,eigenvec, Complex.I_ne_zero]
  right_inv x := by
    have hh := congrFun (Module.End.mem_eigenspace_iff.mp x.property) 0
    have hh' : z v.val * x.val 1 = ii * x.val 0 := by
      simpa [act_apply] using hh
    apply Subtype.ext
    funext j
    fin_cases j
    · change (x.val 1 / ii) * z v.val = x.val 0
      rw [div_mul_eq_mul_div, div_eq_iff Complex.I_ne_zero]
      rw [mul_comm (x.val 1), mul_comm (x.val 0)]
      exact hh'
    · change (x.val 1 / ii) * ii = x.val 1
      exact div_mul_cancel₀ _ Complex.I_ne_zero

private def eigBasis (v : U) : Eigenbasis act v := (Module.Basis.singleton (Fin 1) ℂ).map (eigEquiv v)

private theorem basis_apply (v : U) (i : Fin 1) : ((eigBasis v i : (act v.val).eigenspace ii) : S) =
    eigenvec v := by
  simp [eigBasis, eigEquiv, eigenvecSub]

private theorem volume (v w : U) :
    pairVolume (eigBasis v) (eigBasis w) = ii * (z v.val - z w.val) := by
  unfold pairVolume
  rw [Matrix.det_fin_two]
  change ((eigBasis v 0 : (act v.val).eigenspace ii) : S) 0 *
      ((eigBasis w 0 : (act w.val).eigenspace ii) : S) 1 -
    ((eigBasis w 0 : (act w.val).eigenspace ii) : S) 0 *
      ((eigBasis v 0 : (act v.val).eigenspace ii) : S) 1 = _
  simp [basis_apply,eigenvec]
  ring

private def flipLin : E →ₗ[ℝ] E :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun i => if i = 0 then coord i else -coord i)

@[simp] private theorem flip_apply (x : E) (i : Fin 2) :
    flipLin x i = if i = 0 then x i else -x i := by
  by_cases h : i = 0 <;> simp [flipLin,h]

private theorem flip_twice (x : E) : flipLin (flipLin x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

private theorem flip_norm (x : E) : ‖flipLin x‖ = ‖x‖ := by
  have h : ‖flipLin x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    simp
  nlinarith only [h, norm_nonneg (flipLin x), norm_nonneg x]

private theorem flip_mem (v : U) : flipLin v.val ∈ Metric.sphere (0 : E) 1 := by
  simp [flip_norm]

private def flipEquiv : U ≃ U where
  toFun v := ⟨flipLin v.val,flip_mem v⟩
  invFun v := ⟨flipLin v.val,flip_mem v⟩
  left_inv v := Subtype.ext (flip_twice v.val)
  right_inv v := Subtype.ext (flip_twice v.val)

private def reflection : U ≃ₘ⟮𝓡 1, 𝓡 1⟯ U := by
  letI : Fact (Module.finrank ℝ E = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ,E) ∞ (fun v : U => flipLin v.val) :=
    flipLin.toContinuousLinearMap.contMDiff.comp contMDiff_coe_sphere
  exact ⟨flipEquiv, hc.codRestrict_sphere (n := 1) flip_mem, hc.codRestrict_sphere (n := 1) flip_mem⟩

private theorem reflection_val (v : U) : (reflection v).val = flipLin v.val := rfl

private theorem z_reflection (v : U) : z (reflection v).val = (z v.val)⁻¹ := by
  rw [← conj_z,reflection_val]
  simp [z, neg_mul]

private theorem z_injective : Function.Injective z := by
  intro x y he
  apply PiLp.ext
  intro i
  fin_cases i
  · simpa [z, Complex.add_re, Complex.mul_re] using congrArg Complex.re he
  · simpa [z, Complex.add_im, Complex.mul_im] using congrArg Complex.im he

private theorem refl_preserves (v : Fin 4 → U) (hv : Function.Injective v) :
    crossRatio eigBasis (fun i => reflection (v i)) = crossRatio eigBasis v := by
  let a := z (v 0).val
  let b := z (v 1).val
  let c := z (v 2).val
  let d := z (v 3).val
  have ha : a ≠ 0 := z_ne_zero _
  have hb : b ≠ 0 := z_ne_zero _
  have hc : c ≠ 0 := z_ne_zero _
  have hd : d ≠ 0 := z_ne_zero _
  have hne (i j : Fin 4) (hij : i ≠ j) : z (v i).val ≠ z (v j).val :=
    fun e => hij (hv (Subtype.ext (z_injective e)))
  have h₀ : a-c ≠ 0 := sub_ne_zero.mpr (hne 0 2 (by decide))
  have h₁ : b-d ≠ 0 := sub_ne_zero.mpr (hne 1 3 (by decide))
  have h₂ : a⁻¹-c⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => h₀ (sub_eq_zero.mpr (inv_injective h)))
  have h₃ : b⁻¹-d⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => h₁ (sub_eq_zero.mpr (inv_injective h)))
  simp only [crossRatio,volume,z_reflection]
  change (ii*(a⁻¹-d⁻¹)*(ii*(b⁻¹-c⁻¹))) / (ii*(a⁻¹-c⁻¹)*(ii*(b⁻¹-d⁻¹))) =
    (ii*(a-d)*(ii*(b-c))) / (ii*(a-c)*(ii*(b-d)))
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero Complex.I_ne_zero h₂)
    (mul_ne_zero Complex.I_ne_zero h₃)) (mul_ne_zero (mul_ne_zero Complex.I_ne_zero h₀)
    (mul_ne_zero Complex.I_ne_zero h₁))).mpr
  field_simp [ha,hb,hc,hd]
  ring

@[simp] private theorem flip_e₀ : flipLin (e 0) = e 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

@[simp] private theorem flip_e₁ : flipLin (e 1) = -e 1 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

private theorem flip_det : LinearMap.det flipLin = -1 := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb (i : Fin 2) : B i = e i := EuclideanSpace.basisFun_apply _ _ _
  have hr (x : E) (i : Fin 2) : B.repr x i = x i := by
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).coe_toBasis_repr_apply x i
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hb, hr]

private def ray (x : E) : Lorentz 2 := (1,x)

private theorem ray_add_neg (x : E) : ray x + ray (-x) = (2,0) := by
  norm_num [ray]

private def point (i : Fin 2) : U :=
  ⟨e i, by simp [e]⟩

private theorem not_lorentz : ¬ IsLorentzAction reflection := by
  rintro ⟨g, hg, hform, h⟩
  obtain ⟨p,hp,hp'⟩ := h (point 0)
  obtain ⟨m,_,hm'⟩ := h (-(point 0))
  obtain ⟨q,_,hq'⟩ := h (point 1)
  obtain ⟨r,_,hr'⟩ := h (-(point 1))
  have gp : g (ray (e 0)) = p • ray (e 0) := by
    simpa [reflection_val,point,ray] using hp'
  have gm : g (ray (-e 0)) = m • ray (-e 0) := by
    simpa [reflection_val,point,ray] using hm'
  have gq : g (ray (e 1)) = q • ray (-e 1) := by
    simpa [reflection_val,point,ray] using hq'
  have gr : g (ray (-e 1)) = r • ray (e 1) := by
    simpa [reflection_val,point,ray] using hr'
  have hE₀ : g (2,0) = p • ray (e 0) + m • ray (-e 0) := by
    rw [← ray_add_neg (e 0), map_add, gp, gm]
  have hE₁ : g (2,0) = q • ray (-e 1) + r • ray (e 1) := by
    rw [← ray_add_neg (e 1), map_add, gq, gr]
  -- Computing the time-axis image using either pair of opposite rays equates the scales.
  have he := hE₀.symm.trans hE₁
  have he₀ := congrArg (fun x : Lorentz 2 => x.2 0) he
  have he₁ := congrArg (fun x : Lorentz 2 => x.2 1) he
  have he₂ := congrArg (fun x : Lorentz 2 => x.1) he
  simp [ray] at he₀ he₁ he₂
  have hm : m = p := by linarith
  have hq : q = p := by linarith
  have hr : r = p := by linarith
  have g20 : g (2,0) = (2*p,0) := by
    rw [hE₀,hm,← smul_add,ray_add_neg]
    ext <;> simp [mul_comm]
  have hp1 : p = 1 := by
    have hh := hform (2,0)
    rw [g20] at hh
    norm_num [lorentzForm] at hh
    have hz : (p-1)*(p+1) = 0 := by nlinarith only [hh]
    rcases mul_eq_zero.mp hz with h | h <;> linarith
  have gt : g (1,0) = (1,0) := by
    have hh : (2 : ℝ) • g (1,0) = (2,0) := by
      rw [← map_smul]
      simpa [hp1] using g20
    apply Prod.ext
    · have h' := congrArg Prod.fst hh
      simp at h'
      linarith
    · have h' := congrArg Prod.snd hh
      simp only [Prod.smul_snd] at h'
      exact (smul_eq_zero.mp h').resolve_left (by norm_num)
  have gs₀ : g (0,e 0) = (0,e 0) := by
    have hh : g (0,e 0) = g (ray (e 0)) - g (1,0) := by
      rw [← map_sub]
      simp [ray]
    rw [hh,gp,gt,hp1]
    simp [ray]
  have gs₁ : g (0,e 1) = (0,-e 1) := by
    have hh : g (0,e 1) = g (ray (e 1)) - g (1,0) := by
      rw [← map_sub]
      simp [ray]
    rw [hh,gq,gt,hq,hp1]
    simp [ray]
  have hG : g.toLinearMap = LinearMap.prodMap LinearMap.id flipLin := by
    apply LinearMap.ext
    intro x
    have hx : x = x.1 • ((1,0): Lorentz 2) + x.2 0 • (0,e 0) + x.2 1 • (0,e 1) := by
      apply Prod.ext
      · simp
      · apply PiLp.ext
        intro i
        fin_cases i <;> simp
    change g x = (LinearMap.prodMap LinearMap.id flipLin) x
    conv_lhs =>
      rw [hx,map_add,map_add,map_smul,map_smul,map_smul,gt,gs₀,gs₁]
    conv_rhs =>
      rw [hx,map_add,map_add,map_smul,map_smul,map_smul]
    simp
  rw [hG,LinearMap.det_prodMap,flip_det] at hg
  norm_num at hg

private theorem disproof : ¬ (type_of% @OMA.S_mo_511619.main) := by
  intro h
  exact not_lorentz ((h 1 1 (by decide) (by decide) act isSpin eigBasis reflection).mp refl_preserves)

end
end OMA.Spin511619

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511619.main) := OMA.Spin511619.disproof
