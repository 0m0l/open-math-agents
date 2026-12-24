import OMAStatements.S_mo_67112

open Metric
open scoped Quaternion
noncomputable section

private abbrev Q := sphere (0 : ℍ) 1

private instance : ConnectedSpace Q :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere (by rw [Quaternion.rank_eq_four]; norm_num) _ (by norm_num))

private def rot (z : ℂ) (q : ℍ) : ℍ :=
  ⟨q.re, q.imI, z.re * q.imJ - z.im * q.imK, z.im * q.imJ + z.re * q.imK⟩

private theorem unit_rel (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe z

private def act (z : Circle) (q : Q) : Q :=
  ⟨rot z q, mem_sphere_zero_iff_norm.mpr (by
    have hq := mem_sphere_zero_iff_norm.mp q.property
    have h : Quaternion.normSq (rot z q) = Quaternion.normSq q := by
      simp only [Quaternion.normSq_def']
      dsimp only [rot]
      linear_combination ((q : ℍ).imJ ^ 2 + (q : ℍ).imK ^ 2) * unit_rel z
    rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self, hq] at h
    nlinarith [norm_nonneg (rot z q)])⟩

private theorem act_one (q : Q) : act 1 q = q := by
  apply Subtype.ext
  change rot (1 : ℂ) q = _
  ext <;> simp [rot]

private theorem act_comp (z w : Circle) (q : Q) : act (z*w) q = act z (act w q) := by
  apply Subtype.ext
  change rot ((z : ℂ)*w) q = rot z (rot w q)
  ext <;> simp [rot, Complex.mul_re, Complex.mul_im] <;> ring

private theorem act_mul (z : Circle) (q r : Q) : act z (q*r) = act z q * act z r := by
  apply Subtype.ext
  change rot z ((q : ℍ)*r) = rot z q * rot z r
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> dsimp only [rot] <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · linear_combination ((q : ℍ).imJ * (r : ℍ).imJ + (q : ℍ).imK * (r : ℍ).imK) * unit_rel z
  · linear_combination -((q : ℍ).imJ * (r : ℍ).imK - (q : ℍ).imK * (r : ℍ).imJ) * unit_rel z
  · ring
  · ring

private def phi : Circle →* MulAut Q where
  toFun z :=
    { toFun := act z
      invFun := act z⁻¹
      left_inv := fun q => by rw [← act_comp, inv_mul_cancel, act_one]
      right_inv := fun q => by rw [← act_comp, mul_inv_cancel, act_one]
      map_mul' := act_mul z }
  map_one' := by apply MulEquiv.ext; intro q; exact act_one q
  map_mul' z w := by apply MulEquiv.ext; intro q; exact act_comp z w q

private abbrev S := SemidirectProduct Q Circle phi
private instance : TopologicalSpace S := SemidirectProduct.equivProd.topologicalSpace
private def he : S ≃ₜ Q × Circle := SemidirectProduct.equivProd.homeomorph
private instance : CompactSpace S := he.symm.compactSpace
private instance : ConnectedSpace S := he.connectedSpace_iff.mpr inferInstance
private instance : T2Space S := he.symm.t2Space

private theorem cont_act : Continuous (fun p : Circle × Q => act p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : Circle × Q => rot p.1 p.2)
  have hz : Continuous (fun p : Circle × Q => (p.1 : ℂ)) := continuous_subtype_val.comp continuous_fst
  have hq : Continuous (fun p : Circle × Q => (p.2 : ℍ)) := continuous_subtype_val.comp continuous_snd
  have hr := Quaternion.continuous_re.comp hq
  have hi := Quaternion.continuous_imI.comp hq
  have hj := Quaternion.continuous_imJ.comp hq
  have hk := Quaternion.continuous_imK.comp hq
  have ha := Complex.continuous_re.comp hz
  have hb := Complex.continuous_im.comp hz
  change Continuous (fun p : Circle × Q =>
    Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 ![(p.2 : ℍ).re,
      (p.2 : ℍ).imI, (p.1 : ℂ).re * (p.2 : ℍ).imJ - (p.1 : ℂ).im * (p.2 : ℍ).imK,
      (p.1 : ℂ).im * (p.2 : ℍ).imJ + (p.1 : ℂ).re * (p.2 : ℍ).imK]))
  apply Quaternion.linearIsometryEquivTuple.symm.continuous.comp
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hr
  · exact hi
  · exact (ha.mul hj).sub (hb.mul hk)
  · exact (hb.mul hj).add (ha.mul hk)

private instance : IsTopologicalGroup S where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    have l : Continuous (fun x : S => x.left) := continuous_fst.comp he.continuous
    have r : Continuous (fun x : S => x.right) := continuous_snd.comp he.continuous
    exact ((l.comp continuous_fst).mul (cont_act.comp ((r.comp continuous_fst).prodMk (l.comp continuous_snd)))).prodMk
      ((r.comp continuous_fst).mul (r.comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    have l : Continuous (fun x : S => x.left) := continuous_fst.comp he.continuous
    have r : Continuous (fun x : S => x.right) := continuous_snd.comp he.continuous
    exact (cont_act.comp (r.inv.prodMk l.inv)).prodMk r.inv

private theorem all_central (x y : Q × Circle) (h : x*x = 1) : x*y = y*x := by
  have hx : (x.1 : ℍ)*(x.1 : ℍ) = 1 := congrArg (fun p : Q × Circle => (p.1 : ℍ)) h
  apply Prod.ext
  · apply Subtype.ext
    change (x.1 : ℍ)*(y.1 : ℍ) = (y.1 : ℍ)*(x.1 : ℍ)
    rcases mul_self_eq_one_iff.mp hx with hh | hh <;> rw [hh] <;> simp
  · exact mul_comm _ _

private def j : Q := ⟨⟨0,0,1,0⟩, mem_sphere_zero_iff_norm.mpr (by
  let a : ℍ := ⟨0,0,1,0⟩
  change ‖a‖ = 1
  have h := Quaternion.normSq_eq_norm_mul_self a
  have ha : Quaternion.normSq a = 1 := by
    rw [Quaternion.normSq_def']
    norm_num [a]
  rw [ha] at h
  nlinarith [norm_nonneg a])⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67112.main) := by
  intro h
  obtain ⟨e⟩ := h S (Q × Circle) ⟨he⟩
  let x : S := ⟨1, -1⟩
  let y : S := ⟨j, 1⟩
  have hx : x*x = 1 := by
    apply SemidirectProduct.ext
    · simp [x]
    · apply Circle.ext
      change (-(1 : ℂ)) * (-1) = 1
      ring
  have hh : e x * e x = 1 := by rw [← map_mul, hx, map_one]
  have hc : x*y = y*x := e.injective (by simpa only [map_mul] using all_central (e x) (e y) hh)
  have bad := congrArg (fun p : S => (p.left : ℍ).imJ) hc
  change ((1 : ℍ) * rot (-1 : ℂ) (j : ℍ)).imJ = ((j : ℍ) * rot 1 1).imJ at bad
  have h1 : rot (1 : ℂ) (1 : ℍ) = 1 := by ext <;> simp [rot]
  rw [one_mul, h1, mul_one] at bad
  norm_num [rot, j] at bad
