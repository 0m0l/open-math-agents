import OMAStatements.S_mo_56242

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open OMA.S_mo_56242 EisensteinSeries Filter Topology ModularForm
open scoped MatrixGroups ModularForm Manifold

namespace Counter

private lemma fac : Factorization {5} 5 := by
  refine ⟨by decide, by simp, ?_, ?_⟩
  · simp only [Finset.mem_singleton, forall_eq]
    right; right; right
    decide
  · simp

private def chi (d : ZMod 5) : ℤ := if d = 1 ∨ d = 4 then 1 else -1

private lemma char_eq (n : ℤ) (hn : (n : ZMod 5) ≠ 0) :
    character {5} n = chi n := by
  simp only [character, Finset.prod_singleton]
  change jacobiSym n 5 = _
  rw [jacobiSym.mod_left, ← ZMod.val_intCast]
  suffices ∀ d : ZMod 5, d ≠ 0 → jacobiSym d.val 5 = chi d from this _ hn
  intro d hd
  have cases5 : ∀ x : ZMod 5, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases cases5 d hd with rfl | rfl | rfl | rfl
  · change jacobiSym 1 5 = 1
    norm_num
  · change jacobiSym 2 5 = -1
    norm_num
  · change jacobiSym 3 5 = -1
    norm_num
  · change jacobiSym 4 5 = 1
    norm_num

private lemma diag (γ : SL(2, ℤ)) (h : γ ∈ Gamma0 5) :
    (γ.val 0 0 : ZMod 5) * (γ.val 1 1 : ZMod 5) = 1 := by
  have hc : (γ.val 1 0 : ZMod 5) = 0 := Gamma0_mem.mp h
  have he := congrArg (Int.cast (R := ZMod 5)) γ.prop
  simpa only [det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_one, hc, mul_zero,
    sub_zero] using he

private noncomputable def E (t : ZMod 5) : ℍ → ℂ := eisensteinSeries ![0, t] 4

private lemma E_slash (γ : SL(2, ℤ)) (h : γ ∈ Gamma0 5) (t : ZMod 5) :
    E t ∣[(4 : ℤ)] γ = E (t * γ.val 1 1) := by
  have hc : (γ.val 1 0 : ZMod 5) = 0 := Gamma0_mem.mp h
  unfold E
  rw [eisensteinSeries_slash_apply]
  congr 1
  ext i
  fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, hc]

private lemma E_neg (t : ZMod 5) : E (-t) = E t := by
  have h := E_slash (-1) (by rw [Gamma0_mem]; simp) t
  simp [SL_slash_def, denom] at h
  norm_num at h
  exact h.symm

private noncomputable def F : ℍ → ℂ := E 1 - E 2

private lemma form : IsForm 5 {5} 4 F := by
  let f := eisensteinSeriesMF (by decide : (3 : ℤ) ≤ 4) ![0, (1 : ZMod 5)] -
    eisensteinSeriesMF (by decide : (3 : ℤ) ≤ 4) ![0, (2 : ZMod 5)]
  refine ⟨f.holo', fun c hc => f.bdd_at_cusps' ?_, fun γ h => ?_⟩
  · exact (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hc
  · have hd : (γ.val 1 1 : ZMod 5) ≠ 0 :=
      (show ∀ x y : ZMod 5, x * y = 1 → y ≠ 0 by decide) _ _ (diag γ h)
    rw [char_eq _ hd]
    unfold F
    rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, E_slash γ h,
      E_slash γ h, one_mul]
    generalize (γ.val 1 1 : ZMod 5) = d at *
    have cases5 : ∀ x : ZMod 5, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    rcases cases5 d hd with rfl | rfl | rfl | rfl
    · simp [chi]
    · rw [show (2 : ZMod 5) * 2 = -1 by decide, E_neg]
      simp [show chi 2 = -1 by decide, add_comm]
    · rw [show (2 : ZMod 5) * 3 = 1 by decide, show (3 : ZMod 5) = -2 by decide, E_neg]
      simp [show chi (-2) = -1 by decide, add_comm]
    · rw [show (2 : ZMod 5) * 4 = -2 by decide, show (4 : ZMod 5) = -1 by decide, E_neg, E_neg]
      simp [show chi (-1) = 1 by decide]

private noncomputable def z (y : ℝ) : ℍ :=
  ⟨Complex.I * ↑(max y 1), by simp⟩

private lemma dom (v : Fin 2 → ℤ) (y : ℝ) :
    ‖eisSummand 4 v (z y)‖ ≤ ‖eisSummand 4 v ⟨Complex.I, by simp⟩‖ := by
  by_cases hv : v 0 = 0
  · simp [eisSummand, hv]
  have hp : 0 < ‖(v 0 : ℂ) * Complex.I + v 1‖ := by
    refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    simp [hv]
  simp only [eisSummand, z, coe_mk, _root_.zpow_neg, norm_inv, norm_pow, zpow_ofNat]
  apply inv_anti₀ (pow_pos hp _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  have h : (1 : ℝ) ≤ max y 1 := le_max_right _ _
  nlinarith [mul_nonneg (sq_nonneg (v 0 : ℝ)) (show 0 ≤ max y 1 ^ 2 - 1 by nlinarith)]

private lemma lim (v : Fin 2 → ℤ) (hv : v 0 ≠ 0) :
    Tendsto (fun y : ℝ => eisSummand 4 v (z y)) atTop (𝓝 0) := by
  have ht : Tendsto (fun y : ℝ => ‖(v 0 : ℂ) * (z y : ℂ) + v 1‖) atTop atTop := by
    refine tendsto_atTop_mono (f := id) (fun y => ?_) tendsto_id
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [z, abs_mul]
    have h : (1 : ℝ) ≤ |(v 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hv
    have hm : 1 ≤ max y 1 := le_max_right _ _
    rw [abs_of_pos (by linarith : 0 < max y 1)]
    nlinarith [le_max_left y (1 : ℝ)]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht4 : Tendsto (fun y : ℝ => ‖(v 0 : ℂ) * (z y : ℂ) + v 1‖ ^ (4 : ℕ)) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp ht
  simp only [eisSummand, _root_.zpow_neg, norm_inv, norm_pow, zpow_ofNat]
  exact ht4.inv_tendsto_atTop

private lemma Elim (t : ZMod 5) (ht : t ≠ -1) :
    Tendsto (fun y : ℝ => E t (z y)) atTop (𝓝 (if t = 1 then 1 else 0)) := by
  let S := gammaSet 5 1 ![0, t]
  let L : S → ℂ := fun v => if v.val = ![0, 1] then 1 else 0
  have hh (v : S) : Tendsto (fun y : ℝ => eisSummand 4 v.val (z y)) atTop (𝓝 (L v)) := by
    by_cases h : v.val 0 = 0
    · have g := v.property.2
      rw [h, Int.zero_gcd] at g
      rcases Int.natAbs_eq_iff.mp g with e | e
      · have he : v.val = ![0, 1] := by ext i; fin_cases i <;> simp [h, e]
        simp [L, he, eisSummand]
      · have he := congrFun v.property.1 1
        exact (ht (by simpa [e, eq_comm] using he)).elim
    · have hn : v.val ≠ ![0, 1] := fun he => h (by simp [he])
      simpa only [L, if_neg hn] using lim v.val h
  have hs : Summable (fun v : S => ‖eisSummand 4 v.val ⟨Complex.I, by simp⟩‖) :=
    (summable_norm_eisSummand (by decide : (3 : ℤ) ≤ 4) ⟨Complex.I, by simp⟩).subtype _
  have hsum : ∑' v : S, L v = if t = 1 then 1 else 0 := by
    split
    next ht1 =>
      have hm : ![0, (1 : ℤ)] ∈ S := by
        refine ⟨?_, by decide⟩
        ext i; fin_cases i <;> simp [ht1]
      let a : S := ⟨_, hm⟩
      rw [tsum_eq_single a]
      · simp [L, a]
      · exact fun v hv => if_neg (fun e => hv (Subtype.ext e))
    next ht1 =>
      have hz (v : S) : L v = 0 := by
        apply if_neg
        intro he
        exact ht1 (by simpa [he, eq_comm] using congrFun v.property.1 1)
      simp [hz]
  rw [← hsum]
  exact tendsto_tsum_of_dominated_convergence hs hh
    (Eventually.of_forall fun y v => dom v.val y)

private lemma F_ne : F ≠ 0 := by
  intro h
  have he : E 1 = E 2 := sub_eq_zero.mp h
  have h1 := Elim 1 (by decide)
  have h2 := Elim 2 (by decide)
  rw [he] at h1
  have := tendsto_nhds_unique h1 h2
  simp [show (2 : ZMod 5) ≠ 1 by decide] at this

private noncomputable def w : GL (Fin 2) ℚ :=
  ⟨!![0, -1; 5, 0], !![0, 1 / 5; -1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]⟩

private def u : SL(2, ℤ) := ⟨!![2, 1; 5, 3], by decide⟩

private noncomputable def w' := mapGL ℚ u * w

private lemma rep : IsRepresentative 5 5 w := by
  refine ⟨!![0, -1; 5, 0], ?_, by decide, by decide, by decide, by decide⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [w]

private lemma glval {R : Type} [CommRing R] (γ : SL(2, ℤ)) :
    (mapGL R γ).val = γ.val.map (Int.castRingHom R) := rfl

private lemma rep' : IsRepresentative 5 5 w' := by
  refine ⟨!![5, -2; 15, -5], ?_, by decide, by decide, by decide, by decide⟩
  rw [w', Units.val_mul, glval]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [u, w, mul_apply, Fin.sum_univ_two]

private lemma rwval : (realGL w).val = !![0, -1; 5, (0 : ℝ)] := by
  ext i j
  rw [realGL, GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> norm_num [w]

private lemma sqSlash (f : ℍ → ℂ) :
    (f ∣[(4 : ℤ)] realGL w) ∣[(4 : ℤ)] realGL w = (25 : ℂ) • f := by
  rw [← SlashAction.slash_mul]
  let g := realGL w * realGL w
  have hv : g.val = !![-5, 0; 0, (-5 : ℝ)] := by
    rw [show g.val = (realGL w).val * (realGL w).val from rfl, rwval]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]
  have hd : (g.det : ℝ) = 25 := by
    change g.val.det = _
    rw [hv]
    norm_num [det_fin_two]
  have hp : 0 < (g.det : ℝ) := by rw [hd]; norm_num
  have hs (x : ℍ) : g • x = x := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos hp]
    simp [num, denom, hv]
  change f ∣[(4 : ℤ)] g = _
  rw [slash_def]
  funext x
  simp [σ, hs, hd, denom, hv]
  ring

private noncomputable def W (f : ℍ → ℂ) : ℍ → ℂ :=
  (5 : ℂ)⁻¹ • (f ∣[(4 : ℤ)] realGL w)

private lemma invol (f : ℍ → ℂ) : W (W f) = f := by
  unfold W
  rw [smul_slash, sqSlash, map_inv₀, map_ofNat, smul_smul, smul_smul]
  norm_num

private lemma normFactor :
    (↑(Real.sqrt (↑(5 : ℕ) : ℝ)) : ℂ) ^ (2 - (4 : ℤ)) = (5 : ℂ)⁻¹ := by
  rw [show (2 - (4 : ℤ)) = -2 by decide, _root_.zpow_neg, zpow_two,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  norm_num

private lemma liftSlash (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    f ∣[(4 : ℤ)] γ = f ∣[(4 : ℤ)] mapGL ℝ γ := rfl

private lemma other {f : ℍ → ℂ} (hf : IsForm 5 {5} 4 f) :
    atkinSlash 4 5 w' f = -W f := by
  have hr : realGL w' = mapGL ℝ u * realGL w := by
    rw [w', map_mul]
    congr 1
    ext i j
    rw [realGL, GeneralLinearGroup.map_apply, glval, glval]
    simp
  have hu : u ∈ Gamma0 5 := by rw [Gamma0_mem]; decide
  have hv : character {5} (u.val 1 1) = -1 := by
    change character {5} 3 = -1
    rw [char_eq _ (by decide)]
    decide
  rw [atkinSlash, normFactor, hr, SlashAction.slash_mul, ← liftSlash,
    hf.2.2 u hu, hv]
  simp [W, SlashAction.neg_slash]

private lemma conjugate (γ : SL(2, ℤ)) (h : γ ∈ Gamma0 5) :
    ∃ γ' : SL(2, ℤ), γ' ∈ Gamma0 5 ∧
      realGL w * mapGL ℝ γ = mapGL ℝ γ' * realGL w ∧
      character {5} (γ'.val 1 1) = character {5} (γ.val 1 1) := by
  have hc : (γ.val 1 0 : ZMod 5) = 0 := Gamma0_mem.mp h
  obtain ⟨b, hb⟩ : (5 : ℤ) ∣ γ.val 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  have hdet : (!![γ.val 1 1, -b; -5 * γ.val 0 1, γ.val 0 0]).det = 1 := by
    have hg := γ.prop
    rw [det_fin_two, hb] at hg
    simp [det_fin_two]
    linarith
  let γ' : SL(2, ℤ) := ⟨_, hdet⟩
  refine ⟨γ', ?_, ?_, ?_⟩
  · rw [Gamma0_mem]
    simp [γ', show (5 : ZMod 5) = 0 by decide]
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, rwval, glval, glval]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [γ', mul_apply, Fin.sum_univ_two, hb] <;> ring
  · change character {5} (γ.val 0 0) = character {5} (γ.val 1 1)
    have aux : ∀ a d : ZMod 5, a * d = 1 → a ≠ 0 ∧ d ≠ 0 ∧ chi a = chi d := by decide
    obtain ⟨ha, hd, he⟩ := aux _ _ (diag γ h)
    rw [char_eq _ ha, char_eq _ hd, he]

private lemma Wform {f : ℍ → ℂ} (hf : IsForm 5 {5} 4 f) : IsForm 5 {5} 4 (W f) := by
  refine ⟨(hf.1.slash 4 (realGL w)).const_smul _, ?_, ?_⟩
  · intro c hc
    have hr : IsCusp (realGL w • c) 𝒮ℒ := by
      rw [isCusp_SL2Z_iff] at hc ⊢
      obtain ⟨q, rfl⟩ := hc
      exact ⟨w • q, OnePoint.map_smul (Rat.castHom ℝ) w q⟩
    have H := OnePoint.IsBoundedAt.smul_iff.mp (hf.2.1 _ hr)
    intro g hg
    rw [W, smul_slash]
    exact (H g hg).const_smul_left _
  · intro γ h
    obtain ⟨γ', h', he, hv⟩ := conjugate γ h
    unfold W
    rw [SL_smul_slash, liftSlash, ← SlashAction.slash_mul, he, SlashAction.slash_mul,
      ← liftSlash, hf.2.2 γ' h', hv, smul_slash, map_intCast, smul_comm]

private lemma eigen : ∃ (f : ℍ → ℂ) (d : ℤ), IsForm 5 {5} 4 f ∧ f ≠ 0 ∧
    (d = 1 ∨ d = -1) ∧ W f = (d : ℂ) • f := by
  by_cases h : F + W F = 0
  · refine ⟨F, -1, form, F_ne, Or.inr rfl, ?_⟩
    simpa using (eq_neg_of_add_eq_zero_left (show W F + F = 0 by rw [add_comm, h]))
  · refine ⟨F + W F, 1, ?_, h, Or.inl rfl, ?_⟩
    · have hF := Wform form
      refine ⟨form.1.add hF.1, fun c hc => (form.2.1 c hc).add (hF.2.1 c hc), ?_⟩
      intro γ hγ
      rw [SlashAction.add_slash, form.2.2 γ hγ, hF.2.2 γ hγ, smul_add]
    · have hadd (a b : ℍ → ℂ) : W (a + b) = W a + W b := by
        simp only [W, SlashAction.add_slash, smul_add]
      rw [hadd, invol, add_comm, Int.cast_one, one_smul]

end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56242.main) := by
  intro H
  obtain ⟨f, d, hf, hn, hd, he⟩ := eigen
  have spec (g : GL (Fin 2) ℚ) (hg : IsRepresentative 5 5 g) :
      atkinSlash 4 5 g f = (d : ℂ) • f ↔
      ∀ n : ℕ, localChar 5 n = -d → (UpperHalfPlane.qExpansion 1 f).coeff n = 0 := by
    have hu : ∀ P ∈ ({5} : Finset ℤ), IsRepresentative 5 P.natAbs g := by
      simp only [Finset.mem_singleton, forall_eq]
      exact hg
    simpa only [Finset.mem_singleton, forall_eq, show (5 : ℤ).natAbs = 5 by rfl] using
      H 5 {5} fac 4 (fun _ => g) hu (fun _ => d) (fun _ _ => hd) f hf
  have h1 : atkinSlash 4 5 w f = (d : ℂ) • f := by
    rw [atkinSlash, normFactor]
    exact he
  have h2 := (spec w' rep').mpr ((spec w rep).mp h1)
  rw [other hf, he] at h2
  have hz : (2 : ℂ) • ((d : ℂ) • f) = 0 := by
    rw [two_smul, ← neg_add_cancel ((d : ℂ) • f)]
    exact congrArg (· + (d : ℂ) • f) h2.symm
  rw [smul_smul] at hz
  exact hn ((smul_eq_zero.mp hz).resolve_left (by rcases hd with rfl | rfl <;> norm_num))
