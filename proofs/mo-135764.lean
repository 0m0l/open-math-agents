import OMAStatements.S_mo_135764

open OMA.S_mo_135764

namespace OMA.P_mo_135764

open ContinuousAlternatingMap

private noncomputable def radial {n : ℕ} (a : Fin n → ℕ) : Coordinates n :=
  fun i => if a i = 0 then 0 else (weight a : ℂ)⁻¹

private lemma active_radial {n : ℕ} (a : Fin n → ℕ) (j : Option (Fin n)) :
    active j a (radial a) = radial a := by
  funext i
  by_cases hi : a i = 0 <;> simp [active, radial, hi]

private lemma norm_radial_le {n : ℕ} (a : Fin n → ℕ) (ha : weight a ≠ 0) :
    ‖radial a‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  by_cases hi : a i = 0
  · simp [radial, hi]
  · have h : 1 ≤ weight a := Nat.one_le_iff_ne_zero.mpr ha
    simp only [radial, if_neg hi, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast h)

private lemma exponentForm_radial {n : ℕ} (a : Fin n → ℕ) (ha : weight a ≠ 0) :
    exponentForm a (radial a) = 1 := by
  have h : (weight a : ℂ) ≠ 0 := by exact_mod_cast ha
  calc
    exponentForm a (radial a) = ∑ i : Fin n, (a i : ℂ) * (weight a : ℂ)⁻¹ := by
      simp only [exponentForm, _root_.sum_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : a i = 0 <;> simp [radial, hi]
    _ = (weight a : ℂ) * (weight a : ℂ)⁻¹ := by
      rw [← Finset.sum_mul, weight, Nat.cast_sum]
    _ = 1 := mul_inv_cancel₀ h

private lemma eq_zero_of_weight_zero {n : ℕ} (a : Fin n → ℕ) (h : weight a = 0) :
    a = 0 := by
  funext i
  have hi : a i ≤ weight a := Finset.single_le_sum
    (fun b _ => Nat.zero_le (a b)) (Finset.mem_univ i)
  change a i = 0
  omega

private lemma constant_coeff_eq_zero {n k : ℕ} (j : Option (Fin n)) (F : Coeff n (k + 2))
    (hF : ∀ v, F v = F (fun l => active j 0 (v l))) : F = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hF v]
  cases j with
  | none =>
    change F.toAlternatingMap 0 = 0
    exact F.toAlternatingMap.map_zero
  | some i =>
    let e : Coordinates n := Pi.single i 1
    have hv : (fun l => active (some i) 0 (v l)) = (fun l => v l i • e) := by
      funext l m
      by_cases hm : m = i
      · subst m
        simp [active, e]
      · simp [active, e, hm, Ne.symm hm, Pi.single_eq_of_ne]
    rw [hv]
    change F.toAlternatingMap (fun l => v l i • e) = 0
    rw [AlternatingMap.map_smul_univ]
    have hrep : F.toAlternatingMap (fun _ => e) = 0 :=
      F.toAlternatingMap.map_eq_zero_of_eq _ (i := 0) (j := Fin.succ 0) rfl (by simp)
    rw [hrep, smul_zero]

private lemma wedge_apply {n q : ℕ} (L : Coordinates n →L[ℂ] ℂ) (F : Coeff n q)
    (v : Fin (q + 1) → Coordinates n) :
    alternatizeUncurryFin (L.smulRight F) v =
      ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • (L (v i) * F (i.removeNth v)) := by
  simp only [alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]

private lemma wedge_curry_of_closed {n q : ℕ} (L : Coordinates n →L[ℂ] ℂ)
    (F : Coeff n (q + 1)) (x : Coordinates n) (hx : L x = 1)
    (hF : alternatizeUncurryFin (L.smulRight F) = 0) :
    alternatizeUncurryFin (L.smulRight (F.curryLeft x)) = F := by
  apply ContinuousAlternatingMap.ext
  intro v
  have h := congrArg (fun A : Coeff n (q + 2) => A (Fin.cons x v)) hF
  symm
  apply sub_eq_zero.mp
  have hremove (i : Fin (q + 1)) :
      i.succ.removeNth (Fin.cons x v : Fin (q + 2) → Coordinates n) =
        (Fin.cons x (i.removeNth v) : Fin (q + 1) → Coordinates n) :=
    Fin.cons_comp_succ_succAbove x v i
  rw [wedge_apply, Fin.sum_univ_succ] at h
  simpa only [wedge_apply, Fin.val_zero, pow_zero, one_smul, Fin.cons_zero,
    Fin.removeNth_zero, Fin.tail_cons, Fin.val_succ, pow_succ, mul_smul, neg_one_smul,
    smul_neg, Fin.cons_succ, hremove, hx, one_mul,
    Finset.sum_neg_distrib, ContinuousAlternatingMap.curryLeft_apply_apply, Matrix.vecCons,
    sub_eq_add_neg, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] using h

private lemma curry_preserves_active {n k : ℕ} (j : Option (Fin n)) (a : Fin n → ℕ)
    (F : Coeff n (k + 2)) (hF : ∀ v, F v = F (fun l => active j a (v l)))
    (v : Fin (k + 1) → Coordinates n) :
    F.curryLeft (radial a) v = F.curryLeft (radial a) (fun l => active j a (v l)) := by
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, Matrix.vecCons]
  rw [hF (Fin.cons (radial a) v)]
  congr 1
  funext l
  refine Fin.cases ?_ (fun i => ?_) l
  · simp [active_radial]
  · simp

end OMA.P_mo_135764

open OMA.P_mo_135764

theorem OMA.solution : type_of% @OMA.S_mo_135764.main := by
  intro n k j f hf hc
  obtain ⟨hsupport, r, hr, hs⟩ := hf
  let g : (Fin n → ℕ) → Coeff n (k + 1) := fun a => (f a).curryLeft (radial a)
  refine ⟨g, ⟨fun a v => curry_preserves_active j a (f a) (hsupport a) v, r, hr, ?_⟩, ?_⟩
  · apply hs.of_nonneg_of_le (fun a => by positivity)
    intro a
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases ha : weight a = 0
    · have ha0 := eq_zero_of_weight_zero a ha
      subst a
      have hz := constant_coeff_eq_zero j (f 0) (hsupport 0)
      simp [g, hz]
    · calc
        ‖g a‖ ≤ ‖(f a).curryLeft‖ * ‖radial a‖ := ((f a).curryLeft).le_opNorm _
        _ ≤ ‖f a‖ := by
          rw [ContinuousAlternatingMap.norm_curryLeft]
          simpa using mul_le_mul_of_nonneg_left (norm_radial_le a ha) (norm_nonneg (f a))
  · funext a
    change ContinuousAlternatingMap.alternatizeUncurryFin ((exponentForm a).smulRight (g a)) = f a
    by_cases ha : weight a = 0
    · have ha0 := eq_zero_of_weight_zero a ha
      subst a
      have hz := constant_coeff_eq_zero j (f 0) (hsupport 0)
      simp [g, hz]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (Coordinates n) ℂ).map_zero
    · exact wedge_curry_of_closed (exponentForm a) (f a) (radial a)
        (exponentForm_radial a ha) (congrFun hc a)
