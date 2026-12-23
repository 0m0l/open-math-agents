import OMAStatements.S_mo_396787
open OMA.S_mo_396787
open scoped BigOperators
open Polynomial

namespace Mo396787

open Set Metric

lemma max_disk (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f (ball 0 1)) (B : ℝ)
    (hB : ∀ z : Circle, ‖f z‖ ≤ B) :
    ∀ z ∈ closure (ball (0 : ℂ) 1), ‖f z‖ ≤ B := by
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hf _ hz
  intro w hw
  have hw' : ‖w‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hw
  exact hB ⟨w, by simpa [Submonoid.unitSphere] using hw'⟩

lemma real_boundary (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f (ball 0 1))
    (hr : ∀ z : Circle, (f z).im = 0) :
    ∀ z ∈ ball (0 : ℂ) 1, f z = f 0 := by
  let U := ball (0 : ℂ) 1
  have h0 : (0 : ℂ) ∈ U := by simp [U]
  have hE (c : ℝ) (w : ℂ) (hw : w ∈ U) :
      Complex.exp ((c : ℂ) * Complex.I * f w) =
        Complex.exp ((c : ℂ) * Complex.I * f 0) := by
    let g : ℂ → ℂ := fun z => Complex.exp ((c : ℂ) * Complex.I * f z)
    have hg (d : ℝ) :
        DiffContOnCl ℂ (fun z => Complex.exp ((d : ℂ) * Complex.I * f z)) U :=
      ⟨Complex.differentiable_exp.differentiableOn.comp
        (DifferentiableOn.mul (differentiableOn_const _) hf.1) (mapsTo_univ _ _),
       Complex.continuous_exp.comp_continuousOn (ContinuousOn.mul continuousOn_const hf.2)⟩
    have hgB (d : ℝ) (v : ℂ) (hv : v ∈ U) :
        ‖Complex.exp ((d : ℂ) * Complex.I * f v)‖ ≤ 1 :=
      max_disk _ (hg d) 1 (fun z => by
        simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im, hr z]) v (subset_closure hv)
    have hn0 : ‖g 0‖ = 1 := by
      have hb (d : ℝ) : Real.exp (-(d * (f 0).im)) ≤ 1 := by
        simpa [Complex.norm_exp, Complex.mul_re, Complex.mul_im] using hgB d 0 h0
      have h₁ := (Real.exp_le_one_iff.mp (hb 1))
      have h₂ := (Real.exp_le_one_iff.mp (hb (-1)))
      simp at h₁ h₂
      simp [g, Complex.norm_exp, Complex.mul_re, Complex.mul_im, le_antisymm h₂ h₁]
    have hmax : IsMaxOn (norm ∘ g) U 0 := fun v hv => by
      change ‖g v‖ ≤ ‖g 0‖
      rw [hn0]
      exact hgB c v hv
    exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (hg c).1 h0 hmax hw
  have heq : EqOn f (fun _ => f 0) U := by
    intro w hw
    have him : (f w).im = (f 0).im := by
      have h := congrArg norm (hE 1 w hw)
      simpa [Complex.norm_exp, Complex.mul_re, Complex.mul_im] using h
    apply Complex.ext _ him
    by_contra hn
    have hd : (f w - f 0).re ≠ 0 := by simpa [sub_eq_zero] using hn
    have hs : f w - f 0 = Complex.ofReal (f w - f 0).re := by
      apply Complex.ext <;> simp [him]
    have h := hE (Real.pi / (f w - f 0).re) w hw
    have hh : ((Real.pi / (f w - f 0).re : ℝ) : ℂ) * Complex.I * (f w - f 0)
        = (Real.pi : ℂ) * Complex.I := by
      have hd' : ((f w - f 0).re : ℂ) ≠ 0 := by exact_mod_cast hd
      calc
        _ = ((Real.pi : ℂ) / ((f w - f 0).re : ℂ)) *
            Complex.I * ((f w - f 0).re : ℂ) := by
              rw [Complex.ofReal_div, ← hs]
        _ = _ := by field_simp
    have he : Complex.exp (((Real.pi / (f w - f 0).re : ℝ) : ℂ) *
        Complex.I * (f w - f 0)) = 1 := by
      rw [mul_sub, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
    rw [hh, Complex.exp_pi_mul_I] at he
    norm_num at he
  exact heq

noncomputable def prodPoly (s : Multiset ℂ) : ℂ[X] :=
  (s.map (fun a => 1 - C a * X)).prod

@[simp] lemma prodPoly_zero : prodPoly 0 = 1 := rfl

@[simp] lemma prodPoly_cons (a : ℂ) (s : Multiset ℂ) :
    prodPoly (a ::ₘ s) = (1 - C a * X) * prodPoly s := by
  simp [prodPoly]

lemma prodPoly_at_zero (s : Multiset ℂ) : (prodPoly s).eval 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

lemma prodPoly_ne_closed (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ < 1)
    (w : ℂ) (hw : ‖w‖ ≤ 1) : (prodPoly s).eval w ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [prodPoly_cons, eval_mul, eval_sub, eval_one, eval_C, eval_X]
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)))
    intro h
    have ht := hs a (Multiset.mem_cons_self _ _)
    have h' := congrArg norm h
    rw [norm_one, norm_mul] at h'
    nlinarith [norm_nonneg w, norm_nonneg a]

lemma circle_conj_mul (z : Circle) : (z : ℂ) * (starRingEnd ℂ) z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

lemma inside_prod (s : Multiset ℂ) (z : Circle) :
    (s.map (fun a => (z : ℂ) - a)).prod =
      (z : ℂ) ^ s.card * (starRingEnd ℂ) ((prodPoly (s.map (starRingEnd ℂ))).eval z) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, prodPoly_cons,
      eval_mul, eval_sub, eval_one, eval_C, eval_X, map_mul, map_sub, map_one, starRingEnd_self_apply]
    rw [ih, pow_succ]
    have h := circle_conj_mul z
    linear_combination
      (a * ((z : ℂ)^s.card) *
        (starRingEnd ℂ) (eval ↑z (prodPoly (Multiset.map (⇑(starRingEnd ℂ)) s)))) * h

lemma outside_prod (s : Multiset ℂ) (z : ℂ) (hs : ∀ a ∈ s, a ≠ 0) :
    (s.map (fun a => z - a)).prod =
      (s.map (fun a => -a)).prod * (prodPoly (s.map Inv.inv)).eval z := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons, Multiset.prod_cons, prodPoly_cons,
      eval_mul, eval_sub, eval_one, eval_C, eval_X]
    rw [ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))]
    field_simp
    ring

lemma shifted (N : ℕ) (c : laurentExponents N → ℂ) :
    ∃ P : ℂ[X], P.natDegree ≤ 2*N ∧ ∀ z : Circle,
      P.eval (z : ℂ) = (z : ℂ)^N * ∑ k, c k * (z : ℂ)^(k : ℤ) := by
  classical
  have hk (k : laurentExponents N) : -(N : ℤ) ≤ k.val ∧ k.val ≤ N :=
    Finset.mem_Icc.mp k.property
  refine ⟨∑ k, C (c k) * X^((k.val + N).toNat), ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    rw [coeff_C_mul_X_pow]
    have h := (hk k).2
    have h' : (k.val + N).toNat ≤ 2*N := by omega
    split <;> simp_all <;> omega
  · intro z
    rw [eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [eval_mul, eval_C, eval_pow, eval_X]
    have h := (hk k).1
    have e : (((k.val + N).toNat : ℕ) : ℤ) = k.val + N := by omega
    rw [← zpow_natCast, e, zpow_add₀ z.coe_ne_zero, zpow_natCast]
    ring
lemma dc_eval (P : ℂ[X]) : DiffContOnCl ℂ (fun z => P.eval (z : ℂ)) (ball 0 1) :=
  ⟨P.differentiable.differentiableOn, P.differentiable.continuous.continuousOn⟩

lemma on_closure {f : ℂ → ℂ} (hf : ContinuousOn f (closure (ball 0 1)))
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = f 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, f z = f 0 := by
  intro z hz
  have he : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [← he] at hz
  let T : Set (closure (ball (0 : ℂ) 1)) := {w | f (w : ℂ) = f 0}
  have hT : IsClosed T := isClosed_eq (continuousOn_iff_continuous_restrict.mp hf) continuous_const
  have hc : IsClosed ((Subtype.val : closure (ball (0 : ℂ) 1) → ℂ) '' T) :=
    isClosed_closure.isClosedMap_subtype_val _ hT
  have hb : ball (0 : ℂ) 1 ⊆ (Subtype.val : closure (ball (0 : ℂ) 1) → ℂ) '' T :=
    fun w hw => ⟨⟨w, subset_closure hw⟩, h w hw, rfl⟩
  obtain ⟨w, hw, rfl⟩ := closure_minimal hb hc hz
  exact hw

lemma real_quotient (P Q : ℂ[X]) (k : ℕ)
    (hQ : ∀ w ∈ closedBall (0 : ℂ) 1, Q.eval (w : ℂ) ≠ 0)
    (h : ∀ z : Circle, ((z : ℂ)^k * P.eval (z : ℂ) / Q.eval (z : ℂ)).im = 0)
    (hn : ∃ z : Circle, (z : ℂ)^k * P.eval (z : ℂ) / Q.eval (z : ℂ) ≠ 0) :
    k = 0 ∧ ∀ z : Circle, (z : ℂ)^k * P.eval (z : ℂ) / Q.eval (z : ℂ) = P.eval 0 / Q.eval 0 := by
  let f : ℂ → ℂ := fun z => z^k * P.eval (z : ℂ) / Q.eval (z : ℂ)
  have he : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hc : ContinuousOn f (closure (ball 0 1)) :=
    ((continuous_id.pow k).mul P.differentiable.continuous).continuousOn.div
      Q.differentiable.continuous.continuousOn (fun w hw => hQ w (he ▸ hw))
  have hd : DiffContOnCl ℂ f (ball 0 1) :=
    ⟨((differentiable_id.pow k).mul P.differentiable).differentiableOn.div
      Q.differentiable.differentiableOn (fun w hw => hQ w (ball_subset_closedBall hw)), hc⟩
  have hb (z : Circle) : f z = f 0 :=
    on_closure hc (real_boundary f hd h) z (by simp [mem_closedBall, dist_zero_right, Circle.norm_coe])
  have hk : k = 0 := by
    by_contra hk
    obtain ⟨z, hz⟩ := hn
    exact hz ((hb z).trans (by simp [f, zero_pow hk]))
  exact ⟨hk, fun z => (hb z).trans (by simp [f, hk])⟩

lemma factors (N : ℕ) (p : Circle → ℂ) (P : ℂ[X]) (hP : P.natDegree ≤ N)
    (he : ∀ z : Circle, P.eval (z : ℂ) = (z : ℂ)^ (N / 2) * p z)
    (hp : ∀ z, 0 < (p z).re ∧ (p z).im = 0) :
    ∃ (s : Multiset ℂ) (b : ℝ), s.card ≤ N ∧ (∀ a ∈ s, ‖a‖ < 1) ∧
      0 < b ∧ ∀ z : Circle, p z = Complex.ofReal (‖(b : ℂ) * (prodPoly s).eval (z : ℂ)‖ ^ 2) := by
  classical
  have pne (z : Circle) : p z ≠ 0 := by
    intro hz
    have := (hp z).1
    rw [hz, Complex.zero_re] at this
    exact (lt_irrefl _ this)
  have hPn : P ≠ 0 := by
    intro hz
    have hh := he 1
    rw [hz, eval_zero] at hh
    exact (mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero 1)) (pne 1)) hh.symm
  let t := P.roots
  let s := t.filter (fun a => ‖a‖ < 1)
  let u := t.filter (fun a => ¬ ‖a‖ < 1)
  have hsu : s + u = t := Multiset.filter_add_not _ _
  have hnob (a : ℂ) (ha : a ∈ t) : ‖a‖ ≠ 1 := by
    intro hn
    let z : Circle := ⟨a, by simpa [Submonoid.unitSphere] using hn⟩
    have hz : P.eval (z : ℂ) = 0 := (mem_roots hPn).mp ha
    rw [he] at hz
    exact mul_ne_zero (pow_ne_zero _ z.coe_ne_zero) (pne z) hz
  have hu (a : ℂ) (ha : a ∈ u) : 1 < ‖a‖ := by
    have h := Multiset.mem_filter.mp ha
    exact lt_of_le_of_ne (le_of_not_gt h.2) (Ne.symm (hnob a h.1))
  have hu0 (a : ℂ) (ha : a ∈ u) : a ≠ 0 := by
    have := hu a ha
    intro h
    rw [h, norm_zero] at this
    linarith
  let A := prodPoly (s.map (starRingEnd ℂ))
  let B := prodPoly (u.map Inv.inv)
  let L := P.leadingCoeff * (u.map (fun a => -a)).prod
  have hL : L ≠ 0 := by
    apply mul_ne_zero (leadingCoeff_ne_zero.mpr hPn)
    apply Multiset.prod_ne_zero
    intro ha
    obtain ⟨v, hv, he⟩ := Multiset.mem_map.mp ha
    exact (neg_ne_zero.mpr (hu0 v hv)) he
  have ha (w : ℂ) (hw : ‖w‖ ≤ 1) : A.eval (w : ℂ) ≠ 0 := by
    apply prodPoly_ne_closed _ _ _ hw
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp ha
    simpa using (Multiset.mem_filter.mp hv).2
  have hb (w : ℂ) (hw : ‖w‖ ≤ 1) : B.eval (w : ℂ) ≠ 0 := by
    apply prodPoly_ne_closed _ _ _ hw
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp ha
    simpa [norm_inv] using (inv_lt_one_of_one_lt₀ (hu v hv))
  have hsplit := IsAlgClosed.splits P
  have hr (z : Circle) :
      (z : ℂ)^(N / 2) * p z =
        (z : ℂ)^s.card * ((L * B.eval (z : ℂ)) * (starRingEnd ℂ) (A.eval (z : ℂ))) := by
    rw [← he, hsplit.eq_prod_roots]
    change (C P.leadingCoeff * (t.map fun a => X - C a).prod).eval (z : ℂ) = _
    rw [eval_mul, eval_C, eval_multiset_prod, ← hsu, Multiset.map_add, Multiset.map_add,
      Multiset.prod_add]
    simp only [Multiset.map_map, Function.comp_apply, eval_sub, eval_X, eval_C]
    rw [inside_prod, outside_prod _ _ hu0]
    dsimp [A, B, L]
    ring
  have ha' (z : Circle) := ha z (le_of_eq (Circle.norm_coe z))
  have hb' (z : Circle) := hb z (le_of_eq (Circle.norm_coe z))
  have hsquare (z : Circle) :
      A.eval (z : ℂ) * (starRingEnd ℂ) (A.eval (z : ℂ)) = Complex.ofReal (‖A.eval (z : ℂ)‖^2) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hreal (z : Circle) : p z = Complex.ofReal (p z).re := by
    apply Complex.ext <;> simp [(hp z).2]
  have hfactor (z : Circle) : p z = L * Complex.ofReal (‖A.eval (z : ℂ)‖^2) := by
    by_cases hle : N / 2 ≤ s.card
    · let k := s.card - N / 2
      have hh (w : Circle) : (w : ℂ)^k * ((C L * B).eval (w : ℂ)) / A.eval (w : ℂ) =
          p w / Complex.ofReal (‖A.eval (w : ℂ)‖^2) := by
        have h := hr w
        have hk : s.card = N / 2 + k := by dsimp [k]; omega
        rw [hk, pow_add] at h
        have h := mul_left_cancel₀ (pow_ne_zero (N / 2) w.coe_ne_zero) (by
          simpa only [mul_assoc] using h)
        rw [eval_mul, eval_C, ← hsquare, h]
        have hn : (starRingEnd ℂ) (A.eval (w : ℂ)) ≠ 0 := by simpa using ha' w
        field_simp
      have h := real_quotient (C L * B) A k
        (fun w hw => ha w (by simpa [mem_closedBall, dist_zero_right] using hw))
        (fun w => by
          rw [hh, hreal w]
          change (Complex.ofReal (p w).re / Complex.ofReal (‖A.eval (w : ℂ)‖^2)).im = 0
          rw [← Complex.ofReal_div, Complex.ofReal_im])
        ⟨1, by rw [hh]; exact div_ne_zero (pne 1) (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha' 1)))⟩
      have hh' := h.2 z
      rw [hh, eval_mul, eval_C, show A.eval 0 = 1 from prodPoly_at_zero _, show B.eval 0 = 1 from prodPoly_at_zero _, mul_one, div_one] at hh'
      exact (div_eq_iff (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha' z)))).mp hh'
    · let k := N / 2 - s.card
      have hh (w : Circle) : (w : ℂ)^k * A.eval (w : ℂ) / ((C L * B).eval (w : ℂ)) =
          Complex.ofReal (‖A.eval (w : ℂ)‖^2) / p w := by
        have h := hr w
        have hk : N / 2 = s.card + k := by dsimp [k]; omega
        rw [hk, pow_add, mul_assoc] at h
        have h := mul_left_cancel₀ (pow_ne_zero s.card w.coe_ne_zero) h
        rw [eval_mul, eval_C, ← hsquare]
        apply (div_eq_div_iff (mul_ne_zero hL (hb' w)) (pne w)).mpr
        linear_combination A.eval (w : ℂ) * h
      have h := real_quotient A (C L * B) k
        (fun w hw => by
          rw [eval_mul, eval_C]
          exact mul_ne_zero hL (hb w (by simpa [mem_closedBall, dist_zero_right] using hw)))
        (fun w => by
          rw [hh, hreal w]
          change (Complex.ofReal (‖A.eval (w : ℂ)‖^2) / Complex.ofReal (p w).re).im = 0
          rw [← Complex.ofReal_div, Complex.ofReal_im])
        ⟨1, by rw [hh]; exact div_ne_zero (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha' 1))) (pne 1)⟩
      exact False.elim (hle (by have hk := h.1; dsimp [k] at hk; omega))
  have hpos : 0 < L.re := by
    have h := congrArg Complex.re (hfactor 1)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
    exact pos_of_mul_pos_left (h ▸ (hp 1).1) (sq_nonneg _)
  have hlim : L.im = 0 := by
    have h := congrArg Complex.im (hfactor 1)
    have hs : (‖A.eval ((1 : Circle) : ℂ)‖ ^ 2) ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.mpr (ha' 1))
    simp only [hp, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hs
  refine ⟨s.map (starRingEnd ℂ), Real.sqrt L.re, ?_, ?_, Real.sqrt_pos.2 hpos, ?_⟩
  · rw [Multiset.card_map]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (hsplit.natDegree_eq_card_roots.ge.trans hP)
  · intro a ha
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp ha
    simpa using (Multiset.mem_filter.mp hw).2
  · intro z
    rw [hfactor z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hpos.le, Complex.ofReal_mul]
    congr 1
    exact Complex.ext (by simp) (by simp [hlim])

noncomputable def poly (n : ℕ) (b : ℝ) (a : Fin n → ℂ) : ℂ[X] :=
  C (b : ℂ) * ∏ i, (1 - C (a i) * X)

lemma eval_poly (n : ℕ) (b : ℝ) (a : Fin n → ℂ) (z : ℂ) :
    (poly n b a).eval z = (b : ℂ) * ∏ i, (1 - a i * z) := by
  simp [poly, eval_prod]

lemma degree_poly (n : ℕ) (b : ℝ) (a : Fin n → ℂ) :
    (poly n b a).natDegree ≤ n := by
  have hp (m : ℕ) (v : Fin m → ℂ) :
      (∏ i, (1 - C (v i) * X)).natDegree ≤ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_succ]
      have h₁ : (1 - C (v 0) * X).natDegree ≤ 1 := by
        have h₀ : (1 : ℂ[X]).natDegree ≤ 1 := by simp
        have h₁ : (C (v 0) * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
        exact (natDegree_sub_le_of_le h₀ h₁).trans (max_self _).le
      exact natDegree_mul_le.trans (by
        have h₂ := ih (fun i => v i.succ)
        omega)
  exact natDegree_mul_le.trans (by simpa using hp n a)

lemma pad (n : ℕ) (s : Multiset ℂ) (hs : s.card ≤ n)
    (ha : ∀ a ∈ s, ‖a‖ ≤ 1) :
    ∃ a : Fin n → ℂ, (∀ i, ‖a i‖ ≤ 1) ∧ prodPoly s = ∏ i, (1 - C (a i) * X) := by
  induction n generalizing s with
  | zero =>
    have : s = 0 := Multiset.card_eq_zero.mp (by omega)
    subst s
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | succ n ih =>
    induction s using Multiset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | cons x s _ =>
      obtain ⟨v, hv, he⟩ := ih s (by simpa using hs)
        (fun a h => ha a (Multiset.mem_cons_of_mem h))
      refine ⟨Fin.cons x v, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ha x (Multiset.mem_cons_self _ _)
        · simpa using hv j
      · rw [prodPoly_cons, Fin.prod_univ_succ, he]
        simp

lemma continuous_coeff_poly {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (b : Y → ℝ) (a : Fin n → Y → ℂ) (hb : Continuous b)
    (ha : ∀ i, Continuous (a i)) (j : ℕ) :
    Continuous (fun y => (poly n (b y) (fun i => a i y)).coeff j) := by
  have h (m : ℕ) (v : Fin m → Y → ℂ) (hv : ∀ i, Continuous (v i)) (k : ℕ) :
      Continuous (fun y => (∏ i, (1 - C (v i y) * X)).coeff k) := by
    induction m generalizing k with
    | zero => simpa using continuous_const
    | succ m ih =>
      simp only [Fin.prod_univ_succ, coeff_mul]
      apply continuous_finset_sum
      intro l _
      apply Continuous.mul _ (ih _ (fun i => hv i.succ) _)
      simp only [coeff_sub, coeff_C_mul, coeff_X]
      exact continuous_const.sub ((hv 0).mul continuous_const)
  simp only [poly, coeff_C_mul]
  exact (Complex.continuous_ofReal.comp hb).mul (h n a ha j)

lemma factor_bound (B : ℝ) (hB : 0 ≤ B) (n : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (a : Fin n → ℂ) (p : Circle → ℂ)
    (h : ∀ z, p z = Complex.ofReal (‖(poly n b a).eval (z : ℂ)‖^2))
    (hle : ∀ z, (p z).re ≤ B^2) : b ≤ B := by
  have hs (z : Circle) : ‖(poly n b a).eval (z : ℂ)‖ ≤ B := by
    have hh := hle z
    rw [h z, Complex.ofReal_re] at hh
    nlinarith [norm_nonneg ((poly n b a).eval (z : ℂ))]
  have hh := max_disk _ (dc_eval (poly n b a)) B hs 0
    (subset_closure (by simp : (0 : ℂ) ∈ ball 0 1))
  simpa [eval_poly, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb] using hh

lemma radial_bound (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    r * ‖1 - u‖ ≤ ‖1 - (r : ℂ) * u‖ := by
  have hu' : u.re ≤ 1 := (Complex.re_le_norm _).trans hu
  have h := mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1 + r - 2*r*u.re by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hu')])
  have hs : (r * ‖1-u‖)^2 ≤ ‖1-(r : ℂ)*u‖^2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, sub_zero, zero_add]
    nlinarith
  nlinarith [mul_nonneg hr (norm_nonneg (1-u)), norm_nonneg (1-(r : ℂ)*u)]

lemma poly_ne (n : ℕ) (b : ℝ) (hb : b ≠ 0) (a : Fin n → ℂ) (w : ℂ)
    (h : ∀ i, ‖a i * w‖ < 1) : (poly n b a).eval w ≠ 0 := by
  rw [eval_poly]
  apply mul_ne_zero (by exact_mod_cast hb)
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro hh
  have hi := h i
  rw [← hh, norm_one] at hi
  exact lt_irrefl _ hi

lemma one_side (n : ℕ) (b c : ℝ) (hc : 0 < c) (a d : Fin n → ℂ)
    (hd : ∀ i, ‖d i‖ ≤ 1)
    (he : ∀ z : Circle, ‖(poly n b a).eval (z : ℂ)‖ = ‖(poly n c d).eval (z : ℂ)‖)
    (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖(poly n b a).eval w‖ ≤ ‖(poly n c d).eval w‖ := by
  let P := poly n b a
  let F : ℝ → ℂ → ℂ := fun r z => (poly n c (fun i => (r : ℂ) * d i)).eval z
  have hclosed : IsClosed {r : ℝ | r^n * ‖P.eval w‖ ≤ ‖F r w‖} := by
    apply isClosed_le ((continuous_id.pow n).mul continuous_const)
    simp only [F, eval_poly]
    exact (continuous_const.mul (continuous_finset_prod _ (fun i _ =>
      continuous_const.sub ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)))).norm
  have hsub : Ioo (0 : ℝ) 1 ⊆ {r : ℝ | r^n * ‖P.eval w‖ ≤ ‖F r w‖} := by
    intro r hr
    have hne (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : F r z ≠ 0 := by
      apply poly_ne _ _ hc.ne'
      intro i
      have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      calc
        r * ‖d i‖ * ‖z‖ ≤ r * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hd i) hr.1.le) hz'
            (norm_nonneg _) (mul_nonneg hr.1.le zero_le_one)
        _ < 1 := by simpa using hr.2
    have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
    let Q := poly n c (fun i => (r : ℂ) * d i)
    have hdiff : DiffContOnCl ℂ (fun z => P.eval z / F r z) (ball 0 1) :=
      ⟨P.differentiable.differentiableOn.div Q.differentiable.differentiableOn
          (fun z hz => hne z (ball_subset_closedBall hz)),
       P.differentiable.continuous.continuousOn.div Q.differentiable.continuous.continuousOn
          (fun z hz => hne z (hcl ▸ hz))⟩
    have hboundary (z : Circle) : ‖P.eval (z : ℂ) / F r z‖ ≤ 1 / r^n := by
      have hz : (z : ℂ) ∈ closedBall (0 : ℂ) 1 := by
        simp [mem_closedBall, dist_zero_right, Circle.norm_coe]
      have hprod :
          (∏ i : Fin n, r * ‖1 - d i * (z : ℂ)‖) ≤
            ∏ i : Fin n, ‖1 - ((r : ℂ) * d i) * (z : ℂ)‖ := by
        apply Finset.prod_le_prod (fun i _ => mul_nonneg hr.1.le (norm_nonneg _))
        intro i _
        rw [mul_assoc]
        apply radial_bound r hr.1.le hr.2.le
        simpa [norm_mul, Circle.norm_coe] using hd i
      rw [Finset.prod_mul_distrib] at hprod
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
      rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr (hne z hz)) (pow_pos hr.1 _), one_mul,
        he z]
      simp only [F, eval_poly, norm_mul, norm_prod]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left hprod (norm_nonneg (c : ℂ))
    have hh := max_disk _ hdiff _ hboundary w (hcl.symm ▸ hw)
    rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr (hne w hw)) (pow_pos hr.1 _), one_mul] at hh
    simpa [mul_comm] using hh
  have hh : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    simp
  have h := closure_minimal hsub hclosed hh
  change (1 : ℝ)^n * ‖P.eval w‖ ≤ ‖F 1 w‖ at h
  simpa [F] using h

lemma unique_poly (n : ℕ) (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (a d : Fin n → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hd : ∀ i, ‖d i‖ ≤ 1)
    (he : ∀ z : Circle, ‖(poly n b a).eval (z : ℂ)‖ = ‖(poly n c d).eval (z : ℂ)‖) :
    poly n b a = poly n c d := by
  let P := poly n b a
  let Q := poly n c d
  have hb0 : b = 0 → c = 0 := by
    intro h
    by_contra hn
    have hx := max_disk _ (dc_eval Q) 0 (fun z => by
      simpa [Q, eval_poly, h] using (he z).symm.le) 0
      (subset_closure (by simp : (0 : ℂ) ∈ ball 0 1))
    have h' : c ≤ 0 := by
      simpa [Q, eval_poly, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] using hx
    exact hn (le_antisymm h' hc)
  by_cases hb' : b = 0
  · simp [poly, hb', hb0 hb']
  have hc' : c ≠ 0 := by
    intro h
    have hx := max_disk _ (dc_eval P) 0 (fun z => by
      simpa [P, eval_poly, h] using (he z).le) 0
      (subset_closure (by simp : (0 : ℂ) ∈ ball 0 1))
    have h' : b ≤ 0 := by
      simpa [P, eval_poly, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb] using hx
    exact hb' (le_antisymm h' hb)
  have heq (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ‖P.eval w‖ = ‖Q.eval w‖ :=
    le_antisymm (one_side n b c (lt_of_le_of_ne hc hc'.symm) a d hd he w (ball_subset_closedBall hw))
      (one_side n c b (lt_of_le_of_ne hb (Ne.symm hb')) d a ha (fun z => (he z).symm) w (ball_subset_closedBall hw))
  have hne (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : Q.eval w ≠ 0 := by
    apply poly_ne _ _ hc'
    intro i
    have hh : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hd i) (norm_nonneg w)).trans_lt (by simpa using hh)
  let f : ℂ → ℂ := fun w => P.eval w / Q.eval w
  have hnorm (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ‖f w‖ = 1 := by
    simp [f, norm_div, heq w hw, norm_ne_zero_iff.mpr (hne w hw)]
  have h0 : (0 : ℂ) ∈ ball 0 1 := by simp
  have hbc : b = c := by
    simpa [P, Q, eval_poly, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb,
      abs_of_nonneg hc] using heq 0 h0
  have hf0 : f 0 = 1 := by simp [f, P, Q, eval_poly, hbc, show (c : ℂ) ≠ 0 by exact_mod_cast hc']
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : (ball (0 : ℂ) 1).Infinite := by
    let g : ℕ → ℂ := fun i => Complex.ofReal (((i : ℝ) + 2)⁻¹)
    have hg : Function.Injective g := by
      intro i j h
      have hh := add_right_cancel (inv_injective (Complex.ofReal_injective h))
      exact_mod_cast hh
    apply (Set.infinite_range_of_injective hg).mono
    rintro z ⟨i, rfl⟩
    have hi : 1 < (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [mem_ball, dist_zero_right]
    change ‖Complex.ofReal (((i : ℝ) + 2)⁻¹)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_lt_one_of_one_lt₀ hi
  apply hinf.mono
  intro w hw
  have hh := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
      (P.differentiable.differentiableOn.div Q.differentiable.differentiableOn hne)
      h0 (show IsMaxOn (norm ∘ f) (ball 0 1) 0 from fun z hz => by
        change ‖f z‖ ≤ ‖f 0‖
        rw [hnorm z hz, hnorm 0 h0]) hw
  change f w = f 0 at hh
  rw [hf0] at hh
  simpa using (div_eq_iff (hne w hw)).mp hh

abbrev Params (n : ℕ) (B : ℝ) :=
  Icc (0 : ℝ) B × (Fin n → closedBall (0 : ℂ) 1)

noncomputable def ppoly {n : ℕ} {B : ℝ} (v : Params n B) : ℂ[X] :=
  poly n v.1 (fun i => v.2 i)

noncomputable def imageFactor {n : ℕ} {B : ℝ} (v : Params n B) (z : Circle) : ℂ :=
  Complex.ofReal (‖(ppoly v).eval (z : ℂ)‖^2)

lemma cont_imageFactor (n : ℕ) (B : ℝ) : Continuous (@imageFactor n B) := by
  apply continuous_pi
  intro z
  apply Complex.continuous_ofReal.comp
  apply Continuous.pow _ 2
  simp only [ppoly, eval_poly]
  exact ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_finset_prod _ (fun i _ => continuous_const.sub
      ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).mul
        continuous_const)))).norm

lemma cont_ppoly (n : ℕ) (B : ℝ) (j : ℕ) :
    Continuous (fun v : Params n B => (ppoly v).coeff j) :=
  continuous_coeff_poly n _ _ (continuous_subtype_val.comp continuous_fst)
    (fun i => continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)) j

lemma unique_ppoly {n : ℕ} {B : ℝ} {a d : Params n B}
    (h : imageFactor a = imageFactor d) : ppoly a = ppoly d := by
  apply unique_poly _ _ _ a.1.property.1 d.1.property.1
  · intro i
    exact (dist_zero_right (↑(a.2 i) : ℂ)) ▸ (mem_closedBall.mp (a.2 i).property)
  · intro i
    exact (dist_zero_right (↑(d.2 i) : ℂ)) ▸ (mem_closedBall.mp (d.2 i).property)
  · intro z
    change ‖(ppoly a).eval (z : ℂ)‖ = ‖(ppoly d).eval (z : ℂ)‖
    have hh := congrArg (fun f : Circle → ℂ => (f z).re) h
    change (Complex.ofReal _).re = (Complex.ofReal _).re at hh
    simp only [Complex.ofReal_re] at hh
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).elim id (fun hh' => by
      linarith [norm_nonneg ((ppoly a).eval (z : ℂ)), norm_nonneg ((ppoly d).eval (z : ℂ))])

lemma exists_param (N : ℕ) (B : ℝ) (hB : 0 ≤ B) (p : Circle → ℂ) (P : ℂ[X])
    (hP : P.natDegree ≤ 2*N) (he : ∀ z : Circle, P.eval (z : ℂ) = (z : ℂ)^N * p z)
    (hp : ∀ z, 0 ≤ (p z).re ∧ (p z).im = 0)
    (hle : ∀ z, (p z).re + 1 ≤ B^2) :
    p ∈ range (@imageFactor (2*N) B) := by
  letI : CompactSpace (Icc (0 : ℝ) B) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc : IsClosed (range (@imageFactor (2*N) B)) :=
    (isCompact_range (cont_imageFactor _ _)).isClosed
  let f : ℝ → Circle → ℂ := fun r z => p z + (r : ℂ)
  have hf : Continuous f := continuous_pi fun _ => continuous_const.add Complex.continuous_ofReal
  have hsub : Ioo (0 : ℝ) 1 ⊆ f ⁻¹' range (@imageFactor (2*N) B) := by
    intro r hr
    let Q := P + C (r : ℂ) * X^N
    have hQ : Q.natDegree ≤ 2*N := by
      exact (natDegree_add_le_of_le hP
        (natDegree_mul_le.trans (by simp : (C (r : ℂ)).natDegree + (X^N : ℂ[X]).natDegree ≤ N))).trans
        (max_le le_rfl (by omega))
    have hqe (z : Circle) : Q.eval (z : ℂ) = (z : ℂ)^(2*N / 2) * f r z := by
      have hh : 2*N / 2 = N := by omega
      simp only [hh, Q, eval_add, eval_mul, eval_C, eval_pow, eval_X, he, f]
      ring
    obtain ⟨s, b, hs, ha, hb, hh⟩ := factors (2*N) (f r) Q hQ hqe (fun z => by
      simp only [f, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      exact ⟨add_pos_of_nonneg_of_pos (hp z).1 hr.1, (hp z).2⟩)
    obtain ⟨a, ha', h₁⟩ := pad (2*N) s hs (fun v hv => (ha v hv).le)
    have h₂ (z : Circle) :
        f r z = Complex.ofReal (‖(poly (2*N) b a).eval (z : ℂ)‖^2) := by
      simpa only [h₁, poly, eval_mul, eval_C] using hh z
    have hb' := factor_bound B hB _ b hb.le a (f r) h₂ (fun z => by
      simp only [f, Complex.add_re, Complex.ofReal_re]
      linarith [hle z, hr.2])
    refine ⟨(⟨b, hb.le, hb'⟩, fun i => ⟨a i, ?_⟩), funext (fun z => (h₂ z).symm)⟩
    simpa [mem_closedBall, dist_zero_right] using ha' i
  have hz : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    simp
  have hh := closure_minimal hsub (hc.preimage hf) hz
  change f 0 ∈ range (@imageFactor (2*N) B) at hh
  simpa [f] using hh

lemma eval_coeffs (M : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ M) (z : Circle) :
    P.eval (z : ℂ) =
      ∑ k : laurentExponents M, (if 0 ≤ k.val then P.coeff k.val.toNat else 0) *
        (z : ℂ) ^ (k : ℤ) := by
  classical
  calc
    _ = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (z : ℂ)^j := by
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
      simp [eval_finsetSum]
    _ = ∑ j ∈ Finset.range (M + 1), P.coeff j * (z : ℂ)^j := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hn
      rw [coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul]
    _ = _ := by
      symm
      simp only [ite_mul, zero_mul, ← Finset.sum_filter]
      apply Finset.sum_bij (fun k _ => k.val.toNat)
      · intro k hk
        have h₁ := (Finset.mem_filter.mp hk).2
        have h₂ := (Finset.mem_Icc.mp k.property).2
        simp only [Finset.mem_range]
        omega
      · intro i hi j hj h
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        exact Subtype.ext (by omega)
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        have hk : (j : ℤ) ∈ laurentExponents M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact ⟨⟨j, hk⟩, by simp, by simp⟩
      · intro k hk
        have hn := (Finset.mem_filter.mp hk).2
        rw [← zpow_natCast, Int.toNat_of_nonneg hn]

end Mo396787

open Mo396787 Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_396787.main := by
  classical
  intro X _ _ N c h
  let p : X → Circle → ℂ := fun x z => evalLaurent c x z
  have hc : Continuous (fun v : X × Circle => (p v.1 v.2).re) := by
    apply Complex.continuous_re.comp
    unfold p evalLaurent
    apply continuous_finset_sum
    intro k _
    apply ((c k).continuous.comp continuous_fst).mul
    exact (continuous_subtype_val.comp continuous_snd).zpow₀ (k : ℤ)
      (fun v => Or.inl (Circle.coe_ne_zero v.2))
  obtain ⟨K, hK⟩ := (isCompact_range hc).bddAbove
  let B := Real.sqrt (max K 0 + 1)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hb (x : X) (z : Circle) : (p x z).re + 1 ≤ B^2 := by
    have hk := hK (show (p x z).re ∈ range (fun v : X × Circle => (p v.1 v.2).re) from ⟨(x,z), rfl⟩)
    dsimp [B]
    rw [Real.sq_sqrt (by positivity)]
    linarith [le_max_left K 0]
  have hex (x : X) : ∃ v : Params (2*N) B, imageFactor v = p x := by
    obtain ⟨P, hd, he⟩ := shifted N (fun k => c k x)
    exact exists_param N B hB (p x) P hd he (h x) (hb x)
  choose v hv using hex
  have hp : Continuous p := by
    apply continuous_pi
    intro z
    unfold p evalLaurent
    exact continuous_finset_sum _ (fun k _ => (c k).continuous.mul continuous_const)
  letI : CompactSpace (Icc (0 : ℝ) B) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcoeff (j : ℕ) : Continuous (fun x => (ppoly (v x)).coeff j) := by
    rw [continuous_iff_isClosed]
    intro S hS
    let T := (fun w : Params (2*N) B => (ppoly w).coeff j) ⁻¹' S
    have hT : IsClosed T := hS.preimage (cont_ppoly _ _ _)
    have hC := (hT.isCompact.image (cont_imageFactor (2*N) B)).isClosed
    have he : (fun x => (ppoly (v x)).coeff j) ⁻¹' S = p ⁻¹' (imageFactor '' T) := by
      ext x
      constructor
      · intro hx
        exact ⟨v x, hx, hv x⟩
      · rintro ⟨w, hw, hw'⟩
        have hh := unique_ppoly (hw'.trans (hv x).symm)
        change (ppoly (v x)).coeff j ∈ S
        rw [← hh]
        exact hw
    rw [he]
    exact hC.preimage hp
  let d : laurentExponents (2*N) → C(X, ℂ) := fun k =>
    if 0 ≤ k.val then ⟨_, hcoeff k.val.toNat⟩ else 0
  refine ⟨2*N, d, fun x z => ?_⟩
  have he : evalLaurent d x z = (ppoly (v x)).eval (z : ℂ) := by
    rw [eval_coeffs (2*N) (ppoly (v x)) (degree_poly _ _ _) z]
    unfold evalLaurent
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : 0 ≤ k.val <;> simp [d, hk]
  rw [he]
  exact (congrFun (hv x) z).symm
