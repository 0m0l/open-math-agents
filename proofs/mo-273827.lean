import OMAStatements.S_mo_273827
import Mathlib

namespace OMA_H_S
open OMA.S_mo_273827 Real

lemma den_pos (t a : ℝ) (ha : a^2 ≤ 1) : 0 < cosh t + sinh t * a := by
  have h1 : |sinh t| < cosh t := by
    rw [abs_lt]
    constructor
    · have := sinh_lt_cosh (-t); rw [sinh_neg, cosh_neg] at this; linarith
    · exact sinh_lt_cosh t
  have h2 : |a| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have h3 : |sinh t * a| ≤ |sinh t| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
  have := (abs_le.1 h3).1
  linarith

noncomputable def S (u : Fin 2 → ℝ) : ℝ := log ((1 + u 0) / (1 - u 0)) / 2

noncomputable def P (b : Bool) (s : ℝ) : Fin 2 → ℝ := ![sinh s / cosh s, (if b then 1 else -1) / cosh s]

lemma P_mem (b : Bool) (s : ℝ) : P b s ∈ idealSphere 2 ∧ P b s 1 ≠ 0 := by
  have hc := (cosh_pos s).ne'
  constructor
  · show ∑ i, P b s i ^ 2 = 1
    have : ((if b then (1:ℝ) else -1))^2 = 1 := by cases b <;> simp
    simp only [Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, this]
    field_simp
    have := cosh_sq_sub_sinh_sq s
    linarith
  · cases b <;> simp [P, hc]

lemma ratio (s : ℝ) : (1 + sinh s / cosh s) / (1 - sinh s / cosh s) = exp s * exp s := by
  have hc := (cosh_pos s).ne'
  have h : cosh s - sinh s = (exp s)⁻¹ := by rw [cosh_sub_sinh, exp_neg]
  rw [one_add_div hc, one_sub_div hc, div_div_div_cancel_right₀ hc, cosh_add_sinh, h, div_inv_eq_mul]

lemma S_P (b : Bool) (s : ℝ) : S (P b s) = s := by
  unfold S
  have : P b s 0 = sinh s / cosh s := rfl
  rw [this, ratio, log_mul (exp_pos _).ne' (exp_pos _).ne', log_exp]; ring

lemma sq_lt (u : Fin 2 → ℝ) (h : u ∈ idealSphere 2) (h1 : u 1 ≠ 0) : u 0 ^ 2 < 1 := by
  have h' : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have : ∑ i, u i ^ 2 = 1 := h
    simpa [Fin.sum_univ_two] using this
  have : 0 < u 1 ^ 2 := by positivity
  linarith

lemma bounds (u : Fin 2 → ℝ) (h : u 0 ^ 2 < 1) : 0 < 1 + u 0 ∧ 0 < 1 - u 0 := by
  have := abs_lt.1 (show |u 0| < 1 from (sq_lt_one_iff_abs_lt_one _).1 h)
  constructor <;> linarith [this.1, this.2]

lemma eq_P (u : Fin 2 → ℝ) (h : u ∈ idealSphere 2) (h1 : u 1 ≠ 0) :
    u = P (decide (0 < u 1)) (S u) := by
  have h0 := sq_lt u h h1
  obtain ⟨a, b⟩ := bounds u h0
  have he : (1 + u 0) / (1 - u 0) = exp (S u) * exp (S u) := by
    rw [← exp_add]
    unfold S
    rw [add_halves, exp_log (div_pos a b)]
  rw [← ratio] at he
  set s := S u
  have hc := (cosh_pos s).ne'
  have ht : (sinh s / cosh s)^2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    have := cosh_sq_sub_sinh_sq s
    linarith
  have ht' := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 ht)
  have e0 : u 0 = sinh s / cosh s := by
    have : 0 < 1 - sinh s / cosh s := by linarith [ht'.2]
    rw [div_eq_div_iff b.ne' this.ne'] at he
    linarith
  have h' : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have : ∑ i, u i ^ 2 = 1 := h
    simpa [Fin.sum_univ_two] using this
  have e1 : u 1 ^ 2 = (1 / cosh s)^2 := by
    have : u 1 ^ 2 = 1 - u 0 ^ 2 := by linarith
    rw [this, e0]
    field_simp
    have := cosh_sq_sub_sinh_sq s
    linarith
  have hp : 0 < 1 / cosh s := by have := cosh_pos s; positivity
  funext i
  fin_cases i
  · simpa [P] using e0
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with h2 | h2
    · have : 0 < u 1 := by rw [h2]; exact hp
      simp [P, this]
      simpa using h2
    · have : ¬ 0 < u 1 := by rw [h2]; linarith
      simp [P, this]
      rw [h2]; ring

lemma act (t : ℝ) (u : Fin 2 → ℝ) (h : u ∈ idealSphere 2) (h1 : u 1 ≠ 0) :
    boostDisk t u ∈ idealSphere 2 ∧ boostDisk t u 1 ≠ 0 ∧ S (boostDisk t u) = S u + t ∧
      (0 < boostDisk t u 1 ↔ 0 < u 1) := by
  have h0 := sq_lt u h h1
  have hD := den_pos t (u 0) h0.le
  have h' : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have : ∑ i, u i ^ 2 = 1 := h
    simpa [Fin.sum_univ_two] using this
  have e1 : boostDisk t u 1 = u 1 / (cosh t + sinh t * u 0) := rfl
  have e0 : boostDisk t u 0 = (sinh t + cosh t * u 0) / (cosh t + sinh t * u 0) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ∑ i, boostDisk t u i ^ 2 = 1
    rw [Fin.sum_univ_two, e0, e1, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ hD.ne')]
    linear_combination h' + (u 0 ^ 2 - 1) * cosh_sq_sub_sinh_sq t
  · rw [e1]; exact div_ne_zero h1 hD.ne'
  · obtain ⟨a, b⟩ := bounds u h0
    have p : 1 + boostDisk t u 0 = exp t * (1 + u 0) / (cosh t + sinh t * u 0) := by
      rw [e0, one_add_div hD.ne', ← cosh_add_sinh]; ring
    have m : 1 - boostDisk t u 0 = (exp t)⁻¹ * (1 - u 0) / (cosh t + sinh t * u 0) := by
      rw [e0, one_sub_div hD.ne', ← exp_neg, ← cosh_sub_sinh]; ring
    have q : (1 + boostDisk t u 0) / (1 - boostDisk t u 0) = (exp t * exp t) * ((1 + u 0) / (1 - u 0)) := by
      rw [p, m, div_div_div_cancel_right₀ hD.ne']
      field_simp
    unfold S
    rw [q, log_mul (by positivity) (div_pos a b).ne', log_mul (exp_pos _).ne' (exp_pos _).ne', log_exp]
    ring
  · rw [e1]; exact div_pos_iff_of_pos_right hD

lemma lim_iff (u : idealSphere 2) : u.1 ∉ limitPts ↔ u.1 1 ≠ 0 := by
  have h' : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
    have : ∑ i, u.1 i ^ 2 = 1 := u.2
    simpa [Fin.sum_univ_two] using this
  constructor
  · intro h h1
    apply h
    rw [h1] at h'
    have : u.1 0 ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.1 this with a | a
    · left; funext i; fin_cases i <;> simp [a, h1]
    · right; show u.1 = ![-1, 0]; funext i; fin_cases i <;> simp [a, h1]
  · intro h h1
    rcases h1 with a | a
    · apply h; rw [a]; rfl
    · have a' : u.1 = ![-1, 0] := a
      apply h; rw [a']; rfl

def mkO (u : Fin 2 → ℝ) (h : u ∈ idealSphere 2) (h1 : u 1 ≠ 0) : ordSet :=
  ⟨⟨u, h⟩, (lim_iff ⟨u, h⟩).2 h1⟩

lemma ne1 (u : ordSet) : u.1.1 1 ≠ 0 := (lim_iff u.1).1 u.2

noncomputable def f0 (u : ordSet) : Bool × AddCircle (1:ℝ) :=
  (decide (0 < u.1.1 1), (S u.1.1 : AddCircle (1:ℝ)))

lemma f0_cont : Continuous f0 := by
  have hv : Continuous (fun u : ordSet => u.1.1) :=
    continuous_subtype_val.comp (continuous_subtype_val (p := fun u : idealSphere 2 => u.1 ∉ limitPts))
  have c0 : Continuous (fun u : ordSet => u.1.1 0) := (continuous_apply 0).comp hv
  have c1 : Continuous (fun u : ordSet => u.1.1 1) := (continuous_apply 1).comp hv
  apply Continuous.prodMk
  · rw [continuous_bool_rng true]
    have e : (fun u : ordSet => decide (0 < u.1.1 1)) ⁻¹' {true} = {u : ordSet | 0 < u.1.1 1} := by
      ext u; simp
    rw [e]
    refine ⟨?_, isOpen_lt continuous_const c1⟩
    have e2 : {u : ordSet | 0 < u.1.1 1} = {u : ordSet | 0 ≤ u.1.1 1} := by
      ext u
      exact ⟨fun h => le_of_lt (α := ℝ) h, fun h => lt_of_le_of_ne h (ne1 u).symm⟩
    rw [e2]
    exact isClosed_le continuous_const c1
  · refine (AddCircle.continuous_mk' 1).comp ?_
    have hb : ∀ u : ordSet, 0 < 1 + u.1.1 0 ∧ 0 < 1 - u.1.1 0 :=
      fun u => bounds _ (sq_lt _ u.1.2 (ne1 u))
    unfold S
    refine Continuous.div_const ?_ _
    refine Continuous.log ?_ (fun u => (div_pos (hb u).1 (hb u).2).ne')
    exact (continuous_const.add c0).div (continuous_const.sub c0) (fun u => (hb u).2.ne')

lemma resp (u v : ordSet) (h : ordSetoid.r u v) : f0 u = f0 v := by
  obtain ⟨k, hk⟩ := h
  have a := act k u.1.1 u.1.2 (ne1 u)
  rw [← hk] at a
  refine Prod.ext ?_ ?_
  · exact decide_eq_decide.2 a.2.2.2.symm
  · show (S u.1.1 : AddCircle (1:ℝ)) = (S v.1.1 : AddCircle (1:ℝ))
    rw [a.2.2.1, AddCircle.coe_add]
    have : ((k:ℝ) : AddCircle (1:ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).2 ⟨k, by simp⟩
    rw [this, add_zero]

noncomputable def f : cylBoundary → Bool × AddCircle (1:ℝ) := Quotient.lift f0 resp

noncomputable def g (p : Bool × ℝ) : cylBoundary :=
  Quotient.mk ordSetoid (mkO (P p.1 p.2) (P_mem _ _).1 (P_mem _ _).2)

lemma g_cont : Continuous g := by
  refine continuous_quotient_mk'.comp ?_
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine continuous_prod_of_discrete_left.2 (fun b => ?_)
  refine continuous_pi (fun i => ?_)
  fin_cases i
  · exact continuous_sinh.div continuous_cosh (fun s => (cosh_pos s).ne')
  · show Continuous (fun s : ℝ => (if b then (1:ℝ) else -1) / cosh s)
    exact Continuous.div continuous_const continuous_cosh (fun s => (cosh_pos s).ne')

lemma homeo : Nonempty (cylBoundary ≃ₜ Bool × AddCircle (1:ℝ)) := by
  have hc : Continuous f := Continuous.quotient_lift f0_cont resp
  have inj : Function.Injective f := by
    intro x y
    induction x using Quotient.inductionOn with | h u => ?_
    induction y using Quotient.inductionOn with | h v => ?_
    intro h
    have h1 : decide (0 < u.1.1 1) = decide (0 < v.1.1 1) := congrArg Prod.fst h
    have h2 : (S u.1.1 : AddCircle (1:ℝ)) = (S v.1.1 : AddCircle (1:ℝ)) := congrArg Prod.snd h
    have h3 : ((S v.1.1 - S u.1.1 : ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [AddCircle.coe_sub, h2, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h3
    have hk' : S v.1.1 = S u.1.1 + k := by
      rw [zsmul_eq_mul, mul_one] at hk; linarith
    apply Quotient.sound
    refine ⟨k, ?_⟩
    have a := act k u.1.1 u.1.2 (ne1 u)
    rw [eq_P _ v.1.2 (ne1 v), eq_P _ a.1 a.2.1, a.2.2.1, hk', decide_eq_decide.2 a.2.2.2, h1]
  have fg : ∀ b s, f (g (b, s)) = (b, (s : AddCircle (1:ℝ))) := by
    intro b s
    refine Prod.ext ?_ ?_
    · show decide (0 < P b s 1) = b
      have := cosh_pos s
      cases b
      · simp [P, div_nonpos_iff, this.le]
      · simp [P, this]
    · show (S (P b s) : AddCircle (1:ℝ)) = s
      rw [S_P]
  have surj : Function.Surjective f := by
    rintro ⟨b, θ⟩
    induction θ using QuotientAddGroup.induction_on with | H s => ?_
    exact ⟨g (b, s), fg b s⟩
  have : CompactSpace cylBoundary := by
    constructor
    have e : g '' (Set.univ ×ˢ Set.Icc (0:ℝ) 1) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨⟨b, θ⟩, h⟩ : ∃ p, f x = p := ⟨_, rfl⟩
      induction θ using QuotientAddGroup.induction_on with | H s => ?_
      refine ⟨(b, Int.fract s), ⟨trivial, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, inj ?_⟩
      rw [fg, h]
      refine Prod.ext rfl ?_
      show ((Int.fract s : ℝ) : AddCircle (1:ℝ)) = (s : AddCircle (1:ℝ))
      rw [Int.fract, AddCircle.coe_sub]
      have : ((⌊s⌋:ℝ) : AddCircle (1:ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff 1).2 ⟨⌊s⌋, by simp⟩
      rw [this, sub_zero]
    rw [← e]
    exact (isCompact_univ.prod isCompact_Icc).image g_cont
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj, surj⟩) hc⟩

end OMA_H_S

open OMA.S_mo_273827 Real Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_273827.main := by
  have conn : ConnectedSpace (idealSphere 2) := by
    let c : ℝ → idealSphere 2 := fun t => ⟨![cos t, sin t], by
      show ∑ i, (![cos t, sin t] : Fin 2 → ℝ) i ^ 2 = 1
      simp [Fin.sum_univ_two]⟩
    have hc : Continuous c := by
      refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
      fin_cases i
      · exact continuous_cos
      · exact continuous_sin
    have hs : Function.Surjective c := by
      intro u
      have h' : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
        have : ∑ i, u.1 i ^ 2 = 1 := u.2
        simpa [Fin.sum_univ_two] using this
      let z : ℂ := ⟨u.1 0, u.1 1⟩
      have hz : ‖z‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        show Real.sqrt (u.1 0 * u.1 0 + u.1 1 * u.1 1) = 1
        rw [← sq, ← sq, h', Real.sqrt_one]
      have hz0 : z ≠ 0 := by
        intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
      refine ⟨Complex.arg z, Subtype.ext ?_⟩
      funext i
      fin_cases i
      · show cos z.arg = u.1 0
        rw [Complex.cos_arg hz0, hz, div_one]
      · show sin z.arg = u.1 1
        rw [Complex.sin_arg, hz, div_one]
    exact hs.connectedSpace hc
  have nconn : ¬ ConnectedSpace cylBoundary := by
    intro h
    obtain ⟨e⟩ := OMA_H_S.homeo
    have : ConnectedSpace Bool :=
      (Prod.fst_surjective.comp e.surjective).connectedSpace (continuous_fst.comp e.continuous)
    have := PreconnectedSpace.trivial_of_discrete (X := Bool)
    exact Bool.false_ne_true (Subsingleton.elim _ _)
  refine ⟨?_, ?_, ?_, ?_, OMA_H_S.lim_iff, OMA_H_S.homeo, conn, nconn, ?_, ?_⟩
  · intro n _
    have key : ∀ x : Mink n, 0 < x.1 → ∑ i, proj n x i ^ 2 = (∑ i, x.2 i * x.2 i) / (x.1 * x.1) := by
      intro x _
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by simp only [proj]; ring)
    have p1 : ∀ u : Fin n → ℝ, proj n (1, u) = u := fun u => by funext i; simp [proj]
    have sq1 : ∀ u : Fin n → ℝ, ∑ i, u i * u i = ∑ i, u i ^ 2 :=
      fun u => Finset.sum_congr rfl (fun i _ => (sq _).symm)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨h, hx⟩
      show ∑ i, proj n x i ^ 2 < 1
      rw [key x hx, div_lt_one (mul_pos hx hx)]
      unfold minkForm at h; linarith
    · intro u hu
      refine ⟨(1, u), ⟨?_, one_pos⟩, p1 u⟩
      have : ∑ i, u i ^ 2 < 1 := hu
      unfold minkForm; simp only [sq1]; linarith
    · rintro x ⟨h, hx⟩
      show ∑ i, proj n x i ^ 2 = 1
      rw [key x hx, div_eq_one_iff_eq (mul_pos hx hx).ne']
      unfold minkForm at h; linarith
    · intro u hu
      refine ⟨(1, u), ⟨?_, one_pos⟩, p1 u⟩
      have : ∑ i, u i ^ 2 = 1 := hu
      unfold minkForm; simp only [sq1]; linarith
    · intro x y hx hy
      constructor
      · intro h
        refine ⟨y.1 / x.1, div_pos hy hx, Prod.ext ?_ ?_⟩
        · show y.1 = y.1 / x.1 * x.1
          field_simp
        · funext i
          have := congrFun h i
          simp only [proj] at this
          show y.2 i = y.1 / x.1 * x.2 i
          rw [div_eq_div_iff hx.ne' hy.ne'] at this
          field_simp
          linarith
      · rintro ⟨c, hc, rfl⟩
        funext i
        simp only [proj, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_mul_left _ _ hc.ne']
  · intro s t x y
    have form : ∀ x y : Mink 2, minkForm 2 (boost t x) (boost t y) = minkForm 2 x y := by
      intro x y
      simp only [minkForm, boost, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (x.2 0 * y.2 0 - x.1 * y.1) * cosh_sq_sub_sinh_sq t
    have pos : ∀ x : Mink 2, minkForm 2 x x ≤ 0 → 0 < x.1 → 0 < (boost t x).1 := by
      intro x h hx
      have h1 : (x.2 0 / x.1)^2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity)]
        simp only [minkForm, Fin.sum_univ_two] at h
        nlinarith [mul_self_nonneg (x.2 1)]
      have := mul_pos hx (OMA_H_S.den_pos t _ h1)
      have e : x.1 * (cosh t + sinh t * (x.2 0 / x.1)) = (boost t x).1 := by
        simp only [boost]; field_simp
      rwa [e] at this
    refine ⟨?_, ?_, form x y, ?_, ?_, ?_⟩
    · refine Prod.ext (by simp [boost]) ?_
      funext i; fin_cases i <;> simp [boost]
    · refine Prod.ext ?_ ?_
      · simp only [boost, Matrix.cons_val_zero, cosh_add, sinh_add]; ring
      · funext i; fin_cases i
        · simp [boost, cosh_add, sinh_add]; ring
        · simp [boost]
    · rintro ⟨h, hx⟩
      exact ⟨by rw [form]; exact h, pos x h.le hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨by rw [form]; exact h, pos x h.le hx⟩
    · intro hx
      have hx' := hx.ne'
      funext i; fin_cases i
      · show (sinh t + cosh t * (x.2 0 / x.1)) / (cosh t + sinh t * (x.2 0 / x.1)) =
          (sinh t * x.1 + cosh t * x.2 0) / (cosh t * x.1 + sinh t * x.2 0)
        rw [← mul_div_mul_left (sinh t + cosh t * (x.2 0 / x.1)) _ hx']
        congr 1 <;> field_simp
      · show (x.2 1 / x.1) / (cosh t + sinh t * (x.2 0 / x.1)) =
          x.2 1 / (cosh t * x.1 + sinh t * x.2 0)
        rw [div_div]
        congr 1; field_simp
  · intro k u hu h
    have hu' : u 0 ^ 2 + u 1 ^ 2 < 1 := by
      have : ∑ i, u i ^ 2 < 1 := hu
      simpa [Fin.sum_univ_two] using this
    have h0 : u 0 ^ 2 < 1 := by nlinarith [sq_nonneg (u 1)]
    have hD := OMA_H_S.den_pos k (u 0) h0.le
    have e : (sinh k + cosh k * u 0) / (cosh k + sinh k * u 0) = u 0 := congrFun h 0
    rw [div_eq_iff hD.ne'] at e
    have e2 : sinh k * (1 - u 0 ^ 2) = 0 := by linear_combination e
    have : sinh (k:ℝ) = 0 := (mul_eq_zero.1 e2).resolve_right (by intro; linarith)
    have := sinh_eq_zero.1 this
    exact_mod_cast this
  · have orb : ∀ t : ℝ, boostDisk t 0 = ![sinh t / cosh t, 0] := by
      intro t
      funext i; fin_cases i <;> simp [boostDisk]
    apply Set.Subset.antisymm
    · rintro u ⟨h1, h2⟩
      have : u 1 = 0 := by
        have hcl : IsClosed {v : Fin 2 → ℝ | v 1 = 0} := isClosed_eq (continuous_apply 1) continuous_const
        refine closure_minimal ?_ hcl h1
        rintro v ⟨k, rfl⟩
        show boostDisk k 0 1 = 0
        rw [orb]; rfl
      by_contra hn
      exact (OMA_H_S.lim_iff ⟨u, h2⟩).1 hn this
    · have tl : Tendsto (fun n : ℕ => exp (-(n:ℝ)) * exp (-(n:ℝ))) atTop (𝓝 0) := by
        have := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
        simpa using this.mul this
      have th : Tendsto (fun n : ℕ => sinh n / cosh n) atTop (𝓝 1) := by
        have e : ∀ n : ℕ, sinh n / cosh n =
            (1 - exp (-(n:ℝ)) * exp (-(n:ℝ))) / (1 + exp (-(n:ℝ)) * exp (-(n:ℝ))) := by
          intro n
          have he : exp (n:ℝ) ≠ 0 := (exp_pos _).ne'
          have : exp (n:ℝ) * exp (n:ℝ) + 1 ≠ 0 := by positivity
          rw [sinh_eq, cosh_eq, exp_neg]
          field_simp
        simp only [e]
        have := (tendsto_const_nhds (x := (1:ℝ))).sub tl |>.div ((tendsto_const_nhds (x := (1:ℝ))).add tl) (by norm_num)
        simpa [Pi.div_def] using this
      have mem : ∀ (a : ℝ) (k : ℕ → ℤ), Tendsto (fun n => sinh (k n) / cosh (k n)) atTop (𝓝 a) →
          ![a, 0] ∈ closure {u : Fin 2 → ℝ | ∃ k : ℤ, u = boostDisk (k : ℝ) 0} := by
        intro a k hk
        refine mem_closure_of_tendsto (f := fun n => boostDisk (k n : ℝ) 0) (b := atTop) ?_
          (Eventually.of_forall (fun n => ⟨k n, rfl⟩))
        simp only [orb]
        refine tendsto_pi_nhds.2 (fun i => ?_)
        fin_cases i
        · exact hk
        · exact tendsto_const_nhds
      have sph : ∀ a : ℝ, a^2 = 1 → ![a, 0] ∈ idealSphere 2 := by
        intro a ha
        show ∑ i, (![a, 0] : Fin 2 → ℝ) i ^ 2 = 1
        simp [Fin.sum_univ_two, ha]
      intro u hu
      rcases hu with h | h
      · rw [h]
        refine ⟨mem 1 (fun n => n) ?_, sph 1 (by norm_num)⟩
        simpa using th
      · have h' : u = ![-1, 0] := h
        rw [h']
        refine ⟨mem (-1) (fun n => -n) ?_, sph (-1) (by norm_num)⟩
        simpa [neg_div] using th.neg
  · rintro ⟨e⟩
    exact nconn (e.symm.surjective.connectedSpace e.symm.continuous)
  · intro n
    exact ⟨{ toFun := Quotient.lift id (fun _ _ h => h)
             invFun := Quotient.mk _
             left_inv := fun x => Quotient.inductionOn x (fun _ => rfl)
             right_inv := fun _ => rfl
             continuous_toFun := continuous_id.quotient_lift _
             continuous_invFun := continuous_quotient_mk' }⟩
