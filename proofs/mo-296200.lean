import OMAStatements.S_mo_296200
import Mathlib.Tactic

open Real Set Filter Topology
namespace ConeProfile

lemma mono {u v : ℝ → ℝ} {b : ℝ} (h : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Ioo 0 b, 0 ≤ v x) : MonotoneOn u (Icc 0 b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt).continuousOn
    (fun x _ => (h x).differentiableAt.differentiableWithinAt)
  rw [interior_Icc]
  intro x hx
  rw [(h x).deriv]
  exact hv x hx

lemma cut (d x : ℝ) (n : ℕ) (hn : 0 < n) :
    HasDerivAt (fun t => max (d - t) 0 ^ (n+1))
      (-((n:ℝ)+1) * max (d-x) 0 ^ n) x := by
  have l (h : x ≤ d) : HasDerivWithinAt (fun t => max (d-t) 0 ^ (n+1))
      (-((n:ℝ)+1) * max (d-x) 0 ^ n) (Iic d) x := by
    rw [max_eq_left (sub_nonneg.mpr h)]
    have H : HasDerivAt (fun t => (d-t)^(n+1)) (-((n:ℝ)+1) * (d-x)^n) x := by
      convert! ((hasDerivAt_id' x).const_sub d).pow (n+1) using 1
      simp
      ring
    exact H.hasDerivWithinAt.congr (fun t ht => by rw [max_eq_left (sub_nonneg.mpr ht)])
      (by rw [max_eq_left (sub_nonneg.mpr h)])
  have r (h : d ≤ x) : HasDerivWithinAt (fun t => max (d-t) 0 ^ (n+1))
      (-((n:ℝ)+1) * max (d-x) 0 ^ n) (Ici d) x := by
    rw [max_eq_right (sub_nonpos.mpr h), zero_pow hn.ne', mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr
      (fun t ht => by simp [max_eq_right (sub_nonpos.mpr (show d ≤ t from ht))])
      (by simp [max_eq_right (sub_nonpos.mpr h)])
  rcases lt_trichotomy x d with h|h|h
  · exact (l h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((l h.le).union (r h.ge)).hasDerivAt (by simp)
  · exact (r h.le).hasDerivAt (Ici_mem_nhds h)

lemma wc {f g : ℝ → ℝ} {x y : ℝ} (h : HasDerivAt f (g x) x) (k : HasDerivAt g y x) :
    HasDerivAt (fun t => g t * cosh t - f t * sinh t) ((y-f x)*cosh x) x := by
  convert! (k.mul (hasDerivAt_cosh x)).sub (h.mul (hasDerivAt_sinh x)) using 1
  ring

lemma positive {f g j : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (k : ∀ x, HasDerivAt g (j x) x) (h0 : f 0 = 0) (k0 : g 0 = 1)
    (hj : ∀ x, 0 < x → f x ≤ j x) (b : ℝ) (hb : 0 < b) : 0 < f b := by
  have m := mono (b := b) (fun x => wc (h x) (k x))
    (fun x hx => mul_nonneg (sub_nonneg.mpr (hj x hx.1)) (cosh_pos x).le)
  have D (x : ℝ) := (h x).fun_div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have s : StrictMonoOn (fun x => f x / cosh x) (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 b)
      (continuous_iff_continuousAt.mpr fun x => (D x).continuousAt).continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(D x).deriv]
    apply div_pos _ (pow_pos (cosh_pos x) _)
    have H := m (left_mem_Icc.mpr hb.le) (Ioo_subset_Icc_self hx) hx.1.le
    simp [k0] at H
    exact lt_of_lt_of_le zero_lt_one H
  have H := s (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
  simpa [h0, lt_div_iff₀ (cosh_pos b)] using H

lemma impossible (a b : ℝ) (ha : 1 < a) (hb : 0 < b)
    (f g j : ℝ → ℝ) (h : ∀ x, HasDerivAt f (g x) x)
    (k : ∀ x, HasDerivAt g (j x) x) (h0 : f 0 = 0) (k0 : g 0 = 1)
    (he : ∀ x, b ≤ x → f x = a * sinh x)
    (hj : ∀ x ∈ Ioo 0 b, f x ≤ j x) : False := by
  have gb : g b = a * cosh b := by
    apply UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici b) (h b).hasDerivWithinAt
    exact ((hasDerivAt_sinh b).const_mul a).hasDerivWithinAt.congr (fun x hx => he x hx) (he b le_rfl)
  let W := fun x => g x * sinh x - f x * cosh x
  have D (x : ℝ) : HasDerivAt W ((j x-f x)*sinh x) x := by
    convert! ((k x).mul (hasDerivAt_sinh x)).sub ((h x).mul (hasDerivAt_cosh x)) using 1
    ring
  have m := mono (b := b) D (fun x hx =>
    mul_nonneg (sub_nonneg.mpr (hj x hx)) (sinh_pos_iff.mpr hx.1).le)
  have z (x : ℝ) (hx : x ∈ Ioo 0 b) : W x = 0 := by
    have L := m (left_mem_Icc.mpr hb.le) (Ioo_subset_Icc_self hx) hx.1.le
    have R := m (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hb.le) hx.2.le
    have A : W 0 = 0 := by simp [W,h0]
    have B : W b = 0 := by unfold W; rw [gb, he b le_rfl]; ring
    exact le_antisymm (R.trans_eq B) (A.symm.trans_le L)
  have eq (x : ℝ) (hx : x ∈ Ioo 0 b) : j x - f x = 0 := by
    have E : W =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy => z y hy
    exact (mul_eq_zero.mp ((D x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq E))).resolve_right
      (sinh_pos_iff.mpr hx.1).ne'
  have M := mono (b := b) (fun x => (wc (h x) (k x)).neg)
    (fun x hx => by simp [eq x hx])
  have H := M (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb.le
  simp [gb, he b le_rfl, k0] at H
  nlinarith [congrArg (fun t => a*t) (cosh_sq_sub_sinh_sq b)]

lemma shift (a d : ℝ) (ha : 1 < a) (hd : 0 < d) (hu : d ≤ 1) :
    ∃ c ∈ Ioo 0 d, a * cosh c - 3 * a * sinh c / d = 1 := by
  let F := fun x => a * cosh x - 3 * a * sinh x / d
  have A : 1 < F 0 := by simpa [F] using ha
  have B : F d < 1 := by
    have H : cosh d ≤ 1 + sinh d := by
      have E : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [cosh_sub_sinh d]
    have S := self_le_sinh_iff.mpr hd.le
    have J : cosh d * d < 3 * sinh d := by
      nlinarith [mul_le_mul_of_nonneg_right H hd.le,
        mul_le_mul_of_nonneg_left hu (hd.le.trans S)]
    unfold F
    rw [sub_lt_iff_lt_add', ← sub_lt_iff_lt_add, lt_div_iff₀ hd]
    nlinarith [mul_lt_mul_of_pos_left J (show 0 < a by linarith)]
  have C : Continuous F := by unfold F; fun_prop
  obtain ⟨c,hc,e⟩ := intermediate_value_Icc' hd.le C.continuousOn
    (show (1:ℝ) ∈ Icc (F d) (F 0) from ⟨B.le,A.le⟩)
  exact ⟨c, ⟨hc.1.lt_of_ne (by rintro rfl; linarith),
    hc.2.lt_of_ne (by rintro rfl; linarith)⟩, e⟩

end ConeProfile
open ConeProfile

theorem OMA.solution : type_of% @OMA.S_mo_296200.main := by
  refine ⟨?_, impossible⟩
  intro a d ha hd hu
  obtain ⟨c,hc,E⟩ := shift a d ha hd hu
  let K := a * sinh c / d^3
  have Kp : 0 < K := div_pos (mul_pos (by linarith) (sinh_pos_iff.mpr hc.1)) (by positivity)
  let f := fun x => a * sinh (x-c) + K * max (d-x) 0 ^ 3
  let g := fun x => a * cosh (x-c) - 3 * K * max (d-x) 0 ^ 2
  let j := fun x => a * sinh (x-c) + 6 * K * max (d-x) 0
  have D (x : ℝ) : HasDerivAt f (g x) x := by
    unfold f g
    convert! ((((hasDerivAt_id' x).sub_const c).sinh).const_mul a).add
      ((cut d x 2 (by decide)).const_mul K) using 1
    norm_num
    ring
  have G (x : ℝ) : HasDerivAt g (j x) x := by
    unfold g j
    convert! ((((hasDerivAt_id' x).sub_const c).cosh).const_mul a).sub
      ((cut d x 1 (by decide)).const_mul (3*K)) using 1
    norm_num
    ring
  have F : f 0 = 0 := by
    simp [f, K, max_eq_left hd.le, hd.ne']
  have L : g 0 = 1 := by
    simp only [g, zero_sub, cosh_neg, sub_zero, max_eq_left hd.le]
    unfold K
    convert E using 1
    field_simp
    <;> ring
  have J (x : ℝ) (hx : 0 < x) : f x ≤ j x := by
    have H : max (d-x) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have P : 0 ≤ max (d-x) 0 := le_max_right _ _
    have T : max (d-x) 0 ^ 3 ≤ 6 * max (d-x) 0 := by
      have U := pow_le_pow_left₀ P H 2
      nlinarith [mul_le_mul_of_nonneg_right U P]
    unfold f j
    exact add_le_add_right (by nlinarith [mul_le_mul_of_nonneg_left T Kp.le]) _
  refine ⟨c, f, g, j, hc.1, hc.2, D, G, ?_, F, L, ?_, ?_⟩
  · unfold j
    fun_prop
  · intro x hx
    simp [f, max_eq_right (sub_nonpos.mpr hx)]
  · intro x hx
    have p := positive D G F L J x hx
    exact ⟨p, (div_le_iff₀ p).mpr (by linarith [J x hx])⟩
