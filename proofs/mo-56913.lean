import OMAStatements.S_mo_56913
import Mathlib

namespace OMA.P_mo_56913

open OMA.S_mo_56913

/-- the two-sphere of the statement -/
abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- the four-sphere of the statement -/
abbrev S4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

lemma sph3 (x : S2) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm] at h
  have h2 := EuclideanSpace.real_norm_sq_eq x.1
  rw [h, Fin.sum_univ_three, one_pow] at h2
  exact h2.symm

lemma sph5 (x : S4) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 + x.1 4 ^ 2 = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm] at h
  have h2 := EuclideanSpace.real_norm_sq_eq x.1
  rw [h, Fin.sum_univ_five, one_pow] at h2
  exact h2.symm

lemma mk3 (u v w : ℝ) (h : u ^ 2 + v ^ 2 + w ^ 2 = 1) :
    ∃ x : S2, x.1 0 = u ∧ x.1 1 = v ∧ x.1 2 = w := by
  have h1 := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 ![u, v, w] : EuclideanSpace ℝ (Fin 3))
  rw [Fin.sum_univ_three] at h1
  have h2 : ‖(WithLp.toLp 2 ![u, v, w] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [h1]
    exact h
  refine ⟨⟨WithLp.toLp 2 ![u, v, w], ?_⟩, rfl, rfl, rfl⟩
  rw [mem_sphere_zero_iff_norm]
  calc ‖(WithLp.toLp 2 ![u, v, w] : EuclideanSpace ℝ (Fin 3))‖
      = Real.sqrt (‖(WithLp.toLp 2 ![u, v, w] : EuclideanSpace ℝ (Fin 3))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = 1 := by rw [h2, Real.sqrt_one]

/-- the invariant map before normalisation -/
noncomputable def Phi (p : S2 × S2) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![p.1.1 0, p.1.1 1, p.2.1 0, p.2.1 1, 2 * p.1.1 2 * p.2.1 2]

lemma Phi0 (p : S2 × S2) : Phi p 0 = p.1.1 0 := rfl
lemma Phi1 (p : S2 × S2) : Phi p 1 = p.1.1 1 := rfl
lemma Phi2 (p : S2 × S2) : Phi p 2 = p.2.1 0 := rfl
lemma Phi3 (p : S2 × S2) : Phi p 3 = p.2.1 1 := rfl
lemma Phi4 (p : S2 × S2) : Phi p 4 = 2 * p.1.1 2 * p.2.1 2 := rfl

lemma cont_coord (i : Fin 3) : Continuous fun x : S2 => x.1 i :=
  (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

lemma Phi_cont : Continuous Phi := by
  unfold Phi
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have c10 : Continuous fun p : S2 × S2 => p.1.1 0 := (cont_coord 0).comp continuous_fst
  have c11 : Continuous fun p : S2 × S2 => p.1.1 1 := (cont_coord 1).comp continuous_fst
  have c12 : Continuous fun p : S2 × S2 => p.1.1 2 := (cont_coord 2).comp continuous_fst
  have c20 : Continuous fun p : S2 × S2 => p.2.1 0 := (cont_coord 0).comp continuous_snd
  have c21 : Continuous fun p : S2 × S2 => p.2.1 1 := (cont_coord 1).comp continuous_snd
  have c22 : Continuous fun p : S2 × S2 => p.2.1 2 := (cont_coord 2).comp continuous_snd
  fin_cases i
  · exact c10
  · exact c11
  · exact c20
  · exact c21
  · exact (continuous_const.mul c12).mul c22

lemma Phi_ne (p : S2 × S2) : Phi p ≠ 0 := by
  intro h
  have h0 : Phi p 0 = 0 := by rw [h]; rfl
  have h1 : Phi p 1 = 0 := by rw [h]; rfl
  have h2 : Phi p 2 = 0 := by rw [h]; rfl
  have h3 : Phi p 3 = 0 := by rw [h]; rfl
  have h4 : Phi p 4 = 0 := by rw [h]; rfl
  rw [Phi0] at h0
  rw [Phi1] at h1
  rw [Phi2] at h2
  rw [Phi3] at h3
  rw [Phi4] at h4
  have s1 := sph3 p.1
  have s2 := sph3 p.2
  rw [h0, h1] at s1
  rw [h2, h3] at s2
  have e : (2 * p.1.1 2 * p.2.1 2) ^ 2 = 4 * (p.1.1 2 ^ 2 * p.2.1 2 ^ 2) := by ring
  rw [h4] at e
  nlinarith

/-- the map to the four-sphere -/
noncomputable def psi (p : S2 × S2) : S4 :=
  ⟨(‖Phi p‖⁻¹ : ℝ) • Phi p, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (𝕜 := ℝ) (Phi_ne p)⟩

lemma psi_cont : Continuous psi := by
  unfold psi
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_norm.comp Phi_cont).inv₀ fun p => norm_ne_zero_iff.2 (Phi_ne p)).smul Phi_cont

lemma Phi_rel (p q : S2 × S2) (h : reflects p.1 q.1 ∧ reflects p.2 q.2) : Phi p = Phi q := by
  obtain ⟨⟨h0, h1, h2⟩, ⟨g0, g1, g2⟩⟩ := h
  unfold Phi
  rw [h0, h1, h2, g0, g1, g2]
  have e : 2 * -(p.1.1 2) * -(p.2.1 2) = 2 * p.1.1 2 * p.2.1 2 := by ring
  rw [e]

lemma psi_rel (p q : S2 × S2) (h : diagonalOrbits.r p q) : psi p = psi q := by
  induction h with
  | rel a b hab =>
    apply Subtype.ext
    show (‖Phi a‖⁻¹ : ℝ) • Phi a = (‖Phi b‖⁻¹ : ℝ) • Phi b
    rw [Phi_rel a b hab]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

lemma ray (α β c : ℝ) (hα1 : α ≤ 1) (hβ1 : β ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc : 1 ≤ c)
    (hX : 0 ≤ 1 - c ^ 2 * α) (hY : 0 ≤ 1 - c ^ 2 * β)
    (h : (1 - c ^ 2 * α) * (1 - c ^ 2 * β) = c ^ 2 * ((1 - α) * (1 - β))) : c = 1 := by
  by_contra hne
  have hc1 : 1 < c := lt_of_le_of_ne hc (Ne.symm hne)
  have hc2 : 1 < c ^ 2 := by nlinarith
  have hcα : α ≤ c ^ 2 * α := by nlinarith
  have hcβ : β ≤ c ^ 2 * β := by nlinarith
  have h1 : (1 - c ^ 2 * α) * (1 - c ^ 2 * β) ≤ (1 - α) * (1 - β) :=
    mul_le_mul (by linarith) (by linarith) hY (by linarith)
  have h3 : 0 ≤ (1 - α) * (1 - β) := mul_nonneg (by linarith) (by linarith)
  have hP : (1 - α) * (1 - β) = 0 := by
    rcases h3.eq_or_lt with e | e
    · exact e.symm
    · exfalso
      have := mul_pos (sub_pos.2 hc2) e
      nlinarith
  rcases mul_eq_zero.1 hP with e | e
  · have : α = 1 := by linarith
    rw [this] at hX
    linarith
  · have : β = 1 := by linarith
    rw [this] at hY
    linarith

lemma inj_core (p p' : S2 × S2) (c : ℝ) (hc : 1 ≤ c) (h : ∀ i, Phi p' i = c * Phi p i) :
    c = 1 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  rw [Phi0, Phi0] at h0
  rw [Phi1, Phi1] at h1
  rw [Phi2, Phi2] at h2
  rw [Phi3, Phi3] at h3
  rw [Phi4, Phi4] at h4
  have s1 := sph3 p.1
  have s2 := sph3 p.2
  have s1' := sph3 p'.1
  have s2' := sph3 p'.2
  rw [h0, h1] at s1'
  rw [h2, h3] at s2'
  refine ray (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) (p.2.1 0 ^ 2 + p.2.1 1 ^ 2) c ?_ ?_ (by positivity)
    (by positivity) hc ?_ ?_ ?_
  · nlinarith [sq_nonneg (p.1.1 2)]
  · nlinarith [sq_nonneg (p.2.1 2)]
  · nlinarith [sq_nonneg (p'.1.1 2)]
  · nlinarith [sq_nonneg (p'.2.1 2)]
  · have e1 : 1 - c ^ 2 * (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) = p'.1.1 2 ^ 2 := by linarith
    have e2 : 1 - c ^ 2 * (p.2.1 0 ^ 2 + p.2.1 1 ^ 2) = p'.2.1 2 ^ 2 := by linarith
    have e3 : 1 - (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) = p.1.1 2 ^ 2 := by linarith
    have e4 : 1 - (p.2.1 0 ^ 2 + p.2.1 1 ^ 2) = p.2.1 2 ^ 2 := by linarith
    rw [e1, e2, e3, e4]
    have e5 : (2 * p'.1.1 2 * p'.2.1 2) ^ 2 = (c * (2 * p.1.1 2 * p.2.1 2)) ^ 2 := by rw [h4]
    linear_combination (1 / 4) * e5

lemma pt_ext (x y : S2) (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2) :
    x = y := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma rel_of_Phi (p p' : S2 × S2) (h : ∀ i, Phi p' i = Phi p i) : diagonalOrbits.r p p' := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  rw [Phi0, Phi0] at h0
  rw [Phi1, Phi1] at h1
  rw [Phi2, Phi2] at h2
  rw [Phi3, Phi3] at h3
  rw [Phi4, Phi4] at h4
  have s1 := sph3 p.1
  have s2 := sph3 p.2
  have s1' := sph3 p'.1
  have s2' := sph3 p'.2
  have q1 : p'.1.1 2 ^ 2 = p.1.1 2 ^ 2 := by rw [h0, h1] at s1'; linarith
  have q2 : p'.2.1 2 ^ 2 = p.2.1 2 ^ 2 := by rw [h2, h3] at s2'; linarith
  have key : (p'.1.1 2 = p.1.1 2 ∧ p'.2.1 2 = p.2.1 2)
      ∨ (p'.1.1 2 = -(p.1.1 2) ∧ p'.2.1 2 = -(p.2.1 2)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 q1 with a | a <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 q2 with b | b
    · exact Or.inl ⟨a, b⟩
    · rw [a, b] at h4
      have hz : p.1.1 2 * p.2.1 2 = 0 := by linarith
      rcases mul_eq_zero.1 hz with z | z
      · exact Or.inr ⟨by rw [a, z, neg_zero], b⟩
      · exact Or.inl ⟨a, by rw [b, z, neg_zero]⟩
    · rw [a, b] at h4
      have hz : p.1.1 2 * p.2.1 2 = 0 := by linarith
      rcases mul_eq_zero.1 hz with z | z
      · exact Or.inl ⟨by rw [a, z, neg_zero], b⟩
      · exact Or.inr ⟨a, by rw [b, z, neg_zero]⟩
    · exact Or.inr ⟨a, b⟩
  rcases key with ⟨a, b⟩ | ⟨a, b⟩
  · have e : p = p' := Prod.ext (pt_ext _ _ h0.symm h1.symm a.symm) (pt_ext _ _ h2.symm h3.symm b.symm)
    subst e
    exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ ⟨⟨h0, h1, a⟩, ⟨h2, h3, b⟩⟩

lemma psi_inj (p p' : S2 × S2) (h : psi p = psi p') : diagonalOrbits.r p p' := by
  have hv : (‖Phi p‖⁻¹ : ℝ) • Phi p = (‖Phi p'‖⁻¹ : ℝ) • Phi p' := congrArg Subtype.val h
  have k0 : 0 < ‖Phi p‖ := norm_pos_iff.2 (Phi_ne p)
  have k1 : 0 < ‖Phi p'‖ := norm_pos_iff.2 (Phi_ne p')
  have hi : ∀ i, ‖Phi p‖⁻¹ * Phi p i = ‖Phi p'‖⁻¹ * Phi p' i := by
    intro i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 5) => v i) hv
    exact this
  have hi1 : ∀ i, Phi p' i = (‖Phi p'‖ / ‖Phi p‖) * Phi p i := by
    intro i
    have := hi i
    have e : Phi p' i = ‖Phi p'‖ * (‖Phi p'‖⁻¹ * Phi p' i) := by
      rw [← mul_assoc, mul_inv_cancel₀ k1.ne', one_mul]
    rw [e, ← this]
    ring
  have hi2 : ∀ i, Phi p i = (‖Phi p‖ / ‖Phi p'‖) * Phi p' i := by
    intro i
    have := hi i
    have e : Phi p i = ‖Phi p‖ * (‖Phi p‖⁻¹ * Phi p i) := by
      rw [← mul_assoc, mul_inv_cancel₀ k0.ne', one_mul]
    rw [e, this]
    ring
  have hc : ‖Phi p'‖ / ‖Phi p‖ = 1 := by
    rcases le_total ‖Phi p‖ ‖Phi p'‖ with hle | hle
    · exact inj_core p p' _ ((one_le_div k0).2 hle) hi1
    · have := inj_core p' p _ ((one_le_div k1).2 hle) hi2
      rw [div_eq_one_iff_eq k1.ne'] at this
      rw [this, div_self k1.ne']
  refine rel_of_Phi p p' fun i => ?_
  rw [hi1 i, hc, one_mul]

lemma root (α β v : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α + β + v ^ 2 = 1) :
    ∃ r : ℝ, 0 < r ∧ 0 ≤ 1 - r ^ 2 * α ∧ 0 ≤ 1 - r ^ 2 * β
      ∧ 4 * ((1 - r ^ 2 * α) * (1 - r ^ 2 * β)) = r ^ 2 * v ^ 2 := by
  have hG : Continuous fun r : ℝ => 4 * max 0 (1 - r ^ 2 * α) * max 0 (1 - r ^ 2 * β)
      - r ^ 2 * v ^ 2 - max 0 (r ^ 2 * α - 1) - max 0 (r ^ 2 * β - 1) := by
    fun_prop
  have g0 : (0 : ℝ) ≤ 4 * max 0 (1 - (0 : ℝ) ^ 2 * α) * max 0 (1 - (0 : ℝ) ^ 2 * β)
      - (0 : ℝ) ^ 2 * v ^ 2 - max 0 ((0 : ℝ) ^ 2 * α - 1) - max 0 ((0 : ℝ) ^ 2 * β - 1) := by
    norm_num
  have g2 : 4 * max 0 (1 - (2 : ℝ) ^ 2 * α) * max 0 (1 - (2 : ℝ) ^ 2 * β)
      - (2 : ℝ) ^ 2 * v ^ 2 - max 0 ((2 : ℝ) ^ 2 * α - 1) - max 0 ((2 : ℝ) ^ 2 * β - 1) ≤ 0 := by
    have m3 : 0 ≤ max 0 ((2 : ℝ) ^ 2 * α - 1) := le_max_left _ _
    have m4 : 0 ≤ max 0 ((2 : ℝ) ^ 2 * β - 1) := le_max_left _ _
    have hv : 0 ≤ v ^ 2 := sq_nonneg v
    rcases le_total (1 - (2 : ℝ) ^ 2 * α) 0 with h1 | h1
    · rw [max_eq_left h1]
      linarith
    · rcases le_total (1 - (2 : ℝ) ^ 2 * β) 0 with h2 | h2
      · rw [max_eq_left h2]
        linarith
      · rw [max_eq_right h1, max_eq_right h2]
        nlinarith [mul_nonneg hα h2]
  obtain ⟨r, hr, hGr⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2) hG.continuousOn
    ⟨g2, g0⟩
  simp only at hGr
  have hv : 0 ≤ r ^ 2 * v ^ 2 := mul_nonneg (sq_nonneg r) (sq_nonneg v)
  have hA : 0 ≤ 1 - r ^ 2 * α := by
    by_contra hneg
    rw [not_le] at hneg
    have m3 : 0 ≤ max 0 (r ^ 2 * β - 1) := le_max_left _ _
    rw [max_eq_left hneg.le, max_eq_right (by linarith : (0 : ℝ) ≤ r ^ 2 * α - 1)] at hGr
    linarith
  have hB : 0 ≤ 1 - r ^ 2 * β := by
    by_contra hneg
    rw [not_le] at hneg
    have m3 : 0 ≤ max 0 (r ^ 2 * α - 1) := le_max_left _ _
    rw [max_eq_left hneg.le, max_eq_right (by linarith : (0 : ℝ) ≤ r ^ 2 * β - 1)] at hGr
    linarith
  rw [max_eq_right hA, max_eq_right hB, max_eq_left (by linarith : r ^ 2 * α - 1 ≤ 0),
    max_eq_left (by linarith : r ^ 2 * β - 1 ≤ 0)] at hGr
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at hGr
    norm_num at hGr
  exact ⟨r, lt_of_le_of_ne hr.1 (Ne.symm hr0), hA, hB, by linarith⟩

lemma psi_surj (e : S4) : ∃ p : S2 × S2, psi p = e := by
  have hs := sph5 e
  obtain ⟨r, hr, hA, hB, hAB⟩ := root (e.1 0 ^ 2 + e.1 1 ^ 2) (e.1 2 ^ 2 + e.1 3 ^ 2) (e.1 4)
    (by positivity) (by positivity) (by linarith)
  have h2 : 2 * (Real.sqrt (1 - r ^ 2 * (e.1 0 ^ 2 + e.1 1 ^ 2))
      * Real.sqrt (1 - r ^ 2 * (e.1 2 ^ 2 + e.1 3 ^ 2))) = r * |e.1 4| := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB, mul_pow, sq_abs]
    linarith
  obtain ⟨t, ht2, hst⟩ : ∃ t : ℝ, t ^ 2 = 1 - r ^ 2 * (e.1 2 ^ 2 + e.1 3 ^ 2)
      ∧ 2 * Real.sqrt (1 - r ^ 2 * (e.1 0 ^ 2 + e.1 1 ^ 2)) * t = r * e.1 4 := by
    rcases le_total 0 (e.1 4) with h | h
    · refine ⟨Real.sqrt (1 - r ^ 2 * (e.1 2 ^ 2 + e.1 3 ^ 2)), Real.sq_sqrt hB, ?_⟩
      rw [abs_of_nonneg h] at h2
      linarith
    · refine ⟨-Real.sqrt (1 - r ^ 2 * (e.1 2 ^ 2 + e.1 3 ^ 2)), ?_, ?_⟩
      · rw [neg_sq, Real.sq_sqrt hB]
      · rw [abs_of_nonpos h] at h2
        linarith
  obtain ⟨x, x0, x1, x2⟩ := mk3 (r * e.1 0) (r * e.1 1)
    (Real.sqrt (1 - r ^ 2 * (e.1 0 ^ 2 + e.1 1 ^ 2)))
    (by rw [Real.sq_sqrt hA]; ring)
  obtain ⟨q, q0, q1, q2⟩ := mk3 (r * e.1 2) (r * e.1 3) t (by rw [ht2]; ring)
  have hPhi : Phi (x, q) = r • e.1 := by
    apply PiLp.ext
    intro i
    fin_cases i
    · show Phi (x, q) 0 = r * e.1 0
      rw [Phi0]
      exact x0
    · show Phi (x, q) 1 = r * e.1 1
      rw [Phi1]
      exact x1
    · show Phi (x, q) 2 = r * e.1 2
      rw [Phi2]
      exact q0
    · show Phi (x, q) 3 = r * e.1 3
      rw [Phi3]
      exact q1
    · show Phi (x, q) 4 = r * e.1 4
      rw [Phi4]
      show 2 * x.1 2 * q.1 2 = r * e.1 4
      rw [x2, q2]
      exact hst
  have he : ‖e.1‖ = 1 := mem_sphere_zero_iff_norm.1 e.2
  refine ⟨(x, q), Subtype.ext ?_⟩
  show (‖Phi (x, q)‖⁻¹ : ℝ) • Phi (x, q) = e.1
  rw [hPhi, norm_smul, Real.norm_of_nonneg hr.le, he, mul_one, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

end OMA.P_mo_56913

theorem OMA.solution : type_of% @OMA.S_mo_56913.main := by
  let g : Quotient OMA.S_mo_56913.diagonalOrbits → OMA.P_mo_56913.S4 :=
    Quotient.lift OMA.P_mo_56913.psi OMA.P_mo_56913.psi_rel
  have hg : Continuous g := OMA.P_mo_56913.psi_cont.quotient_lift _
  have hinj : Function.Injective g := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ p =>
      induction b using Quotient.inductionOn with
      | _ p' =>
        intro h
        exact Quotient.sound (OMA.P_mo_56913.psi_inj p p' h)
  have hsurj : Function.Surjective g := by
    intro e
    obtain ⟨p, hp⟩ := OMA.P_mo_56913.psi_surj e
    exact ⟨Quotient.mk _ p, hp⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hg⟩
