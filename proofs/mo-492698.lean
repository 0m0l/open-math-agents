import OMAStatements.S_mo_492698
import Mathlib

open OMA.S_mo_492698

namespace M492698

theorem cont_sign {X : Type} [TopologicalSpace X] (g : X → ℝ) (hg : Continuous g)
    (h0 : ∀ x, g x ≠ 0) : Continuous (fun x => decide (0 < g x)) := by
  rw [continuous_discrete_rng]
  intro b
  cases b
  · have : (fun x => decide (0 < g x)) ⁻¹' {false} = {x | g x < 0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, not_lt,
        Set.mem_setOf_eq]
      exact ⟨fun h => lt_of_le_of_ne h (h0 x), fun h => h.le⟩
    rw [this]; exact isOpen_lt hg continuous_const
  · have : (fun x => decide (0 < g x)) ⁻¹' {true} = {x | 0 < g x} := by
      ext x; simp
    rw [this]; exact isOpen_lt continuous_const hg

noncomputable def sgn (p : V) : Bool × Bool := (decide (0 < p.1.1), decide (0 < p.1.2.1))

theorem ne0 (p : V) : p.1.1 ≠ 0 ∧ p.1.2.1 ≠ 0 := by
  have h := p.2
  simp only [V, Set.mem_setOf_eq] at h
  constructor <;> intro h0 <;> rw [h0] at h <;> simp at h

theorem sgn_cont : Continuous sgn := by
  apply Continuous.prodMk
  · exact cont_sign (fun p : V => p.1.1) (by fun_prop) (fun p => (ne0 p).1)
  · exact cont_sign (fun p : V => p.1.2.1) (by fun_prop) (fun p => (ne0 p).2)

def e (b : Bool) : ℝ := if b then 1 else -1

theorem e_sq (b : Bool) : e b * e b = 1 := by cases b <;> simp [e]

noncomputable def phi (b : Bool × Bool) (q : ℝ × ℝ) : V :=
  ⟨(e b.1 * Real.exp q.1, e b.2 * Real.exp q.2, e b.1 * e b.2 * Real.exp (-q.1 - q.2)), by
    simp only [V, Set.mem_setOf_eq]
    have h1 : Real.exp q.1 * Real.exp q.2 * Real.exp (-q.1 - q.2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; simp
    have := e_sq b.1
    have := e_sq b.2
    linear_combination (e b.1 * e b.1 * e b.2 * e b.2) * h1 + (e b.2 * e b.2) * e_sq b.1 +
      e_sq b.2⟩

theorem phi_cont (b : Bool × Bool) : Continuous (phi b) := by
  apply Continuous.subtype_mk
  fun_prop

theorem sgn_phi (b : Bool × Bool) (q : ℝ × ℝ) : sgn (phi b q) = b := by
  obtain ⟨b1, b2⟩ := b
  have h1 := Real.exp_pos q.1
  have h2 := Real.exp_pos q.2
  cases b1 <;> cases b2 <;> simp [sgn, phi, e, h1, h2, h1.le, h2.le]

theorem fiber_eq (p : V) : sgn ⁻¹' {sgn p} = Set.range (phi (sgn p)) := by
  ext r
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · intro hr
    refine ⟨(Real.log |r.1.1|, Real.log |r.1.2.1|), ?_⟩
    obtain ⟨hx, hy⟩ := ne0 r
    have hz := r.2
    simp only [V, Set.mem_setOf_eq] at hz
    have ex : e (sgn p).1 * |r.1.1| = r.1.1 := by
      rw [← hr]; unfold sgn e
      by_cases h : 0 < r.1.1
      · simp [h, abs_of_pos h]
      · simp [h, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hx)]
    have ey : e (sgn p).2 * |r.1.2.1| = r.1.2.1 := by
      rw [← hr]; unfold sgn e
      by_cases h : 0 < r.1.2.1
      · simp [h, abs_of_pos h]
      · simp [h, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hy)]
    apply Subtype.ext
    simp only [phi]
    rw [Real.exp_log (abs_pos.mpr hx), Real.exp_log (abs_pos.mpr hy), ex, ey]
    have hxy : |r.1.1| * |r.1.2.1| ≠ 0 := by positivity
    rw [show -Real.log |r.1.1| - Real.log |r.1.2.1| = -(Real.log (|r.1.1| * |r.1.2.1|)) by
      rw [Real.log_mul (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hy)]; ring,
      Real.exp_neg, Real.exp_log (by positivity)]
    ext
    · rfl
    · rfl
    · simp only
      have hI : (|r.1.1| * |r.1.2.1|) * (|r.1.1| * |r.1.2.1|)⁻¹ = 1 := mul_inv_cancel₀ hxy
      rw [← ex, ← ey] at hz
      linear_combination (-(e (sgn p).1 * e (sgn p).2 * (|r.1.1| * |r.1.2.1|)⁻¹)) * hz +
        (r.1.2.2 * e (sgn p).1 * e (sgn p).1 * e (sgn p).2 * e (sgn p).2) * hI +
        (r.1.2.2 * e (sgn p).2 * e (sgn p).2) * e_sq (sgn p).1 + r.1.2.2 * e_sq (sgn p).2
  · rintro ⟨q, rfl⟩
    exact sgn_phi _ _

theorem comp_eq (p : V) : connectedComponent p = sgn ⁻¹' {sgn p} := by
  apply Set.Subset.antisymm
  · exact IsClopen.connectedComponent_subset
      ((isClopen_discrete {sgn p}).preimage sgn_cont) rfl
  · apply IsPreconnected.subset_connectedComponent
    · rw [fiber_eq]; exact (isConnected_range (phi_cont _)).isPreconnected
    · rfl

end M492698

open M492698

theorem OMA.solution : type_of% @OMA.S_mo_492698.main := by
  let f : Bool × Bool → ConnectedComponents V := fun b => (phi b (0, 0) : ConnectedComponents V)
  have hf : Function.Bijective f := by
    constructor
    · intro b b' h
      rw [ConnectedComponents.coe_eq_coe', comp_eq] at h
      simp only [Set.mem_preimage, Set.mem_singleton_iff, sgn_phi] at h
      exact h
    · intro c
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
      refine ⟨sgn p, ?_⟩
      show ((phi (sgn p) (0, 0) : V) : ConnectedComponents V) = p
      rw [ConnectedComponents.coe_eq_coe', comp_eq]
      simp [sgn_phi]
  rw [← Nat.card_eq_of_bijective f hf]
  simp
