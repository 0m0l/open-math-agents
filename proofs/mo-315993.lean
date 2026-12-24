import OMAStatements.S_mo_315993
import Mathlib
-- Credit: @pankajarm

open MeasureTheory
open OMA.S_mo_315993

namespace OMA.X243w3_315993

theorem obstr {W : Type} [AddCommGroup W] [Module ℝ W] (B : Form W) (br : W → W → W)
    (hm : metric br B) (he : ∃ h e, e ≠ 0 ∧ br h e = e) : obstructed B := by
  obtain ⟨hsym, hnd, hinv⟩ := hm
  obtain ⟨h, e, hne, hbr⟩ := he
  have hee : B e e = 0 := by
    have := hinv h e e
    rw [hbr] at this
    linarith
  obtain ⟨y, hy⟩ : ∃ y, B e y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (hnd e hc)
  set α : ℝ := (-1 - B y y) / (2 * B e y) with hα
  set x : W := α • e + y with hx
  have hxx : B x x = -1 := by
    have hye : B y e = B e y := hsym y e
    simp only [hx, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hee, hye]
    rw [hα]
    field_simp
    ring
  refine ⟨(0, x, 0, 0), rfl, ?_, ?_, ?_⟩
  · intro h0
    have hx0 : x = 0 := congrArg Prod.fst h0
    rw [hx0] at hxx
    simp at hxx
  · simp [square, hxx]
  · intro H _ _ vac ann cre hv hann hadj hccr
    have hsq : square B ((0, x, 0, 0) : Amp W) = -1 := by simp [square, hxx]
    rw [hsq, hann, map_zero, sub_zero] at hccr
    have h1 := hadj vac (cre vac)
    rw [hccr, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv] at h1
    have h2 : ((-1 : ℝ) : ℂ) = ((‖cre vac‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      simpa using h1
    have h3 := Complex.ofReal_injective h2
    nlinarith [sq_nonneg ‖cre vac‖]

theorem part_W (W : Type) [AddCommGroup W] [Module ℝ W] (B : Form W) :
      (∀ a b : Amp W, physical a → physical b →
        (transv a = transv b ↔ ∃ s, shift a s = b)) ∧
      (∀ p : W × W, ∃ a : Amp W, physical a ∧ transv a = p) ∧
      (∀ a : Amp W, physical a → ∀ s, physical (shift a s) ∧
        square B (shift a s) = square B a) ∧
      ((∀ a, physical a → 0 ≤ square B a) ↔ ∀ x, 0 ≤ B x x) ∧
      (∀ br : W → W → W, metric br B →
        (∃ h e, e ≠ 0 ∧ br h e = e) → obstructed B) ∧
      (∀ f g, separated f g → causal B f g = 0) := by
  refine ⟨?_, ?_, ?_, ?_, fun br hm he => obstr B br hm he, ?_⟩
  · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb
    simp only [physical] at ha hb
    subst ha hb
    constructor
    · intro ht
      simp only [transv, Prod.mk.injEq] at ht
      refine ⟨b0 - a0, ?_⟩
      simp only [shift, Prod.mk.injEq, ht]
      refine ⟨by abel, trivial, trivial, by abel⟩
    · rintro ⟨s, hs⟩
      simp only [shift, Prod.mk.injEq] at hs
      simp [transv, hs.2.1, hs.2.2.1]
  · rintro ⟨p1, p2⟩
    exact ⟨(0, p1, p2, 0), rfl, rfl⟩
  · rintro ⟨a0, a1, a2, a3⟩ ha s
    simp only [physical] at ha
    subst ha
    refine ⟨rfl, ?_⟩
    simp only [square, shift]
    ring
  · constructor
    · intro h x
      have := h (0, x, 0, 0) rfl
      simpa [square] using this
    · rintro h ⟨a0, a1, a2, a3⟩ ha
      simp only [physical] at ha
      subst ha
      simp only [square]
      have := h a1
      have := h a2
      linarith
  · intro f g hfg
    unfold causal
    have key : ∀ p : Event, ∀ z : Space,
        (B (f p) (g (p.1 + ‖z‖, p.2 + z)) - B (f p) (g (p.1 - ‖z‖, p.2 + z))) / ‖z‖ = 0 := by
      intro p z
      by_cases hf : f p = 0
      · simp [hf]
      have g1 : g (p.1 + ‖z‖, p.2 + z) = 0 := by
        by_contra hg
        have := hfg p _ hf hg
        simp at this
      have g2 : g (p.1 - ‖z‖, p.2 + z) = 0 := by
        by_contra hg
        have := hfg p _ hf hg
        simp at this
      simp [g1, g2]
    simp only [key, integral_zero]

noncomputable def trB : Form Mat :=
  LinearMap.mk₂ ℝ (fun x y : Mat => (x * y).trace)
    (fun a b c => by rw [add_mul, Matrix.trace_add])
    (fun r a b => by rw [smul_mul_assoc, Matrix.trace_smul])
    (fun a b c => by rw [mul_add, Matrix.trace_add])
    (fun r a b => by rw [mul_smul_comm, Matrix.trace_smul])

theorem trB_apply (x y : Mat) : trB x y = (x * y).trace := rfl

theorem trB_metric : metric comm trB := by
  refine ⟨fun x y => ?_, fun x hx => ?_, fun h x y => ?_⟩
  · rw [trB_apply, trB_apply, Matrix.trace_mul_comm]
  · have := hx x.transpose
    rw [trB_apply] at this
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply] at this
    have q0 := sq_nonneg (x 0 0)
    have q1 := sq_nonneg (x 0 1)
    have q2 := sq_nonneg (x 1 0)
    have q3 := sq_nonneg (x 1 1)
    have h00 : x 0 0 = 0 := by nlinarith
    have h01 : x 0 1 = 0 := by nlinarith
    have h10 : x 1 0 = 0 := by nlinarith
    have h11 : x 1 1 = 0 := by nlinarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · simp only [trB_apply, OMA.S_mo_315993.comm, sub_mul, mul_sub, Matrix.trace_sub]
    rw [show h * x * y = h * (x * y) by rw [Matrix.mul_assoc],
      show x * (y * h) = (x * y) * h by rw [Matrix.mul_assoc],
      show x * h * y = x * (h * y) by rw [Matrix.mul_assoc],
      Matrix.trace_mul_comm h (x * y)]
    ring

theorem gl2_obstr (B : Form Mat) (hB : metric comm B) : obstructed B := by
  refine obstr B OMA.S_mo_315993.comm hB ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], ?_, ?_⟩
  · intro h0
    have := congrFun (congrFun h0 0) 1
    simp at this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_315993.comm]

end OMA.X243w3_315993

theorem OMA.solution : type_of% @OMA.S_mo_315993.main :=
  ⟨fun W _ _ B => OMA.X243w3_315993.part_W W B,
   ⟨OMA.X243w3_315993.trB, OMA.X243w3_315993.trB_metric, fun _ _ => rfl⟩,
   fun B hB => OMA.X243w3_315993.gl2_obstr B hB⟩
