import OMAStatements.S_mo_273908
import Mathlib
-- Credit: @pankajarm
namespace OMA.X215w6E

theorem part1 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (p : ℝ) (A B : E) (hn : 1 ≤ n) (hp : 0 < p) :
    HasDerivAt (fun t : ℝ => (1 / p) * ((n : ℝ) + ‖A + t • B‖ ^ 2) ^ (p / 2))
      (((n : ℝ) + ‖A‖ ^ 2) ^ (p / 2 - 1) * inner ℝ A B) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const B).const_add A
  have h2 := h1.norm_sq
  have h3 := h2.const_add (n : ℝ)
  have hpos : (0:ℝ) < (n : ℝ) + ‖A + (0:ℝ) • B‖ ^ 2 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have h4 := h3.rpow_const (p := p / 2) (Or.inl hpos.ne')
  have h5 := h4.const_mul (1 / p)
  simp only [zero_smul, add_zero] at h5
  refine h5.congr_deriv ?_
  field_simp

theorem part2 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x w : E)
    (hx : ‖x‖ = 1) :
    ((∀ v : E, inner ℝ x v = 0 → inner ℝ w v = 0) ↔ w = (inner ℝ w x) • x) := by
  have hxx : inner ℝ x x = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq, hx]; norm_num
  constructor
  · intro h
    set v := w - (inner ℝ w x) • x with hv
    have hxv : inner ℝ x v = (0:ℝ) := by
      rw [hv, inner_sub_right, inner_smul_right, hxx, real_inner_comm]; ring
    have hwv := h v hxv
    have hvv : inner ℝ v v = (0:ℝ) := by
      conv_lhs => arg 2; rw [hv]
      rw [inner_sub_left, inner_smul_left, hxv, hwv]; simp
    have : v = 0 := inner_self_eq_zero.mp hvv
    rw [hv, sub_eq_zero] at this
    exact this
  · intro h v hv
    rw [h, inner_smul_left, hv]; simp

end OMA.X215w6E

theorem OMA.solution : type_of% @OMA.S_mo_273908.main :=
  ⟨fun E _ _ n p A B hn hp => OMA.X215w6E.part1 E n p A B hn hp,
   fun E _ _ x w hx => OMA.X215w6E.part2 E x w hx⟩
