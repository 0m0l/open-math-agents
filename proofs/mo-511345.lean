import OMAStatements.S_mo_511345
import Mathlib
-- Credit: @pankajarm
open Filter Topology Set
open scoped ContDiff

namespace OMA.X280W1B
open OMA.S_mo_511345

lemma u_pos {x : ℝ} (hx : 0 < x) : 0 < u.val x := expNegInvGlue.pos_of_pos hx

lemma u_nonpos {x : ℝ} (hx : x ≤ 0) : u.val x = 0 := expNegInvGlue.zero_of_nonpos hx

lemma u_not_germ : u ∉ germZero := by
  intro h
  change ∀ᶠ x in 𝓝 (0 : ℝ), u.val x = 0 at h
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), u.val x = 0 ∧ 0 < x :=
    (h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨x, hx1, hx2⟩ := h2.exists
  exact (u_pos hx2).ne' hx1

lemma u_mem_m : u ∈ m := by
  change u.val 0 = 0
  exact u_nonpos le_rfl

noncomputable def idA : A := ⟨fun x => x, (contDiff_id : ContDiff ℝ ∞ (fun x : ℝ => x))⟩

noncomputable def gk (k : ℕ) : A :=
  ⟨fun x => (Polynomial.X ^ k : Polynomial ℝ).eval x⁻¹ * expNegInvGlue x,
    expNegInvGlue.contDiff_polynomial_eval_inv_mul _⟩

lemma u_eq (k : ℕ) : u = gk k * idA ^ k := by
  apply Subtype.ext
  funext x
  change expNegInvGlue x = (gk k * idA ^ k).val x
  rw [Subring.coe_mul, SubmonoidClass.coe_pow]
  change expNegInvGlue x = ((Polynomial.X ^ k : Polynomial ℝ).eval x⁻¹ * expNegInvGlue x) * x ^ k
  rcases eq_or_ne x 0 with rfl | hx
  · simp [expNegInvGlue.zero]
  · simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [inv_pow, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx), one_mul]

lemma u_mem_pow (k : ℕ) : u ∈ m ^ k := by
  rw [u_eq k]
  apply Ideal.mul_mem_left
  apply Ideal.pow_mem_pow
  change (0 : ℝ) = 0
  rfl

lemma ideal_eq (k : ℕ) :
    (germZero ⊔ Ideal.span ({u} : Set A)) ⊔ m ^ k = germZero ⊔ m ^ k := by
  have : Ideal.span ({u} : Set A) ≤ m ^ k := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact u_mem_pow k
  rw [sup_assoc, sup_eq_right.mpr this]

lemma lin_mem (F : ℝ → ℝ) (v : ℝ) (h : ∀ t > 0, F (v * t) = 0) : v ∈ velocities F := by
  refine ⟨fun t => v * t, ?_, by simp, ?_, ?_⟩
  · exact (contDiff_const.mul contDiff_id).contDiffAt
  · simpa using (hasDerivAt_id (0 : ℝ)).const_mul v
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact h t ht

lemma vel_u : velocities u.val = Iic 0 := by
  ext v
  constructor
  · rintro ⟨γ, -, h0, hd, hev⟩
    by_contra hv
    simp only [mem_Iic, not_le] at hv
    have hs := hd.tendsto_slope_zero_right
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (γ (0 + t) - γ 0) :=
      hs.eventually (lt_mem_nhds hv)
    have h2 := (h1.and hev).and self_mem_nhdsWithin
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := h2.exists
    simp only [zero_add, h0, sub_zero, smul_eq_mul] at ht1
    have ht3' : (0 : ℝ) < t := ht3
    have : 0 < γ t := by
      have := (mul_pos_iff_of_pos_left (inv_pos.mpr ht3')).mp ht1
      exact this
    exact (u_pos this).ne' ht2
  · intro hv
    apply lin_mem
    intro t ht
    exact u_nonpos (mul_nonpos_of_nonpos_of_nonneg hv ht.le)

lemma vel_zero : velocities (fun _ => (0 : ℝ)) = univ := by
  ext v
  simp only [mem_univ, iff_true]
  exact lin_mem _ v (fun _ _ => rfl)

end OMA.X280W1B

theorem OMA.solution : type_of% @OMA.S_mo_511345.main := by
  refine ⟨OMA.X280W1B.u_not_germ, OMA.X280W1B.u_mem_m, OMA.X280W1B.ideal_eq,
    OMA.X280W1B.vel_u, OMA.X280W1B.vel_zero, ?_⟩
  rw [OMA.X280W1B.vel_u, OMA.X280W1B.vel_zero]
  intro h
  have : (1 : ℝ) ∈ Iic (0 : ℝ) := h ▸ mem_univ _
  norm_num at this
