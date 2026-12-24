import OMAStatements.S_arxiv_2509_13491
import Mathlib

namespace OMA_Helpers

open OMA.S_arxiv_2509_13491

lemma truncExp_eq {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) (u : R) (h : u ^ N = 0) :
    truncExp N u = IsNilpotent.exp u := by
  rw [IsNilpotent.exp_eq_sum h]; rfl

lemma eq_zero_of_nsmul {V : Type*} [AddCommGroup V] [Module ℚ V] (m : ℕ) (hm : 0 < m) (x : V)
    (h : (m : ℚ) • x = 0) : x = 0 := by
  rcases smul_eq_zero.mp h with h | h
  · exact absurd h (by positivity)
  · exact h

lemma iter {V : Type} [AddCommGroup V] [Module ℚ V] (ρ : V →ₗ[ℚ] V) (F : Submodule ℚ V)
    (h1 : ∀ x : V, ρ x - x ∈ F) (h2 : ∀ y ∈ F, ρ y = y) (n : ℕ) (x : V) :
    (ρ^[n]) x = x + (n : ℚ) • (ρ x - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_smul, h2 _ (h1 x)]
    push_cast
    rw [add_smul, one_smul]
    abel

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_13491.main := by
  unfold OMA.S_arxiv_2509_13491.MainClaim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _ k i A _ g
    refine ⟨by ring, ?_, ?_, by omega⟩
    · intro j
      have e : i + k - 1 = (i - 1) + k := by ring
      simp only [e, add_left_inj]
    · exact Equiv.sum_comp (Equiv.addRight k) g
  · intro V _ _ ρ F h1 h2
    refine ⟨iter ρ F h1 h2, ?_, ?_⟩
    · rintro x ⟨m, hm, hx⟩
      rw [iter ρ F h1 h2] at hx
      exact sub_eq_zero.mp (eq_zero_of_nsmul m hm _ (by simpa using hx))
    · intro hF x
      have := h1 x
      rw [hF, Submodule.mem_bot] at this
      exact sub_eq_zero.mp this
  · intro G V _ _ _ act S hS h g
    have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
    induction hg using Subgroup.closure_induction with
    | mem s hs => exact h s hs
    | one => intro x; simp
    | mul a b _ _ ha hb => intro x; rw [map_mul, LinearEquiv.mul_apply, hb, ha]
    | inv a _ ha =>
      intro x
      apply (act a).injective
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, ha]
      rfl
  · intro R _ _ N u hu
    have hu' : (-u) ^ N = 0 := by rw [neg_pow, hu, mul_zero]
    refine ⟨?_, ?_⟩
    · rw [truncExp_eq N u hu, truncExp_eq N (-u) hu']
      exact IsNilpotent.exp_mul_exp_neg_self ⟨N, hu⟩
    · rintro ⟨m, hm, h⟩
      have h0 : u = 0 := eq_zero_of_nsmul m hm u (by rw [Nat.cast_smul_eq_nsmul]; exact h)
      have h1 : OMA.S_arxiv_2509_13491.truncExp N u = 1 := by
        rw [truncExp_eq N u hu, h0, IsNilpotent.exp_zero]
      refine ⟨h0, h1, ?_⟩
      intro V _ _ F T hT x
      apply F.injective
      rw [hT, h1, one_mul]
  · intro G M N _ _ _ _ actM actN r hr h1 h2 g x
    apply hr
    rw [h1, h2]
  · intro G A B _ _ actA actB e h1 h2 g y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← h1, h2]
  · intro G A B _ _ actA actB r h1 h2 h3 h4 g x
    refine sub_eq_zero.mp (h3 _ (h4 g x) ?_)
    rw [map_sub, h1, h2, sub_self]
