import OMAStatements.S_arxiv_1805_09873
import Mathlib

open OMA.S_arxiv_1805_09873

lemma OMA.proj {n : ℕ} (K : Set (Sample n)) (hne : K.Nonempty) (hc : IsClosed K) (hK : Convex ℝ K)
    (y : Sample n) : ∃! r, bestFit y K r := by
  haveI : Nonempty K := hne.to_subtype
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hK y
  have hb : BddBelow (Set.range fun w : K => ‖y - (w : Sample n)‖) :=
    ⟨0, Set.forall_mem_range.2 fun w => norm_nonneg _⟩
  have key : ∀ r ∈ K, (bestFit y K r ↔ ‖y - r‖ = ⨅ w : K, ‖y - (w : Sample n)‖) := by
    intro r hr
    constructor
    · rintro ⟨-, h⟩
      apply le_antisymm
      · apply le_ciInf
        intro w
        have := h w w.2
        have h' : ‖y - r‖ ^ 2 ≤ ‖y - (w : Sample n)‖ ^ 2 := by linarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'
      · exact ciInf_le hb ⟨r, hr⟩
    · intro h
      refine ⟨hr, fun s hs => ?_⟩
      have : ‖y - r‖ ≤ ‖y - s‖ := h ▸ ciInf_le hb ⟨s, hs⟩
      have h0 := norm_nonneg (y - r)
      have := pow_le_pow_left₀ h0 this 2
      linarith
  refine ⟨v, (key v hv).2 hmin, fun r hr => ?_⟩
  have hrK := hr.1
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hK hrK).1 ((key r hrK).1 hr) v hv
  have h2 := (norm_eq_iInf_iff_real_inner_le_zero hK hv).1 hmin r hrK
  have : ‖r - v‖ ^ 2 ≤ 0 := by
    have e : inner ℝ (y - r) (v - r) + inner ℝ (y - v) (r - v) = ‖r - v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have : y - v = (y - r) + (r - v) := by abel
      rw [this, inner_add_left]
      have : v - r = -(r - v) := by abel
      rw [this, inner_neg_right]; ring
    linarith
  have : ‖r - v‖ = 0 := by nlinarith [norm_nonneg (r - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

lemma OMA.closed_cv {n : ℕ} (x : Fin n → ℝ) : IsClosed (concaveValues x) := by
  simp only [concaveValues, Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  apply isClosed_le <;> fun_prop

lemma OMA.convex_cv {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) : Convex ℝ (concaveValues x) := by
  intro r hr s hs a b ha hb hab i j k hij hjk
  have h1 := hr i j k hij hjk
  have h2 := hs i j k hij hjk
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e1 : 0 ≤ x k - x j := sub_nonneg.2 (hx hjk).le
  have e2 : 0 ≤ x j - x i := sub_nonneg.2 (hx hij).le
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09873.main := by
  have z : ∀ {n} (x : Fin n → ℝ), (0 : Sample n) ∈ concaveValues x := by
    intro n x i j k _ _; simp
  refine ⟨fun n x hx y => OMA.proj _ ⟨0, z x⟩ (OMA.closed_cv x) (OMA.convex_cv x hx) y,
    fun n x hx y k => OMA.proj (concaveValues x ∩ {r | r k = 0}) ⟨0, z x, by simp⟩
      ((OMA.closed_cv x).inter ?_) ((OMA.convex_cv x hx).inter ?_) y⟩
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro r hr s hs a b _ _ _
    simp only [Set.mem_setOf_eq] at *
    simp [hr, hs]
