import OMAStatements.S_arxiv_2312_15521
import Mathlib
open OMA.S_arxiv_2312_15521 in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15521.main := by
  intro n m e i Q q F φ H h G g hard x₀ lam c₁ c₂ hc₁ hc₂ hbound hx₀ hlam hdual x s
  have dualbound : ∀ y ∈ hard, ∀ t : Vec m, (∀ k, 0 ≤ t k ∧ (G *ᵥ y) k ≤ g k + t k) →
      cost Q q x₀ ≤ cost Q q y + ∑ k, lam k * t k := by
    intro y hy t ht
    have := hdual y hy
    have : ∑ k, lam k * ((G *ᵥ y) k - g k) ≤ ∑ k, lam k * t k :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (by linarith [(ht k).2]) (hlam k))
    linarith
  have hlamc : ∀ k, lam k < c₂ := fun k => lt_of_le_of_lt (le_abs_self _) (hbound k)
  have pen0 : penalty c₁ c₂ (0 : Vec m) = 0 := by simp [penalty]
  have penge : ∀ t : Vec m, (∀ k, 0 ≤ t k) →
      ∑ k, lam k * t k ≤ penalty c₁ c₂ t := by
    intro t ht
    unfold penalty
    have h1 : 0 ≤ c₁ * ∑ k, t k ^ 2 :=
      mul_nonneg hc₁.le (Finset.sum_nonneg (fun k _ => sq_nonneg _))
    have h2 : ∑ k, lam k * t k ≤ c₂ * ∑ k, |t k| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => by
        rw [abs_of_nonneg (ht k)]
        exact mul_le_mul_of_nonneg_right (hlamc k).le (ht k))
    linarith
  have hx0rel : (x₀, (0 : Vec m)) ∈ relaxed hard G g :=
    ⟨hx₀.1, fun k => ⟨le_rfl, by simpa using hx₀.2 k⟩⟩
  constructor
  · rintro ⟨hrel, hmin⟩
    have h1 := isMinOn_iff.1 hmin _ hx0rel
    simp only [pen0, add_zero] at h1
    have h2 := dualbound x hrel.1 s hrel.2
    have hterm : ∀ k, 0 ≤ (c₂ - lam k) * s k :=
      fun k => mul_nonneg (by linarith [hlamc k]) (hrel.2 k).1
    have hsq : 0 ≤ c₁ * ∑ k, s k ^ 2 :=
      mul_nonneg hc₁.le (Finset.sum_nonneg (fun k _ => sq_nonneg _))
    have habs : ∑ k, |s k| = ∑ k, s k :=
      Finset.sum_congr rfl (fun k _ => abs_of_nonneg (hrel.2 k).1)
    have hsum : ∑ k, (c₂ - lam k) * s k ≤ 0 := by
      have e : ∑ k, (c₂ - lam k) * s k = c₂ * ∑ k, s k - ∑ k, lam k * s k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      unfold penalty at h1
      rw [habs] at h1
      linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm k)).1
      (le_antisymm hsum (Finset.sum_nonneg (fun k _ => hterm k)))
    have hs0 : s = 0 := by
      funext k
      have := hz k (Finset.mem_univ k)
      rcases mul_eq_zero.1 this with h' | h'
      · linarith [hlamc k]
      · exact h'
    subst hs0
    refine ⟨⟨hrel.1, fun k => by simpa using (hrel.2 k).2⟩, ?_, rfl⟩
    rw [isMinOn_iff]
    intro y hy
    have := isMinOn_iff.1 hmin (y, 0) ⟨hy.1, fun k => ⟨le_rfl, by simpa using hy.2 k⟩⟩
    simpa [pen0] using this
  · rintro ⟨hxf, hxmin, rfl⟩
    refine ⟨⟨hxf.1, fun k => ⟨le_rfl, by simpa using hxf.2 k⟩⟩, ?_⟩
    rw [isMinOn_iff]
    rintro ⟨y, t⟩ hyt
    have h1 := isMinOn_iff.1 hxmin x₀ hx₀
    have h2 := dualbound y hyt.1 t hyt.2
    have h3 := penge t (fun k => (hyt.2 k).1)
    simp only [pen0, add_zero]
    linarith
