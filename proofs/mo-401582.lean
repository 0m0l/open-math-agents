import OMAStatements.S_mo_401582
import Mathlib

open OMA.S_mo_401582 in
theorem OMA.solution : type_of% @OMA.S_mo_401582.main := by
  intro h d a b hh ha hb hk
  classical
  set s : Finset ℝ := a.support ∪ b.support with hsdef
  have hs : s.card ≤ 2 * d := (Finset.card_union_le _ _).trans (by omega)
  have hsa : a.support ⊆ s := Finset.subset_union_left
  have hsb : b.support ⊆ s := Finset.subset_union_right
  have hm : ∀ (c : ℝ →₀ ℝ), c.support ⊆ s → ∀ m, moment c m = ∑ r ∈ s, c r * r ^ m := by
    intro c hc m
    unfold moment
    exact Finsupp.sum_of_support_subset c hc _ (by simp)
  have hq : ∀ (c : ℝ →₀ ℝ), c.support ⊆ s → ∀ k, quadraticValue c h k =
      (∑ r ∈ s, c r * r ^ (2 * k) - ∑ r ∈ s, c r * r ^ (2 * k + 1)) / h := by
    intro c hc k
    unfold quadraticValue
    rw [Finsupp.sum_of_support_subset c hc _ (by simp), ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    field_simp
    ring
  have hmom : ∀ m, m < 2 * d → ∑ r ∈ s, a r * r ^ m = ∑ r ∈ s, b r * r ^ m := by
    intro m hmd
    obtain ⟨k, hk2 | hk2⟩ := Nat.even_or_odd' m
    · subst hk2
      have := (hk k (by omega)).1
      rwa [hm a hsa, hm b hsb] at this
    · subst hk2
      have h1 := hk k (by omega)
      have e1 := h1.1
      have e2 := h1.2
      rw [hm a hsa, hm b hsb] at e1
      rw [hq a hsa, hq b hsb] at e2
      have e3 := e2
      field_simp at e3
      linarith
  let e := s.equivFin.symm
  have key := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (f := fun j : Fin s.card => ((e j : s) : ℝ)) (v := fun j => a (e j) - b (e j))
    (fun i j hij => e.injective (Subtype.ext hij))
    (fun i => by
      have hi : (i : ℕ) < 2 * d := lt_of_lt_of_le i.2 hs
      have h1 : ∑ j : Fin s.card, (a (e j) - b (e j)) * ((e j : s) : ℝ) ^ (i : ℕ) =
          ∑ x : s, (a x - b x) * (x : ℝ) ^ (i : ℕ) :=
        Equiv.sum_comp e (fun x : s => (a x - b x) * (x : ℝ) ^ (i : ℕ))
      rw [h1, Finset.sum_coe_sort s (fun r : ℝ => (a r - b r) * r ^ (i : ℕ))]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, hmom i hi, sub_self])
  ext r
  by_cases hr : r ∈ s
  · have := congrFun key (e.symm ⟨r, hr⟩)
    simp at this
    linarith
  · have h1 : a r = 0 := by
      by_contra hne
      exact hr (hsa (Finsupp.mem_support_iff.2 hne))
    have h2 : b r = 0 := by
      by_contra hne
      exact hr (hsb (Finsupp.mem_support_iff.2 hne))
    rw [h1, h2]
