import OMAReductions.R_oeis_a379857_R1
import Mathlib

section
open Finset OMA.S_oeis_a379857

lemma L (s : Finset ℕ) : (∀ x ∈ s, 1 ≤ x) → #s ^ 3 + #s ≤ 3 * ∑ x ∈ s, x ^ 2 := by
  induction s using induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    intro h
    have H : a ∉ s := fun h' => (ha a h').false
    have := card_le_card (show s ⊆ Ico 1 a from fun x hx => mem_Ico.2 ⟨h x (by simp [hx]), ha x hx⟩)
    simp at this
    have := h a (by simp)
    rw [card_insert_of_notMem H, sum_insert H]
    nlinarith [ih fun x hx => h x (by simp [hx]), show #s + 1 ≤ a by omega]

lemma M : OMA.R_oeis_a379857_R1.H1 := fun n hn => by
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
  exact_mod_cast (show a n ^ 3 < 3 * n by
    by_contra h
    have : a n ≤ #(Ico 1 (a n)) := card_le_card fun c hc => by
      simp at hc
      obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hc
      have := L s fun x hx => (mem_Icc.1 (hs1 hx)).1
      have : 0 < #s := by by_contra! h; simp_all
      exact mem_Ico.2 ⟨this, lt_of_pow_lt_pow_left₀ 3 (by positivity) (by omega)⟩
    simp at this
    simp [show a n = 0 by omega] at h
    omega)

end

theorem OMA.solution : OMA.R_oeis_a379857_R1.H1 := M
