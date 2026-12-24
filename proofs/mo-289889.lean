import OMAStatements.S_mo_289889
import Mathlib

namespace OMA.MO289889

open OMA.S_mo_289889

open OMA.S_mo_289889

open OMA.S_mo_289889
theorem main' : 
    ∀ (n : ℕ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (F x : Fin n → ℝ), Function.Injective G →
    (∀ (t : ℝ) (u : Fin n → ℝ), G (fun i => t * u i) = fun i => t * G u i) →
    G x = F →
    (circle x ↔ ∃ (m : Fin n → ℤ) (s : ℝ), m ≠ 0 ∧ 0 < s ∧
        F = fun i => s * G (fun j => (m j : ℝ)) i) ∧
    (circle x ↔ x ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ ∀ i,
       ∃ (a : ℤ) (b : ℕ), 0 < b ∧ (b : ℝ) * x i = s * a)
    := by
  intro n G F x hG hhom hGx
  constructor
  · constructor
    · rintro ⟨hx, t, ht, hint⟩
      choose a ha using hint
      refine ⟨a, 1 / t, ?_, by positivity, ?_⟩
      · intro h0
        apply hx
        funext i
        have h2 : t * x i = 0 := by
          rw [ha i, h0]
          simp
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 ht.ne'
        · exact h3
      · have hxa : x = fun i => 1 / t * (a i : ℝ) := by
          funext i
          rw [← ha i, one_div, inv_mul_cancel_left₀ ht.ne']
        exact hGx.symm.trans ((congrArg G hxa).trans (hhom (1 / t) (fun j => (a j : ℝ))))
    · rintro ⟨m, s, hm, hs, hF⟩
      have hx : x = fun i => s * (m i : ℝ) := hG (hGx.trans (hF.trans (hhom s (fun j => (m j : ℝ))).symm))
      unfold circle
      refine ⟨?_, 1 / s, by positivity, fun i => ⟨m i, ?_⟩⟩
      · intro h0
        apply hm
        funext i
        have h2 : s * (m i : ℝ) = 0 := congrFun (hx.symm.trans h0) i
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 hs.ne'
        · exact (show m i = 0 by exact_mod_cast h3)
      · rw [hx, one_div, inv_mul_cancel_left₀ hs.ne']
  · constructor
    · rintro ⟨hx, t, ht, hint⟩
      refine ⟨hx, 1 / t, by positivity, fun i => ?_⟩
      obtain ⟨a, ha⟩ := hint i
      refine ⟨a, 1, Nat.one_pos, ?_⟩
      rw [← ha, one_div, inv_mul_cancel_left₀ ht.ne', Nat.cast_one, one_mul]
    · rintro ⟨hx, s, hs, hint⟩
      choose a b hb hab using hint
      unfold circle
      refine ⟨hx, (∏ j, (b j : ℝ)) / s, div_pos (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (hb j)) hs, fun i => ⟨(∏ j ∈ Finset.univ.erase i, (b j : ℤ)) * a i, ?_⟩⟩
      have h1 : (∏ j, (b j : ℝ)) = (b i : ℝ) * ∏ j ∈ Finset.univ.erase i, (b j : ℝ) := (Finset.mul_prod_erase Finset.univ (fun j => (b j : ℝ)) (Finset.mem_univ i)).symm
      rw [h1]
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff hs.ne']
      linear_combination (∏ j ∈ Finset.univ.erase i, (b j : ℝ)) * hab i

end OMA.MO289889

theorem OMA.solution : type_of% @OMA.S_mo_289889.main := by
  exact OMA.MO289889.main'
