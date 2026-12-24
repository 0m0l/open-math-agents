import OMAReductions.R_Erdos28_erdos_28_R3
import Mathlib

/-! Step H1 of Erdos28.erdos_28.R3: an extended-natural sequence that is frequently at least M,
for every natural M, has limsup equal to top. -/

namespace E28R3H1

lemma limsup_top (u : ℕ → ℕ) (h : ∀ M N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ M ≤ u n) :
    Filter.limsup (fun n : ℕ => (u n : ℕ∞)) Filter.atTop = (⊤ : ℕ∞) := by
  have key : ∀ M : ℕ, (M : ℕ∞) ≤ Filter.limsup (fun n : ℕ => (u n : ℕ∞)) Filter.atTop := by
    intro M
    refine Filter.le_limsup_of_frequently_le ?_ (Filter.isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨n, hn, hM⟩ := h M a
    exact ⟨n, hn, by exact_mod_cast hM⟩
  by_contra hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have := key (m + 1)
  rw [← hm] at this
  have h2 : m + 1 ≤ m := by exact_mod_cast this
  omega

end E28R3H1

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R3.H1 := by
  intro h A hA
  exact E28R3H1.limsup_top _ (h A hA)
