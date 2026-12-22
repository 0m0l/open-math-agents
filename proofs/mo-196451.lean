import OMAStatements.S_mo_196451
import Mathlib

namespace OMA.MO196451

open OMA.S_mo_196451

open OMA.S_mo_196451

theorem main' : 
    ∀ (n : Nat) (H E : Nat → Type)
    (z : ∀ i, H i) (zero : ∀ i, E i)
    (pull : ∀ i, H i → H (i+1)) (edge : ∀ i, H (i+1) → E i),
    (∀ v : H 0, v = z 0) →
    (∀ i, i < n → ∀ e, e = zero i) →
    (∀ i, i < n → pull i (z i) = z (i+1)) →
    (∀ i, i < n → ∀ v, edge i v = zero i → ∃ u, pull i u = v) →
    ∀ (A k V G : Type) (modπ : A → k) (restrict : A → V)
      (delta : V → G) (j : G → H n) (zeroG : G),
    (∀ a b, j a = j b → a = b) →
    (∀ v, delta v = zeroG ↔ ∃ a, restrict a = v) →
    (∀ a b, restrict a = restrict b ↔ modπ a = modπ b) →
    (∀ t, ∃ a, modπ a = t) →
    (∀ v : G, v = zeroG) ∧
    ∃ c : k → V, (∀ a, c (modπ a) = restrict a) ∧
      (∀ s t, c s = c t → s = t) ∧ ∀ v, ∃ t, c t = v
    := by
  intro n H E z zero pull edge h0 hE hpull hedge A k V G modπ restrict delta j zeroG hj hdelta hres hsurj
  have hall : ∀ i, i ≤ n → ∀ v : H i, v = z i := by
    intro i
    induction i with
    | zero =>
      intro _ v
      exact h0 v
    | succ m ih =>
      intro hm v
      obtain ⟨u, hu⟩ := hedge m (by omega) v (hE m (by omega) _)
      rw [← hu, ih (by omega) u, hpull m (by omega)]
  have hG : ∀ v : G, v = zeroG := fun v => hj v zeroG ((hall n le_rfl (j v)).trans (hall n le_rfl (j zeroG)).symm)
  refine ⟨hG, ?_⟩
  choose s hs using hsurj
  refine ⟨fun t => restrict (s t), ?_, ?_, ?_⟩
  · intro a
    exact (hres _ _).mpr (hs (modπ a))
  · intro t1 t2 h
    have h1 := (hres _ _).mp h
    rw [hs t1, hs t2] at h1
    exact h1
  · intro v
    obtain ⟨a, ha⟩ := (hdelta v).mp (hG (delta v))
    exact ⟨modπ a, ((hres _ _).mpr (hs (modπ a))).trans ha⟩

end OMA.MO196451

theorem OMA.solution : type_of% @OMA.S_mo_196451.main := by
  exact OMA.MO196451.main'
