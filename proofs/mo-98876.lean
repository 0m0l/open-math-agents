import OMAStatements.S_mo_98876
import Mathlib

namespace OMA.P98876
open OMA.S_mo_98876

def hist {t : ℕ} (x : Fin t → ℕ) : ℕ → ℚ := fun r => ((Finset.univ.filter fun i => x i = r).card : ℚ)

theorem card_active {t : ℕ} (x : Fin t → ℕ) : ((active x).card : ℚ) = (t : ℚ) - hist x 0 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
    (fun i => 0 < x i)
  have e : (Finset.univ.filter fun i => ¬ 0 < x i) = Finset.univ.filter fun i => x i = 0 := by
    ext i; simp
  rw [e, Finset.card_univ, Fintype.card_fin] at h
  unfold active hist
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

theorem hist_update {t : ℕ} (x : Fin t → ℕ) (i : Fin t) :
    hist (Function.update x i (x i - 1)) = move (hist x) (x i) := by
  funext j
  unfold hist move
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Fintype.sum_eq_add_sum_compl i, Fintype.sum_eq_add_sum_compl i (fun k => if x k = j then (1:ℚ) else 0)]
  have hc : ∑ k ∈ ({i} : Finset (Fin t))ᶜ, (if Function.update x i (x i - 1) k = j then (1:ℚ) else 0)
      = ∑ k ∈ ({i} : Finset (Fin t))ᶜ, (if x k = j then (1:ℚ) else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    have : k ≠ i := by simpa using hk
    rw [Function.update_of_ne this]
  rw [hc, Function.update_self]
  ring

theorem sum_by_size {t : ℕ} (s : ℕ) (x : Fin t → ℕ) (hx : ∀ i, x i ≤ s) (F : ℕ → ℚ) :
    ∑ i ∈ active x, F (x i) = ∑ r ∈ Finset.Icc 1 s, hist x r * F r := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := Finset.Icc 1 s)]
  · apply Finset.sum_congr rfl
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [Finset.sum_congr rfl (g := fun _ => F r) (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold hist
    congr 1
    norm_cast
    congr 1
    ext i
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  · intro i hi
    have : 0 < x i := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Icc.mpr ⟨this, hx i⟩

theorem key {t : ℕ} (s : ℕ) (payoff : ℚ → ℚ) : ∀ (k : ℕ) (x : Fin t → ℕ), (∀ i, x i ≤ s) →
    labeled payoff k x = bySize t s payoff k (hist x) := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp only [labeled, bySize]
    rw [card_active]
  | succ k ih =>
    intro x hx
    simp only [labeled, bySize]
    rw [card_active]
    congr 1
    have : ∀ i ∈ active x, labeled payoff k (Function.update x i (x i - 1)) =
        bySize t s payoff k (move (hist x) (x i)) := by
      intro i _
      rw [ih, hist_update]
      intro j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hx j)
      · rw [Function.update_of_ne hj]; exact hx j
    rw [Finset.sum_congr rfl this]
    exact sum_by_size s x hx (fun r => bySize t s payoff k (move (hist x) r))

end OMA.P98876

theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k _ payoff
  rw [OMA.P98876.key s payoff k _ (fun _ => le_refl s)]
  congr 1
  funext r
  unfold OMA.P98876.hist
  by_cases h : s = r
  · subst h; simp
  · simp [h]
