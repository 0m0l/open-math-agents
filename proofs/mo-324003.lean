import OMAStatements.S_mo_324003
import Mathlib

-- Problem: mo-324003
-- Upstream: https://mathoverflow.net/questions/324003
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_324003

open OMA.S_mo_324003

variable {G : Type} [Group G] [DecidableEq G] (S : Finset G)

lemma membership (n : ℕ) (g : G) :
    g ∈ reached S n ↔ ∃ m ≤ n, HasWord S m g := by
  induction n generalizing g with
  | zero =>
    simp [reached, HasWord, eq_comm]
  | succ n ih =>
    rw [reached, extend, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨s, hs, h⟩)
      · obtain ⟨m, hm, hw⟩ := (ih g).mp h
        exact ⟨m, Nat.le_succ_of_le hm, hw⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨m, hm, w, hw, hS, rfl⟩ := (ih x).mp hx
        exact ⟨m + 1, Nat.succ_le_succ hm, s :: w, by simp [hw],
          by simp [hs]; exact hS, List.prod_cons⟩
    · rintro ⟨m, hm, w, hw, hS, rfl⟩
      cases w with
      | nil =>
        exact Or.inl ((ih _).mpr ⟨0, Nat.zero_le _, [], rfl, by simp, rfl⟩)
      | cons s w =>
        simp only [List.length_cons] at hw
        exact Or.inr ⟨s, hS s (by simp), Finset.mem_image.mpr
          ⟨w.prod, (ih _).mpr ⟨w.length, by omega, w, rfl,
            fun x hx => hS x (List.mem_cons_of_mem _ hx), rfl⟩, List.prod_cons.symm⟩⟩

lemma size (n : ℕ) (h : reached S (n+1) ≠ reached S n) :
    n + 2 ≤ (reached S (n+1)).card := by
  have lt : (reached S n).card < (reached S (n+1)).card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨by rw [reached.eq_2 S n, extend]; exact Finset.subset_union_left, Ne.symm h⟩
  induction n with
  | zero => simp [reached] at lt ⊢; omega
  | succ n ih =>
    have prev : reached S (n+1) ≠ reached S n := by
      intro e
      apply h
      rw [reached.eq_2 S (n+1), e]
      exact (reached.eq_2 S n).symm.trans e
    have bound := ih prev (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨by rw [reached.eq_2 S n, extend]; exact Finset.subset_union_left, Ne.symm prev⟩))
    omega

end OMA.Aux_mo_324003

open OMA.S_mo_324003 OMA.Aux_mo_324003

theorem OMA.solution : type_of% @OMA.S_mo_324003.main := by
  classical
  intro G inst dec ft S n
  constructor
  · cases n with
    | zero =>
      rw [countNew, growth]
      apply congrArg Finset.card
      ext g
      simp [membership]
    | succ n =>
      rw [countNew, growth]
      apply congrArg Finset.card
      ext g
      simp only [Finset.mem_sdiff, membership, Finset.mem_filter, Finset.mem_univ,
        true_and, Nat.lt_succ_iff]
      constructor
      · rintro ⟨⟨m, hm, hw⟩, hn⟩
        have e : m = n+1 := by
          by_contra he
          exact hn ⟨m, by omega, hw⟩
        exact ⟨e ▸ hw, fun k hk h => hn ⟨k, hk, h⟩⟩
      · exact fun ⟨hw, hn⟩ => ⟨⟨_, le_rfl, hw⟩, fun ⟨k, hk, h⟩ => hn k hk h⟩
  · intro hn
    cases n with
    | zero => exact False.elim (Nat.not_lt_of_ge hn (Fintype.card_pos))
    | succ n =>
      have e : reached S (n+1) = reached S n := by
        by_contra h
        have := (size S n h).trans (Finset.card_le_univ _)
        omega
      simp [countNew, e]
