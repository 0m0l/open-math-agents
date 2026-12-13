import OMAStatements.S_mo_51765
import Mathlib

open OMA.S_mo_51765

theorem rep_eval {α : Type u} {σ : Type v} (M : DFA α σ) (w : List α) (k : ℕ) (s : σ) :
    M.evalFrom s (repeatWord w k) = (fun t => M.evalFrom t w)^[k] s := by
  induction k generalizing s with
  | zero => simp [repeatWord, DFA.evalFrom_nil]
  | succ k ih =>
    have : repeatWord w (k + 1) = w ++ repeatWord w k := by
      simp [repeatWord, List.replicate_succ]
    rw [this, DFA.evalFrom_of_append, ih, Function.iterate_succ_apply]

theorem short_rep {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ] (M : DFA α σ) :
    ∀ n : ℕ, ∀ w : List α, w.length = n →
      ∃ u : List α, u.length < Fintype.card (σ → σ) ∧ ∀ s, M.evalFrom s u = M.evalFrom s w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    by_cases hn : n < Fintype.card (σ → σ)
    · exact ⟨w, hw ▸ hn, fun s => rfl⟩
    · push_neg at hn
      let N := Fintype.card (σ → σ)
      obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun j : Fin (N + 1) => fun s : σ => M.evalFrom s (w.take j.val)) (by simp [N])
      have key : ∀ a b : Fin (N + 1), a.val < b.val →
          (fun s : σ => M.evalFrom s (w.take a.val)) = (fun s : σ => M.evalFrom s (w.take b.val)) →
          ∃ u : List α, u.length < Fintype.card (σ → σ) ∧ ∀ s, M.evalFrom s u = M.evalFrom s w := by
        intro a b hab he
        have hbN : b.val ≤ N := Nat.lt_succ_iff.1 b.2
        have hlen : (w.take a.val ++ w.drop b.val).length < n := by
          simp only [List.length_append, List.length_take, List.length_drop, hw]
          omega
        obtain ⟨u, hu1, hu2⟩ := ih _ hlen (w.take a.val ++ w.drop b.val) rfl
        refine ⟨u, hu1, fun s => ?_⟩
        rw [hu2, DFA.evalFrom_of_append]
        have := congrFun he s
        rw [this, ← DFA.evalFrom_of_append, List.take_append_drop]
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : i.val ≠ j.val) with h | h
      · exact key i j h hf
      · exact key j i h hf.symm

theorem power_red {σ : Type v} [Fintype σ] (f : σ → σ) (x : σ) :
    ∀ k : ℕ, 1 ≤ k → ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ Fintype.card σ ∧ f^[k] x = f^[k'] x := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hkc : k ≤ Fintype.card σ
    · exact ⟨k, hk, hkc, rfl⟩
    · push_neg at hkc
      obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun j : Fin (Fintype.card σ + 1) => f^[j.val + 1] x) (by simp)
      have key : ∀ a b : Fin (Fintype.card σ + 1), a.val < b.val → f^[a.val + 1] x = f^[b.val + 1] x →
          ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ Fintype.card σ ∧ f^[k] x = f^[k'] x := by
        intro a b hlt he
        have ha : a.val + 1 ≤ Fintype.card σ := by have := a.2; omega
        have hb : b.val ≤ Fintype.card σ := Nat.lt_succ_iff.1 b.2
        set p := b.val - a.val with hp
        have hp1 : 1 ≤ p := by omega
        have hshift : f^[k] x = f^[k - p] x := by
          have hk2 : k = (k - p - (a.val + 1)) + (a.val + 1 + p) := by omega
          have hk3 : k - p = (k - p - (a.val + 1)) + (a.val + 1) := by omega
          have hbp : a.val + 1 + p = b.val + 1 := by omega
          have e1 : f^[k] x = f^[k - p - (a.val + 1)] (f^[a.val + 1 + p] x) := by
            rw [← Function.iterate_add_apply, ← hk2]
          have e2 : f^[k - p] x = f^[k - p - (a.val + 1)] (f^[a.val + 1] x) := by
            rw [← Function.iterate_add_apply, ← hk3]
          rw [e1, e2, hbp, ← he]
        obtain ⟨k', h1, h2, h3⟩ := ih (k - p) (by omega) (by omega)
        exact ⟨k', h1, h2, hshift.trans h3⟩
      rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h) : a.val ≠ b.val) with h | h
      · exact key a b h he
      · exact key b a h he.symm

theorem OMA.solution : type_of% @OMA.S_mo_51765.main := by
  intro α σ _ _ _ _ M _
  unfold circularDecision
  rw [@decide_eq_true_iff (SmallCheck M) (smallCheckDecidable M)]
  constructor
  · intro hS w hw k hk
    obtain ⟨u, hu, hue⟩ := short_rep M w.length w rfl
    have hu' : M.eval u ∈ M.accept := by
      unfold DFA.eval at hw ⊢
      rw [hue]; exact hw
    obtain ⟨k', h1, h2, h3⟩ := power_red (fun t => M.evalFrom t w) M.start k hk
    have hcheck := hS ⟨u.length, hu⟩ ⟨u, rfl⟩ hu' ⟨k' - 1, by omega⟩
    simp only at hcheck
    have e1 : k' - 1 + 1 = k' := by omega
    rw [e1] at hcheck
    unfold DFA.eval at hcheck ⊢
    rw [rep_eval] at hcheck ⊢
    have h4 : (fun t => M.evalFrom t u) = (fun t => M.evalFrom t w) := funext hue
    rw [h4] at hcheck
    rw [h3]; exact hcheck
  · intro hC n w hw k
    have := hC w.1 hw (k.val + 1) (by omega)
    exact this
