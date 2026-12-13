import OMAStatements.S_arxiv_2412_01974
import Mathlib

/-!
Proof of arxiv-2412.01974 (the power `φ^(N!)` of a growing substitution is ambi-idempotent,
`N` the alphabet size). A growing substitution maps no letter to the empty word, so the first
letter of `φⁿ(a)` is `fⁿ(a)` for `f a = head (φ a)`, and the last letter is `gⁿ(a)` for
`g a = last (φ a)`. For any self-map `f` of an `N`-element set, `f^(N!)` is idempotent
(the orbit of `x` is periodic from index `≤ N` with period `p ≤ N`, and `p ∣ N!`).
-/

namespace OMA.P_arxiv_2412_01974

open Filter OMA.S_arxiv_2412_01974




theorem iter_period {β : Type*} (f : β → β) (x : β) (i p : ℕ) (h : f^[i + p] x = f^[i] x) :
    ∀ m t, i ≤ m → f^[m + t * p] x = f^[m] x := by
  have step : ∀ k, i ≤ k → f^[k + p] x = f^[k] x := by
    intro k hk
    rw [show k + p = (k - i) + (i + p) by omega, Function.iterate_add_apply, h,
      ← Function.iterate_add_apply, show k - i + i = k by omega]
  intro m t hm
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show m + (t + 1) * p = (m + t * p) + p by ring, step _ (by omega), ih]

theorem iter_idem {β : Type*} [Fintype β] (f : β → β) (x : β) :
    f^[(Fintype.card β).factorial] (f^[(Fintype.card β).factorial] x) =
      f^[(Fintype.card β).factorial] x := by
  set N := Fintype.card β
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N + 1) => f^[k] x) (by simp [N])
  wlog hlt : i < j generalizing i j
  · exact this j i (Ne.symm hij) heq.symm (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hij))
  set p := (j : ℕ) - i
  have hp : f^[(i : ℕ) + p] x = f^[i] x := by
    rw [show (i : ℕ) + p = j by omega]; exact heq.symm
  have hp1 : 1 ≤ p := by omega
  have hpN : p ≤ N := by have := j.2; omega
  have hdvd : p ∣ N.factorial := Nat.dvd_factorial hp1 hpN
  obtain ⟨t, ht⟩ := hdvd
  have hiN : (i : ℕ) ≤ N.factorial := by
    have := i.2; have := Nat.self_le_factorial N; omega
  rw [← Function.iterate_add_apply]
  conv_lhs => rw [show N.factorial + N.factorial = N.factorial + t * p by rw [ht]; ring]
  exact iter_period f x i p hp _ t hiN


theorem ne_nil {α : Type*} (φ : α → List α) (hg : IsGrowing φ) (a : α) : φ a ≠ [] := by
  intro h
  have h0 : ∀ n, substPow φ (n + 1) a = [] := by
    intro n
    have h1 : substWord φ [a] = [] := by simp [substWord, h]
    have h2 : substWord φ [] = [] := by simp [substWord]
    rw [substPow, Function.iterate_succ_apply, h1, Function.iterate_fixed h2]
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop.1 ((hg a).eventually_ge_atTop 1))
  have := hN (N + 1) (by omega)
  rw [h0 N] at this
  simp at this

theorem head_iter {α : Type*} (φ : α → List α) (hne : ∀ a, φ a ≠ []) (a : α) (n : ℕ) :
    (substPow φ n a).head? = some ((fun c => (φ c).head (hne c))^[n] a) := by
  induction n with
  | zero => simp [substPow]
  | succ n ih =>
    rw [substPow, Function.iterate_succ_apply'] at *
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 ih
    rw [ht, Function.iterate_succ_apply']
    simp only [substWord, List.flatMap_cons]
    rw [List.head?_append_of_ne_nil _ (hne _), List.head?_eq_head (hne _)]

theorem last_iter {α : Type*} (φ : α → List α) (hne : ∀ a, φ a ≠ []) (a : α) (n : ℕ) :
    (substPow φ n a).getLast? = some ((fun c => (φ c).getLast (hne c))^[n] a) := by
  induction n with
  | zero => simp [substPow]
  | succ n ih =>
    rw [substPow, Function.iterate_succ_apply'] at *
    obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 ih
    rw [ht, Function.iterate_succ_apply']
    simp only [substWord, List.flatMap_append, List.flatMap_singleton]
    rw [List.getLast?_append_of_ne_nil _ (hne _), List.getLast?_eq_getLast (hne _)]

end OMA.P_arxiv_2412_01974

open OMA.S_arxiv_2412_01974 OMA.P_arxiv_2412_01974 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_01974.main := by
  intro α _ φ hg a
  have hne := ne_nil φ hg
  have hsp : ∀ (M : ℕ) (x : α), substPow (substPow φ M) 1 x = substPow φ M x := by
    intro M x; simp [substPow, substWord]
  constructor
  · intro b hb
    rw [show substPow φ (Fintype.card α).factorial a = substPow φ (Fintype.card α).factorial a from rfl,
      head_iter φ hne] at hb
    rw [head_iter φ hne, ← Option.some_inj.1 hb, iter_idem]
  · intro c hc
    rw [last_iter φ hne] at hc
    rw [last_iter φ hne, ← Option.some_inj.1 hc, iter_idem]
