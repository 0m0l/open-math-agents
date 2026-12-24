import OMAStatements.S_mo_370597
import Mathlib
-- Credit: @pankajarm

namespace OMA.X241w3C
open OMA.S_mo_370597

theorem tpow {α : Type} [Fintype α] [DecidableEq α] (f : α → α) (k : ℕ) (x y : α) :
    (transfer f ^ k) x y = if f^[k] x = y then 1 else 0 := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Function.iterate_zero_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [transfer, Matrix.of_apply, Function.iterate_succ_apply', ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (f^[k] x)]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
    · simp

section generic
variable {C : Type} [Fintype C] (F : Option C → Option C)

theorem iter_none (hF : F none = none) (m : ℕ) : F^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, hF]

theorem reduce (x : Option C) (hx : ∀ m ≤ Fintype.card C, F^[m] x ≠ none) :
    ∀ m, 1 ≤ m → ∃ m', 1 ≤ m' ∧ m' ≤ Fintype.card C ∧ F^[m'] x = F^[m] x := by
  obtain ⟨s, -⟩ : ∃ s : C, True := by
    by_contra h
    push Not at h
    have h0 := hx 0 (Nat.zero_le _)
    cases hxx : x with
    | none => exact h0 hxx
    | some t => exact h t
  let g : Fin (Fintype.card C + 1) → C := fun m => (F^[m.val] x).getD s
  obtain ⟨i, j, hij, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have key : ∀ i j : Fin (Fintype.card C + 1), g i = g j → F^[i.val] x = F^[j.val] x := by
    intro i j h
    have hi := hx i.val (by omega)
    have hj := hx j.val (by omega)
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hj
    simp only [g, ha, hb, Option.getD_some] at h
    rw [ha, hb, h]
  have hEq := key i j hg
  -- wlog i < j
  have per : ∀ i j : ℕ, i < j → j ≤ Fintype.card C → F^[i] x = F^[j] x →
      ∀ m, 1 ≤ m → ∃ m', 1 ≤ m' ∧ m' ≤ Fintype.card C ∧ F^[m'] x = F^[m] x := by
    intro i j hij hj hE m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro hm
      by_cases hmN : m ≤ Fintype.card C
      · exact ⟨m, hm, hmN, rfl⟩
      · have h1 : F^[m] x = F^[m - (j - i)] x := by
          have e1 : m = (m - j) + j := by omega
          have e2 : m - (j - i) = (m - j) + i := by omega
          rw [e1, Function.iterate_add_apply, ← hE, ← Function.iterate_add_apply, ← e2]
          congr 1
          omega
        obtain ⟨m', h1', h2', h3'⟩ := ihm (m - (j - i)) (by omega) (by omega)
        exact ⟨m', h1', h2', h3'.trans h1.symm⟩
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact per i j h (by omega) hEq
  · exact per j i h (by omega) hEq.symm

theorem immortal (hF : F none = none) (x : Option C)
    (hx : ∀ m ≤ Fintype.card C, F^[m] x ≠ none) : ∀ m, F^[m] x ≠ none := by
  intro m
  rcases Nat.eq_zero_or_pos m with h | h
  · exact hx m (by omega)
  · obtain ⟨m', h1, h2, h3⟩ := reduce F x hx m h
    rw [← h3]
    exact hx m' h2

theorem live_iff (hF : F none = none) (x : Option C) :
    F^[Fintype.card C] x ≠ none ↔ ∀ m, F^[m] x ≠ none := by
  constructor
  · intro h
    apply immortal F hF x
    intro m hm hc
    apply h
    have e : Fintype.card C = (Fintype.card C - m) + m := by omega
    rw [e, Function.iterate_add_apply, hc, iter_none F hF]
  · intro h
    exact h _

variable (G : Option C → Option C) (ret : C → Bool)

def P (x : Option C) (j : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ j → ∃ t, F^[i] x = some t ∧ ret t = false

theorem L1 (hG : ∀ y, G y = (F y).filter fun t => !ret t) (x : Option C) :
    ∀ j, P F ret x j → G^[j] x = F^[j] x := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hP
    have hP' : P F ret x j := fun i h1 h2 => hP i h1 (by omega)
    rw [Function.iterate_succ_apply', ih hP', hG, ← Function.iterate_succ_apply' F]
    obtain ⟨t, ht, hr⟩ := hP (j + 1) (by omega) le_rfl
    rw [ht]
    simp [Option.filter, hr]

theorem L2 (hF : F none = none) (hG : ∀ y, G y = (F y).filter fun t => !ret t)
    (x : Option C) : ∀ j, ¬ P F ret x j → G^[j] x = none := by
  intro j
  induction j with
  | zero => intro h; exact absurd (fun i h1 h2 => absurd h2 (by omega)) h
  | succ j ih =>
    intro hP
    by_cases hj : P F ret x j
    · rw [Function.iterate_succ_apply', L1 F G ret hG x j hj, hG, ← Function.iterate_succ_apply' F]
      cases hc : F^[j + 1] x with
      | none => rfl
      | some t =>
        cases hr : ret t with
        | true => simp [Option.filter, hr]
        | false =>
          exfalso
          apply hP
          intro i h1 h2
          rcases Nat.lt_or_ge i (j + 1) with h | h
          · exact hj i h1 (by omega)
          · have : i = j + 1 := by omega
            subst this
            exact ⟨t, hc, hr⟩
    · rw [Function.iterate_succ_apply', ih hj, hG, hF]
      rfl

theorem core (hF : F none = none) (hG : ∀ y, G y = (F y).filter fun t => !ret t)
    (x : Option C) (hx : ∀ m, F^[m] x ≠ none) (k : ℕ) :
    (∀ j ≤ Fintype.card C, G^[j] x ≠ none → j + 1 ≤ min k (Fintype.card C)) ↔
    ∃ r, 0 < r ∧ r ≤ k ∧ ∃ t, F^[r] x = some t ∧ ret t = true := by
  have hiff : ∀ j, G^[j] x ≠ none ↔ P F ret x j := by
    intro j
    constructor
    · intro h
      by_contra hP
      exact h (L2 F G ret hF hG x j hP)
    · intro hP
      rw [L1 F G ret hG x j hP]
      exact hx j
  constructor
  · intro h
    by_contra hno
    have hP : P F ret x (min k (Fintype.card C)) := by
      intro i h1 h2
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (hx i)
      refine ⟨t, ht, ?_⟩
      cases hr : ret t with
      | false => rfl
      | true => exact absurd ⟨i, by omega, by omega, t, ht, hr⟩ hno
    have := h (min k (Fintype.card C)) (min_le_right _ _) ((hiff _).mpr hP)
    omega
  · rintro ⟨r, hr0, hrk, t, ht, hrt⟩ j _ hj
    have hP := (hiff j).mp hj
    have lt_of : ∀ r, 1 ≤ r → F^[r] x = some t → j < r := by
      intro r h1 hr
      by_contra hle
      obtain ⟨t', ht', hf⟩ := hP r h1 (by omega)
      rw [hr] at ht'
      cases ht'
      rw [hf] at hrt
      exact Bool.false_ne_true hrt
    have h1 := lt_of r hr0 ht
    obtain ⟨r', h1', h2', h3'⟩ := reduce F x (fun m _ => hx m) r hr0
    have h2 := lt_of r' h1' (h3'.trans ht)
    omega

end generic

theorem step_none {a b n : ℕ} : (step (none : Option (Config a b n))) = none := rfl

theorem max_le_iff (a b n : ℕ) (full : Bool) (c : ℕ) :
    maximum a b n full ≤ c ↔ ∀ s : Config a b n,
      step^[Fintype.card (Config a b n)] (some s) ≠ none →
      ∀ j ≤ Fintype.card (Config a b n), (stop full s)^[j] (some s) ≠ none → j + 1 ≤ c := by
  unfold maximum
  simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
    tpow]
  apply forall_congr'
  intro s
  apply imp_congr (by simp)
  constructor
  · intro h j hj hne
    have := h j (by omega)
    simpa [hne] using this
  · intro h j hj
    by_cases hne : (stop full s)^[j] (some s) = none
    · simp [hne]
    · simpa [hne] using h j (by omega) hne

end OMA.X241w3C

theorem OMA.solution : type_of% @OMA.S_mo_370597.main := by
  intro a b n full k
  rw [OMA.X241w3C.max_le_iff]
  apply forall_congr'
  intro s
  rw [OMA.X241w3C.live_iff _ OMA.X241w3C.step_none]
  constructor
  · intro h hx
    exact (OMA.X241w3C.core _ _ (OMA.S_mo_370597.returned full s)
      OMA.X241w3C.step_none (fun _ => rfl) _ hx k).mp (h hx)
  · intro h hx
    exact (OMA.X241w3C.core _ _ (OMA.S_mo_370597.returned full s)
      OMA.X241w3C.step_none (fun _ => rfl) _ hx k).mpr (h hx)
