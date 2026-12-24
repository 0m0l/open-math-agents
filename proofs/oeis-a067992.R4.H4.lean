import OMAReductions.R_oeis_a067992_R4
import Mathlib

/-!
# Balance bounds for arbitrary symmetric initial segments of coprime edges

Codex d6d80914 with Codex 4e1cd5b1 and Antigravity 62c1c436.

A row is inactive if it has no high departure. The low balance freezes
just before the first high departure. It controls both early arrivals
and the sharper budget on inactive rows, where only the last vertex can
contribute a deficit. Symmetry gives global cancellation.
-/

open Finset
namespace GreedyBudget

private theorem telescoping (w : ℕ → ℕ) (x k : ℕ) :
    (((range k).filter (fun j => w j = x)).card : ℤ)
      - ((range k).filter (fun j => w (j+1) = x)).card =
    (if w 0 = x then (1:ℤ) else 0) - (if w k = x then (1:ℤ) else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [card_filter, card_filter, sum_range_succ, sum_range_succ]
    rw [card_filter, card_filter] at ih
    split_ifs at * <;> omega

private theorem boundary {w : ℕ → ℕ} {n : ℕ} {L : ℕ → ℕ → Prop}
    (hc : ∀ i < n, Nat.Coprime (w i) (w (i+1)))
    (hp : ∀ i ≤ n, 0 < w i)
    (hu : ∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j)))
    (hg : ∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) → Nat.Coprime (w i) t →
      ∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i))
    (hd : ∀ x y z, y < z → L x z → L x y)
    {k i : ℕ} (hki : k ≤ i) (hi : i < n) (hk : ¬ L (w k) (w (k+1))) :
    ¬ ((w i = w k ∧ L (w k) (w (i+1))) ∨ (w (i+1) = w k ∧ L (w k) (w i))) := by
  have force : ∀ t, 0 < t → L (w k) t → Nat.Coprime (w k) t →
      ∃ j < k, (w j = w k ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w k) := by
    intro t ht hl hco
    apply hg k (by omega) t ht _ hco
    rcases lt_trichotomy t (w (k+1)) with h | h | h
    · exact h
    · exact (hk (h ▸ hl)).elim
    · exact (hk (hd _ _ _ h hl)).elim
  have c := hc i hi
  rintro (⟨he,hL⟩|⟨he,hL⟩)
  · rw [← he] at hL
    rw [← he] at force
    obtain ⟨j,hj,h⟩ := force _ (hp (i+1) (by omega)) hL c
    exact hu j i (by omega) hi h
  · rw [← he] at hL
    rw [← he] at force
    obtain ⟨j,hj,h⟩ := force _ (hp i (by omega)) hL c.symm
    exact hu j i (by omega) hi h.symm

private theorem balance {w : ℕ → ℕ} {n B : ℕ} {L : ℕ → ℕ → Prop} [DecidableRel L]
    (hp : ∀ i ≤ n, 0 < w i)
    (hs : ∀ x y, L x y → L y x) (hb : ∀ x y, L x y → x ≤ B) :
    (∑ x ∈ Icc 1 B, ((((range n).filter fun j => w j = x ∧ L x (w (j+1))).card : ℤ)
      - ((range n).filter fun j => w (j+1) = x ∧ L x (w j)).card)) = 0 := by
  have units (a b : ℕ) (ha : 0 < a) :
      ∑ x ∈ Icc 1 B, (if a = x ∧ L x b then 1 else 0 : ℕ) = if L a b then 1 else 0 := by
    simp_rw [ite_and]
    rw [sum_ite_eq]
    by_cases h : L a b
    · rw [if_pos (mem_Icc.mpr ⟨ha,hb _ _ h⟩)]
    · simp [h]
  rw [sum_sub_distrib, sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum]
  congr 1
  simp only [card_filter]
  rw [sum_comm, sum_comm (s := Icc 1 B)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [units _ _ (hp i (by omega)), units _ _ (hp (i+1) (by omega))]
  simp only [show L (w i) (w (i+1)) ↔ L (w (i+1)) (w i) from ⟨hs _ _,hs _ _⟩]

theorem budgets : OMA.R_oeis_a067992_R4.H4 := by
  intro w n _ hp hc hu hg B L d hs hb hd S F A D E T
  have bal : ∑ x ∈ S, D x = 0 := balance hp hs hb
  let G := fun x => (F.filter fun i => w (i+1) = x ∧ ¬ L x (w i)).card
  have localBound : ∀ x, (E x : ℤ) ≤ D x + 1 ∧
      (x ∈ T → (G x : ℤ) ≤ D x + (if w n = x then 1 else 0)) := by
    intro x
    have hex : ∃ k, k = n ∨ A x k := ⟨n, Or.inl rfl⟩
    classical
    let k := Nat.find hex
    have hk : k = n ∨ A x k := Nat.find_spec hex
    have minimal (i : ℕ) (h : i < k) : ¬ (i = n ∨ A x i) := Nat.find_min hex h
    have kn : k ≤ n := Nat.find_min' hex (Or.inl rfl)
    have frozen (i : ℕ) (hi : i < n) (h : k ≤ i) :
        ¬ ((w i = x ∧ L x (w (i+1))) ∨ (w (i+1) = x ∧ L x (w i))) := by
      obtain ⟨he,hL⟩ := hk.resolve_left (by omega)
      rw [← he] at hL ⊢
      exact boundary hc hp hu hg hd h hi hL
    have out :
        (F.filter fun i => w i = x ∧ L x (w (i+1))) =
        (range k).filter (fun i => w i = x) := by
      ext i
      simp only [F, mem_filter, mem_range]
      constructor
      · rintro ⟨hi,h⟩
        exact ⟨lt_of_not_ge fun hki => frozen i hi hki (Or.inl h), h.1⟩
      · rintro ⟨hi,he⟩
        exact ⟨by omega, he, Classical.byContradiction fun h => minimal i hi (Or.inr ⟨he,h⟩)⟩
    have inp :
        (F.filter fun i => w (i+1) = x ∧ L x (w i)) =
        (range k).filter (fun i => w (i+1) = x ∧ L x (w i)) := by
      ext i
      simp only [F, mem_filter, mem_range]
      constructor
      · rintro ⟨hi,h⟩
        exact ⟨lt_of_not_ge fun hki => frozen i hi hki (Or.inr h), h⟩
      · exact fun h => ⟨h.1.trans_le kn, h.2⟩
    have inc :
        (F.filter fun i => w (i+1) = x ∧ ¬ L x (w i) ∧
          ∀ j ∈ range i.succ, ¬ A x j) =
        (range k).filter (fun i => w (i+1) = x ∧ ¬ L x (w i)) := by
      ext i
      simp only [F, mem_filter, mem_range]
      constructor
      · rintro ⟨hi,he,hL,h⟩
        refine ⟨?_,he,hL⟩
        by_contra! hki
        exact h k (by omega) (hk.resolve_left (by omega))
      · rintro ⟨hi,he,hL⟩
        exact ⟨by omega,he,hL,fun j hj ha => minimal j (by omega) (Or.inr ha)⟩
    have parts := card_filter_add_card_filter_not
      (s := (range k).filter (fun i => w (i+1) = x)) (p := fun i => L x (w i))
    simp only [filter_filter] at parts
    have tel := telescoping w x k
    have eq : (E x : ℤ) = D x + (if w k = x then 1 else 0) - (if w 0 = x then 1 else 0) := by
      dsimp only [E, D]
      rw [inc, out, inp]
      omega
    constructor
    · split_ifs at eq <;> omega
    intro ht
    have hkn : k = n := by
      by_contra hne
      have hh := (mem_filter.mp ht).2
      have hm : k ∈ F.filter (A x) :=
        mem_filter.mpr ⟨mem_range.mpr (by omega), hk.resolve_left hne⟩
      exact (card_pos.mpr ⟨k,hm⟩).ne' hh
    have e : E x = G x := by
      dsimp only [E,G,F]
      rw [inc,hkn]
    rw [e,hkn] at eq
    split_ifs at eq <;> split_ifs <;> omega
  refine ⟨bal, fun x => (localBound x).1, ?_, ?_⟩
  · have t := sum_le_sum (s := S) fun x _ => (localBound x).1
    rw [← Nat.cast_sum, sum_add_distrib, bal, sum_const, nsmul_eq_mul, mul_one] at t
    have sc : S.card = B := by simp [S, Nat.card_Icc]
    omega
  · let Q := fun x => D x + (if w n = x then (1:ℤ) else 0) +
        (if x ∈ S \ T then (1:ℤ) else 0)
    have total : ∑ x ∈ S, Q x ≤ ((S \ T).card : ℤ) + 1 := by
      have sub : S.filter (fun x => x ∈ S \ T) = S \ T := by
        ext x
        simp only [mem_filter, mem_sdiff]
        tauto
      dsimp only [Q]
      rw [sum_add_distrib, sum_add_distrib, bal, sum_ite_eq, sum_boole, sub]
      split <;> omega
    have pos (x : ℕ) (hx : x ∈ S) : max (D x) 0 ≤ Q x := by
      have h := (localBound x).1
      by_cases ht : x ∈ T
      · have g := (localBound x).2 ht
        dsimp only [Q]
        split_ifs at g ⊢ <;> omega
      · dsimp only [Q]
        rw [if_pos (mem_sdiff.mpr ⟨hx,ht⟩)]
        split <;> omega
    refine ⟨(sum_le_sum pos).trans total, ?_⟩
    have part : (∑ x ∈ T, (G x : ℤ)) ≤ ∑ x ∈ S, Q x := by
      have sub : T ⊆ S := filter_subset _ _
      rw [← sum_sdiff sub]
      refine le_add_of_nonneg_of_le (sum_nonneg fun x hx =>
        (le_max_right _ _).trans (pos x (mem_sdiff.mp hx).1)) ?_
      apply sum_le_sum
      intro x hx
      exact ((localBound x).2 hx).trans (le_add_of_nonneg_right (by split <;> omega))
    have ans := part.trans total
    rw [← Nat.cast_sum] at ans
    exact_mod_cast ans

end GreedyBudget

theorem OMA.solution : OMA.R_oeis_a067992_R4.H4 := GreedyBudget.budgets
