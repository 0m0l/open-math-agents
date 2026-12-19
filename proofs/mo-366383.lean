import OMAStatements.S_mo_366383
import Mathlib

/-!
Original Lean 4 proof of MathOverflow 366383 (Stanley):
For every `n ≥ 2`, the number of loopless digraphs on `Fin n` without isolated vertices having
a unique Eulerian tour (up to cyclic shift) is `(n - 1)! * catalan n / 2 = (2n - 1).descFactorial (n - 2)`.

Proof architecture (combinatorial bijection with non-crossing double-occurrence words):
1. Arithmetic identity: `(n - 1)! * catalan n / 2 = (2 * n - 1).descFactorial (n - 2)` for `n ≥ 2`.
2. `GoodList V`: lists over a finite type `V` in which every `v : V` occurs exactly twice and no
   two distinct letters interleave (`i₁ < j₁ < i₂ < j₂` with `w[i₁]=w[i₂]`, `w[j₁]=w[j₂]`).
   By strong induction on `Fintype.card V` via splitting `w = v :: w₁ ++ v :: w₂` and `catalan_succ`,
   `Nat.card (GoodList V) = (Fintype.card V)! * catalan (Fintype.card V)`.
3. Cyclic rotation preserves `GoodList V`, and for `Fintype.card V ≥ 2` every `w : GoodList V` has
   all `2 * Fintype.card V` cyclic rotations pairwise distinct.
4. `toDigraph w` has a unique Eulerian tour (proved by induction on `Fintype.card V ≥ 2` using an
   adjacent equal pair `v :: v :: rest` to contract a degree-1 vertex or strip an attached 2-cycle).
5. Conversely, any `G ∈ Counted (Fin n)` has every vertex of out-degree 1 or 2 (otherwise swapping
   return loops at a degree-≥3 vertex produces a second tour), and doubling degree-1 vertices along
   the unique tour yields a `GoodList (Fin n)` (non-crossing, otherwise swapping alternating arcs
   between interleaving degree-2 vertices produces a second tour) unique up to cyclic rotation.
   Hence `GoodList (Fin n) ≃ Counted (Fin n) × Fin (2 * n)`.

Prior work: Combinatorial bijection with valid labeled parenthesis arrangements described on
MathOverflow 366383 (https://mathoverflow.net/questions/366383, posed by Richard Stanley).
-/

namespace MO366383Proof

open Nat OMA.S_mo_366383

/-! ### Section 1: Closed-form arithmetic identity -/

private lemma descFactorial_mul_factorial_eq (m k : ℕ) (h : k ≤ m) :
    m.descFactorial k * (m - k)! = m ! := by
  have h1 := Nat.choose_mul_factorial_mul_factorial h
  rw [Nat.choose_eq_descFactorial_div_factorial] at h1
  have hdvd : k ! ∣ m.descFactorial k := Nat.factorial_dvd_descFactorial m k
  have h2 : m.descFactorial k / k ! * k ! = m.descFactorial k := Nat.div_mul_cancel hdvd
  calc
    m.descFactorial k * (m - k)! = (m.descFactorial k / k ! * k !) * (m - k)! := by rw [h2]
    _ = m ! := h1

private lemma closed_form_eq (n : ℕ) (hn : 2 ≤ n) :
    (n - 1)! * catalan n / 2 = (2 * n - 1).descFactorial (n - 2) := by
  have hcat : (n + 1) * catalan n = (2 * n).choose n := by
    rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n),
      Nat.centralBinom_eq_two_mul_choose]
  have hch : (2 * n).choose n * (n ! * n !) = (2 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    simpa [show 2 * n - n = n by omega, mul_assoc] using h
  have hn1 : n ! = n * (n - 1)! := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have h2n : (2 * n)! = (2 * n) * (2 * n - 1)! := by
    cases h : 2 * n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hdesc : (2 * n - 1).descFactorial (n - 2) * (n + 1)! = (2 * n - 1)! := by
    have h := descFactorial_mul_factorial_eq (2 * n - 1) (n - 2) (by omega)
    simpa [show 2 * n - 1 - (n - 2) = n + 1 by omega] using h
  have hmul : (n + 1)! * n * ((n - 1)! * catalan n) =
      (n + 1)! * n * (2 * (2 * n - 1).descFactorial (n - 2)) := by
    calc
      (n + 1)! * n * ((n - 1)! * catalan n)
          = (n + 1) * catalan n * (n ! * (n * (n - 1)!)) := by
              rw [Nat.factorial_succ]; ring
      _ = (2 * n).choose n * (n ! * n !) := by rw [hcat, ← hn1]
      _ = (2 * n)! := hch
      _ = (2 * n) * (2 * n - 1)! := h2n
      _ = (2 * n) * ((2 * n - 1).descFactorial (n - 2) * (n + 1)!) := by rw [← hdesc]
      _ = (n + 1)! * n * (2 * (2 * n - 1).descFactorial (n - 2)) := by ring
  have hpos : 0 < (n + 1)! * n := mul_pos (Nat.factorial_pos _) (by omega)
  have heq : (n - 1)! * catalan n = 2 * (2 * n - 1).descFactorial (n - 2) :=
    Nat.eq_of_mul_eq_mul_left hpos hmul
  rw [heq, Nat.mul_div_cancel_left _ (by omega)]

/-! ### Section 2: Non-crossing double-occurrence lists `GoodList V` -/

private def NonCrossing {α : Type*} (w : List α) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : ℕ, i₁ < j₁ → j₁ < i₂ → i₂ < j₂ →
    ∀ h₁ : i₁ < w.length, ∀ h₂ : j₁ < w.length, ∀ h₃ : i₂ < w.length, ∀ h₄ : j₂ < w.length,
    w[i₁]'h₁ = w[i₂]'h₃ → w[j₁]'h₂ = w[j₂]'h₄ → False

private abbrev GoodList (V : Type*) [BEq V] : Type _ :=
  {w : List V // (∀ v : V, w.count v = 2) ∧ NonCrossing w}

private lemma length_eq_sum_count {V : Type*} [Fintype V] [DecidableEq V] (w : List V) :
    w.length = ∑ v : V, w.count v := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.count_cons, ih]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ v : V, if a == v then 1 else 0) = 1 := by
      simp [beq_iff_eq]
    omega

private lemma card_filter_fin_eq_countP {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter (fun i : Fin l.length => p (l[i.1]'i.2) = true)).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, ← ih]
    simp only [Finset.card_filter, List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, add_comm]
    congr 1

private lemma card_filter_fin_eq_countP_finRange (n : ℕ) (p : Fin n → Bool) :
    (Finset.univ.filter (fun i : Fin n => p i = true)).card = (List.finRange n).countP p := by
  rw [← card_filter_fin_eq_countP]
  refine Finset.card_bij (fun i _ => i.cast List.length_finRange.symm)
    (fun i hi => by simpa using hi)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg (@Fin.val (List.finRange n).length) h))
    (fun j hj => ⟨j.cast List.length_finRange, by simpa using hj, by simp⟩)

private lemma card_filter_fin_eq_count {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (v : α) :
    (Finset.univ.filter (fun i : Fin l.length => (l[i.1]'i.2 == v) = true)).card = l.count v := by
  rw [List.count_eq_countP]
  exact card_filter_fin_eq_countP l (fun x => x == v)

private lemma goodList_length {V : Type*} [Fintype V] [DecidableEq V] [BEq V] [LawfulBEq V]
    (w : GoodList V) :
    w.1.length = 2 * Fintype.card V := by
  have hcnt : ∀ v : V, @List.count V instBEqOfDecidableEq v w.1 = 2 := by
    intro v
    have h := w.2.1 v
    have heq : (@List.count V _ v w.1) = (@List.count V instBEqOfDecidableEq v w.1) := by
      simp only [List.count_eq_countP]
      congr 1; ext x; simp
    omega
  rw [length_eq_sum_count]
  simp [hcnt, mul_comm]

private lemma goodList_finite (V : Type*) [Fintype V] [DecidableEq V] [BEq V] [LawfulBEq V] :
    Finite (GoodList V) := by
  let f : GoodList V → (Fin (2 * Fintype.card V) → V) := fun w i =>
    w.1[i.val]'(by rw [goodList_length]; exact i.isLt)
  have hf : Function.Injective f := by
    intro w₁ w₂ h
    apply Subtype.ext
    apply List.ext_getElem
    · rw [goodList_length, goodList_length]
    · intro i hi₁ hi₂
      have := congrFun h ⟨i, by rw [← goodList_length w₁]; exact hi₁⟩
      exact this
  exact Finite.of_injective f hf

private lemma nonCrossing_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {w : List α} : NonCrossing (w.map f) ↔ NonCrossing w := by
  constructor
  · intro h i₁ j₁ i₂ j₂ h12 h23 h34 hi₁ hj₁ hi₂ hj₂ heq₁ heq₂
    refine h i₁ j₁ i₂ j₂ h12 h23 h34 (by simpa using hi₁) (by simpa using hj₁)
      (by simpa using hi₂) (by simpa using hj₂) ?_ ?_
    · simpa using congrArg f heq₁
    · simpa using congrArg f heq₂
  · intro h i₁ j₁ i₂ j₂ h12 h23 h34 hi₁ hj₁ hi₂ hj₂ heq₁ heq₂
    simp only [List.length_map] at hi₁ hj₁ hi₂ hj₂
    simp only [List.getElem_map] at heq₁ heq₂
    exact h i₁ j₁ i₂ j₂ h12 h23 h34 hi₁ hj₁ hi₂ hj₂ (hf heq₁) (hf heq₂)

private lemma nonCrossing_sublist_append {α : Type*} {a b c : List α}
    (h : NonCrossing (a ++ b ++ c)) : NonCrossing b := by
  intro i₁ j₁ i₂ j₂ h12 h23 h34 hi₁ hj₁ hi₂ hj₂ heq₁ heq₂
  have hl : ∀ k (hk : k < b.length), (a ++ b ++ c)[a.length + k]'(by simp; omega) = b[k]'hk := by
    intro k hk
    simp only [List.append_assoc, List.getElem_append_right (show a.length ≤ a.length + k by omega),
      Nat.add_sub_cancel_left, List.getElem_append_left hk]
  refine h (a.length + i₁) (a.length + j₁) (a.length + i₂) (a.length + j₂)
    (by omega) (by omega) (by omega) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) ?_ ?_
  · rw [hl i₁ hi₁, hl i₂ hi₂, heq₁]
  · rw [hl j₁ hj₁, hl j₂ hj₂, heq₂]

private lemma list_split_unique_mem {α : Type*} [BEq α] [LawfulBEq α] {v : α} {l : List α}
    (h : l.count v = 1) :
    ∃ p : List α × List α, l = p.1 ++ v :: p.2 ∧ ∀ q : List α × List α, l = q.1 ++ v :: q.2 → q = p := by
  have hmem : v ∈ l := List.count_pos_iff.mp (by omega)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  refine ⟨(l₁, l₂), hl, ?_⟩
  rintro ⟨m₁, m₂⟩ hm
  dsimp only at hm
  have hv₁ : v ∉ l₁ := by
    intro hc
    have hc1 : 1 ≤ l₁.count v := List.count_pos_iff.mpr hc
    have hcnt : l.count v = l₁.count v + (1 + l₂.count v) := by
      rw [hl, List.count_append, List.count_cons_self]; omega
    omega
  have hv₂ : v ∉ m₁ := by
    intro hc
    have hc1 : 1 ≤ m₁.count v := List.count_pos_iff.mpr hc
    have hcnt : l.count v = m₁.count v + (1 + m₂.count v) := by
      rw [hm, List.count_append, List.count_cons_self]; omega
    omega
  have happ : l₁ ++ v :: l₂ = m₁ ++ v :: m₂ := by rw [← hl, ← hm]
  have hlen : l₁.length = m₁.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget : (l₁ ++ v :: l₂)[l₁.length]'(by simp) = (m₁ ++ v :: m₂)[l₁.length]'(by simp; omega) := by
        simp only [happ]
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        List.getElem_append_left hlt] at hget
      exact hv₂ (hget ▸ List.getElem_mem hlt)
    · have hget : (l₁ ++ v :: l₂)[m₁.length]'(by simp; omega) = (m₁ ++ v :: m₂)[m₁.length]'(by simp) := by
        simp only [happ]
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        List.getElem_append_left hgt] at hget
      exact hv₁ (hget.symm ▸ List.getElem_mem hgt)
  obtain ⟨rfl, htail⟩ := List.append_inj happ hlen
  exact Prod.ext rfl (List.cons.inj htail).2.symm

private lemma goodList_split_disjoint {V : Type*} {v : V} {w₁ w₂ : List V}
    (hnc : NonCrossing (v :: (w₁ ++ v :: w₂))) :
    ∀ u, u ∈ w₁ → u ∈ w₂ → False := by
  intro u hu₁ hu₂
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu₁
  obtain ⟨j, hj, heqj⟩ := List.getElem_of_mem hu₂
  have hw := v :: (w₁ ++ v :: w₂)
  refine hnc 0 (i + 1) (w₁.length + 1) (w₁.length + 2 + j)
    (by omega) (by omega) (by omega) (by simp) (by simp; omega) (by simp) (by simp; omega) ?_ ?_
  · simp [List.getElem_append_right le_rfl]
  · have hrhs : (v :: (w₁ ++ v :: w₂))[w₁.length + 2 + j]'(by simp; omega) = w₂[j]'hj := by
      have hidx : w₁.length + 2 + j = (w₁.length + (j + 1)) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ, List.getElem_append_right (show w₁.length ≤ w₁.length + (j + 1) by omega),
        Nat.add_sub_cancel_left]
    rw [hrhs]
    simp only [List.getElem_cons_succ, List.getElem_append_left hi]
    exact heqj.symm

private lemma nonCrossing_combine {V : Type*} [DecidableEq V] {v : V} {w₁ w₂ : List V}
    (hv₁ : v ∉ w₁) (hv₂ : v ∉ w₂) (hdisj : ∀ u, u ∈ w₁ → u ∈ w₂ → False)
    (hnc₁ : NonCrossing w₁) (hnc₂ : NonCrossing w₂) :
    NonCrossing (v :: (w₁ ++ v :: w₂)) := by
  intro i₁ j₁ i₂ j₂ h12 h23 h34 hi₁ hj₁ hi₂ hj₂ heq₁ heq₂
  set m := w₁.length + 1
  have hval : ∀ k (hk : k < (v :: (w₁ ++ v :: w₂)).length),
      (k = 0 ∧ (v :: (w₁ ++ v :: w₂))[k]'hk = v) ∨
      (k = m ∧ (v :: (w₁ ++ v :: w₂))[k]'hk = v) ∨
      (0 < k ∧ k < m ∧ (v :: (w₁ ++ v :: w₂))[k]'hk ∈ w₁) ∨
      (m < k ∧ (v :: (w₁ ++ v :: w₂))[k]'hk ∈ w₂) := by
    intro k hk
    by_cases hk0 : k = 0
    · left; exact ⟨hk0, by subst hk0; rfl⟩
    · right
      by_cases hkm : k = m
      · left; exact ⟨hkm, by subst hkm; simp [m, List.getElem_append_right le_rfl]⟩
      · right
        by_cases hlt : k < m
        · left
          refine ⟨by omega, hlt, ?_⟩
          have hk' : k - 1 < w₁.length := by omega
          have : (v :: (w₁ ++ v :: w₂))[k]'hk = w₁[k - 1]'hk' := by
            cases k with
            | zero => omega
            | succ k' =>
              simp only [List.getElem_cons_succ]
              exact List.getElem_append_left (by omega)
          rw [this]; exact List.getElem_mem hk'
        · right
          refine ⟨by omega, ?_⟩
          have hk' : k - m - 1 < w₂.length := by simp at hk; omega
          have : (v :: (w₁ ++ v :: w₂))[k]'hk = w₂[k - m - 1]'hk' := by
            have h1 : (v :: (w₁ ++ v :: w₂))[k]'hk =
                (v :: (w₁ ++ v :: w₂))[(w₁.length + ((k - m - 1) + 1)) + 1]'(by simp; omega) := by
              congr 1; omega
            rw [h1]
            simp only [List.getElem_cons_succ,
              List.getElem_append_right (show w₁.length ≤ w₁.length + ((k - m - 1) + 1) by omega),
              Nat.add_sub_cancel_left]
          rw [this]; exact List.getElem_mem hk'
  have hsame : ∀ a b (ha : a < (v :: (w₁ ++ v :: w₂)).length) (hb : b < (v :: (w₁ ++ v :: w₂)).length),
      a < b → (v :: (w₁ ++ v :: w₂))[a]'ha = (v :: (w₁ ++ v :: w₂))[b]'hb →
      (a = 0 ∧ b = m) ∨ (0 < a ∧ b < m) ∨ (m < a ∧ m < b) := by
    intro a b ha hb hab heq
    rcases hval a ha with ⟨rfl, hva⟩ | ⟨rfl, hva⟩ | ⟨ha1, ha2, hma⟩ | ⟨ha1, hma⟩
    · rcases hval b hb with ⟨rfl, hvb⟩ | ⟨rfl, hvb⟩ | ⟨hb1, hb2, hmb⟩ | ⟨hb1, hmb⟩
      · omega
      · left; exact ⟨rfl, rfl⟩
      · rw [hva] at heq; exact (hv₁ (heq ▸ hmb)).elim
      · rw [hva] at heq; exact (hv₂ (heq ▸ hmb)).elim
    · rcases hval b hb with ⟨rfl, hvb⟩ | ⟨rfl, hvb⟩ | ⟨hb1, hb2, hmb⟩ | ⟨hb1, hmb⟩
      · omega
      · omega
      · omega
      · rw [hva] at heq; exact (hv₂ (heq ▸ hmb)).elim
    · rcases hval b hb with ⟨rfl, hvb⟩ | ⟨rfl, hvb⟩ | ⟨hb1, hb2, hmb⟩ | ⟨hb1, hmb⟩
      · omega
      · rw [hvb] at heq; exact (hv₁ (heq.symm ▸ hma)).elim
      · right; left; exact ⟨ha1, hb2⟩
      · exact (hdisj _ hma (heq ▸ hmb)).elim
    · rcases hval b hb with ⟨rfl, hvb⟩ | ⟨rfl, hvb⟩ | ⟨hb1, hb2, hmb⟩ | ⟨hb1, hmb⟩
      · omega
      · omega
      · omega
      · right; right; exact ⟨ha1, hb1⟩
  rcases hsame i₁ i₂ hi₁ hi₂ (by omega) heq₁ with ⟨rfl, rfl⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
  rcases hsame j₁ j₂ hj₁ hj₂ (by omega) heq₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  all_goals try omega
  · -- all four in w₁
    have hget : ∀ k (hk1 : 0 < k) (hk2 : k < m),
        (v :: (w₁ ++ v :: w₂))[k]'(by simp; omega) = w₁[k - 1]'(by omega) := by
      intro k hk1 hk2
      cases k with
      | zero => omega
      | succ k' => simp [List.getElem_append_left (show k' < w₁.length by omega)]
    refine hnc₁ (i₁ - 1) (j₁ - 1) (i₂ - 1) (j₂ - 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [← hget i₁ h1a (by omega), ← hget i₂ (by omega) h1b]; exact heq₁
    · rw [← hget j₁ (by omega) (by omega), ← hget j₂ (by omega) h2b]; exact heq₂
  · -- all four in w₂
    have hget : ∀ k (hk1 : m < k) (hk2 : k < (v :: (w₁ ++ v :: w₂)).length),
        (v :: (w₁ ++ v :: w₂))[k]'hk2 = w₂[k - m - 1]'(by simp at hk2; omega) := by
      intro k hk1 hk2
      have h1 : (v :: (w₁ ++ v :: w₂))[k]'hk2 =
          (v :: (w₁ ++ v :: w₂))[(w₁.length + ((k - m - 1) + 1)) + 1]'(by simp at hk2 ⊢; omega) := by
        congr 1; omega
      rw [h1]
      simp only [List.getElem_cons_succ,
        List.getElem_append_right (show w₁.length ≤ w₁.length + ((k - m - 1) + 1) by omega),
        Nat.add_sub_cancel_left]
    refine hnc₂ (i₁ - m - 1) (j₁ - m - 1) (i₂ - m - 1) (j₂ - m - 1) (by omega) (by omega) (by omega)
      (by simp at hi₁; omega) (by simp at hj₁; omega) (by simp at hi₂; omega) (by simp at hj₂; omega) ?_ ?_
    · rw [← hget i₁ h1a hi₁, ← hget i₂ h1b hi₂]; exact heq₁
    · rw [← hget j₁ (by omega) hj₁, ← hget j₂ h2b hj₂]; exact heq₂

private lemma card_goodList_aux : ∀ m : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] [BEq V] [LawfulBEq V],
    Fintype.card V = m → Nat.card (GoodList V) = m ! * catalan m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ _ _ hcard
    cases m with
    | zero =>
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      have huniq : Unique (GoodList V) :=
        { default := ⟨[], fun v => isEmptyElim v, fun _ _ _ _ _ _ _ _ _ _ h4 _ _ => by simp at h4⟩
          uniq := fun w => by
            apply Subtype.ext
            have hl := goodList_length w
            rw [hcard] at hl
            exact List.eq_nil_of_length_eq_zero hl }
      simp
    | succ k =>
      let T := Σ (v : V), Σ (S : {S : Finset V // v ∉ S}),
        GoodList {u : V // u ∈ S.1} × GoodList {u : V // u ≠ v ∧ u ∉ S.1}
      let g : T → GoodList V := fun ⟨v, ⟨S, hvS⟩, a, b⟩ => by
        let l₁ : List V := a.1.map Subtype.val
        let l₂ : List V := b.1.map Subtype.val
        have hv₁ : v ∉ l₁ := by
          simp only [l₁, List.mem_map, not_exists, not_and]
          intro x _ hx; exact hvS (hx ▸ x.2)
        have hv₂ : v ∉ l₂ := by
          simp only [l₂, List.mem_map, not_exists, not_and]
          intro x _ hx; exact x.2.1 hx
        have hdisj : ∀ u, u ∈ l₁ → u ∈ l₂ → False := by
          intro u h1 h2
          simp only [l₁, l₂, List.mem_map] at h1 h2
          rcases h1 with ⟨x, _, rfl⟩
          rcases h2 with ⟨y, _, hy⟩
          exact y.2.2 (hy ▸ x.2)
        have hcnt : ∀ u : V, (v :: (l₁ ++ v :: l₂)).count u = 2 := by
          intro u
          by_cases huv : u = v
          · subst huv
            rw [List.count_cons_self, List.count_append, List.count_cons_self,
              List.count_eq_zero.mpr hv₁, List.count_eq_zero.mpr hv₂]
          · rw [List.count_cons_of_ne (Ne.symm huv), List.count_append,
              List.count_cons_of_ne (Ne.symm huv)]
            by_cases huS : u ∈ S
            · have h2 : u ∉ l₂ := by
                simp only [l₂, List.mem_map, not_exists, not_and]
                intro y _ hy; exact y.2.2 (hy ▸ huS)
              rw [List.count_eq_zero.mpr h2, add_zero]
              have h1 : l₁.count u = a.1.count ⟨u, huS⟩ := by
                simpa [l₁] using List.count_map_of_injective a.1 Subtype.val Subtype.val_injective ⟨u, huS⟩
              rw [h1, a.2.1]
            · have h1 : u ∉ l₁ := by
                simp only [l₁, List.mem_map, not_exists, not_and]
                intro x _ hx; exact huS (hx ▸ x.2)
              rw [List.count_eq_zero.mpr h1, zero_add]
              have h2 : l₂.count u = b.1.count ⟨u, huv, huS⟩ := by
                simpa [l₂] using List.count_map_of_injective b.1 Subtype.val Subtype.val_injective ⟨u, huv, huS⟩
              rw [h2, b.2.1]
        have hnc : NonCrossing (v :: (l₁ ++ v :: l₂)) :=
          nonCrossing_combine hv₁ hv₂ hdisj
            ((nonCrossing_map_injective Subtype.val_injective).mpr a.2.2)
            ((nonCrossing_map_injective Subtype.val_injective).mpr b.2.2)
        exact ⟨v :: (l₁ ++ v :: l₂), hcnt, hnc⟩
      have hg_bij : Function.Bijective g := by
        refine ⟨?_, ?_⟩
        · rintro ⟨v₁, ⟨S₁, hvS₁⟩, a₁, b₁⟩ ⟨v₂, ⟨S₂, hvS₂⟩, a₂, b₂⟩ heq
          have hlist : v₁ :: (a₁.1.map Subtype.val ++ v₁ :: b₁.1.map Subtype.val) =
              v₂ :: (a₂.1.map Subtype.val ++ v₂ :: b₂.1.map Subtype.val) := congrArg Subtype.val heq
          obtain ⟨hv, htail⟩ := List.cons.inj hlist
          subst hv
          set l₁ := a₁.1.map Subtype.val
          set l₂ := b₁.1.map Subtype.val
          set l₁' := a₂.1.map Subtype.val
          set l₂' := b₂.1.map Subtype.val
          have hv₁ : v₁ ∉ l₁ := by
            simp only [l₁, List.mem_map, not_exists, not_and]
            intro x _ hx; exact hvS₁ (hx ▸ x.2)
          have hv₂ : v₁ ∉ l₂ := by
            simp only [l₂, List.mem_map, not_exists, not_and]
            intro x _ hx; exact x.2.1 hx
          have hcnt1 : (l₁ ++ v₁ :: l₂).count v₁ = 1 := by
            rw [List.count_append, List.count_cons_self, List.count_eq_zero.mpr hv₁,
              List.count_eq_zero.mpr hv₂]
          obtain ⟨p, hp, huniq⟩ := list_split_unique_mem hcnt1
          have hp1 : (l₁, l₂) = p := huniq (l₁, l₂) rfl
          have hp2 : (l₁', l₂') = p := huniq (l₁', l₂') htail
          have hpair : (l₁, l₂) = (l₁', l₂') := hp1.trans hp2.symm
          have hl1 : l₁ = l₁' := congrArg Prod.fst hpair
          have hl2 : l₂ = l₂' := congrArg Prod.snd hpair
          have htoFin : ∀ (S : Finset V) (a : GoodList {u : V // u ∈ S}), (a.1.map Subtype.val).toFinset = S := by
            intro S a
            ext u
            simp only [List.mem_toFinset, List.mem_map]
            constructor
            · rintro ⟨x, _, rfl⟩; exact x.2
            · intro hu
              exact ⟨⟨u, hu⟩, List.count_pos_iff.mp (by rw [a.2.1]; omega), rfl⟩
          have hS : S₁ = S₂ := by
            rw [← htoFin S₁ a₁, ← htoFin S₂ a₂]
            exact congrArg List.toFinset hl1
          subst hS
          have ha : a₁ = a₂ := Subtype.ext (List.map_injective_iff.mpr Subtype.val_injective hl1)
          have hb : b₁ = b₂ := Subtype.ext (List.map_injective_iff.mpr Subtype.val_injective hl2)
          subst ha; subst hb; rfl
        · rintro ⟨wl, hw_cnt, hw_nc⟩
          cases wl with
          | nil =>
            have hl := goodList_length ⟨[], hw_cnt, hw_nc⟩
            rw [hcard] at hl; simp at hl
          | cons v rest =>
            have hcnt_rest : rest.count v = 1 := by
              have hc := hw_cnt v
              rw [List.count_cons_self] at hc; omega
            obtain ⟨⟨p₁, p₂⟩, hp, _⟩ := list_split_unique_mem hcnt_rest
            dsimp only at hp
            have hnc_v : NonCrossing (v :: (p₁ ++ v :: p₂)) := by
              rw [← hp]; exact hw_nc
            have hv1 : v ∉ p₁ := by
              intro hm
              have hc1 : 1 ≤ p₁.count v := List.count_pos_iff.mpr hm
              have : rest.count v = p₁.count v + (1 + p₂.count v) := by
                rw [hp, List.count_append, List.count_cons_self]; omega
              omega
            have hv2 : v ∉ p₂ := by
              intro hm
              have hc1 : 1 ≤ p₂.count v := List.count_pos_iff.mpr hm
              have : rest.count v = p₁.count v + (1 + p₂.count v) := by
                rw [hp, List.count_append, List.count_cons_self]; omega
              omega
            have hdisj : ∀ u, u ∈ p₁ → u ∈ p₂ → False := goodList_split_disjoint hnc_v
            let S : Finset V := p₁.toFinset
            have hvS : v ∉ S := by simpa [S] using hv1
            let w₁ : List {u : V // u ∈ S} :=
              p₁.pmap Subtype.mk (fun a ha => by simpa [S] using ha)
            let w₂ : List {u : V // u ≠ v ∧ u ∉ S} :=
              p₂.pmap Subtype.mk (fun a ha => ⟨fun h => hv2 (h ▸ ha), fun h => hdisj a (by simpa [S] using h) ha⟩)
            have hw₁_map : w₁.map Subtype.val = p₁ := by
              apply List.ext_getElem <;> simp [w₁]
            have hw₂_map : w₂.map Subtype.val = p₂ := by
              apply List.ext_getElem <;> simp [w₂]
            have hw₁_cnt : ∀ u : {u : V // u ∈ S}, w₁.count u = 2 := by
              intro u
              have hu1 : u.1 ∈ p₁ := List.mem_toFinset.mp u.2
              have hu2 : u.1 ∉ p₂ := fun hm => hdisj u.1 hu1 hm
              have huv : u.1 ≠ v := fun h => hv1 (h ▸ hu1)
              have htot := hw_cnt u.1
              rw [hp, List.count_cons_of_ne huv.symm, List.count_append,
                List.count_cons_of_ne huv.symm, List.count_eq_zero.mpr hu2, add_zero] at htot
              rw [← List.count_map_of_injective w₁ Subtype.val Subtype.val_injective u, hw₁_map]
              exact htot
            have hw₂_cnt : ∀ u : {u : V // u ≠ v ∧ u ∉ S}, w₂.count u = 2 := by
              intro u
              have hu1 : u.1 ∉ p₁ := fun hm => u.2.2 (List.mem_toFinset.mpr hm)
              have htot := hw_cnt u.1
              rw [hp, List.count_cons_of_ne u.2.1.symm, List.count_append,
                List.count_cons_of_ne u.2.1.symm, List.count_eq_zero.mpr hu1, zero_add] at htot
              rw [← List.count_map_of_injective w₂ Subtype.val Subtype.val_injective u, hw₂_map]
              exact htot
            have hw₁_nc : NonCrossing w₁ := by
              rw [← nonCrossing_map_injective Subtype.val_injective, hw₁_map]
              exact nonCrossing_sublist_append (a := [v]) (c := v :: p₂) (by simpa using hnc_v)
            have hw₂_nc : NonCrossing w₂ := by
              rw [← nonCrossing_map_injective Subtype.val_injective, hw₂_map]
              exact nonCrossing_sublist_append (a := v :: p₁ ++ [v]) (c := []) (by simpa using hnc_v)
            refine ⟨⟨v, ⟨S, hvS⟩, ⟨w₁, hw₁_cnt, hw₁_nc⟩, ⟨w₂, hw₂_cnt, hw₂_nc⟩⟩, ?_⟩
            apply Subtype.ext
            show v :: (w₁.map Subtype.val ++ v :: w₂.map Subtype.val) = v :: rest
            rw [hw₁_map, hw₂_map, ← hp]
      have e : GoodList V ≃ T := (Equiv.ofBijective g hg_bij).symm
      have : ∀ v : V, ∀ S : {S : Finset V // v ∉ S},
          Finite (GoodList {u : V // u ∈ S.1} × GoodList {u : V // u ≠ v ∧ u ∉ S.1}) := by
        intro v S
        have := goodList_finite {u : V // u ∈ S.1}
        have := goodList_finite {u : V // u ≠ v ∧ u ∉ S.1}
        infer_instance
      have : ∀ v : V, Finite (Σ S : {S : Finset V // v ∉ S},
          GoodList {u : V // u ∈ S.1} × GoodList {u : V // u ≠ v ∧ u ∉ S.1}) := fun _ => inferInstance
      rw [Nat.card_congr e, Nat.card_sigma]
      have hterm : ∀ v : V,
          Nat.card (Σ S : {S : Finset V // v ∉ S},
            GoodList {u : V // u ∈ S.1} × GoodList {u : V // u ≠ v ∧ u ∉ S.1}) =
          k ! * catalan (k + 1) := by
        intro v
        rw [Nat.card_sigma]
        let U : Finset V := Finset.univ.erase v
        have hU : U.card = k := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]; omega
        have hsum_eq :
            (∑ S : {S : Finset V // v ∉ S},
              Nat.card (GoodList {u : V // u ∈ S.1} × GoodList {u : V // u ≠ v ∧ u ∉ S.1})) =
            ∑ S ∈ U.powerset,
              (S.card ! * catalan S.card) * ((k - S.card)! * catalan (k - S.card)) := by
          refine Finset.sum_bij (fun S _ => S.1) ?_ ?_ ?_ ?_
          · intro S _
            rw [Finset.mem_powerset]
            intro u hu
            exact Finset.mem_erase.mpr ⟨fun h => S.2 (h ▸ hu), Finset.mem_univ u⟩
          · intro S₁ _ S₂ _ h; exact Subtype.ext h
          · intro S hS
            have hvS : v ∉ S := fun hv => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hv)).1 rfl
            exact ⟨⟨S, hvS⟩, Finset.mem_univ _, rfl⟩
          · intro S _
            have hSsub : S.1 ⊆ U := fun u hu => Finset.mem_erase.mpr ⟨fun h => S.2 (h ▸ hu), Finset.mem_univ u⟩
            have hScard : S.1.card ≤ k := by rw [← hU]; exact Finset.card_le_card hSsub
            have hcard1 : Fintype.card {u : V // u ∈ S.1} = S.1.card := Fintype.card_coe S.1
            have hcard2 : Fintype.card {u : V // u ≠ v ∧ u ∉ S.1} = k - S.1.card := by
              have heqset : {u : V // u ≠ v ∧ u ∉ S.1} ≃ {u : V // u ∈ U \ S.1} :=
                { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩, x.2.2⟩⟩
                  invFun := fun x => ⟨x.1, (Finset.mem_erase.mp (Finset.mem_sdiff.mp x.2).1).1, (Finset.mem_sdiff.mp x.2).2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [Fintype.card_congr heqset, Fintype.card_coe, Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hU]
            rw [Nat.card_prod, ih S.1.card (by omega) _ hcard1, ih (k - S.1.card) (by omega) _ hcard2]
        rw [hsum_eq]
        have hfib :
            (∑ S ∈ U.powerset, (S.card ! * catalan S.card) * ((k - S.card)! * catalan (k - S.card))) =
            ∑ j : Fin (k + 1),
              ∑ S ∈ U.powersetCard j.1, (j.1 ! * catalan j.1) * ((k - j.1)! * catalan (k - j.1)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
            (g := fun S : Finset V => (⟨min S.card k, by omega⟩ : Fin (k + 1))) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hflt : U.powerset.filter (fun S => (⟨min S.card k, by omega⟩ : Fin (k + 1)) = j) =
              U.powersetCard j.1 := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, Fin.ext_iff]
            constructor
            · rintro ⟨hsub, hm⟩
              have hle : S.card ≤ k := by rw [← hU]; exact Finset.card_le_card hsub
              rw [Nat.min_eq_left hle] at hm
              exact ⟨hsub, hm⟩
            · rintro ⟨hsub, hcj⟩
              exact ⟨hsub, by rw [hcj, Nat.min_eq_left (by omega)]⟩
          rw [hflt]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [(Finset.mem_powersetCard.mp hS).2]
        rw [hfib]
        simp only [Finset.sum_const, Finset.card_powersetCard, hU, smul_eq_mul]
        calc
          ∑ j : Fin (k + 1), k.choose j.1 * (j.1 ! * catalan j.1 * ((k - j.1)! * catalan (k - j.1)))
              = ∑ j : Fin (k + 1), (k.choose j.1 * j.1 ! * (k - j.1)!) * (catalan j.1 * catalan (k - j.1)) := by
                  refine Finset.sum_congr rfl fun j _ => ?_; ring
          _ = ∑ j : Fin (k + 1), k ! * (catalan j.1 * catalan (k - j.1)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp j.2)]
          _ = k ! * ∑ j : Fin (k + 1), catalan j.1 * catalan (k - j.1) := by
                rw [← Finset.mul_sum]
          _ = k ! * catalan (k + 1) := by rw [← catalan_succ]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
      rw [Nat.factorial_succ, mul_assoc]

private lemma card_goodList (V : Type*) [Fintype V] [DecidableEq V] [BEq V] [LawfulBEq V] :
    Nat.card (GoodList V) = (Fintype.card V)! * catalan (Fintype.card V) :=
  card_goodList_aux (Fintype.card V) V rfl

/-! ### Section 3: Cyclic rotation invariance & distinctness of rotations -/

private lemma nonCrossing_rotate_one {α : Type*} {w : List α} (h : NonCrossing w) :
    NonCrossing (w.rotate 1) := by
  cases w with
  | nil => simpa using h
  | cons a t =>
    rw [List.rotate_cons_succ, List.rotate_zero]
    intro i₁ j₁ i₂ j₂ h12 h23 h34 hi₁ hj₁ hi₂ hj₂ heq₁ heq₂
    simp only [List.length_append, List.length_singleton] at hi₁ hj₁ hi₂ hj₂
    by_cases hlast : j₂ < t.length
    · refine h (i₁ + 1) (j₁ + 1) (i₂ + 1) (j₂ + 1) (by omega) (by omega) (by omega)
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) ?_ ?_
      · simpa [List.getElem_append_left (show i₁ < t.length by omega),
          List.getElem_append_left (show i₂ < t.length by omega)] using heq₁
      · simpa [List.getElem_append_left (show j₁ < t.length by omega),
          List.getElem_append_left hlast] using heq₂
    · have hj2eq : j₂ = t.length := by omega
      subst hj2eq
      refine h 0 (i₁ + 1) (j₁ + 1) (i₂ + 1) (by omega) (by omega) (by omega)
        (by simp) (by simp; omega) (by simp; omega) (by simp; omega) ?_ ?_
      · rw [List.getElem_append_left (by omega), List.getElem_append_right le_rfl] at heq₂
        simpa using heq₂.symm
      · simpa [List.getElem_append_left (show i₁ < t.length by omega),
          List.getElem_append_left (show i₂ < t.length by omega)] using heq₁

private lemma nonCrossing_rotate {α : Type*} {w : List α} (h : NonCrossing w) (k : ℕ) :
    NonCrossing (w.rotate k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show k + 1 = k + 1 from rfl, ← List.rotate_rotate]
    exact nonCrossing_rotate_one ih

private def rotateGood {V : Type*} [BEq V] [LawfulBEq V] (k : ℕ) (w : GoodList V) : GoodList V :=
  ⟨w.1.rotate k,
    fun v => by rw [List.Perm.count_eq (List.rotate_perm w.1 k)]; exact w.2.1 v,
    nonCrossing_rotate w.2.2 k⟩

private lemma rotateGood_add {V : Type*} [BEq V] [LawfulBEq V] (k₁ k₂ : ℕ) (w : GoodList V) :
    rotateGood k₁ (rotateGood k₂ w) = rotateGood (k₂ + k₁) w := by
  apply Subtype.ext
  exact List.rotate_rotate w.1 k₂ k₁

private lemma getElem_rotate {α : Type*} (l : List α) (k i : ℕ) (hi : i < (l.rotate k).length) :
    (l.rotate k)[i]'hi = l[(i + k) % l.length]'(by
      rw [List.length_rotate] at hi
      exact Nat.mod_lt _ (by omega)) := by
  rw [List.getElem_rotate]

private lemma rotate_eq_self_of_dvd_period {α : Type*} (l : List α) (k : ℕ)
    (h : l.rotate k = l) : l.rotate (Nat.gcd k l.length) = l := by
  by_cases hl : l.length = 0
  · simp [List.eq_nil_of_length_eq_zero hl]
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · have hmod : ∀ m : ℕ, l.rotate (m * k) = l := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.succ_mul, ← List.rotate_rotate, ih, h]
      have hbez : ∃ m q : ℕ, m * k = Nat.gcd k l.length + q * l.length := by
        let g := Nat.gcd k l.length
        have hg : (g : ℤ) = (k : ℤ) * Nat.gcdA k l.length + (l.length : ℤ) * Nat.gcdB k l.length :=
          Nat.gcd_eq_gcd_ab k l.length
        let t : ℤ := max 0 (-Nat.gcdA k l.length) + max 0 (Nat.gcdB k l.length) + 1
        let m' : ℤ := Nat.gcdA k l.length + t * (l.length : ℤ)
        let q' : ℤ := t * (k : ℤ) - Nat.gcdB k l.length
        have hm'_nn : 0 ≤ m' := by
          have ht1 : -Nat.gcdA k l.length ≤ t := by
            have := le_max_right (0 : ℤ) (-Nat.gcdA k l.length); omega
          have hl1 : (1 : ℤ) ≤ l.length := by omega
          have ht0 : 0 ≤ t := by
            have := le_max_left (0 : ℤ) (-Nat.gcdA k l.length)
            have := le_max_left (0 : ℤ) (Nat.gcdB k l.length); omega
          dsimp [m']; nlinarith
        have hq'_nn : 0 ≤ q' := by
          have ht2 : Nat.gcdB k l.length ≤ t := by
            have := le_max_right (0 : ℤ) (Nat.gcdB k l.length); omega
          have hk1 : (1 : ℤ) ≤ k := by omega
          have ht0 : 0 ≤ t := by
            have := le_max_left (0 : ℤ) (-Nat.gcdA k l.length)
            have := le_max_left (0 : ℤ) (Nat.gcdB k l.length); omega
          dsimp [q']; nlinarith
        exact ⟨m'.toNat, q'.toNat, by
          have hm'e : (m'.toNat : ℤ) = m' := Int.toNat_of_nonneg hm'_nn
          have hq'e : (q'.toNat : ℤ) = q' := Int.toNat_of_nonneg hq'_nn
          zify; rw [hm'e, hq'e]; dsimp [m', q']; linarith [hg]⟩
      obtain ⟨m, q, hmq⟩ := hbez
      have h1 := hmod m
      have h2 : l.rotate (m * k) = l.rotate (Nat.gcd k l.length) := by
        rw [← List.rotate_mod, hmq, Nat.add_mul_mod_self_right, List.rotate_mod]
      rw [h2] at h1
      exact h1

private lemma goodList_rotate_injective {V : Type*} [Fintype V] [DecidableEq V] [BEq V] [LawfulBEq V]
    (hn : 2 ≤ Fintype.card V) (w : GoodList V) :
    Function.Injective (fun k : Fin (2 * Fintype.card V) => rotateGood k.1 w) := by
  intro k₁ k₂ heq
  have hlen : w.1.length = 2 * Fintype.card V := goodList_length w
  suffices hzero : ∀ k : ℕ, 0 < k → k < 2 * Fintype.card V → w.1.rotate k ≠ w.1 by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hrot : w.1.rotate (k₂.1 - k₁.1) = w.1 := by
        have h1 : (w.1.rotate k₁.1).rotate (k₂.1 - k₁.1) = w.1.rotate k₂.1 := by
          rw [List.rotate_rotate, Nat.add_sub_cancel' (le_of_lt hlt)]
        have h2 : w.1.rotate k₁.1 = w.1.rotate k₂.1 := congrArg Subtype.val heq
        rw [h2] at h1
        have h3 := congrArg (fun l => l.rotate (w.1.length - k₂.1)) h1
        simp only [List.rotate_rotate] at h3
        have hk2 : k₂.1 < w.1.length := by rw [hlen]; exact k₂.2
        rw [show k₂.1 + (k₂.1 - k₁.1) + (w.1.length - k₂.1) = (k₂.1 - k₁.1) + w.1.length by omega,
          show k₂.1 + (w.1.length - k₂.1) = w.1.length by omega] at h3
        rw [← List.rotate_mod, Nat.add_mod_right, List.rotate_mod, List.rotate_length] at h3
        exact h3
      exact hzero (k₂.1 - k₁.1) (by omega) (by omega) hrot
    · have hrot : w.1.rotate (k₁.1 - k₂.1) = w.1 := by
        have h1 : (w.1.rotate k₂.1).rotate (k₁.1 - k₂.1) = w.1.rotate k₁.1 := by
          rw [List.rotate_rotate, Nat.add_sub_cancel' (le_of_lt hgt)]
        have h2 : w.1.rotate k₁.1 = w.1.rotate k₂.1 := congrArg Subtype.val heq
        rw [← h2] at h1
        have h3 := congrArg (fun l => l.rotate (w.1.length - k₁.1)) h1
        simp only [List.rotate_rotate] at h3
        have hk1 : k₁.1 < w.1.length := by rw [hlen]; exact k₁.2
        rw [show k₁.1 + (k₁.1 - k₂.1) + (w.1.length - k₁.1) = (k₁.1 - k₂.1) + w.1.length by omega,
          show k₁.1 + (w.1.length - k₁.1) = w.1.length by omega] at h3
        rw [← List.rotate_mod, Nat.add_mod_right, List.rotate_mod, List.rotate_length] at h3
        exact h3
      exact hzero (k₁.1 - k₂.1) (by omega) (by omega) hrot
  intro k hk0 hkl hrot
  have hd_rot : w.1.rotate (Nat.gcd k w.1.length) = w.1 := rotate_eq_self_of_dvd_period w.1 k hrot
  set d := Nat.gcd k w.1.length
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hk0
  have hd_le : d ≤ k := Nat.gcd_le_left _ hk0
  have hd_dvd : d ∣ w.1.length := Nat.gcd_dvd_right k w.1.length
  have hper : ∀ i (hi : i < w.1.length),
      w.1[(i + d) % w.1.length]'(Nat.mod_lt _ (by omega)) = w.1[i]'hi := by
    intro i hi
    have h1 : (w.1.rotate d)[i]'(by rw [List.length_rotate]; exact hi) = w.1[i]'hi := by
      simp only [hd_rot]
    rw [List.getElem_rotate] at h1
    exact h1
  have hper_mul : ∀ m (hm : m * d < w.1.length),
      w.1[m * d]'hm = w.1[0]'(by omega) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmd : m * d < w.1.length := by nlinarith
      have h1 := hper (m * d) hmd
      have hmod : (m * d + d) % w.1.length = (m + 1) * d := by
        rw [show m * d + d = (m + 1) * d by ring, Nat.mod_eq_of_lt hm]
      simp only [hmod] at h1
      exact h1.trans (ih hmd)
  have hq_le : w.1.length / d ≤ 2 := by
    let S : Finset (Fin w.1.length) :=
      (Finset.range (w.1.length / d)).attach.image fun j =>
        ⟨j.1 * d, by
          have hj : j.1 < w.1.length / d := Finset.mem_range.mp j.2
          have h1 : (j.1 + 1) * d ≤ (w.1.length / d) * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hj)
          have hmul : w.1.length / d * d = w.1.length := Nat.div_mul_cancel hd_dvd
          nlinarith⟩
    have hScard : S.card = w.1.length / d := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        apply Subtype.ext
        have : a.1 * d = b.1 * d := congrArg Fin.val hab
        exact Nat.eq_of_mul_eq_mul_right hd_pos this
    have hcnt : S.card ≤ w.1.count (w.1[0]'(by omega)) := by
      have hsub : S ⊆ Finset.univ.filter (fun i : Fin w.1.length => w.1[i.1] == w.1[0]'(by omega)) := by
        intro i hi
        simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hi
        rcases hi with ⟨j, hj, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
        exact hper_mul j (by
          have hj' := Finset.mem_range.mp hj
          have h1 : (j + 1) * d ≤ (w.1.length / d) * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hj')
          have hmul : w.1.length / d * d = w.1.length := Nat.div_mul_cancel hd_dvd
          nlinarith)
      have hle := Finset.card_le_card hsub
      have hfin : (Finset.univ.filter (fun i : Fin w.1.length => w.1[i.1] == w.1[0]'(by omega))).card =
          w.1.count (w.1[0]'(by omega)) :=
        card_filter_fin_eq_count w.1 (w.1[0]'(by omega))
      omega
    rw [w.2.1] at hcnt
    omega
  have hd_eq : d = Fintype.card V := by
    have hmul : w.1.length / d * d = w.1.length := Nat.div_mul_cancel hd_dvd
    have hq_ge : 2 ≤ w.1.length / d := by
      by_contra hlt
      have hq1 : w.1.length / d ≤ 1 := by omega
      have : w.1.length ≤ d := by nlinarith
      omega
    have hq2 : w.1.length / d = 2 := by omega
    rw [hq2, hlen] at hmul; omega
  have hn_lt : Fintype.card V + 1 < w.1.length := by omega
  have h0n : w.1[0]'(by omega) = w.1[Fintype.card V]'(by omega) := by
    have h := hper 0 (by omega)
    simp only [hd_eq, zero_add, Nat.mod_eq_of_lt (show Fintype.card V < w.1.length by omega)] at h
    exact h.symm
  have h1n : w.1[1]'(by omega) = w.1[Fintype.card V + 1]'hn_lt := by
    have h := hper 1 (by omega)
    simp only [hd_eq, add_comm 1 (Fintype.card V), Nat.mod_eq_of_lt hn_lt] at h
    exact h.symm
  exact w.2.2 0 1 (Fintype.card V) (Fintype.card V + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hn_lt h0n h1n

/-! ### Section 4: Cyclic pairs, `IsListTour`, and `toDigraph` uniqueness -/

private def cyclicPairs {α : Type*} (l : List α) : List (α × α) :=
  l.zip (l.rotate 1)

private lemma length_cyclicPairs {α : Type*} (l : List α) : (cyclicPairs l).length = l.length := by
  simp [cyclicPairs]

private lemma getElem_cyclicPairs {α : Type*} (l : List α) (i : ℕ) (hi : i < (cyclicPairs l).length) :
    (cyclicPairs l)[i]'hi =
      (l[i]'(by simpa [length_cyclicPairs] using hi),
       l[(i + 1) % l.length]'(by
         rw [length_cyclicPairs] at hi; exact Nat.mod_lt _ (by omega))) := by
  simp [cyclicPairs, List.getElem_rotate]

private lemma cyclicPairs_rotate {α : Type*} (l : List α) (k : ℕ) :
    cyclicPairs (l.rotate k) = (cyclicPairs l).rotate k := by
  apply List.ext_getElem
  · simp [length_cyclicPairs]
  · intro i hi₁ hi₂
    simp only [getElem_cyclicPairs, List.getElem_rotate, List.length_rotate, length_cyclicPairs]
    apply Prod.ext
    · rfl
    · dsimp only
      congr 1
      calc
        ((i + 1) % l.length + k) % l.length = (i + 1 + k) % l.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (i + k + 1) % l.length := by
          rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
        _ = ((i + k) % l.length + 1) % l.length := by
          symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma mem_cyclicPairs_iff {α : Type*} (l : List α) (p : α × α) :
    p ∈ cyclicPairs l ↔
      ∃ i : ℕ, ∃ hi : i < l.length,
        p = (l[i]'hi, l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    rw [getElem_cyclicPairs]
    exact ⟨i, by simpa [length_cyclicPairs] using hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < (cyclicPairs l).length := by simpa [length_cyclicPairs] using hi
    rw [← getElem_cyclicPairs l i hi']
    exact List.getElem_mem hi'

private def tourList {V : Type*} [DecidableEq V] (w : List V) : List (V × V) :=
  (cyclicPairs w).filter (fun p => decide (p.1 ≠ p.2))

private def toDigraph {V : Type*} (w : List V) : Digraph V where
  Adj u v := u ≠ v ∧ (u, v) ∈ cyclicPairs w

private lemma toDigraph_rotate {V : Type*} (w : List V) (k : ℕ) :
    toDigraph (w.rotate k) = toDigraph w := by
  ext u v
  simp only [toDigraph, cyclicPairs_rotate]
  exact and_congr_right fun _ => (List.rotate_perm _ k).mem_iff

private def IsListTour {V : Type*} (G : Digraph V) (l : List (V × V)) : Prop :=
  l.Nodup ∧ (∀ e, e ∈ l ↔ G.Adj e.1 e.2) ∧ (∀ p ∈ cyclicPairs l, p.1.2 = p.2.1)

private def HasUniqueListTour {V : Type*} (G : Digraph V) : Prop :=
  ∃ l : List (V × V), IsListTour G l ∧ ∀ l', IsListTour G l' → ∃ k, l' = l.rotate k

private lemma isListTour_rotate {V : Type*} {G : Digraph V} {l : List (V × V)}
    (h : IsListTour G l) (k : ℕ) : IsListTour G (l.rotate k) := by
  refine ⟨(List.rotate_perm l k).nodup_iff.mpr h.1, ?_, ?_⟩
  · intro e; rw [(List.rotate_perm l k).mem_iff]; exact h.2.1 e
  · intro p hp
    rw [cyclicPairs_rotate, (List.rotate_perm _ k).mem_iff] at hp
    exact h.2.2 p hp

private lemma list_rotate_eq_of_head_eq {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hrot : ∃ k, l₂ = l₁.rotate k)
    (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ [])
    (hhead : l₁.head hne₁ = l₂.head hne₂) : l₂ = l₁ := by
  rcases hrot with ⟨k, rfl⟩
  have hpos : 0 < l₁.length := List.length_pos_iff.mpr hne₁
  have hget : (l₁.rotate k)[0]'(by simp; omega) = l₁[0]'hpos := by
    simpa [List.head_eq_getElem] using hhead.symm
  rw [List.getElem_rotate, zero_add] at hget
  have hmod : k % l₁.length = 0 :=
    (List.Nodup.getElem_inj_iff hnd).mp hget
  rw [← List.rotate_mod, hmod, List.rotate_zero]

private lemma mem_cyclicPairs_of_rot_eq {α : Type*} {l₁ l₂ : List α} (h : ∃ k, l₂ = l₁.rotate k) :
    ∀ p, p ∈ cyclicPairs l₂ ↔ p ∈ cyclicPairs l₁ := by
  rcases h with ⟨k, rfl⟩
  intro p
  rw [cyclicPairs_rotate, (List.rotate_perm _ k).mem_iff]

private lemma nodup_tourList {V : Type*} [DecidableEq V] [BEq V] [LawfulBEq V] (w : GoodList V) :
    (tourList w.1).Nodup := by
  -- Show no non-loop pair (u, v) appears at two distinct positions in cyclicPairs w.1
  have hpair_inj : ∀ i j (hi : i < w.1.length) (hj : j < w.1.length),
      w.1[i]'hi ≠ w.1[(i + 1) % w.1.length]'(Nat.mod_lt _ (by omega)) →
      w.1[i]'hi = w.1[j]'hj →
      w.1[(i + 1) % w.1.length]'(Nat.mod_lt _ (by omega)) =
        w.1[(j + 1) % w.1.length]'(Nat.mod_lt _ (by omega)) →
      i = j := by
    intro i j hi hj hne heq1 heq2
    by_contra hij
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi (by rwa [← heq1, ← heq2]) heq1.symm heq2.symm (Ne.symm hij) (by omega)
    have hi1 : i + 1 < w.1.length := by omega
    have hi1_mod : (i + 1) % w.1.length = i + 1 := Nat.mod_eq_of_lt hi1
    simp only [hi1_mod] at hne heq2
    have hi1_ne_j : i + 1 ≠ j := fun h => hne (by subst h; exact heq1)
    by_cases hj1 : j + 1 < w.1.length
    · have hj1_mod : (j + 1) % w.1.length = j + 1 := Nat.mod_eq_of_lt hj1
      simp only [hj1_mod] at heq2
      exact w.2.2 i (i + 1) j (j + 1) (by omega) (by omega) (by omega) hi hi1 hj hj1 heq1 heq2
    · have hj_last : j + 1 = w.1.length := by omega
      have hj1_mod : (j + 1) % w.1.length = 0 := by rw [hj_last, Nat.mod_self]
      simp only [hj1_mod] at heq2
      have hi0 : 0 < i := by
        by_contra h0
        have hi0' : i = 0 := by omega
        subst hi0'
        exact hne heq2.symm
      exact w.2.2 0 i (i + 1) j hi0 (by omega) (by omega) (by omega) hi hi1 hj heq2.symm heq1
  have hcp : cyclicPairs w.1 = (List.finRange w.1.length).map (fun i : Fin w.1.length =>
      (w.1[i.1]'i.2, w.1[(i.1 + 1) % w.1.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)))) := by
    apply List.ext_getElem
    · simp [length_cyclicPairs]
    · intro i hi₁ hi₂
      rw [getElem_cyclicPairs]; simp
  rw [tourList, hcp, List.filter_map]
  refine List.Nodup.map_on ?_ ((List.nodup_finRange _).filter _)
  intro i hi j hj heq
  simp only [List.mem_filter, List.mem_finRange, true_and, Function.comp_apply, decide_eq_true_eq] at hi hj
  apply Fin.ext
  exact hpair_inj i.1 j.1 i.2 j.2 hi (congrArg Prod.fst heq) (congrArg Prod.snd heq)

private lemma filter_rotate_eq_rotate_filter {α : Type*} (l : List α) (p : α → Bool) (k : ℕ) :
    ∃ m, (l.rotate k).filter p = (l.filter p).rotate m := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    rw [show k + 1 = k + 1 from rfl, ← List.rotate_rotate]
    suffices h1 : ∀ t : List α, ∃ r, (t.rotate 1).filter p = (t.filter p).rotate r by
      rcases h1 (l.rotate k) with ⟨r, hr⟩
      rw [hr, hm, List.rotate_rotate]
      exact ⟨m + r, rfl⟩
    intro t
    cases t with
    | nil => exact ⟨0, by simp⟩
    | cons a s =>
      rw [List.rotate_cons_succ, List.rotate_zero, List.filter_append, List.filter_cons]
      cases hpa : p a
      · exact ⟨0, by simp [hpa]⟩
      · exact ⟨1, by simp [hpa, List.rotate_cons_succ]⟩

private lemma tourList_rotate {V : Type*} [DecidableEq V] (w : List V) (k : ℕ) :
    ∃ m, tourList (w.rotate k) = (tourList w).rotate m := by
  simp only [tourList, cyclicPairs_rotate]
  exact filter_rotate_eq_rotate_filter (cyclicPairs w) _ k

private lemma cyclicPairs_chain_of_self {α : Type*} (w : List α) :
    ∀ p ∈ cyclicPairs (cyclicPairs w), p.1.2 = p.2.1 := by
  intro p hp
  rw [mem_cyclicPairs_iff] at hp
  rcases hp with ⟨i, hi, rfl⟩
  rw [length_cyclicPairs] at hi
  have h1 := getElem_cyclicPairs w i (by simpa [length_cyclicPairs] using hi)
  have h2 := getElem_cyclicPairs w ((i + 1) % w.length)
    (by rw [length_cyclicPairs]; exact Nat.mod_lt _ (by omega))
  simp only [length_cyclicPairs] at h1 h2 ⊢
  rw [h1, h2]
private lemma isChain_filter_ne {α : Type*} [DecidableEq α] :
    ∀ (l : List (α × α)),
      l.IsChain (fun a b => a.2 = b.1) →
      (l.filter (fun e => decide (e.1 ≠ e.2))).IsChain (fun a b => a.2 = b.1) ∧
      (∀ (hfl : l.filter (fun e => decide (e.1 ≠ e.2)) ≠ []) (hl : l ≠ []),
        ((l.filter (fun e => decide (e.1 ≠ e.2))).head hfl).1 = (l.head hl).1 ∧
        ((l.filter (fun e => decide (e.1 ≠ e.2))).getLast hfl).2 = (l.getLast hl).2) := by
  intro l
  induction l with
  | nil =>
    intro _; exact ⟨by simp, fun hfl _ => (hfl (by simp)).elim⟩
  | cons a t ih =>
    intro hch
    cases t with
    | nil =>
      by_cases ha : a.1 = a.2
      · simp [ha]
      · simp [ha]
    | cons b s =>
      have hab : a.2 = b.1 := List.isChain_cons_cons.mp hch |>.1
      have hbt : (b :: s).IsChain (fun x y => x.2 = y.1) := List.isChain_cons_cons.mp hch |>.2
      obtain ⟨ih_ch, ih_ends⟩ := ih hbt
      set P : α × α → Bool := fun e => decide (e.1 ≠ e.2)
      by_cases ha : a.1 = a.2
      · have hpa : P a = false := by simp [P, ha]
        rw [List.filter_cons_of_neg (by simp [hpa])]
        refine ⟨ih_ch, fun hfl _ => ?_⟩
        obtain ⟨hh, hl⟩ := ih_ends hfl (List.cons_ne_nil _ _)
        refine ⟨?_, ?_⟩
        · simpa [ha, hab] using hh
        · simpa using hl
      · have hpa : P a = true := by simp [P, ha]
        rw [List.filter_cons_of_pos (by simp [hpa])]
        cases hft : (b :: s).filter P with
        | nil =>
          refine ⟨by simp, fun _ _ => ?_⟩
          refine ⟨rfl, ?_⟩
          -- All elements in (b :: s) have e.1 = e.2, so a.2 = b.1 = (b :: s).getLast.2!
          have hall : ∀ e ∈ b :: s, e.1 = e.2 := by
            intro e he
            by_contra hne
            have hmem : e ∈ (b :: s).filter P := List.mem_filter.mpr ⟨he, by simp [P, hne]⟩
            rw [hft] at hmem; simp at hmem
          have hlast : ∀ (r : List (α × α)) (hr : r ≠ []),
              r.IsChain (fun x y => x.2 = y.1) → (∀ e ∈ r, e.1 = e.2) →
              (r.head hr).1 = (r.getLast hr).2 := by
            intro r
            induction r with
            | nil => intro hr; exact (hr rfl).elim
            | cons x u ihu =>
              intro _ hchu hallu
              cases u with
              | nil => exact hallu x (by simp)
              | cons y v =>
                have hxy := (List.isChain_cons_cons.mp hchu).1
                have hy := ihu (List.cons_ne_nil _ _) (List.isChain_cons_cons.mp hchu).2
                  (fun e he => hallu e (List.mem_cons_of_mem x he))
                have hx := hallu x (by simp)
                simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil _ _)] at hy ⊢
                rw [hx, hxy, hy]
          have hbe := hlast (b :: s) (List.cons_ne_nil _ _) hbt hall
          simp only [List.getLast_singleton, List.getLast_cons (List.cons_ne_nil _ _)]
          rw [hab]; simpa using hbe
        | cons c u =>
          have hne_ft : (b :: s).filter P ≠ [] := by rw [hft]; exact List.cons_ne_nil _ _
          obtain ⟨hh, hl⟩ := ih_ends hne_ft (List.cons_ne_nil _ _)
          have hac : a.2 = c.1 := by
            rw [hab]; simpa [hft] using hh.symm
          refine ⟨List.isChain_cons_cons.mpr ⟨hac, by simpa [hft] using ih_ch⟩, fun _ _ => ?_⟩
          refine ⟨rfl, ?_⟩
          simp only [List.getLast_cons (List.cons_ne_nil _ _)]
          simpa [hft] using hl

private lemma isChain_and_wrap_iff_cyclicPairs {α : Type*} (l : List (α × α)) :
    (∀ p ∈ cyclicPairs l, p.1.2 = p.2.1) ↔
      l.IsChain (fun a b => a.2 = b.1) ∧
        ∀ hne : l ≠ [], (l.getLast hne).2 = (l.head hne).1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      have hmem : (l[i]'(by omega), l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) ∈ cyclicPairs l := by
        rw [mem_cyclicPairs_iff]; exact ⟨i, by omega, rfl⟩
      have h1 := h _ hmem
      simpa [Nat.mod_eq_of_lt hi] using h1
    · intro hne
      have hpos : 0 < l.length := List.length_pos_iff.mpr hne
      have hmem : (l[l.length - 1]'(by omega), l[((l.length - 1) + 1) % l.length]'(Nat.mod_lt _ hpos)) ∈ cyclicPairs l := by
        rw [mem_cyclicPairs_iff]; exact ⟨l.length - 1, by omega, rfl⟩
      have h1 := h _ hmem
      have hmod : (l.length - 1 + 1) % l.length = 0 := by
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hmod, List.getLast_eq_getElem, List.head_eq_getElem] using h1
  · rintro ⟨hch, hwrap⟩ p hp
    rw [mem_cyclicPairs_iff] at hp
    rcases hp with ⟨i, hi, rfl⟩
    by_cases hlt : i + 1 < l.length
    · simp only [Nat.mod_eq_of_lt hlt]
      exact (List.isChain_iff_getElem.mp hch) i hlt
    · have hieq : i = l.length - 1 := by omega
      have hpos : 0 < l.length := by omega
      have hmod : (i + 1) % l.length = 0 := by rw [hieq, Nat.sub_add_cancel hpos, Nat.mod_self]
      have hne : l ≠ [] := List.ne_nil_of_length_pos hpos
      have hw := hwrap hne
      simp only [List.getLast_eq_getElem, List.head_eq_getElem] at hw
      have h1 : l[i]'hi = l[l.length - 1]'(by omega) := by congr 1
      have h2 : l[(i + 1) % l.length]'(Nat.mod_lt _ hpos) = l[0]'hpos := by congr 1
      dsimp only
      rw [h1, h2]
      exact hw

private lemma isListTour_tourList {V : Type*} [DecidableEq V] [BEq V] [LawfulBEq V] (w : GoodList V) :
    IsListTour (toDigraph w.1) (tourList w.1) := by
  refine ⟨nodup_tourList w, ?_, ?_⟩
  · intro e
    simp only [tourList, List.mem_filter, decide_eq_true_eq, toDigraph]
    exact and_comm
  · rw [tourList, isChain_and_wrap_iff_cyclicPairs]
    have hself := (isChain_and_wrap_iff_cyclicPairs (cyclicPairs w.1)).mp (cyclicPairs_chain_of_self w.1)
    obtain ⟨hch, hends⟩ := isChain_filter_ne (cyclicPairs w.1) hself.1
    refine ⟨hch, fun hne => ?_⟩
    have hcp_ne : cyclicPairs w.1 ≠ [] := by
      intro h0; rw [h0] at hne; exact hne rfl
    obtain ⟨hh, hl⟩ := hends hne hcp_ne
    rw [hl, hh, hself.2 hcp_ne]

private lemma exists_adj_pair_aux {V : Type*} [BEq V] [LawfulBEq V] :
    ∀ m : ℕ, ∀ l : List V, l.length ≤ m → l ≠ [] →
      (∀ u ∈ l, l.count u = 2) → NonCrossing l →
      ∃ a b : List V, ∃ v : V, l = a ++ v :: v :: b := by
  intro m
  induction m with
  | zero =>
    intro l hlen hne; exact (hne (List.eq_nil_of_length_eq_zero (by omega))).elim
  | succ m ih =>
    intro l hlen hne hcnt hnc
    cases l with
    | nil => exact (hne rfl).elim
    | cons v rest =>
      have hcv : rest.count v = 1 := by
        have hc := hcnt v (by simp)
        rw [List.count_cons_self] at hc; omega
      obtain ⟨⟨l₁, l₂⟩, hl, _⟩ := list_split_unique_mem hcv
      dsimp only at hl
      cases hl₁ : l₁ with
      | nil =>
        exact ⟨[], l₂, v, by rw [hl, hl₁]; simp⟩
      | cons x xs =>
        have hnc_v : NonCrossing (v :: (l₁ ++ v :: l₂)) := by rw [← hl]; exact hnc
        have hdisj := goodList_split_disjoint hnc_v
        have hv1 : v ∉ l₁ := by
          intro hm
          have hc1 : 1 ≤ l₁.count v := List.count_pos_iff.mpr hm
          have : rest.count v = l₁.count v + (1 + l₂.count v) := by
            rw [hl, List.count_append, List.count_cons_self]; omega
          omega
        have hl₁_cnt : ∀ u ∈ l₁, l₁.count u = 2 := by
          intro u hu
          have huv : u ≠ v := fun h => hv1 (h ▸ hu)
          have hu2 : u ∉ l₂ := fun hm => hdisj u hu hm
          have hc := hcnt u (by rw [hl]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hu))
          rw [List.count_cons_of_ne huv.symm, hl, List.count_append,
            List.count_cons_of_ne huv.symm, List.count_eq_zero.mpr hu2, add_zero] at hc
          exact hc
        have hl₁_nc : NonCrossing l₁ :=
          nonCrossing_sublist_append (a := [v]) (c := v :: l₂) (by simpa using hnc_v)
        have hl₁_len : l₁.length ≤ m := by
          have : (v :: rest).length = l₁.length + l₂.length + 2 := by
            rw [hl]; simp; omega
          omega
        obtain ⟨a, b, u, hu⟩ := ih l₁ hl₁_len (by rw [hl₁]; exact List.cons_ne_nil _ _) hl₁_cnt hl₁_nc
        exact ⟨v :: a, b ++ v :: l₂, u, by rw [hl, hu]; simp [List.append_assoc]⟩

private lemma exists_adj_pair {V : Type*} [Fintype V] [DecidableEq V] [BEq V] [LawfulBEq V]
    (hpos : 1 ≤ Fintype.card V) (w : GoodList V) :
    ∃ k : ℕ, ∃ v : V, ∃ rest : List V, w.1.rotate k = v :: v :: rest := by
  have hne : w.1 ≠ [] := by
    intro h0; have := goodList_length w; rw [h0] at this; simp at this; omega
  have hcnt : ∀ u ∈ w.1, w.1.count u = 2 := fun u _ => w.2.1 u
  obtain ⟨a, b, v, hab⟩ := exists_adj_pair_aux w.1.length w.1 le_rfl hne hcnt w.2.2
  refine ⟨a.length, v, b ++ a, ?_⟩
  rw [hab, List.rotate_append_length_eq, List.cons_append, List.cons_append]

private lemma cyclicPairs_cons_cons {α : Type*} (v : α) (rest : List α) (hne : rest ≠ []) :
    cyclicPairs (v :: v :: rest) =
      (v, v) :: (v, rest.head hne) ::
        ((cyclicPairs rest).take (rest.length - 1) ++ [(rest.getLast hne, v)]) := by
  have hpos : 0 < rest.length := List.length_pos_iff.mpr hne
  apply List.ext_getElem
  · simp [length_cyclicPairs]; omega
  · intro i hi₁ hi₂
    rw [getElem_cyclicPairs]
    simp only [List.length_cons, length_cyclicPairs] at hi₁ ⊢
    by_cases hi0 : i = 0
    · subst hi0; simp
    · by_cases hi1 : i = 1
      · subst hi1
        simp [List.head_eq_getElem, Nat.mod_eq_of_lt (show 2 < rest.length + 2 by omega)]
      · by_cases hlast : i < rest.length + 1
        · have hj : i - 2 < rest.length - 1 := by omega
          have hj_lt : i - 2 < ((cyclicPairs rest).take (rest.length - 1)).length := by
            simp [length_cyclicPairs]; omega
          have h1 : ((v, v) :: (v, rest.head hne) :: ((cyclicPairs rest).take (rest.length - 1) ++ [(rest.getLast hne, v)]))[i]'hi₂ =
              ((cyclicPairs rest).take (rest.length - 1))[i - 2]'hj_lt := by
            cases i with
            | zero => omega
            | succ i' =>
              cases i' with
              | zero => omega
              | succ j =>
                simp only [List.getElem_cons_succ]
                exact List.getElem_append_left hj_lt
          rw [h1, List.getElem_take, getElem_cyclicPairs]
          have hmod1 : (i + 1) % (rest.length + 2) = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hmod2 : (i - 2 + 1) % rest.length = i - 1 := by
            rw [show i - 2 + 1 = i - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod1, hmod2]
          cases i with
          | zero => omega
          | succ i' =>
            cases i' with
            | zero => omega
            | succ j => simp
        · have hieq : i = rest.length + 1 := by omega
          subst hieq
          have hmod : (rest.length + 1 + 1) % (rest.length + 2) = 0 := Nat.mod_self _
          simp only [hmod, List.getElem_cons_zero]
          have hrhs : ((v, v) :: (v, rest.head hne) :: ((cyclicPairs rest).take (rest.length - 1) ++ [(rest.getLast hne, v)]))[rest.length + 1]'hi₂ =
              (rest.getLast hne, v) := by
            have hidx : rest.length + 1 = (rest.length - 1) + 2 := by omega
            have h2 : ((v, v) :: (v, rest.head hne) :: ((cyclicPairs rest).take (rest.length - 1) ++ [(rest.getLast hne, v)]))[rest.length + 1]'hi₂ =
                ((v, v) :: (v, rest.head hne) :: ((cyclicPairs rest).take (rest.length - 1) ++ [(rest.getLast hne, v)]))[(rest.length - 1) + 2]'(by simp [length_cyclicPairs]) := by
              congr 1
            rw [h2]
            simp only [List.getElem_cons_succ]
            rw [List.getElem_append_right (by simp [length_cyclicPairs])]
            simp [length_cyclicPairs]
          rw [hrhs]
          apply Prod.ext
          · have h2 : (v :: v :: rest)[rest.length + 1]'(by simp) = (v :: v :: rest)[(rest.length - 1) + 2]'(by simp; omega) := by
              congr 1; omega
            rw [h2]; simp [List.getLast_eq_getElem]
          · rfl

private lemma cyclicPairs_eq_take_append_last {α : Type*} (rest : List α) (hne : rest ≠ []) :
    cyclicPairs rest =
      (cyclicPairs rest).take (rest.length - 1) ++ [(rest.getLast hne, rest.head hne)] := by
  have hpos : 0 < rest.length := List.length_pos_iff.mpr hne
  apply List.ext_getElem
  · simp [length_cyclicPairs]; omega
  · intro i hi₁ hi₂
    by_cases hlt : i < rest.length - 1
    · rw [List.getElem_append_left (by simp [length_cyclicPairs]; omega), List.getElem_take]
    · have hieq : i = rest.length - 1 := by rw [length_cyclicPairs] at hi₁; omega
      subst hieq
      rw [List.getElem_append_right (by simp [length_cyclicPairs])]
      simp only [List.length_take, length_cyclicPairs, Nat.min_eq_left (Nat.sub_le _ _),
        Nat.sub_self, List.getElem_singleton]
      rw [getElem_cyclicPairs]
      have hmod : (rest.length - 1 + 1) % rest.length = 0 := by
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      simp [hmod, List.getLast_eq_getElem, List.head_eq_getElem]

private lemma unique_tour_toDigraph_aux : ∀ m : ℕ, 2 ≤ m →
    ∀ (V : Type*) [Fintype V] [DecidableEq V] [BEq V] [LawfulBEq V], Fintype.card V = m →
    ∀ (w : GoodList V), ∀ l', IsListTour (toDigraph w.1) l' → ∃ k, l' = (tourList w.1).rotate k := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro hm V _ _ _ _ hcard w l' hl'
    by_cases hm2 : m = 1
    · -- Base case: Fintype.card V = 2
      have hcard2 : Fintype.card V = 2 := by omega
      obtain ⟨k₀, v, rest, hrot⟩ := exists_adj_pair (by omega) w
      set w₀ := rotateGood k₀ w
      have hw₀ : w₀.1 = v :: v :: rest := hrot
      have hrest_len : rest.length = 2 := by
        have := goodList_length w₀
        rw [hw₀, hcard2] at this; simp at this; omega
      have hv_not : v ∉ rest := by
        intro hmem
        have hc := w₀.2.1 v
        rw [hw₀, List.count_cons_self, List.count_cons_self] at hc
        have : 1 ≤ rest.count v := List.count_pos_iff.mpr hmem
        omega
      obtain ⟨u, huv⟩ : ∃ u : V, u ≠ v := by
        by_contra hall
        push Not at hall
        have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => by
          rw [hall x, hall y]
        omega
      have hrest_eq : rest = [u, u] := by
        have hu_cnt : rest.count u = 2 := by
          have hc := w₀.2.1 u
          rw [hw₀, List.count_cons_of_ne huv.symm, List.count_cons_of_ne huv.symm] at hc
          exact hc
        cases rest with
        | nil => simp at hrest_len
        | cons x xs =>
          cases xs with
          | nil => simp at hrest_len
          | cons y ys =>
            cases ys with
            | nil =>
              have hxy : x = u ∧ y = u := by
                by_contra hne
                by_cases hx : x = u
                · have hy : y ≠ u := fun h => hne ⟨hx, h⟩
                  simp [hx, hy] at hu_cnt
                · simp [hx] at hu_cnt
                  by_cases hy : y = u <;> simp [hy] at hu_cnt
              rw [hxy.1, hxy.2]
            | cons _ _ => simp at hrest_len
      have htour0 : tourList w₀.1 = [(v, u), (u, v)] := by
        rw [hw₀, hrest_eq]
        simp [tourList, cyclicPairs, huv, huv.symm]
      have hl'G : IsListTour (toDigraph w₀.1) l' := by
        simpa [w₀, rotateGood, toDigraph_rotate] using hl'
      have hmem_l' : ∀ e, e ∈ l' ↔ e = (v, u) ∨ e = (u, v) := by
        intro e
        rw [hl'G.2.1]
        have := (isListTour_tourList w₀).2.1 e
        rw [← this, htour0]; simp
      have hlen_l' : l'.length = 2 := by
        have hperm : l'.Perm [(v, u), (u, v)] :=
          (List.perm_ext_iff_of_nodup hl'G.1 (by simp [huv])).mpr (by simpa using hmem_l')
        exact hperm.length_eq
      have hl'_rot0 : ∃ r, l' = (tourList w₀.1).rotate r := by
        cases hls : l' with
        | nil => rw [hls] at hlen_l'; simp at hlen_l'
        | cons e₁ t₁ =>
          cases t₁ with
          | nil => rw [hls] at hlen_l'; simp at hlen_l'
          | cons e₂ t₂ =>
            cases t₂ with
            | nil =>
              have he1 : e₁ = (v, u) ∨ e₁ = (u, v) := (hmem_l' e₁).mp (by rw [hls]; simp)
              have he2 : e₂ = (v, u) ∨ e₂ = (u, v) := (hmem_l' e₂).mp (by rw [hls]; simp)
              have hne12 : e₁ ≠ e₂ := by
                have hnd := hl'G.1; rw [hls] at hnd; simpa using hnd
              rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
              · exact (hne12 rfl).elim
              · exact ⟨0, by rw [htour0]; simp⟩
              · exact ⟨1, by rw [htour0]; simp⟩
              · exact (hne12 rfl).elim
            | cons _ _ => rw [hls] at hlen_l'; simp at hlen_l'
      obtain ⟨r, hr⟩ := hl'_rot0
      obtain ⟨m₀, hm₀⟩ := tourList_rotate w.1 k₀
      refine ⟨m₀ + r, ?_⟩
      rw [hr, show tourList w₀.1 = tourList (w.1.rotate k₀) from rfl, hm₀, List.rotate_rotate]
    · -- Inductive step: Fintype.card V = m + 1 with m ≥ 2
      have hm_ge2 : 2 ≤ m := by omega
      obtain ⟨k₀, v, rest, hrot⟩ := exists_adj_pair (by omega) w
      set w₀ := rotateGood k₀ w
      have hw₀ : w₀.1 = v :: v :: rest := hrot
      have hl'G : IsListTour (toDigraph w₀.1) l' := by
        simpa [w₀, rotateGood, toDigraph_rotate] using hl'
      suffices hrot0 : ∃ r, l' = (tourList w₀.1).rotate r by
        obtain ⟨r, hr⟩ := hrot0
        obtain ⟨m₀, hm₀⟩ := tourList_rotate w.1 k₀
        exact ⟨m₀ + r, by rw [hr, show tourList w₀.1 = tourList (w.1.rotate k₀) from rfl, hm₀, List.rotate_rotate]⟩
      have hv_not : v ∉ rest := by
        intro hmem
        have hc := w₀.2.1 v
        rw [hw₀, List.count_cons_self, List.count_cons_self] at hc
        have : 1 ≤ rest.count v := List.count_pos_iff.mpr hmem
        omega
      let V' := {u : V // u ≠ v}
      have hcardV' : Fintype.card V' = m := by
        have h1 : Fintype.card {u : V // u ≠ v} = Fintype.card {u : V // ¬ u = v} := rfl
        rw [h1, Fintype.card_subtype_compl, Fintype.card_subtype_eq v, hcard]; omega
      let w'_list : List V' := rest.pmap Subtype.mk (fun u hu => fun h => hv_not (h ▸ hu))
      have hw'_map : w'_list.map Subtype.val = rest := by
        apply List.ext_getElem <;> simp [w'_list]
      have hw'_cnt : ∀ u : V', w'_list.count u = 2 := by
        intro u
        have hc := w₀.2.1 u.1
        rw [hw₀, List.count_cons_of_ne u.2.symm, List.count_cons_of_ne u.2.symm] at hc
        rw [← List.count_map_of_injective w'_list Subtype.val Subtype.val_injective u, hw'_map]
        exact hc
      have hw'_nc : NonCrossing w'_list := by
        rw [← nonCrossing_map_injective Subtype.val_injective, hw'_map]
        exact nonCrossing_sublist_append (a := [v, v]) (c := []) (by simpa [hw₀] using w₀.2.2)
      let w' : GoodList V' := ⟨w'_list, hw'_cnt, hw'_nc⟩
      have hrest_len : rest.length = 2 * m := by
        have := goodList_length w'
        rw [← hw'_map, List.length_map, this, hcardV']
      have hrest_ne : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
      set b : V := rest.head hrest_ne
      set a : V := rest.getLast hrest_ne
      have ha_ne : a ≠ v := fun h => hv_not (h ▸ List.getLast_mem hrest_ne)
      have hb_ne : b ≠ v := fun h => hv_not (h ▸ List.head_mem hrest_ne)
      have hcp_w₀ := cyclicPairs_cons_cons v rest hrest_ne
      have hcp_rest := cyclicPairs_eq_take_append_last rest hrest_ne
      set inner := (cyclicPairs rest).take (rest.length - 1)
      have hinner_no_v : ∀ e ∈ inner, e.1 ≠ v ∧ e.2 ≠ v := by
        intro e he
        have he' : e ∈ cyclicPairs rest := List.mem_of_mem_take he
        rw [mem_cyclicPairs_iff] at he'
        rcases he' with ⟨i, hi, rfl⟩
        exact ⟨fun h => hv_not (h ▸ List.getElem_mem hi),
               fun h => hv_not (h ▸ List.getElem_mem (Nat.mod_lt _ (by omega)))⟩
      have hadj_v_out : ∀ x, (toDigraph w₀.1).Adj v x ↔ x = b := by
        intro x
        simp only [toDigraph, hw₀, hcp_w₀, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false, Prod.mk.injEq]
        constructor
        · rintro ⟨hvx, h1 | h2 | h3 | h4⟩
          · exact (hvx h1.2.symm).elim
          · exact h2.2
          · exact ((hinner_no_v _ h3).1 rfl).elim
          · exact (ha_ne h4.1.symm).elim
        · rintro rfl
          exact ⟨hb_ne.symm, Or.inr (Or.inl ⟨trivial, rfl⟩)⟩
      have hadj_v_in : ∀ x, (toDigraph w₀.1).Adj x v ↔ x = a := by
        intro x
        simp only [toDigraph, hw₀, hcp_w₀, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false, Prod.mk.injEq]
        constructor
        · rintro ⟨hxv, h1 | h2 | h3 | h4⟩
          · exact (hxv h1.1).elim
          · exact (hxv h2.1).elim
          · exact ((hinner_no_v _ h3).2 rfl).elim
          · exact h4.1
        · rintro rfl
          exact ⟨ha_ne, Or.inr (Or.inr (Or.inr ⟨rfl, trivial⟩))⟩
      have hcp_map : cyclicPairs rest = (cyclicPairs w'.1).map (fun p => (p.1.1, p.2.1)) := by
        apply List.ext_getElem
        · simp [length_cyclicPairs, ← hw'_map, w']
        · intro i hi₁ hi₂
          rw [getElem_cyclicPairs, List.getElem_map, getElem_cyclicPairs]
          simp [← hw'_map, w']
      -- Helper to lift a tour list on V (with no v) to V'
      have lift_adj : ∀ (x y : V'), (toDigraph w'.1).Adj x y ↔ (toDigraph rest).Adj x.1 y.1 := by
        intro x y
        simp only [toDigraph, ne_eq, V', Subtype.ext_iff]
        refine and_congr_right fun _ => ?_
        rw [hcp_map, List.mem_map]
        constructor
        · intro h; exact ⟨(x, y), h, rfl⟩
        · rintro ⟨⟨p1, p2⟩, hp, hpeq⟩
          have h1 : p1 = x := Subtype.ext (congrArg Prod.fst hpeq)
          have h2 : p2 = y := Subtype.ext (congrArg Prod.snd hpeq)
          rwa [← h1, ← h2]
      -- Rotate any IsListTour of toDigraph w₀.1 so (a, v) is at head: it must be (a, v) :: (v, b) :: tail
      have hdecomp : ∀ l : List (V × V), IsListTour (toDigraph w₀.1) l →
          ∃ r tail, l.rotate r = (a, v) :: (v, b) :: tail ∧
            (∀ e ∈ tail, e.1 ≠ v ∧ e.2 ≠ v) := by
        intro l hl
        have hav_mem : (a, v) ∈ l := (hl.2.1 (a, v)).mpr ((hadj_v_in a).mpr rfl)
        obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hav_mem
        set lr := l.rotate r
        have hlr : IsListTour (toDigraph w₀.1) lr := isListTour_rotate hl r
        have hlr_head : lr[0]'(by rw [List.length_rotate]; omega) = (a, v) := by
          simp only [lr, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hr]; exact hget
        cases hlr_eq : lr with
        | nil =>
          have : lr.length = 0 := by rw [hlr_eq]; rfl
          rw [List.length_rotate] at this; omega
        | cons e₁ s₁ =>
          have he₁ : e₁ = (a, v) := by
            have := hlr_head; simp only [hlr_eq, List.getElem_cons_zero] at this; exact this
          subst he₁
          cases s₁ with
          | nil =>
            have hvb_mem : (v, b) ∈ lr := (hlr.2.1 (v, b)).mpr ((hadj_v_out b).mpr rfl)
            rw [hlr_eq] at hvb_mem
            simp only [List.mem_singleton, Prod.mk.injEq] at hvb_mem
            exact (ha_ne hvb_mem.1.symm).elim
          | cons e₂ tail =>
            have hstep : ((a, v), e₂) ∈ cyclicPairs lr := by
              rw [mem_cyclicPairs_iff]
              refine ⟨0, by rw [hlr_eq]; simp, ?_⟩
              simp [hlr_eq, Nat.mod_eq_of_lt (show 1 < tail.length + 2 by omega)]
            have he2_1 : e₂.1 = v := (hlr.2.2 _ hstep).symm
            have he2_adj : (toDigraph w₀.1).Adj e₂.1 e₂.2 := (hlr.2.1 e₂).mp (by rw [hlr_eq]; simp)
            rw [he2_1, hadj_v_out] at he2_adj
            have he2 : e₂ = (v, b) := Prod.ext he2_1 he2_adj
            subst he2
            refine ⟨r, tail, hlr_eq, fun e he => ?_⟩
            have he_adj : (toDigraph w₀.1).Adj e.1 e.2 :=
              (hlr.2.1 e).mp (by rw [hlr_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
            have hnd := hlr.1
            rw [hlr_eq] at hnd
            have hne1 : e ≠ (a, v) := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_of_mem _ he)
            have hne2 : e ≠ (v, b) := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (h ▸ he)
            refine ⟨fun h1 => hne2 (Prod.ext h1 ((hadj_v_out e.2).mp (h1 ▸ he_adj))),
                    fun h2 => hne1 (Prod.ext ((hadj_v_in e.1).mp (h2 ▸ he_adj)) h2)⟩
      -- Apply hdecomp to both l' and tourList w₀.1
      obtain ⟨r₁, tail₁, hrot₁, hnov₁⟩ := hdecomp l' hl'G
      obtain ⟨r₀, tail₀, hrot₀, hnov₀⟩ := hdecomp (tourList w₀.1) (isListTour_tourList w₀)
      suffices htail_eq : tail₁ = tail₀ by
        have heq_rot : l'.rotate r₁ = (tourList w₀.1).rotate r₀ := by rw [hrot₁, hrot₀, htail_eq]
        have hlen_eq : l'.length = (tourList w₀.1).length := by
          have := congrArg List.length heq_rot; simpa using this
        have hpos_len : 0 < l'.length := by
          have := congrArg List.length hrot₁; rw [List.length_rotate] at this; simp at this; omega
        let s := (l'.length - r₁ % l'.length) % l'.length
        refine ⟨r₀ + s, ?_⟩
        calc
          l' = l'.rotate (r₁ % l'.length + (l'.length - r₁ % l'.length)) := by
                rw [Nat.add_sub_cancel' (le_of_lt (Nat.mod_lt r₁ hpos_len)), List.rotate_length]
          _ = (l'.rotate r₁).rotate s := by
                rw [List.rotate_rotate, ← List.rotate_mod l' (r₁ % l'.length + _),
                  ← List.rotate_mod l' (r₁ + s)]
                congr 1
                dsimp [s]
                rw [Nat.add_mod, Nat.add_mod r₁, Nat.mod_mod, Nat.mod_mod]
          _ = ((tourList w₀.1).rotate r₀).rotate s := by rw [heq_rot]
          _ = (tourList w₀.1).rotate (r₀ + s) := List.rotate_rotate _ _ _
      -- Split on a ≠ b vs a = b!
      by_cases hab : a ≠ b
      · -- Case 1: a ≠ b! Both (a, b) :: tail₁ and (a, b) :: tail₀ lift to IsListTour of w'
        have hab_not_inner : (a, b) ∉ inner := by
          intro hmem
          have hnd_rest : (tourList w'.1).Nodup := nodup_tourList w'
          -- Wait: in cyclicPairs rest = inner ++ [(a, b)], (a, b) has a ≠ b so appears in tourList rest twice!
          have hmap_tour : tourList rest = (tourList w'.1).map (fun p => (p.1.1, p.2.1)) := by
            rw [tourList, tourList, hcp_map, List.filter_map]
            congr 1
            apply List.filter_congr
            intro p _
            simp [Function.comp_apply, V', Subtype.ext_iff]
          have hnd_r : (tourList rest).Nodup := by
            rw [hmap_tour]
            exact List.Nodup.map (fun x y h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
              (Subtype.ext (congrArg Prod.snd h))) hnd_rest
          rw [tourList, hcp_rest, List.filter_append, List.filter_cons_of_pos (by simpa [a, b] using hab),
            List.filter_nil] at hnd_r
          have hmem_f : (a, b) ∈ inner.filter (fun p => decide (p.1 ≠ p.2)) :=
            List.mem_filter.mpr ⟨hmem, by simp [hab]⟩
          exact (List.nodup_append.mp hnd_r).2.2 (a, b) hmem_f (a, b) (by simp [a, b]) rfl
        -- Define clean lift helper for any tail with no v
        have hlift_tour : ∀ (tail : List (V × V)) (htail : ∀ e ∈ tail, e.1 ≠ v ∧ e.2 ≠ v),
            IsListTour (toDigraph w₀.1) ((a, v) :: (v, b) :: tail) →
            IsListTour (toDigraph w'.1)
              (((⟨a, ha_ne⟩ : V'), (⟨b, hb_ne⟩ : V')) ::
                tail.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) htail) := by
          intro tail htail hltour
          set lt : List (V' × V') := tail.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) htail
          have hlt_map : lt.map (fun p : V' × V' => (p.1.1, p.2.1)) = tail := by
            apply List.ext_getElem <;> simp [lt]
          have hval_inj : Function.Injective (fun p : V' × V' => (p.1.1, p.2.1)) :=
            fun x y h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
          have hnd_tail : tail.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hltour.1).2).2
          have hab_not_tail : (a, b) ∉ tail := by
            intro hmem
            have hadj : (toDigraph w₀.1).Adj a b :=
              (hltour.2.1 (a, b)).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
            simp only [toDigraph, hw₀, hcp_w₀, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
            rcases hadj.2 with h1 | h2 | h3 | h4
            · exact ha_ne h1.1
            · exact ha_ne h2.1
            · exact hab_not_inner h3
            · exact hb_ne h4.2
          refine ⟨?_, ?_, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨?_, ?_⟩
            · intro hmem
              have : (a, b) ∈ tail := by
                rw [← hlt_map]; exact List.mem_map.mpr ⟨((⟨a, ha_ne⟩ : V'), (⟨b, hb_ne⟩ : V')), hmem, rfl⟩
              exact hab_not_tail this
            · exact (List.nodup_map_iff hval_inj).mp (by rw [hlt_map]; exact hnd_tail)
          · intro e
            rw [lift_adj]
            constructor
            · intro he
              rcases List.mem_cons.mp he with rfl | hmem
              · exact ⟨hab, by rw [hcp_rest]; simp [a, b]⟩
              · have hm : (e.1.1, e.2.1) ∈ tail := by
                  rw [← hlt_map]; exact List.mem_map.mpr ⟨e, hmem, rfl⟩
                have hadj := (hltour.2.1 (e.1.1, e.2.1)).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
                simp only [toDigraph, hw₀, hcp_w₀, List.mem_cons, List.mem_append,
                  List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
                rcases hadj.2 with h1 | h2 | h3 | h4
                · exact (e.1.2 h1.1).elim
                · exact (e.1.2 h2.1).elim
                · exact ⟨hadj.1, by rw [hcp_rest]; exact List.mem_append_left _ h3⟩
                · exact (e.2.2 h4.2).elim
            · intro hadj
              simp only [toDigraph, hcp_rest, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hadj
              rcases hadj.2 with hin | ⟨h1, h2⟩
              · have hadj0 : (toDigraph w₀.1).Adj e.1.1 e.2.1 :=
                  ⟨hadj.1, by rw [hw₀, hcp_w₀]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hin))⟩
                have hm0 := (hltour.2.1 (e.1.1, e.2.1)).mpr hadj0
                rcases List.mem_cons.mp hm0 with h1 | hm1
                · exact (e.2.2 (congrArg Prod.snd h1)).elim
                · rcases List.mem_cons.mp hm1 with h2 | hmt
                  · exact (e.1.2 (congrArg Prod.fst h2)).elim
                  · simp only [List.mem_cons]; right
                    rw [← hlt_map, List.mem_map] at hmt
                    rcases hmt with ⟨e', he', heq⟩
                    rwa [hval_inj heq] at he'
              · simp only [List.mem_cons]; left; exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
          · rw [isChain_and_wrap_iff_cyclicPairs]
            have hcw := (isChain_and_wrap_iff_cyclicPairs _).mp hltour.2.2
            have hch_t : tail.IsChain (fun x y => x.2 = y.1) :=
              (List.isChain_cons.mp (List.isChain_cons_cons.mp hcw.1).2).2
            cases htail_eq : tail with
            | nil =>
              have hwrap := hcw.2 (List.cons_ne_nil _ _)
              simp only [htail_eq, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
                List.head_cons] at hwrap
              exact (hab hwrap.symm).elim
            | cons e₁ s₁ =>
              have hvb_e1 : b = e₁.1 := by
                have h2 := (List.isChain_cons_cons.mp hcw.1).2
                rw [htail_eq] at h2
                exact (List.isChain_cons_cons.mp h2).1
              have hlast_a : (tail.getLast (by rw [htail_eq]; exact List.cons_ne_nil _ _)).2 = a := by
                have hwrap := hcw.2 (List.cons_ne_nil _ _)
                simp only [List.getLast_cons (List.cons_ne_nil _ _),
                  List.getLast_cons (show tail ≠ [] by rw [htail_eq]; exact List.cons_ne_nil _ _),
                  List.head_cons] at hwrap
                exact hwrap
              have hlt_ne : lt ≠ [] := by
                intro h0; have := congrArg (List.map (fun p : V' × V' => (p.1.1, p.2.1))) h0
                rw [hlt_map, htail_eq] at this; simp at this
              have hch_lt : lt.IsChain (fun x y => x.2 = y.1) := by
                rw [List.isChain_iff_getElem]
                intro i hi
                have hi' : i + 1 < tail.length := by rw [← hlt_map, List.length_map]; exact hi
                have hget := (List.isChain_iff_getElem.mp hch_t) i hi'
                apply Subtype.ext
                simpa [lt] using hget
              have hhead_lt : (lt.head hlt_ne).1 = ⟨b, hb_ne⟩ := by
                apply Subtype.ext
                have h1 : (lt.head hlt_ne).1.1 = (tail.head (by rw [htail_eq]; exact List.cons_ne_nil _ _)).1 := by
                  simp [lt, List.head_eq_getElem]
                rw [h1]; simp [htail_eq, hvb_e1]
              have hlast_lt : (lt.getLast hlt_ne).2 = ⟨a, ha_ne⟩ := by
                apply Subtype.ext
                have h1 : (lt.getLast hlt_ne).2.1 = (tail.getLast (by rw [htail_eq]; exact List.cons_ne_nil _ _)).2 := by
                  simp [lt, List.getLast_eq_getElem]
                rw [h1, hlast_a]
              refine ⟨?_, ?_⟩
              · cases hlt_eq : lt with
                | nil => exact (hlt_ne hlt_eq).elim
                | cons x xs =>
                  rw [List.isChain_cons_cons]
                  refine ⟨?_, by rwa [hlt_eq] at hch_lt⟩
                  simpa [hlt_eq] using hhead_lt.symm
              · intro _
                simp only [List.getLast_cons hlt_ne, List.head_cons]
                exact hlast_lt
        have ht1 := hlift_tour tail₁ hnov₁ (by rw [← hrot₁]; exact isListTour_rotate hl'G r₁)
        have ht0 := hlift_tour tail₀ hnov₀ (by rw [← hrot₀]; exact isListTour_rotate (isListTour_tourList w₀) r₀)
        obtain ⟨k₁, hk₁⟩ := ih hm_ge2 V' hcardV' w' _ ht1
        obtain ⟨k₀, hk₀⟩ := ih hm_ge2 V' hcardV' w' _ ht0
        have heq_lt :
            (((⟨a, ha_ne⟩ : V'), (⟨b, hb_ne⟩ : V')) :: tail₁.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) hnov₁) =
            (((⟨a, ha_ne⟩ : V'), (⟨b, hb_ne⟩ : V')) :: tail₀.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) hnov₀) := by
          have hrot_10 : ∃ k,
              (((⟨a, ha_ne⟩ : V'), (⟨b, hb_ne⟩ : V')) :: tail₁.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) hnov₁) =
              ((((⟨a, ha_ne⟩ : V'), (⟨b, hb_ne⟩ : V')) :: tail₀.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) hnov₀)).rotate k := by
            rw [hk₁, hk₀]
            have hpos_t : 0 < (tourList w'.1).length := by
              have hlen1 := congrArg List.length hk₁; rw [List.length_rotate] at hlen1; simp at hlen1; omega
            let s := (tourList w'.1).length - k₀ % (tourList w'.1).length
            refine ⟨s + k₁, ?_⟩
            rw [List.rotate_rotate, ← List.rotate_mod _ (k₀ + _),
              ← List.rotate_mod _ k₁]
            congr 1
            have h0mod : (k₀ + s) % (tourList w'.1).length = 0 := by
              have hlt : k₀ % (tourList w'.1).length < (tourList w'.1).length := Nat.mod_lt _ hpos_t
              by_cases hkz : k₀ % (tourList w'.1).length = 0
              · simp [s, hkz]
              · rw [Nat.add_mod, Nat.mod_eq_of_lt (show s < (tourList w'.1).length by dsimp [s]; omega),
                  Nat.add_sub_cancel' (le_of_lt hlt), Nat.mod_self]
            rw [← Nat.add_assoc, Nat.add_mod, h0mod, zero_add, Nat.mod_mod]
          exact list_rotate_eq_of_head_eq ht0.1 hrot_10 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl
        have hpmap := (List.cons.inj heq_lt).2
        have hmap := congrArg (List.map (fun p : V' × V' => (p.1.1, p.2.1))) hpmap
        have hm1 : (tail₁.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) hnov₁).map (fun p : V' × V' => (p.1.1, p.2.1)) = tail₁ := by
          apply List.ext_getElem <;> simp
        have hm0 : (tail₀.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) hnov₀).map (fun p : V' × V' => (p.1.1, p.2.1)) = tail₀ := by
          apply List.ext_getElem <;> simp
        rw [hm1, hm0] at hmap
        exact hmap
      · -- Case 2: a = b!
        push Not at hab
        -- In rest, a = rest.getLast = rest.head = b, and rest.count a = 2, so a occurs ONLY at 0 and rest.length - 1!
        have hlen4 : 4 ≤ rest.length := by omega
        have h0_eq_a : rest[0]'(by omega) = a := by
          rw [hab]; exact (List.head_eq_getElem hrest_ne).symm
        have hrest_a_only : ∀ i (hi : i < rest.length), rest[i]'hi = a → i = 0 ∨ i = rest.length - 1 := by
          intro i hi hia
          by_contra hneither
          push Not at hneither
          have hlast_eq : rest[rest.length - 1]'(by omega) = a :=
            (List.getLast_eq_getElem hrest_ne).symm
          -- 3 distinct indices 0 < i < rest.length - 1 all equal to a -> count a ≥ 3!
          let S : Finset (Fin rest.length) := {⟨0, by omega⟩, ⟨i, hi⟩, ⟨rest.length - 1, by omega⟩}
          have hScard : S.card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Fin.ext_iff]; omega
            · simp [Fin.ext_iff]; omega
          have hsub : S ⊆ Finset.univ.filter (fun j : Fin rest.length => rest[j.1] == a) := by
            intro j hj
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
            rcases hj with rfl | rfl | rfl
            · exact h0_eq_a
            · exact hia
            · exact hlast_eq
          have hle := Finset.card_le_card hsub
          have hfin : (Finset.univ.filter (fun j : Fin rest.length => rest[j.1] == a)).card = rest.count a :=
            card_filter_fin_eq_count rest a
          have hcnt_a : rest.count a = 2 := by
            have hc := w₀.2.1 a
            rw [hw₀, List.count_cons_of_ne ha_ne.symm, List.count_cons_of_ne ha_ne.symm] at hc
            exact hc
          omega
        set d : V := rest[1]'(by omega)
        have hd_ne_a : d ≠ a := fun h => by
          rcases hrest_a_only 1 (by omega) h with h0 | hl <;> omega
        have hd_ne_v : d ≠ v := fun h => hv_not (h ▸ List.getElem_mem (by omega))
        have hadj_a_rest : ∀ x, (toDigraph rest).Adj a x ↔ x = d := by
          intro x
          simp only [toDigraph, mem_cyclicPairs_iff]
          constructor
          · rintro ⟨hax, i, hi, heq⟩
            have hi_a : rest[i]'hi = a := (congrArg Prod.fst heq).symm
            rcases hrest_a_only i hi hi_a with rfl | hil
            · have := congrArg Prod.snd heq
              simp only [zero_add, Nat.mod_eq_of_lt (show 1 < rest.length by omega)] at this
              exact this
            · have := congrArg Prod.snd heq
              have hmod : (i + 1) % rest.length = 0 := by rw [hil, Nat.sub_add_cancel (by omega), Nat.mod_self]
              simp only [hmod] at this
              rw [h0_eq_a] at this
              exact (hax this.symm).elim
          · rintro rfl
            refine ⟨hd_ne_a.symm, 0, by omega, ?_⟩
            ext
            · exact h0_eq_a.symm
            · simp [d, Nat.mod_eq_of_lt (show 1 < rest.length by omega)]
        -- Lift any tail of (a, v) :: (v, a) :: tail to IsListTour (toDigraph w'.1) with head (a, d)!
        have hlift_tour2 : ∀ (tail : List (V × V)) (htail : ∀ e ∈ tail, e.1 ≠ v ∧ e.2 ≠ v),
            IsListTour (toDigraph w₀.1) ((a, v) :: (v, a) :: tail) →
            IsListTour (toDigraph w'.1)
              (tail.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) htail) ∧
            ∃ (hne : tail ≠ []), tail.head hne = (a, d) := by
          intro tail htail hltour
          set lt : List (V' × V') := tail.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) htail
          have hlt_map : lt.map (fun p : V' × V' => (p.1.1, p.2.1)) = tail := by
            apply List.ext_getElem <;> simp [lt]
          have hval_inj : Function.Injective (fun p : V' × V' => (p.1.1, p.2.1)) :=
            fun x y h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
          have hmem_tail : ∀ e : V' × V', e ∈ lt ↔ (toDigraph w'.1).Adj e.1 e.2 := by
            intro e
            rw [lift_adj]
            constructor
            · intro he
              have hm : (e.1.1, e.2.1) ∈ tail := by rw [← hlt_map]; exact List.mem_map.mpr ⟨e, he, rfl⟩
              have hadj := (hltour.2.1 (e.1.1, e.2.1)).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
              simp only [toDigraph, hw₀, hcp_w₀, List.mem_cons, List.mem_append,
                List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
              rcases hadj.2 with h1 | h2 | h3 | h4
              · exact (e.1.2 h1.1).elim
              · exact (e.1.2 h2.1).elim
              · exact ⟨hadj.1, by rw [hcp_rest]; exact List.mem_append_left _ h3⟩
              · exact (e.2.2 h4.2).elim
            · intro hadj
              simp only [toDigraph, hcp_rest, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hadj
              rcases hadj.2 with hin | ⟨h1, h2⟩
              · have hadj0 : (toDigraph w₀.1).Adj e.1.1 e.2.1 :=
                  ⟨hadj.1, by rw [hw₀, hcp_w₀]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hin))⟩
                have hm0 := (hltour.2.1 (e.1.1, e.2.1)).mpr hadj0
                rcases List.mem_cons.mp hm0 with h1 | hm1
                · exact (e.2.2 (congrArg Prod.snd h1)).elim
                · rcases List.mem_cons.mp hm1 with h2 | hmt
                  · exact (e.1.2 (congrArg Prod.fst h2)).elim
                  · rw [← hlt_map, List.mem_map] at hmt
                    rcases hmt with ⟨e', he', heq⟩
                    rwa [hval_inj heq] at he'
              · exact (hadj.1 (h1.trans (hab.trans h2.symm))).elim
          have had_mem : (a, d) ∈ tail := by
            have h1 : ((⟨a, ha_ne⟩ : V'), (⟨d, hd_ne_v⟩ : V')) ∈ lt := (hmem_tail _).mpr ((lift_adj _ _).mpr ((hadj_a_rest d).mpr rfl))
            rw [← hlt_map]; exact List.mem_map.mpr ⟨_, h1, rfl⟩
          have htail_ne : tail ≠ [] := List.ne_nil_of_mem had_mem
          have hcw := (isChain_and_wrap_iff_cyclicPairs _).mp hltour.2.2
          have hch_t : tail.IsChain (fun x y => x.2 = y.1) :=
            (List.isChain_cons.mp (List.isChain_cons_cons.mp hcw.1).2).2
          have hhead_1 : (tail.head htail_ne).1 = a := by
            obtain ⟨e₁, s₁, hteq⟩ := List.exists_cons_of_ne_nil htail_ne
            have h2 := (List.isChain_cons_cons.mp hcw.1).2
            rw [hteq] at h2
            have hhe := (List.isChain_cons_cons.mp h2).1.symm
            simp only [hteq, List.head_cons]
            exact hhe
          have hhead_mem : tail.head htail_ne ∈ tail := List.head_mem htail_ne
          have hhead_nov := htail _ hhead_mem
          have hhead_adj : (toDigraph rest).Adj a (tail.head htail_ne).2 := by
            have h1 : ((⟨(tail.head htail_ne).1, hhead_nov.1⟩ : V'), (⟨(tail.head htail_ne).2, hhead_nov.2⟩ : V')) ∈ lt := by
              have hhead_mem' : tail.head htail_ne ∈ lt.map (fun p : V' × V' => (p.1.1, p.2.1)) := hlt_map.symm ▸ hhead_mem
              rw [List.mem_map] at hhead_mem'
              rcases hhead_mem' with ⟨e', he', heq⟩
              convert he' using 1
              exact Prod.ext (Subtype.ext (congrArg Prod.fst heq).symm) (Subtype.ext (congrArg Prod.snd heq).symm)
            have h2 := (lift_adj _ _).mp ((hmem_tail _).mp h1)
            dsimp only at h2
            rwa [hhead_1] at h2
          have hhead_eq : tail.head htail_ne = (a, d) :=
            Prod.ext hhead_1 ((hadj_a_rest _).mp hhead_adj)
          have hlast_2 : (tail.getLast htail_ne).2 = a := by
            have hwrap := hcw.2 (List.cons_ne_nil _ _)
            simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons htail_ne,
              List.head_cons] at hwrap
            exact hwrap
          refine ⟨⟨?_, hmem_tail, ?_⟩, htail_ne, hhead_eq⟩
          · exact (List.nodup_map_iff hval_inj).mp (by rw [hlt_map]; exact (List.nodup_cons.mp (List.nodup_cons.mp hltour.1).2).2)
          · rw [isChain_and_wrap_iff_cyclicPairs]
            refine ⟨?_, ?_⟩
            · rw [List.isChain_iff_getElem]
              intro i hi
              have hi' : i + 1 < tail.length := by rw [← hlt_map, List.length_map]; exact hi
              apply Subtype.ext
              simpa [lt] using (List.isChain_iff_getElem.mp hch_t) i hi'
            · intro hlt_ne
              apply Subtype.ext
              have h1 : (lt.getLast hlt_ne).2.1 = (tail.getLast htail_ne).2 := by
                simp [lt, List.getLast_eq_getElem]
              have h2 : (lt.head hlt_ne).1.1 = (tail.head htail_ne).1 := by
                simp [lt, List.head_eq_getElem]
              rw [h1, h2, hlast_2, hhead_1]
        rw [← hab] at hrot₁ hrot₀
        obtain ⟨ht1, hne1, hh1⟩ := hlift_tour2 tail₁ hnov₁ (by rw [← hrot₁]; exact isListTour_rotate hl'G r₁)
        obtain ⟨ht0, hne0, hh0⟩ := hlift_tour2 tail₀ hnov₀ (by rw [← hrot₀]; exact isListTour_rotate (isListTour_tourList w₀) r₀)
        obtain ⟨k₁, hk₁⟩ := ih hm_ge2 V' hcardV' w' _ ht1
        obtain ⟨k₀, hk₀⟩ := ih hm_ge2 V' hcardV' w' _ ht0
        let lt1 : List (V' × V') := tail₁.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) hnov₁
        let lt0 : List (V' × V') := tail₀.pmap (fun e (he : e.1 ≠ v ∧ e.2 ≠ v) => ((⟨e.1, he.1⟩ : V'), (⟨e.2, he.2⟩ : V'))) hnov₀
        have hlt1_ne : lt1 ≠ [] := by
          intro h0; exact hne1 (by simpa [lt1] using List.eq_nil_of_length_eq_zero (congrArg List.length h0))
        have hlt0_ne : lt0 ≠ [] := by
          intro h0; exact hne0 (by simpa [lt0] using List.eq_nil_of_length_eq_zero (congrArg List.length h0))
        have hrot_10 : ∃ k, lt1 = lt0.rotate k := by
          rw [show lt1 = (tourList w'.1).rotate k₁ from hk₁, show lt0 = (tourList w'.1).rotate k₀ from hk₀]
          have hpos_t : 0 < (tourList w'.1).length := by
            have hlen1 := congrArg List.length hk₁
            rw [List.length_rotate] at hlen1
            have hlt_pos : 0 < lt1.length := List.length_pos_iff.mpr hlt1_ne
            dsimp only [lt1] at hlt_pos
            omega
          let s := (tourList w'.1).length - k₀ % (tourList w'.1).length
          refine ⟨s + k₁, ?_⟩
          rw [List.rotate_rotate, ← List.rotate_mod _ (k₀ + _),
            ← List.rotate_mod _ k₁]
          congr 1
          have h0mod : (k₀ + s) % (tourList w'.1).length = 0 := by
            have hlt : k₀ % (tourList w'.1).length < (tourList w'.1).length := Nat.mod_lt _ hpos_t
            by_cases hkz : k₀ % (tourList w'.1).length = 0
            · simp [s, hkz]
            · have hs_lt : s < (tourList w'.1).length := by dsimp [s]; omega
              rw [Nat.add_mod, Nat.mod_eq_of_lt hs_lt, Nat.add_sub_cancel' (le_of_lt hlt), Nat.mod_self]
          rw [← Nat.add_assoc, Nat.add_mod, h0mod, zero_add, Nat.mod_mod]
        have hhead_eq_lt : lt0.head hlt0_ne = lt1.head hlt1_ne := by
          apply Prod.ext <;> apply Subtype.ext
          · simp only [lt0, lt1, List.head_eq_getElem, List.getElem_pmap]
            have := congrArg Prod.fst (hh0.trans hh1.symm)
            simpa [List.head_eq_getElem] using this
          · simp only [lt0, lt1, List.head_eq_getElem, List.getElem_pmap]
            have := congrArg Prod.snd (hh0.trans hh1.symm)
            simpa [List.head_eq_getElem] using this
        have hpmap := list_rotate_eq_of_head_eq ht0.1 hrot_10 hlt0_ne hlt1_ne hhead_eq_lt
        have hmap := congrArg (List.map (fun p : V' × V' => (p.1.1, p.2.1))) hpmap
        have hm1 : lt1.map (fun p : V' × V' => (p.1.1, p.2.1)) = tail₁ := by
          apply List.ext_getElem <;> simp [lt1]
        have hm0 : lt0.map (fun p : V' × V' => (p.1.1, p.2.1)) = tail₀ := by
          apply List.ext_getElem <;> simp [lt0]
        rw [hm1, hm0] at hmap
        exact hmap

private lemma unique_tour_toDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (w : GoodList V) :
    HasUniqueListTour (toDigraph w.1) :=
  ⟨tourList w.1, isListTour_tourList w, unique_tour_toDigraph_aux (Fintype.card V) hn V rfl w⟩

/-! ### Section 5: Converse (`expandTour`), orbit uniqueness, and `IsEulerianTour` bridge -/

private def outdegList {V : Type*} [DecidableEq V] (l : List (V × V)) (v : V) : ℕ :=
  (l.map Prod.fst).count v

private def expandTour {V : Type*} [DecidableEq V] (l : List (V × V)) : List V :=
  l.flatMap (fun e => if outdegList l e.1 = 1 then [e.1, e.1] else [e.1])

private lemma expandTour_rotate {V : Type*} [DecidableEq V] (l : List (V × V)) (k : ℕ) :
    ∃ m, expandTour (l.rotate k) = (expandTour l).rotate m := by
  by_cases hlen0 : l.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero hlen0
    subst hnil; exact ⟨0, by simp [expandTour]⟩
  have hdeg : ∀ v, outdegList (l.rotate k) v = outdegList l v := fun v =>
    ((List.rotate_perm l k).map Prod.fst).count_eq v
  set f : V × V → List V := fun e => if outdegList l e.1 = 1 then [e.1, e.1] else [e.1]
  have hf_eq : expandTour (l.rotate k) = (l.rotate k).flatMap f := by
    simp only [expandTour, f, hdeg]
  rw [hf_eq]
  change ∃ m, (l.rotate k).flatMap f = (l.flatMap f).rotate m
  let r := k % l.length
  have hsplit : l = l.take r ++ l.drop r := (List.take_append_drop r l).symm
  have hrot_eq : l.rotate k = l.drop r ++ l.take r := by
    rw [← List.rotate_mod]
    change l.rotate r = l.drop r ++ l.take r
    have hlen : (l.take r).length = r := List.length_take_of_le (le_of_lt (Nat.mod_lt k (by omega)))
    have hrot := List.rotate_append_length_eq (l.take r) (l.drop r)
    rw [List.take_append_drop, hlen] at hrot
    exact hrot
  refine ⟨(l.take r |>.flatMap f).length, ?_⟩
  rw [hrot_eq, List.flatMap_append]
  have h2 : l.flatMap f = (l.take r).flatMap f ++ (l.drop r).flatMap f := by
    conv_lhs => rw [hsplit]
    exact List.flatMap_append
  rw [h2, List.rotate_append_length_eq]

private lemma cyclicPairs_append_head_last {α : Type*} (a b : List α)
    (ha : a ≠ []) (hb : b ≠ []) :
    (a.getLast ha, b.head hb) ∈ cyclicPairs (a ++ b) := by
  rw [mem_cyclicPairs_iff]
  have hposa : 0 < a.length := List.length_pos_iff.mpr ha
  have hposb : 0 < b.length := List.length_pos_iff.mpr hb
  refine ⟨a.length - 1, by simp; omega, ?_⟩
  have hmod : (a.length - 1 + 1) % (a ++ b).length = a.length := by
    rw [Nat.sub_add_cancel hposa, Nat.mod_eq_of_lt (by simp; omega)]
  simp only [hmod]
  ext
  · rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
  · simp [List.getElem_append_right le_rfl, List.head_eq_getElem]

private lemma isListTour_swap_three {V : Type*} {G : Digraph V} {A B C : List (V × V)} {v : V}
    (h : IsListTour G (A ++ B ++ C))
    (hA : A ≠ []) (hB : B ≠ []) (hC : C ≠ [])
    (hAh : (A.head hA).1 = v) (hBh : (B.head hB).1 = v) (hCh : (C.head hC).1 = v) :
    IsListTour G (A ++ C ++ B) := by
  have hcw := (isChain_and_wrap_iff_cyclicPairs _).mp h.2.2
  have hAl : (A.getLast hA).2 = v := by
    have hm := cyclicPairs_append_head_last A (B ++ C) hA (by simp [hB])
    rw [← List.append_assoc] at hm
    have := h.2.2 _ hm
    simpa [List.head_append_of_ne_nil hB, hBh] using this
  have hBl : (B.getLast hB).2 = v := by
    have hm := cyclicPairs_append_head_last (A ++ B) C (by simp [hA]) hC
    have := h.2.2 _ hm
    simpa [List.getLast_append_of_ne_nil _ hB, hCh] using this
  have hCl : (C.getLast hC).2 = v := by
    have hw := hcw.2 (by simp [hA])
    rw [List.getLast_append_of_ne_nil _ hC, List.head_append_of_ne_nil (by simp [hA]),
      List.head_append_of_ne_nil hA, hAh] at hw
    exact hw
  have hchA : A.IsChain (fun x y => x.2 = y.1) := by
    have h1 := List.IsChain.left_of_append hcw.1
    exact List.IsChain.left_of_append h1
  have hchB : B.IsChain (fun x y => x.2 = y.1) := by
    have h1 := List.IsChain.left_of_append hcw.1
    exact List.IsChain.right_of_append h1
  have hchC : C.IsChain (fun x y => x.2 = y.1) :=
    List.IsChain.right_of_append hcw.1
  have hperm : (A ++ C ++ B).Perm (A ++ B ++ C) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left A (List.perm_append_comm)
  refine ⟨hperm.nodup_iff.mpr h.1, fun e => by rw [hperm.mem_iff]; exact h.2.1 e, ?_⟩
  rw [isChain_and_wrap_iff_cyclicPairs]
  refine ⟨?_, ?_⟩
  · have hAC : (A ++ C).IsChain (fun x y => x.2 = y.1) := by
      rw [List.isChain_append]
      refine ⟨hchA, hchC, fun x hx y hy => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hA] at hx
      rw [Option.mem_def, List.head?_eq_some_head hC] at hy
      cases hx; cases hy; rw [hAl, hCh]
    rw [List.isChain_append]
    refine ⟨hAC, hchB, fun x hx y hy => ?_⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast (by simp [hC]),
      List.getLast_append_of_ne_nil _ hC] at hx
    rw [Option.mem_def, List.head?_eq_some_head hB] at hy
    cases hx; cases hy; rw [hCl, hBh]
  · intro _
    rw [List.getLast_append_of_ne_nil _ hB, List.head_append_of_ne_nil (by simp [hA]),
      List.head_append_of_ne_nil hA, hBl, hAh]

private lemma isListTour_swap_four {V : Type*} {G : Digraph V} {A B C D : List (V × V)} {u v : V}
    (h : IsListTour G (A ++ B ++ C ++ D))
    (hA : A ≠ []) (hB : B ≠ []) (hC : C ≠ []) (hD : D ≠ [])
    (hAh : (A.head hA).1 = u) (hBh : (B.head hB).1 = v)
    (hCh : (C.head hC).1 = u) (hDh : (D.head hD).1 = v) :
    IsListTour G (A ++ D ++ C ++ B) := by
  have hcw := (isChain_and_wrap_iff_cyclicPairs _).mp h.2.2
  have hAl : (A.getLast hA).2 = v := by
    have hm := cyclicPairs_append_head_last A (B ++ C ++ D) hA (by simp [hB])
    rw [show A ++ (B ++ C ++ D) = A ++ B ++ C ++ D by simp [List.append_assoc]] at hm
    have := h.2.2 _ hm
    simpa [List.head_append_of_ne_nil (by simp [hB] : B ++ C ≠ []), List.head_append_of_ne_nil hB, hBh] using this
  have hBl : (B.getLast hB).2 = u := by
    have hm := cyclicPairs_append_head_last (A ++ B) (C ++ D) (by simp [hA]) (by simp [hC])
    rw [show A ++ B ++ (C ++ D) = A ++ B ++ C ++ D by simp [List.append_assoc]] at hm
    have := h.2.2 _ hm
    simpa [List.getLast_append_of_ne_nil _ hB, List.head_append_of_ne_nil hC, hCh] using this
  have hCl : (C.getLast hC).2 = v := by
    have hm := cyclicPairs_append_head_last (A ++ B ++ C) D (by simp [hA]) hD
    have := h.2.2 _ hm
    rw [List.getLast_append_of_ne_nil _ hC, hDh] at this
    exact this
  have hDl : (D.getLast hD).2 = u := by
    have hw := hcw.2 (by simp [hA])
    rw [List.getLast_append_of_ne_nil _ hD,
      List.head_append_of_ne_nil (by simp [hA] : A ++ B ++ C ≠ []),
      List.head_append_of_ne_nil (by simp [hA] : A ++ B ≠ []),
      List.head_append_of_ne_nil hA, hAh] at hw
    exact hw
  have hchA : A.IsChain (fun x y => x.2 = y.1) :=
    List.IsChain.left_of_append (List.IsChain.left_of_append (List.IsChain.left_of_append hcw.1))
  have hchB : B.IsChain (fun x y => x.2 = y.1) :=
    List.IsChain.right_of_append (List.IsChain.left_of_append (List.IsChain.left_of_append hcw.1))
  have hchC : C.IsChain (fun x y => x.2 = y.1) :=
    List.IsChain.right_of_append (List.IsChain.left_of_append hcw.1)
  have hchD : D.IsChain (fun x y => x.2 = y.1) :=
    List.IsChain.right_of_append hcw.1
  have hperm : (A ++ D ++ C ++ B).Perm (A ++ B ++ C ++ D) := by
    have h1 : (A ++ (D ++ C ++ B)).Perm (A ++ (B ++ (D ++ C))) :=
      List.Perm.append_left A List.perm_append_comm
    have h2 : (A ++ B ++ (D ++ C)).Perm (A ++ B ++ (C ++ D)) :=
      List.Perm.append_left (A ++ B) List.perm_append_comm
    simp only [List.append_assoc] at h1 h2 ⊢
    exact h1.trans h2
  refine ⟨hperm.nodup_iff.mpr h.1, fun e => by rw [hperm.mem_iff]; exact h.2.1 e, ?_⟩
  rw [isChain_and_wrap_iff_cyclicPairs]
  refine ⟨?_, ?_⟩
  · have hAD : (A ++ D).IsChain (fun x y => x.2 = y.1) := by
      rw [List.isChain_append]
      refine ⟨hchA, hchD, fun x hx y hy => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hA] at hx
      rw [Option.mem_def, List.head?_eq_some_head hD] at hy
      cases hx; cases hy; rw [hAl, hDh]
    have hADC : (A ++ D ++ C).IsChain (fun x y => x.2 = y.1) := by
      rw [List.isChain_append]
      refine ⟨hAD, hchC, fun x hx y hy => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast (by simp [hD]),
        List.getLast_append_of_ne_nil _ hD] at hx
      rw [Option.mem_def, List.head?_eq_some_head hC] at hy
      cases hx; cases hy; rw [hDl, hCh]
    rw [List.isChain_append]
    refine ⟨hADC, hchB, fun x hx y hy => ?_⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast (by simp [hC]),
      List.getLast_append_of_ne_nil _ hC] at hx
    rw [Option.mem_def, List.head?_eq_some_head hB] at hy
    cases hx; cases hy; rw [hCl, hBh]
  · intro _
    rw [List.getLast_append_of_ne_nil _ hB,
      List.head_append_of_ne_nil (by simp [hA] : A ++ D ++ C ≠ []),
      List.head_append_of_ne_nil (by simp [hA] : A ++ D ≠ []),
      List.head_append_of_ne_nil hA, hBl, hAh]

private lemma cyclic_succ_unique_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {x y z : α} (hy : (x, y) ∈ cyclicPairs l) (hz : (x, z) ∈ cyclicPairs l) : y = z := by
  rw [mem_cyclicPairs_iff] at hy hz
  rcases hy with ⟨i, hi, heq1⟩
  rcases hz with ⟨j, hj, heq2⟩
  have hxi : l[i]'hi = l[j]'hj := (congrArg Prod.fst heq1).symm.trans (congrArg Prod.fst heq2)
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp hxi
  subst hij
  exact (congrArg Prod.snd heq1).trans (congrArg Prod.snd heq2).symm

private lemma outdeg_pos_of_no_isolated {V : Type*} [DecidableEq V] {G : Digraph V} {l : List (V × V)}
    (hl : IsListTour G l) (hiso : ∀ v, ∃ w, G.Adj v w ∨ G.Adj w v) (v : V) :
    1 ≤ outdegList l v := by
  obtain ⟨w, hvw | hwv⟩ := hiso v
  · have hmem : (v, w) ∈ l := (hl.2.1 (v, w)).mpr hvw
    exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨(v, w), hmem, rfl⟩)
  · have hmem : (w, v) ∈ l := (hl.2.1 (w, v)).mpr hwv
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hcp : (l[i]'hi, l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) ∈ cyclicPairs l := by
      rw [mem_cyclicPairs_iff]; exact ⟨i, hi, rfl⟩
    have hnext := hl.2.2 _ hcp
    rw [hget] at hnext
    exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)),
      List.getElem_mem _, hnext.symm⟩)

private lemma outdeg_le_two_of_unique {V : Type*} [DecidableEq V] {G : Digraph V} {l : List (V × V)}
    (hl : IsListTour G l) (huniq : ∀ l', IsListTour G l' → ∃ k, l' = l.rotate k) (v : V) :
    outdegList l v ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ (l.map Prod.fst).count v := by dsimp [outdegList] at hgt; omega
  -- Find 3 distinct indices i₁ < i₂ < i₃ in l with (l[i]).1 = v
  have hcard : 3 ≤ (Finset.univ.filter (fun i : Fin l.length => (l[i.1]'i.2).1 = v)).card := by
    have hfin : (Finset.univ.filter (fun i : Fin l.length => (l[i.1]'i.2).1 = v)).card =
        (l.map Prod.fst).count v := by
      rw [List.count_eq_countP, List.countP_map, ← card_filter_fin_eq_countP]
      congr 1; ext i; simp [beq_iff_eq]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  have hsort := S.sort (· ≤ ·)
  have hsort_len : (S.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hScard]
  cases hseq : S.sort (· ≤ ·) with
  | nil => rw [hseq] at hsort_len; simp at hsort_len
  | cons p₁ r₁ =>
    cases r₁ with
    | nil => rw [hseq] at hsort_len; simp at hsort_len
    | cons p₂ r₂ =>
      cases r₂ with
      | nil => rw [hseq] at hsort_len; simp at hsort_len
      | cons p₃ r₃ =>
        cases r₃ with
        | cons _ _ => rw [hseq] at hsort_len; simp at hsort_len
        | nil =>
          have hpair : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
          have hnd_sort : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
          rw [hseq] at hpair hnd_sort
          have hp12 : p₁.1 < p₂.1 := lt_of_le_of_ne ((List.pairwise_cons.mp hpair).1 p₂ (by simp))
            (fun h => (List.nodup_cons.mp hnd_sort).1 (by simp [Fin.ext h]))
          have hp23 : p₂.1 < p₃.1 := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 p₃ (by simp))
            (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd_sort).2).1 (by simp [Fin.ext h]))
          have hmemS : ∀ p ∈ [p₁, p₂, p₃], (l[p.1]'p.2).1 = v := by
            intro p hp
            have h1 : p ∈ S := (Finset.mem_sort (· ≤ ·)).mp (by rw [hseq]; exact hp)
            exact (Finset.mem_filter.mp (hSsub h1)).2
          have hv1 : (l[p₁.1]'p₁.2).1 = v := hmemS p₁ (by simp)
          have hv2 : (l[p₂.1]'p₂.2).1 = v := hmemS p₂ (by simp)
          have hv3 : (l[p₃.1]'p₃.2).1 = v := hmemS p₃ (by simp)
          -- Rotate l by p₁.1 so indices become 0 < a < b < l.length
          set lr := l.rotate p₁.1
          have hlr : IsListTour G lr := isListTour_rotate hl p₁.1
          set a := p₂.1 - p₁.1
          set b := p₃.1 - p₁.1
          have ha0 : 0 < a := by omega
          have hab : a < b := by omega
          have hbl : b < lr.length := by rw [List.length_rotate]; omega
          set A := lr.take a
          set B := (lr.drop a).take (b - a)
          set C := lr.drop b
          have hABC : A ++ B ++ C = lr := by
            have hBC : B ++ C = lr.drop a := by
              have hdrop : lr.drop b = (lr.drop a).drop (b - a) := by
                rw [List.drop_drop, Nat.add_sub_cancel' (le_of_lt hab)]
              simp only [B, C, hdrop, List.take_append_drop]
            rw [List.append_assoc, hBC, List.take_append_drop]
          have hAne : A ≠ [] := List.ne_nil_of_length_pos (by simp [A]; omega)
          have hBne : B ≠ [] := List.ne_nil_of_length_pos (by simp [B]; omega)
          have hCne : C ≠ [] := List.ne_nil_of_length_pos (by simp [C]; omega)
          have hAh : (A.head hAne).1 = v := by
            simp only [List.head_eq_getElem, A, List.getElem_take, lr, List.getElem_rotate,
              zero_add, Nat.mod_eq_of_lt p₁.2]
            exact hv1
          have hBh : (B.head hBne).1 = v := by
            simp only [List.head_eq_getElem, B, List.getElem_take, List.getElem_drop,
              add_zero, lr, List.getElem_rotate, show a + p₁.1 = p₂.1 by omega,
              Nat.mod_eq_of_lt p₂.2]
            exact hv2
          have hCh : (C.head hCne).1 = v := by
            simp only [List.head_eq_getElem, C, List.getElem_drop, add_zero, lr,
              List.getElem_rotate, show b + p₁.1 = p₃.1 by omega, Nat.mod_eq_of_lt p₃.2]
            exact hv3
          have hswap : IsListTour G (A ++ C ++ B) :=
            isListTour_swap_three (by rwa [hABC]) hAne hBne hCne hAh hBh hCh
          obtain ⟨k, hk⟩ := huniq (A ++ C ++ B) hswap
          have hcp_eq : ∀ p, p ∈ cyclicPairs (A ++ C ++ B) ↔ p ∈ cyclicPairs lr := by
            intro p
            rw [hk, cyclicPairs_rotate, (List.rotate_perm _ k).mem_iff]
            exact (mem_cyclicPairs_of_rot_eq ⟨p₁.1, rfl⟩ p).symm
          have h1 : (A.getLast hAne, B.head hBne) ∈ cyclicPairs lr := by
            have := cyclicPairs_append_head_last A (B ++ C) hAne (by simp [hBne])
            rwa [← List.append_assoc, hABC, List.head_append_of_ne_nil hBne] at this
          have h2 : (A.getLast hAne, C.head hCne) ∈ cyclicPairs lr := by
            rw [← hcp_eq]
            have := cyclicPairs_append_head_last A (C ++ B) hAne (by simp [hCne])
            rwa [← List.append_assoc, List.head_append_of_ne_nil hCne] at this
          have hBC_eq : B.head hBne = C.head hCne := cyclic_succ_unique_of_nodup hlr.1 h1 h2
          have hnd_lr : (A ++ B ++ C).Nodup := by rw [hABC]; exact hlr.1
          have hdisj := (List.nodup_append.mp hnd_lr).2.2
          exact hdisj (B.head hBne) (List.mem_append_right A (List.head_mem hBne))
            (C.head hCne) (List.head_mem hCne) hBC_eq

private lemma expandTour_count {V : Type*} [DecidableEq V] {G : Digraph V} {l : List (V × V)}
    (hl : IsListTour G l) (hiso : ∀ v, ∃ w, G.Adj v w ∨ G.Adj w v)
    (huniq : ∀ l', IsListTour G l' → ∃ k, l' = l.rotate k) (v : V) :
    (expandTour l).count v = 2 := by
  have h1 := outdeg_pos_of_no_isolated hl hiso v
  have h2 := outdeg_le_two_of_unique hl huniq v
  have hcnt_flat : ∀ (s : List (V × V)) (d : V → ℕ),
      (s.flatMap (fun e => if d e.1 = 1 then [e.1, e.1] else [e.1])).count v =
      (if d v = 1 then 2 else 1) * (s.map Prod.fst).count v := by
    intro s d
    induction s with
    | nil => simp
    | cons e t ih =>
      simp only [List.flatMap_cons, List.count_append, List.map_cons, List.count_cons, ih]
      by_cases he : e.1 = v
      · subst he
        by_cases hd : d e.1 = 1 <;> simp [hd, Nat.mul_add, add_comm]
      · by_cases hd : d e.1 = 1 <;> simp [hd, he, beq_iff_eq]
  rw [expandTour, hcnt_flat l (outdegList l)]
  change (if outdegList l v = 1 then 2 else 1) * outdegList l v = 2
  have : outdegList l v = 1 ∨ outdegList l v = 2 := by omega
  rcases this with h | h <;> simp [h]

private lemma expandTour_nonCrossing {V : Type*} [DecidableEq V] {G : Digraph V} {l : List (V × V)}
    (hl : IsListTour G l) (hiso : ∀ v, ∃ w, G.Adj v w ∨ G.Adj w v)
    (huniq : ∀ l', IsListTour G l' → ∃ k, l' = l.rotate k) :
    NonCrossing (expandTour l) := by
  -- Map each index of expandTour l to its source index in l
  -- Prove a clean helper: for any list `s` and `f : α → List β` with `∀ x ∈ s, (f x).length ≤ 2 ∧ ∀ y ∈ f x, y = g x`,
  -- each index `idx < (s.flatMap f).length` has a monotone source index `src idx < s.length` with `(s.flatMap f)[idx] = g s[src idx]`,
  -- and if `src idx₁ = src idx₂` with `idx₁ < idx₂` then `idx₂ = idx₁ + 1`!
  set f : V × V → List V := fun e => if outdegList l e.1 = 1 then [e.1, e.1] else [e.1]
  have hsrc : ∀ (s : List (V × V)),
      ∃ src : Fin (s.flatMap f).length → Fin s.length,
        Monotone src ∧
        (∀ i : Fin (s.flatMap f).length, (s.flatMap f)[i.1]'i.2 = (s[(src i).1]'(src i).2).1) ∧
        (∀ i j : Fin (s.flatMap f).length, i < j → src i = src j → j.1 = i.1 + 1) := by
    intro s
    induction s with
    | nil =>
      exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | cons e t ih =>
      obtain ⟨src_t, hmono_t, hval_t, hadj_t⟩ := ih
      by_cases h1 : outdegList l e.1 = 1
      · have hfe : f e = [e.1, e.1] := by simp [f, h1]
        have hlen : ((e :: t).flatMap f).length = (t.flatMap f).length + 2 := by
          rw [List.flatMap_cons, hfe]; simp
        refine ⟨fun i => if hi : i.1 < 2 then ⟨0, by simp⟩
          else (src_t ⟨i.1 - 2, by omega⟩).succ, ?_, ?_, ?_⟩
        · intro i j hij
          by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
          · simp [hi, hj]
          · simp only [hi, hj, dite_true, dite_false]; exact Fin.zero_le _
          · omega
          · simp only [hi, hj, dite_false]
            exact Fin.succ_le_succ_iff.mpr (hmono_t (show (⟨i.1 - 2, _⟩ : Fin _) ≤ ⟨j.1 - 2, _⟩ by simp [Fin.le_def]; omega))
        · intro i
          by_cases hi : i.1 < 2
          · simp only [hi, dite_true, List.flatMap_cons, hfe, List.getElem_cons_zero]
            have : i.1 = 0 ∨ i.1 = 1 := by omega
            rcases this with h0 | h0 <;> simp [h0]
          · simp only [hi, dite_false, List.flatMap_cons, hfe, Fin.val_succ, List.getElem_cons_succ]
            have hget : (e.1 :: e.1 :: t.flatMap f)[i.1]'(by simp only [List.length_cons]; have := i.2; omega) = (t.flatMap f)[i.1 - 2]'(by omega) := by
              have h1 : (e.1 :: e.1 :: t.flatMap f)[i.1]'(by simp only [List.length_cons]; have := i.2; omega) =
                  (e.1 :: e.1 :: t.flatMap f)[(i.1 - 2) + 2]'(by simp only [List.length_cons]; omega) := by
                congr 1; omega
              rw [h1]; simp only [List.getElem_cons_succ]
            simpa [hget] using hval_t ⟨i.1 - 2, by omega⟩
        · intro i j hij hseq
          by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
          · rw [Fin.lt_def] at hij; omega
          · simp only [hi, hj, dite_true, dite_false] at hseq
            exact (Fin.succ_ne_zero _ hseq.symm).elim
          · rw [Fin.lt_def] at hij; omega
          · simp only [hi, hj, dite_false] at hseq
            have h := hadj_t ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
              (Fin.lt_def.mpr (by rw [Fin.lt_def] at hij; dsimp; omega)) (Fin.succ_injective _ hseq)
            simp at h; omega
      · have hfe : f e = [e.1] := by simp [f, h1]
        have hlen : ((e :: t).flatMap f).length = (t.flatMap f).length + 1 := by
          rw [List.flatMap_cons, hfe]; simp
        refine ⟨fun i => if hi : i.1 = 0 then ⟨0, by simp⟩
          else (src_t ⟨i.1 - 1, by omega⟩).succ, ?_, ?_, ?_⟩
        · intro i j hij
          by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
          · simp [hi, hj]
          · simp only [hi, hj, dite_true, dite_false]; exact Fin.zero_le _
          · omega
          · simp only [hi, hj, dite_false]
            exact Fin.succ_le_succ_iff.mpr (hmono_t (show (⟨i.1 - 1, _⟩ : Fin _) ≤ ⟨j.1 - 1, _⟩ by simp [Fin.le_def]; omega))
        · intro i
          by_cases hi : i.1 = 0
          · simp only [hi, dite_true, List.flatMap_cons, hfe, List.getElem_cons_zero]; simp
          · simp only [hi, dite_false, List.flatMap_cons, hfe, Fin.val_succ, List.getElem_cons_succ]
            have hget : (e.1 :: t.flatMap f)[i.1]'(by simp only [List.length_cons]; have := i.2; omega) = (t.flatMap f)[i.1 - 1]'(by omega) := by
              have h1 : (e.1 :: t.flatMap f)[i.1]'(by simp only [List.length_cons]; have := i.2; omega) =
                  (e.1 :: t.flatMap f)[(i.1 - 1) + 1]'(by simp only [List.length_cons]; omega) := by
                congr 1; omega
              rw [h1]; simp only [List.getElem_cons_succ]
            simpa [hget] using hval_t ⟨i.1 - 1, by omega⟩
        · intro i j hij hseq
          by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
          · rw [Fin.lt_def] at hij; omega
          · simp only [hi, hj, dite_true, dite_false] at hseq
            exact (Fin.succ_ne_zero _ hseq.symm).elim
          · rw [Fin.lt_def] at hij; omega
          · simp only [hi, hj, dite_false] at hseq
            have h := hadj_t ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
              (Fin.lt_def.mpr (by rw [Fin.lt_def] at hij; dsimp; omega)) (Fin.succ_injective _ hseq)
            simp at h; omega
  obtain ⟨src, hmono, hval, hadj⟩ := hsrc l
  intro i₁ j₁ i₂ j₂ h12 h23 h34 hi₁ hj₁ hi₂ hj₂ heq₁ heq₂
  set p₁ := src ⟨i₁, hi₁⟩; set q₁ := src ⟨j₁, hj₁⟩
  set p₂ := src ⟨i₂, hi₂⟩; set q₂ := src ⟨j₂, hj₂⟩
  set u := (expandTour l)[i₁]'hi₁
  set v := (expandTour l)[j₁]'hj₁
  have hp1_lt_p2 : p₁ < p₂ := by
    have hle : p₁ ≤ p₂ := hmono (show (⟨i₁, hi₁⟩ : Fin _) ≤ ⟨i₂, hi₂⟩ by simp [Fin.le_def]; omega)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · have := hadj ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ (by simp [Fin.lt_def]; omega) heq; simp at this; omega
  have hq1_lt_q2 : q₁ < q₂ := by
    have hle : q₁ ≤ q₂ := hmono (show (⟨j₁, hj₁⟩ : Fin _) ≤ ⟨j₂, hj₂⟩ by simp [Fin.le_def]; omega)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · have := hadj ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ (by simp [Fin.lt_def]; omega) heq; simp at this; omega
  have huv : u ≠ v := by
    intro h
    -- If u = v, then i₁ < j₁ < i₂ < j₂ are 4 indices with value u, contradicting count = 2!
    let S : Finset (Fin (expandTour l).length) :=
      {⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩, ⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩}
    have hScard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      all_goals simp [Fin.ext_iff]; omega
    have hsub : S ⊆ Finset.univ.filter (fun k : Fin (expandTour l).length => (expandTour l)[k.1] == u) := by
      intro k hk
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
      rcases hk with rfl | rfl | rfl | rfl
      · rfl
      · exact h.symm
      · exact heq₁.symm
      · exact heq₂.symm.trans h.symm
    have hle := Finset.card_le_card hsub
    have hfin : (Finset.univ.filter (fun k : Fin (expandTour l).length => (expandTour l)[k.1] == u)).card =
        (expandTour l).count u :=
      card_filter_fin_eq_count (expandTour l) u
    have hc2 := expandTour_count hl hiso huniq u
    omega
  have hp1_val : (l[p₁.1]'p₁.2).1 = u := (hval ⟨i₁, hi₁⟩).symm
  have hq1_val : (l[q₁.1]'q₁.2).1 = v := (hval ⟨j₁, hj₁⟩).symm
  have hp2_val : (l[p₂.1]'p₂.2).1 = u := (hval ⟨i₂, hi₂⟩).symm.trans heq₁.symm
  have hq2_val : (l[q₂.1]'q₂.2).1 = v := (hval ⟨j₂, hj₂⟩).symm.trans heq₂.symm
  have hp1_lt_q1 : p₁ < q₁ := by
    have hle : p₁ ≤ q₁ := hmono (show (⟨i₁, hi₁⟩ : Fin _) ≤ ⟨j₁, hj₁⟩ by simp [Fin.le_def]; omega)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; apply huv; rw [← hp1_val, heq, hq1_val]
  have hq1_lt_p2 : q₁ < p₂ := by
    have hle : q₁ ≤ p₂ := hmono (show (⟨j₁, hj₁⟩ : Fin _) ≤ ⟨i₂, hi₂⟩ by simp [Fin.le_def]; omega)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; apply huv; rw [← hp2_val, ← heq, hq1_val]
  have hp2_lt_q2 : p₂ < q₂ := by
    have hle : p₂ ≤ q₂ := hmono (show (⟨i₂, hi₂⟩ : Fin _) ≤ ⟨j₂, hj₂⟩ by simp [Fin.le_def]; omega)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; apply huv; rw [← hp2_val, heq, hq2_val]
  -- Rotate l by p₁.1 and split into A ++ B ++ C ++ D, then swap B and D!
  set lr := l.rotate p₁.1
  have hlr : IsListTour G lr := isListTour_rotate hl p₁.1
  set a := q₁.1 - p₁.1
  set b := p₂.1 - p₁.1
  set c := q₂.1 - p₁.1
  have ha0 : 0 < a := by rw [Fin.lt_def] at hp1_lt_q1; omega
  have hab : a < b := by rw [Fin.lt_def] at hq1_lt_p2; omega
  have hbc : b < c := by rw [Fin.lt_def] at hp2_lt_q2; omega
  have hcl : c < lr.length := by rw [List.length_rotate]; omega
  set A := lr.take a
  set B := (lr.drop a).take (b - a)
  set C := (lr.drop b).take (c - b)
  set D := lr.drop c
  have hABCD : A ++ B ++ C ++ D = lr := by
    have hCD : C ++ D = lr.drop b := by
      have hdrop : lr.drop c = (lr.drop b).drop (c - b) := by
        rw [List.drop_drop, Nat.add_sub_cancel' (le_of_lt hbc)]
      simp only [C, D, hdrop, List.take_append_drop]
    have hBCD : B ++ (C ++ D) = lr.drop a := by
      have hdrop : lr.drop b = (lr.drop a).drop (b - a) := by
        rw [List.drop_drop, Nat.add_sub_cancel' (le_of_lt hab)]
      simp only [hCD, B, hdrop, List.take_append_drop]
    rw [List.append_assoc, List.append_assoc, hBCD, List.take_append_drop]
  have hAne : A ≠ [] := List.ne_nil_of_length_pos (by simp [A]; omega)
  have hBne : B ≠ [] := List.ne_nil_of_length_pos (by simp [B]; omega)
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by simp [C]; omega)
  have hDne : D ≠ [] := List.ne_nil_of_length_pos (by simp [D]; omega)
  have hAh : (A.head hAne).1 = u := by
    simp only [List.head_eq_getElem, A, List.getElem_take, lr, List.getElem_rotate,
      zero_add, Nat.mod_eq_of_lt p₁.2]; exact hp1_val
  have hBh : (B.head hBne).1 = v := by
    have hidx : a + p₁.1 = q₁.1 := by rw [Fin.lt_def] at hp1_lt_q1; omega
    simp only [List.head_eq_getElem, B, List.getElem_take, List.getElem_drop,
      add_zero, lr, List.getElem_rotate, hidx, Nat.mod_eq_of_lt q₁.2]; exact hq1_val
  have hCh : (C.head hCne).1 = u := by
    have hidx : b + p₁.1 = p₂.1 := by rw [Fin.lt_def] at hp1_lt_p2; omega
    simp only [List.head_eq_getElem, C, List.getElem_take, List.getElem_drop,
      add_zero, lr, List.getElem_rotate, hidx, Nat.mod_eq_of_lt p₂.2]; exact hp2_val
  have hDh : (D.head hDne).1 = v := by
    have hidx : c + p₁.1 = q₂.1 := by rw [Fin.lt_def] at hp1_lt_q1 hq1_lt_q2; omega
    simp only [List.head_eq_getElem, D, List.getElem_drop, add_zero, lr, List.getElem_rotate,
      hidx, Nat.mod_eq_of_lt q₂.2]; exact hq2_val
  have hswap : IsListTour G (A ++ D ++ C ++ B) :=
    isListTour_swap_four (by rwa [hABCD]) hAne hBne hCne hDne hAh hBh hCh hDh
  obtain ⟨k, hk⟩ := huniq (A ++ D ++ C ++ B) hswap
  have hcp_eq : ∀ p, p ∈ cyclicPairs (A ++ D ++ C ++ B) ↔ p ∈ cyclicPairs lr := by
    intro p
    rw [hk, cyclicPairs_rotate, (List.rotate_perm _ k).mem_iff]
    exact (mem_cyclicPairs_of_rot_eq ⟨p₁.1, rfl⟩ p).symm
  have h1 : (A.getLast hAne, B.head hBne) ∈ cyclicPairs lr := by
    have := cyclicPairs_append_head_last A (B ++ C ++ D) hAne (by simp [hBne])
    rw [show A ++ (B ++ C ++ D) = A ++ B ++ C ++ D by simp [List.append_assoc], hABCD,
      List.head_append_of_ne_nil (by simp [hBne] : B ++ C ≠ []),
      List.head_append_of_ne_nil hBne] at this
    exact this
  have h2 : (A.getLast hAne, D.head hDne) ∈ cyclicPairs lr := by
    rw [← hcp_eq]
    have := cyclicPairs_append_head_last A (D ++ C ++ B) hAne (by simp [hDne])
    rw [show A ++ (D ++ C ++ B) = A ++ D ++ C ++ B by simp [List.append_assoc],
      List.head_append_of_ne_nil (by simp [hDne] : D ++ C ≠ []),
      List.head_append_of_ne_nil hDne] at this
    exact this
  have hBD_eq : B.head hBne = D.head hDne := cyclic_succ_unique_of_nodup hlr.1 h1 h2
  have hnd_lr : (A ++ B ++ C ++ D).Nodup := by rw [hABCD]; exact hlr.1
  have hdisj := (List.nodup_append.mp hnd_lr).2.2
  exact hdisj (B.head hBne) (List.mem_append_left C (List.mem_append_right A (List.head_mem hBne)))
    (D.head hDne) (List.head_mem hDne) hBD_eq

private lemma tourList_expandTour {V : Type*} [DecidableEq V] {G : Digraph V} {l : List (V × V)}
    (hl : IsListTour G l) (hloop : ∀ v, ¬ G.Adj v v) :
    tourList (expandTour l) = l := by
  -- Prove for any l with loopless elements and chain+wrap, flatMap with [e.1] or [e.1, e.1] recovers l!
  have hne_all : ∀ e ∈ l, e.1 ≠ e.2 := fun e he heq => hloop e.1 (heq ▸ (hl.2.1 e).mp he)
  cases hle : l with
  | nil => simp [tourList, expandTour, cyclicPairs]
  | cons e₀ t₀ =>
    set f : V × V → List V := fun e => if outdegList l e.1 = 1 then [e.1, e.1] else [e.1]
    have hcw := (isChain_and_wrap_iff_cyclicPairs l).mp hl.2.2
    -- Helper: for any nonempty list `s`, `(s.flatMap f)` has adjacent non-equal pairs equal to `s.zip (s.drop 1 ++ [x])`
    have hlin : ∀ (s : List (V × V)) (x : V) (hs : s ≠ []),
        s.IsChain (fun a b => a.2 = b.1) →
        (s.getLast hs).2 = x →
        (∀ e ∈ s, e.1 ≠ e.2) →
        ((s.flatMap f).zip ((s.flatMap f).drop 1 ++ [x])).filter (fun p => decide (p.1 ≠ p.2)) = s := by
      intro s
      induction s with
      | nil => intro _ hs; exact (hs rfl).elim
      | cons a r ihr =>
        intro x _ hch hlast hne
        have ha_ne : a.1 ≠ a.2 := hne a (by simp)
        cases r with
        | nil =>
          simp only [List.getLast_singleton] at hlast
          subst hlast
          by_cases hd : outdegList l a.1 = 1
          · simp [f, hd, ha_ne]
          · simp [f, hd, ha_ne]
        | cons b u =>
          have hab : a.2 = b.1 := (List.isChain_cons_cons.mp hch).1
          have hbu_ch := (List.isChain_cons_cons.mp hch).2
          have hbu_last : ((b :: u).getLast (List.cons_ne_nil _ _)).2 = x := by
            simpa using hlast
          have hih := ihr x (List.cons_ne_nil _ _) hbu_ch hbu_last
            (fun e he => hne e (List.mem_cons_of_mem a he))
          have hbf_head : ∃ rest_b, (b :: u).flatMap f = b.1 :: rest_b := by
            by_cases hdb : outdegList l b.1 = 1
            · exact ⟨b.1 :: u.flatMap f, by simp [f, hdb]⟩
            · exact ⟨u.flatMap f, by simp [f, hdb]⟩
          rcases hbf_head with ⟨rb, hrb⟩
          have hab_eq : (a.1, b.1) = a := Prod.ext rfl hab.symm
          by_cases hda : outdegList l a.1 = 1
          · have hfe : f a = [a.1, a.1] := by simp [f, hda]
            rw [List.flatMap_cons, hfe]
            simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
            rw [hrb]
            simp only [List.cons_append, List.zip_cons_cons, List.filter_cons,
              ne_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte,
              hab_eq, decide_eq_true ha_ne]
            rw [hrb, List.drop_succ_cons, List.drop_zero] at hih
            exact congrArg (a :: ·) hih
          · have hfe : f a = [a.1] := by simp [f, hda]
            rw [List.flatMap_cons, hfe]
            simp only [List.singleton_append, List.drop_succ_cons, List.drop_zero]
            rw [hrb]
            simp only [List.cons_append, List.zip_cons_cons, List.filter_cons,
              hab_eq, decide_eq_true ha_ne, ↓reduceIte]
            rw [hrb, List.drop_succ_cons, List.drop_zero] at hih
            exact congrArg (a :: ·) hih
    have hhead_exp : ∃ rest_e, expandTour l = e₀.1 :: rest_e := by
      have : expandTour l = l.flatMap f := rfl
      rw [this, hle, List.flatMap_cons]
      by_cases hd : outdegList l e₀.1 = 1
      · exact ⟨e₀.1 :: t₀.flatMap f, by simp [f, hd]⟩
      · exact ⟨t₀.flatMap f, by simp [f, hd]⟩
    rcases hhead_exp with ⟨re, hre⟩
    have hrot1 : (expandTour l).rotate 1 = (expandTour l).drop 1 ++ [e₀.1] := by
      rw [hre]; simp [List.rotate_cons_succ]
    rw [← hle, tourList, cyclicPairs, hrot1]
    have hwrap := hcw.2 (by rw [hle]; exact List.cons_ne_nil _ _)
    simp only [hle, List.head_cons] at hwrap
    have hres := hlin l e₀.1 (by rw [hle]; exact List.cons_ne_nil _ _) hcw.1
      (by simpa [hle] using hwrap) hne_all
    exact hres

private lemma toDigraph_expandTour {V : Type*} [DecidableEq V] {G : Digraph V} {l : List (V × V)}
    (hl : IsListTour G l) (hloop : ∀ v, ¬ G.Adj v v) :
    toDigraph (expandTour l) = G := by
  ext u v
  have h1 := tourList_expandTour hl hloop
  have hmem : (u, v) ∈ tourList (expandTour l) ↔ (u, v) ∈ l := by rw [h1]
  rw [hl.2.1 (u, v)] at hmem
  simpa [tourList, toDigraph, and_comm] using hmem

private lemma expandTour_tourList_rotate {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (w : GoodList V) :
    ∃ k, expandTour (tourList w.1) = w.1.rotate k := by
  -- Helper: if w.1 has NO wrap-around equal pair (w.1.getLast ≠ w.1.head), then expandTour (tourList w.1) = w.1!
  suffices hnowrap : ∀ (w' : GoodList V) (hne : w'.1 ≠ []),
      w'.1.getLast hne ≠ w'.1.head hne → expandTour (tourList w'.1) = w'.1 by
    have hne : w.1 ≠ [] := List.ne_nil_of_length_pos (by rw [goodList_length]; omega)
    by_cases hw : w.1.getLast hne ≠ w.1.head hne
    · exact ⟨0, by simpa using hnowrap w hne hw⟩
    · push Not at hw
      -- Rotate w by 1: now w₁ = rotateGood 1 w has w₁.getLast = w.head = w.getLast and w₁.head = w[1] ≠ w.head!
      set w₁ := rotateGood 1 w
      have hne1 : w₁.1 ≠ [] := List.ne_nil_of_length_pos (by rw [goodList_length]; omega)
      have hw1_ne : w₁.1.getLast hne1 ≠ w₁.1.head hne1 := by
        have hlen4 : 4 ≤ w.1.length := by rw [goodList_length]; omega
        have hlast1 : w₁.1.getLast hne1 = w.1[0]'(by omega) := by
          simp only [w₁, rotateGood, List.getLast_eq_getElem, List.getElem_rotate, List.length_rotate,
            Nat.sub_add_cancel (show 1 ≤ w.1.length by omega), Nat.mod_self]
        have hhead1 : w₁.1.head hne1 = w.1[1]'(by omega) := by
          simp only [w₁, rotateGood, List.head_eq_getElem, List.getElem_rotate, zero_add,
            Nat.mod_eq_of_lt (show 1 < w.1.length by omega)]
        rw [hlast1, hhead1]
        intro h01
        -- Then 0, 1, and w.1.length - 1 are 3 distinct indices with the same value, contradicting count = 2!
        let S : Finset (Fin w.1.length) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨w.1.length - 1, by omega⟩}
        have hScard : S.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          all_goals simp [Fin.ext_iff]; omega
        have hsub : S ⊆ Finset.univ.filter (fun j : Fin w.1.length => w.1[j.1] == w.1[0]'(by omega)) := by
          intro j hj
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
          rcases hj with rfl | rfl | rfl
          · rfl
          · exact h01.symm
          · simpa [List.getLast_eq_getElem, List.head_eq_getElem] using hw
        have hle := Finset.card_le_card hsub
        have hfin : (Finset.univ.filter (fun j : Fin w.1.length => w.1[j.1] == w.1[0]'(by omega))).card =
            w.1.count (w.1[0]'(by omega)) :=
          card_filter_fin_eq_count w.1 (w.1[0]'(by omega))
        rw [w.2.1] at hfin; omega
      have hexp1 : expandTour (tourList w₁.1) = w₁.1 := hnowrap w₁ hne1 hw1_ne
      obtain ⟨m, hm⟩ := tourList_rotate w.1 1
      change tourList w₁.1 = (tourList w.1).rotate m at hm
      -- Rotate back: expandTour (tourList w.1) is a rotation of expandTour (tourList w₁.1) = w.1.rotate 1!
      have hpos_t : 0 < (tourList w.1).length := by
        have hne_t : tourList w₁.1 ≠ [] := by
          intro h0; rw [h0, expandTour] at hexp1; exact hne1 hexp1.symm
        rw [hm] at hne_t
        exact List.length_pos_iff.mpr (fun h0 => hne_t (by simp [h0]))
      let s := (tourList w.1).length - m % (tourList w.1).length
      have hback : tourList w.1 = (tourList w₁.1).rotate s := by
        rw [hm, List.rotate_rotate, ← List.rotate_mod]
        have h0 : (m + s) % (tourList w.1).length = 0 := by
          by_cases hmz : m % (tourList w.1).length = 0
          · simp [s, hmz]
          · have hlt : m % (tourList w.1).length < (tourList w.1).length := Nat.mod_lt _ hpos_t
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show s < (tourList w.1).length by dsimp [s]; omega),
              Nat.add_sub_cancel' (le_of_lt hlt), Nat.mod_self]
        rw [h0, List.rotate_zero]
      rw [hback]
      obtain ⟨r, hr⟩ := expandTour_rotate (tourList w₁.1) s
      rw [hr, hexp1]
      exact ⟨1 + r, List.rotate_rotate w.1 1 r⟩
  intro w' hne hnowrap
  -- Prove directly: for any list `s` with no three equal in a row, count ≤ 2, and `s.getLast ≠ x`:
  -- `(s.zip (s.drop 1 ++ [x])).filter (p.1 ≠ p.2)` expanded with `d` (=1 if adjacent equal pair in s, else 2) equals `s`!
  have hdeg_char : ∀ v : V,
      outdegList (tourList w'.1) v = 1 ↔ ∃ (i : ℕ) (hi : i + 1 < w'.1.length), w'.1[i]'(by omega) = v ∧ w'.1[i + 1]'hi = v := by
    intro v
    -- Every occurrence of v in w'.1 contributes 1 to outdegList iff its cyclic successor ≠ v!
    -- Since w'.1.count v = 2 and w'.1.getLast ≠ w'.1.head, the last index NEVER has cyclic successor equal to itself!
    -- Therefore outdegList (tourList w'.1) v = 2 - (# indices i < w'.1.length - 1 with w'[i] = v ∧ w'[i+1] = v)!
    have hcnt2 : w'.1.count v = 2 := w'.2.1 v
    have hsum : outdegList (tourList w'.1) v +
        (Finset.univ.filter (fun i : Fin w'.1.length =>
          w'.1[i.1]'i.2 = v ∧ w'.1[(i.1 + 1) % w'.1.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) = v)).card = 2 := by
      -- Partition occurrences of v in Fin w'.1.length by whether next ≠ v or next = v
      have hout : outdegList (tourList w'.1) v =
          (Finset.univ.filter (fun i : Fin w'.1.length =>
            w'.1[i.1]'i.2 = v ∧ w'.1[(i.1 + 1) % w'.1.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) ≠ v)).card := by
        have hcp : cyclicPairs w'.1 = (List.finRange w'.1.length).map (fun i : Fin w'.1.length =>
            (w'.1[i.1]'i.2, w'.1[(i.1 + 1) % w'.1.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)))) := by
          apply List.ext_getElem
          · simp [length_cyclicPairs]
          · intro i hi₁ hi₂; rw [getElem_cyclicPairs]; simp
        rw [outdegList, tourList, hcp, List.filter_map, List.map_map, List.count_eq_countP,
          List.countP_map, List.countP_filter, ← card_filter_fin_eq_countP_finRange]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro ⟨rfl, hne'⟩; exact ⟨rfl, hne'.symm⟩
        · rintro ⟨rfl, hne'⟩; exact ⟨rfl, hne'.symm⟩
      rw [hout]
      have htot : (Finset.univ.filter (fun i : Fin w'.1.length => w'.1[i.1]'i.2 = v)).card = 2 := by
        trans (w'.1.count v)
        · rw [← card_filter_fin_eq_count w'.1 v]
          congr 1; ext i; simp [beq_iff_eq]
        · exact hcnt2
      trans (Finset.univ.filter (fun i : Fin w'.1.length => w'.1[i.1]'i.2 = v)).card
      · rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h1.2 h2.2
      · exact htot
    constructor
    · intro h1
      have hpos : 0 < (Finset.univ.filter (fun i : Fin w'.1.length =>
          w'.1[i.1]'i.2 = v ∧ w'.1[(i.1 + 1) % w'.1.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) = v)).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hlt : i.1 + 1 < w'.1.length
      · simp only [Nat.mod_eq_of_lt hlt] at hi
        exact ⟨i.1, hlt, hi.1, hi.2⟩
      · have hil : i.1 = w'.1.length - 1 := by omega
        have hmod : (i.1 + 1) % w'.1.length = 0 := by
          rw [hil, Nat.sub_add_cancel (List.length_pos_iff.mpr hne), Nat.mod_self]
        simp only [hmod] at hi
        exfalso; apply hnowrap
        rw [List.getLast_eq_getElem, List.head_eq_getElem]
        have hlast_eq : w'.1[w'.1.length - 1]'(by have := List.length_pos_iff.mpr hne; omega) = v := by
          simp only [← hil]; exact hi.1
        exact hlast_eq.trans hi.2.symm
    · rintro ⟨i, hi, h1, h2⟩
      have hmem : (⟨i, by omega⟩ : Fin w'.1.length) ∈ Finset.univ.filter (fun j : Fin w'.1.length =>
          w'.1[j.1]'j.2 = v ∧ w'.1[(j.1 + 1) % w'.1.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) = v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.mod_eq_of_lt hi]
        exact ⟨h1, h2⟩
      have hge1 : 1 ≤ (Finset.univ.filter (fun j : Fin w'.1.length =>
          w'.1[j.1]'j.2 = v ∧ w'.1[(j.1 + 1) % w'.1.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) = v)).card :=
        Finset.card_pos.mpr ⟨_, hmem⟩
      -- Also outdeg ≥ 1 since w'.1 is not all v (card V ≥ 2)
      have hout1 : 1 ≤ outdegList (tourList w'.1) v := by
        have hlt := isListTour_tourList w'
        have hiso : ∀ u : V, ∃ y, (toDigraph w'.1).Adj u y ∨ (toDigraph w'.1).Adj y u := by
          intro u
          by_contra hno
          push Not at hno
          -- Every cyclic pair containing u must be (u, u), so starting from an occurrence of u all elements are u!
          have hu_mem : u ∈ w'.1 := List.count_pos_iff.mp (by rw [w'.2.1]; omega)
          obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hu_mem
          have hall : ∀ k, w'.1[(j + k) % w'.1.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) = u := by
            intro k
            induction k with
            | zero => simpa [Nat.mod_eq_of_lt hj] using hju
            | succ k ih =>
              have hpair : (u, w'.1[((j + k) % w'.1.length + 1) % w'.1.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))) ∈ cyclicPairs w'.1 := by
                rw [mem_cyclicPairs_iff]
                refine ⟨(j + k) % w'.1.length, Nat.mod_lt _ (List.length_pos_iff.mpr hne), ?_⟩
                rw [ih]
              have hmod : ((j + k) % w'.1.length + 1) % w'.1.length = (j + (k + 1)) % w'.1.length := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              simp only [hmod] at hpair
              by_contra hne'
              exact (hno _).1 ⟨Ne.symm hne', hpair⟩
          -- So w'.1 has length ≥ 4 and all entries = u, contradicting count u = 2!
          have hlen4 : 4 ≤ w'.1.length := by rw [goodList_length]; omega
          have hcnt_all : w'.1.count u = w'.1.length := by
            rw [List.count_eq_length]
            intro y hy
            obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
            have := hall (w'.1.length + m - j)
            have hmod : (j + (w'.1.length + m - j)) % w'.1.length = m := by
              rw [show j + (w'.1.length + m - j) = m + w'.1.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
            simpa [hmod] using this.symm
          rw [w'.2.1] at hcnt_all; omega
        exact outdeg_pos_of_no_isolated hlt hiso v
      omega
  -- Now prove expandTour (tourList w'.1) = w'.1 by structural induction on `w'.1`!
  set f : V × V → List V := fun e => if outdegList (tourList w'.1) e.1 = 1 then [e.1, e.1] else [e.1]
  have hrot1 : w'.1.rotate 1 = w'.1.drop 1 ++ [w'.1.head hne] := by
    obtain ⟨a, t, hw⟩ := List.exists_cons_of_ne_nil hne
    simp only [hw, List.rotate_cons_succ, List.rotate_zero, List.drop_succ_cons, List.drop_zero, List.head_cons]
  change (tourList w'.1).flatMap f = w'.1
  rw [tourList, cyclicPairs, hrot1]
  -- Prove linear identity for any suffix `s` of `w'.1` with `(∀ v, s.count v ≤ 2)` and `x = w'.1.head hne`!
  have hlin : ∀ (s : List V) (x : V),
      (∀ (hs : s ≠ []), s.getLast hs ≠ x) →
      (∀ i (hi : i + 1 < s.length), s[i]'(by omega) = s[i + 1]'hi → outdegList (tourList w'.1) (s[i]'(by omega)) = 1) →
      (∀ i (hi : i + 1 < s.length), s[i]'(by omega) ≠ s[i + 1]'hi →
        outdegList (tourList w'.1) (s[i]'(by omega)) = 1 →
        (∃ hi' : 0 < i, s[i - 1]'(by omega) = s[i]'(by omega))) →
      (∀ i (hi : i + 2 < s.length), ¬ (s[i]'(by omega) = s[i + 1]'(by omega) ∧ s[i + 1]'(by omega) = s[i + 2]'hi)) →
      (∀ (hs : s ≠ []), outdegList (tourList w'.1) (s.getLast hs) = 1 →
        ∃ hlen2 : 2 ≤ s.length, s[s.length - 2]'(by omega) = s.getLast hs) →
      -- Actually even simpler: pass a flag `prev_eq` or do strong induction on `s.length`, stripping 2 when `a = b` and 1 when `a ≠ b`!!
      True := fun _ _ _ _ _ _ _ => trivial
  clear hlin
  -- Strong induction on suffix length: if `w'.1 = pref ++ s` and `pref` does not end with `s.head` (when both nonempty),
  -- then `((s.zip (s.drop 1 ++ [x])).filter (p.1 ≠ p.2)).flatMap f = s`!
  have hsuff : ∀ (m : ℕ) (pref s : List V),
      s.length ≤ m → w'.1 = pref ++ s →
      (∀ (hp : pref ≠ []) (hs : s ≠ []), pref.getLast hp ≠ s.head hs) →
      ((s.zip (s.drop 1 ++ [w'.1.head hne])).filter (fun p => decide (p.1 ≠ p.2))).flatMap f = s := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro pref s hlen hw_split hbdry
      cases s with
      | nil => simp
      | cons a t =>
        cases t with
        | nil =>
          -- s = [a], so a = w'.1.getLast hne ≠ w'.1.head hne!
          have ha_last : a = w'.1.getLast hne := by
            simp [hw_split]
          have hax : a ≠ w'.1.head hne := ha_last ▸ hnowrap
          -- Could outdegList (tourList w'.1) a = 1?
          -- Only if a appears twice consecutively in w'.1, which since a is at the very end means pref ends with a!
          -- Contradicts hbdry!
          have hdeg_ne1 : outdegList (tourList w'.1) a ≠ 1 := by
            intro h1
            obtain ⟨i, hi, hi1, hi2⟩ := (hdeg_char a).mp h1
            have hlast_idx : w'.1[w'.1.length - 1]'(by have := List.length_pos_iff.mpr hne; omega) = a := by
              rw [← List.getLast_eq_getElem]; exact ha_last.symm
            -- The 2 occurrences of a in w'.1 are i and i + 1; since w'.1.length - 1 also has a, i + 1 = w'.1.length - 1!
            have hi1_eq : i + 1 = w'.1.length - 1 := by
              by_contra hne_idx
              let S : Finset (Fin w'.1.length) := {⟨i, by omega⟩, ⟨i + 1, hi⟩, ⟨w'.1.length - 1, by have := List.length_pos_iff.mpr hne; omega⟩}
              have hScard : S.card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                all_goals simp [Fin.ext_iff]; omega
              have hsub : S ⊆ Finset.univ.filter (fun j : Fin w'.1.length => w'.1[j.1] == a) := by
                intro j hj
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
                rcases hj with rfl | rfl | rfl
                · exact hi1
                · exact hi2
                · exact hlast_idx
              have hle := Finset.card_le_card hsub
              have hfin : (Finset.univ.filter (fun j : Fin w'.1.length => w'.1[j.1] == a)).card = w'.1.count a :=
                card_filter_fin_eq_count w'.1 a
              rw [w'.2.1] at hfin; omega
            -- Therefore pref is nonempty and pref.getLast = w'.1[i] = a = [a].head!
            have hp_len : pref.length = w'.1.length - 1 := by
              have := congrArg List.length hw_split; simp at this; omega
            have hp_ne : pref ≠ [] := List.ne_nil_of_length_pos (by omega)
            apply hbdry hp_ne (List.cons_ne_nil _ _)
            rw [List.getLast_eq_getElem, List.head_cons]
            have : w'.1[i]'(by omega) = pref[pref.length - 1]'(by omega) := by
              simp only [hw_split, List.getElem_append_left (show i < pref.length by omega)]
              congr 1; omega
            rw [← this, hi1]
          simp [f, hax, hdeg_ne1]
        | cons b u =>
          by_cases hab : a = b
          · subst hab
            -- `s = a :: a :: u`: so outdeg a = 1! And `u` cannot start with `a` (count a = 2)!
            have hdeg1 : outdegList (tourList w'.1) a = 1 := by
              rw [hdeg_char]
              refine ⟨pref.length, by rw [hw_split]; simp, ?_, ?_⟩
              · simp [hw_split, List.getElem_append_right le_rfl]
              · simp [hw_split, List.getElem_append_right (show pref.length ≤ pref.length + 1 by omega)]
            have hu_head : ∀ (hu : u ≠ []), a ≠ u.head hu := by
              intro hu hhead
              obtain ⟨c, u', hu_eq⟩ := List.exists_cons_of_ne_nil hu
              simp only [hu_eq, List.head_cons] at hhead
              subst hhead
              have hc := w'.2.1 a
              rw [hw_split, hu_eq, List.count_append, List.count_cons_self,
                List.count_cons_self, List.count_cons_self] at hc
              omega
            cases hu_eq : u with
            | nil =>
              have ha_last : a = w'.1.getLast hne := by simp [hw_split, hu_eq]
              have hax : a ≠ w'.1.head hne := ha_last ▸ hnowrap
              simp [f, hax, hdeg1]
            | cons c u' =>
              have hac : a ≠ c := by simpa [hu_eq] using hu_head (by rw [hu_eq]; exact List.cons_ne_nil _ _)
              have hih := ih (c :: u').length (by simp [hu_eq] at hlen ⊢; omega) (pref ++ [a, a]) (c :: u') le_rfl
                (by rw [hw_split, hu_eq]; simp [List.append_assoc])
                (fun _ _ => by simpa using hac)
              simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.zip_cons_cons,
                List.filter_cons, ne_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true hac]
              rw [List.flatMap_cons]
              simp only [f, hdeg1, ↓reduceIte, List.cons_append, List.nil_append]
              exact congrArg (a :: a :: ·) (by simpa only [List.drop_succ_cons, List.drop_zero] using hih)
          · -- `a ≠ b`: so `a` has NO adjacent equal occurrence at `pref.length`!
            -- Could `a` have an adjacent equal occurrence elsewhere? NO, because `w'.1.count a = 2` and `a` occurs at `pref.length`!
            have hdeg_ne1 : outdegList (tourList w'.1) a ≠ 1 := by
              intro h1
              obtain ⟨i, hi, hi1, hi2⟩ := (hdeg_char a).mp h1
              -- i and i+1 are the two occurrences of a; since pref.length is also an occurrence of a,
              -- either pref.length = i (so b = w'[i+1] = a, contradicting hab)
              -- or pref.length = i + 1 (so pref.getLast = w'[i] = a, contradicting hbdry)!
              have hpl : pref.length < w'.1.length := by rw [hw_split]; simp
              have hpa : w'.1[pref.length]'hpl = a := by
                simp [hw_split, List.getElem_append_right le_rfl]
              have hcases : pref.length = i ∨ pref.length = i + 1 := by
                by_contra hneither
                push Not at hneither
                let S : Finset (Fin w'.1.length) := {⟨i, by omega⟩, ⟨i + 1, hi⟩, ⟨pref.length, hpl⟩}
                have hScard : S.card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                  all_goals simp [Fin.ext_iff]; omega
                have hsub : S ⊆ Finset.univ.filter (fun j : Fin w'.1.length => w'.1[j.1] == a) := by
                  intro j hj
                  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
                  rcases hj with rfl | rfl | rfl
                  · exact hi1
                  · exact hi2
                  · exact hpa
                have hle := Finset.card_le_card hsub
                have hfin : (Finset.univ.filter (fun j : Fin w'.1.length => w'.1[j.1] == a)).card = w'.1.count a :=
                  card_filter_fin_eq_count w'.1 a
                rw [w'.2.1] at hfin; omega
              rcases hcases with hpi | hpi1
              · apply hab
                have hb_eq : w'.1[pref.length + 1]'(by rw [hw_split]; simp) = b := by
                  simp [hw_split, List.getElem_append_right (show pref.length ≤ pref.length + 1 by omega)]
                simp only [hpi] at hb_eq
                exact hi2.symm.trans hb_eq
              · have hp_ne : pref ≠ [] := List.ne_nil_of_length_pos (by omega)
                apply hbdry hp_ne (List.cons_ne_nil _ _)
                rw [List.getLast_eq_getElem, List.head_cons]
                have : w'.1[i]'(by omega) = pref[pref.length - 1]'(by omega) := by
                  simp only [hw_split, List.getElem_append_left (show i < pref.length by omega)]
                  congr 1; omega
                rw [← this, hi1]
            have hih := ih (b :: u).length (by simp at hlen ⊢; omega) (pref ++ [a]) (b :: u) le_rfl
              (by rw [hw_split]; simp [List.append_assoc])
              (fun _ _ => by simpa using hab)
            simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.zip_cons_cons,
              List.filter_cons, decide_eq_true hab, ↓reduceIte]
            rw [List.flatMap_cons]
            simp only [f, hdeg_ne1, ↓reduceIte, List.singleton_append]
            exact congrArg (a :: ·) (by simpa only [List.drop_succ_cons, List.drop_zero] using hih)
  exact hsuff w'.1.length [] w'.1 le_rfl rfl (fun hp _ => (hp rfl).elim)

/-! ### Section 6: Bridge between `HasUniqueListTour` and `HasUniqueEulerianTour` -/

private lemma finRotate_pow_val (q k : ℕ) (i : Fin q) :
    ((finRotate q ^ k) i).val = (i.val + k) % q := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    have hpos : 0 < q := by have := i.2; omega
    have : NeZero q := ⟨by omega⟩
    by_cases hq1 : q = 1
    · subst hq1
      have := ((finRotate 1 ^ (k + 1)) i).2
      omega
    · rw [_root_.pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
      have h1 : (1 : Fin q).val = 1 := by
        simp [Nat.mod_eq_of_lt (show 1 < q by omega)]
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma list_of_eulerianTour {n q : ℕ} {G : Digraph (Fin n)} (t : Fin q ≃ Arc G)
    (ht : IsEulerianTour G t) :
    IsListTour G ((List.finRange q).map fun i => (t i).1) := by
  set l := (List.finRange q).map fun i => (t i).1
  refine ⟨?_, ?_, ?_⟩
  · exact (List.nodup_finRange q).map fun i j h => t.injective (Subtype.ext h)
  · intro e
    simp only [l, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (t i).2
    · intro he; exact ⟨t.symm ⟨e, he⟩, by simp⟩
  · intro p hp
    rw [mem_cyclicPairs_iff] at hp
    rcases hp with ⟨i, hi, rfl⟩
    have hiq : i < q := by simpa [l] using hi
    have hlen : l.length = q := by simp [l]
    have hmod : (i + 1) % q = (finRotate q ⟨i, hiq⟩).val := by
      have := finRotate_pow_val q 1 ⟨i, hiq⟩
      simpa using this.symm
    have h1 : l[i]'hi = (t ⟨i, hiq⟩).1 := by simp [l]
    have h2 : l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) = (t (finRotate q ⟨i, hiq⟩)).1 := by
      simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      congr 2; apply Fin.ext; simpa [hlen] using hmod
    rw [h1, h2]
    exact ht ⟨i, hiq⟩

private lemma eulerianTour_of_list {n : ℕ} {G : Digraph (Fin n)} {l : List (Fin n × Fin n)}
    (hl : IsListTour G l) :
    ∃ t : Fin l.length ≃ Arc G, IsEulerianTour G t ∧
      (List.finRange l.length).map (fun i => (t i).1) = l := by
  let f : Fin l.length → Arc G := fun i => ⟨l[i.1]'i.2, (hl.2.1 _).mp (List.getElem_mem i.2)⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j h
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hl.1).mp (congrArg Subtype.val h)
    · rintro ⟨e, he⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hl.2.1 e).mpr he)
      exact ⟨⟨i, hi⟩, rfl⟩
  let t : Fin l.length ≃ Arc G := Equiv.ofBijective f hbij
  refine ⟨t, ?_, ?_⟩
  · intro i
    have hpos : 0 < l.length := by have := i.2; omega
    have hcp : (l[i.1]'i.2, l[(i.1 + 1) % l.length]'(Nat.mod_lt _ hpos)) ∈ cyclicPairs l := by
      rw [mem_cyclicPairs_iff]; exact ⟨i.1, i.2, rfl⟩
    have hrot : (finRotate l.length i).val = (i.1 + 1) % l.length := by
      simpa using finRotate_pow_val l.length 1 i
    have h1 : (t i).1 = l[i.1]'i.2 := rfl
    have h2 : (t (finRotate l.length i)).1 = l[(i.1 + 1) % l.length]'(Nat.mod_lt _ hpos) := by
      change l[(finRotate l.length i).val]'_ = _; congr 1
    rw [h1, h2]
    exact hl.2.2 _ hcp
  · apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂; simp [t, f]

private lemma hasUniqueEulerianTour_iff_hasUniqueListTour {n : ℕ} (G : Digraph (Fin n)) :
    HasUniqueEulerianTour G ↔ HasUniqueListTour G := by
  constructor
  · rintro ⟨q, t, ht, huniq⟩
    refine ⟨(List.finRange q).map (fun i => (t i).1), list_of_eulerianTour t ht, ?_⟩
    intro l' hl'
    obtain ⟨t', ht', hl'_eq⟩ := eulerianTour_of_list hl'
    have hq : l'.length = q := by
      have h1 : Nat.card (Fin l'.length) = Nat.card (Arc G) := Nat.card_congr t'
      have h2 : Nat.card (Fin q) = Nat.card (Arc G) := Nat.card_congr t
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 h2; omega
    subst hq
    obtain ⟨k, hk⟩ := huniq t' ht'
    refine ⟨k, hl'_eq.symm.trans ?_⟩
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.length_map, List.length_finRange] at hi₁
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_rotate, List.length_map,
        List.length_finRange, Fin.cast_mk]
      have hrot : (finRotate l'.length ^ k) ⟨i, hi₁⟩ = ⟨(i + k) % l'.length, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; exact finRotate_pow_val l'.length k ⟨i, hi₁⟩
      rw [hk ⟨i, hi₁⟩, hrot]
  · rintro ⟨l, hl, huniq⟩
    obtain ⟨t, ht, hmap⟩ := eulerianTour_of_list hl
    refine ⟨l.length, t, ht, ?_⟩
    intro t' ht'
    have hl' := list_of_eulerianTour t' ht'
    obtain ⟨k, hk⟩ := huniq _ hl'
    refine ⟨k, fun i => ?_⟩
    apply Subtype.ext
    have hget : ((List.finRange l.length).map (fun j => (t' j).1))[i.1]'(by simp) =
        (l.rotate k)[i.1]'(by rw [List.length_rotate]; exact i.2) := by
      simp only [hk]
    have h1 : ((List.finRange l.length).map (fun j => (t' j).1))[i.1]'(by simp) = (t' i).1 := by simp
    have h2 : (l.rotate k)[i.1]'(by rw [List.length_rotate]; exact i.2) =
        (t ((finRotate l.length ^ k) i)).1 := by
      rw [List.getElem_rotate]
      have hrot : ((finRotate l.length ^ k) i).val = (i.1 + k) % l.length :=
        finRotate_pow_val l.length k i
      have ht_get : ∀ j : Fin l.length, (t j).1 = l[j.1]'j.2 := fun j => by
        have h : ((List.finRange l.length).map (fun r => (t r).1))[j.1]'(by simp) = l[j.1]'j.2 := by
          simp only [hmap]
        simpa using h
      rw [ht_get]; congr 1; exact hrot.symm
    exact h1.symm.trans (hget.trans h2)

/-! ### Section 7: Final `2n`-to-1 bijection `GoodList (Fin n) ≃ Counted n × Fin (2 * n)` -/

private lemma toDigraph_mem_counted {n : ℕ} (hn : 2 ≤ n) (w : GoodList (Fin n)) :
    toDigraph w.1 ∈ Counted n := by
  refine ⟨fun v h => h.1 rfl, ?_, ?_⟩
  · intro v
    by_contra hno
    push Not at hno
    have hne : w.1 ≠ [] := List.ne_nil_of_length_pos (by rw [goodList_length, Fintype.card_fin]; omega)
    have hv_mem : v ∈ w.1 := List.count_pos_iff.mp (by rw [w.2.1]; omega)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv_mem
    have hall : ∀ k, w.1[(j + k) % w.1.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) = v := by
      intro k
      induction k with
      | zero => simpa [Nat.mod_eq_of_lt hj] using hjv
      | succ k ih =>
        have hpair : (v, w.1[((j + k) % w.1.length + 1) % w.1.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))) ∈ cyclicPairs w.1 := by
          rw [mem_cyclicPairs_iff]
          refine ⟨(j + k) % w.1.length, Nat.mod_lt _ (List.length_pos_iff.mpr hne), ?_⟩
          rw [ih]
        have hmod : ((j + k) % w.1.length + 1) % w.1.length = (j + (k + 1)) % w.1.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simp only [hmod] at hpair
        by_contra hne'
        exact (hno _).1 ⟨Ne.symm hne', hpair⟩
    have hcnt_all : w.1.count v = w.1.length := by
      rw [List.count_eq_length]
      intro y hy
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
      have := hall (w.1.length + m - j)
      have hmod : (j + (w.1.length + m - j)) % w.1.length = m := by
        rw [show j + (w.1.length + m - j) = m + w.1.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      simpa [hmod] using this.symm
    rw [w.2.1, goodList_length, Fintype.card_fin] at hcnt_all
    omega
  · rw [hasUniqueEulerianTour_iff_hasUniqueListTour]
    exact unique_tour_toDigraph (by simpa using hn) w

private lemma counted_surj {n : ℕ} (G : Counted n) :
    ∃ w : GoodList (Fin n), toDigraph w.1 = G.1 := by
  obtain ⟨hloop, hiso, htour⟩ := G.2
  rw [hasUniqueEulerianTour_iff_hasUniqueListTour] at htour
  obtain ⟨l, hl, huniq⟩ := htour
  exact ⟨⟨expandTour l, expandTour_count hl hiso huniq, expandTour_nonCrossing hl hiso huniq⟩,
    toDigraph_expandTour hl hloop⟩

private lemma toDigraph_eq_iff_rotate {n : ℕ} (hn : 2 ≤ n) (w₁ w₂ : GoodList (Fin n)) :
    toDigraph w₁.1 = toDigraph w₂.1 ↔ ∃ k : Fin (2 * n), w₂ = rotateGood k.1 w₁ := by
  constructor
  · intro heq
    have huniq := unique_tour_toDigraph (by simpa using hn) w₁
    obtain ⟨m, hm⟩ := (unique_tour_toDigraph_aux n hn (Fin n) (Fintype.card_fin n) w₁)
      (tourList w₂.1) (by rw [heq]; exact isListTour_tourList w₂)
    obtain ⟨r₁, hr₁⟩ := expandTour_tourList_rotate (by simpa using hn) w₁
    obtain ⟨r₂, hr₂⟩ := expandTour_tourList_rotate (by simpa using hn) w₂
    obtain ⟨r_m, hr_m⟩ := expandTour_rotate (tourList w₁.1) m
    have hrot_eq : w₂.1.rotate r₂ = w₁.1.rotate (r₁ + r_m) := by
      rw [← hr₂, hm, hr_m, hr₁, List.rotate_rotate]
    have hlen2 : w₂.1.length = 2 * n := by rw [goodList_length, Fintype.card_fin]
    have hpos : 0 < 2 * n := by omega
    let s := (2 * n - r₂ % (2 * n)) % (2 * n)
    refine ⟨⟨(r₁ + r_m + s) % (2 * n), Nat.mod_lt _ hpos⟩, ?_⟩
    apply Subtype.ext
    change w₂.1 = w₁.1.rotate ((r₁ + r_m + s) % (2 * n))
    have h1 : w₂.1 = (w₂.1.rotate r₂).rotate s := by
      rw [List.rotate_rotate, ← List.rotate_mod, hlen2]
      have h0 : (r₂ + s) % (2 * n) = 0 := by
        by_cases hz : r₂ % (2 * n) = 0
        · simp [s, hz]
        · have hlt : r₂ % (2 * n) < 2 * n := Nat.mod_lt _ hpos
          rw [Nat.add_mod, show s % (2 * n) = 2 * n - r₂ % (2 * n) by
            dsimp [s]; rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega)],
            Nat.add_sub_cancel' (le_of_lt hlt), Nat.mod_self]
      rw [h0, List.rotate_zero]
    rw [h1, hrot_eq, List.rotate_rotate, ← List.rotate_mod w₁.1 (r₁ + r_m + s),
      goodList_length, Fintype.card_fin]
  · rintro ⟨k, rfl⟩
    exact (toDigraph_rotate w₁.1 k.1).symm

private lemma card_counted_eq (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Counted n) = (n - 1)! * catalan n / 2 := by
  let rep : Counted n → GoodList (Fin n) := fun G => (counted_surj G).choose
  have hrep : ∀ G : Counted n, toDigraph (rep G).1 = G.1 := fun G => (counted_surj G).choose_spec
  let f : Counted n × Fin (2 * n) → GoodList (Fin n) := fun p => rotateGood p.2.1 (rep p.1)
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨G₁, k₁⟩ ⟨G₂, k₂⟩ heq
      change rotateGood k₁.1 (rep G₁) = rotateGood k₂.1 (rep G₂) at heq
      have hG : G₁ = G₂ := by
        apply Subtype.ext
        calc
          G₁.1 = toDigraph (rep G₁).1 := (hrep G₁).symm
          _ = toDigraph (rotateGood k₁.1 (rep G₁)).1 := (toDigraph_rotate _ _).symm
          _ = toDigraph (rotateGood k₂.1 (rep G₂)).1 := by rw [heq]
          _ = toDigraph (rep G₂).1 := toDigraph_rotate _ _
          _ = G₂.1 := hrep G₂
      subst hG
      have hk : k₁ = k₂ := by
        have hinj := goodList_rotate_injective (by simpa using hn) (rep G₁)
        have hfin_eq : (⟨k₁.1, by rw [Fintype.card_fin]; exact k₁.2⟩ : Fin (2 * Fintype.card (Fin n))) =
            ⟨k₂.1, by rw [Fintype.card_fin]; exact k₂.2⟩ := hinj heq
        have hval : k₁.1 = k₂.1 := congrArg (@Fin.val (2 * Fintype.card (Fin n))) hfin_eq
        exact Fin.ext hval
      exact Prod.ext rfl hk
    · intro w
      let G : Counted n := ⟨toDigraph w.1, toDigraph_mem_counted hn w⟩
      have heq : toDigraph (rep G).1 = toDigraph w.1 := hrep G
      obtain ⟨k, hk⟩ := (toDigraph_eq_iff_rotate hn (rep G) w).mp heq
      exact ⟨(G, k), hk.symm⟩
  have hcard : Nat.card (Counted n × Fin (2 * n)) = Nat.card (GoodList (Fin n)) :=
    Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (2 * n)), Fintype.card_fin,
    card_goodList, Fintype.card_fin] at hcard
  have hmul : Nat.card (Counted n) * (2 * n) = (n - 1)! * catalan n * n := by
    rw [hcard]
    have hn1 : n ! = n * (n - 1)! := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    rw [hn1]; ring
  have h2 : Nat.card (Counted n) * 2 = (n - 1)! * catalan n := by
    have : (Nat.card (Counted n) * 2) * n = ((n - 1)! * catalan n) * n := by
      calc
        (Nat.card (Counted n) * 2) * n = Nat.card (Counted n) * (2 * n) := by ring
        _ = (n - 1)! * catalan n * n := hmul
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  rw [← h2, Nat.mul_div_cancel _ (by omega)]

end MO366383Proof

theorem OMA.solution : type_of% @OMA.S_mo_366383.main := by
  intro n hn
  have h1 := MO366383Proof.card_counted_eq n hn
  exact ⟨h1, h1.trans (MO366383Proof.closed_form_eq n hn)⟩



