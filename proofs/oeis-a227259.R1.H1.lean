import OMAReductions.R_oeis_a227259_R1
import Mathlib.Tactic

namespace OMA.A227259Proof
open OMA.S_oeis_a227259

def nb (r : Row) (j : Fin 3) : ℕ := r.val / 2 ^ (2 - j.val) % 2

lemma bits_val : ∀ (r : Row) (j : Fin 3), (bits r j).val = nb r j := by decide

def lab (r s : Row) : ℕ :=
  (if nb r 0 + nb r 1 + nb s 0 + nb s 1 ≤ 2 then 2 else 0) +
  (if nb r 1 + nb r 2 + nb s 1 + nb s 2 ≤ 2 then 1 else 0)

lemma label_val : ∀ r s : Row, (label r s).val = lab r s := by decide

lemma rowLex_iff (r s : Row) : rowLex r s ↔ r ≤ s := by
  fin_cases r <;> fin_cases s <;> simp [rowLex, lexLE, bits]

def cond (c : Bool) (xs ys : List ℕ) : Prop := c = true ∨ lexLE xs ys

lemma cond_cons (c : Bool) (x y : ℕ) (xs ys : List ℕ) :
    cond c (x :: xs) (y :: ys) ↔ (c = true ∨ x ≤ y) ∧ cond (c || decide (x < y)) xs ys := by
  unfold cond
  cases c
  · simp only [lexLE, Bool.false_eq_true, false_or, Bool.false_or, decide_eq_true_eq]
    rcases lt_trichotomy x y with h | h | h
    · simp [h, h.le]
    · subst h; simp
    · constructor
      · rintro (h' | ⟨h', _⟩) <;> omega
      · rintro ⟨h', _⟩; omega
  · simp

lemma cond_nil (c : Bool) : cond c [] [] := Or.inr trivial

lemma column_cons (s : Row) (rs : List Row) (j : Fin 3) :
    column (s :: rs) j = nb s j :: column rs j := by
  simp [column, bits_val]

lemma column_length (rs : List Row) (j : Fin 3) : (column rs j).length = rs.length := by
  simp [column]

/-- Valid tails after row `r`, with column-order flags. -/
def Acc (r : Row) (c0 c1 : Bool) (w : List Symbol) : Prop :=
  ∃ rest : List Row, rest.length = w.length ∧ rowsOrdered (r :: rest) ∧
    cond c0 (column rest 0) (column rest 1) ∧ cond c1 (column rest 1) (column rest 2) ∧
    thresholds (r :: rest) = w

lemma acc_nil (r : Row) (c0 c1 : Bool) : Acc r c0 c1 [] :=
  ⟨[], rfl, trivial, cond_nil _, cond_nil _, rfl⟩

lemma acc_cons (r : Row) (c0 c1 : Bool) (a : Symbol) (w : List Symbol) :
    Acc r c0 c1 (a :: w) ↔ ∃ s : Row, r ≤ s ∧ lab r s = a.val ∧
      (c0 = true ∨ nb s 0 ≤ nb s 1) ∧ (c1 = true ∨ nb s 1 ≤ nb s 2) ∧
      Acc s (c0 || decide (nb s 0 < nb s 1)) (c1 || decide (nb s 1 < nb s 2)) w := by
  constructor
  · rintro ⟨rest, hl, ho, h0, h1, ht⟩
    cases rest with
    | nil => simp at hl
    | cons s rest =>
      simp only [rowsOrdered, thresholds, List.cons.injEq] at ho ht
      rw [column_cons, column_cons, cond_cons] at h0
      rw [column_cons, column_cons, cond_cons] at h1
      refine ⟨s, (rowLex_iff r s).mp ho.1, ?_, h0.1, h1.1, rest, ?_, ho.2, h0.2, h1.2, ht.2⟩
      · rw [← label_val, ht.1]
      · simpa using hl
  · rintro ⟨s, hrs, hl, h0, h1, rest, hlen, ho, hc0, hc1, ht⟩
    refine ⟨s :: rest, by simp [hlen], ⟨(rowLex_iff r s).mpr hrs, ho⟩, ?_, ?_, ?_⟩
    · rw [column_cons, column_cons, cond_cons]; exact ⟨h0, hc0⟩
    · rw [column_cons, column_cons, cond_cons]; exact ⟨h1, hc1⟩
    · simp only [thresholds, ht, List.cons.injEq, and_true]
      exact Fin.ext (by rw [label_val, hl])

lemma actualImage_iff (w : List Symbol) :
    actualImage w ↔ ∃ r : Row, nb r 0 ≤ nb r 1 ∧ nb r 1 ≤ nb r 2 ∧
      Acc r (decide (nb r 0 < nb r 1)) (decide (nb r 1 < nb r 2)) w := by
  constructor
  · rintro ⟨rs, hl, ho, hc, ht⟩
    cases rs with
    | nil => simp at hl
    | cons r rest =>
      obtain ⟨h0, h1⟩ := hc
      have h0' : cond false (column (r :: rest) 0) (column (r :: rest) 1) := Or.inr h0
      have h1' : cond false (column (r :: rest) 1) (column (r :: rest) 2) := Or.inr h1
      rw [column_cons, column_cons, cond_cons] at h0' h1'
      simp only [Bool.false_eq_true, false_or, Bool.false_or] at h0' h1'
      exact ⟨r, h0'.1, h1'.1, rest, by simpa using hl, ho, h0'.2, h1'.2, ht⟩
  · rintro ⟨r, h0, h1, rest, hl, ho, hc0, hc1, ht⟩
    refine ⟨r :: rest, by simp [hl], ho, ⟨?_, ?_⟩, ht⟩
    · have : cond false (column (r :: rest) 0) (column (r :: rest) 1) := by
        rw [column_cons, column_cons, cond_cons]
        exact ⟨Or.inr h0, by simpa using hc0⟩
      rcases this with h | h
      · simp at h
      · exact h
    · have : cond false (column (r :: rest) 1) (column (r :: rest) 2) := by
        rw [column_cons, column_cons, cond_cons]
        exact ⟨Or.inr h1, by simpa using hc1⟩
      rcases this with h | h
      · simp at h
      · exact h

abbrev St := Row × Bool × Bool

def trans (st : St) (a : Symbol) (st' : St) : Bool :=
  decide (st.1 ≤ st'.1) && decide (lab st.1 st'.1 = a.val) &&
  (st.2.1 || decide (nb st'.1 0 ≤ nb st'.1 1)) && (st.2.2 || decide (nb st'.1 1 ≤ nb st'.1 2)) &&
  (st'.2.1 == (st.2.1 || decide (nb st'.1 0 < nb st'.1 1))) &&
  (st'.2.2 == (st.2.2 || decide (nb st'.1 1 < nb st'.1 2)))

def allSt : List St :=
  (List.finRange 8).flatMap fun r => [(r, false, false), (r, false, true), (r, true, false), (r, true, true)]

lemma mem_allSt (st : St) : st ∈ allSt := by
  obtain ⟨r, b0, b1⟩ := st
  cases b0 <;> cases b1 <;> simp [allSt]

def accB : List Symbol → St → Bool
  | [], _ => true
  | a :: w, st => allSt.any fun st' => trans st a st' && accB w st'

lemma acc_iff (w : List Symbol) :
    ∀ (r : Row) (c0 c1 : Bool), Acc r c0 c1 w ↔ accB w (r, c0, c1) = true := by
  induction w with
  | nil => intro r c0 c1; simp [accB, acc_nil]
  | cons a w ih =>
    intro r c0 c1
    rw [acc_cons]
    simp only [accB, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨s, h1, h2, h3, h4, h5⟩
      refine ⟨(s, _, _), mem_allSt _, ?_, (ih _ _ _).mp h5⟩
      cases c0 <;> cases c1 <;> simp_all [trans]
    · rintro ⟨⟨s, d0, d1⟩, -, ht, hacc⟩
      simp only [trans, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at ht
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ht
      rw [h5, h6] at hacc
      exact ⟨s, h1, h2, h3, h4, (ih _ _ _).mpr hacc⟩

def step (S : List St) (a : Symbol) : List St :=
  allSt.filter fun st' => S.any fun st => trans st a st'

lemma any_step (S : List St) (a : Symbol) (w : List Symbol) :
    S.any (accB (a :: w)) = (step S a).any (accB w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, accB, step, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨st, hS, st', -, ht, hw⟩
    exact ⟨st', ⟨mem_allSt _, st, hS, ht⟩, hw⟩
  · rintro ⟨st', ⟨-, st, hS, ht⟩, hw⟩
    exact ⟨st, hS, st', mem_allSt _, ht, hw⟩

def δ : Fin 7 → Symbol → Fin 7 :=
  ![![1, 2, 3, 4], ![1, 2, 2, 2], ![2, 2, 2, 2], ![5, 5, 3, 6], ![1, 5, 3, 4], ![1, 5, 2, 2],
    ![1, 5, 2, 6]]

def live : Fin 7 → List Symbol → Bool
  | q, [] => q != 2
  | q, a :: w => live (δ q a) w

def S0 : List St := [(0, false, false), (1, false, true), (3, true, false), (7, false, false)]

def RC : List (List St × Fin 7) := [
  (S0, 0),
  ([(7, false, false), (7, true, false)], 1),
  ([], 2),
  ([(3, true, false), (3, true, true), (5, true, true), (7, false, true)], 3),
  ([(0, false, false), (1, false, true), (2, true, true), (3, true, false), (4, true, false), (6, false, true), (7, false, false)], 4),
  ([(6, true, true), (7, false, true), (7, true, false), (7, true, true)], 5),
  ([(6, true, true)], 5),
  ([(3, true, false), (3, true, true), (5, true, true)], 3),
  ([(4, true, false), (4, true, true), (5, true, true)], 6),
  ([(7, false, false), (7, false, true), (7, true, false), (7, true, true)], 1),
  ([(6, false, true), (6, true, true), (7, true, false)], 5),
  ([(0, false, false), (1, false, true), (2, true, true), (3, true, false), (4, true, false), (4, true, true), (5, true, true), (6, false, true), (7, false, false)], 4),
  ([(7, false, true), (7, true, false), (7, true, true)], 1),
  ([(7, true, true)], 1),
  ([(6, true, true), (7, true, false), (7, true, true)], 5),
  ([(6, false, true), (6, true, true)], 5),
  ([(6, false, true), (6, true, true), (7, true, false), (7, true, true)], 5),
  ([(7, true, false), (7, true, true)], 1),
  ([(7, false, true), (7, true, true)], 1)
]

lemma rc_nil : ∀ p ∈ RC, p.1.any (fun _ => true) = (p.2 != 2) := by decide

lemma rc_step : ∀ p ∈ RC, ∀ a : Symbol, ∃ p' ∈ RC, p'.1 = step p.1 a ∧ p'.2 = δ p.2 a := by
  decide

lemma any_live (w : List Symbol) : ∀ p ∈ RC, p.1.any (accB w) = live p.2 w := by
  induction w with
  | nil => intro p hp; exact rc_nil p hp
  | cons a w ih =>
    intro p hp
    obtain ⟨p', hp', h1, h2⟩ := rc_step p hp a
    rw [any_step, ← h1, ih p' hp', h2]
    rfl

lemma S0_spec : ∀ st ∈ S0, nb st.1 0 ≤ nb st.1 1 ∧ nb st.1 1 ≤ nb st.1 2 ∧
    st.2.1 = decide (nb st.1 0 < nb st.1 1) ∧ st.2.2 = decide (nb st.1 1 < nb st.1 2) := by
  decide

lemma S0_complete : ∀ r : Row, nb r 0 ≤ nb r 1 → nb r 1 ≤ nb r 2 →
    (r, decide (nb r 0 < nb r 1), decide (nb r 1 < nb r 2)) ∈ S0 := by
  decide

lemma actualImage_iff_live (w : List Symbol) : actualImage w ↔ live 0 w = true := by
  rw [actualImage_iff, ← any_live w (S0, 0) (by simp [RC]), List.any_eq_true]
  constructor
  · rintro ⟨r, h0, h1, hA⟩
    exact ⟨_, S0_complete r h0 h1, (acc_iff w _ _ _).mp hA⟩
  · rintro ⟨⟨r, d0, d1⟩, hm, hA⟩
    obtain ⟨h0, h1, e0, e1⟩ := S0_spec _ hm
    simp only at e0 e1 h0 h1
    rw [e0, e1] at hA
    exact ⟨r, h0, h1, (acc_iff w _ _ _).mpr hA⟩

/-! Counting. -/

lemma card_succ {β : Type} [Fintype β] [DecidableEq β] {n : ℕ} (P : β → (Fin n → β) → Prop)
    [∀ a v, Decidable (P a v)] :
    (Finset.univ.filter fun w : Fin (n + 1) → β => P (w 0) (Fin.tail w)).card =
      ∑ a, (Finset.univ.filter (P a)).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => β).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

def cnt (q : Fin 7) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Symbol => live q (List.ofFn w) = true).card

lemma cnt_succ (q : Fin 7) (n : ℕ) : cnt q (n + 1) = ∑ a : Symbol, cnt (δ q a) n := by
  unfold cnt
  have : ∀ w : Fin (n + 1) → Symbol,
      live q (List.ofFn w) = live (δ q (w 0)) (List.ofFn (Fin.tail w)) := by
    intro w; rw [List.ofFn_succ]; rfl
  simp_rw [this]
  exact card_succ (fun a v => live (δ q a) (List.ofFn v) = true)

lemma cnt_zero (q : Fin 7) : cnt q 0 = if q = 2 then 0 else 1 := by
  fin_cases q <;> rfl

def U (k n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Fin 3 => ∑ i, (w i).val ≤ k).card

lemma U_zero (k : ℕ) : U k 0 = 1 := by
  simp [U]

lemma U_shift (d k n : ℕ) :
    (Finset.univ.filter fun v : Fin n → Fin 3 => d + ∑ i, (v i).val ≤ k).card =
      if d ≤ k then U (k - d) n else 0 := by
  split_ifs with h
  · unfold U
    congr 1
    apply Finset.filter_congr
    intro v _
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    omega

lemma U_succ (k n : ℕ) : U k (n + 1) =
    (if 0 ≤ k then U (k - 0) n else 0) + (if 1 ≤ k then U (k - 1) n else 0) +
      (if 2 ≤ k then U (k - 2) n else 0) := by
  have h := card_succ (n := n) (fun (d : Fin 3) (v : Fin n → Fin 3) => d.val + ∑ i, (v i).val ≤ k)
  have e : U k (n + 1) = (Finset.univ.filter fun w : Fin (n + 1) → Fin 3 =>
      (w 0).val + ∑ i, (Fin.tail w i).val ≤ k).card := by
    unfold U
    simp_rw [Fin.sum_univ_succ]
    rfl
  rw [e, h, Fin.sum_univ_three]
  simp only [U_shift]
  rfl

lemma key (n : ℕ) : cnt 0 n = U 4 n ∧ cnt 1 n = U 0 n ∧ cnt 2 n = 0 ∧ cnt 5 n = U 1 n ∧
    cnt 6 n = U 2 n ∧ cnt 3 n + U 1 n = U 3 n + U 2 n ∧ cnt 4 n + U 0 n = U 4 n + U 1 n := by
  induction n with
  | zero => simp [cnt_zero, U_zero]
  | succ n ih =>
    simp only [cnt_succ, U_succ, Fin.sum_univ_four]
    simp [δ]
    omega

end OMA.A227259Proof

theorem OMA.solution : OMA.R_oeis_a227259_R1.H1 := by
  intro n _
  have h1 : OMA.S_oeis_a227259.arrayCount n = OMA.A227259Proof.cnt 0 n := by
    unfold OMA.S_oeis_a227259.arrayCount OMA.A227259Proof.cnt
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact OMA.A227259Proof.actualImage_iff_live _
  rw [h1]
  exact (OMA.A227259Proof.key n).1
