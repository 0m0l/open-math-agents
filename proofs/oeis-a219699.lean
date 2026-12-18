import OMAStatements.S_oeis_a219699
import Mathlib

/-!
Proof of Barker's conjectures for OEIS A219699.

Reading the source array row by row as a word of letters (rows of the long direction), the
derived array is a sliding-window map of radius one, and the sorted words form a regular
language: adjacent letters are lexicographically ordered, and each pair of adjacent tracks
carries a three-valued lexicographic comparison status. The library below proves, for any such
window map, that the set of configurations (guessed next letter, last letter, statuses) realised
by an output prefix evolves by an explicit successor relation, and that an output word is a
derived word exactly when a configuration with no next letter is realised. A subset automaton
over configuration codes (`stT`, `nxT`, checked by `decide +kernel`) then turns the number of
derived words into a sum of state counts, which obey a linear recursion. The 5-th difference of
the count vector of every live state vanishes from length 4 on (checked on the table `q93`
and propagated by linearity), which gives Barker's recurrence; the g.f. follows from the
recurrence and the first terms.
-/


namespace MinNbLib
open Finset

/-! ## Lexicographic order lemmas -/

theorem q0 {α : Type*} [LinearOrder α] (a b : α) :
    ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
      (l₁ ++ [a] < l₂ ++ [b] ↔ l₁ < l₂ ∨ (l₁ = l₂ ∧ a < b))
  | [], [], _ => by simp [List.cons_lt_cons_iff]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l₁, y :: l₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, List.cons_lt_cons_iff, q0 a b l₁ l₂ h, List.cons.injEq]
    constructor
    · rintro (h1 | ⟨rfl, h2 | ⟨rfl, h3⟩⟩) <;> tauto
    · rintro ((h1 | ⟨rfl, h2⟩) | ⟨⟨rfl, rfl⟩, h3⟩) <;> tauto

/-- Three-valued comparison: 0 for less, 1 for equal, 2 for greater. -/
def q1 {α : Type*} [LinearOrder α] (a b : α) : Fin 3 :=
  if a < b then 0 else if a = b then 1 else 2

theorem q2 {α : Type*} [LinearOrder α] (a b : α) (l₁ l₂ : List α)
    (h : l₁.length = l₂.length) :
    q1 (l₁ ++ [a]) (l₂ ++ [b]) = if q1 l₁ l₂ = 1 then q1 a b else q1 l₁ l₂ := by
  have he : l₁ ++ [a] = l₂ ++ [b] ↔ l₁ = l₂ ∧ a = b := by
    constructor
    · intro h'; exact ⟨(List.append_inj h' h).1, by simpa using (List.append_inj h' h).2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  unfold q1
  simp only [q0 a b l₁ l₂ h, he]
  by_cases h1 : l₁ < l₂
  · have : l₁ ≠ l₂ := ne_of_lt h1
    simp [h1, this]
  · by_cases h2 : l₁ = l₂
    · subst h2; simp
    · simp [h1, h2]

theorem q3 {α : Type*} [LinearOrder α] (a b : α) : q1 a b ≠ 2 ↔ a ≤ b := by
  unfold q1
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.le]
  · subst h; simp
  · simp [not_lt.2 h.le, ne_of_gt h, not_le.2 h]

theorem q4 {α : Type*} [LinearOrder α] (a b : α) : q1 a b ≠ 0 ↔ b ≤ a := by
  unfold q1
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_le.2 h]
  · subst h; simp
  · simp [not_lt.2 h.le, ne_of_gt h, h.le]

/-- `rel d x y` : `x ≤ y` when `d`, else `y ≤ x`. -/
def rel {α : Type*} [LinearOrder α] (d : Bool) (x y : α) : Prop := if d then x ≤ y else y ≤ x

instance {α : Type*} [LinearOrder α] (d : Bool) (x y : α) : Decidable (rel d x y) := by
  unfold rel; split <;> infer_instance

/-- monotone when `d`, antitone otherwise -/
def q5 {α : Type*} [Preorder α] {n : ℕ} (d : Bool) (f : Fin n → α) : Prop :=
  if d then Monotone f else Antitone f

theorem q6 {α : Type*} [LinearOrder α] {n : ℕ} (d : Bool) (f : Fin n → α) :
    q5 d f ↔ ∀ (i : ℕ) (h : i + 1 < n), rel d (f ⟨i, by omega⟩) (f ⟨i + 1, h⟩) := by
  rcases n with _ | n
  · simp only [q5]; split <;> simp [Monotone, Antitone]
  · cases d
    · simp only [q5, rel, Bool.false_eq_true, ↓reduceIte, Fin.antitone_iff_succ_le]
      constructor
      · intro h i hi; exact h ⟨i, by omega⟩
      · intro h i; exact h i.1 (by omega)
    · simp only [q5, rel, ↓reduceIte, Fin.monotone_iff_le_succ]
      constructor
      · intro h i hi; exact h ⟨i, by omega⟩
      · intro h i; exact h i.1 (by omega)


/-! ## Words of letters -/

abbrev Ltr (w m : ℕ) := Fin w → Fin (m + 1)

variable {w m : ℕ}

def q7 {n : ℕ} (W : Fin n → Ltr w m) (s : Fin w) : List (Fin (m + 1)) :=
  List.ofFn (fun t => W t s)

def q8 (dL dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) : Prop :=
  q5 dL (fun t => List.ofFn (W t)) ∧ q5 dT (fun s => q7 W s)

def stW {n : ℕ} (W : Fin n → Ltr w m) (s : Fin w) : Fin 3 :=
  if h : s.1 + 1 < w then q1 (q7 W s) (q7 W ⟨s.1 + 1, h⟩) else 1

def upd (st : Fin w → Fin 3) (x : Ltr w m) (s : Fin w) : Fin 3 :=
  if h : s.1 + 1 < w then (if st s = 1 then q1 (x s) (x ⟨s.1 + 1, h⟩) else st s) else 1

def bad (dT : Bool) : Fin 3 := if dT then 2 else 0

def q9 (dT : Bool) (st : Fin w → Fin 3) : Prop := ∀ s : Fin w, s.1 + 1 < w → st s ≠ bad dT

instance (dT : Bool) (st : Fin w → Fin 3) : Decidable (q9 dT st) := by
  unfold q9; infer_instance

def q10 {n : ℕ} (W : Fin n → Ltr w m) : Option (Ltr w m) :=
  if h : 0 < n then some (W ⟨n - 1, by omega⟩) else none

theorem q11 {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) (k : ℕ) (hk : k < n) :
    (Fin.snoc W x : Fin (n + 1) → Ltr w m) ⟨k, by omega⟩ = W ⟨k, hk⟩ := by
  simp [Fin.snoc, hk]

theorem q12 {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    (Fin.snoc W x : Fin (n + 1) → Ltr w m) ⟨n, by omega⟩ = x := by
  simp [Fin.snoc]

theorem q13 {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) (s : Fin w) :
    q7 (Fin.snoc W x : Fin (n + 1) → Ltr w m) s = q7 W s ++ [x s] := by
  simp only [q7, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

theorem q14 {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    stW (Fin.snoc W x : Fin (n + 1) → Ltr w m) = upd (stW W) x := by
  funext s
  unfold stW upd
  split
  · rename_i h
    rw [q13, q13, q2 _ _ _ _ (by simp [q7])]
    simp only [dif_pos h]
  · rfl

theorem q15 (W : Fin 0 → Ltr w m) : stW W = fun _ => 1 := by
  funext s; unfold stW; split
  · simp [q7, q1]
  · rfl

theorem q16 {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    q10 (Fin.snoc W x : Fin (n + 1) → Ltr w m) = some x := by
  simp only [q10, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
  rw [q12]

theorem q17 (W : Fin 0 → Ltr w m) : q10 W = none := by simp [q10]

theorem q18 (dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) :
    q5 dT (fun s => q7 W s) ↔ q9 dT (stW W) := by
  rw [q6]
  constructor
  · intro h s hs
    unfold stW bad
    rw [dif_pos hs]
    · have := h s.1 hs
      cases dT
      · simp only [rel, Bool.false_eq_true, ↓reduceIte] at this ⊢
        exact (q4 _ _).2 this
      · simp only [rel, ↓reduceIte] at this ⊢
        exact (q3 _ _).2 this
  · intro h i hi
    have := h ⟨i, by omega⟩ hi
    simp only [stW, bad, hi, ↓reduceDIte] at this
    cases dT
    · simp only [rel, Bool.false_eq_true, ↓reduceIte] at this ⊢
      exact (q4 _ _).1 this
    · simp only [rel, ↓reduceIte] at this ⊢
      exact (q3 _ _).1 this

theorem q19 (dT : Bool) (st : Fin w → Fin 3) (x : Ltr w m) :
    q9 dT (upd st x) → q9 dT st := by
  intro h s hs
  have := h s hs
  unfold upd at this
  rw [dif_pos hs] at this
  split at this
  · rename_i h1; rw [h1]; cases dT <;> decide
  · exact this


theorem q20 (dL dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    q8 dL dT (Fin.snoc W x : Fin (n + 1) → Ltr w m) ↔
      q8 dL dT W ∧ (∀ y, q10 W = some y → rel dL (List.ofFn y) (List.ofFn x)) ∧
        q9 dT (upd (stW W) x) := by
  unfold q8
  rw [q18, q18, q14, q6, q6]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i hi => ?_, q19 _ _ _ h2⟩, fun y hy => ?_, h2⟩
    · have := h1 i (by omega)
      rwa [q11 W x i (by omega), q11 W x (i + 1) hi] at this
    · simp only [q10] at hy
      split at hy
      · rename_i hn
        cases hy
        have := h1 (n - 1) (by omega)
        rw [q11 W x (n - 1) (by omega)] at this
        have e : n - 1 + 1 = n := by omega
        simp only [e] at this
        rwa [q12] at this
      · cases hy
  · rintro ⟨⟨h1, _⟩, h3, h4⟩
    refine ⟨fun i hi => ?_, h4⟩
    by_cases hin : i + 1 < n
    · rw [q11 W x i (by omega), q11 W x (i + 1) hin]
      exact h1 i hin
    · have e : i + 1 = n := by omega
      subst e
      rw [q11 W x i (by omega), q12]
      apply h3
      simp [q10]

instance (dL dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) : Decidable (q8 dL dT W) := by
  unfold q8 q5; split <;> split <;> infer_instance

/-! ## Window outputs -/

def val (o : Option (Ltr w m)) (s : Fin w) : Fin (m + 1) :=
  match o with
  | none => ⊤
  | some y => y s

def q21 (dd : Fin 3) (l : Option (Ltr w m)) (x : Ltr w m) (q : Option (Ltr w m)) :
    Option (Ltr w m) :=
  if dd.1 = 0 then l else if dd.1 = 1 then some x else q

section Window
variable (nbL : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nbL a b c d)]

/-- Output letter at a position whose left, own and right letters are `l`, `x`, `q`. -/
def out (l : Option (Ltr w m)) (x : Ltr w m) (q : Option (Ltr w m)) : Ltr w m := fun s =>
  ((univ : Finset (Fin 3 × Fin w)).filter (fun p => nbL 1 s p.1 p.2)).inf
    (fun p => val (q21 p.1 l x q) p.2)

def q22 {n : ℕ} (W : Fin n → Ltr w m) (t : Fin n) : Option (Ltr w m) :=
  if h : t.1 = 0 then none else some (W ⟨t.1 - 1, by omega⟩)

def q23 {n : ℕ} (q : Option (Ltr w m)) (W : Fin n → Ltr w m) (t : Fin n) :
    Option (Ltr w m) :=
  if h : t.1 + 1 < n then some (W ⟨t.1 + 1, h⟩) else q

/-- Window outputs of `W`, the letter after the end being `q`. -/
def Fs {n : ℕ} (q : Option (Ltr w m)) (W : Fin n → Ltr w m) : Fin n → Ltr w m :=
  fun t => out nbL (q22 W t) (W t) (q23 q W t)

/-- The neighbourhood minimum of `W` itself. -/
def q24 {n : ℕ} (W : Fin n → Ltr w m) : Fin n → Ltr w m := fun t s =>
  ((univ : Finset (Fin n × Fin w)).filter (fun p => nbL t s p.1 p.2)).inf (fun p => W p.1 p.2)

theorem q25 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    {n : ℕ} (W : Fin n → Ltr w m) : q24 nbL W = Fs nbL none W := by
  funext t s
  simp only [q24, Fs, out]
  apply le_antisymm
  · apply Finset.le_inf
    rintro ⟨dd, s'⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [q21]
    fin_cases dd
    · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, ↓reduceIte, q22]
      split
      · exact le_top
      · rename_i ht
        simp only [val]
        apply Finset.inf_le (b := ((⟨t.1 - 1, by omega⟩ : Fin n), s'))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hnb]; left; exact ⟨by omega, hp⟩
    · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, val]
      apply Finset.inf_le (b := (t, s'))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hnb]; right; left; exact ⟨rfl, hp⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte,
        OfNat.ofNat_ne_one, q23]
      split
      · rename_i ht
        simp only [val]
        apply Finset.inf_le (b := ((⟨t.1 + 1, ht⟩ : Fin n), s'))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hnb]; right; right; exact ⟨rfl, hp⟩
      · exact le_top
  · apply Finset.le_inf
    rintro ⟨t', s'⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hnb] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := Finset.inf_le (f := fun p : Fin 3 × Fin w => val (q21 p.1 (q22 W t) (W t)
        (q23 none W t)) p.2) (s := (univ.filter (fun p : Fin 3 × Fin w => nbL 1 s p.1 p.2)))
        (b := (0, s')) (by simp [h2])
      refine le_trans this (le_of_eq ?_)
      simp only [q21, Fin.isValue, Fin.val_zero, ↓reduceIte, q22]
      rw [dif_neg (by omega)]
      simp only [val]
      have e : (⟨t.1 - 1, by omega⟩ : Fin n) = t' := Fin.ext (by simp; omega)
      rw [e]
    · have := Finset.inf_le (f := fun p : Fin 3 × Fin w => val (q21 p.1 (q22 W t) (W t)
        (q23 none W t)) p.2) (s := (univ.filter (fun p : Fin 3 × Fin w => nbL 1 s p.1 p.2)))
        (b := (1, s')) (by simp [h2])
      refine le_trans this (le_of_eq ?_)
      simp only [q21, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, val]
      have e : t = t' := Fin.ext h1.symm
      rw [e]
    · have := Finset.inf_le (f := fun p : Fin 3 × Fin w => val (q21 p.1 (q22 W t) (W t)
        (q23 none W t)) p.2) (s := (univ.filter (fun p : Fin 3 × Fin w => nbL 1 s p.1 p.2)))
        (b := (2, s')) (by simp [h2])
      refine le_trans this (le_of_eq ?_)
      simp only [q21, Fin.isValue, Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte,
        OfNat.ofNat_ne_one, q23]
      rw [dif_pos (by omega)]
      simp only [val]
      have e : (⟨t.1 + 1, by omega⟩ : Fin n) = t' := Fin.ext (by simp; omega)
      rw [e]

theorem q26 {n : ℕ} (q : Option (Ltr w m)) (W : Fin n → Ltr w m) (x : Ltr w m) :
    Fs nbL q (Fin.snoc W x : Fin (n + 1) → Ltr w m) =
      Fin.snoc (Fs nbL (some x) W) (out nbL (q10 W) x q) := by
  funext t
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.snoc_last]
    simp only [Fs, Fin.snoc_last]
    congr 1
    · simp only [q22, Fin.val_last, q10]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [dif_neg hn, dif_pos (by omega), q11 W x (n - 1) (by omega)]
    · simp [q23]
  · rw [Fin.snoc_castSucc]
    simp only [Fs, Fin.snoc_castSucc]
    congr 1
    · simp only [q22, Fin.val_castSucc]
      split
      · rfl
      · rw [q11 W x (i.1 - 1) (by omega)]
    · simp only [q23, Fin.val_castSucc]
      by_cases hi : i.1 + 1 < n
      · rw [dif_pos (by omega), dif_pos hi, q11 W x (i.1 + 1) hi]
      · rw [dif_pos (by omega), dif_neg hi]
        have e : i.1 + 1 = n := by omega
        simp only [e]; rw [q12]


/-! ## Configurations -/

/-- (guessed next letter, last letter, q7 statuses) -/
abbrev Cfg (w m : ℕ) := Option (Ltr w m) × Option (Ltr w m) × (Fin w → Fin 3)

variable (dL dT : Bool)

def q27 {n : ℕ} (W : Fin n → Ltr w m) (q : Option (Ltr w m)) : Prop :=
  q8 dL dT W ∧ ∀ x, q = some x → q8 dL dT (Fin.snoc W x : Fin (n + 1) → Ltr w m)

/-- `c` is realized by the output prefix `B`. -/
def Rz {n : ℕ} (B : Fin n → Ltr w m) (c : Cfg w m) : Prop :=
  ∃ W : Fin n → Ltr w m, q27 dL dT W c.1 ∧ stW W = c.2.2 ∧ q10 W = c.2.1 ∧
    Fs nbL c.1 W = B

def q28 (x : Ltr w m) (st' : Fin w → Fin 3) (q' : Option (Ltr w m)) : Prop :=
  ∀ y, q' = some y → rel dL (List.ofFn x) (List.ofFn y) ∧ q9 dT (upd st' y)

def q29 (c : Cfg w m) (b : Ltr w m) (c' : Cfg w m) : Prop :=
  ∃ x, c.1 = some x ∧ c'.2.1 = some x ∧ c'.2.2 = upd c.2.2 x ∧ out nbL c.2.1 x c'.1 = b ∧
    q28 dL dT x c'.2.2 c'.1

theorem q30 {n : ℕ} {B B' : Fin n → Ltr w m} {b b' : Ltr w m}
    (h : (Fin.snoc B b : Fin (n + 1) → Ltr w m) = Fin.snoc B' b') : B = B' ∧ b = b' := by
  constructor
  · have := congrArg Fin.init h; simpa only [Fin.init_snoc] using this
  · have := congrFun h (Fin.last n); simpa only [Fin.snoc_last] using this

theorem q31 {n : ℕ} (B : Fin n → Ltr w m) (b : Ltr w m) (c' : Cfg w m) :
    Rz nbL dL dT (Fin.snoc B b : Fin (n + 1) → Ltr w m) c' ↔
      ∃ c, Rz nbL dL dT B c ∧ q29 nbL dL dT c b c' := by
  constructor
  · rintro ⟨W'', ⟨hs1, hs2⟩, hst, hl, hF⟩
    rw [← Fin.snoc_init_self W''] at hs1 hs2 hst hl hF
    set W := Fin.init W''
    set x := W'' (Fin.last n)
    rw [q26] at hF
    obtain ⟨hB, hb⟩ := q30 hF
    obtain ⟨hW, _, _⟩ := (q20 dL dT W x).1 hs1
    refine ⟨(some x, q10 W, stW W), ⟨W, ⟨hW, ?_⟩, rfl, rfl, hB⟩, x, rfl, ?_, ?_, hb, ?_⟩
    · rintro x' ⟨⟩; exact hs1
    · rw [← hl, q16]
    · rw [← hst, q14]
    · intro y hy
      obtain ⟨_, h2, h3⟩ := (q20 dL dT _ y).1 (hs2 y hy)
      refine ⟨h2 x (q16 W x), ?_⟩
      rw [← hst]; exact h3
  · rintro ⟨c, ⟨W, ⟨hs1, hs2⟩, hst, hl, hF⟩, x, hx, h1, h2, h3, h4⟩
    refine ⟨Fin.snoc W x, ⟨hs2 x hx, fun y hy => ?_⟩, ?_, ?_, ?_⟩
    · rw [q20]
      obtain ⟨g1, g2⟩ := h4 y hy
      refine ⟨hs2 x hx, ?_, ?_⟩
      · intro y' hy'; rw [q16] at hy'; cases hy'; exact g1
      · rw [q14, hst, ← h2]; exact g2
    · rw [q14, hst, h2]
    · rw [q16, h1]
    · rw [q26, ← hx, hF, hl, h3]

def q32 (q : Option (Ltr w m)) : Prop := ∀ y, q = some y → q9 dT (upd (fun _ => 1) y)

theorem q33 (W : Fin 0 → Ltr w m) : q8 dL dT W := by
  refine ⟨?_, ?_⟩
  · rw [q6]; intro i hi; omega
  · rw [q18, q15]; intro s _; cases dT <;> simp [bad]

theorem q34 (B : Fin 0 → Ltr w m) (c : Cfg w m) :
    Rz nbL dL dT B c ↔ c.2.1 = none ∧ c.2.2 = (fun _ => 1) ∧ q32 dT c.1 := by
  constructor
  · rintro ⟨W, ⟨_, hs2⟩, hst, hl, _⟩
    refine ⟨by rw [← hl, q17], by rw [← hst, q15], fun y hy => ?_⟩
    have := (q20 dL dT W y).1 (hs2 y hy)
    rw [q15] at this; exact this.2.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨B, ⟨q33 dL dT B, fun y hy => ?_⟩, by rw [q15, h2], by rw [q17, h1],
      funext (fun i => i.elim0)⟩
    rw [q20]
    refine ⟨q33 dL dT B, ⟨(fun y' hy' => by rw [q17] at hy'; cases hy'), ?_⟩⟩
    rw [q15]; exact h3 y hy

theorem q35 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    {n : ℕ} (B : Fin n → Ltr w m) :
    (∃ W, q8 dL dT W ∧ q24 nbL W = B) ↔ ∃ c, Rz nbL dL dT B c ∧ c.1 = none := by
  constructor
  · rintro ⟨W, hW, hF⟩
    refine ⟨(none, q10 W, stW W), ⟨W, ⟨hW, fun x hx => by cases hx⟩, rfl, rfl, ?_⟩, rfl⟩
    rw [← hF, q25 nbL hnb]
  · rintro ⟨c, ⟨W, ⟨hW, _⟩, _, _, hF⟩, hc⟩
    refine ⟨W, hW, ?_⟩
    rw [q25 nbL hnb, ← hc, hF]


end Window

/-! ## Codes -/

def dec (x : ℕ) : Ltr w m := fun s => ⟨x / (m + 1) ^ s.1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

def enc (f : Ltr w m) : ℕ := ∑ i, (f i : ℕ) * (m + 1) ^ (i : ℕ)

theorem q36 (f : Ltr w m) : enc f = (finFunctionFinEquiv f : ℕ) := by
  rw [finFunctionFinEquiv_apply]; rfl

theorem q37 (f : Ltr w m) : dec (enc f) = f := by
  funext s
  apply Fin.ext
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv f) s
  rw [Equiv.symm_apply_apply] at this
  simp only [dec, q36]
  exact this.symm

theorem q38 (f : Ltr w m) : enc f < (m + 1) ^ w := by
  rw [q36]; exact (finFunctionFinEquiv f).2

theorem q39 (x : ℕ) (hx : x < (m + 1) ^ w) : enc (dec x : Ltr w m) = x := by
  have h1 : (dec x : Ltr w m) = finFunctionFinEquiv.symm ⟨x, hx⟩ := by
    funext s; apply Fin.ext; rw [finFunctionFinEquiv_symm_apply_val]; rfl
  rw [h1, q36, Equiv.apply_symm_apply]

def q40 (z : ℕ) : Fin w → Fin 3 := fun s => ⟨z / 3 ^ s.1 % 3, Nat.mod_lt _ (by norm_num)⟩

def q41 (st : Fin w → Fin 3) : ℕ := ∑ i, (st i : ℕ) * 3 ^ (i : ℕ)

theorem q42 (st : Fin w → Fin 3) : q40 (q41 st) = st := by
  funext s
  apply Fin.ext
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv st) s
  rw [Equiv.symm_apply_apply] at this
  simp only [q40, q41]
  rw [this, finFunctionFinEquiv_apply]

def q43 (x : ℕ) : Option (Ltr w m) := if x = 0 then none else some (dec (x - 1))

def q44 : Option (Ltr w m) → ℕ
  | none => 0
  | some f => enc f + 1

theorem q45 (o : Option (Ltr w m)) : q43 (q44 o) = o := by
  cases o <;> simp [q43, q44, q37]

theorem q46 (o : Option (Ltr w m)) : q44 o < (m + 1) ^ w + 1 := by
  cases o <;> simp [q44, q38]

variable (w m) in
abbrev KO : ℕ := (m + 1) ^ w + 1

def q47 (c : ℕ) : Cfg w m :=
  (q43 (c % KO w m), q43 (c / KO w m % KO w m), q40 (c / KO w m / KO w m))

variable (w m) in
def mkC (q l z : ℕ) : ℕ := q + KO w m * (l + KO w m * z)

theorem q48 (q l z : ℕ) (hq : q < KO w m) (hl : l < KO w m) :
    (q47 (mkC w m q l z) : Cfg w m) = (q43 q, q43 l, q40 z) := by
  have hK : 0 < KO w m := by positivity
  simp only [q47, mkC]
  have e1 : (q + KO w m * (l + KO w m * z)) % KO w m = q := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  have e2 : (q + KO w m * (l + KO w m * z)) / KO w m = l + KO w m * z := by
    rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hq, zero_add]
  rw [e1, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.add_mul_div_left _ _ hK,
    Nat.div_eq_of_lt hl, zero_add]

theorem q49 {q : ℕ} : (q43 q : Option (Ltr w m)) = none ↔ q = 0 := by
  unfold q43; split <;> simp_all

section CodeStep
variable (nbL : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nbL a b c d)] (dL dT : Bool)

def q50 (x : Ltr w m) (st' : Fin w → Fin 3) (q' : ℕ) : Bool :=
  q' == 0 || (decide (rel dL (List.ofFn x) (List.ofFn (dec (q' - 1) : Ltr w m))) &&
    decide (q9 dT (upd st' (dec (q' - 1) : Ltr w m))))

theorem q51 (x : Ltr w m) (st' : Fin w → Fin 3) (q' : ℕ) :
    q50 dL dT x st' q' = true ↔ q28 dL dT x st' (q43 q') := by
  unfold q50 q28 q43
  by_cases h : q' = 0
  · simp [h]
  · simp [h]

variable (w m) in
/-- Code successors of configuration code `c` on output letter code `b`. -/
def q52 (c b : ℕ) : List ℕ :=
  if c % KO w m = 0 then [] else
    ((List.range (KO w m)).filter (fun q' =>
      enc (out nbL (q43 (c / KO w m % KO w m)) (dec (c % KO w m - 1) : Ltr w m) (q43 q')) == b &&
      q50 dL dT (dec (c % KO w m - 1) : Ltr w m)
        (upd (q40 (c / KO w m / KO w m)) (dec (c % KO w m - 1) : Ltr w m)) q')).map
      (fun q' => mkC w m q' (c % KO w m)
        (q41 (upd (q40 (c / KO w m / KO w m)) (dec (c % KO w m - 1) : Ltr w m))))

open Classical in
noncomputable def δ (b : Ltr w m) (S : Finset (Cfg w m)) : Finset (Cfg w m) :=
  univ.filter (fun c' => ∃ c ∈ S, q29 nbL dL dT c b c')

theorem q53 (c b : ℕ) (hb : b < (m + 1) ^ w) (c' : Cfg w m) :
    q29 nbL dL dT (q47 c) (dec b) c' ↔ ∃ c₂ ∈ q52 w m nbL dL dT c b, q47 c₂ = c' := by
  obtain ⟨q', l', st'⟩ := c'
  have hq : c % KO w m < KO w m := Nat.mod_lt _ (by positivity)
  simp only [q29, q47, q52]
  by_cases h0 : c % KO w m = 0
  · simp [h0, q43]
  · simp only [h0, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      beq_iff_eq, q51]
    have hd : (q43 (c % KO w m) : Option (Ltr w m)) = some (dec (c % KO w m - 1)) := by
      simp [q43, h0]
    rw [hd]
    constructor
    · rintro ⟨x, ⟨⟩, rfl, rfl, h3, h4⟩
      refine ⟨mkC w m (q44 q') (c % KO w m) (q41 (upd (q40 (c / KO w m / KO w m))
        (dec (c % KO w m - 1)))), ⟨q44 q', ⟨q46 q', ?_, ?_⟩, rfl⟩, ?_⟩
      · rw [q45, h3, q39 b hb]
      · rw [q45]; exact h4
      · rw [← q47, q48 _ _ _ (q46 q') hq, q45, hd, q42]
    · rintro ⟨c₂, ⟨q₂, ⟨hq₂, h3, h4⟩, rfl⟩, he⟩
      rw [← q47, q48 _ _ _ hq₂ hq, hd, q42] at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨_, rfl, rfl, rfl, ?_, h4⟩
      rw [← h3, q37]

theorem δ_code (L : List ℕ) (b : ℕ) (hb : b < (m + 1) ^ w) :
    δ nbL dL dT (dec b) ((L.map (fun c => (q47 c : Cfg w m))).toFinset) =
      ((L.flatMap (fun c => q52 w m nbL dL dT c b)).map (fun c => (q47 c : Cfg w m))).toFinset := by
  ext c'
  simp only [δ, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map,
    List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hs⟩
    obtain ⟨c₂, h1, h2⟩ := (q53 nbL dL dT c b hb c').1 hs
    exact ⟨c₂, ⟨c, hc, h1⟩, h2⟩
  · rintro ⟨c₂, ⟨c, hc, h1⟩, h2⟩
    exact ⟨q47 c, ⟨c, hc, rfl⟩, (q53 nbL dL dT c b hb c').2 ⟨c₂, h1, h2⟩⟩


end CodeStep

/-! ## Bit masks -/

def q54 (L : List ℕ) : ℕ := L.foldr (fun c acc => acc ||| (1 <<< c)) 0

theorem q55 (L : List ℕ) (j : ℕ) : (q54 L).testBit j = true ↔ j ∈ L := by
  induction L with
  | nil => simp [q54]
  | cons c L ih =>
    simp only [q54, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, List.mem_cons]
    tauto

theorem q56 {L₁ L₂ : List ℕ} (h : q54 L₁ = q54 L₂) (j : ℕ) :
    j ∈ L₁ ↔ j ∈ L₂ := by
  rw [← q55, ← q55, h]

theorem q57 {α : Type*} [DecidableEq α] (f : ℕ → α) {L₁ L₂ : List ℕ}
    (h : q54 L₁ = q54 L₂) : (L₁.map f).toFinset = (L₂.map f).toFinset := by
  ext a; simp only [List.mem_toFinset, List.mem_map, q56 h]

/-! ## The automaton tables -/

section DFA
variable (nbL : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nbL a b c d)] (dL dT : Bool)
variable (stT nxT : List (List ℕ)) (D : ℕ)

variable (w m) in
def SD (d : ℕ) : Finset (Cfg w m) := ((stT.getD d []).map (fun c => (q47 c : Cfg w m))).toFinset

def q58 (d b : ℕ) : ℕ := (nxT.getD d []).getD b 0

variable (w m) in
def q59 : List ℕ :=
  ((List.range (KO w m)).filter (fun q => q == 0 ||
    decide (q9 dT (upd (fun _ => 1) (dec (q - 1) : Ltr w m))))).map
    (fun q => mkC w m q 0 (q41 (fun _ : Fin w => (1 : Fin 3))))

variable (w m) in
def q60 (d : ℕ) : Bool :=
  (List.range ((m + 1) ^ w)).all (fun b =>
    decide (q58 nxT d b < D) &&
    q54 ((stT.getD d []).flatMap (fun c => q52 w m nbL dL dT c b)) ==
      q54 (stT.getD (q58 nxT d b) []))

variable (w m) in
def q61 : Bool :=
  q54 (q59 w m dT) == q54 (stT.getD 0 []) && decide (0 < D) &&
  (List.range D).all (fun d => q60 w m nbL dL dT stT nxT D d)

variable (w m) in
def q62 (lo len : ℕ) : Bool :=
  (List.range' lo len).all (fun d => q60 w m nbL dL dT stT nxT D d)

variable {nbL dL dT stT nxT D} in
theorem q63 {lo len : ℕ} (h : q62 w m nbL dL dT stT nxT D lo len = true) (d : ℕ)
    (h1 : lo ≤ d) (h2 : d < lo + len) : q60 w m nbL dL dT stT nxT D d = true := by
  simp only [q62, List.all_eq_true, List.mem_range'] at h
  exact h d ⟨d - lo, by omega, by omega⟩

theorem all_range'_spec {p : ℕ → Bool} {lo len : ℕ} (h : (List.range' lo len).all p = true)
    (d : ℕ) (h1 : lo ≤ d) (h2 : d < lo + len) : p d = true := by
  simp only [List.all_eq_true, List.mem_range'] at h
  exact h d ⟨d - lo, by omega, by omega⟩

variable {nbL dL dT stT nxT D} in
theorem q64
    (h0 : (q54 (q59 w m dT) == q54 (stT.getD 0 []) && decide (0 < D)) = true)
    (hr : ∀ d < D, q60 w m nbL dL dT stT nxT D d = true) :
    q61 w m nbL dL dT stT nxT D = true := by
  simp only [q61, h0, Bool.true_and, List.all_eq_true, List.mem_range]
  exact hr

variable (w m) in
def run : {n : ℕ} → (Fin n → Ltr w m) → ℕ
  | 0, _ => 0
  | n + 1, B => q58 nxT (run (Fin.init B)) (enc (B (Fin.last n)))

theorem q65 {n : ℕ} (B : Fin n → Ltr w m) (x : Ltr w m) :
    run w m nxT (Fin.snoc B x : Fin (n + 1) → Ltr w m) = q58 nxT (run w m nxT B) (enc x) := by
  simp only [run, Fin.init_snoc, Fin.snoc_last]

variable {nbL dL dT stT nxT D}

theorem q66 (hT : q61 w m nbL dL dT stT nxT D = true) :
    q54 (q59 w m dT) = q54 (stT.getD 0 []) ∧ 0 < D ∧
    ∀ d < D, ∀ b < (m + 1) ^ w, q58 nxT d b < D ∧
      q54 ((stT.getD d []).flatMap (fun c => q52 w m nbL dL dT c b)) =
        q54 (stT.getD (q58 nxT d b) []) := by
  simp only [q61, q60, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hT
  obtain ⟨⟨h1, h2⟩, h3⟩ := hT
  exact ⟨h1, h2, fun d hd b hb => h3 d hd b hb⟩

open Classical in
theorem q67 (hT : q61 w m nbL dL dT stT nxT D = true) :
    ∀ {n : ℕ} (B : Fin n → Ltr w m),
      run w m nxT B < D ∧ univ.filter (Rz nbL dL dT B) = SD w m stT (run w m nxT B)
  | 0, B => by
    obtain ⟨h1, h2, _⟩ := q66 hT
    refine ⟨h2, ?_⟩
    simp only [run, SD]
    rw [← q57 _ h1]
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, q34, List.mem_toFinset,
      List.mem_map, q59, List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    obtain ⟨q, l, st⟩ := c
    constructor
    · rintro ⟨rfl, rfl, hg⟩
      refine ⟨mkC w m (q44 q) 0 (q41 (fun _ : Fin w => (1 : Fin 3))),
        ⟨q44 q, ⟨q46 q, ?_⟩, rfl⟩, ?_⟩
      · cases q with
        | none => left; rfl
        | some y =>
          right
          simp only [q44, Nat.add_sub_cancel, q37]
          exact hg y rfl
      · rw [q48 _ _ _ (q46 q) (by positivity), q45, q42]; rfl
    · rintro ⟨c₂, ⟨q₂, ⟨hq, hg⟩, rfl⟩, he⟩
      rw [q48 _ _ _ hq (by positivity), q42] at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨by simp [q43], rfl, fun y hy => ?_⟩
      rcases hg with hg | hg
      · subst hg; simp [q43] at hy
      · have hq0 : q₂ ≠ 0 := by rintro rfl; simp [q43] at hy
        simp only [q43, hq0, ↓reduceIte, Option.some.injEq] at hy
        rw [← hy]; exact hg
  | n + 1, B => by
    obtain ⟨_, _, h3⟩ := q66 hT
    obtain ⟨ih1, ih2⟩ := q67 hT (Fin.init B)
    have hB : B = Fin.snoc (Fin.init B) (B (Fin.last n)) := (Fin.snoc_init_self B).symm
    have hb := q38 (B (Fin.last n))
    obtain ⟨g1, g2⟩ := h3 _ ih1 _ hb
    have hrun : run w m nxT B = q58 nxT (run w m nxT (Fin.init B)) (enc (B (Fin.last n))) := rfl
    refine ⟨by rw [hrun]; exact g1, ?_⟩
    rw [hrun, SD, ← q57 _ g2, ← δ_code nbL dL dT _ _ hb, q37, ← SD, ← ih2]
    ext c'
    conv_lhs => rw [hB]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, q31, δ]


variable (w m stT) in
def q68 (d : ℕ) : Bool := (stT.getD d []).any (fun c => c % KO w m == 0)

variable (w m nxT) in
/-- Number of output words of length `n` whose run ends in state `d`. -/
def NC (n d : ℕ) : ℕ := (univ.filter (fun B : Fin n → Ltr w m => run w m nxT B = d)).card

variable (w m nbL dL dT) in
/-- Number of distinct neighbourhood-minimum words of sorted words of length `n`. -/
def AC (n : ℕ) : ℕ := ((univ.filter (fun W : Fin n → Ltr w m => q8 dL dT W)).image
  (q24 nbL)).card

open Classical in
theorem q69 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : q61 w m nbL dL dT stT nxT D = true) (n : ℕ) :
    AC w m nbL dL dT n = ∑ d ∈ range D, if q68 w m stT d then NC w m nxT n d else 0 := by
  have himg : (univ.filter (fun W : Fin n → Ltr w m => q8 dL dT W)).image (q24 nbL) =
      univ.filter (fun B : Fin n → Ltr w m => q68 w m stT (run w m nxT B) = true) := by
    ext B
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [q35 nbL dL dT hnb B]
    obtain ⟨_, h2⟩ := q67 hT B
    constructor
    · rintro ⟨c, hc, hc1⟩
      have : c ∈ univ.filter (Rz nbL dL dT B) := by simp [hc]
      rw [h2, SD] at this
      simp only [List.mem_toFinset, List.mem_map] at this
      obtain ⟨c₀, hc₀, rfl⟩ := this
      simp only [q68, List.any_eq_true, beq_iff_eq]
      refine ⟨c₀, hc₀, ?_⟩
      simp only [q47] at hc1
      exact q49.1 hc1
    · intro h
      simp only [q68, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨c₀, hc₀, h0⟩ := h
      have : (q47 c₀ : Cfg w m) ∈ univ.filter (Rz nbL dL dT B) := by
        rw [h2, SD]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨c₀, hc₀, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨_, this, by simp [q47, h0, q43]⟩
  unfold AC
  rw [himg, Finset.card_eq_sum_card_fiberwise (f := fun B => run w m nxT B) (t := range D)]
  · apply Finset.sum_congr rfl
    intro d _
    unfold NC
    split
    · congr 1; ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h]; assumption, h⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B hB h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      rw [h] at hB; simp_all
  · intro B _
    simp only [Finset.coe_range, Set.mem_Iio]
    exact (q67 hT B).1

theorem q70 (g : ℕ → ℕ) :
    ∑ x : Ltr w m, g (enc x) = ∑ b ∈ range ((m + 1) ^ w), g b := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [q36]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ (fun _ => rfl)

theorem q71 (d : ℕ) : NC w m nxT 0 d = if d = 0 then 1 else 0 := by
  unfold NC
  split
  · rename_i h; subst h
    rw [Finset.filter_true_of_mem]
    · simp
    · intro B _; rfl
  · rename_i h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _; exact fun h' => h h'.symm

theorem q72 (hT : q61 w m nbL dL dT stT nxT D = true) (n d' : ℕ) :
    NC w m nxT (n + 1) d' = ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w),
      if q58 nxT d b = d' then NC w m nxT n d else 0 := by
  unfold NC
  rw [Finset.card_filter, ← (Fin.snocEquiv (fun _ => Ltr w m)).sum_comp, Fintype.sum_prod_type]
  have hs : ∀ x (y : Fin n → Ltr w m),
      (Fin.snocEquiv (fun _ => Ltr w m)) (x, y) = Fin.snoc y x := fun _ _ => rfl
  simp only [hs, q65]
  have key : ∀ b, ∑ y : Fin n → Ltr w m, (if q58 nxT (run w m nxT y) b = d' then 1 else 0) =
      ∑ d ∈ range D, if q58 nxT d b = d' then
        (univ.filter (fun B : Fin n → Ltr w m => run w m nxT B = d)).card else 0 := by
    intro b
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range D)
      (g := fun y => run w m nxT y) (fun y _ => by simpa using (q67 hT y).1)]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_congr rfl (g := fun _ => if q58 nxT d b = d' then 1 else 0)
      (fun y hy => by simp only [Finset.mem_filter] at hy; rw [hy.2])]
    rw [Finset.sum_const, smul_eq_mul]
    split <;> simp
  rw [Finset.sum_congr rfl (fun x _ => key (enc x)), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  exact q70 (fun b => if q58 nxT d b = d' then
    (univ.filter (fun B : Fin n → Ltr w m => run w m nxT B = d)).card else 0)


/-! ## Count vectors and the annihilation certificate -/

variable (w m nxT D) in
def q73 (v : List ℕ) : List ℕ :=
  (List.range D).map (fun d' => ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w),
    if q58 nxT d b = d' then v.getD d 0 else 0)

variable (w m nxT D) in
def q74 (q93 : List (List ℕ)) (k : ℕ) : Bool :=
  q93.getD (k + 1) [] == q73 w m nxT D (q93.getD k [])

variable (w m nxT D) in
def q75 (q93 : List (List ℕ)) : Bool :=
  q93.getD 0 [] == (List.range D).map (fun d => if d = 0 then 1 else 0) &&
  (List.range (q93.length - 1)).all (fun k => q74 w m nxT D q93 k)

theorem q76 (q93 : List (List ℕ))
    (h0 : (q93.getD 0 [] == (List.range D).map (fun d => if d = 0 then 1 else 0)) = true)
    (hs : ∀ k < q93.length - 1, q74 w m nxT D q93 k = true) :
    q75 w m nxT D q93 = true := by
  simp only [q75, h0, Bool.true_and, List.all_eq_true, List.mem_range]
  exact hs

theorem q77 (f : ℕ → ℕ) (D d : ℕ) (hd : d < D) :
    ((List.range D).map f).getD d 0 = f d := by
  rw [List.getD_eq_getElem _ _ (by simpa using hd)]
  simp

theorem q78 (hT : q61 w m nbL dL dT stT nxT D = true) (q93 : List (List ℕ))
    (hV : q75 w m nxT D q93 = true) :
    ∀ k < q93.length, ∀ d < D, (q93.getD k []).getD d 0 = NC w m nxT k d := by
  simp only [q75, q74, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hV
  obtain ⟨h0, hs⟩ := hV
  intro k
  induction k with
  | zero =>
    intro _ d hd
    rw [h0, q77 _ _ _ hd, q71]
  | succ k ih =>
    intro hk d' hd'
    rw [hs k (by omega), q73, q77 _ _ _ hd', q72 hT]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro b _
    rw [ih (by omega) d (by simpa using hd)]

variable (stT) in
def q79 (d : ℕ) : Bool := !(stT.getD d []).isEmpty

variable (w m stT nxT D) in
def q80 : Bool :=
  (List.range D).all (fun d => (List.range ((m + 1) ^ w)).all (fun b =>
    q79 stT d || !q79 stT (q58 nxT d b)))

variable (w m nxT) in
/-- `e`-th difference of the state counts. -/
def UC (e n d : ℕ) : ℤ :=
  ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + e - i) d : ℤ)

theorem q81 (hT : q61 w m nbL dL dT stT nxT D = true) (e n d' : ℕ) :
    UC w m nxT e (n + 1) d' = ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w),
      if q58 nxT d b = d' then UC w m nxT e n d else 0 := by
  unfold UC
  have : ∀ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + 1 + e - i) d' : ℤ) =
      ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w), if q58 nxT d b = d' then
        (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + e - i) d : ℤ) else 0 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have e1 : n + 1 + e - i = (n + e - i) + 1 := by omega
    rw [e1, q72 hT]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    split <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  split <;> simp

theorem q82 (hT : q61 w m nbL dL dT stT nxT D = true)
    (hL : q80 w m stT nxT D = true) (e n₁ : ℕ)
    (h₁ : ∀ d < D, q79 stT d = true → UC w m nxT e n₁ d = 0) :
    ∀ n, n₁ ≤ n → ∀ d < D, q79 stT d = true → UC w m nxT e n d = 0 := by
  simp only [q80, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hL
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h₁
  | succ n _ ih =>
    intro d' _ hd'
    rw [q81 hT]
    apply Finset.sum_eq_zero; intro d hd
    apply Finset.sum_eq_zero; intro b hb
    simp only [Finset.mem_range] at hd hb
    split
    · rename_i hn
      rcases hL d hd b hb with h | h
      · exact ih d hd h
      · rw [hn] at h; simp [h] at hd'
    · rfl

theorem q83 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : q61 w m nbL dL dT stT nxT D = true)
    (hL : q80 w m stT nxT D = true) (e n₁ : ℕ)
    (h₁ : ∀ d < D, q79 stT d = true → UC w m nxT e n₁ d = 0) (n : ℕ) (hn : n₁ ≤ n) :
    ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (AC w m nbL dL dT (n + e - i) : ℤ) = 0 := by
  have : ∀ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (AC w m nbL dL dT (n + e - i) : ℤ) =
      ∑ d ∈ range D, if q68 w m stT d then
        (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + e - i) d : ℤ) else 0 := by
    intro i _
    rw [q69 hnb hT]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    split <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_eq_zero; intro d hd
  simp only [Finset.mem_range] at hd
  split
  · rename_i ha
    have hl : q79 stT d = true := by
      simp only [q68, List.any_eq_true] at ha
      obtain ⟨c, hc, _⟩ := ha
      simp only [q79, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      rintro h; rw [h] at hc; simp at hc
    have := q82 hT hL e n₁ h₁ n hn d hd hl
    unfold UC at this
    exact this
  · simp


variable (w m stT D) in
def q84 (q93 : List (List ℕ)) (k : ℕ) : ℕ :=
  ∑ d ∈ range D, if q68 w m stT d then (q93.getD k []).getD d 0 else 0

theorem q85 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : q61 w m nbL dL dT stT nxT D = true) (q93 : List (List ℕ))
    (hV : q75 w m nxT D q93 = true) (k : ℕ) (hk : k < q93.length) :
    AC w m nbL dL dT k = q84 w m stT D q93 k := by
  rw [q69 hnb hT, q84]
  apply Finset.sum_congr rfl; intro d hd
  rw [q78 hT q93 hV k hk d (by simpa using hd)]

variable (stT D) in
def q86 (q93 : List (List ℕ)) (e n₁ : ℕ) : Bool :=
  decide (n₁ + e < q93.length) &&
  (List.range D).all (fun d => !q79 stT d || decide ((∑ i ∈ range (e + 1),
    (-1) ^ i * (e.choose i : ℤ) * ((q93.getD (n₁ + e - i) []).getD d 0 : ℤ)) = 0))

theorem q87 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : q61 w m nbL dL dT stT nxT D = true)
    (hL : q80 w m stT nxT D = true) (q93 : List (List ℕ))
    (hV : q75 w m nxT D q93 = true) (e n₁ : ℕ) (hU : q86 stT D q93 e n₁ = true)
    (n : ℕ) (hn : n₁ ≤ n) :
    ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (AC w m nbL dL dT (n + e - i) : ℤ) = 0 := by
  simp only [q86, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at hU
  obtain ⟨hlen, hU⟩ := hU
  refine q83 hnb hT hL e n₁ (fun d hd hl => ?_) n hn
  rcases hU d hd with h | h
  · rw [h] at hl; cases hl
  · rw [← h]; unfold UC
    apply Finset.sum_congr rfl; intro i hi
    simp only [Finset.mem_range] at hi
    rw [q78 hT q93 hV _ (by omega) d hd]

end DFA

/-! ## Generating functions -/

section GF
open PowerSeries

theorem q88 (c : ℕ → ℚ) (e k : ℕ) :
    coeff k (mk c * (1 - X) ^ e) = ∑ i ∈ range (e + 1),
      if i ≤ k then (-1) ^ i * (e.choose i : ℚ) * c (k - i) else 0 := by
  have h1 : (1 - X : PowerSeries ℚ) ^ e = ∑ i ∈ range (e + 1), C ((-1) ^ i * (e.choose i : ℚ)) * X ^ i := by
    rw [show (1 - X : PowerSeries ℚ) = -X + 1 by ring, add_pow]
    apply Finset.sum_congr rfl; intro i _
    simp only [one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [neg_pow]; ring
  rw [h1, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_comm (C _), ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', coeff_mk]
  split <;> ring

theorem q89 (P : List ℚ) (k : ℕ) :
    coeff k (∑ j ∈ range P.length, C (P.getD j 0) * X ^ j) = P.getD k 0 := by
  rw [map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h; simp only [Finset.mem_range, not_lt] at h
    rw [List.getD_eq_default _ _ h]

theorem q90 (a : ℕ → ℕ) (e n₁ K₁ : ℕ) (P : List ℤ)
    (q94 : ∀ n, n₁ ≤ n → ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (a (n + e - i) : ℤ) = 0)
    (hK : n₁ + e ≤ K₁) (hK' : e + 1 ≤ K₁) (hP : P.length ≤ K₁)
    (q95 : ∀ k < K₁, (∑ i ∈ range (e + 1), if i ≤ k then (-1) ^ i * (e.choose i : ℤ) *
      (if k - i = 0 then 0 else (a (k - i) : ℤ)) else 0) = P.getD k 0) :
    mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ e =
      ∑ j ∈ range P.length, C ((P.getD j 0 : ℤ) : ℚ) * X ^ j := by
  have hP' : ∀ j, (((P.map (Int.cast : ℤ → ℚ)).getD j 0) : ℚ) = ((P.getD j 0 : ℤ) : ℚ) := by
    intro j
    by_cases hj : j < P.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]; simp
    · simp only [not_lt] at hj
      rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ hj]; simp
  have e1 : ∑ j ∈ range P.length, C ((P.getD j 0 : ℤ) : ℚ) * X ^ j =
      ∑ j ∈ range (P.map (Int.cast : ℤ → ℚ)).length,
        C ((P.map (Int.cast : ℤ → ℚ)).getD j 0) * X ^ j := by
    rw [List.length_map]; apply Finset.sum_congr rfl; intro j _; rw [hP']
  rw [e1]
  ext k
  rw [q88, q89, hP']
  by_cases hk : k < K₁
  · rw [← q95 k hk]; push_cast
    apply Finset.sum_congr rfl; intro i _
    by_cases h1 : i ≤ k
    · by_cases h2 : k - i = 0
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  · simp only [not_lt] at hk
    rw [List.getD_eq_default _ _ (by omega)]
    have := q94 (k - e) (by omega)
    have e2 : k - e + e = k := by omega
    rw [e2] at this
    have e3 : ((0 : ℤ) : ℚ) = ((∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) *
        (a (k - i) : ℤ) : ℤ) : ℚ) := by rw [this]
    rw [e3]; push_cast
    apply Finset.sum_congr rfl; intro i hi
    simp only [Finset.mem_range] at hi
    rw [if_pos (by omega), if_neg (by omega)]

end GF

/-! ## Arrays read column by column -/

section Transpose
variable (nb : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nb a b c d)]

def nbT (t s t' s' : ℕ) : Prop := nb s t s' t'

instance (t s t' s' : ℕ) : Decidable (nbT nb t s t' s') := by unfold nbT; infer_instance

def q91 (dL : Bool) {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) : Prop :=
  Monotone (fun i => List.ofFn (A i)) ∧ q5 dL (fun j => List.ofFn (fun i => A i j))

instance (dL : Bool) {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) : Decidable (q91 dL A) := by
  unfold q91 q5; split <;> infer_instance

end Transpose
end MinNbLib
namespace OMA.P_oeis_a219699
open OMA.S_oeis_a219699 MinNbLib Finset PowerSeries
theorem q92 (n : ℕ) : a n = AC 3 1 nb true true n := by
  unfold a AC IsSorted minNb q24 q8 q5 q7
  rfl

theorem hnb : ∀ t s t' s', nb t s t' s' ↔ (t' + 1 = t ∧ nb 1 s 0 s') ∨
    (t' = t ∧ nb 1 s 1 s') ∨ (t' = t + 1 ∧ nb 1 s 2 s') := by
  intro t s t' s'
  unfold nb
  have e1 : ∀ x : ℕ, (x = x + 1 + 1) = False := fun x => by simp; omega
  have e2 : ∀ x : ℕ, (x + 1 + 1 = x) = False := fun x => by simp; omega
  rcases (by omega : t' + 1 = t ∨ t' = t ∨ t' = t + 1 ∨ (t' ≠ t ∧ t' + 1 ≠ t ∧ t' ≠ t + 1)) with
    h | h | h | ⟨h1, h2, h3⟩
  · subst h; simp [e1, e2]; try tauto
  · subst h; simp [e1, e2]; try tauto
  · subst h; simp [e1, e2]; try tauto
  · simp [h1, h2, h3]

/-- Configuration codes of the automaton states. -/
def stT : List (List ℕ) := [[1053, 1054, 1058, 1060, 1061], [855, 858, 859, 860, 862, 863, 1037, 1041, 1062, 1063, 1067, 1069, 1070], [], [1035, 1042, 1043], [1125, 1133], [756, 758, 759, 760, 762, 763, 764, 783, 787, 789, 791, 794, 796, 798, 846, 850, 854, 855, 858, 859, 860, 862, 863, 990, 992, 996, 998, 1035, 1037, 1041, 1042, 1043, 1062, 1063, 1067, 1069, 1070, 1125, 1133], [792, 799, 800, 882, 890], [1037, 1041], [1044, 1052], [747, 749, 751, 753, 755, 756, 758, 759, 760, 762, 763, 764, 765, 769, 773, 783, 787, 789, 791, 792, 794, 796, 798, 799, 800, 801, 809, 846, 850, 854, 855, 858, 859, 860, 862, 863, 990, 992, 996, 998, 1035, 1037, 1041, 1042, 1043, 1044, 1052, 1062, 1063, 1067, 1069, 1070, 1125, 1133], [846, 850, 854, 882, 890], [792, 799, 800, 801, 809, 882, 890, 1035, 1042, 1043], [794, 796, 798], [792, 799, 800], [801, 809], [882, 890], [783, 787, 789, 791, 990, 992, 996, 998], [765, 769, 773, 801, 809, 846, 850, 854, 882, 890], [801, 809, 1044, 1052], [801, 809, 1044, 1052, 1125, 1133], [794, 796, 798, 1037, 1041], [792, 799, 800, 1035, 1042, 1043], [801, 809, 882, 890], [747, 749, 751, 753, 755, 765, 769, 773, 783, 787, 789, 791], [765, 769, 773, 783, 787, 789, 791, 990, 992, 996, 998, 1044, 1052], [747, 749, 751, 753, 755, 765, 769, 773, 783, 787, 789, 791, 990, 992, 996, 998], [747, 749, 751, 753, 755, 765, 769, 773, 783, 787, 789, 791, 801, 809], [765, 769, 773, 801, 809], [747, 749, 751, 753, 755, 765, 769, 773, 783, 787, 789, 791, 801, 809, 990, 992, 996, 998, 1044, 1052]]

/-- Transitions of the automaton, indexed by output letter code. -/
def nxT : List (List ℕ) := [[1, 2, 2, 2, 3, 2, 2, 4], [5, 2, 2, 2, 6, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2], [7, 2, 2, 2, 3, 2, 8, 2], [2, 2, 2, 2, 2, 2, 2, 4], [9, 10, 2, 2, 11, 2, 8, 4], [12, 2, 2, 2, 13, 2, 14, 15], [16, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 8], [9, 17, 2, 2, 11, 2, 18, 19], [2, 10, 2, 2, 2, 2, 2, 15], [20, 2, 2, 2, 21, 2, 18, 22], [23, 2, 2, 2, 2, 2, 2, 2], [12, 2, 2, 2, 13, 2, 14, 2], [2, 2, 2, 2, 2, 2, 2, 14], [2, 2, 2, 2, 2, 2, 2, 15], [24, 2, 2, 2, 14, 2, 2, 2], [2, 17, 2, 2, 2, 2, 2, 22], [2, 2, 2, 2, 2, 2, 2, 18], [2, 2, 2, 2, 2, 2, 2, 19], [25, 2, 2, 2, 2, 2, 2, 2], [20, 2, 2, 2, 21, 2, 18, 2], [2, 2, 2, 2, 2, 2, 2, 22], [26, 27, 2, 2, 14, 2, 2, 2], [24, 27, 2, 2, 14, 2, 2, 8], [28, 27, 2, 2, 14, 2, 2, 2], [26, 27, 2, 2, 14, 2, 2, 14], [2, 27, 2, 2, 2, 2, 2, 14], [28, 27, 2, 2, 14, 2, 2, 18]]

/-- State count vectors for lengths 0 to 10. -/
def q93 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 5, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 58, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 497, 1, 2, 0, 0, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 4068, 1, 2, 0, 0, 1, 4, 1, 1, 1, 1, 1, 3, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], [0, 0, 32719, 1, 2, 0, 0, 1, 6, 1, 1, 1, 1, 1, 7, 3, 1, 2, 5, 2, 2, 2, 3, 1, 2, 1, 1, 2, 0], [0, 0, 262061, 1, 2, 0, 0, 1, 9, 1, 1, 1, 1, 1, 17, 4, 1, 3, 9, 3, 3, 3, 6, 1, 3, 2, 2, 7, 1], [0, 0, 2097016, 1, 2, 0, 0, 1, 13, 1, 1, 1, 1, 1, 37, 5, 1, 4, 15, 4, 4, 4, 10, 1, 4, 3, 3, 16, 3], [0, 0, 16777001, 1, 2, 0, 0, 1, 18, 1, 1, 1, 1, 1, 72, 6, 1, 5, 24, 5, 5, 5, 15, 1, 5, 4, 4, 30, 6], [0, 0, 134217400, 1, 2, 0, 0, 1, 24, 1, 1, 1, 1, 1, 128, 7, 1, 6, 37, 6, 6, 6, 21, 1, 6, 5, 5, 50, 10], [0, 0, 1073741340, 1, 2, 0, 0, 1, 31, 1, 1, 1, 1, 1, 212, 8, 1, 7, 55, 7, 7, 7, 28, 1, 7, 6, 6, 77, 15]]

theorem hT0 : (q54 (q59 3 1 true) == q54 (stT.getD 0 []) && decide (0 < 29)) = true := by
  decide +kernel

theorem hR0 : q62 3 1 nb true true stT nxT 29 0 29 = true := by decide +kernel

theorem hT : q61 3 1 nb true true stT nxT 29 = true :=
  q64 hT0 (fun d hd =>
    q63 hR0 d (by omega) (by omega))

theorem hL : q80 3 1 stT nxT 29 = true := by decide +kernel

theorem hV0 : (q93.getD 0 [] == (List.range 29).map (fun d => if d = 0 then 1 else 0)) = true := by
  decide +kernel

theorem hS0 : (List.range' 0 10).all (q74 3 1 nxT 29 q93) = true := by
  decide +kernel

theorem hV : q75 3 1 nxT 29 q93 = true :=
  q76 q93 hV0 (fun d hd =>
    all_range'_spec hS0 d (by omega) (Nat.lt_of_lt_of_le hd (by decide +kernel)))

theorem hU : q86 stT 29 q93 5 4 = true := by decide +kernel

theorem v0 : a 0 = 1 := by rw [q92, q85 hnb hT q93 hV 0 (by decide)]; decide +kernel
theorem v1 : a 1 = 3 := by rw [q92, q85 hnb hT q93 hV 1 (by decide)]; decide +kernel
theorem v2 : a 2 = 5 := by rw [q92, q85 hnb hT q93 hV 2 (by decide)]; decide +kernel
theorem v3 : a 3 = 13 := by rw [q92, q85 hnb hT q93 hV 3 (by decide)]; decide +kernel
theorem v4 : a 4 = 25 := by rw [q92, q85 hnb hT q93 hV 4 (by decide)]; decide +kernel
theorem v5 : a 5 = 45 := by rw [q92, q85 hnb hT q93 hV 5 (by decide)]; decide +kernel
theorem v6 : a 6 = 78 := by rw [q92, q85 hnb hT q93 hV 6 (by decide)]; decide +kernel
theorem v7 : a 7 = 130 := by rw [q92, q85 hnb hT q93 hV 7 (by decide)]; decide +kernel
theorem v8 : a 8 = 208 := by rw [q92, q85 hnb hT q93 hV 8 (by decide)]; decide +kernel
theorem v9 : a 9 = 320 := by rw [q92, q85 hnb hT q93 hV 9 (by decide)]; decide +kernel
theorem v10 : a 10 = 475 := by rw [q92, q85 hnb hT q93 hV 10 (by decide)]; decide +kernel

theorem q94 (n : ℕ) (hn : 4 ≤ n) :
    ∑ i ∈ range (5 + 1), (-1) ^ i * ((5 : ℕ).choose i : ℤ) * (a (n + 5 - i) : ℤ) = 0 := by
  have := q87 hnb hT hL q93 hV 5 4 hU n hn
  simpa only [q92] using this

theorem q95 : ∀ k < 9, (∑ i ∈ range (5 + 1), if i ≤ k then (-1) ^ i * ((5 : ℕ).choose i : ℤ) *
    (if k - i = 0 then 0 else (a (k - i) : ℤ)) else 0) = ([0, 3, -10, 18, -20, 15, -5] : List ℤ).getD k 0 := by
  intro k hk
  interval_cases k <;> norm_num [Finset.sum_range_succ, Nat.choose, v1, v2, v3, v4, v5, v6, v7, v8]

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
    X * (3 - 10 * X + 18 * X ^ 2 - 20 * X ^ 3 + 15 * X ^ 4 - 5 * X ^ 5) := by
  rw [q90 a 5 4 9 [0, 3, -10, 18, -20, 15, -5] q94 (by norm_num) (by norm_num) (by norm_num) q95]
  simp [Finset.sum_range_succ]
  ring

theorem rec (n : ℕ) (hn : 6 < n) : (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  by_cases h : 9 ≤ n
  · have := q94 (n - 5) (by omega)
    have e0 : n - 5 + 5 = n := by omega
    simp only [e0] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num [Nat.choose] at this
    linarith
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]

end OMA.P_oeis_a219699

theorem OMA.solution : type_of% @OMA.S_oeis_a219699.main :=
  ⟨OMA.P_oeis_a219699.gf, OMA.P_oeis_a219699.rec⟩
