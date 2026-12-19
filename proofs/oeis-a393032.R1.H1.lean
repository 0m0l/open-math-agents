import OMAReductions.R_oeis_a393032_R1
import Mathlib

-- Step oeis-a393032.R1.H1: hypothesis H1 of reduction oeis-a393032.R1
-- Credit: @YevhenDiachenko0
-- H1 := ways 2879 = 5
--
-- Proof by a verified exhaustive search.
-- (1) `Valid a e n L`: L lists pairs (s, x) with bases above a strictly increasing, exponents
--     below e strictly decreasing and at least 2, and powers summing to n.
-- (2) `enum f a e n` lists candidates by trying every exponent x < e and every base s > a with
--     s ^ x ≤ n, then recursing on n - s ^ x; we prove it contains every `Valid` list (n < f).
-- (3) In a way of writing 2879 every base after the first is ≥ 2, so its exponent is ≤ 11.
--     If the first base is ≥ 2 the list is `Valid 1 12 2879`. If it is 1, the rest T is
--     `Valid 1 12 2878`, and the restriction fixes the first pair as (1, y + 1), y the first
--     exponent of T (T = [] is impossible since 1 ≠ 2879).
-- (4) The kernel runs both searches (split by first exponent, about 87000 loop steps): search A
--     finds 3 lists and search B finds 2 tails, giving exactly the 5 lists of `S5`; conversely
--     each list of `S5` is checked to be a way.

namespace OMA.A393032R1H1

open OMA.S_oeis_a393032

/-! ### Admissible chains -/

/-- `Valid a e n L`: bases above `a` increase, exponents below `e` decrease (all `≥ 2`), and the
powers sum to `n`. -/
def Valid : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, n, [] => n = 0
  | a, e, n, p :: L => a < p.1 ∧ 2 ≤ p.2 ∧ p.2 < e ∧ p.1 ^ p.2 ≤ n ∧ Valid p.1 p.2 (n - p.1 ^ p.2) L

lemma toValid : ∀ (L : List (ℕ × ℕ)) (a e : ℕ),
    L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) → (∀ p ∈ L, 0 < p.1 ∧ 1 < p.2) →
    (∀ p ∈ L, a < p.1 ∧ p.2 < e) → Valid a e (L.map (fun a => a.1 ^ a.2)).sum L := by
  intro L
  induction L with
  | nil => intro a e _ _ _; rfl
  | cons p L ih =>
    intro a e hpw hpos hb
    rw [List.pairwise_cons] at hpw
    have hp := hb p List.mem_cons_self
    have hp2 := hpos p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    refine ⟨hp.1, by omega, hp.2, Nat.le_add_right _ _, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact ih p.1 p.2 hpw.2 (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      (fun q hq => hpw.1 q hq)

/-! ### The enumerator -/

abbrev LL := List (List (ℕ × ℕ))

/-- Bases `s, s + 1, …` (at most `k` of them) while `s ^ x ≤ n`. -/
def sLoop (E : ℕ → ℕ → ℕ → LL) (x n : ℕ) (k : ℕ) : ℕ → LL :=
  Nat.rec (motive := fun _ => ℕ → LL) (fun _ => [])
    (fun _ ih s => cond (Nat.ble (s ^ x) n) ((E s x (n - s ^ x)).map (List.cons (s, x)) ++ ih (s + 1))
      []) k

/-- Exponents `2 ≤ x < e`. -/
def xLoop (E : ℕ → ℕ → ℕ → LL) (a n : ℕ) (e : ℕ) : LL :=
  Nat.rec (motive := fun _ => LL) []
    (fun x ih => cond (Nat.ble 2 x) (sLoop E x n n (a + 1)) [] ++ ih) e

def enum (f : ℕ) : ℕ → ℕ → ℕ → LL :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → LL) (fun _ _ _ => [])
    (fun _ ih a e n => cond (Nat.beq n 0) [[]] [] ++ xLoop ih a n e) f

lemma sLoop_succ (E : ℕ → ℕ → ℕ → LL) (x n k s : ℕ) : sLoop E x n (k + 1) s =
    cond (Nat.ble (s ^ x) n) ((E s x (n - s ^ x)).map (List.cons (s, x)) ++ sLoop E x n k (s + 1))
      [] := rfl

lemma xLoop_succ (E : ℕ → ℕ → ℕ → LL) (a n x : ℕ) :
    xLoop E a n (x + 1) = cond (Nat.ble 2 x) (sLoop E x n n (a + 1)) [] ++ xLoop E a n x := rfl

lemma enum_succ (f a e n : ℕ) :
    enum (f + 1) a e n = cond (Nat.beq n 0) [[]] [] ++ xLoop (enum f) a n e := rfl

lemma sLoop_mem (E : ℕ → ℕ → ℕ → LL) (x n s0 : ℕ) (l : List (ℕ × ℕ)) (hx : s0 ^ x ≤ n)
    (hl : l ∈ E s0 x (n - s0 ^ x)) :
    ∀ k s, s ≤ s0 → s0 < s + k → (s0, x) :: l ∈ sLoop E x n k s := by
  intro k
  induction k with
  | zero => intro s h1 h2; omega
  | succ k ih =>
    intro s h1 h2
    rw [sLoop_succ]
    have hs : Nat.ble (s ^ x) n = true :=
      Nat.ble_eq.mpr (le_trans (Nat.pow_le_pow_left h1 x) hx)
    rw [hs, cond_true, List.mem_append]
    by_cases e : s = s0
    · subst e
      exact Or.inl (List.mem_map_of_mem hl)
    · exact Or.inr (ih (s + 1) (by omega) (by omega))

lemma xLoop_mem (E : ℕ → ℕ → ℕ → LL) (a n x : ℕ) (hx : 2 ≤ x) (l : List (ℕ × ℕ))
    (hl : l ∈ sLoop E x n n (a + 1)) : ∀ e, x < e → l ∈ xLoop E a n e := by
  intro e
  induction e with
  | zero => intro h; omega
  | succ e ih =>
    intro h
    rw [xLoop_succ, List.mem_append]
    by_cases h' : x = e
    · subst h'
      rw [Nat.ble_eq.mpr hx, cond_true]
      exact Or.inl hl
    · exact Or.inr (ih (by omega))

lemma enum_complete : ∀ f a e n (L : List (ℕ × ℕ)), n < f → Valid a e n L → L ∈ enum f a e n := by
  intro f
  induction f with
  | zero => intro a e n L h; omega
  | succ f ih =>
    intro a e n L hn hv
    rw [enum_succ, List.mem_append]
    cases L with
    | nil =>
      have h0 : n = 0 := hv
      subst h0
      left
      simp
    | cons p L =>
      right
      obtain ⟨s, x⟩ := p
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv
      simp only at h1 h2 h3 h4 h5
      have hs1 : 1 ≤ s ^ x := Nat.one_le_pow _ _ (by omega)
      have hsn : s ≤ n := le_trans (Nat.le_self_pow (by omega) s) h4
      have hL := ih s x (n - s ^ x) L (by omega) h5
      exact xLoop_mem _ a n x h2 _ (sLoop_mem _ x n s L h4 hL n (a + 1) (by omega) (by omega)) e h3

/-! ### The search -/

lemma xLoop_inv (E : ℕ → ℕ → ℕ → LL) (a n : ℕ) (l : List (ℕ × ℕ)) :
    ∀ e, l ∈ xLoop E a n e → ∃ x, 2 ≤ x ∧ x < e ∧ l ∈ sLoop E x n n (a + 1) := by
  intro e
  induction e with
  | zero => intro h; exact absurd h List.not_mem_nil
  | succ e ih =>
    intro h
    rw [xLoop_succ, List.mem_append] at h
    rcases h with h | h
    · cases hb : Nat.ble 2 e
      · rw [hb, cond_false] at h
        exact absurd h List.not_mem_nil
      · rw [hb, cond_true] at h
        exact ⟨e, Nat.ble_eq.mp hb, by omega, h⟩
    · obtain ⟨x, h1, h2, h3⟩ := ih h
      exact ⟨x, h1, by omega, h3⟩

def S5 : LL :=
  [[(2, 11), (3, 4), (5, 3), (25, 2)], [(1, 10), (2, 9), (3, 5), (6, 4), (7, 3), (22, 2)],
    [(2, 9), (3, 5), (5, 4), (7, 3), (34, 2)], [(1, 7), (2, 6), (4, 4), (13, 3), (19, 2)],
    [(3, 6), (5, 3), (45, 2)]]

/-- Prefix a list `T` (starting with exponent `y`) with `(1, y + 1)`. -/
def ext : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: T => (1, p.2 + 1) :: p :: T

/-- Search A: ways of writing 2879 with all bases at least 2 (split by the first exponent). -/
def okA (x : ℕ) : Bool := (sLoop (enum 2879) x 2879 2879 2).all (fun L => decide (L ∈ S5))

/-- Search B: ways of writing 2878 with all bases at least 2 and exponents below 12. -/
def okB (x : ℕ) : Bool := (sLoop (enum 2878) x 2878 2878 2).all (fun T => decide (ext T ∈ S5))

lemma okA2 : okA 2 = true := by decide +kernel

lemma okA3 : okA 3 = true := by decide +kernel

lemma okA4 : okA 4 = true := by decide +kernel

lemma okA5 : okA 5 = true := by decide +kernel

lemma okA6 : okA 6 = true := by decide +kernel

lemma okA7 : okA 7 = true := by decide +kernel

lemma okA8 : okA 8 = true := by decide +kernel

lemma okA9 : okA 9 = true := by decide +kernel

lemma okA10 : okA 10 = true := by decide +kernel

lemma okA11 : okA 11 = true := by decide +kernel

lemma okB2 : okB 2 = true := by decide +kernel

lemma okB3 : okB 3 = true := by decide +kernel

lemma okB4 : okB 4 = true := by decide +kernel

lemma okB5 : okB 5 = true := by decide +kernel

lemma okB6 : okB 6 = true := by decide +kernel

lemma okB7 : okB 7 = true := by decide +kernel

lemma okB8 : okB 8 = true := by decide +kernel

lemma okB9 : okB 9 = true := by decide +kernel

lemma okB10 : okB 10 = true := by decide +kernel

lemma okB11 : okB 11 = true := by decide +kernel

lemma okA_all (x : ℕ) (h1 : 2 ≤ x) (h2 : x < 12) : okA x = true := by
  interval_cases x
  exacts [okA2, okA3, okA4, okA5, okA6, okA7, okA8, okA9, okA10, okA11]

lemma okB_all (x : ℕ) (h1 : 2 ≤ x) (h2 : x < 12) : okB x = true := by
  interval_cases x
  exacts [okB2, okB3, okB4, okB5, okB6, okB7, okB8, okB9, okB10, okB11]

lemma memA (L : List (ℕ × ℕ)) (h : Valid 1 12 2879 L) : L ∈ S5 := by
  have hm := enum_complete 2880 1 12 2879 L (by norm_num) h
  rw [enum_succ, List.mem_append] at hm
  rcases hm with hm | hm
  · rw [show Nat.beq 2879 0 = false from rfl, cond_false] at hm
    exact absurd hm List.not_mem_nil
  · obtain ⟨x, h1, h2, h3⟩ := xLoop_inv _ 1 2879 L 12 hm
    exact of_decide_eq_true (List.all_eq_true.mp (okA_all x h1 h2) L h3)

lemma memB (T : List (ℕ × ℕ)) (h : Valid 1 12 2878 T) : ext T ∈ S5 := by
  have hm := enum_complete 2879 1 12 2878 T (by norm_num) h
  rw [enum_succ, List.mem_append] at hm
  rcases hm with hm | hm
  · rw [show Nat.beq 2878 0 = false from rfl, cond_false] at hm
    exact absurd hm List.not_mem_nil
  · obtain ⟨x, h1, h2, h3⟩ := xLoop_inv _ 1 2878 T 12 hm
    exact of_decide_eq_true (List.all_eq_true.mp (okB_all x h1 h2) T h3)

/-! ### Exponent bound -/

lemma exp_le (s x : ℕ) (hs : 2 ≤ s) (h : s ^ x ≤ 2879) : x ≤ 11 := by
  by_contra hx
  have h1 : 2 ^ 12 ≤ s ^ x :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_le_pow_left hs x)
  norm_num at h1
  omega

lemma rep_mem (L : List (ℕ × ℕ)) (h : Rep 2879 L) : L ∈ S5 := by
  obtain ⟨hne, hpw, hpos, hsum, h1, h2⟩ := h
  have hle : ∀ p ∈ L, p.1 ^ p.2 ≤ 2879 := fun p hp =>
    hsum ▸ List.le_sum_of_mem (List.mem_map_of_mem hp)
  cases L with
  | nil => exact absurd rfl hne
  | cons q L' =>
    have hq0 := (hpos q List.mem_cons_self).1
    have hpw' := List.pairwise_cons.mp hpw
    -- every later base is at least 2, so every later exponent is at most 11
    have htail : ∀ p ∈ L', 1 < p.1 ∧ p.2 < 12 := by
      intro p hp
      have hqp := (hpw'.1 p hp).1
      have := exp_le p.1 p.2 (by omega) (hle p (List.mem_cons_of_mem _ hp))
      exact ⟨by omega, by omega⟩
    have hpos' : ∀ p ∈ L', 0 < p.1 ∧ 1 < p.2 := fun p hp => hpos p (List.mem_cons_of_mem _ hp)
    by_cases hq1 : q.1 = 1
    · obtain ⟨s, x⟩ := q
      simp only at hq1
      subst hq1
      simp only [List.map_cons, List.sum_cons, one_pow] at hsum
      have hv := toValid L' 1 12 hpw'.2 hpos' htail
      rw [show (L'.map (fun a => a.1 ^ a.2)).sum = 2878 by omega] at hv
      have hm := memB L' hv
      cases L' with
      | nil => simp at hsum
      | cons b M =>
        have hx := h2 x b M rfl
        subst hx
        exact hm
    · have hq2 : 1 < q.1 ∧ q.2 < 12 := by
        have := exp_le q.1 q.2 (by omega) (hle q List.mem_cons_self)
        exact ⟨by omega, by omega⟩
      have hv := toValid (q :: L') 1 12 hpw hpos (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hq2
        · exact htail p hp)
      rw [hsum] at hv
      exact memA _ hv

lemma mem_rep (L : List (ℕ × ℕ)) (h : L ∈ S5) : Rep 2879 L := by
  simp only [S5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨by decide, by decide, by decide, by decide, fun x h => by simp at h, ?_⟩ <;>
  · intro x b M h
    injection h with h1 h2
    injection h1 with h3 h4
    injection h2 with h5 h6
    subst h4 h5
    first | rfl | omega

end OMA.A393032R1H1

open OMA.S_oeis_a393032 OMA.A393032R1H1 in
theorem OMA.solution : OMA.R_oeis_a393032_R1.H1 := by
  show ways 2879 = 5
  have hset : {L : List (ℕ × ℕ) | Rep 2879 L} = (S5.toFinset : Set (List (ℕ × ℕ))) := by
    rw [List.coe_toFinset]
    ext L
    exact ⟨rep_mem L, mem_rep L⟩
  unfold ways
  rw [hset, Set.ncard_coe_finset]
  decide
