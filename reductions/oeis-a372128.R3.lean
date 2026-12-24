import OMAStatements.S_oeis_a372128

/-!
# A372128 via dyadic cells and the two operands of a right child

The parent positions used here are i+1. A right child y=a(2*i+3)
is tested as a parent only after the first 4*i+5 terms have been used.
No assumption about a particular omitted integer is made in either step.
-/

namespace OMA.R_oeis_a372128_R3
open OMA.S_oeis_a372128

/-- For any fixed cell width and any error fraction, arbitrarily long
offset intervals [k,2k) occur above powers of two in which, apart from
the allowed exceptions, the parent occurs and its right child is the
largest label in its dyadic cell up to the time that child is processed. -/
def H1 : Prop :=
  ∀ b c K : ℕ, 0 < c →
    ∃ (k s : ℕ) (E : Finset ℕ), K ≤ k ∧ 2*k ≤ 2^s ∧ c * E.card < k ∧
      ∀ u : ℕ, k ≤ u → u < 2*k → u ∉ E →
        ∃ i : ℕ, a (i+1) = 2^s+u ∧
          ∀ j : ℕ, j < 4*i+5 →
            a (j+1) / 2^b = a (2*i+3) / 2^b → a (j+1) ≤ a (2*i+3)

/-- For each bit, a positive proportion of offsets in every sufficiently
long interval [k,2k) above a power of two either do not occur as parents
or have that bit clear in both the parent and the left child. -/
def H2 : Prop :=
  ∀ h : ℕ, ∃ c K : ℕ, 0 < c ∧
    ∀ k s : ℕ, K ≤ k → 2*k ≤ 2^s →
      ∃ D : Finset ℕ, k ≤ c * D.card ∧
        ∀ u ∈ D, k ≤ u ∧ u < 2*k ∧
          ∀ i : ℕ, a (i+1) = 2^s+u →
            (a (i+1)).testBit h = false ∧ (a (2*i+2)).testBit h = false

-- History and greedy-choice lemmas adapted from the merged reduction R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/170873
theorem history_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih, Nat.mul_succ, Nat.add_assoc]

theorem parent_mem (k : ℕ) : (terms k).reverse.getD k 0 ∈ terms k := by
  have h : k < (terms k).reverse.length := by simp [history_length]; omega
  rw [List.getD_eq_getElem _ _ h, ← List.mem_reverse]
  exact List.getElem_mem _

theorem dyadic_candidate {l : List ℕ} {x r : ℕ} (hx : x ∈ l) (hp : 0 < x)
    (hl : ∀ y ∈ l, y < 2 ^ r) :
    0 < 2 ^ r ∧ 2 ^ r ∉ l ∧ (2 ^ r ||| x) ∉ l ∧ (2 ^ r ||| x) ≠ 2 ^ r := by
  have hor : 2 ^ r ||| x = x + 2 ^ r := by
    rw [Nat.or_comm, Nat.or_two_pow_eq_add_of_lt (hl x hx)]
  rw [hor]
  exact ⟨by positivity, fun h => (Nat.lt_irrefl _) (hl _ h),
    fun h => by have := hl _ h; omega, by omega⟩

theorem pick_least {l : List ℕ} {x : ℕ} (hx : x ∈ l) (hp : 0 < x) :
    IsLeast {v : ℕ | 0 < v ∧ v ∉ l ∧ (v ||| x) ∉ l ∧ (v ||| x) ≠ v} (pick l x) := by
  apply isLeast_csInf
  refine ⟨_, dyadic_candidate (r := (l.max?.getD 0) + 1) hx hp ?_⟩
  intro y hy
  have h : y ≤ l.max?.getD 0 := List.le_max?_getD_of_mem hy
  have hpow : l.max?.getD 0 + 1 < 2 ^ (l.max?.getD 0 + 1) := Nat.lt_two_pow_self
  omega

theorem history_valid (k : ℕ) :
    (terms k).Nodup ∧ ∀ y ∈ terms k, 0 < y := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    let l := terms k
    let x := l.reverse.getD k 0
    let v := pick l x
    have hx : x ∈ l := parent_mem k
    have h := (pick_least hx (ih.2 x hx)).1
    change 0 < v ∧ v ∉ l ∧ (v ||| x) ∉ l ∧ (v ||| x) ≠ v at h
    change ((v ||| x) :: v :: l).Nodup ∧ _
    constructor
    · simpa only [List.nodup_cons, List.mem_cons, not_or] using
        And.intro (And.intro h.2.2.2 h.2.2.1) (And.intro h.2.1 ih.1)
    · intro y hy
      change y ∈ (v ||| x) :: v :: l at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact lt_of_lt_of_le h.1 Nat.left_le_or
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact ih.2 y hy

theorem history_stable {k s i : ℕ} (hks : k ≤ s) (hi : i < 2 * k + 1) :
    (terms s).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction s, hks using Nat.le_induction with
  | base => rfl
  | succ s hks ih =>
    simp only [terms, List.reverse_cons, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by simp [history_length]; omega)]
    exact ih

theorem value_at {i k : ℕ} (hi : i < 2 * k + 1) :
    a (i + 1) = (terms k).reverse.getD i 0 := by
  unfold a
  rw [Nat.add_sub_cancel]
  exact (history_stable (s := k + (i + 1)) (k := i + 1) (by omega) (by omega)).symm.trans
    (history_stable (by omega) hi)

theorem history_mem {m k : ℕ} :
    m ∈ terms k ↔ ∃ i < 2 * k + 1, a (i + 1) = m := by
  rw [← List.mem_reverse]
  constructor
  · intro h
    obtain ⟨i, hi, hm⟩ := List.mem_iff_getElem.mp h
    have hi' : i < 2 * k + 1 := by simpa [history_length] using hi
    exact ⟨i, hi', (value_at hi').trans ((List.getD_eq_getElem _ _ hi).trans hm)⟩
  · rintro ⟨i, hi, rfl⟩
    rw [value_at hi, List.getD_eq_getElem _ _ (by simpa [history_length] using hi)]
    exact List.getElem_mem _

theorem seq_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (history_valid (i + 1)).2 _ (history_mem.mpr ⟨i, by omega, rfl⟩)

theorem seq_injective : Set.InjOn a {n | 1 ≤ n} := by
  intro n hn m hm h
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let k := i + j
  have hi : i < (terms k).reverse.length := by simp [history_length, k]; omega
  have hj : j < (terms k).reverse.length := by simp [history_length, k]; omega
  rw [value_at (k := k) (i := i) (by dsimp [k]; omega),
      value_at (k := k) (i := j) (by dsimp [k]; omega),
      List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  have h' := ((List.nodup_reverse.mpr (history_valid k).1).getElem_inj_iff).mp h
  omega

theorem left_value (k : ℕ) :
    a (2 * k + 2) = pick (terms k) ((terms k).reverse.getD k 0) := by
  have h := value_at (i := 2 * k + 1) (k := k + 1) (by omega)
  rw [h]
  simp only [terms, List.reverse_cons, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp [history_length])]
  simp [history_length]

theorem parent_eq_value (k : ℕ) : (terms k).reverse.getD k 0 = a (k + 1) :=
  (value_at (k := k) (by omega)).symm
theorem eventually_above (b : ℕ) : ∃ N : ℕ, ∀ i ≥ N, b < a (i+1) := by
  induction b with
  | zero => exact ⟨0, fun i _ => seq_pos (i+1) (by omega)⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ j : ℕ, a (j+1) = b+1
    · obtain ⟨j,hj⟩ := h
      refine ⟨max N (j+1), fun i hi => ?_⟩
      have hb := hN i (by omega)
      by_contra! he
      have eq : i+1 = j+1 := seq_injective (Nat.succ_pos i) (Nat.succ_pos j)
        (show a (i+1) = a (j+1) by omega)
      omega
    · refine ⟨N, fun i hi => ?_⟩
      have hb := hN i hi
      have ne : a (i+1) ≠ b+1 := fun e => h ⟨i,e⟩
      omega

theorem late (N : ℕ) : ∃ B, ∀ i : ℕ, B ≤ a (i+1) → N ≤ i := by
  induction N with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨max B (a (n+1)+1), fun i hi => ?_⟩
    have lo := h i (by omega)
    by_contra! he
    have : i = n := by omega
    subst i
    omega

theorem right_value (k : ℕ) :
    a (2 * k + 3) = a (2 * k + 2) ||| a (k + 1) := by
  have h := value_at (i := 2 * k + 2) (k := k + 1) (by omega)
  rw [h, left_value, ← parent_eq_value]
  simp only [terms, List.reverse_cons, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp [history_length])]
  simp [history_length]

/-- A local maximum supplies a fresh partner simultaneously for every
mask in the cell width having a bit that is clear in both operands. -/
theorem cell {b i m h : ℕ} (small : m < 2^b) (on : m.testBit h = true)
    (clear : (a (i+1)).testBit h = false ∧ (a (2*i+2)).testBit h = false)
    (peak : ∀ j : ℕ, j < 4*i+5 →
      a (j+1) / 2^b = a (2*i+3) / 2^b → a (j+1) ≤ a (2*i+3)) :
    (m ||| a (2*i+3)) ∉ terms (2*i+2) := by
  intro old
  obtain ⟨j,hj,e⟩ := history_mem.mp old
  have same : a (j+1) / 2^b = a (2*i+3) / 2^b := by
    rw [e]
    apply Nat.eq_of_testBit_eq
    intro t
    have off : m.testBit (t+b) = false :=
      Nat.testBit_eq_false_of_lt (small.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ t+b)))
    simp only [Nat.testBit_div_two_pow, Nat.testBit_or,off,Bool.false_or]
  have le := peak j (by omega) same
  rw [e] at le
  have eq := le_antisymm le Nat.right_le_or
  have bad := congrArg (fun z : ℕ => z.testBit h) eq
  simp [right_value,Nat.testBit_or,on,clear.1,clear.2] at bad

/-- All offsets with a clear bit but no fresh OR must be exceptions.
This is a finite bound with no asymptotic assumptions. -/
theorem cost {b m h k s : ℕ} (small : m < 2^b) (on : m.testBit h = true)
    (E D : Finset ℕ)
    (peaks : ∀ u : ℕ, k ≤ u → u < 2*k → u ∉ E →
      ∃ i : ℕ, a (i+1) = 2^s+u ∧ ∀ j : ℕ, j < 4*i+5 →
        a (j+1) / 2^b = a (2*i+3) / 2^b → a (j+1) ≤ a (2*i+3))
    (clear : ∀ u ∈ D, k ≤ u ∧ u < 2*k ∧
      ∀ i : ℕ, a (i+1) = 2^s+u →
        (a (i+1)).testBit h = false ∧ (a (2*i+2)).testBit h = false)
    (old : ∀ u ∈ D, ∀ i : ℕ, a (i+1) = 2^s+u →
      (m ||| a (2*i+3)) ∈ terms (2*i+2)) :
    D.card ≤ E.card := by
  apply Finset.card_le_card
  intro u hu
  by_contra out
  obtain ⟨lo,hi,good⟩ := clear u hu
  obtain ⟨i,eq,p⟩ := peaks u lo hi out
  exact cell small on (good i eq) p (old u hu i eq)

/-- The two frequency statements force arbitrarily late fresh joins
for every fixed positive mask, even when restricted to right children. -/
theorem fresh_right (peaks : H1) (bits : H2) {m : ℕ} (pos : 0 < m) (N : ℕ) :
    ∃ i ≥ N, (m ||| a (2*i+3)) ∉ terms (2*i+2) := by
  obtain ⟨h,on⟩ : ∃ h : ℕ, m.testBit h = true := by
    by_contra ho
    have zero : m = 0 := by
      apply Nat.zero_of_testBit_eq_false
      intro h
      cases e : m.testBit h with
      | false => rfl
      | true => exact (ho ⟨h,e⟩).elim
    omega
  obtain ⟨c,K,cp,hc⟩ := bits h
  obtain ⟨B,lateB⟩ := late N
  obtain ⟨k,s,E,lk,ls,sz,pk⟩ := peaks m c (max K B) cp
  obtain ⟨D,big,clear⟩ := hc k s (by omega) ls
  by_contra! absent
  have hle := cost (Nat.lt_two_pow_self (n:=m)) on E D pk clear (by
    intro u hu i e
    have kl := (clear u hu).1
    apply absent i
    exact lateB i (by omega))
  have := Nat.mul_le_mul_left c hle
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372128.main := by
  intro peaks bits
  refine ⟨fun n hn => seq_pos n hn,seq_injective,?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_contra missing
  obtain ⟨N,hN⟩ := eventually_above m
  obtain ⟨i,li,fresh⟩ := fresh_right peaks bits hm N
  have unused : m ∉ terms (2*i+2) := by
    intro h
    obtain ⟨j,_,e⟩ := history_mem.mp h
    exact missing ⟨j+1,Nat.succ_pos j,e⟩
  have large : m < a (2*i+3) := hN (2*i+2) (by omega)
  have ne : (m ||| a (2*i+3)) ≠ m := ne_of_gt (large.trans_le Nat.right_le_or)
  have least := (pick_least (parent_mem (2*i+2))
    ((history_valid (2*i+2)).2 _ (parent_mem (2*i+2)))).2
  rw [parent_eq_value] at least
  have gt : m < a (2*(2*i+2)+2) := hN (2*(2*i+2)+1) (by omega)
  rw [left_value, parent_eq_value] at gt
  exact (not_le_of_gt gt) (least ⟨hm,unused,fresh,ne⟩)

end OMA.R_oeis_a372128_R3
