import OMAStatements.S_oeis_a372128

/-!
# A372128 via disjoint binary blocks

A chain of omissions has a strong consequence. After passing to suitable
differences, every block with ANY subset of the earlier bits adjoined is
omitted. This includes all nonempty finite sums of the blocks.
-/

namespace OMA.R_oeis_a372128_R2

open OMA.S_oeis_a372128

/-- The range hits a block with some selection of bits from earlier blocks,
for every infinite sequence of nonempty blocks with ordered supports. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, (∀ i, 0 < f i) →
    (∀ i j p q : ℕ, i < j → (f i).testBit p = true → (f j).testBit q = true → p < q) →
    ∃ n u k : ℕ, (∀ p : ℕ, u.testBit p = true → ∃ i < n, (f i).testBit p = true) ∧
      a (k + 1) = (f n ||| u)

/-- No maximal omission under inclusion of bits. Only the strict upper
cone of m is assumed to be covered. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ z : ℕ, m < z → (z ||| m) = z → ∃ k, a (k + 1) = z) →
    ∃ i, a (i + 1) = m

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


/-- Once a fixed mask m is omitted, a sufficiently large value that occurs
can be joined with m without leaving the range. -/
theorem lift_tail {m : ℕ} (pos : 0 < m) (gap : ∀ i : ℕ, a (i+1) ≠ m) :
    ∃ B : ℕ, ∀ i : ℕ, B ≤ a (i+1) → ∃ j : ℕ, a (j+1) = (a (i+1) ||| m) := by
  obtain ⟨N,hN⟩ := eventually_above m
  obtain ⟨B,hB⟩ := late N
  refine ⟨B,fun i hi => ?_⟩
  have ni := hB i hi
  have covered : (m ||| a (i+1)) ∈ terms i := by
    by_contra fresh
    have unused : m ∉ terms i := by
      intro h
      obtain ⟨j,_,hj⟩ := history_mem.mp h
      exact gap j hj
    have ne : (m ||| a (i+1)) ≠ m := ne_of_gt ((hN i ni).trans_le Nat.right_le_or)
    have least := (pick_least (parent_mem i) ((history_valid i).2 _ (parent_mem i))).2
    rw [parent_eq_value] at least
    have gt : m < a (2*i+2) := hN (2*i+1) (by omega)
    rw [left_value, parent_eq_value] at gt
    exact (not_le_of_gt gt) (least ⟨pos,unused,fresh,ne⟩)
  obtain ⟨j,_,hj⟩ := history_mem.mp covered
  exact ⟨j,hj.trans (Nat.or_comm _ _)⟩

theorem bit_inclusion {x y : ℕ} (h : (y ||| x) = y) (p : ℕ)
    (hp : x.testBit p = true) : y.testBit p = true := by
  have e := congrArg (fun u : ℕ => u.testBit p) h
  simpa [Nat.testBit_or,hp] using e.symm

/-- Stabilize only finitely many bits of a nested chain at a time. -/
theorem stable_bits (c : ℕ → ℕ) (inc : ∀ i j, i ≤ j → (c j ||| c i) = c j)
    (r : ℕ) : ∃ N, ∀ j ≥ N, ∀ p < r, (c j).testBit p = (c N).testBit p := by
  induction r with
  | zero => exact ⟨0,fun _ _ _ h => by omega⟩
  | succ r ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ i, (c i).testBit r = true
    · obtain ⟨i,hi⟩ := h
      refine ⟨max i N,fun j hj p hp => ?_⟩
      rcases Nat.lt_or_eq_of_le (by omega : p ≤ r) with lt|rfl
      · exact (hN j (by omega) p lt).trans (hN _ (le_max_right i N) p lt).symm
      · exact (bit_inclusion (inc i j (by omega)) p hi).trans
          (bit_inclusion (inc i _ (le_max_left i N)) p hi).symm
    · refine ⟨N,fun j hj p hp => ?_⟩
      rcases Nat.lt_or_eq_of_le (by omega : p ≤ r) with lt|rfl
      · exact hN j hj p lt
      · have off (i : ℕ) : (c i).testBit p = false :=
          Bool.eq_false_iff.mpr (fun hi => h ⟨i,hi⟩)
        rw [off,off]

/-- Starting at any point of a chain, cut off a nonempty new block above
an arbitrary bit threshold r. Every subset of the old bits may be added. -/
theorem cut (c : ℕ → ℕ) (inc : ∀ i j, i ≤ j → (c j ||| c i) = c j)
    (big : ∀ i, i < c i) (gap : ∀ i k, a (k+1) ≠ c i) (n r : ℕ) :
    ∃ j d : ℕ, n < j ∧ 0 < d ∧ (c j ||| d) = c j ∧
      (∀ p < r, d.testBit p = false) ∧
      ∀ u : ℕ, (c n ||| u) = c n → ∀ k, a (k+1) ≠ (d ||| u) := by
  obtain ⟨t,ht⟩ := stable_bits c inc r
  let b := max n t
  have nb : n ≤ b := le_max_left _ _
  have tb : t ≤ b := le_max_right _ _
  obtain ⟨B,hB⟩ := lift_tail ((Nat.zero_le b).trans_lt (big b)) (gap b)
  let j := b + 2^(B + c b + 1)
  have bj : b < j := Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  let d := c j ^^^ c b
  have cover : (d ||| c b) = c j := by
    apply Nat.eq_of_testBit_eq
    intro p
    have e := congrArg (fun w : ℕ => w.testBit p) (inc b j bj.le)
    simp only [d,Nat.testBit_xor,Nat.testBit_or] at e ⊢
    grind
  have large : B < d := by
    by_contra! le
    have q : B + c b + 1 < 2^(B + c b + 1) := Nat.lt_two_pow_self
    have h := Nat.or_lt_two_pow (by omega : d < 2^(B + c b + 1))
      (by omega : c b < 2^(B + c b + 1))
    rw [cover] at h
    have := big j
    unfold j at *
    omega
  refine ⟨j,d,nb.trans_lt bj,by omega,?_,?_,?_⟩
  · conv => lhs; lhs; rw [← cover]
    rw [Nat.or_right_comm,Nat.or_self,cover]
  · intro p hp
    simp [d,Nat.testBit_xor,ht j (tb.trans bj.le) p hp,ht b tb p hp]
  · intro u hu k hk
    have ub : (c b ||| u) = c b := by
      conv => lhs; lhs; rw [← inc n b nb]
      rw [Nat.or_assoc,hu,inc n b nb]
    have dk : d ≤ a (k+1) := hk.symm ▸ Nat.left_le_or
    obtain ⟨l,hl⟩ := hB k (by omega)
    rw [hk,Nat.or_assoc,Nat.or_comm u,ub,cover] at hl
    exact gap j l hl

/-- The implication from infinite chains to missing binary blocks does
not require a hypothesis about all the other omissions. -/
theorem missing_blocks (c : ℕ → ℕ) (inc : ∀ i j, i ≤ j → (c j ||| c i) = c j)
    (big : ∀ i, i < c i) (gap : ∀ i k, a (k+1) ≠ c i) :
    ∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧
      (∀ i j p q : ℕ, i < j → (f i).testBit p = true → (f j).testBit q = true → p < q) ∧
      ∀ n u : ℕ, (∀ p : ℕ, u.testBit p = true → ∃ i < n, (f i).testBit p = true) →
        ∀ k, a (k+1) ≠ (f n ||| u) := by
  choose j d h using fun n => cut c inc big gap n (c n)
  let g : ℕ → ℕ := Nat.rec 0 (fun _ t => j t)
  have mono : StrictMono g := strictMono_nat_of_lt_succ (fun i => (h (g i)).1)
  have old (i n p : ℕ) (hin : i < n) (hp : (d (g i)).testBit p = true) :
      (c (g n)).testBit p = true := by
    have e : (c (g (i+1))).testBit p = true :=
      bit_inclusion (h (g i)).2.2.1 p hp
    exact bit_inclusion (inc _ _ (mono.monotone (show i+1 ≤ n from hin))) p e
  refine ⟨fun i => d (g i),fun i => (h (g i)).2.1,?_,?_⟩
  · intro i n p q hin hp hq
    have e := old i n p hin hp
    have lt : p < c (g n) := by
      by_contra! ge
      have b := Nat.testBit_lt_two_pow (ge.trans_lt (Nat.lt_two_pow_self (n := p)))
      simp [b] at e
    by_contra! le
    have := (h (g n)).2.2.2.1 q (le.trans_lt lt)
    exact Bool.noConfusion (hq.symm.trans this)
  · intro n u hu
    apply (h (g n)).2.2.2.2 u
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_or]
    cases he : u.testBit p with
    | false => simp
    | true =>
      obtain ⟨i,hi,hp⟩ := hu p he
      simp [old i n p hi hp]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372128.main := by
  intro hit extend
  refine ⟨fun n hn => seq_pos n hn,seq_injective,?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_contra notIn
  let G := {x : ℕ // 0 < x ∧ ∀ k, a (k+1) ≠ x}
  have start : ∀ k : ℕ, a (k+1) ≠ m :=
    fun k hk => notIn ⟨k+1,Nat.succ_pos k,hk⟩
  have step (x : G) : ∃ z : G, x.val < z.val ∧ (z.val ||| x.val) = z.val := by
    by_contra bad
    have used := extend x.val x.property.1 (by
      intro z gt sub
      by_contra absent
      exact bad ⟨⟨z,by omega,fun k hk => absent ⟨k,hk⟩⟩,gt,sub⟩)
    obtain ⟨i,hi⟩ := used
    exact x.property.2 i hi
  choose next hn using step
  let C : ℕ → G := Nat.rec (⟨m,hm,start⟩ : G) (fun _ t => next t)
  let c : ℕ → ℕ := fun i => (C i).val
  have big (i : ℕ) : i < c i := by
    induction i with
    | zero => exact hm
    | succ i ih =>
      have gt : c i < c (i+1) := (hn (C i)).1
      omega
  have inc (i j : ℕ) (ij : i ≤ j) : (c j ||| c i) = c j := by
    induction j, ij using Nat.le_induction with
    | base => exact Nat.or_self _
    | succ j _ ih =>
      have t : (c (j+1) ||| c j) = c (j+1) := (hn (C j)).2
      conv => lhs; lhs; rw [← t]
      rw [Nat.or_assoc,ih,t]
  obtain ⟨f,hf,ord,miss⟩ := missing_blocks c inc big (fun i => (C i).property.2)
  obtain ⟨n,u,k,hu,e⟩ := hit f hf ord
  exact miss n u hu k e

end OMA.R_oeis_a372128_R2
