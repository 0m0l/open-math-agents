import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1_H3_R1

namespace E1182BP

def full (k : ℕ) : ℕ := 2 ^ (2 ^ k) - 1

theorem testBit_full (k s : ℕ) : (full k).testBit s = decide (s < 2 ^ k) := by
  simp [full, Nat.testBit_two_pow_sub_one]

def ind : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, t => if t = k then full k <<< 2 ^ k else ind k t ||| (ind k t <<< 2 ^ k)

theorem ind_lt : ∀ k t, ind k t < 2 ^ (2 ^ k)
  | 0, t => by simp [ind]
  | k + 1, t => by
    have ih := ind_lt k t
    have hp : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
      rw [pow_succ, pow_mul, sq]
    unfold ind
    split
    · rw [Nat.shiftLeft_eq, hp]
      have : full k < 2 ^ (2 ^ k) := by unfold full; have := Nat.one_le_two_pow (n := 2 ^ k); omega
      exact Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
    · have hle : 2 ^ 2 ^ k ≤ 2 ^ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : ind k t <<< 2 ^ k < 2 ^ 2 ^ (k + 1) := by
        rw [Nat.shiftLeft_eq, hp]
        exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
      exact Nat.or_lt_two_pow (lt_of_lt_of_le ih hle) h2

theorem testBit_ind : ∀ k t s, s < 2 ^ k → t < k → (ind k t).testBit s = s.testBit t
  | 0, t, s, _, ht => absurd ht (Nat.not_lt_zero _)
  | k + 1, t, s, hs, ht => by
    unfold ind
    by_cases hlow : s < 2 ^ k
    · split
      · subst t
        rw [Nat.testBit_shiftLeft]
        simp only [ge_iff_le]
        have : ¬ 2 ^ k ≤ s := by omega
        simp only [this, decide_false, Bool.false_and]
        exact (Nat.testBit_lt_two_pow hlow).symm
      · rename_i htk
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_ind k t s hlow (by omega)]
        have : ¬ 2 ^ k ≤ s := by omega
        simp [this]
    · have hge : 2 ^ k ≤ s := by omega
      obtain ⟨r, rfl⟩ : ∃ r, s = 2 ^ k + r := ⟨s - 2 ^ k, by omega⟩
      have hr : r < 2 ^ k := by rw [pow_succ] at hs; omega
      split
      · subst t
        rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_add_eq]
        simp [testBit_full, hr, Nat.testBit_lt_two_pow hr]
      · rename_i htk
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_add_gt (by omega)]
        have h1 : (ind k t).testBit (2 ^ k + r) = false := by
          apply Nat.testBit_lt_two_pow
          calc ind k t < 2 ^ 2 ^ k := ind_lt k t
            _ ≤ 2 ^ (2 ^ k + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp [h1, testBit_ind k t r hr (by omega)]

/-- Edge `i j` of the graph coded by `p` (triangular bit positions). -/
def edge (p i j : ℕ) : Bool := i != j && p.testBit (max i j * (max i j - 1) / 2 + min i j)

/-- Adjacency in the extension by `s`: vertex `0` is new and adjacent to `s`; old vertex `i` is `i+1`;
old edges inside `s` are removed. -/
def ebit (p s x y : ℕ) : Bool :=
  if x = y then false else if x = 0 then s.testBit (y - 1) else if y = 0 then s.testBit (x - 1)
  else edge p (x - 1) (y - 1) && !(s.testBit (x - 1) && s.testBit (y - 1))

/-- The mask of `ebit p s x y` over all `s`. -/
def adjE (p k x y : ℕ) : ℕ :=
  if x = y then 0 else if x = 0 then ind k (y - 1) else if y = 0 then ind k (x - 1)
  else if edge p (x - 1) (y - 1) then full k ^^^ (ind k (x - 1) &&& ind k (y - 1)) else 0

theorem testBit_adjE (p k x y s : ℕ) (hs : s < 2 ^ k) (hx : x ≤ k) (hy : y ≤ k) :
    (adjE p k x y).testBit s = ebit p s x y := by
  unfold adjE ebit
  by_cases hxy : x = y
  · simp [hxy]
  by_cases hx0 : x = 0
  · subst hx0
    have hy1 : y - 1 < k := by omega
    simp [hxy, testBit_ind k (y - 1) s hs hy1]
  by_cases hy0 : y = 0
  · subst hy0
    have hx1 : x - 1 < k := by omega
    simp [hxy, hx0, testBit_ind k (x - 1) s hs hx1]
  have hx1 : x - 1 < k := by omega
  have hy1 : y - 1 < k := by omega
  simp only [hxy, hx0, hy0, if_false]
  cases he : edge p (x - 1) (y - 1)
  · simp
  · simp [Nat.testBit_xor, Nat.testBit_and, testBit_full, hs, testBit_ind k _ s hs hx1,
      testBit_ind k _ s hs hy1]

theorem testBit_foldr_or {α : Type*} (l : List α) (f : α → ℕ) (s : ℕ) :
    (l.foldr (fun a acc => f a ||| acc) 0).testBit s = true ↔ ∃ a ∈ l, (f a).testBit s = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_or, ih]

theorem testBit_foldr_and {α : Type*} (l : List α) (f : α → ℕ) (s m : ℕ) :
    (l.foldr (fun a acc => f a &&& acc) m).testBit s = true ↔
      (∀ a ∈ l, (f a).testBit s = true) ∧ m.testBit s = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_and, ih, and_assoc]

/-- Case 0: some old vertex `v` outside `s` with no neighbour in `s`. -/
def c0 (p k : ℕ) : ℕ :=
  (List.range k).foldr (fun v acc =>
    (full k ^^^ (ind k v ||| (List.range k).foldr (fun u a => (if edge p u v then ind k u else 0) ||| a) 0))
      ||| acc) 0

/-- Case 1: two distinct non-adjacent vertices with no common neighbour. -/
def c1pair (p k x y : ℕ) : ℕ :=
  if x < y ∧ y ≤ k then (full k ^^^ adjE p k x y) &&&
    (List.range (k + 1)).foldr (fun z a => (full k ^^^ (adjE p k x z &&& adjE p k y z)) &&& a) (full k)
  else 0

/-- Case 1 over the supplied pairs. -/
def c1 (p k : ℕ) (ps : List (ℕ × ℕ)) : ℕ := ps.foldr (fun e a => c1pair p k e.1 e.2 ||| a) 0

/-- Case 2: the candidate placement `f` (template vertex `i` to `f[i]`) avoids every extension edge on the
template edges `es`. -/
def c2one (p k : ℕ) (es : List (ℕ × ℕ)) (f : List ℕ) : ℕ :=
  es.foldr (fun e a => (full k ^^^ adjE p k (f.getD e.1 0) (f.getD e.2 0)) &&& a) (full k)

def okPlace (k n : ℕ) (f : List ℕ) : Bool := f.length == n && f.Nodup && f.all (· < k + 1)

def c2 (p k n : ℕ) (es : List (ℕ × ℕ)) (fs : List (List ℕ)) : ℕ :=
  fs.foldr (fun f a => (if okPlace k n f then c2one p k es f else 0) ||| a) 0




/-! ### Fast isomorphism check: adjacency matrices packed in one number -/

def prow (p k i : ℕ) : ℕ := (List.range k).foldr (fun j a => (if edge p i j then 2 ^ j else 0) ||| a) 0

theorem testBit_prow (p k i j : ℕ) : (prow p k i).testBit j = (decide (j < k) && edge p i j) := by
  unfold prow
  cases h : (decide (j < k) && edge p i j)
  · rw [Bool.eq_false_iff]; intro hb
    obtain ⟨j', hj', hb'⟩ := (testBit_foldr_or _ _ _).mp hb
    by_cases he : edge p i j' = true
    · simp only [he, if_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb'
      subst hb'; simp [List.mem_range.mp hj', he] at h
    · simp [he] at hb'
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (testBit_foldr_or _ _ _).mpr ⟨j, List.mem_range.mpr h.1, by simp [h.2]⟩

/-- Row `x` of the extension by `s`, as a bitmask over vertices `0..k`. -/
def erow (p k s x : ℕ) : ℕ :=
  if x = 0 then (s % 2 ^ k) <<< 1 else
    if s.testBit (x - 1) then ((prow p k (x - 1) ^^^ (prow p k (x - 1) &&& s)) <<< 1) ||| 1
    else prow p k (x - 1) <<< 1

theorem testBit_erow (p k s x y : ℕ) (hx : x ≤ k) (hy : y ≤ k) :
    (erow p k s x).testBit y = ebit p s x y := by
  unfold erow ebit
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · subst hy0; simp [Nat.testBit_shiftLeft]
    · have h1 : y - 1 < k := by omega
      simp [Nat.testBit_shiftLeft, hy0, Nat.testBit_mod_two_pow, h1, show 1 ≤ y by omega, Ne.symm hy0]
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hs : s.testBit (x - 1) <;> simp [hx0, hs, Nat.testBit_shiftLeft]
  have hy1 : y - 1 < k := by omega
  have h1y : (1 : ℕ).testBit y = false := by
    have h : (2 ^ 0 : ℕ).testBit y = decide (0 = y) := Nat.testBit_two_pow
    simpa [show (0 : ℕ) ≠ y by omega] using h
  by_cases hs : s.testBit (x - 1)
  · simp only [hx0, if_false, hs, if_true, hy0]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_and, testBit_prow, h1y]
    by_cases hxy : x = y
    · subst hxy; simp [edge, show 1 ≤ x by omega]
    · simp [hxy, show 1 ≤ y by omega, hy1, hs]
      cases edge p (x - 1) (y - 1) <;> cases s.testBit (y - 1) <;> simp
  · have hs' : s.testBit (x - 1) = false := by simpa using hs
    simp only [hx0, if_false, hs', hy0, Bool.false_eq_true]
    rw [Nat.testBit_shiftLeft, testBit_prow]
    by_cases hxy : x = y
    · subst hxy; simp [edge, show 1 ≤ x by omega]
    · simp [hxy, show 1 ≤ y by omega, hy1]

/-- Rows `F x` (low `m` bits) placed at row `h x` of an `m`-column matrix. -/
def rowsum (m : ℕ) (F h : ℕ → ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun x a => ((F x % 2 ^ m) <<< (m * h x)) ||| a) 0

theorem testBit_row_term (m : ℕ) (z r y c : ℕ) (hy : y < m) :
    ((z % 2 ^ m) <<< (m * r)).testBit (m * c + y) = (decide (r = c) && z.testBit y) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hrc : r = c
  · subst hrc; simp [Nat.testBit_mod_two_pow, hy]
  · simp only [hrc, decide_false, Bool.false_and]
    rcases Nat.lt_or_gt_of_ne hrc with h | h
    · have : m * r + m ≤ m * c := by
        have := Nat.mul_le_mul_left m (show r + 1 ≤ c by omega); rw [Nat.mul_add, Nat.mul_one] at this; exact this
      simp [Nat.testBit_mod_two_pow, show ¬ (m * c + y - m * r < m) by omega]
    · have : m * c + m ≤ m * r := by
        have := Nat.mul_le_mul_left m (show c + 1 ≤ r by omega); rw [Nat.mul_add, Nat.mul_one] at this; exact this
      simp [show ¬ (m * r ≤ m * c + y) by omega]

theorem testBit_rowsum (m : ℕ) (F h : ℕ → ℕ) (l : List ℕ) (y c : ℕ) (hy : y < m) :
    (rowsum m F h l).testBit (m * c + y) = true ↔ ∃ x ∈ l, h x = c ∧ (F x).testBit y = true := by
  unfold rowsum
  rw [testBit_foldr_or]
  simp only [testBit_row_term m _ _ _ _ hy, Bool.and_eq_true, decide_eq_true_eq]

/-- Column mask: bits `m * x + y` for `x < m`. -/
def colm (m y : ℕ) : ℕ := (List.range m).foldr (fun x a => 2 ^ (m * x + y) ||| a) 0

theorem testBit_colm (m y q : ℕ) : (colm m y).testBit q = true ↔ ∃ x < m, q = m * x + y := by
  unfold colm
  rw [testBit_foldr_or]
  simp only [List.mem_range, Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩

def mv (z a b : ℕ) : ℕ := if a ≤ b then z <<< (b - a) else z >>> (a - b)

theorem div_mod_eq {m x c x' c' : ℕ} (hc : c < m) (hc' : c' < m) (e : m * x + c = m * x' + c') :
    x = x' ∧ c = c' := by
  have hm : 0 < m := by omega
  have h1 := congrArg (· / m) e
  have h2 := congrArg (· % m) e
  simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hc', Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h1 h2
  exact ⟨h1, h2⟩

theorem testBit_mvcol (m M y g x c : ℕ) (hx : x < m) (hy : y < m) (hg : g < m) (hc : c < m) :
    (mv (M &&& colm m y) y g).testBit (m * x + c) = true ↔ c = g ∧ M.testBit (m * x + y) = true := by
  have key : ∀ q, (M &&& colm m y).testBit q = true ↔ M.testBit q = true ∧ ∃ x' < m, q = m * x' + y := by
    intro q; rw [Nat.testBit_and, Bool.and_eq_true, testBit_colm]
  unfold mv
  split
  · rename_i hle
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, key]
    constructor
    · rintro ⟨hge, hM, x', hx', e⟩
      have e2 : m * x + c = m * x' + g := by omega
      obtain ⟨rfl, rfl⟩ := div_mod_eq hc hg e2
      refine ⟨rfl, ?_⟩
      have : m * x + c - (c - y) = m * x + y := by omega
      rwa [this] at hM
    · rintro ⟨rfl, hM⟩
      have : m * x + c - (c - y) = m * x + y := by omega
      exact ⟨by omega, by rw [this]; exact hM, x, hx, by omega⟩
  · rename_i hlt
    rw [Nat.testBit_shiftRight, key]
    constructor
    · rintro ⟨hM, x', hx', e⟩
      have e2 : m * x + c = m * x' + g := by omega
      obtain ⟨rfl, rfl⟩ := div_mod_eq hc hg e2
      refine ⟨rfl, ?_⟩
      have : y - c + (m * x + c) = m * x + y := by omega
      rwa [this] at hM
    · rintro ⟨rfl, hM⟩
      have : y - c + (m * x + c) = m * x + y := by omega
      exact ⟨by rw [this]; exact hM, x, hx, by omega⟩

/-- Permute the columns, then the rows, of an `m × m` matrix by `gg`. -/
def perm2 (m : ℕ) (gg : ℕ → ℕ) (M : ℕ) : ℕ :=
  let M1 := (List.range m).foldr (fun y a => mv (M &&& colm m y) y (gg y) ||| a) 0
  rowsum m (fun x => M1 >>> (m * x)) gg (List.range m)

theorem testBit_perm2 (m : ℕ) (gg : ℕ → ℕ) (M : ℕ) (hb : ∀ x < m, gg x < m)
    (hi : ∀ x < m, ∀ y < m, gg x = gg y → x = y) (x y : ℕ) (hx : x < m) (hy : y < m) :
    (perm2 m gg M).testBit (m * gg x + gg y) = M.testBit (m * x + y) := by
  apply Bool.eq_iff_iff.mpr
  unfold perm2
  simp only
  rw [testBit_rowsum m _ _ _ _ _ (hb y hy)]
  constructor
  · rintro ⟨x', hx', e, hbit⟩
    have hx'm := List.mem_range.mp hx'
    obtain rfl := hi x' hx'm x hx e
    rw [Nat.testBit_shiftRight, testBit_foldr_or] at hbit
    obtain ⟨y', hy', hbit⟩ := hbit
    have hy'm := List.mem_range.mp hy'
    rw [testBit_mvcol m M y' (gg y') x' (gg y) hx hy'm (hb y' hy'm) (hb y hy)] at hbit
    obtain ⟨e', hM⟩ := hbit
    obtain rfl := hi y hy y' hy'm e'
    exact hM
  · intro hM
    refine ⟨x, List.mem_range.mpr hx, rfl, ?_⟩
    rw [Nat.testBit_shiftRight, testBit_foldr_or]
    exact ⟨y, List.mem_range.mpr hy, (testBit_mvcol m M y (gg y) x (gg y) hx hy (hb y hy) (hb y hy)).mpr ⟨rfl, hM⟩⟩

def emat (p k s : ℕ) : ℕ := rowsum (k + 1) (erow p k s) id (List.range (k + 1))
def bmat (b m : ℕ) : ℕ := rowsum m (prow b m) id (List.range m)
def dig (c x : ℕ) : ℕ := (c >>> (4 * x)) % 16

/-- `c` packs a permutation of `0..k` that maps the extension by `s` onto `b`. -/
def iso3 (p s b k c : ℕ) : Bool :=
  (List.range (k + 1)).foldr (fun x a => 2 ^ dig c x ||| a) 0 == 2 ^ (k + 1) - 1 &&
  perm2 (k + 1) (dig c) (emat p k s) == bmat b (k + 1)

theorem iso3_sound {p s b k c : ℕ} (hs : s < 2 ^ k) (h : iso3 p s b k c = true) :
    (∀ x < k + 1, dig c x < k + 1) ∧ (∀ x < k + 1, ∀ y < k + 1, dig c x = dig c y → x = y) ∧
    ∀ x < k + 1, ∀ y < k + 1, ebit p s x y = edge b (dig c x) (dig c y) := by
  unfold iso3 at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨hmask, hperm⟩ := h
  have hmb : ∀ q, ((List.range (k + 1)).foldr (fun x a => 2 ^ dig c x ||| a) 0).testBit q = true ↔ q < k + 1 := by
    intro q; rw [hmask, Nat.testBit_two_pow_sub_one]; simp
  have hb : ∀ x < k + 1, dig c x < k + 1 := by
    intro x hx
    apply (hmb _).mp
    rw [testBit_foldr_or]
    exact ⟨x, List.mem_range.mpr hx, by simp⟩
  have hsurj : ∀ q < k + 1, ∃ x < k + 1, dig c x = q := by
    intro q hq
    obtain ⟨x, hx, hbit⟩ := (testBit_foldr_or _ _ _).mp ((hmb q).mpr hq)
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hbit
    exact ⟨x, List.mem_range.mp hx, hbit⟩
  have hi : ∀ x < k + 1, ∀ y < k + 1, dig c x = dig c y → x = y := by
    let f : Fin (k + 1) → Fin (k + 1) := fun x => ⟨dig c x.val, hb x.val x.isLt⟩
    have fs : Function.Surjective f := by
      intro q
      obtain ⟨x, hx, e⟩ := hsurj q.val q.isLt
      exact ⟨⟨x, hx⟩, Fin.ext e⟩
    have fi := Finite.injective_iff_surjective.mpr fs
    intro x hx y hy e
    have := @fi ⟨x, hx⟩ ⟨y, hy⟩ (Fin.ext e)
    exact congrArg Fin.val this
  refine ⟨hb, hi, fun x hx y hy => ?_⟩
  have h1 := congrArg (fun M => M.testBit ((k + 1) * dig c x + dig c y)) hperm
  rw [testBit_perm2 (k + 1) (dig c) _ hb hi x y hx hy] at h1
  have e1 : (emat p k s).testBit ((k + 1) * x + y) = ebit p s x y := by
    apply Bool.eq_iff_iff.mpr
    unfold emat
    rw [testBit_rowsum _ _ _ _ _ _ hy, ← testBit_erow p k s x y (by omega) (by omega)]
    constructor
    · rintro ⟨x', hx', e, hbit⟩; simp only [id] at e; subst e; exact hbit
    · intro hbit; exact ⟨x, List.mem_range.mpr hx, rfl, hbit⟩
  have e2 : (bmat b (k + 1)).testBit ((k + 1) * dig c x + dig c y) = edge b (dig c x) (dig c y) := by
    apply Bool.eq_iff_iff.mpr
    unfold bmat
    rw [testBit_rowsum _ _ _ _ _ _ (hb y hy)]
    constructor
    · rintro ⟨x', _, e, hbit⟩
      simp only [id] at e; subst e
      rw [testBit_prow] at hbit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
      exact hbit.2
    · intro hbit
      exact ⟨dig c x, List.mem_range.mpr (hb x hx), rfl, by rw [testBit_prow]; simp [hb y hy, hbit]⟩
  rw [← e1, ← e2, h1]

/-- Case 3: listed neighbourhoods `s` with an index into the next row and a packed permutation. -/
def c3 (p k : ℕ) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) : ℕ :=
  ents.foldr (fun e a =>
    (if e.1 < 2 ^ k && e.2.1 < B.length && iso3 p e.1 (B.getD e.2.1 0) k e.2.2 then 2 ^ e.1 else 0) ||| a) 0

def allc (p k n : ℕ) (ps : List (ℕ × ℕ)) (es : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ)
    (ents : List (ℕ × ℕ × ℕ)) : ℕ :=
  c0 p k ||| c1 p k ps ||| c2 p k n es fs ||| c3 p k B ents

/-- Every neighbourhood `s` with `lo ≤ s < hi` is covered. -/
def okR (p k n : ℕ) (ps : List (ℕ × ℕ)) (es : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ)
    (ents : List (ℕ × ℕ × ℕ)) (lo hi : ℕ) : Bool :=
  (allc p k n ps es fs B ents >>> lo) % 2 ^ (hi - lo) == 2 ^ (hi - lo) - 1

theorem edge_symm (p i j : ℕ) : edge p i j = edge p j i := by
  simp [edge, max_comm, min_comm, bne_comm]

theorem ebit_symm (p s x y : ℕ) : ebit p s x y = ebit p s y x := by
  unfold ebit
  by_cases hxy : x = y
  · simp [hxy]
  have hyx : ¬ y = x := fun h => hxy h.symm
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hxy, hyx, hx, hy, edge_symm p (x - 1), Bool.and_comm] <;> omega

theorem edge_iff (p i j : ℕ) :
    edge p i j = true ↔ (i ≠ j ∧ p.testBit (max i j * (max i j - 1) / 2 + min i j) = true) := by
  simp [edge]

/-- The soundness of `ok`: every neighbourhood falls under one of the four cases of `BBHFinite.covers`. -/
theorem sound_bit {n k p : ℕ} (G : SimpleGraph (Fin n)) (es : List (ℕ × ℕ))
    (hes : ∀ i j : Fin n, G.Adj i j → (i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es)
    (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) (s : Fin (2 ^ k))
    (ps : List (ℕ × ℕ)) (hX : (allc p k n ps es fs B ents).testBit s.val = true) :
    let edge := fun (p i j : ℕ) => i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin (k+1) =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    (∃ f : Fin n ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
    ∃ b∈B, ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val := by
  intro edgeP S E
  have hs := s.isLt
  have hE : ∀ x y : Fin (k+1), E x y ↔ ebit p s.val x.val y.val = true := by
    intro x y
    simp only [E, S, edgeP]
    unfold ebit
    by_cases hxy : x.val = y.val
    · have := Fin.ext hxy
      subst this
      by_cases hx : x.val = 0 <;> simp [hx]
    by_cases hx : x.val = 0
    · have : y.val ≠ 0 := by omega
      simp [hx, hxy, this]
      intro _ h; exact this h.symm
    by_cases hy : y.val = 0
    · simp [hx, hy, hxy]
    have hne : x.val - 1 ≠ y.val - 1 := by omega
    simp only [hx, hy, hxy, if_false, Bool.and_eq_true, edge_iff, Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases a : (s.val).testBit (x.val - 1) <;> by_cases b : (s.val).testBit (y.val - 1) <;> simp_all
  have hbit := hX
  unfold allc at hbit
  simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with ((h0 | h1) | h2) | h3
  · -- case 0
    left
    obtain ⟨v, hv, hb⟩ := (testBit_foldr_or _ _ _).mp h0
    have hvk : v < k := List.mem_range.mp hv
    simp only [Nat.testBit_xor, testBit_full, hs, decide_true, Nat.testBit_or, Bool.true_xor,
      Bool.not_eq_true', Bool.or_eq_false_iff] at hb
    obtain ⟨hnv, hnu⟩ := hb
    refine ⟨⟨v, hvk⟩, ?_, ?_⟩
    · simp only [S]; rw [testBit_ind k v s.val hs hvk] at hnv; simp [hnv]
    · intro u hu he
      have : Nat.testBit ((List.range k).foldr (fun u a => (if edge p u v then ind k u else 0) ||| a) 0)
          s.val = true := by
        apply (testBit_foldr_or _ _ _).mpr
        refine ⟨u.val, List.mem_range.mpr u.isLt, ?_⟩
        have he' : edge p u.val v = true := (edge_iff p u.val v).mpr he
        simp only [he', if_true]
        rw [testBit_ind k u.val s.val hs u.isLt]; exact hu
      rw [hnu] at this; exact absurd this (by simp)
  · -- case 1
    right; left
    obtain ⟨e, _, hb⟩ := (testBit_foldr_or _ _ _).mp h1
    unfold c1pair at hb
    split at hb
    · rename_i hxy
      obtain ⟨hlt, hyk⟩ := hxy
      rw [Nat.testBit_and, Bool.and_eq_true] at hb
      obtain ⟨hn, hz⟩ := hb
      have hz' := (testBit_foldr_and _ _ _ _).mp hz
      refine ⟨⟨e.1, by omega⟩, ⟨e.2, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega, ?_, ?_⟩
      · rw [hE]
        simp only [Nat.testBit_xor, testBit_full, hs, decide_true, Bool.true_xor, Bool.not_eq_true'] at hn
        rw [testBit_adjE p k _ _ s.val hs (by omega) hyk] at hn
        simp [hn]
      · intro z ⟨hz1, hz2⟩
        have := hz'.1 z.val (List.mem_range.mpr z.isLt)
        simp only [Nat.testBit_xor, testBit_full, hs, decide_true, Bool.true_xor, Bool.not_eq_true',
          Nat.testBit_and] at this
        rw [testBit_adjE p k _ z s.val hs (by omega) (by omega),
          testBit_adjE p k _ z s.val hs hyk (by omega)] at this
        rw [hE] at hz1 hz2
        simp [hz1, hz2] at this
    · simp at hb
  · -- case 2
    right; right; left
    obtain ⟨f, hf, hb⟩ := (testBit_foldr_or _ _ _).mp h2
    by_cases hok : okPlace k n f
    · simp only [hok, if_true] at hb
      simp only [okPlace, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hlen, hnd⟩, hall⟩ := hok
      have hget : ∀ i : Fin n, f.getD i.val 0 < k + 1 := by
        intro i
        have hi : i.val < f.length := by omega
        rw [List.getD_eq_getElem _ _ hi]
        exact hall _ (List.getElem_mem hi)
      let F : Fin n → Fin (k+1) := fun i => ⟨f.getD i.val 0, hget i⟩
      have hinj : Function.Injective F := by
        intro i j hij
        simp only [F, Fin.mk.injEq] at hij
        have hi : i.val < f.length := by omega
        have hj : j.val < f.length := by omega
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
      refine ⟨⟨F, hinj⟩, fun x y hxy => ?_⟩
      have hb' := (testBit_foldr_and _ _ _ _).mp hb
      have hgetAll : ∀ i : ℕ, f.getD i 0 < k + 1 := by
        intro i
        by_cases hi : i < f.length
        · rw [List.getD_eq_getElem _ _ hi]; exact hall _ (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ (by omega)]; omega
      have key : ∀ e ∈ es, ebit p s.val (f.getD e.1 0) (f.getD e.2 0) = false := by
        intro e he
        have := hb'.1 e he
        simp only [Nat.testBit_xor, testBit_full, hs, decide_true, Bool.true_xor, Bool.not_eq_true'] at this
        rwa [testBit_adjE p k _ _ s.val hs (by have := hgetAll e.1; omega) (by have := hgetAll e.2; omega)] at this
      intro hEx
      rw [hE] at hEx
      change ebit p s.val (f.getD x.val 0) (f.getD y.val 0) = true at hEx
      rcases hes x y hxy with he | he
      · have := key _ he; simp only at this; rw [this] at hEx; exact absurd hEx (by simp)
      · have := key _ he; simp only at this; rw [ebit_symm, this] at hEx; exact absurd hEx (by simp)
    · simp [hok] at hb
  · -- case 3
    right; right; right
    obtain ⟨e, he, hb⟩ := (testBit_foldr_or _ _ _).mp h3
    split at hb
    · rename_i hc
      simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hlt, hbi⟩, hiso⟩ := hc
      rw [hb] at hiso hlt
      obtain ⟨hgb, hgi, hrel⟩ := iso3_sound hlt hiso
      let g : Fin (k+1) → Fin (k+1) := fun i => ⟨dig e.2.2 i.val, hgb i.val i.isLt⟩
      have hinj : Function.Injective g := by
        intro i j hij
        simp only [g, Fin.mk.injEq] at hij
        exact Fin.ext (hgi i.val i.isLt j.val j.isLt hij)
      refine ⟨B.getD e.2.1 0, by rw [List.getD_eq_getElem _ _ hbi]; exact List.getElem_mem hbi,
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), fun x y => ?_⟩
      rw [hE, hrel x.val x.isLt y.val y.isLt]
      exact edge_iff _ _ _
    · simp at hb

theorem soundR {n k p : ℕ} (G : SimpleGraph (Fin n)) (es : List (ℕ × ℕ))
    (hes : ∀ i j : Fin n, G.Adj i j → (i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es)
    (ps : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) (lo hi : ℕ)
    (h : okR p k n ps es fs B ents lo hi = true) (s : Fin (2 ^ k)) (h1 : lo ≤ s.val) (h2 : s.val < hi) :
    let edge := fun (p i j : ℕ) => i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin (k+1) =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    (∃ f : Fin n ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
    ∃ b∈B, ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val := by
  apply sound_bit G es hes fs B ents s ps
  have h3 := congrArg (fun m => m.testBit (s.val - lo)) (beq_iff_eq.mp h)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show s.val - lo < hi - lo by omega, decide_true, Bool.true_and] at h3
  rwa [show lo + (s.val - lo) = s.val by omega] at h3

end E1182BP

/-! ### Swapping two index bits of a mask over neighbourhoods -/

namespace E1182BP

theorem add_two_pow_of_testBit_false {x a : ℕ} (h : x.testBit a = false) : x + 2 ^ a = x ||| 2 ^ a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.add_comm]
  rcases Nat.lt_trichotomy j a with hj | rfl | hj
  · rw [Nat.testBit_two_pow_add_gt hj]; simp [Nat.ne_of_gt hj]
  · rw [Nat.testBit_two_pow_add_eq, h]; simp
  · obtain ⟨m, rfl⟩ : ∃ m, j = a + 1 + m := ⟨j - a - 1, by omega⟩
    have hne : a ≠ a + 1 + m := by omega
    simp only [hne, decide_false, Bool.or_false]
    rw [show a + 1 + m = (m + 1) + a by omega, Nat.testBit_add (2 ^ a + x) (m + 1) a,
      Nat.testBit_add x (m + 1) a]
    have hdiv : (2 ^ a + x) / 2 ^ a = 1 + x / 2 ^ a := by
      rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos a), Nat.add_comm]
    rw [hdiv, Nat.testBit_add_one, Nat.testBit_add_one]
    have hev : (x / 2 ^ a) % 2 = 0 := by
      have := Nat.testBit_div_two_pow (x := x) (n := a) 0
      rw [Nat.zero_add, h] at this
      simpa [Nat.testBit_zero] using this
    congr 1
    omega

theorem xor_add_two_pow {t a : ℕ} (h : t.testBit a = true) : (t ^^^ 2 ^ a) + 2 ^ a = t := by
  have h0 : (t ^^^ 2 ^ a).testBit a = false := by simp [Nat.testBit_xor, h]
  rw [add_two_pow_of_testBit_false h0]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : a = j
  · subst hj; simp [h]
  · simp [hj]

/-- Swap bits `a` and `b` of `s`. -/
def swapBits (a b s : ℕ) : ℕ := if s.testBit a = s.testBit b then s else s ^^^ (2 ^ a ||| 2 ^ b)

def tsw (a b i : ℕ) : ℕ := if i = a then b else if i = b then a else i

theorem testBit_swapBits (a b s i : ℕ) : (swapBits a b s).testBit i = s.testBit (tsw a b i) := by
  unfold swapBits tsw
  split
  · rename_i heq
    by_cases hia : i = a
    · subst hia; simp [heq]
    · by_cases hib : i = b
      · subst hib; simp [hia, heq]
      · simp [hia, hib]
  · rename_i hne
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases hia : i = a
    · subst hia
      by_cases hab : i = b
      · subst hab; exact absurd rfl hne
      · simp only [decide_true, Bool.true_or, Bool.xor_true, if_true]
        cases h1 : s.testBit i <;> cases h2 : s.testBit b <;> simp_all
    · by_cases hib : i = b
      · subst hib
        simp only [hia, if_false, if_true, decide_true, Bool.or_true, Bool.xor_true, Ne.symm hia, decide_false]
        cases h1 : s.testBit i <;> cases h2 : s.testBit a <;> simp_all
      · simp [hia, hib, Ne.symm hia, Ne.symm hib]

theorem swapBits_lt {a b k s : ℕ} (ha : a < k) (hb : b < k) (hs : s < 2 ^ k) : swapBits a b s < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_swapBits]
  unfold tsw
  have : i ≠ a := by omega
  have : i ≠ b := by omega
  simp only [*, if_false]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hi))

theorem swapBits_invol (a b s : ℕ) : swapBits a b (swapBits a b s) = s := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_swapBits, testBit_swapBits]
  unfold tsw
  split_ifs <;> simp_all

/-- Shifting up by `2^b - 2^a` swaps bits `a` and `b` of an index with bit `a` set and bit `b` clear. -/
theorem up_eq_swap {a b t : ℕ} (hab : a < b) (ha : t.testBit a = true) (hb : t.testBit b = false) :
    t + (2 ^ b - 2 ^ a) = swapBits a b t := by
  have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have e1 := xor_add_two_pow ha
  have hub : (t ^^^ 2 ^ a).testBit b = false := by simp [Nat.testBit_xor, hb, Nat.ne_of_lt hab]
  have e2 := add_two_pow_of_testBit_false hub
  have : swapBits a b t = (t ^^^ 2 ^ a) ||| 2 ^ b := by
    unfold swapBits; rw [ha, hb]; simp only [Bool.true_eq_false, if_false]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hib : b = i
    · subst hib; simp [hb, Nat.ne_of_lt hab]
    · simp [hib]
  rw [this, ← e2]; omega

theorem swapBits_bits {a b t : ℕ} (hab : a < b) (ha : t.testBit a = true) (hb : t.testBit b = false) :
    (swapBits a b t).testBit a = false ∧ (swapBits a b t).testBit b = true := by
  rw [testBit_swapBits, testBit_swapBits]; unfold tsw
  simp [Nat.ne_of_gt hab, ha, hb]

theorem down_eq_swap {a b s : ℕ} (hab : a < b) (ha : s.testBit a = false) (hb : s.testBit b = true) :
    2 ^ b - 2 ^ a ≤ s ∧ s - (2 ^ b - 2 ^ a) = swapBits a b s := by
  have h1 : (swapBits a b s).testBit a = true ∧ (swapBits a b s).testBit b = false := by
    rw [testBit_swapBits, testBit_swapBits]; unfold tsw
    simp [Nat.ne_of_gt hab, ha, hb]
  have e := up_eq_swap hab h1.1 h1.2
  rw [swapBits_invol] at e
  omega

/-- Swap index bits `a < b` of a mask over the neighbourhoods `s < 2^k`. -/
def swapIdx (k a b M : ℕ) : ℕ :=
  let P := ind k a &&& (full k ^^^ ind k b)
  let Q := ind k b &&& (full k ^^^ ind k a)
  (M &&& (full k ^^^ (P ||| Q))) ||| ((M &&& P) <<< (2 ^ b - 2 ^ a)) ||| ((M &&& Q) >>> (2 ^ b - 2 ^ a))

theorem swap_core {k a b M P Q s : ℕ} (hab : a < b) (hbk : b < k) (hs : s < 2 ^ k)
    (hP : ∀ t, P.testBit t = true ↔ t < 2 ^ k ∧ t.testBit a = true ∧ t.testBit b = false)
    (hQ : ∀ t, Q.testBit t = true ↔ t < 2 ^ k ∧ t.testBit b = true ∧ t.testBit a = false) :
    ((M &&& (full k ^^^ (P ||| Q))) ||| ((M &&& P) <<< (2 ^ b - 2 ^ a)) |||
      ((M &&& Q) >>> (2 ^ b - 2 ^ a))).testBit s = M.testBit (swapBits a b s) := by
  have hak : a < k := by omega
  have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_full, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and]
  simp only [hs, decide_true, Bool.true_xor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.or_eq_false_iff]
  -- the three parts
  have noP : ∀ t, P.testBit t = true → t + (2 ^ b - 2 ^ a) = swapBits a b t ∧
      (swapBits a b t).testBit a = false ∧ (swapBits a b t).testBit b = true := by
    intro t ht
    obtain ⟨_, h1, h2⟩ := (hP t).mp ht
    exact ⟨up_eq_swap hab h1 h2, swapBits_bits hab h1 h2⟩
  have noQ : ∀ t, Q.testBit t = true → 2 ^ b - 2 ^ a ≤ t ∧ t - (2 ^ b - 2 ^ a) = swapBits a b t ∧
      (swapBits a b t).testBit a = true ∧ (swapBits a b t).testBit b = false := by
    intro t ht
    obtain ⟨_, h1, h2⟩ := (hQ t).mp ht
    obtain ⟨hle, e⟩ := down_eq_swap hab h2 h1
    refine ⟨hle, e, ?_⟩
    rw [testBit_swapBits, testBit_swapBits]; unfold tsw
    simp [Nat.ne_of_gt hab, h1, h2]
  cases ha' : s.testBit a <;> cases hb' : s.testBit b
  · have hPs : P.testBit s = false := by
      cases h : P.testBit s; rfl; exact absurd ((hP s).mp h).2.1 (by simp [ha'])
    have hQs : Q.testBit s = false := by
      cases h : Q.testBit s; rfl; exact absurd ((hQ s).mp h).2.1 (by simp [hb'])
    have hsw : swapBits a b s = s := by simp [swapBits, ha', hb']
    rw [hsw]
    constructor
    · rintro ((⟨hM, _⟩ | ⟨hle, _, hp⟩) | ⟨_, hq⟩)
      · exact hM
      · obtain ⟨e, _, h2⟩ := noP _ hp
        rw [← e, show s - (2 ^ b - 2 ^ a) + (2 ^ b - 2 ^ a) = s by omega] at h2
        rw [h2] at hb'; simp at hb'
      · obtain ⟨_, e, h1, _⟩ := noQ _ hq
        rw [← e, show 2 ^ b - 2 ^ a + s - (2 ^ b - 2 ^ a) = s by omega] at h1
        rw [h1] at ha'; simp at ha'
    · intro hM; exact Or.inl (Or.inl ⟨hM, hPs, hQs⟩)
  · -- a clear, b set: from the left-shifted part
    have hQs : Q.testBit s = true := (hQ s).mpr ⟨hs, hb', ha'⟩
    obtain ⟨hle, e⟩ := down_eq_swap hab ha' hb'
    have hbits : (swapBits a b s).testBit a = true ∧ (swapBits a b s).testBit b = false := by
      rw [testBit_swapBits, testBit_swapBits]; unfold tsw; simp [Nat.ne_of_gt hab, ha', hb']
    have hPt : P.testBit (swapBits a b s) = true :=
      (hP _).mpr ⟨swapBits_lt hak hbk hs, hbits.1, hbits.2⟩
    constructor
    · rintro ((⟨_, _, hq⟩ | ⟨_, hM, _⟩) | ⟨_, hq⟩)
      · rw [hQs] at hq; simp at hq
      · rwa [e] at hM
      · obtain ⟨_, e2, h1, _⟩ := noQ _ hq
        rw [← e2, show 2 ^ b - 2 ^ a + s - (2 ^ b - 2 ^ a) = s by omega] at h1
        rw [h1] at ha'; simp at ha'
    · intro hM; exact Or.inl (Or.inr ⟨hle, by rw [e]; exact hM, by rw [e]; exact hPt⟩)
  · -- a set, b clear: from the right-shifted part
    have hPs : P.testBit s = true := (hP s).mpr ⟨hs, ha', hb'⟩
    have e := up_eq_swap hab ha' hb'
    have hbits := swapBits_bits hab ha' hb'
    have hQt : Q.testBit (swapBits a b s) = true :=
      (hQ _).mpr ⟨swapBits_lt hak hbk hs, hbits.2, hbits.1⟩
    constructor
    · rintro ((⟨_, hp, _⟩ | ⟨hle, _, hp⟩) | ⟨hM, _⟩)
      · rw [hPs] at hp; simp at hp
      · obtain ⟨e2, _, h2⟩ := noP _ hp
        rw [← e2, show s - (2 ^ b - 2 ^ a) + (2 ^ b - 2 ^ a) = s by omega] at h2
        rw [h2] at hb'; simp at hb'
      · rwa [Nat.add_comm, e] at hM
    · intro hM; exact Or.inr ⟨by rw [Nat.add_comm, e]; exact hM, by rw [Nat.add_comm, e]; exact hQt⟩
  · have hPs : P.testBit s = false := by
      cases h : P.testBit s; rfl; exact absurd ((hP s).mp h).2.2 (by simp [hb'])
    have hQs : Q.testBit s = false := by
      cases h : Q.testBit s; rfl; exact absurd ((hQ s).mp h).2.2 (by simp [ha'])
    have hsw : swapBits a b s = s := by simp [swapBits, ha', hb']
    rw [hsw]
    constructor
    · rintro ((⟨hM, _⟩ | ⟨hle, _, hp⟩) | ⟨_, hq⟩)
      · exact hM
      · obtain ⟨e, h1, _⟩ := noP _ hp
        rw [← e, show s - (2 ^ b - 2 ^ a) + (2 ^ b - 2 ^ a) = s by omega] at h1
        rw [h1] at ha'; simp at ha'
      · obtain ⟨_, e, _, h2⟩ := noQ _ hq
        rw [← e, show 2 ^ b - 2 ^ a + s - (2 ^ b - 2 ^ a) = s by omega] at h2
        rw [h2] at hb'; simp at hb'
    · intro hM; exact Or.inl (Or.inl ⟨hM, hPs, hQs⟩)

theorem testBit_swapIdx {k a b M s : ℕ} (hab : a < b) (hbk : b < k) (hs : s < 2 ^ k) :
    (swapIdx k a b M).testBit s = M.testBit (swapBits a b s) := by
  have hak : a < k := by omega
  unfold swapIdx
  apply swap_core hab hbk hs
  · intro t
    by_cases ht : t < 2 ^ k
    · simp [Nat.testBit_and, Nat.testBit_xor, testBit_full, ht, testBit_ind k _ t ht hak,
        testBit_ind k _ t ht hbk]
    · simp only [Nat.testBit_and, Nat.testBit_xor, testBit_full, ht, decide_false, Bool.false_xor,
        Bool.and_eq_true, Bool.not_eq_true', false_and, iff_false, not_and]
      intro h; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (ind_lt k a)
        (Nat.pow_le_pow_right (by norm_num) (show 2 ^ k ≤ t by omega))); rw [this] at h; simp at h
  · intro t
    by_cases ht : t < 2 ^ k
    · simp [Nat.testBit_and, Nat.testBit_xor, testBit_full, ht, testBit_ind k _ t ht hak,
        testBit_ind k _ t ht hbk]
    · simp only [Nat.testBit_and, Nat.testBit_xor, testBit_full, ht, decide_false, Bool.false_xor,
        Bool.and_eq_true, Bool.not_eq_true', false_and, iff_false, not_and]
      intro h; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (ind_lt k b)
        (Nat.pow_le_pow_right (by norm_num) (show 2 ^ k ≤ t by omega))); rw [this] at h; simp at h

end E1182BP

/-! ### Closure under automorphisms of the parent -/

namespace E1182BP

def applyTs (k : ℕ) (ts : List (ℕ × ℕ)) (M : ℕ) : ℕ := ts.foldl (fun M t => swapIdx k t.1 t.2 M) M
def chainS (ts : List (ℕ × ℕ)) (s : ℕ) : ℕ := ts.foldr (fun t s => swapBits t.1 t.2 s) s
def vmap (ts : List (ℕ × ℕ)) (i : ℕ) : ℕ := ts.foldl (fun i t => tsw t.1 t.2 i) i
def validTs (k : ℕ) (ts : List (ℕ × ℕ)) : Bool := ts.all (fun t => t.1 < t.2 && t.2 < k)

theorem chainS_lt {k : ℕ} : ∀ (ts : List (ℕ × ℕ)), validTs k ts = true → ∀ s < 2 ^ k, chainS ts s < 2 ^ k
  | [], _, s, hs => hs
  | t :: ts, hv, s, hs => by
    simp only [validTs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact swapBits_lt (by omega) hv.1.2 (chainS_lt ts hv.2 s hs)

theorem testBit_applyTs {k : ℕ} : ∀ (ts : List (ℕ × ℕ)) (M : ℕ), validTs k ts = true → ∀ s < 2 ^ k,
    (applyTs k ts M).testBit s = M.testBit (chainS ts s)
  | [], M, _, s, _ => rfl
  | t :: ts, M, hv, s, hs => by
    have hv' := hv
    simp only [validTs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [applyTs, List.foldl_cons] at *
    rw [show List.foldl (fun M t => swapIdx k t.1 t.2 M) (swapIdx k t.1 t.2 M) ts =
      applyTs k ts (swapIdx k t.1 t.2 M) from rfl]
    rw [testBit_applyTs ts _ hv.2 s hs, testBit_swapIdx hv.1.1 hv.1.2 (chainS_lt ts hv.2 s hs)]
    rfl

theorem testBit_chainS : ∀ (ts : List (ℕ × ℕ)) (s i : ℕ), (chainS ts s).testBit i = s.testBit (vmap ts i)
  | [], s, i => rfl
  | t :: ts, s, i => by
    simp only [chainS, List.foldr_cons]
    rw [testBit_swapBits]
    exact testBit_chainS ts s (tsw t.1 t.2 i)

theorem vmap_lt {k : ℕ} : ∀ (ts : List (ℕ × ℕ)), validTs k ts = true → ∀ i < k, vmap ts i < k
  | [], _, i, hi => hi
  | t :: ts, hv, i, hi => by
    simp only [validTs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [vmap, List.foldl_cons]
    apply vmap_lt ts hv.2
    unfold tsw; split_ifs <;> omega

theorem tsw_inj (a b : ℕ) {i j : ℕ} (h : tsw a b i = tsw a b j) : i = j := by
  unfold tsw at h; split_ifs at h <;> omega

theorem vmap_inj : ∀ (ts : List (ℕ × ℕ)) {i j : ℕ}, vmap ts i = vmap ts j → i = j
  | [], _, _, h => h
  | t :: ts, i, j, h => tsw_inj t.1 t.2 (vmap_inj ts h)

/-- `ts` (a list of transpositions) induces an automorphism of the graph `p` on `k` vertices. -/
def isAut (p k : ℕ) (ts : List (ℕ × ℕ)) : Bool :=
  validTs k ts && (List.range k).all (fun i => (List.range k).all (fun j =>
    edge p i j == edge p (vmap ts i) (vmap ts j)))

/-- The vertex map of the extension induced by `ts`: `0 ↦ 0`, `i + 1 ↦ vmap ts i + 1`. -/
def evmap (ts : List (ℕ × ℕ)) (x : ℕ) : ℕ := if x = 0 then 0 else vmap ts (x - 1) + 1

theorem ebit_chain {p k : ℕ} {ts : List (ℕ × ℕ)} (ha : isAut p k ts = true) (s x y : ℕ)
    (hx : x ≤ k) (hy : y ≤ k) : ebit p (chainS ts s) x y = ebit p s (evmap ts x) (evmap ts y) := by
  simp only [isAut, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at ha
  obtain ⟨hv, he⟩ := ha
  unfold ebit evmap
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y ≠ 0 := fun h => hxy h.symm
    simp [hy0, testBit_chainS, Nat.succ_ne_zero]
    intro _ h; exact hy0 h.symm
  by_cases hy0 : y = 0
  · subst hy0; simp [hx0, testBit_chainS]
  have hne : vmap ts (x - 1) + 1 ≠ vmap ts (y - 1) + 1 := by
    intro h; have := vmap_inj ts (by omega : vmap ts (x - 1) = vmap ts (y - 1)); omega
  simp only [hxy, hx0, hy0, if_false, hne, Nat.add_one_ne_zero, Nat.add_sub_cancel, testBit_chainS]
  rw [he (x - 1) (by omega) (y - 1) (by omega)]

end E1182BP

namespace E1182BP
open SimpleGraph

/-- The extension by `s` as a relation on `Fin (k+1)`. -/
def Ep (p k s : ℕ) (x y : Fin (k+1)) : Prop := ebit p s x.val y.val = true

/-- An extension is good if it falls under case 1, 2 or 3; this is invariant under isomorphism. -/
def Good (n k : ℕ) (G : SimpleGraph (Fin n)) (B : List ℕ) (E : Fin (k+1) → Fin (k+1) → Prop) : Prop :=
  (∃ x y, x ≠ y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
  (∃ f : Fin n ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
  ∃ b ∈ B, ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val = true

theorem good_iso {n k : ℕ} {G : SimpleGraph (Fin n)} {B : List ℕ} {E E' : Fin (k+1) → Fin (k+1) → Prop}
    (φ : Fin (k+1) ≃ Fin (k+1)) (h : ∀ x y, E' x y ↔ E (φ x) (φ y)) (g : Good n k G B E') :
    Good n k G B E := by
  rcases g with ⟨x, y, hxy, hn, hz⟩ | ⟨f, hf⟩ | ⟨b, hb, f, hf⟩
  · refine Or.inl ⟨φ x, φ y, φ.injective.ne hxy, by rwa [← h], fun z ⟨h1, h2⟩ => hz (φ.symm z) ?_⟩
    rw [h, h]; simpa using And.intro h1 h2
  · refine Or.inr (Or.inl ⟨f.trans φ.toEmbedding, fun x y hxy => ?_⟩)
    have := hf x y hxy; rw [h] at this; simpa using this
  · refine Or.inr (Or.inr ⟨b, hb, φ.symm.trans f, fun x y => ?_⟩)
    have := h (φ.symm x) (φ.symm y); simp only [Equiv.apply_symm_apply] at this
    rw [← this, hf]; rfl

/-- The covering relation used by `BBHFinite.covers`, unfolded. -/
theorem E_iff (p k : ℕ) (s : ℕ) (x y : Fin (k+1)) :
    (if x.val=0 then y.val≠0 ∧ s.testBit (y.val-1) = true else if y.val=0 then s.testBit (x.val-1) = true
      else ((x.val-1 ≠ y.val-1 ∧ p.testBit (max (x.val-1) (y.val-1) * (max (x.val-1) (y.val-1)-1)/2 +
        min (x.val-1) (y.val-1)) = true) ∧ ¬(s.testBit (x.val-1) = true ∧ s.testBit (y.val-1) = true)))
    ↔ ebit p s x.val y.val = true := by
  unfold ebit
  by_cases hxy : x.val = y.val
  · have := Fin.ext hxy
    subst this
    by_cases hx : x.val = 0 <;> simp [hx]
  by_cases hx : x.val = 0
  · have : y.val ≠ 0 := by omega
    simp [hx, hxy, this]
    intro _ h; exact this h.symm
  by_cases hy : y.val = 0
  · simp [hx, hy, hxy]
  have hne : x.val - 1 ≠ y.val - 1 := by omega
  simp only [hx, hy, hxy, if_false, Bool.and_eq_true, edge_iff, Bool.not_eq_true', Bool.and_eq_false_iff]
  by_cases a : s.testBit (x.val - 1) <;> by_cases b : s.testBit (y.val - 1) <;> simp_all

def mask123 (p k n : ℕ) (ps es : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) :
    ℕ := c1 p k ps ||| c2 p k n es fs ||| c3 p k B ents

theorem goodBit {n k p : ℕ} (G : SimpleGraph (Fin n)) (es : List (ℕ × ℕ))
    (hes : ∀ i j : Fin n, G.Adj i j → (i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es)
    (ps : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) (s : Fin (2 ^ k))
    (hX : (mask123 p k n ps es fs B ents).testBit s.val = true) : Good n k G B (Ep p k s.val) := by
  have hA : (allc p k n ps es fs B ents).testBit s.val = true := by
    unfold mask123 at hX; unfold allc
    simp only [Nat.testBit_or, Bool.or_eq_true] at hX ⊢
    rcases hX with (h | h) | h <;> simp [h]
  have d := sound_bit G es hes fs B ents s ps hA
  simp only at d
  rcases d with ⟨v, hv, hu⟩ | ⟨x, y, hxy, hn, hz⟩ | ⟨f, hf⟩ | ⟨b, hb, f, hf⟩
  · -- case 0 is case 1 with the pair (0, v+1)
    refine Or.inl ⟨0, ⟨v.val + 1, by omega⟩, fun h => by simp [Fin.ext_iff] at h, ?_, ?_⟩
    · simp only [Ep, ebit]; simp [hv]
    · intro z ⟨h1, h2⟩
      simp only [Ep, ebit] at h1 h2
      by_cases hz0 : z.val = 0
      · simp [hz0] at h1
      have hzs : s.val.testBit (z.val - 1) = true := by
        have h1' : ¬ (0:ℕ) = z.val ∧ s.val.testBit (z.val - 1) = true := by simpa [hz0] using h1
        exact h1'.2
      have hvz : v.val + 1 ≠ z.val := by
        intro e; rw [← e] at hzs; simp at hzs; exact hv hzs
      simp only [hvz, if_false, Nat.add_one_ne_zero, hz0, Nat.add_sub_cancel, Bool.and_eq_true,
        Bool.not_eq_true'] at h2
      have := hu ⟨z.val - 1, by omega⟩ hzs
      rw [← edge_iff, edge_symm] at this
      exact this h2.1
  · refine Or.inl ⟨x, y, hxy, fun h => hn ((E_iff p k s.val x y).mpr h), fun z ⟨h1, h2⟩ =>
      hz z ⟨(E_iff p k s.val x z).mpr h1, (E_iff p k s.val y z).mpr h2⟩⟩
  · exact Or.inr (Or.inl ⟨f, fun x y h e => hf x y h ((E_iff p k s.val _ _).mpr e)⟩)
  · refine Or.inr (Or.inr ⟨b, hb, f, fun x y => ?_⟩)
    simp only [Ep]
    rw [← E_iff p k s.val x y, hf x y, edge_iff]

def closeR (k : ℕ) (gens : List (List (ℕ × ℕ))) : ℕ → ℕ → ℕ
  | 0, M => M
  | r + 1, M => closeR k gens r (M ||| gens.foldr (fun ts a => applyTs k ts M ||| a) 0)

theorem evmap_bound {k : ℕ} {ts : List (ℕ × ℕ)} (hv : validTs k ts = true) (x : Fin (k+1)) :
    evmap ts x.val < k + 1 := by
  unfold evmap
  split
  · omega
  · have := vmap_lt ts hv (x.val - 1) (by omega); omega

theorem close_good {n k p : ℕ} (G : SimpleGraph (Fin n)) (B : List ℕ) (gens : List (List (ℕ × ℕ)))
    (hg : ∀ ts ∈ gens, isAut p k ts = true) :
    ∀ (r M : ℕ), (∀ s < 2 ^ k, M.testBit s = true → Good n k G B (Ep p k s)) →
      ∀ s < 2 ^ k, (closeR k gens r M).testBit s = true → Good n k G B (Ep p k s)
  | 0, M, hM => hM
  | r + 1, M, hM => by
    apply close_good G B gens hg r
    intro s hs hbit
    rw [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h | h
    · exact hM s hs h
    obtain ⟨ts, hts, hb⟩ := (testBit_foldr_or _ _ _).mp h
    have ha := hg ts hts
    have hv : validTs k ts = true := by simp only [isAut, Bool.and_eq_true] at ha; exact ha.1
    rw [testBit_applyTs ts M hv s hs] at hb
    have g := hM _ (chainS_lt ts hv s hs) hb
    let φf : Fin (k+1) → Fin (k+1) := fun x => ⟨evmap ts x.val, evmap_bound hv x⟩
    have hinj : Function.Injective φf := by
      intro x y e
      simp only [φf, Fin.mk.injEq, evmap] at e
      apply Fin.ext
      split_ifs at e <;> first | omega |
        (have := vmap_inj ts (by omega : vmap ts (x.val - 1) = vmap ts (y.val - 1)); omega)
    refine good_iso (Equiv.ofBijective φf (Finite.injective_iff_bijective.mp hinj)) (fun x y => ?_) g
    simp only [Ep, Equiv.ofBijective_apply, φf]
    rw [ebit_chain ha s x.val y.val (by omega) (by omega)]

/-- The covered neighbourhoods, closed under the given automorphisms, are all of them. -/
def okC (p k n : ℕ) (ps es : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ))
    (gens : List (List (ℕ × ℕ))) (R : ℕ) : Bool :=
  gens.all (isAut p k) && (closeR k gens R (mask123 p k n ps es fs B ents) &&& full k == full k)

theorem soundC {n k p : ℕ} (G : SimpleGraph (Fin n)) (es : List (ℕ × ℕ))
    (hes : ∀ i j : Fin n, G.Adj i j → (i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es)
    (ps : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ))
    (gens : List (List (ℕ × ℕ))) (R : ℕ)
    (h : okC p k n ps es fs B ents gens R = true) (s : Fin (2 ^ k)) :
    let edge := fun (p i j : ℕ) => i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin (k+1) =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    (∃ f : Fin n ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
    ∃ b∈B, ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val := by
  intro edgeP S E
  simp only [okC, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hg, hc⟩ := h
  have hs := s.isLt
  have hbit : (closeR k gens R (mask123 p k n ps es fs B ents)).testBit s.val = true := by
    have := congrArg (fun m => m.testBit s.val) hc
    simp only [Nat.testBit_and, testBit_full, hs, decide_true, Bool.and_true] at this
    exact this
  have g := close_good G B gens hg R _ (fun t ht hb => goodBit G es hes ps fs B ents ⟨t, ht⟩ hb) s.val hs hbit
  have hE : ∀ x y, E x y ↔ Ep p k s.val x y := fun x y => E_iff p k s.val x y
  rcases g with ⟨x, y, hxy, hn, hz⟩ | ⟨f, hf⟩ | ⟨b, hb, f, hf⟩
  · exact Or.inr (Or.inl ⟨x, y, hxy, fun e => hn ((hE x y).mp e),
      fun z ⟨h1, h2⟩ => hz z ⟨(hE x z).mp h1, (hE y z).mp h2⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f, fun x y hxy e => hf x y hxy ((hE _ _).mp e)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨b, hb, f, fun x y => by rw [hE, hf x y, edge_iff]⟩))

end E1182BP

namespace E1182BP

/-- Placement or permutation packed with four bits per vertex. -/
def dec (m c : ℕ) : List ℕ := (List.range m).map (fun i => (c >>> (4 * i)) % 16)

def unpackF (n cnt N : ℕ) : List (List ℕ) :=
  (List.range cnt).map (fun t => dec n ((N >>> (4 * n * t)) % 2 ^ (4 * n)))

def unpackP (cnt N : ℕ) : List (ℕ × ℕ) :=
  (List.range cnt).map (fun t => ((N >>> (8 * t)) % 16, (N >>> (8 * t + 4)) % 16))

def unpackR (k cnt N : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range cnt).map (fun t =>
    let w := k + 6 + 4 * (k + 1)
    let e := (N >>> (w * t)) % 2 ^ w
    (e % 2 ^ k, (e >>> k) % 64, e >>> (k + 6)))

end E1182BP


namespace E1182BP
open SimpleGraph

theorem step_level {n k : ℕ} (G : SimpleGraph (Fin n)) (A B : List ℕ)
    (hstep : ∀ p ∈ A, ∀ s : Fin (2 ^ k),
      let edge := fun (p i j : ℕ) => i ≠ j ∧ p.testBit (max i j * (max i j - 1) / 2 + min i j) = true
      let S := fun i : ℕ => s.val.testBit i = true
      let E := fun i j : Fin (k + 1) =>
        if i.val = 0 then j.val ≠ 0 ∧ S (j.val - 1) else if j.val = 0 then S (i.val - 1)
        else edge p (i.val - 1) (j.val - 1) ∧ ¬ (S (i.val - 1) ∧ S (j.val - 1))
      (∃ v : Fin k, ¬ S v.val ∧ ∀ u : Fin k, S u.val → ¬ edge p u.val v.val) ∨
      (∃ x y, x ≠ y ∧ ¬ E x y ∧ ∀ z, ¬ (E x z ∧ E y z)) ∨
      (∃ f : Fin n ↪ Fin (k + 1), ∀ x y, G.Adj x y → ¬ E (f x) (f y)) ∨
      ∃ b ∈ B, ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ x y, E x y ↔ edge b (f x).val (f y).val)
    (hA : ∀ H : SimpleGraph (Fin k), Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) H → ¬ G ⊑ Hᶜ →
      ∃ b ∈ A, ∃ e : Fin k ≃ Fin k, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin (k + 1)), Maximal (fun D : SimpleGraph (Fin (k + 1)) => D.CliqueFree 3) H → ¬ G ⊑ Hᶜ →
      ∃ b ∈ B, ∃ e : Fin (k + 1) ≃ Fin (k + 1), ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  classical
  let edge (p i j : ℕ) := i ≠ j ∧ p.testBit (max i j * (max i j - 1) / 2 + min i j) = true
  intro H hm avoid
  obtain ⟨P, S, hP, noP, dom, mem, old⟩ := BBHFinite.saturated_parent G H hm avoid
  obtain ⟨p, hp, e, code⟩ := hA P hP noP
  obtain ⟨w, hw, enc⟩ := BBHFinite.mask_of_set (S.map e.toEmbedding)
  have mask (i : Fin k) : w.testBit (e i).val = true ↔ i ∈ S :=
    (enc (e i)).trans (Finset.mem_map' ..)
  let R (i j : Fin (k + 1)) :=
    if i.val = 0 then j.val ≠ 0 ∧ w.testBit (j.val - 1) = true else
      if j.val = 0 then w.testBit (i.val - 1) = true else
      edge p (i.val - 1) (j.val - 1) ∧ ¬ (w.testBit (i.val - 1) = true ∧ w.testBit (j.val - 1) = true)
  let f := (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)
  have f0 : f 0 = 0 := (finSuccEquiv k).injective (by simp [f])
  have fs (i : Fin k) : f i.succ = (e i).succ :=
    (finSuccEquiv k).injective (by simp [f])
  have lift (x y : Fin (k + 1)) : H.Adj x y ↔ R (f x) (f y) := by
    revert y
    refine Fin.cases ?_ (fun i => ?_) x
    · intro y
      refine Fin.cases ?_ (fun j => ?_) y
      · simp [f0, R]
      · simpa [f0, fs, R, mask] using (mem j).symm
    · intro y
      refine Fin.cases ?_ (fun j => ?_) y
      · rw [H.adj_comm]
        simpa [f0, fs, R, mask] using (mem i).symm
      · simpa only [fs, R, edge, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
          mask, ← code] using old i j
  have back (x y : Fin (k + 1)) : H.Adj (f.symm x) (f.symm y) ↔ R x y := by
    simpa using lift (f.symm x) (f.symm y)
  rcases hstep p hp ⟨w, hw⟩ with ⟨v, none, unhit⟩ | ⟨x, y, ne, miss, empty⟩ | ⟨g, hit⟩ | ⟨b, hb, g, hg⟩
  · have nv : e.symm v ∉ S := fun hv => none (by simpa using (mask _).mpr hv)
    obtain ⟨i, hi, iv⟩ := dom (e.symm v) nv
    exact (unhit (e i) ((mask i).mpr hi) (by simpa using (code _ _).mp iv)).elim
  · change ∀ z, ¬ (R x z ∧ R y z) at empty
    obtain ⟨z, xz, yz⟩ := BBHFinite.saturation_witness hm (f.symm.injective.ne ne)
      (fun a => miss ((back x y).mp a))
    exact (empty (f z) ⟨by simpa using (lift _ z).mp xz, by simpa using (lift _ z).mp yz⟩).elim
  · let h := g.trans f.symm.toEmbedding
    let hom : G →g Hᶜ :=
      { toFun := h
        map_rel' := fun {i j} a => ⟨h.injective.ne a.ne,
          fun adj => hit i j a ((back (g i) (g j)).mp adj)⟩ }
    exact (avoid ⟨hom.toCopy h.injective⟩).elim
  · exact ⟨b, hb, f.trans g, fun x y => (lift x y).trans (hg (f x) (f y))⟩

end E1182BP

namespace E1182BP
open SimpleGraph

private def tplEdges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 7), (4, 7), (5, 6)]

private def row_0 : List ℕ := [0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_0_0 : okC 0 0 8 (unpackP 0 0x0) tplEdges
    (unpackF 8 0 0x0) [0] (unpackR 0 1 0x0)
    [] 0 = true := by
  decide +kernel

private def row_1 : List ℕ := [0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_1_0 : okC 0 1 8 (unpackP 1 0x10) tplEdges
    (unpackF 8 0 0x0) [1] (unpackR 1 1 0x801)
    [] 0 = true := by
  decide +kernel

private def row_2 : List ℕ := [1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_2_0 : okC 1 2 8 (unpackP 1 0x10) tplEdges
    (unpackF 8 0 0x0) [5] (unpackR 2 2 0x2010321001)
    [(unpackP 1 0x10)] 1 = true := by
  decide +kernel

private def row_3 : List ℕ := [5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_3_0 : okC 5 3 8 (unpackP 2 0x3110) tplEdges
    (unpackF 8 0 0x0) [38, 45] (unpackR 3 3 0x188101cc8401a642002)
    [(unpackP 1 0x20)] 1 = true := by
  decide +kernel

private def row_4 : List ℕ := [38, 45]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_4_0 : okC 38 4 8 (unpackP 2 0x2110) tplEdges
    (unpackF 8 0 0x0) [568, 627, 675] (unpackR 4 3 0x10840c0f4321006d0c84004)
    [(unpackP 1 0x10), (unpackP 1 0x31)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_4_1 : okC 45 4 8 (unpackP 2 0x3110) tplEdges
    (unpackF 8 0 0x0) [568, 627, 675] (unpackR 4 3 0x10840c0f432010550c84023)
    [(unpackP 1 0x31), (unpackP 1 0x20), (unpackP 2 0x3210)] 2 = true := by
  decide +kernel

private def row_5 : List ℕ := [568, 627, 675]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_5_0 : okC 568 5 8 (unpackP 2 0x2110) tplEdges
    (unpackF 8 0 0x0) [17344, 18315, 19219, 20254] (unpackR 5 3 0xa6420807d50c8401baa1908008)
    [(unpackP 1 0x21), (unpackP 1 0x42), (unpackP 2 0x4120)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_5_1 : okC 627 5 8 (unpackP 4 0x41103220) tplEdges
    (unpackF 8 0 0x0) [17344, 18315, 19219, 20254] (unpackR 5 5 0x29908201f5432100eca864020a4914c0423aa1908043)
    [(unpackP 1 0x21), (unpackP 1 0x42), (unpackP 1 0x30)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_5_2 : okC 675 5 8 (unpackP 2 0x1041) tplEdges
    (unpackF 8 0 0x0) [17344, 18315, 19219, 20254] (unpackR 5 2 0x14c84100f8120a9846)
    [(unpackP 2 0x4321), (unpackP 2 0x4210)] 4 = true := by
  decide +kernel

private def row_6 : List ℕ := [17344, 18315, 19219, 20254]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_6_0 : okC 17344 6 8 (unpackP 2 0x2110) tplEdges
    (unpackF 8 0 0x0) [1080320, 1112139, 1142931, 1142923, 1175774, 1237333] (unpackR 6 3 0x643210503f654321006f6543210010)
    [(unpackP 1 0x53), (unpackP 4 0x10503120), (unpackP 2 0x3150)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_6_1 : okC 18315 6 8 (unpackP 4 0x51103220) tplEdges
    (unpackF 8 0 0x0) [1080320, 1112139, 1142931, 1142923, 1175774, 1237333] (unpackR 6 6 0x643210503f654321012e6543201051256430108f65432100c76543210083)
    [(unpackP 1 0x21), (unpackP 1 0x32), (unpackP 1 0x53), (unpackP 2 0x5231), (unpackP 1 0x40)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_6_2 : okC 19219 6 8 (unpackP 4 0x10514041) tplEdges
    (unpackF 8 0 0x0) [1080320, 1112139, 1142931, 1142923, 1175774, 1237333] (unpackR 6 4 0x643210503f6543210169654210309261405320c6)
    [(unpackP 1 0x53), (unpackP 2 0x4120)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_6_3 : okC 20254 6 8 (unpackP 2 0x2110) tplEdges
    (unpackF 8 0 0x0) [1080320, 1112139, 1142931, 1142923, 1175774, 1237333] (unpackR 6 5 0x643210503f654310211310326450cf65432011472605413145)
    [(unpackP 1 0x32), (unpackP 1 0x53), (unpackP 1 0x10), (unpackP 1 0x41), (unpackP 3 0x543120)] 5 = true := by
  decide +kernel

private def row_7 : List ℕ := [1080320, 1112139, 1142931, 1142923, 1175774, 1237333]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_7_0 : okC 1080320 7 8 (unpackP 2 0x2110) tplEdges
    (unpackF 8 0 0x0) [136282112, 138347595, 140380307, 140380299, 142478558, 146543957, 144445662, 146543836, 150740472, 156771685] (unpackR 7 3 0x3aa1908301fdd950c8401beeca86420020)
    [(unpackP 1 0x10), (unpackP 1 0x32), (unpackP 3 0x624130), (unpackP 3 0x324160)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_7_1 : okC 1112139 7 8 (unpackP 4 0x61103220) tplEdges
    (unpackF 8 0 0x0) [136282112, 138347595, 140380307, 140380299, 142478558, 146543957, 144445662, 146543836, 150740472, 156771685] (unpackR 7 7 0x3aa1908301fdd950c8404bceca864020a12675430108f9b13aa00863dd950c84030eeca86420103)
    [(unpackP 1 0x43), (unpackP 1 0x64), (unpackP 2 0x4261), (unpackP 1 0x50)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_7_2 : okC 1142931 7 8 (unpackP 4 0x10614041) tplEdges
    (unpackF 8 0 0x0) [136282112, 138347595, 140380307, 140380299, 142478558, 146543957, 144445662, 146543836, 150740472, 156771685] (unpackR 7 4 0x7543210603fbb2a19080b65d950840c244e2a80c64186)
    [(unpackP 1 0x43), (unpackP 1 0x64), (unpackP 2 0x5120)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_7_3 : okC 1142923 7 8 (unpackP 5 0x1061533051) tplEdges
    (unpackF 8 0 0x0) [136282112, 138347595, 140380307, 140380299, 142478558, 146543957, 144445662, 146543836, 150740472, 156771685] (unpackR 7 4 0x7543210603fbb2a19080f70d89d4050342eca8642030e)
    [(unpackP 1 0x32), (unpackP 1 0x64), (unpackP 3 0x634210)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_7_4 : okC 1175774 7 8 (unpackP 4 0x21104330) tplEdges
    (unpackF 8 0 0x0) [136282112, 138347595, 140380307, 140380299, 142478558, 146543957, 144445662, 146543836, 150740472, 156771685] (unpackR 7 9 0xea86420c07f7654321022e3b2a1881088c05d50c9833e24ea806c29d46375102187bb2a18108e35d950c80450ee4a820c6285)
    [(unpackP 1 0x32), (unpackP 1 0x43), (unpackP 1 0x64), (unpackP 2 0x6342), (unpackP 1 0x10), (unpackP 1 0x51)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_7_5 : okC 1237333 7 8 (unpackP 4 0x40106141) tplEdges
    (unpackF 8 0 0x0) [136282112, 138347595, 140380307, 140380299, 142478558, 146543957, 144445662, 146543836, 150740472, 156771685] (unpackR 7 5 0xea86420c07f76532104152a31b89028c89d950c840932e4a2c80638d)
    [(unpackP 1 0x64), (unpackP 1 0x20), (unpackP 3 0x625140)] 2 = true := by
  decide +kernel

private def row_8 : List ℕ := [136282112, 138347595, 140380307, 140380299, 142478558, 146543957, 144445662, 146543836, 150740472, 156771685]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_8_0 : okC 136282112 8 8 (unpackP 2 0x2110) tplEdges
    (unpackF 8 2 0x8765432186543210) [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361] (unpackR 8 1 0x21d950c8400bf)
    [(unpackP 1 0x10), (unpackP 6 0x211070524130), (unpackP 3 0x425170)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_8_1 : okC 138347595 8 8 (unpackP 4 0x71103220) tplEdges
    (unpackF 8 1 0x87654321) [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361] (unpackR 8 7 0x21d950c8404be87654320101049e1950c0413f372865401087e1d950c84030f876543210081e1d950c840103)
    [(unpackP 1 0x21), (unpackP 1 0x32), (unpackP 1 0x43), (unpackP 1 0x54), (unpackP 1 0x75), (unpackP 3 0x435271), (unpackP 1 0x60)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_8_2 : okC 140380307 8 8 (unpackP 4 0x10714041) tplEdges
    (unpackF 8 1 0x87654321) [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361] (unpackR 8 3 0x21d950c8405b9876542103050a059501cc8206)
    [(unpackP 1 0x54), (unpackP 1 0x75), (unpackP 2 0x7453), (unpackP 2 0x6120)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_8_3 : okC 140380299 8 8 (unpackP 7 0x10713032505153) tplEdges
    (unpackF 8 1 0x87654321) [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361] (unpackR 8 5 0x21d950c8408bc8765432101ec61d94c84102428765431020d061d950c84060e)
    [(unpackP 1 0x32), (unpackP 1 0x54), (unpackP 1 0x75)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_8_4 : okC 142478558 8 8 (unpackP 4 0x21104330) tplEdges
    (unpackF 8 1 0x87654321) [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361] (unpackR 8 10 0x87654321026f21d950c40844301865432708fc4a19500dc53d473865102187d1ce19404881d8765432011c3e1d950c08480d876543201141e0995041cc505)
    [(unpackP 1 0x54), (unpackP 1 0x75), (unpackP 2 0x5372), (unpackP 1 0x10), (unpackP 1 0x61)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_8_5 : okC 146543957 8 8 (unpackP 7 0x10715052404154) tplEdges
    (unpackF 8 1 0x87654321) [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361] (unpackR 8 7 0x21d950c840cb88765432102eca1d94c84105458765421031d094e189d004a39876543210286609945d00c80d)
    [(unpackP 1 0x54), (unpackP 1 0x75), (unpackP 1 0x20)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_8_6 : okC 144445662 8 8 (unpackP 4 0x10716061) tplEdges
    (unpackF 8 1 0x87654321) [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361] (unpackR 8 4 0x8764510232aa61d950c840da3876432105191104c81e19471c)
    [(unpackP 1 0x10), (unpackP 1 0x43), (unpackP 1 0x75), (unpackP 3 0x624130)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_8_7 : okC 146543836 8 8 (unpackP 6 0x106440202162) tplEdges
    (unpackF 8 1 0x87654321) [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361] (unpackR 8 5 0x1e00c50994cb8473861205210e1d950c840e2983621750434721d95040c8a0d)
    [(unpackP 1 0x43), (unpackP 1 0x75), (unpackP 1 0x60), (unpackP 3 0x745321)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_8_8 : okC 150740472 8 8 (unpackP 2 0x2110) tplEdges
    (unpackF 8 1 0x87654321) [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361] (unpackR 8 7 0x21d950840c9471043286570cfc8410e195c71f231860547346e1d950c408b0f876540312302ce041d9490b09)
    [(unpackP 1 0x75), (unpackP 1 0x10), (unpackP 1 0x21), (unpackP 2 0x6120), (unpackP 4 0x76524130)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_8_9 : okC 156771685 8 8 (unpackP 2 0x1041) tplEdges
    (unpackF 8 1 0x87654321) [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361] (unpackR 8 3 0x9584e101ce66504178326286a0d89d4410e19)
    [(unpackP 3 0x736251), (unpackP 3 0x742130), (unpackP 4 0x75634210)] 3 = true := by
  decide +kernel

private def row_9 : List ℕ := [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_0 : okC 34892448843 9 8 (unpackP 4 0x81103220) tplEdges
    (unpackF 8 3 0x951764320937654229765430) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 1 0x4c3b2a1908017e)
    [(unpackP 1 0x54), (unpackP 1 0x65), (unpackP 1 0x86), (unpackP 6 0x322181635241), (unpackP 3 0x536281), (unpackP 1 0x70)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_1 : okC 35156723859 9 8 (unpackP 4 0x10814041) tplEdges
    (unpackF 8 2 0x8765432139176540) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 1 0x4c3b2a19080379)
    [(unpackP 1 0x86), (unpackP 4 0x43836453), (unpackP 2 0x6483), (unpackP 2 0x7120)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_2 : okC 35156723851 9 8 (unpackP 7 0x10813032505153) tplEdges
    (unpackF 8 3 0x876543211439765094310765) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 2 0x261d950c8403be4c3b2a19080571)
    [(unpackP 1 0x32), (unpackP 1 0x65), (unpackP 1 0x86), (unpackP 2 0x8564)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_3 : okC 35156723787 9 8 (unpackP 5 0x1081633061) tplEdges
    (unpackF 8 2 0x8765432151043976) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 1 0x4c3b2a1908097c)
    [(unpackP 1 0x32), (unpackP 1 0x43), (unpackP 1 0x65), (unpackP 1 0x86), (unpackP 4 0x84635210)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_4 : okC 35425193182 9 8 (unpackP 4 0x21104330) tplEdges
    (unpackF 8 1 0x92176543) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 9 0x4c3b2a19080b7c98765431020106252eca807009f520e5d9404831ecc3b2a1810881d9876543201081f30eca86042183661d950c804103c93b2a08418205)
    [(unpackP 1 0x32), (unpackP 1 0x43), (unpackP 1 0x54), (unpackP 1 0x65), (unpackP 1 0x86), (unpackP 3 0x546382), (unpackP 1 0x10), (unpackP 1 0x71)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_5 : okC 35953743189 9 8 (unpackP 7 0x10815052404154) tplEdges
    (unpackF 8 1 0x87654321) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 8 0x987654321026f130eca8642045ca61d94c8410142cc3b2a10818482539762840118f330eca8642038e661d950c84060cc93b28c201860d)
    [(unpackP 1 0x54), (unpackP 1 0x65), (unpackP 1 0x86), (unpackP 2 0x8564), (unpackP 1 0x20)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_6 : okC 35685273822 9 8 (unpackP 4 0x10816061) tplEdges
    (unpackF 8 2 0x8765432125410976) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 2 0x261d914408c6b4cc3b2a19081563)
    [(unpackP 1 0x43), (unpackP 1 0x65), (unpackP 1 0x86), (unpackP 3 0x724130)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_7 : okC 35953742997 9 8 (unpackP 7 0x10816062404164) tplEdges
    (unpackF 8 2 0x8765432193176540) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 6 0x261d950c840dbc4c3b2a190819629876432105090a90cb2e024639e661d950c840b1ccc3b2a1900941d)
    [(unpackP 1 0x43), (unpackP 1 0x65), (unpackP 1 0x86), (unpackP 1 0x20)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_8 : okC 35953743068 9 8 (unpackP 10 0x40301031202160644362) tplEdges
    (unpackF 8 1 0x87654321) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 10 0x261d950c840fbc4c3b2a19009b6298764321050d0b30eca84206220da25d14c804e34b44baa1900966398765432103852d0a92e0264388e4dd8861410a0e4c3b2a08190c0d)
    [(unpackP 1 0x43), (unpackP 1 0x65), (unpackP 1 0x86), (unpackP 1 0x70)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_9 : okC 36490681848 9 8 (unpackP 4 0x21105440) tplEdges
    (unpackF 8 1 0x39721654) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 12 0x987654321042f130eca842062a1c4a5d9410e023d91cbb28824107923197605482876b092ec204678e661d950c408c0fcc3b2a01891a1b98765410323c3330eca86204403e61d9500c48905c9bb2908421009)
    [(unpackP 1 0x65), (unpackP 1 0x86), (unpackP 2 0x6483), (unpackP 1 0x10), (unpackP 1 0x21), (unpackP 1 0x72)] 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_10 : okC 37279311205 9 8 (unpackP 9 0x402042301070624171) tplEdges
    (unpackF 8 1 0x87654321) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 14 0x261d950c8415b249b93200ac1d59987654321052a324e026b0c88d2661d950c8413a2cc38290a1b22a69875432106191530ec86420a721a619d48d00522ccc3b2a1908244952413068972c6530eca8642088998150624c9c70d49bb1428821c19)
    [(unpackP 1 0x86), (unpackP 3 0x527140)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_11 : okC 37547781414 9 8 (unpackP 4 0x10815051) tplEdges
    (unpackF 8 1 0x87654321) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 6 0x261d90c8414845cc3b299082188423976105482ce730eca8640298ce61d950c085518c9bb1428821e1b)
    [(unpackP 1 0x65), (unpackP 1 0x86), (unpackP 1 0x10), (unpackP 1 0x31), (unpackP 4 0x83726150)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_12 : okC 37547781476 9 8 (unpackP 6 0x216010306331) tplEdges
    (unpackF 8 1 0x87654321) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 7 0x10a20526e8c7d9261d90c8414945b44baa18092a65689754301244c64608b30e2c989661d950c805411c9bb14280a1a1a)
    [(unpackP 1 0x65), (unpackP 1 0x86), (unpackP 1 0x31), (unpackP 1 0x70), (unpackP 3 0x734210)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_13 : okC 37010839987 9 8 (unpackP 6 0x801081505175) tplEdges
    (unpackF 8 1 0x87654321) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 7 0x130eca86420b5c16125c8c058a432c24b90983168361520897434ce2f12ac42608914d490c625c18d1cc9388432a1a213)
    [(unpackP 1 0x21), (unpackP 1 0x54), (unpackP 1 0x86), (unpackP 1 0x30), (unpackP 4 0x85643210)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_9_14 : okC 37279275361 9 8 (unpackP 5 0x9550811061) tplEdges
    (unpackF 8 1 0x87654321) [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] (unpackR 9 5 0x24c10309aba97098765432105dc090ad24602e721458210a54dd11c49398c2a03241a)
    [(unpackP 3 0x865410), (unpackP 3 0x653120)] 4 = true := by
  decide +kernel

private def row_10 : List ℕ := [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812]
private def row_11 : List ℕ := [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_0 : okC 17865996602590 10 8 (unpackP 4 0x21104330) tplEdges
    (unpackF 8 3 0xa61875430a4876533a876540) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 1 0x6a54321098786fc)
    [(unpackP 1 0x65), (unpackP 1 0x97), (unpackP 6 0x433292746352), (unpackP 1 0x10), (unpackP 1 0x81)] 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_1 : okC 18002366076245 10 8 (unpackP 7 0x10915052404154) tplEdges
    (unpackF 8 4 0x2a487650271a86544a0857624a287650) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 2 0x6a5432180797af86754320a19882f2)
    [(unpackP 1 0x76), (unpackP 1 0x97), (unpackP 2 0x7594), (unpackP 1 0x20)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_2 : okC 18002366076053 10 8 (unpackP 7 0x10916062404164) tplEdges
    (unpackF 8 4 0x83176540251a8764054a2876a5420876) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 2 0x5a43210867966f85a4321089766ae2)
    [(unpackP 1 0x43), (unpackP 1 0x65), (unpackP 1 0x76), (unpackP 1 0x97), (unpackP 2 0x9675), (unpackP 1 0x20)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_3 : okC 18002366076124 10 8 (unpackP 10 0x40301031202160644362) tplEdges
    (unpackF 8 5 0xa2154876264a0875250a6874a54208764a285760) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 3 0x4a32165709876f85a43210869766e25a4321096875069)
    [(unpackP 1 0x43), (unpackP 1 0x65), (unpackP 1 0x76), (unpackP 1 0x97), (unpackP 2 0x9675), (unpackP 1 0x80)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_4 : okC 18002366074076 10 8 (unpackP 6 0x102021744072) tplEdges
    (unpackF 8 4 0x8765432162054a87254a08764a265870) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 4 0x7a65432109872f81a54032876950d95a4231087963c595a4132087965049)
    [(unpackP 1 0x43), (unpackP 1 0x54), (unpackP 1 0x76), (unpackP 1 0x97), (unpackP 1 0x80), (unpackP 4 0x95746321)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_5 : okC 18139809291768 10 8 (unpackP 4 0x21105440) tplEdges
    (unpackF 8 1 0xa2187654) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 11 0x5a4321098768af86a54321987085071a65432980780f96a54321980774797a65432981070395a432108769681f5a432109876641b4a32165987074196754320a981800f6a543219870780b6a5432198708009)
    [(unpackP 1 0x43), (unpackP 1 0x54), (unpackP 1 0x65), (unpackP 1 0x76), (unpackP 1 0x97), (unpackP 3 0x657493), (unpackP 1 0x10), (unpackP 1 0x21), (unpackP 1 0x82), (unpackP 2 0x8120)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_6 : okC 18343826629989 10 8 (unpackP 9 0x402042301062704171) tplEdges
    (unpackF 8 4 0x654a3871510a6873531a6870560a1873) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 7 0x4a32518690742e4695412a38071ad14a32015697856c94a32109586732c5493206a1857552609325471a6848c949327685a105426)
    [(unpackP 1 0x76), (unpackP 1 0x97), (unpackP 3 0x528140)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_7 : okC 18343826597221 10 8 (unpackP 8 0x4093103041606381) tplEdges
    (unpackF 8 3 0x592a876351076a8353176a80) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 6 0x483650a27192ae4271304a59683964095324a178648990a13269578448981a0543928760c66594326a18705019)
    [(unpackP 1 0x65), (unpackP 1 0x97), (unpackP 5 0x9675834210)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_8 : okC 18412548238630 10 8 (unpackP 7 0x10916063505165) tplEdges
    (unpackF 8 1 0x321a8765) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 9 0xa69870413256ef0a29870615437ee4675430a1982810b5a43218976069045943218670a30f1483650a297128714a32109587630334a3251867904031473210a6985741b)
    [(unpackP 1 0x65), (unpackP 1 0x76), (unpackP 1 0x97), (unpackP 2 0x9675), (unpackP 1 0x10), (unpackP 1 0x31)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_9 : okC 18412548238692 10 8 (unpackP 6 0x211060306331) tplEdges
    (unpackF 8 1 0x87654321) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 9 0xa69870413526ee46a543180792790b5a43218670940e57943268501a54e3685430a291728655a4103926780c63493251867a03025695412a38701823584326a1970641a)
    [(unpackP 1 0x65), (unpackP 1 0x76), (unpackP 1 0x97), (unpackP 2 0x9675), (unpackP 1 0x31), (unpackP 1 0x80), (unpackP 3 0x834210)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_10 : okC 18275105020339 10 8 (unpackP 10 0x90201091925051707275) tplEdges
    (unpackF 8 4 0x1326587a06532a8703265a8736520a87) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 5 0x685430a21975af04a32018657932d24a32107986562c6392045a618748534a3210976855413)
    [(unpackP 1 0x21), (unpackP 1 0x54), (unpackP 1 0x76), (unpackP 1 0x97), (unpackP 1 0x30)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_11 : okC 18343826593125 10 8 (unpackP 9 0x907020109250857281) tplEdges
    (unpackF 8 5 0x8765432173165a80362a870516530a8713065a87) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 11 0x8a74651320922f03926541870a52b95a4310786290eb12a14307896539465a4210879633d065904326871a48b92a01439587604b82a4130968754c991a03548297644722a1530967843846392054a68714819)
    [(unpackP 1 0x54), (unpackP 1 0x97), (unpackP 4 0x95742130)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_12 : okC 18412548231462 10 8 (unpackP 4 0x10915051) tplEdges
    (unpackF 8 2 0x487216504a821657) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 3 0x5a431089762690b5a43107962844714a321079658603b)
    [(unpackP 1 0x54), (unpackP 1 0x76), (unpackP 1 0x97), (unpackP 1 0x10), (unpackP 1 0x31), (unpackP 4 0x93827160)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_13 : okC 18412548232548 10 8 (unpackP 10 0x10307021203150757352) tplEdges
    (unpackF 8 2 0x87654321742a8650) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 14 0x7a6532140985ef07965104a38262c45a431086792650b2a43657109828f26a32108754948d33a54019782634d13a54107968244c55a30218749638c38a74651329020724a30126957804535a43109786234515a4310786920c43685430a2971583a4a321086795301b)
    [(unpackP 1 0x54), (unpackP 1 0x76), (unpackP 1 0x97), (unpackP 1 0x31), (unpackP 1 0x80)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_14 : okC 18343826594145 10 8 (unpackP 11 0x9150766061808510524181) tplEdges
    (unpackF 8 3 0x8765432116530a8753176a80) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 8 0x736450a291817903a26785140902f05a41306297836a14a30126978506857a65049183215605a41308796251065a4231879603d053a2061948754829)
    [(unpackP 1 0x97), (unpackP 3 0x653120)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_15 : okC 18412548234720 10 8 (unpackP 10 0x50401041757030315473) tplEdges
    (unpackF 8 1 0x3a621875) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 14 0x4a3265109876ef07a6532149805ec44a326570981750b7a65431098271076a32875190400d13a10548276944c74a87651390220c55a41306298734533a267851940005168504317a9228474a3265719802845473298a165060384a325190876401b483256a07913019)
    [(unpackP 1 0x54), (unpackP 1 0x76), (unpackP 1 0x97), (unpackP 1 0x10), (unpackP 1 0x81)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_16 : okC 18687434670016 10 8 (unpackP 2 0x2110) tplEdges
    (unpackF 8 1 0x79465321) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 8 0x5a432198760890f8976105432a683f7965108432a60377a6532981045c33a29870654317c1fa69870543216c17a49871326506c136a5432987107c11)
    [(unpackP 1 0x32), (unpackP 1 0x83), (unpackP 4 0x10803120), (unpackP 2 0x3180), (unpackP 5 0x9873625140)] 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_17 : okC 19026747697678 10 8 (unpackP 11 0x4373405053109180816184) tplEdges
    (unpackF 8 2 0x87654321695a8102) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 8 0x938a256701436c8584612a9703268a59461a038722e834937685a10255141a0539287640d137a642958031145238267a19540483429156a374803831)
    [(unpackP 1 0x97), (unpackP 3 0x845310)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_18 : okC 19026716207717 10 8 (unpackP 8 0x20526170a210a191) tplEdges
    (unpackF 8 2 0x87654321863a4701) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 7 0x3715690a2840a613a12059768426497a4629530181646194a382075610cc36809a175424cb02805791a46304650715893a6424834)
    [(unpackP 3 0x847350), (unpackP 4 0x96752130)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_19 : okC 19095469238829 10 8 (unpackP 8 0x2040911074605271) tplEdges
    (unpackF 8 2 0x876543215a831607) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 13 0x9381270564a354d3520147a89601454a31095867231155a410629783350d5a2348769101ce13a21079584624b22a10364895708b158720964a3104926352104a897206559461a038272c4d584612a379024496150784a293283556412a397803432)
    [(unpackP 1 0x97), (unpackP 1 0x20), (unpackP 5 0x6543928170)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_20 : okC 19095469237797 10 8 (unpackP 6 0x511080822041) tplEdges
    (unpackF 8 1 0x87654321) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 7 0x7a6423591081691a8910743562028a69512a38074191537516a0984208b2a9314857062109157438a192600c3446309a178520432)
    [(unpackP 1 0x97), (unpackP 3 0x638251), (unpackP 3 0x845320)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_21 : okC 19095469271596 10 8 (unpackP 6 0x313020731021) tplEdges
    (unpackF 8 1 0x87654321) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 12 0x1708359624a3eb33609427851a3a93382a15970462d4c4a35186907241155926147803a04b35736148902a08a33a120597648249348921573a600883736a85291404464938a2567041344c47321a68095283535261a740980033)
    [(unpackP 1 0x97), (unpackP 1 0x40), (unpackP 3 0x638251), (unpackP 4 0x94836270)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_22 : okC 18958025930516 10 8 (unpackP 2 0x1021) tplEdges
    (unpackF 8 1 0x87654321) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 5 0x8639075142a4ca7320a9865714587263521a8790420335846197032a24273826159a4702c25)
    [(unpackP 1 0x97), (unpackP 1 0x41), (unpackP 4 0x96754321), (unpackP 4 0x84635210)] 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_10_23 : okC 18975474231812 10 8 (unpackP 2 0x1021) tplEdges
    (unpackF 8 1 0x87654321) [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] (unpackR 10 2 0x5420981736a1035530742a9186140d)
    [(unpackP 3 0x869352), (unpackP 3 0x764231), (unpackP 3 0x953241), (unpackP 3 0x658210)] 6 = true := by
  decide +kernel

private def tplG : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (36169948434793600 : ℕ).testBit (i.val*8+j.val) = false

private theorem tplG_hes : ∀ i j : Fin 8, tplG.Adj i j →
    (i.val, j.val) ∈ tplEdges ∨ (j.val, i.val) ∈ tplEdges := by
  have key : ∀ i j : Fin 8,
      (i ≠ j ∧ ((i < j ∧ (36169948434793600 : ℕ).testBit (i.val * 8 + j.val) = false) ∨
        (j < i ∧ (36169948434793600 : ℕ).testBit (j.val * 8 + i.val) = false))) →
      (i.val, j.val) ∈ tplEdges ∨ (j.val, i.val) ∈ tplEdges := by decide
  intro i j h
  exact key i j (by simpa [tplG, SimpleGraph.fromRel_adj] using h)

private theorem step_0
    (hA : ∀ H : SimpleGraph (Fin 0), Maximal (fun D : SimpleGraph (Fin 0) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_0, ∃ e : Fin 0 ≃ Fin 0, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 1), Maximal (fun D : SimpleGraph (Fin 1) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_1, ∃ e : Fin 1 ≃ Fin 1, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_0 row_1 ?_ hA
  intro p hp s
  change p ∈ [0] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_0_0 s

private theorem step_1
    (hA : ∀ H : SimpleGraph (Fin 1), Maximal (fun D : SimpleGraph (Fin 1) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_1, ∃ e : Fin 1 ≃ Fin 1, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 2), Maximal (fun D : SimpleGraph (Fin 2) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_2, ∃ e : Fin 2 ≃ Fin 2, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_1 row_2 ?_ hA
  intro p hp s
  change p ∈ [0] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_1_0 s

private theorem step_2
    (hA : ∀ H : SimpleGraph (Fin 2), Maximal (fun D : SimpleGraph (Fin 2) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_2, ∃ e : Fin 2 ≃ Fin 2, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 3), Maximal (fun D : SimpleGraph (Fin 3) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_3, ∃ e : Fin 3 ≃ Fin 3, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_2 row_3 ?_ hA
  intro p hp s
  change p ∈ [1] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_2_0 s

private theorem step_3
    (hA : ∀ H : SimpleGraph (Fin 3), Maximal (fun D : SimpleGraph (Fin 3) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_3, ∃ e : Fin 3 ≃ Fin 3, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 4), Maximal (fun D : SimpleGraph (Fin 4) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_4, ∃ e : Fin 4 ≃ Fin 4, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_3 row_4 ?_ hA
  intro p hp s
  change p ∈ [5] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_3_0 s

private theorem step_4
    (hA : ∀ H : SimpleGraph (Fin 4), Maximal (fun D : SimpleGraph (Fin 4) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_4, ∃ e : Fin 4 ≃ Fin 4, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 5), Maximal (fun D : SimpleGraph (Fin 5) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_5, ∃ e : Fin 5 ≃ Fin 5, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_4 row_5 ?_ hA
  intro p hp s
  change p ∈ [38, 45] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_4_0 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_4_1 s

private theorem step_5
    (hA : ∀ H : SimpleGraph (Fin 5), Maximal (fun D : SimpleGraph (Fin 5) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_5, ∃ e : Fin 5 ≃ Fin 5, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 6), Maximal (fun D : SimpleGraph (Fin 6) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_6, ∃ e : Fin 6 ≃ Fin 6, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_5 row_6 ?_ hA
  intro p hp s
  change p ∈ [568, 627, 675] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_5_0 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_5_1 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_5_2 s

private theorem step_6
    (hA : ∀ H : SimpleGraph (Fin 6), Maximal (fun D : SimpleGraph (Fin 6) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_6, ∃ e : Fin 6 ≃ Fin 6, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 7), Maximal (fun D : SimpleGraph (Fin 7) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_7, ∃ e : Fin 7 ≃ Fin 7, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_6 row_7 ?_ hA
  intro p hp s
  change p ∈ [17344, 18315, 19219, 20254] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_6_0 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_6_1 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_6_2 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_6_3 s

private theorem step_7
    (hA : ∀ H : SimpleGraph (Fin 7), Maximal (fun D : SimpleGraph (Fin 7) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_7, ∃ e : Fin 7 ≃ Fin 7, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 8), Maximal (fun D : SimpleGraph (Fin 8) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_8, ∃ e : Fin 8 ≃ Fin 8, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_7 row_8 ?_ hA
  intro p hp s
  change p ∈ [1080320, 1112139, 1142931, 1142923, 1175774, 1237333] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_7_0 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_7_1 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_7_2 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_7_3 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_7_4 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_7_5 s

private theorem step_8
    (hA : ∀ H : SimpleGraph (Fin 8), Maximal (fun D : SimpleGraph (Fin 8) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_8, ∃ e : Fin 8 ≃ Fin 8, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 9), Maximal (fun D : SimpleGraph (Fin 9) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_9, ∃ e : Fin 9 ≃ Fin 9, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_8 row_9 ?_ hA
  intro p hp s
  change p ∈ [136282112, 138347595, 140380307, 140380299, 142478558, 146543957, 144445662, 146543836, 150740472, 156771685] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_8_0 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_8_1 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_8_2 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_8_3 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_8_4 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_8_5 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_8_6 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_8_7 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_8_8 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_8_9 s

private theorem step_9
    (hA : ∀ H : SimpleGraph (Fin 9), Maximal (fun D : SimpleGraph (Fin 9) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_9, ∃ e : Fin 9 ≃ Fin 9, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 10), Maximal (fun D : SimpleGraph (Fin 10) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_10, ∃ e : Fin 10 ≃ Fin 10, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_9 row_10 ?_ hA
  intro p hp s
  change p ∈ [34892448843, 35156723859, 35156723851, 35156723787, 35425193182, 35953743189, 35685273822, 35953742997, 35953743068, 36490681848, 37279311205, 37547781414, 37547781476, 37010839987, 37279275361] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_0 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_1 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_2 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_3 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_4 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_5 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_6 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_7 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_8 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_9 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_10 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_11 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_12 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_13 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_9_14 s

private theorem step_10
    (hA : ∀ H : SimpleGraph (Fin 10), Maximal (fun D : SimpleGraph (Fin 10) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_10, ∃ e : Fin 10 ≃ Fin 10, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 11), Maximal (fun D : SimpleGraph (Fin 11) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_11, ∃ e : Fin 11 ≃ Fin 11, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_10 row_11 ?_ hA
  intro p hp s
  change p ∈ [17865996602590, 18002366076245, 18002366076053, 18002366076124, 18002366074076, 18139809291768, 18343826629989, 18343826597221, 18412548238630, 18412548238692, 18275105020339, 18343826593125, 18412548231462, 18412548232548, 18343826594145, 18412548234720, 18687434670016, 19026747697678, 19026716207717, 19095469238829, 19095469237797, 19095469271596, 18958025930516, 18975474231812] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_0 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_1 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_2 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_3 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_4 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_5 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_6 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_7 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_8 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_9 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_10 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_11 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_12 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_13 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_14 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_15 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_16 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_17 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_18 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_19 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_20 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_21 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_22 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_10_23 s

private theorem end_row_eq :
    row_11 = (List.range 35).map (fun t => (0x1f8fcfdffe00007f3fbfff000000fc7e7efa000011f0f8f9f0211263f1f9f7e8000047e3f3f1f042001f8fcfc041084b1f0f8f9f01092a1ff0cf1e7800003f1fbe7c0c00003ee3e338e70003b1d9d80c31f803b1d9e7c8000cc1f6e5e038820007e7cb21a1800007ccda8a898800278f7311e002003b6387b8e088007c5d7cf8104010fcf1682c700001799aa4b3300003b5c5c03d801103e3e7cf8184001c4e49d34066023e1f1e4f04200c0f58b94a159803e1f0060c4a4f20f0b5594a410963d1d9e7a800084d471648001941f801a2652ac0210ec6f86e34004007ca45b52b48001f33529a67000399cc03250bb40 >>> (55 * t)) % 2 ^ 55) := by
  decide +kernel

end E1182BP

open SimpleGraph in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1_H3_R1.H1 := by
  have h0 : ∀ H : SimpleGraph (Fin 0), Maximal (fun D : SimpleGraph (Fin 0) => D.CliqueFree 3) H → ¬ E1182BP.tplG ⊑ Hᶜ →
      ∃ b ∈ E1182BP.row_0, ∃ e : Fin 0 ≃ Fin 0, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) :=
    fun _ _ _ => ⟨0, by decide, Equiv.refl _, fun x => Fin.elim0 x⟩
  have h1 := E1182BP.step_0 h0
  have h2 := E1182BP.step_1 h1
  have h3 := E1182BP.step_2 h2
  have h4 := E1182BP.step_3 h3
  have h5 := E1182BP.step_4 h4
  have h6 := E1182BP.step_5 h5
  have h7 := E1182BP.step_6 h6
  have h8 := E1182BP.step_7 h7
  have h9 := E1182BP.step_8 h8
  have h10 := E1182BP.step_9 h9
  have h11 := E1182BP.step_10 h10
  intro H hH hG
  have := h11 H hH hG
  rwa [← E1182BP.end_row_eq]
