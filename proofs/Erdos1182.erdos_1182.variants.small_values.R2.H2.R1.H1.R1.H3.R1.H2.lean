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

private def row_11 : List ℕ := [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472]
private def row_12 : List ℕ := [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_0 : okC 16216422964312896 11 8 (unpackP 14 0x908770a5a050933081a110956131) tplEdges
    (unpackF 8 4 0x684ba9137ba438218ba4310292187430) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 14 0x2e9ca1a50d404bc2574d28630e40a5603b0765a94321821865c3b2d49a10812c12c1d96a50c860958974aed308620442c0ba13279548061d295c128bb1a4850c91acc9944261d28541f752f060c842a220765ba932871040ce64c32da5193880414ae855d0a6180c109d74e6a853020c000f)
    [(unpackP 1 0xa9), (unpackP 1 0x32), (unpackP 3 0x765410)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_1 : okC 1097769268600832 11 8 (unpackP 15 0xb78770b6604094213073109743a161) tplEdges
    (unpackF 8 5 0xa8654b13754603212865431075463821932a0541) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 8 0xa7698b4321052211dcd1c3b1028a1c52ade8d96601048223572ad0e84621468ccb8695732410a3027589182a34c3d080bed1c42a60958c504f220a6f74c850001f)
    [(unpackP 1 0x43), (unpackP 3 0x987610)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_2 : okC 548181394510336 11 8 (unpackP 11 0xb783502130104370b58151) tplEdges
    (unpackF 8 4 0xa6453201a428530198564b13b21a8503) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 12 0x2896543a710b3619db53cac219081b0c025a94ed2085c9826d042f52a8076318d685b21a4907330c2cb5d2193a8409c605d69a60ec08509298430b3476ce08386a21a3674b980518275d4c3a1b29081e0cd41ce1ad28864402f2cea86574210280f)
    [(unpackP 3 0x978610), (unpackP 4 0x87965432)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_3 : okC 2079709988519968 11 8 (unpackP 15 0x9351a09570b79050a9305310718331) tplEdges
    (unpackF 8 5 0x8765432192065431574632108657021449021653) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 2 0x2a5e098c4152c70b6f2c2b74048700837)
    [(unpackP 1 0x54), (unpackP 1 0x10), (unpackP 3 0xa97632)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_4 : okC 33778794198908961 11 8 (unpackP 5 0xb070b11091) tplEdges
    (unpackF 8 2 0x87654321261b5430) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 4 0x3a987625140b26355ab3a150cc019305ad59d0a86420c882a8ed174522a06686a)
    [(unpackP 3 0x985342), (unpackP 3 0x873120), (unpackP 3 0x764352)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_5 : okC 7474671440114307 11 8 (unpackP 5 0x90707110a1) tplEdges
    (unpackF 8 4 0x87654321632518703a18754058790632) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 1 0x13508642eca1640ce)
    [(unpackP 1 0x76), (unpackP 3 0x425130), (unpackP 3 0xa95421), (unpackP 3 0x983150)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_6 : okC 4300635019149345 11 8 (unpackP 6 0xb880505110a1) tplEdges
    (unpackF 8 2 0x1847365223074651) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 1 0x17530ca80426e1875)
    [(unpackP 1 0x54), (unpackP 1 0x65), (unpackP 3 0x983120), (unpackP 3 0xa98732)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_7 : okC 2117293422282827 11 8 (unpackP 2 0x1061) tplEdges
    (unpackF 8 2 0x87654321786b910a) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 5 0x134f08624ca166079965402ba1387103c1a1355c04ab8a01a524e16e9d880460728e3256d146a06031)
    [(unpackP 5 0xa987654321), (unpackP 5 0xa694735210)] 11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_8 : okC 17485535040021746 11 8 (unpackP 9 0x50a030866010a35381) tplEdges
    (unpackF 8 7 0x87654321473985066417598054176980298ba1045ba9840114076985) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 17 0x1750eca0864328e1cba87654213092b0658128a1d4c3b0cac2cd8540a61d28e5477446802cf30a62a1b652413a9870195058cc2932501b8a8d2695180c9ee0474477530ec84260ab21c65ba9873210454f854992a43b085a878e62e90c98541c13c374ce86502a1290e3ba739856104200715d42cb3a19082628ee90d89d62441204774cb0f242860881c)
    [(unpackP 1 0xa9), (unpackP 1 0x87), (unpackP 1 0x65), (unpackP 4 0x86753210)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_9 : okC 539959685722880 11 8 (unpackP 13 0x7075b590a35030914110b98351) tplEdges
    (unpackF 8 5 0x74365201a6543201a9842301ba46570276543821) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 8 0x7ba6543981025d863cd3021dc10a905245e49952e820c721a248b374cf00690726513b8a74902302d0b4215d4b982a60cee29e591484c1002ee628b317404cb00f)
    [(unpackP 1 0x54), (unpackP 4 0x98763210)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_10 : okC 4371415897802755 11 8 (unpackP 15 0x90302060a09380a24063104286a141) tplEdges
    (unpackF 8 8 0x3ba765413a2765413805476148153760198547633815476012076543976ba801) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 16 0x98a73250641b0b05dd48a1b8342925826ea58850e141cbc07614e26a850d23a39b0a3796842511114d851bb4c2128ac866ae6150d85c0874175370a862ce403a09ba987643210548d254db992a4300a8612e8521d96480d12c93148ac656e0211249876ba43210504725d2143b29884b21f2614ee9d8481180f330ea87744c02081b)
    [(unpackP 1 0xa9), (unpackP 1 0x65), (unpackP 1 0x43)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_11 : okC 3983689165845249 11 8 (unpackP 9 0x719180a8701030a331) tplEdges
    (unpackF 8 5 0x87654321b654320776543210465302172ba65809) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 2 0x9a256e90c41d2164a4297314e0c63055)
    [(unpackP 1 0x32), (unpackP 1 0x54), (unpackP 3 0xa98710), (unpackP 4 0x98a75342)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_12 : okC 1095009688454144 11 8 (unpackP 15 0xb0a07060b88030b620107362a18231) tplEdges
    (unpackF 8 10 0x62175430598432016a75243176031542398542105984310259843a21598436127816543202176543) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 9 0x15730ec86402abca2a798b6532014092648dd133a182c248366adc8550d820714d7314ae864c02b8a2b976a8543012683e5d439932a08486174da1c52ea4815907d6f3060ca8254a81f)
    [(unpackP 1 0x87), (unpackP 1 0x32), (unpackP 1 0x43)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_13 : okC 2088571737145378 11 8 (unpackP 18 0xb34074303210428550979087207193539151) tplEdges
    (unpackF 8 6 0x6a9542103a965b212a96531032180654a65903128a965302) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 7 0x5d4c3aa1b08129c126e8a10dc5419260d72ed4426a8106116b89a653204171889d99534c23882842d2d0d8a61c146810772ca31748460e8836)
    [(unpackP 1 0x98), (unpackP 1 0x54)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_14 : okC 1660720287367168 11 8 (unpackP 12 0xb7b076a95090b59710218151) tplEdges
    (unpackF 8 5 0x8765432178432601a32804166a5324108b941a05) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 2 0x2cd08641a1d69105f660248af30d4b01f)
    [(unpackP 1 0x30), (unpackP 4 0x98763210)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_15 : okC 2224910120484864 11 8 (unpackP 8 0x4330b77051108391) tplEdges
    (unpackF 8 3 0x8a265b313a9652106a054321) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 1 0x1626410f28cb4503f)
    [(unpackP 1 0x10), (unpackP 3 0x987632), (unpackP 4 0x97865140)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_16 : okC 2187855526953985 11 8 (unpackP 9 0xa06360801030a68131) tplEdges
    (unpackF 8 5 0x5984321069875431682754310217654307162543) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 5 0x17122ec8640b4b89d9ba8163540271c46cda1d43b2881361f20d9492ea441d907d530e64ca8216181f)
    [(unpackP 1 0x87), (unpackP 1 0x32), (unpackP 1 0x43), (unpackP 3 0xa96510)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_17 : okC 2089557274923264 11 8 (unpackP 9 0x90a0303110b3509551) tplEdges
    (unpackF 8 7 0xb42873014876521086497215764832109b02187348365217921b0873) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 4 0xba934265701838a8dd3994c2280b044c6e84d0995e60050a756ea8c730420e00f)
    [(unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x10), (unpackP 4 0xa9756432)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_18 : okC 2783812118904960 11 8 (unpackP 22 0xb570876392509190956020a251106271b6a930835332) tplEdges
    (unpackF 8 7 0x9643521b96435212954361079643521065724317618043559043612) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 3 0x4d23d809932c0413e6e055890c1e9207b72f04c0a8274382f)
    [(unpackP 1 0x32)] 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_19 : okC 1097781918090240 11 8 (unpackP 5 0xb610216081) tplEdges
    (unpackF 8 2 0x76453821832a0514) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 2 0x2d25e2819484ce05d628460d12eb4981f)
    [(unpackP 4 0x97863240), (unpackP 4 0x87654321)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_20 : okC 2225184465584128 11 8 (unpackP 11 0x91b7807010a18730735193) tplEdges
    (unpackF 8 5 0x8765432109465713197654306905243175290431) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 2 0x2e9da150c842540f972ca086430f4583f)
    [(unpackP 1 0x32), (unpackP 1 0x54), (unpackP 4 0x87534210)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_21 : okC 1105884292908032 11 8 (unpackP 11 0xa6836090b910a171303163) tplEdges
    (unpackF 8 5 0x876543212716543018652430590437215b043768) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 1 0x1572c0e864a30b83e)
    [(unpackP 1 0x32), (unpackP 1 0x43), (unpackP 3 0x986510)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_22 : okC 4159897539182643 11 8 (unpackP 6 0x8050a810a151) tplEdges
    (unpackF 8 4 0x3a87652184132657041327657ba65104) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 4 0xb9a8432560175d41dd4c21ba9300a424ddae950c66009d0ed7530ca86420ea873)
    [(unpackP 1 0xa9), (unpackP 1 0x87), (unpackP 1 0x30), (unpackP 1 0x21), (unpackP 1 0x54), (unpackP 1 0x65), (unpackP 4 0xa8973210)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_23 : okC 8319792966635456 11 8 (unpackP 6 0x605010916531) tplEdges
    (unpackF 8 2 0x8a943761b43a9210) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 10 0x29c258ec85521c6e1303664eca8141165ba079861543204b25d1cb2943a00a2586e8a6144dd180024b30f744c86a200921654ba928710378765d49b28c3902321b5952e9ce60481505aa86ec4375300e80f)
    [(unpackP 1 0x98), (unpackP 1 0xa9), (unpackP 1 0x10), (unpackP 1 0x65), (unpackP 1 0x76), (unpackP 1 0x32), (unpackP 5 0xa796853120)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_24 : okC 1106375850487808 11 8 (unpackP 10 0x90b060b63093b9106131) tplEdges
    (unpackF 8 7 0x921a5430076542135764392138754210587431026a921435021a9543) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 4 0x9ba8764321057d8e55b4c219288384496ae550dd88061a23b374a86ec4210e81f)
    [(unpackP 1 0x98), (unpackP 1 0x65), (unpackP 1 0x76), (unpackP 1 0x32), (unpackP 1 0x43), (unpackP 1 0x10)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_25 : okC 2220978314772480 11 8 (unpackP 10 0xa0a8803070a710317381) tplEdges
    (unpackF 8 5 0x6a7215433985421059843a217826543102176543) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 3 0x5bd4c2a1908328836e90e61d94409f0f9750e4ca86212f03f)
    [(unpackP 1 0xa9), (unpackP 1 0x87), (unpackP 1 0x10), (unpackP 1 0x32), (unpackP 1 0x43), (unpackP 1 0x54), (unpackP 2 0x5342)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_26 : okC 2247624159526912 11 8 (unpackP 7 0x70b730a3107131) tplEdges
    (unpackF 8 3 0x58743210a7265431021a6543) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 2 0x2ea61d950c40a0479728650eca214f83f)
    [(unpackP 1 0x76), (unpackP 1 0x87), (unpackP 1 0x32), (unpackP 1 0x43), (unpackP 1 0x54), (unpackP 2 0x5342), (unpackP 1 0x10)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_27 : okC 4371416900207765 11 8 (unpackP 10 0x60633080208210816231) tplEdges
    (unpackF 8 2 0xa5498613243ba981) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 15 0x5d4c193b288247e0aea610dd9440a2f034ecb62865012dba24ba96587012365c2dd21b8cc2903026921d9506ea4c09934530a974ec2640c1856540ba9873120c5632a155c3c9880629150e26dd8a805a144ca8130f74264a88dba94876532106442b2a1dd4c3881421f21d96e90ca441f0c4ca870f752240f01d)
    [(unpackP 1 0x87), (unpackP 1 0x98), (unpackP 1 0xa9), (unpackP 2 0xa897), (unpackP 1 0x65), (unpackP 1 0x32), (unpackP 1 0x43)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_28 : okC 8883846724520011 11 8 (unpackP 6 0x906330109161) tplEdges
    (unpackF 8 2 0x8a97564351043876) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 5 0x1752a82640ed0a324ba08437216592cb65d0c3a4b2990144b2ea50e085d940b249752eca86421110fc)
    [(unpackP 1 0x98), (unpackP 1 0xa9), (unpackP 1 0x32), (unpackP 1 0x43), (unpackP 1 0x65), (unpackP 1 0x76), (unpackP 4 0x74635210)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_29 : okC 4441923425174528 11 8 (unpackP 10 0x60809098622091108621) tplEdges
    (unpackF 8 5 0x6a95432107651432791654320517643257610432) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 3 0x5d34c3a190829649aea44c9d9502230fd753020ca864ef01f)
    [(unpackP 1 0x98), (unpackP 1 0xa9), (unpackP 1 0x65), (unpackP 1 0x21), (unpackP 1 0x32), (unpackP 1 0x43), (unpackP 2 0x4231)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_30 : okC 4441923353837569 11 8 (unpackP 6 0xa880301031a1) tplEdges
    (unpackF 8 2 0x1857643227063541) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 1 0x17530ca86402f087d)
    [(unpackP 1 0x87), (unpackP 1 0x54), (unpackP 1 0x65), (unpackP 2 0x5362), (unpackP 3 0xa89710)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_31 : okC 4371416900241555 11 8 (unpackP 4 0x40821041) tplEdges
    (unpackF 8 1 0x39876541) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 6 0x150c25d8ae069a1737524cb0e6802c899432b7658a9106c44b2a1dd4c3881481f1d952ea604c0a30f2ca8730e574210006)
    [(unpackP 1 0xa9), (unpackP 2 0xa897), (unpackP 1 0x43), (unpackP 1 0x54), (unpackP 1 0x65), (unpackP 2 0x6453), (unpackP 5 0xa695847321)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_32 : okC 4441923622273025 11 8 (unpackP 7 0x90983032109131) tplEdges
    (unpackF 8 3 0x295764311706354227165430) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 2 0x2ea5d950c842240fd30f6ca864215087d)
    [(unpackP 1 0x98), (unpackP 1 0xa9), (unpackP 1 0x54), (unpackP 4 0x32625342), (unpackP 2 0x5362)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_33 : okC 4477176986468352 11 8 (unpackP 4 0x98802110) tplEdges
    (unpackF 8 3 0x784653210726543117654320) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 1 0x17530ca86420f287f)
    [(unpackP 1 0x98), (unpackP 1 0xa9), (unpackP 2 0xa897), (unpackP 1 0x43), (unpackP 1 0x65), (unpackP 6 0x211060524130), (unpackP 3 0x425160)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok_11_34 : okC 2220961814249472 11 8 (unpackP 4 0x87702110) tplEdges
    (unpackF 8 1 0x68754321) [33755892377016452274, 33539504625394978819, 28356324370344379136, 4147471761690066962, 35199009202632972897, 31305365641893308768, 2261451613499326467, 2238086277960433667, 8937258948864674816, 8937258935981836352, 36352493657203578465, 14930490443718989824, 1118798071741326336, 1128600999269311488, 3716448348803457312, 3695839893608742987, 1678233858674409547, 35775471261158295827, 7934088634709381123, 35775470780109334291, 2280954190174257152, 4255558151922778162, 35199009477510748769, 3352874722591310848, 29572478124437537907, 17599256458808676461, 2132722276630270240, 45001056138480742401, 11189698072728314371, 2127788630785921312, 4435878197141176326, 17418905149758140416, 4463321800130040096, 4508006366622777345, 9088140695503439947, 9088140695503440011, 4544070348011732993, 4580134398394892288, 4544070348013864011] (unpackR 11 13 0x17530eca864212fc0b9872654310a81e1bdd4c32a1900c8f06e90ca1d94425f3877530eca8640309c1ba98765431027861cc3dd32a190842306ea6005950c9e40bf7530064eca83184fba98176543208823dd4c0bb2a1904610eea61d950c84240837530eca86421303f)
    [(unpackP 1 0x98), (unpackP 1 0xa9), (unpackP 2 0x97a6), (unpackP 1 0x10), (unpackP 1 0x21), (unpackP 1 0x32), (unpackP 1 0x43), (unpackP 1 0x54), (unpackP 3 0x324150)] 10 = true := by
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

private theorem step_11
    (hA : ∀ H : SimpleGraph (Fin 11), Maximal (fun D : SimpleGraph (Fin 11) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_11, ∃ e : Fin 11 ≃ Fin 11, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) :
    ∀ H : SimpleGraph (Fin 12), Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) H → ¬ tplG ⊑ Hᶜ →
      ∃ b ∈ row_12, ∃ e : Fin 12 ≃ Fin 12, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
  refine step_level tplG row_11 row_12 ?_ hA
  intro p hp s
  change p ∈ [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 2225184465584128, 1105884292908032, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 2247624159526912, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4371416900241555, 4441923622273025, 4477176986468352, 2220961814249472] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_0 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_1 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_2 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_3 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_4 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_5 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_6 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_7 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_8 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_9 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_10 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_11 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_12 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_13 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_14 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_15 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_16 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_17 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_18 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_19 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_20 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_21 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_22 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_23 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_24 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_25 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_26 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_27 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_28 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_29 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_30 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_31 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_32 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_33 s
  · exact soundC tplG tplEdges tplG_hes _ _ _ _ _ _ ok_11_34 s

private theorem start_row_eq :
    (List.range 35).map (fun t => (0x1f8fcfdffe00007f3fbfff000000fc7e7efa000011f0f8f9f0211263f1f9f7e8000047e3f3f1f042001f8fcfc041084b1f0f8f9f01092a1ff0cf1e7800003f1fbe7c0c00003ee3e338e70003b1d9d80c31f803b1d9e7c8000cc1f6e5e038820007e7cb21a1800007ccda8a898800278f7311e002003b6387b8e088007c5d7cf8104010fcf1682c700001799aa4b3300003b5c5c03d801103e3e7cf8184001c4e49d34066023e1f1e4f04200c0f58b94a159803e1f0060c4a4f20f0b5594a410963d1d9e7a800084d471648001941f801a2652ac0210ec6f86e34004007ca45b52b48001f33529a67000399cc03250bb40 >>> (55 * t)) % 2 ^ 55) = row_11 := by
  decide +kernel

private theorem end_row_eq :
    row_12 = (List.range 39).map (fun t => (0x3f0fc7e7efc0844b0fe3f9fdfff8000003f0fc7e7efa000011f87e3f3f0104222c7e1f8fcfc041084b0fa3e9f9fbf0000043df0e7878f0211203c6f187c70e39c0003d8f67b7cf8000060761db1f1dc7044809b49cb1c90d822039c20f78874e39c0041d98f39c671c11203d0f47a04892941b59a668c2c271c04730ba1f372f01c41001e87c00a0a0a2da610ec3b1e5e798000c81fa793c03e4680007c1f0048303229c4c6e1b8b93a05110037c1f006430625244c174a48cd8452404b0cd290b351511012c33937a152884612003ea662845a6490000f86c4eb2988a40033ccf07d050f06001f87e0060a14296611f01e169a438821007c0785a990c28c0007c3d1e729a08000c1f624a42c35c80036c9cc00c0e313a581e87c0060a0a4da610e63b1e5f3e0000498985e6c6ce210300745d107070cf4400dd47505454061c4b2 >>> (66 * t)) % 2 ^ 66) := by
  decide +kernel

end E1182BP

open SimpleGraph in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro hStart
  have h11 : ∀ H : SimpleGraph (Fin 11), Maximal (fun D : SimpleGraph (Fin 11) => D.CliqueFree 3) H → ¬ E1182BP.tplG ⊑ Hᶜ →
      ∃ b ∈ E1182BP.row_11, ∃ e : Fin 11 ≃ Fin 11, ∀ x y, H.Adj x y ↔
        (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true) := by
    intro H hH hG
    have := hStart H hH hG
    rwa [E1182BP.start_row_eq] at this
  have h12 := E1182BP.step_11 h11
  intro H hH hG
  have := h12 H hH hG
  rwa [← E1182BP.end_row_eq]
