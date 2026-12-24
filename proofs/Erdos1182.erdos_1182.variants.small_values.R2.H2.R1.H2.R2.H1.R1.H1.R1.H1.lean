import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1

/-! ## Bit-parallel extension checks

A mask over the `2^k` neighbourhoods `s < 2^k` is a natural number whose bit `s` records a property of `s`.
`ind k t` has bit `s` equal to bit `t` of `s`; Boolean combinations of these masks then decide a property
for every neighbourhood at once. -/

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

/-! ### Canonical deletion: invariants, case 4, and the one-step lemma for canonical chains -/

namespace E1182BP
open SimpleGraph

/-- Neighbours of `a` below `m` in the relation `R`. -/
def nbr (R : ℕ → ℕ → Bool) (m a : ℕ) : List ℕ := (List.range m).filter (R a)

def sR (R : ℕ → ℕ → Bool) (m a : ℕ) : ℕ := ((nbr R m a).map (fun b => (nbr R m b).length)).sum

/-- The vertex invariant (degree, sum of neighbour degrees, sum over neighbours of their sums), packed. -/
def invR (R : ℕ → ℕ → Bool) (m a : ℕ) : ℕ :=
  ((nbr R m a).length * 256 + sR R m a) * 4096 + ((nbr R m a).map (sR R m)).sum

theorem range_map_perm {m : ℕ} {φ : ℕ → ℕ} (hb : ∀ x < m, φ x < m)
    (hi : ∀ x < m, ∀ y < m, φ x = φ y → x = y) : ((List.range m).map φ).Perm (List.range m) := by
  have hnd : ((List.range m).map φ).Nodup :=
    List.Nodup.map_on (fun x hx y hy e => hi x (List.mem_range.1 hx) y (List.mem_range.1 hy) e) List.nodup_range
  apply (List.perm_ext_iff_of_nodup hnd List.nodup_range).2
  intro a
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hb x hx
  · intro ha
    have hinj : Set.InjOn φ (Finset.range m : Set ℕ) := fun x hx y hy e =>
      hi x (by simpa using hx) y (by simpa using hy) e
    have hsub : (Finset.range m).image φ ⊆ Finset.range m := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy
      exact hb x hx
    have hcard : ((Finset.range m).image φ).card = (Finset.range m).card := Finset.card_image_of_injOn hinj
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have : a ∈ (Finset.range m).image φ := by rw [heq]; simpa using ha
    simpa using this

theorem filter_comp_len {m : ℕ} {φ : ℕ → ℕ} (hb : ∀ x < m, φ x < m)
    (hi : ∀ x < m, ∀ y < m, φ x = φ y → x = y) (P : ℕ → Bool) :
    ((List.range m).filter (fun b => P (φ b))).length = ((List.range m).filter P).length := by
  have h := ((range_map_perm hb hi).filter P).length_eq
  rw [← h, List.filter_map, List.length_map]
  rfl

theorem filter_comp_sum {m : ℕ} {φ : ℕ → ℕ} (hb : ∀ x < m, φ x < m)
    (hi : ∀ x < m, ∀ y < m, φ x = φ y → x = y) (P : ℕ → Bool) (g : ℕ → ℕ) :
    (((List.range m).filter (fun b => P (φ b))).map (fun b => g (φ b))).sum =
      (((List.range m).filter P).map g).sum := by
  have h := (((range_map_perm hb hi).filter P).map g).sum_eq
  rw [← h, List.filter_map, List.map_map]
  rfl

/-- The invariant is preserved by relabelling. -/
theorem invR_perm {m : ℕ} {φ : ℕ → ℕ} (hb : ∀ x < m, φ x < m)
    (hi : ∀ x < m, ∀ y < m, φ x = φ y → x = y) {R R' : ℕ → ℕ → Bool}
    (h : ∀ a < m, ∀ b < m, R' a b = R (φ a) (φ b)) (u : ℕ) (hu : u < m) :
    invR R' m u = invR R m (φ u) := by
  have hn : ∀ a < m, nbr R' m a = (List.range m).filter (fun b => R (φ a) (φ b)) := by
    intro a ha
    unfold nbr
    apply List.filter_congr
    intro b hb'
    rw [h a ha b (List.mem_range.1 hb')]
  have hlen : ∀ a < m, (nbr R' m a).length = (nbr R m (φ a)).length := by
    intro a ha
    rw [hn a ha]
    exact filter_comp_len hb hi (R (φ a))
  have hmem : ∀ a b, b ∈ nbr R' m a → b < m := fun a b hb' =>
    List.mem_range.1 (List.mem_of_mem_filter hb')
  have hs : ∀ a < m, sR R' m a = sR R m (φ a) := by
    intro a ha
    unfold sR
    rw [List.map_congr_left (fun b hb' => hlen b (hmem a b hb')), hn a ha]
    exact filter_comp_sum hb hi (R (φ a)) (fun b => (nbr R m b).length)
  unfold invR
  rw [hlen u hu, hs u hu, List.map_congr_left (fun b hb' => hs b (hmem u b hb')), hn u hu]
  congr 1
  exact filter_comp_sum hb hi (R (φ u)) (sR R m)

/-- Case 4: some vertex of the extension has a smaller invariant than the new vertex `0`. -/
def NC (p k s : ℕ) : Prop := ∃ u ≤ k, invR (ebit p s) (k + 1) u < invR (ebit p s) (k + 1) 0

def Good4 (n k : ℕ) (G : SimpleGraph (Fin n)) (B : List ℕ) (p s : ℕ) : Prop :=
  Good n k G B (Ep p k s) ∨ NC p k s

theorem evmap_inj {k : ℕ} {ts : List (ℕ × ℕ)} :
    ∀ x < k + 1, ∀ y < k + 1, evmap ts x = evmap ts y → x = y := by
  intro x _ y _ e
  simp only [evmap] at e
  split_ifs at e <;> first | omega |
    (have := vmap_inj ts (by omega : vmap ts (x - 1) = vmap ts (y - 1)); omega)

theorem nc_chain {p k : ℕ} {ts : List (ℕ × ℕ)} (ha : isAut p k ts = true) (s : ℕ)
    (h : NC p k (chainS ts s)) : NC p k s := by
  have hv : validTs k ts = true := by simp only [isAut, Bool.and_eq_true] at ha; exact ha.1
  obtain ⟨u, hu, hlt⟩ := h
  have hb : ∀ x < k + 1, evmap ts x < k + 1 := fun x hx => evmap_bound hv ⟨x, hx⟩
  have hR : ∀ a < k + 1, ∀ b < k + 1, ebit p (chainS ts s) a b = ebit p s (evmap ts a) (evmap ts b) :=
    fun a ha' b hb' => ebit_chain ha s a b (by omega) (by omega)
  rw [invR_perm hb evmap_inj hR u (by omega), invR_perm hb evmap_inj hR 0 (by omega)] at hlt
  refine ⟨evmap ts u, by have := hb u (by omega); omega, ?_⟩
  simpa [evmap] using hlt

def c4 (p k : ℕ) (nc : List (ℕ × ℕ)) : ℕ :=
  nc.foldr (fun e a =>
    (if e.1 < 2 ^ k && e.2 ≤ k && invR (ebit p e.1) (k + 1) e.2 < invR (ebit p e.1) (k + 1) 0
      then 2 ^ e.1 else 0) ||| a) 0

theorem c4_sound {p k : ℕ} (nc : List (ℕ × ℕ)) (s : ℕ) (h : (c4 p k nc).testBit s = true) : NC p k s := by
  unfold c4 at h
  obtain ⟨e, -, he⟩ := (testBit_foldr_or _ _ _).mp h
  split_ifs at he with hc
  · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at he
    subst he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨e.2, hc.1.2, hc.2⟩
  · simp at he

theorem goodA {n k p : ℕ} (G : SimpleGraph (Fin n)) (es : List (ℕ × ℕ))
    (hes : ∀ i j : Fin n, G.Adj i j → (i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es)
    (ps : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) (s : Fin (2 ^ k))
    (hA : (allc p k n ps es fs B ents).testBit s.val = true) : Good n k G B (Ep p k s.val) := by
  have d := sound_bit G es hes fs B ents s ps hA
  simp only at d
  rcases d with ⟨v, hv, hu⟩ | ⟨x, y, hxy, hn, hz⟩ | ⟨f, hf⟩ | ⟨b, hb, f, hf⟩
  · refine Or.inl ⟨0, ⟨v.val + 1, by omega⟩, fun h => by simp [Fin.ext_iff] at h, ?_, ?_⟩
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

theorem close_good4 {n k p : ℕ} (G : SimpleGraph (Fin n)) (B : List ℕ) (gens : List (List (ℕ × ℕ)))
    (hg : ∀ ts ∈ gens, isAut p k ts = true) :
    ∀ (r M : ℕ), (∀ s < 2 ^ k, M.testBit s = true → Good4 n k G B p s) →
      ∀ s < 2 ^ k, (closeR k gens r M).testBit s = true → Good4 n k G B p s
  | 0, M, hM => hM
  | r + 1, M, hM => by
    apply close_good4 G B gens hg r
    intro s hs hbit
    rw [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h | h
    · exact hM s hs h
    obtain ⟨ts, hts, hb⟩ := (testBit_foldr_or _ _ _).mp h
    have ha := hg ts hts
    have hv : validTs k ts = true := by simp only [isAut, Bool.and_eq_true] at ha; exact ha.1
    rw [testBit_applyTs ts M hv s hs] at hb
    rcases hM _ (chainS_lt ts hv s hs) hb with g | g
    · left
      let φf : Fin (k+1) → Fin (k+1) := fun x => ⟨evmap ts x.val, evmap_bound hv x⟩
      have hinj : Function.Injective φf := by
        intro x y e
        simp only [φf, Fin.mk.injEq] at e
        exact Fin.ext (evmap_inj x.val x.isLt y.val y.isLt e)
      refine good_iso (Equiv.ofBijective φf (Finite.injective_iff_bijective.mp hinj)) (fun x y => ?_) g
      simp only [Ep, Equiv.ofBijective_apply, φf]
      rw [ebit_chain ha s x.val y.val (by omega) (by omega)]
    · exact Or.inr (nc_chain ha s g)

def maskD (p k n : ℕ) (ps es : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ))
    (nc : List (ℕ × ℕ)) : ℕ :=
  allc p k n ps es fs B ents ||| c4 p k nc

/-- Every neighbourhood is covered by cases 0-4 after closing under the given automorphisms. -/
def okD (p k n : ℕ) (ps es : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ))
    (nc : List (ℕ × ℕ)) (gens : List (List (ℕ × ℕ))) (R : ℕ) : Bool :=
  gens.all (isAut p k) && (closeR k gens R (maskD p k n ps es fs B ents nc) &&& full k == full k)

theorem soundD {n k p : ℕ} (G : SimpleGraph (Fin n)) (es : List (ℕ × ℕ))
    (hes : ∀ i j : Fin n, G.Adj i j → (i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es)
    (ps : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) (nc : List (ℕ × ℕ))
    (gens : List (List (ℕ × ℕ))) (R : ℕ) (h : okD p k n ps es fs B ents nc gens R = true) :
    ∀ s < 2 ^ k, Good4 n k G B p s := by
  simp only [okD, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hg, hc⟩ := h
  intro s hs
  have hbit : (closeR k gens R (maskD p k n ps es fs B ents nc)).testBit s = true := by
    have := congrArg (fun m => m.testBit s) hc
    simp only [Nat.testBit_and, testBit_full, hs, decide_true, Bool.and_true] at this
    exact this
  refine close_good4 G B gens hg R _ (fun t ht hb => ?_) s hs hbit
  unfold maskD at hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact Or.inl (goodA G es hes ps fs B ents ⟨t, ht⟩ hb)
  · exact Or.inr (c4_sound nc t hb)

/-! #### Statement-level notions (these unfold to the `let`s of the hypotheses) -/

def MMc (TN TM m q : ℕ) : Prop :=
  (∀ a < m, ∀ b < m, a ≠ b → edge q a b = false → ∃ z < m, edge q a z = true ∧ edge q b z = true) ∧
  ¬∃ f : Fin TN ↪ Fin m, ∀ i j : Fin TN, i < j → TM.testBit (i.val * TN + j.val) = false →
    edge q (f i) (f j) = false

def STc (TN TM m p q : ℕ) : Prop :=
  MMc TN TM (m + 1) q ∧ (∀ u ≤ m, invR (edge q) (m + 1) 0 ≤ invR (edge q) (m + 1) u) ∧
  ∀ a < m, ∀ b < m, edge q (a + 1) (b + 1) = (edge p a b && !(edge q 0 (a + 1) && edge q 0 (b + 1)))

def ISOc (m q r : ℕ) : Prop := ∃ e : Fin m ≃ Fin m, ∀ a b : Fin m, edge q a b = edge r (e a) (e b)

theorem foldr_or_lt {α : Type*} (l : List α) (f : α → ℕ) (k : ℕ) (h : ∀ x ∈ l, f x < 2 ^ k) :
    l.foldr (fun x a => f x ||| a) 0 < 2 ^ k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact Nat.or_lt_two_pow (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem mask_exists (k : ℕ) (P : ℕ → Bool) : ∃ w < 2 ^ k, ∀ i < k, w.testBit i = P i := by
  refine ⟨(List.range k).foldr (fun i a => (if P i then 2 ^ i else 0) ||| a) 0, ?_, ?_⟩
  · apply foldr_or_lt
    intro i hi
    have := List.mem_range.1 hi
    split
    · exact Nat.pow_lt_pow_right (by norm_num) this
    · exact Nat.two_pow_pos k
  · intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [testBit_foldr_or]
    constructor
    · rintro ⟨j, -, hj⟩
      split at hj
      · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hj; subst hj; assumption
      · simp at hj
    · intro hp
      exact ⟨i, List.mem_range.2 hi, by simp [hp]⟩

theorem edge_self (q a : ℕ) : edge q a a = false := by simp [edge]

/-- The relabelling of the extension that fixes `0` and moves the old vertices by `e`. -/
def liftE {k : ℕ} (e : Fin k ≃ Fin k) : Fin (k + 1) ≃ Fin (k + 1) :=
  (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)

theorem liftE_zero {k : ℕ} (e : Fin k ≃ Fin k) : liftE e 0 = 0 :=
  (finSuccEquiv k).injective (by simp [liftE])

theorem liftE_succ {k : ℕ} (e : Fin k ≃ Fin k) (i : Fin k) : liftE e i.succ = (e i).succ :=
  (finSuccEquiv k).injective (by simp [liftE])

theorem liftE_symm_zero {k : ℕ} (e : Fin k ≃ Fin k) : (liftE e).symm 0 = 0 := by
  rw [Equiv.symm_apply_eq, liftE_zero]

theorem liftE_symm_succ {k : ℕ} (e : Fin k ≃ Fin k) (i : Fin k) : (liftE e).symm i.succ = (e.symm i).succ := by
  rw [Equiv.symm_apply_eq, liftE_succ, Equiv.apply_symm_apply]

/-- One canonical step from a listed parent lands on a listed child, given certificates for the parents. -/
theorem zlemma {TN TM k : ℕ} (G : SimpleGraph (Fin TN))
    (hG : ∀ i j : Fin TN, i < j → TM.testBit (i.val * TN + j.val) = false → G.Adj i j)
    (B Y : List ℕ) (cert : ∀ x ∈ Y, ∀ s < 2 ^ k, Good4 TN k G B x s) :
    ∀ p q : ℕ, (∃ x ∈ Y, ISOc k p x) → STc TN TM k p q → ∃ c ∈ B, ISOc (k + 1) q c := by
  rintro p q ⟨x, hx, e, he⟩ ⟨⟨hcn, hav⟩, hcan, hstr⟩
  let L := liftE e
  obtain ⟨w, hw, hwb⟩ := mask_exists k (fun i => if h : i < k then edge q 0 (e.symm ⟨i, h⟩).succ else false)
  -- the relabelled child is exactly the extension of `x` by `w`
  have key : ∀ a b : Fin (k + 1), edge q (L.symm a) (L.symm b) = ebit x w a b := by
    intro a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simp [L, liftE_symm_zero, edge_self, ebit]
    · simp only [L, liftE_symm_zero, liftE_symm_succ, ebit, Fin.val_zero, Fin.val_succ]
      simp [hwb j.val j.isLt, j.isLt]
    · simp only [L, liftE_symm_zero, liftE_symm_succ, ebit, Fin.val_zero, Fin.val_succ]
      rw [edge_symm]
      simp [hwb i.val i.isLt, i.isLt]
    · simp only [L, liftE_symm_succ, Fin.val_succ]
      have h1 := hstr (e.symm i).val (e.symm i).isLt (e.symm j).val (e.symm j).isLt
      have h2 := he (e.symm i) (e.symm j)
      simp only [Equiv.apply_symm_apply] at h2
      rw [h1, h2]
      unfold ebit
      by_cases hij : i = j
      · subst hij; simp [edge_self]
      have hij' : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
      simp only [hij', if_false, Nat.add_one_ne_zero, Nat.add_sub_cancel, hwb i.val i.isLt,
        hwb j.val j.isLt, i.isLt, j.isLt, dif_pos, Fin.eta]
      simp [Fin.val_succ]
  have keyE : ∀ a b : Fin (k + 1), Ep x k w a b ↔ edge q (L.symm a) (L.symm b) = true := by
    intro a b; rw [key]; rfl
  rcases cert x hx w hw with (⟨a, b, hab, hn, hz⟩ | ⟨f, hf⟩ | ⟨c, hc, g, hg⟩) | ⟨u, hu, hlt⟩
  · -- case 1 contradicts the common-neighbour property
    exfalso
    have hab' : (L.symm a).val ≠ (L.symm b).val := fun h => hab (L.symm.injective (Fin.ext h))
    have hne : edge q (L.symm a) (L.symm b) = false := by
      have := hn; rw [keyE] at this; simpa using this
    obtain ⟨z, hz', h1, h2⟩ := hcn _ (L.symm a).isLt _ (L.symm b).isLt hab' hne
    apply hz (L ⟨z, hz'⟩)
    rw [keyE, keyE]
    simp only [Equiv.symm_apply_apply]
    exact ⟨h1, h2⟩
  · -- case 2 contradicts avoidance
    exfalso
    apply hav
    refine ⟨f.trans L.symm.toEmbedding, fun i j hij hbit => ?_⟩
    have := hf i j (hG i j hij hbit)
    rw [keyE] at this
    simpa using this
  · -- case 3: a listed child
    refine ⟨c, hc, L.trans g, fun a b => ?_⟩
    have := hg (L a) (L b)
    rw [keyE] at this
    simp only [Equiv.symm_apply_apply, Equiv.trans_apply] at this ⊢
    exact Bool.eq_iff_iff.mpr this
  · -- case 4 contradicts the canonical choice of vertex 0
    exfalso
    let φ : ℕ → ℕ := fun n => if h : n < k + 1 then (L ⟨n, h⟩).val else n
    have hb : ∀ n < k + 1, φ n < k + 1 := by
      intro n hn; simp only [φ, dif_pos hn]; exact (L _).isLt
    have hi : ∀ n < k + 1, ∀ m < k + 1, φ n = φ m → n = m := by
      intro n hn m hm h
      simp only [φ, hn, hm, dif_pos] at h
      have := L.injective (Fin.ext h)
      simpa using this
    have hR : ∀ a < k + 1, ∀ b < k + 1, edge q a b = ebit x w (φ a) (φ b) := by
      intro a ha b hb'
      have := key (L ⟨a, ha⟩) (L ⟨b, hb'⟩)
      simp only [Equiv.symm_apply_apply] at this
      simp only [φ, dif_pos ha, dif_pos hb']
      exact this
    have v_lt : (L.symm ⟨u, by omega⟩).val < k + 1 := (L.symm ⟨u, by omega⟩).isLt
    have e1 := invR_perm hb hi hR _ v_lt
    have e0 := invR_perm hb hi hR 0 (by omega)
    have hφv : φ (L.symm ⟨u, by omega⟩).val = u := by
      simp only [φ, dif_pos v_lt, Fin.eta, Equiv.apply_symm_apply]
    have hφ0 : φ 0 = 0 := by
      simp only [φ, Nat.zero_lt_succ, dif_pos]
      have : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := rfl
      rw [this, liftE_zero]; rfl
    rw [hφv] at e1
    rw [hφ0] at e0
    have := hcan _ (by omega : (L.symm ⟨u, by omega⟩).val ≤ k)
    omega

end E1182BP

/-! ### Every maximal triangle-free graph avoiding the template has a canonical deletion chain -/

namespace E1182BP
open SimpleGraph

theorem tri_lt {a b : ℕ} (h : b < a) : a * (a - 1) / 2 + b < (a + 1) * a / 2 := by
  have h2 : (a + 1) * a = a * (a - 1) + 2 * a := by
    rcases a with _ | a
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  rw [h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  omega

theorem tri_mono {a c : ℕ} (h : a ≤ c) : a * (a - 1) / 2 ≤ c * (c - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem tri_inj {a b c d : ℕ} (hb : b < a) (hd : d < c) (e : a * (a - 1) / 2 + b = c * (c - 1) / 2 + d) :
    a = c ∧ b = d := by
  rcases Nat.lt_trichotomy a c with h | h | h
  · have h1 := tri_lt hb
    have h2 : (a + 1) * (a + 1 - 1) / 2 ≤ c * (c - 1) / 2 := tri_mono h
    simp only [Nat.add_sub_cancel] at h2
    omega
  · subst h; omega
  · have h1 := tri_lt hd
    have h2 : (c + 1) * (c + 1 - 1) / 2 ≤ a * (a - 1) / 2 := tri_mono h
    simp only [Nat.add_sub_cancel] at h2
    omega

/-- A code for a graph on `Fin m` (classical). -/
noncomputable def gcode {m : ℕ} (H : SimpleGraph (Fin m)) : ℕ := by
  classical
  exact ((List.range m).flatMap (fun a => (List.range a).map (fun b => (a, b)))).foldr
    (fun ab acc => (if h : ab.1 < m ∧ ab.2 < m then (if H.Adj ⟨ab.1, h.1⟩ ⟨ab.2, h.2⟩
      then 2 ^ (ab.1 * (ab.1 - 1) / 2 + ab.2) else 0) else 0) ||| acc) 0

theorem gcode_edge {m : ℕ} (H : SimpleGraph (Fin m)) (a b : Fin m) :
    edge (gcode H) a b = true ↔ H.Adj a b := by
  classical
  rw [edge_iff]
  by_cases hab : a = b
  · subst hab; simp
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  simp only [ne_eq, hne, not_false_eq_true, true_and]
  unfold gcode
  rw [testBit_foldr_or]
  constructor
  · rintro ⟨ab, hmem, hbit⟩
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := hmem
    split at hbit
    · rename_i hh
      split at hbit
      · rename_i hadj
        simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hbit
        have hm : max a.val b.val * (max a.val b.val - 1) / 2 + min a.val b.val = x * (x - 1) / 2 + y := hbit.symm
        have hmn : min a.val b.val < max a.val b.val := by omega
        obtain ⟨h1, h2⟩ := tri_inj hmn hy hm
        rcases le_total a.val b.val with hle | hle
        · rw [max_eq_right hle] at h1; rw [min_eq_left hle] at h2
          have e1 : (⟨x, hh.1⟩ : Fin m) = b := Fin.ext h1.symm
          have e2 : (⟨y, hh.2⟩ : Fin m) = a := Fin.ext h2.symm
          rw [e1, e2] at hadj; exact hadj.symm
        · rw [max_eq_left hle] at h1; rw [min_eq_right hle] at h2
          have e1 : (⟨x, hh.1⟩ : Fin m) = a := Fin.ext h1.symm
          have e2 : (⟨y, hh.2⟩ : Fin m) = b := Fin.ext h2.symm
          rw [e1, e2] at hadj; exact hadj
      · simp at hbit
    · simp at hbit
  · intro hadj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨(b.val, a.val), ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨b.val, b.isLt, a.val, hlt, rfl⟩
      · simp only [b.isLt, a.isLt, and_self, dif_pos, Fin.eta, hadj.symm, if_true]
        simp [max_eq_right hlt.le, min_eq_left hlt.le]
    · refine ⟨(a.val, b.val), ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨a.val, a.isLt, b.val, hlt, rfl⟩
      · simp only [b.isLt, a.isLt, and_self, dif_pos, Fin.eta, hadj, if_true]
        simp [max_eq_left hlt.le, min_eq_right hlt.le]

/-- Relabel a graph by an equivalence. -/
def relab {m : ℕ} (H : SimpleGraph (Fin m)) (σ : Fin m ≃ Fin m) : SimpleGraph (Fin m) := H.map σ.toEmbedding

theorem relab_adj {m : ℕ} (H : SimpleGraph (Fin m)) (σ : Fin m ≃ Fin m) (a b : Fin m) :
    (relab H σ).Adj (σ a) (σ b) ↔ H.Adj a b := by
  simp only [relab]; exact SimpleGraph.map_adj_apply

theorem relab_adj' {m : ℕ} (H : SimpleGraph (Fin m)) (σ : Fin m ≃ Fin m) (a b : Fin m) :
    (relab H σ).Adj a b ↔ H.Adj (σ.symm a) (σ.symm b) := by
  have := relab_adj H σ (σ.symm a) (σ.symm b)
  simpa using this

def iso (m : ℕ) : SimpleGraph (Fin m) ≃ SimpleGraph (Fin m) := Equiv.refl _

theorem maxTF_relab {m : ℕ} {H : SimpleGraph (Fin m)} (σ : Fin m ≃ Fin m)
    (hm : Maximal (fun D : SimpleGraph (Fin m) => D.CliqueFree 3) H) :
    Maximal (fun D : SimpleGraph (Fin m) => D.CliqueFree 3) (relab H σ) := by
  have iso1 : H ≃g relab H σ := { toEquiv := σ, map_rel_iff' := fun {a b} => relab_adj H σ a b }
  constructor
  · exact hm.1.comap ⟨iso1.symm.toEmbedding.toCopy⟩
  · intro D hD hle
    have iso2 : D ≃g relab D σ.symm :=
      { toEquiv := σ.symm, map_rel_iff' := fun {a b} => relab_adj D σ.symm a b }
    have hD' : (relab D σ.symm).CliqueFree 3 := hD.comap ⟨iso2.symm.toEmbedding.toCopy⟩
    have hle' : H ≤ relab D σ.symm := by
      intro a b h
      rw [relab_adj', Equiv.symm_symm]
      exact hle ((relab_adj H σ a b).mpr h)
    have h3 := hm.2 hD' hle'
    intro a b h
    rw [relab_adj']
    apply h3
    rw [relab_adj', Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h

theorem avoid_relab {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)} (σ : Fin m ≃ Fin m)
    (hav : ¬ G ⊑ Hᶜ) : ¬ G ⊑ (relab H σ)ᶜ := by
  rintro ⟨c⟩
  apply hav
  let φ : (relab H σ)ᶜ →g Hᶜ :=
    { toFun := σ.symm
      map_rel' := fun {a b} h => by
        simp only [SimpleGraph.compl_adj] at h ⊢
        refine ⟨fun e => h.1 (σ.symm.injective e), fun e => h.2 ?_⟩
        rw [relab_adj']; exact e }
  exact ⟨(φ.comp c.toHom).toCopy (σ.symm.injective.comp c.injective)⟩

/-- Template copies in code form versus `G ⊑ Hᶜ`. -/
theorem avoid_code {TN TM m : ℕ} {G : SimpleGraph (Fin TN)}
    (hG : ∀ i j : Fin TN, G.Adj i j → (i < j ∧ TM.testBit (i.val * TN + j.val) = false) ∨
      (j < i ∧ TM.testBit (j.val * TN + i.val) = false))
    {H : SimpleGraph (Fin m)} (hav : ¬ G ⊑ Hᶜ) :
    ¬∃ f : Fin TN ↪ Fin m, ∀ i j : Fin TN, i < j → TM.testBit (i.val * TN + j.val) = false →
      edge (gcode H) (f i) (f j) = false := by
  rintro ⟨f, hf⟩
  apply hav
  let φ : G →g Hᶜ :=
    { toFun := f
      map_rel' := fun {a b} h => by
        simp only [SimpleGraph.compl_adj]
        refine ⟨f.injective.ne h.ne, fun e => ?_⟩
        rcases hG a b h with ⟨hab, hb⟩ | ⟨hab, hb⟩
        · have := hf a b hab hb; have h' := (gcode_edge H (f a) (f b)).mpr e; simp [h'] at this
        · have := hf b a hab hb; have h' := (gcode_edge H (f b) (f a)).mpr e.symm; simp [h'] at this }
  exact ⟨φ.toCopy f.injective⟩

theorem cn_code {m : ℕ} {H : SimpleGraph (Fin m)}
    (hm : Maximal (fun D : SimpleGraph (Fin m) => D.CliqueFree 3) H) :
    ∀ a < m, ∀ b < m, a ≠ b → edge (gcode H) a b = false →
      ∃ z < m, edge (gcode H) a z = true ∧ edge (gcode H) b z = true := by
  classical
  intro a ha b hb hab hn
  have hn' : ¬ H.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro h; have := (gcode_edge H ⟨a, ha⟩ ⟨b, hb⟩).mpr h; simp_all
  obtain ⟨z, h1, h2⟩ := BBHFinite.saturation_witness hm (fun e => hab (congrArg Fin.val e)) hn'
  exact ⟨z.val, z.isLt, (gcode_edge H ⟨a, ha⟩ z).mpr h1, (gcode_edge H ⟨b, hb⟩ z).mpr h2⟩

/-- The canonical chain: every maximal avoider has a chain of canonical one-vertex extensions. -/
theorem chain_exists {TN TM : ℕ} (G : SimpleGraph (Fin TN))
    (hG : ∀ i j : Fin TN, G.Adj i j → (i < j ∧ TM.testBit (i.val * TN + j.val) = false) ∨
      (j < i ∧ TM.testBit (j.val * TN + i.val) = false)) :
    ∀ (k : ℕ) (H : SimpleGraph (Fin k)), Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) H →
      ¬ G ⊑ Hᶜ → ∃ Q : ℕ → ℕ, (∀ j < k, STc TN TM j (Q j) (Q (j + 1))) ∧
        ∃ e : Fin k ≃ Fin k, ∀ a b : Fin k, H.Adj a b ↔ edge (Q k) (e a) (e b) = true := by
  classical
  intro k
  induction k with
  | zero =>
    intro H _ _
    exact ⟨fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero _), Equiv.refl _, fun a => Fin.elim0 a⟩
  | succ k ih =>
    intro H hm hav
    -- a vertex with the least invariant
    obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ
      (fun v : Fin (k + 1) => invR (edge (gcode H)) (k + 1) v.val) Finset.univ_nonempty
    let σ : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap v 0
    let H1 := relab H σ
    have hm1 := maxTF_relab σ hm
    have hav1 := avoid_relab σ hav
    obtain ⟨P, S, hP, noP, -, mem, old⟩ := BBHFinite.saturated_parent G H1 hm1 hav1
    obtain ⟨Q, hQ, e, he⟩ := ih P hP noP
    -- move the old vertices of H1 by e
    let τ : Fin (k + 1) ≃ Fin (k + 1) := liftE e
    let H2 := relab H1 τ
    have hm2 := maxTF_relab τ hm1
    have hav2 := avoid_relab τ hav1
    let q := gcode H2
    refine ⟨fun j => if j ≤ k then Q j else q, fun j hj => ?_, σ.trans τ, fun a b => ?_⟩
    · by_cases hjk : j < k
      · simp only [show j ≤ k by omega, show j + 1 ≤ k by omega, if_true]
        exact hQ j hjk
      have hj : j = k := by omega
      subst hj
      simp only [le_refl, if_true, show ¬ j + 1 ≤ j by omega, if_false]
      refine ⟨⟨cn_code hm2, avoid_code hG hav2⟩, fun u hu => ?_, fun a ha b hb => ?_⟩
      · -- canonical: invariants of H2 are those of H moved by σ.trans τ
        let ρ : Fin (j + 1) ≃ Fin (j + 1) := σ.trans τ
        let φ : ℕ → ℕ := fun n => if h : n < j + 1 then (ρ.symm ⟨n, h⟩).val else n
        have hb : ∀ n < j + 1, φ n < j + 1 := by intro n hn; simp only [φ, dif_pos hn]; exact (ρ.symm _).isLt
        have hi : ∀ n < j + 1, ∀ m < j + 1, φ n = φ m → n = m := by
          intro n hn m hm h
          simp only [φ, hn, hm, dif_pos] at h
          have := ρ.symm.injective (Fin.ext h)
          simpa using this
        have hR : ∀ a < j + 1, ∀ b < j + 1, edge q a b = edge (gcode H) (φ a) (φ b) := by
          intro a ha b hb'
          simp only [φ, dif_pos ha, dif_pos hb', q]
          have h1 := gcode_edge H2 ⟨a, ha⟩ ⟨b, hb'⟩
          have h2 := gcode_edge H (ρ.symm ⟨a, ha⟩) (ρ.symm ⟨b, hb'⟩)
          simp only [Fin.val_mk] at h1
          apply Bool.eq_iff_iff.mpr
          rw [h1, h2]
          simp only [H2, H1, relab_adj', ρ, Equiv.symm_trans_apply]
        rw [invR_perm hb hi hR 0 (by omega), invR_perm hb hi hR u (by omega)]
        have h0 : φ 0 = v.val := by
          simp only [φ, Nat.zero_lt_succ, dif_pos, ρ, Equiv.symm_trans_apply]
          have : (⟨0, Nat.zero_lt_succ j⟩ : Fin (j + 1)) = 0 := rfl
          rw [this, show τ.symm 0 = 0 from liftE_symm_zero e]
          simp [σ]
        rw [h0]
        have := hv ⟨φ u, hb u (by omega)⟩ (Finset.mem_univ _)
        simpa using this
      · -- the structure relation
        have e1 : ∀ x y : Fin j, H2.Adj x.succ y.succ ↔ P.Adj (e.symm x) (e.symm y) ∧
            ¬(H2.Adj 0 x.succ ∧ H2.Adj 0 y.succ) := by
          intro x y
          simp only [H2, relab_adj', τ, liftE_symm_succ, liftE_symm_zero]
          rw [old, mem, mem]
        have e2 : ∀ x y : Fin j, P.Adj (e.symm x) (e.symm y) ↔ edge (Q j) x y = true := by
          intro x y; rw [he]; simp
        apply Bool.eq_iff_iff.mpr
        have hq : ∀ x y : Fin (j + 1), edge q x y = true ↔ H2.Adj x y := fun x y => gcode_edge H2 x y
        have ha' := hq (⟨a, ha⟩ : Fin j).succ (⟨b, hb⟩ : Fin j).succ
        have h0a := hq 0 (⟨a, ha⟩ : Fin j).succ
        have h0b := hq 0 (⟨b, hb⟩ : Fin j).succ
        simp only [Fin.val_succ, Fin.val_zero] at ha' h0a h0b
        rw [ha', e1, e2, ← h0a, ← h0b]
        cases edge (Q j) a b <;> cases edge q 0 (a + 1) <;> cases edge q 0 (b + 1) <;> simp
    · -- H is isomorphic to the top of the chain
      simp only [le_refl, show ¬ k + 1 ≤ k by omega, if_false, q]
      rw [gcode_edge]
      simp only [H2, H1, relab_adj', Equiv.trans_apply, Equiv.symm_apply_apply]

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
def unpackT (k cnt N : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range cnt).map (fun t =>
    let w := k + 10 + 4 * (k + 1)
    let e := (N >>> (w * t)) % 2 ^ w
    (e % 2 ^ k, (e >>> k) % 1024, e >>> (k + 10)))
def unpackN (k cnt N : ℕ) : List (ℕ × ℕ) :=
  (List.range cnt).map (fun t => let e := (N >>> ((k + 4) * t)) % 2 ^ (k + 4); (e % 2 ^ k, e >>> k))
end E1182BP
namespace E1182BP
open SimpleGraph

abbrev G0 : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun i j => i < j ∧ (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false

theorem hG0 : ∀ i j : Fin 9, i < j → (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → G0.Adj i j := by
  intro i j h hb
  simp only [G0, SimpleGraph.fromRel_adj]
  exact ⟨ne_of_lt h, Or.inl ⟨h, hb⟩⟩

theorem hes0 : ∀ i j : Fin 9, G0.Adj i j → (i.val, j.val) ∈ ([(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] : List (ℕ × ℕ)) ∨
    (j.val, i.val) ∈ ([(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] : List (ℕ × ℕ)) := by
  intro i j h
  simp only [G0, SimpleGraph.fromRel_adj] at h
  revert i j h
  decide

end E1182BP

open SimpleGraph in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  show ∀ P : SimpleGraph (Fin 16), Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) P →
    (¬∃ f : Fin 9 ↪ Fin 16, ∀ i j, i<j → (2251801971660822 : ℕ).testBit (i.val*9+j.val)=false → ¬P.Adj (f i) (f j)) →
    ∃ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 : ℕ, E1182BP.STc 9 2251801971660822 0 q0 q1 ∧ E1182BP.STc 9 2251801971660822 1 q1 q2 ∧ E1182BP.STc 9 2251801971660822 2 q2 q3 ∧ E1182BP.STc 9 2251801971660822 3 q3 q4 ∧ E1182BP.STc 9 2251801971660822 4 q4 q5 ∧ E1182BP.STc 9 2251801971660822 5 q5 q6 ∧ E1182BP.STc 9 2251801971660822 6 q6 q7 ∧ E1182BP.STc 9 2251801971660822 7 q7 q8 ∧ E1182BP.STc 9 2251801971660822 8 q8 q9 ∧ E1182BP.STc 9 2251801971660822 9 q9 q10 ∧ E1182BP.STc 9 2251801971660822 10 q10 q11 ∧ E1182BP.STc 9 2251801971660822 11 q11 q12 ∧ E1182BP.STc 9 2251801971660822 12 q12 q13 ∧ E1182BP.STc 9 2251801971660822 13 q13 q14 ∧ E1182BP.STc 9 2251801971660822 14 q14 q15 ∧ E1182BP.STc 9 2251801971660822 15 q15 q16 ∧
      ∃ e : Fin 16 ≃ Fin 16, ∀ i j, P.Adj i j ↔ E1182BP.edge q16 (e i) (e j) = true
  intro P hm hav
  have hG : ∀ i j : Fin 9, E1182BP.G0.Adj i j → (i < j ∧ (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false) ∨
      (j < i ∧ (2251801971660822 : ℕ).testBit (j.val * 9 + i.val) = false) := by
    intro i j h
    simp only [E1182BP.G0, SimpleGraph.fromRel_adj] at h
    exact h.2
  have hav' : ¬ E1182BP.G0 ⊑ Pᶜ := by
    rintro ⟨c⟩
    apply hav
    refine ⟨c.toEmbedding, fun i j hij hb hadj => ?_⟩
    have := c.toHom.map_adj (E1182BP.hG0 i j hij hb)
    rw [SimpleGraph.compl_adj] at this
    exact this.2 hadj
  obtain ⟨Q, hQ, e, he⟩ := E1182BP.chain_exists E1182BP.G0 hG 16 P hm hav'
  exact ⟨Q 0, Q 1, Q 2, Q 3, Q 4, Q 5, Q 6, Q 7, Q 8, Q 9, Q 10, Q 11, Q 12, Q 13, Q 14, Q 15, Q 16, hQ 0 (by norm_num), hQ 1 (by norm_num), hQ 2 (by norm_num), hQ 3 (by norm_num), hQ 4 (by norm_num), hQ 5 (by norm_num), hQ 6 (by norm_num), hQ 7 (by norm_num), hQ 8 (by norm_num), hQ 9 (by norm_num), hQ 10 (by norm_num), hQ 11 (by norm_num), hQ 12 (by norm_num), hQ 13 (by norm_num), hQ 14 (by norm_num), hQ 15 (by norm_num), e, he⟩
