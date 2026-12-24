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

namespace E1182BP
open SimpleGraph

def Y_0 : List ℕ := [0]
def Y_1 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0_0 : okD 0 0 9 (unpackP 0 0x0) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_1 (unpackT 0 1 0x0)
    (unpackN 0 0 0x0) [] 0 = true := by
  decide +kernel

theorem cert_0 : ∀ x ∈ Y_0, ∀ s < 2 ^ 0, Good4 9 0 G0 Y_1 x s := by
  intro x hx s hs
  simp only [Y_0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_0_0 s hs

theorem z_0 : ∀ p q : ℕ, (∃ x ∈ Y_0, ISOc 0 p x) → STc 9 2251801971660822 0 p q →
    ∃ c ∈ Y_1, ISOc 1 q c :=
  zlemma G0 hG0 _ _ cert_0

def Y_2 : List ℕ := [1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1_0 : okD 0 1 9 (unpackP 0 0x0) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_2 (unpackT 1 1 0x8001)
    (unpackN 1 0 0x0) [] 0 = true := by
  decide +kernel

theorem cert_1 : ∀ x ∈ Y_1, ∀ s < 2 ^ 1, Good4 9 1 G0 Y_2 x s := by
  intro x hx s hs
  simp only [Y_1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_1_0 s hs

theorem z_1 : ∀ p q : ℕ, (∃ x ∈ Y_1, ISOc 1 p x) → STc 9 2251801971660822 1 p q →
    ∃ c ∈ Y_2, ISOc 2 q c :=
  zlemma G0 hG0 _ _ cert_1

def Y_3 : List ℕ := [6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2_0 : okD 1 2 9 (unpackP 0 0x0) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_3 (unpackT 2 1 0x120001)
    (unpackN 2 1 0x7) [(unpackP 1 0x10)] 1 = true := by
  decide +kernel

theorem cert_2 : ∀ x ∈ Y_2, ∀ s < 2 ^ 2, Good4 9 2 G0 Y_3 x s := by
  intro x hx s hs
  simp only [Y_2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_2_0 s hs

theorem z_2 : ∀ p q : ℕ, (∃ x ∈ Y_2, ISOc 2 p x) → STc 9 2251801971660822 2 p q →
    ∃ c ∈ Y_3, ISOc 3 q c :=
  zlemma G0 hG0 _ _ cert_2

def Y_4 : List ℕ := [51, 56]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3_0 : okD 6 3 9 (unpackP 1 0x21) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_4 (unpackT 3 2 0xc8400186420003)
    (unpackN 3 1 0xf) [(unpackP 1 0x10)] 0 = true := by
  decide +kernel

theorem cert_3 : ∀ x ∈ Y_3, ∀ s < 2 ^ 3, Good4 9 3 G0 Y_4 x s := by
  intro x hx s hs
  simp only [Y_3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_3_0 s hs

theorem z_3 : ∀ p q : ℕ, (∃ x ∈ Y_3, ISOc 3 p x) → STc 9 2251801971660822 3 p q →
    ∃ c ∈ Y_4, ISOc 4 q c :=
  zlemma G0 hG0 _ _ cert_3

def Y_5 : List ℕ := [787, 504, 960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4_0 : okD 51 4 9 (unpackP 1 0x41) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_5 (unpackT 4 2 0x2431000590c840003)
    (unpackN 4 1 0x1f) [(unpackP 1 0x21), (unpackP 2 0x3210)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4_1 : okD 56 4 9 (unpackP 1 0x21) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_5 (unpackT 4 1 0x10c840028)
    (unpackN 4 2 0x1f17) [(unpackP 1 0x21), (unpackP 1 0x10)] 1 = true := by
  decide +kernel

theorem cert_4 : ∀ x ∈ Y_4, ∀ s < 2 ^ 4, Good4 9 4 G0 Y_5 x s := by
  intro x hx s hs
  simp only [Y_4, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_4_0 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_4_1 s hs

theorem z_4 : ∀ p q : ℕ, (∃ x ∈ Y_4, ISOc 4 p x) → STc 9 2251801971660822 4 p q →
    ∃ c ∈ Y_5, ISOc 5 q c :=
  zlemma G0 hG0 _ _ cert_4

def Y_6 : List ℕ := [15169, 31744, 15243, 16320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5_0 : okD 787 5 9 (unpackP 1 0x41) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_6 (unpackT 5 0 0x0)
    (unpackN 5 2 0x7e86) [(unpackP 2 0x4321), (unpackP 2 0x3210)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5_1 : okD 504 5 9 (unpackP 2 0x5421) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_6 (unpackT 5 3 0xa8642001e150c840004aa19080047)
    (unpackN 5 2 0x7e6b) [(unpackP 1 0x43), (unpackP 1 0x21), (unpackP 1 0x10)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5_2 : okD 960 5 9 (unpackP 1 0x21) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_6 (unpackT 5 1 0x2a19080030)
    (unpackN 5 2 0x7e2f) [(unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 2 = true := by
  decide +kernel

theorem cert_5 : ∀ x ∈ Y_5, ∀ s < 2 ^ 5, Good4 9 5 G0 Y_6 x s := by
  intro x hx s hs
  simp only [Y_5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_5_0 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_5_1 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_5_2 s hs

theorem z_5 : ∀ p q : ℕ, (∃ x ∈ Y_5, ISOc 5 p x) → STc 9 2251801971660822 5 p q →
    ∃ c ∈ Y_6, ISOc 6 q c :=
  zlemma G0 hG0 _ _ cert_5

def Y_7 : List ℕ := [946323, 514624, 1012737, 2064384, 1047552, 507840]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6_0 : okD 15169 6 9 (unpackP 2 0x6131) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_7 (unpackT 6 1 0x56214300052)
    (unpackN 6 3 0x7f1c08d) [(unpackP 1 0x32), (unpackP 2 0x5410)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6_1 : okD 31744 6 9 (unpackP 1 0x21) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_7 (unpackT 6 1 0x654321000e0)
    (unpackN 6 2 0x1fc5f) [(unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6_2 : okD 15243 6 9 (unpackP 1 0x51) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_7 (unpackT 6 2 0x3265410014e65432100003)
    (unpackN 6 3 0x7f15c47) [(unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 3 0x534210)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6_3 : okD 16320 6 9 (unpackP 2 0x6521) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_7 (unpackT 6 2 0x6543210013065432100091)
    (unpackN 6 4 0x1fd1714c4f) [(unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 5 = true := by
  decide +kernel

theorem cert_6 : ∀ x ∈ Y_6, ∀ s < 2 ^ 6, Good4 9 6 G0 Y_7 x s := by
  intro x hx s hs
  simp only [Y_6, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_6_0 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_6_1 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_6_2 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_6_3 s hs

theorem z_6 : ∀ p q : ℕ, (∃ x ∈ Y_6, ISOc 6 p x) → STc 9 2251801971660822 6 p q →
    ∃ c ∈ Y_7, ISOc 7 q c :=
  zlemma G0 hG0 _ _ cert_6

def Y_8 : List ℕ := [57925920, 127797387, 63927297, 60117131, 266338304, 66980864, 132022273, 134184960, 66059264, 63928395]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_0 : okD 946323 7 9 (unpackP 2 0x6241) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_8 (unpackT 7 2 0x10945d8c0035286a4ec200006)
    (unpackN 7 3 0x3fc4e099) [(unpackP 1 0x65), (unpackP 1 0x43), (unpackP 3 0x645321)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_1 : okD 514624 7 9 (unpackP 3 0x752161) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_8 (unpackT 7 0 0x0)
    (unpackN 7 4 0x1fe5404b28f) [(unpackP 1 0x21), (unpackP 3 0x543210)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_2 : okD 1012737 7 9 (unpackP 2 0x7131) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_8 (unpackT 7 1 0xce864a2002a2)
    (unpackN 7 3 0x3fc7011d) [(unpackP 1 0x43), (unpackP 1 0x32), (unpackP 2 0x6510)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_3 : okD 2064384 7 9 (unpackP 1 0x21) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_8 (unpackT 7 1 0xeca864200240)
    (unpackN 7 2 0x7f8bf) [(unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_4 : okD 1047552 7 9 (unpackP 2 0x7621) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_8 (unpackT 7 2 0x1d950c84007c0eca864200321)
    (unpackN 7 5 0xff55e89c5189f) [(unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_5 : okD 507840 7 9 (unpackP 2 0x6521) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_8 (unpackT 7 4 0x7654321002383b0aa1900024dd950c8400222eca86420048f)
    (unpackN 7 5 0xff56e2cc58a97) [(unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 6 = true := by
  decide +kernel

theorem cert_7 : ∀ x ∈ Y_7, ∀ s < 2 ^ 7, Good4 9 7 G0 Y_8 x s := by
  intro x hx s hs
  simp only [Y_7, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_7_0 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_7_1 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_7_2 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_7_3 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_7_4 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_7_5 s hs

theorem z_7 : ∀ p q : ℕ, (∃ x ∈ Y_7, ISOc 7 p x) → STc 9 2251801971660822 7 p q →
    ∃ c ∈ Y_8, ISOc 8 q c :=
  zlemma G0 hG0 _ _ cert_7

def Y_9 : List ℕ := [16221241363, 4154330304, 8530063360, 14931206656, 68451041280, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 34357641216, 17076617216, 17171578880, 34085011457, 17045618688, 8387558400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8_0 : okD 57925920 8 9 (unpackP 2 0x8331) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_9 (unpackT 8 1 0x21d950c84003c0)
    (unpackN 8 4 0x1ff15811b50f) [(unpackP 1 0x43), (unpackP 1 0x10), (unpackP 3 0x765432)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8_1 : okD 127797387 8 9 (unpackP 3 0x537151) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_9 (unpackT 8 2 0x86321074501951d8c952040010e)
    (unpackN 8 4 0x1ff2c114613c) [(unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x32), (unpackP 3 0x534210)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8_2 : okD 63927297 8 9 (unpackP 4 0x76327131) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_9 (unpackT 8 2 0x867542310001159610c9c400222)
    (unpackN 8 6 0x1ff1e01c124d11e11d) [(unpackP 1 0x76), (unpackP 1 0x43), (unpackP 1 0x32)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8_3 : okD 60117131 8 9 (unpackP 1 0x51) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_9 (unpackT 8 0 0x0)
    (unpackN 8 4 0x1ff23911950e) [(unpackP 3 0x765421), (unpackP 4 0x75634210)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8_4 : okD 266338304 8 9 (unpackP 1 0x21) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_9 (unpackT 8 1 0x21d950c8400480)
    (unpackN 8 2 0x1ff17f) [(unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8_5 : okD 66980864 8 9 (unpackP 4 0x86716331) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_9 (unpackT 8 1 0x21d8c855000ba0)
    (unpackN 8 5 0x1ff1c034313c61f) [(unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x10)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8_6 : okD 132022273 8 9 (unpackP 2 0x8131) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_9 (unpackT 8 1 0x1e150c98400c42)
    (unpackN 8 3 0x1ff1c023d) [(unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 2 0x7610)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8_7 : okD 134184960 8 9 (unpackP 2 0x8721) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_9 (unpackT 8 2 0x87654321002b021d950c8400d41)
    (unpackN 8 6 0x1ff65f54f14714313f) [(unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8_8 : okD 66059264 8 9 (unpackP 2 0x7621) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_9 (unpackT 8 3 0x21d950c8400ee087632154001c8e1d950c8400921)
    (unpackN 8 8 0x1ff66f16716316162f62711f) [(unpackP 1 0x76), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8_9 : okD 63928395 8 9 (unpackP 1 0x61) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 0 0x0) Y_9 (unpackT 8 3 0x10ca1d94400f1e4328765100141e1d950c8400803)
    (unpackN 8 5 0x1ff16f12f12710f) [(unpackP 1 0x76), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 4 0x74635210)] 9 = true := by
  decide +kernel

theorem cert_8 : ∀ x ∈ Y_8, ∀ s < 2 ^ 8, Good4 9 8 G0 Y_9 x s := by
  intro x hx s hs
  simp only [Y_8, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_8_0 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_8_1 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_8_2 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_8_3 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_8_4 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_8_5 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_8_6 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_8_7 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_8_8 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_8_9 s hs

theorem z_8 : ∀ p q : ℕ, (∃ x ∈ Y_8, ISOc 8 p x) → STc 9 2251801971660822 8 p q →
    ∃ c ∈ Y_9, ISOc 9 q c :=
  zlemma G0 hG0 _ _ cert_8

def Y_10 : List ℕ := [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2141996208128, 19115143757857, 4277147303937, 8141638991891, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 4362873176064, 4382864965632, 7670745022464, 17591917608960, 8140821373451, 4277380481025, 20072748419211, 4346403651584, 8692541981696, 4277382578177, 8692739080193, 8761731186688, 17522661261313, 8795025571840, 8793960218624, 4346372653056, 4277382612043]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_0 : okD 16221241363 9 9 (unpackP 4 0x43917351) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 1 0x33ca0929c000d11)
    (unpackN 9 13 0x3c01a11ccd2623131818b3098844c42308f046c233) [(unpackP 1 0x54), (unpackP 3 0x763210)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_1 : okD 4154330304 9 9 (unpackP 3 0x319571) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 3 0x130cea6482001d41a1e4550c800428cc3b2a19080120f)
    (unpackN 9 4 0x398115447821d) [(unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x10), (unpackP 4 0x75643120)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_2 : okD 8530063360 9 9 (unpackP 4 0x96836131) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 1 0x4c3b2a190801d80)
    (unpackN 9 6 0x6c029c131a8bcc4e21f) [(unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x10)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_3 : okD 14931206656 9 9 (unpackP 2 0x9441) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 1 0x4c3b2a190801f80)
    (unpackN 9 3 0xac106ec1f) [(unpackP 1 0x54), (unpackP 1 0x21), (unpackP 1 0x10), (unpackP 3 0x876543)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_4 : okD 68451041280 9 9 (unpackP 1 0x21) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 2 0x102437865213548976) Y_10 (unpackT 9 0 0x0)
    (unpackN 9 1 0x2ff) [(unpackP 1 0x76), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_5 : okD 8116958209 9 9 (unpackP 3 0x863181) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 3 0x12f0ca8264000290ca61951c400a3121b4293c8800226)
    (unpackN 9 4 0x1f00ab045c41d) [(unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 3 0x867510)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_6 : okD 4086633664 9 9 (unpackP 3 0x419571) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 1 0x142ba498b002706)
    (unpackN 9 4 0x79810e1838a0f) [(unpackP 3 0x765421), (unpackP 3 0x653210)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_7 : okD 16773514304 9 9 (unpackP 5 0x8752817521) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 4 0x98754321600530330e68204ca02a4a61d50c85800741cc3b29082181670)
    (unpackN 9 6 0x7802d014b221c47ca0f) [(unpackP 1 0x87), (unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x21)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_8 : okD 16233924755 9 9 (unpackP 2 0x7241) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 2 0x1520c9e58040224aa1bb14c0801806)
    (unpackN 9 4 0x16c8964478239) [(unpackP 1 0x87), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 4 0x85746321)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_9 : okD 16775020545 9 9 (unpackP 4 0x87328131) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 2 0x1e259508c400842c3caa1930801a42)
    (unpackN 9 6 0x78038124e8a3447c23d) [(unpackP 1 0x87), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_10 : okD 34357641216 9 9 (unpackP 2 0x9821) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 2 0x261d950c84010c04c3b2a190803281)
    (unpackN 9 6 0x1d7ec9f5478a1c50627f) [(unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_11 : okD 17076617216 9 9 (unpackP 3 0x972181) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 0 0x0)
    (unpackN 9 3 0x150049c23f) [(unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 4 0x76534210)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_12 : okD 17171578880 9 9 (unpackP 4 0x97817331) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 1 0x4c3b2a190803740)
    (unpackN 9 4 0x1c01a0c4f8e3f) [(unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x10)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_13 : okD 34085011457 9 9 (unpackP 2 0x9131) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 1 0x44b2a1938803482)
    (unpackN 9 2 0x70047d) [(unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 2 0x8710)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_14 : okD 17045618688 9 9 (unpackP 2 0x8721) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 3 0x130eca864200c70261d0c859401521cc3b2a190802e41)
    (unpackN 9 9 0xedf1678b1c5862c172fb93c48e23f) [(unpackP 1 0x87), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9_15 : okD 8387558400 9 9 (unpackP 2 0x7621) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_10 (unpackT 9 5 0x4c3b2a1908039e09876543210048c330e6ca84200888e61d950c8401610cc3b2a190803a1f)
    (unpackN 9 9 0xcef1738b8c5c2c6f633898d85ec27) [(unpackP 1 0x87), (unpackP 1 0x76), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 10 = true := by
  decide +kernel

theorem cert_9 : ∀ x ∈ Y_9, ∀ s < 2 ^ 9, Good4 9 9 G0 Y_10 x s := by
  intro x hx s hs
  simp only [Y_9, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_0 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_1 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_2 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_3 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_4 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_5 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_6 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_7 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_8 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_9 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_10 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_11 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_12 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_13 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_14 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_9_15 s hs

theorem z_9 : ∀ p q : ℕ, (∃ x ∈ Y_9, ISOc 9 p x) → STc 9 2251801971660822 9 p q →
    ∃ c ∈ Y_10, ISOc 10 q c :=
  zlemma G0 hG0 _ _ cert_9

def Y_11 : List ℕ := [16216422964312896, 1097769268600832, 548181394510336, 2079709988519968, 33778794198908961, 7474671440114307, 4300635019149345, 2117293422282827, 17485535040021746, 539959685722880, 4371415897802755, 3983689165845249, 1095009688454144, 2088571737145378, 3626182422323200, 1660720287367168, 2224910120484864, 2187855526953985, 2089557274923264, 2783812118904960, 1097781918090240, 7005507837231112, 2225184465584128, 2222913928429568, 2230329106235392, 1105884292908032, 3878387695222920, 2222632524316672, 4440897366261824, 8672534329294867, 4159897539182643, 8319792966635456, 1106375850487808, 2220978314772480, 8143472524288000, 2233724458729472, 7297406967742464, 2247624159526912, 4214389649711616, 4495317034598400, 4485800215445504, 8989606800261120, 4371416900207765, 8883846724520011, 4441923425174528, 4441923353837569, 4477181249978368, 8954302171217920, 4371416900241555, 4441923622273025, 8954353171824641, 4477176986468352, 2220961814249472]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_0 : okD 4000346439713 10 9 (unpackP 3 0xa75191) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 2 0x9768a14532001190576a43918020044a)
    (unpackN 10 5 0x7c016c0cc21168835) [(unpackP 1 0x54), (unpackP 3 0x987632), (unpackP 3 0x978610), (unpackP 3 0x873120)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_1 : okD 1866082771232 10 9 (unpackP 4 0x71a3a731) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 2 0x872a354916002445a987652143001c0f)
    (unpackN 10 12 0x1d0059a866058a1620982156051a2194859213481b) [(unpackP 1 0x43), (unpackP 5 0x9876543210)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_2 : okD 20963438015233 10 9 (unpackP 3 0x83a731) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 2 0x3a92765418004981378249561a000815)
    (unpackN 10 10 0x1f005c015c047210fc83d507c81d105c40f) [(unpackP 1 0x54), (unpackP 1 0x32), (unpackP 5 0x9876534210), (unpackP 3 0x978610)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_3 : okD 2176647089152 10 9 (unpackP 4 0xa8328172) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 3 0xa869715403204380a769832105403d81986a753240104c62)
    (unpackN 10 13 0x7813a8068129804ac223447e71b9c6c119843e50ba01f) [(unpackP 1 0x32), (unpackP 4 0x87654321)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_4 : okD 27226439286803 10 9 (unpackP 7 0x53a19391714151) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 1 0x2a89761543001688)
    (unpackN 10 8 0x2904a31170058c130908610f0436) [(unpackP 1 0x54), (unpackP 3 0x873210)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_5 : okD 2141996208128 10 9 (unpackP 7 0x43a68586519361) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 2 0xa9876132540042608a9543217600160c)
    (unpackN 10 9 0x1b807a80e1366414a8626146370ad81f) [(unpackP 1 0x10), (unpackP 3 0x876532)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_6 : okD 19115143757857 10 9 (unpackP 5 0x9741955181) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 1 0x879a12546300504a)
    (unpackN 10 7 0x7302701142146591610d8835) [(unpackP 5 0x9876543210), (unpackP 4 0x98543120)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_7 : okD 4277147303937 10 9 (unpackP 4 0xa1a77331) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 1 0x9a78104365205d42)
    (unpackN 10 11 0xb4016c85b016485902608532544844e113483d) [(unpackP 1 0x54), (unpackP 1 0x32), (unpackP 5 0x9876534210)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_8 : okD 8141638991891 10 9 (unpackP 4 0x43819351) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 2 0x9a82103765406106a896534217006891)
    (unpackN 10 14 0x1e0070c2c105822430cf343c4cb342c4493120c47c11d8473) [(unpackP 1 0x65), (unpackP 1 0x54), (unpackP 3 0x983210)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_9 : okD 2094048417867 10 9 (unpackP 1 0x61) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 1 0x654329a871002c0b)
    (unpackN 10 4 0x12acc3a10ad81e) [(unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x21), (unpackP 4 0x86754231), (unpackP 4 0x64539210)] 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_10 : okD 7933641765632 10 9 (unpackP 5 0x9893518531) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 5 0xa987654321008b808a96574321003990a985437610200d14a675439810203511a93654872100780f)
    (unpackN 10 11 0x70c16c093534d2531145450d13c207330dcc17) [(unpackP 1 0x98), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x10)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_11 : okD 7105820778496 10 9 (unpackP 5 0x9886946141) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 3 0x98a7610432506528a89765421030552198a7621543008ce0)
    (unpackN 10 11 0x13801c611a054ad929948cd1b146506750bd01f) [(unpackP 1 0x98), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x21), (unpackP 1 0x10)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_12 : okD 4107987063072 10 9 (unpackP 2 0xa331) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 1 0xa987654321009b00)
    (unpackN 10 5 0x538317c43b307c40f) [(unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x10), (unpackP 4 0x98756432)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_13 : okD 4362873176064 10 9 (unpackP 4 0xa8738131) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 1 0xa879654321009e40)
    (unpackN 10 7 0x780160e09f123c48711f043f) [(unpackP 1 0x87), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x10)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_14 : okD 4382864965632 10 9 (unpackP 4 0xa7947141) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 2 0x102348657213548976) Y_11 (unpackT 10 0 0x0)
    (unpackN 10 6 0x1b00538131d85f513c43f) [(unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x21), (unpackP 1 0x10)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_15 : okD 7670745022464 10 9 (unpackP 2 0xa551) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 2 0x213548976213407856) Y_11 (unpackT 10 0 0x0)
    (unpackN 10 2 0x51bdc3f) [(unpackP 1 0x65), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10), (unpackP 3 0x987654)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_16 : okD 17591917608960 10 9 (unpackP 2 0xa921) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 2 0x21463a758215387064) Y_11 (unpackT 10 0 0x0)
    (unpackN 10 1 0x4ff) [(unpackP 1 0x98), (unpackP 1 0x76), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_17 : okD 8140821373451 10 9 (unpackP 5 0x8452814251) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 4 0xa9146508723020b1a943265781000092a984327651002891765432a98100800e)
    (unpackN 10 11 0x7881e045b256c4592564458a12c848a11d8471) [(unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x21)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_18 : okD 4277380481025 10 9 (unpackP 3 0x973191) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 3 0xa89765413200194487a95432610084c2879a432561003046)
    (unpackN 10 6 0x1f0055c153045e113883d) [(unpackP 1 0x98), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 3 0x978610)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_19 : okD 20072748419211 10 9 (unpackP 1 0x51) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 0 0x0)
    (unpackN 10 2 0x10f140e) [(unpackP 4 0x98765432), (unpackP 3 0x978632), (unpackP 4 0x87956421), (unpackP 4 0x98534210)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_20 : okD 4346403651584 10 9 (unpackP 3 0x219781) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 1 0xa987325410605903)
    (unpackN 10 7 0xb402518942945c5071139c3f) [(unpackP 1 0x98), (unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 4 0x76534210)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_21 : okD 8692541981696 10 9 (unpackP 5 0x9891628621) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 4 0xa98653210740bb01a984521037606d229a86532107407103a9876321054090e0)
    (unpackN 10 8 0x1e005a014b8526643c90711f981f) [(unpackP 1 0x98), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_22 : okD 4277382578177 10 9 (unpackP 4 0x87328131) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 2 0x879a432561004485876a543291009442)
    (unpackN 10 9 0x7c01e0619d1634585827448d10f843d) [(unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_23 : okD 8692739080193 10 9 (unpackP 4 0x98329131) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x213548976) Y_11 (unpackT 10 2 0x89a765423100750598a654327100a082)
    (unpackN 10 7 0x7801c0493d247450d11f847d) [(unpackP 1 0x98), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_24 : okD 8761731186688 10 9 (unpackP 2 0x9821) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x21354a768) Y_11 (unpackT 10 3 0xa98765432100a780a98543217600bc83a98765432100c881)
    (unpackN 10 8 0x161c58316060bf827d48f121c47f) [(unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_25 : okD 17522661261313 10 9 (unpackP 2 0xa131) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 2 0x213548976430258176) Y_11 (unpackT 10 0 0x0)
    (unpackN 10 1 0x8fd) [(unpackP 1 0x76), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 2 0x9810)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_26 : okD 8795025571840 10 9 (unpackP 4 0xa8918331) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 3 0x435602871213548976435608217) Y_11 (unpackT 10 0 0x0)
    (unpackN 10 2 0x13f207f) [(unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x10)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_27 : okD 8793960218624 10 9 (unpackP 4 0xa8918441) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 3 0x102437965213548976546718320) Y_11 (unpackT 10 0 0x0)
    (unpackN 10 2 0x13e047f) [(unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x21), (unpackP 1 0x10)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_28 : okD 4346372653056 10 9 (unpackP 2 0x8721) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x425673a91) Y_11 (unpackT 10 5 0xa98765432100cfc0a98765432100b4c1a98176543200ac47a98743216500b043a98765432100c441)
    (unpackN 10 10 0x171c5c31705cdf733c4c7130dc5f713c43f) [(unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10_29 : okD 4277382612043 10 9 (unpackP 1 0x71) [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    (unpackF 9 1 0x8192a6753) Y_11 (unpackT 10 4 0xa981765320407c475432a9876100d03ea98743265100a807a98765432100c003)
    (unpackN 10 6 0x137c4cf117c44f107c40f) [(unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 5 0x9584736210)] 14 = true := by
  decide +kernel

theorem cert_10 : ∀ x ∈ Y_10, ∀ s < 2 ^ 10, Good4 9 10 G0 Y_11 x s := by
  intro x hx s hs
  simp only [Y_10, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_0 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_1 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_2 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_3 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_4 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_5 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_6 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_7 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_8 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_9 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_10 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_11 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_12 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_13 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_14 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_15 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_16 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_17 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_18 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_19 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_20 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_21 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_22 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_23 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_24 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_25 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_26 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_27 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_28 s hs
  · exact soundD G0 [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] hes0 _ _ _ _ _ _ _ ok_10_29 s hs

theorem z_10 : ∀ p q : ℕ, (∃ x ∈ Y_10, ISOc 10 p x) → STc 9 2251801971660822 10 p q →
    ∃ c ∈ Y_11, ISOc 11 q c :=
  zlemma G0 hG0 _ _ cert_10

end E1182BP

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  show ∀ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : ℕ, (∃ x ∈ ((List.range 1).map (fun t => (0x0 >>> (0 * t)) % 2 ^ 0)), E1182BP.ISOc 0 q0 x) →
    E1182BP.STc 9 2251801971660822 0 q0 q1 → E1182BP.STc 9 2251801971660822 1 q1 q2 → E1182BP.STc 9 2251801971660822 2 q2 q3 → E1182BP.STc 9 2251801971660822 3 q3 q4 → E1182BP.STc 9 2251801971660822 4 q4 q5 → E1182BP.STc 9 2251801971660822 5 q5 q6 → E1182BP.STc 9 2251801971660822 6 q6 q7 → E1182BP.STc 9 2251801971660822 7 q7 q8 → E1182BP.STc 9 2251801971660822 8 q8 q9 → E1182BP.STc 9 2251801971660822 9 q9 q10 → E1182BP.STc 9 2251801971660822 10 q10 q11 →
    ∃ c ∈ ((List.range 53).map (fun t => (0x7e3f3f7ff80001fcfefffc000007f3fbf400000047e3f3f7d000008f87c7cf8108933f9fc7e04100003f9fe3f80000007e3f3efd000008fc7e7e3e084003f1f9f808210963e1f1f3e021254ff7fff80000000fefcfc06000001ff0ef1e0000003be3dc381088003fe19e3cf000019ecf3f61800000fdf1f01c7000073b9c7cc3180003f1fbe7c0c00003ee3e338e70003b1d9d80c31f803b1d9e7c8000ccf67cfe00000098fc6f8fe0000400fcaf1ec280000371d7e038002201f6e5e038820007ec78f61c00000fcb74f62400001f9f2c86860000c71bc730e000403e66d4544c40013c7b988f001001db1c3dc7044003e2ebe7c0820087e78b416380000bccd5259980003387f98cb180003b5c5c03d801103e3e7cf8184001c4e49d34066023e1f1e4f04200c0f58b94a159803e1f0060c4a4f20f0b5594a410963d1d9e7a800084d471648001941f801a2652ac0210ec6f86e34004007ca45b52b48001f33529a67000399cc03250bb40 >>> (55 * t)) % 2 ^ 55)), E1182BP.ISOc 11 q11 c
  intro q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 hx s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  have hY : ((List.range 1).map (fun t => (0x0 >>> (0 * t)) % 2 ^ 0)) = E1182BP.Y_0 := by decide +kernel
  rw [hY] at hx
  obtain ⟨c1, h1, i1⟩ := E1182BP.z_0 _ _ hx s0
  obtain ⟨c2, h2, i2⟩ := E1182BP.z_1 _ _ ⟨c1, h1, i1⟩ s1
  obtain ⟨c3, h3, i3⟩ := E1182BP.z_2 _ _ ⟨c2, h2, i2⟩ s2
  obtain ⟨c4, h4, i4⟩ := E1182BP.z_3 _ _ ⟨c3, h3, i3⟩ s3
  obtain ⟨c5, h5, i5⟩ := E1182BP.z_4 _ _ ⟨c4, h4, i4⟩ s4
  obtain ⟨c6, h6, i6⟩ := E1182BP.z_5 _ _ ⟨c5, h5, i5⟩ s5
  obtain ⟨c7, h7, i7⟩ := E1182BP.z_6 _ _ ⟨c6, h6, i6⟩ s6
  obtain ⟨c8, h8, i8⟩ := E1182BP.z_7 _ _ ⟨c7, h7, i7⟩ s7
  obtain ⟨c9, h9, i9⟩ := E1182BP.z_8 _ _ ⟨c8, h8, i8⟩ s8
  obtain ⟨c10, h10, i10⟩ := E1182BP.z_9 _ _ ⟨c9, h9, i9⟩ s9
  obtain ⟨c11, h11, i11⟩ := E1182BP.z_10 _ _ ⟨c10, h10, i10⟩ s10
  exact ⟨c11, (by decide +kernel : ∀ l ∈ E1182BP.Y_11, l ∈ ((List.range 53).map (fun t => (0x7e3f3f7ff80001fcfefffc000007f3fbf400000047e3f3f7d000008f87c7cf8108933f9fc7e04100003f9fe3f80000007e3f3efd000008fc7e7e3e084003f1f9f808210963e1f1f3e021254ff7fff80000000fefcfc06000001ff0ef1e0000003be3dc381088003fe19e3cf000019ecf3f61800000fdf1f01c7000073b9c7cc3180003f1fbe7c0c00003ee3e338e70003b1d9d80c31f803b1d9e7c8000ccf67cfe00000098fc6f8fe0000400fcaf1ec280000371d7e038002201f6e5e038820007ec78f61c00000fcb74f62400001f9f2c86860000c71bc730e000403e66d4544c40013c7b988f001001db1c3dc7044003e2ebe7c0820087e78b416380000bccd5259980003387f98cb180003b5c5c03d801103e3e7cf8184001c4e49d34066023e1f1e4f04200c0f58b94a159803e1f0060c4a4f20f0b5594a410963d1d9e7a800084d471648001941f801a2652ac0210ec6f86e34004007ca45b52b48001f33529a67000399cc03250bb40 >>> (55 * t)) % 2 ^ 55))) c11 h11, i11⟩
