import OMAStatements.S_oeis_a219768

/-!
Proof of Barker's g.f. and recurrence for A219768 (n X 3 arrays of the minima of each element
and its horizontal and antidiagonal neighbours, over the sorted n X 3 0..1 arrays).

Rows. A row `(x, y, z)` has the code `4 x + 2 y + z < 8` (`rc`, inverse `za1`); the
lexicographic order of rows is the order of the codes (`rowle_iff`).

The filter. za `i` of the array of minima depends only on the rows `i - 1, i, i + 1` of `A`:
it is `G (zs1 A i) (A i) (zt1 A (i + 1))` (`zj1`), where a missing row is replaced by the
padding row `(1, 1, 1)`, which does not change any minimum. On codes, `G` is `gm` (`zi1`, a
finite check).

Sorted arrays. The rows are nondecreasing iff consecutive rows are. Two words `u, v` have the
comparison state `ps u v`: 0 if they are equal, 1 if `u` is lexicographically smaller, 2
otherwise; appending letters `a, b` changes it to `zh1 (ps u v) a b` (`zg1`). The columns
are nondecreasing iff the states of the column pairs (0, 1) and (1, 2) are at most 1; the column
state `cs A` packs these two states into `0..3`, with 4 for a violated pair, and adding a row `x`
at the bottom changes it to `zh (cs A) (rc x)` (`zu`). So `Fin.snoc A x` is sorted iff
`A` is sorted, the last row of `A` is at most `x`, and the new column state is at most 3
(`zn`).

The automaton. For an array `A` with `m + 1` rows let `P A` be its array of minima without the
last row, and let its tail `tl A` be the code of (row above the last row, last row, column state).
Adding a row `x` to `A` appends the letter `G (row above, last row, x)` to `P A` (`zl1`), and
the last row of the array of minima of `A` is `G (row above, last row, padding)` (`zm1`). Let
`T(β)` be the set of zz of the sorted arrays `A` with `P A = β`. The reachable sets `T(β)` are
the 24 lists `zz s` of a deterministic automaton (`zr1`, state 24 is dead; `run` reads a word):
* soundness: `tl A ∈ zz (run m (P A))` for every sorted `A` (`sound`);
* completeness: every tail in `zz (run m β)` is the tail of a sorted `A` with `P A = β`
  (`complete`).
Both are inductions on the number of rows whose steps are finite checks on codes (`chk_init_a`,
`chk_init_b`, `chk_fwd`, `chk_bwd`, by `decide +kernel`). Hence an array `B` with `m + 1` rows is
an array of minima iff its last row is `G (p, b, padding)` for a tail `(p, b, f)` in the state
reached by its first `m` rows (`mem_image_iff`), and `a (m + 1) = Sum_s N m s * w s`, where
`N m s` counts the words of length `m` leading to the live state `s` and `w s` is the number of
possible last rows (`zm`).

Counting. `N (m + 1) = zp1 (N m)` (`N_succ`) for the 24 x 24 transfer counts `cnt`. Tables
`nv m` (`m ≤ 4`) and `K j` (`j ≤ 4`) satisfy `nv 0 = N 0`, `zp1 (nv m) = nv (m + 1)`, `K 0 = nv 4`,
`zp1 (K j) = K j + K (j + 1)` and `K 5 = 0` (finite checks). By induction with Pascal's rule
`N (k + 4) = Sum_{j < 5} C(k, j) K j`, hence
`a (k + 5) = 56 + 45 k + 25 C(k, 2) + 8 C(k, 3) + C(k, 4)`, while
`a 1, ..., a 4 = 3, 6, 14, 29`. So `24 a(n) = n^4 + 6 n^3 - 25 n^2 + 138 n - 96` for `n ≥ 2`
(`zc`). The recurrence for `n > 6` follows by substituting it (all of `n - 5, ..., n` are at
least 2), and the generating function by comparing coefficients (the coefficients of x^0..x^6 from
the values `0, 3, 6, 14, 29, 56, 101`, the higher ones vanish as fifth differences of a
polynomial of degree 4).
-/

namespace OMA.Helpers

open OMA.S_oeis_a219768 Finset

/-- A row of an n X 3 array. -/
abbrev za := Fin 3 → Fin 2

/-- The padding row `(1, 1, 1)`. -/
def zq1 : za := fun _ => 1

/-- The code `4 x + 2 y + z` of the row `(x, y, z)`. -/
def rc (r : za) : ℕ := 4 * (r 0).val + 2 * (r 1).val + (r 2).val

/-- The row with code `c < 8`. -/
def za1 (c : ℕ) : za :=
  fun j => ⟨(if j.val = 0 then c / 4 else if j.val = 1 then c / 2 else c) % 2,
    Nat.mod_lt _ (by norm_num)⟩

lemma zn1 (r : za) : rc r < 8 := by
  unfold rc
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  omega

lemma zj (r : za) : za1 (rc r) = r := by
  funext j
  apply Fin.ext
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  fin_cases j <;> (simp [za1, rc]; try omega)

lemma rc_rowOf (c : ℕ) (hc : c < 8) : rc (za1 c) = c := by
  unfold rc za1
  simp
  omega

lemma rc_inj {r s : za} (h : rc r = rc s) : r = s := by
  rw [← zj r, ← zj s, h]

lemma zt : rc zq1 = 7 := rfl

/-- The minimum filter on one row, from the row above `p`, the row `c` and the row below `q`. -/
def G (p c q : za) : za :=
  ![c 0 ⊓ c 1 ⊓ p 1, c 0 ⊓ c 1 ⊓ c 2 ⊓ p 2 ⊓ q 0, c 1 ⊓ c 2 ⊓ q 1]

/-- The function `G` on codes. -/
def gm (p c q : ℕ) : ℕ :=
  4 * min (min (c / 4) (c / 2 % 2)) (p / 2 % 2) +
    2 * min (min (min (min (c / 4) (c / 2 % 2)) (c % 2)) (p % 2)) (q / 4) +
    min (min (c / 2 % 2) (c % 2)) (q / 2 % 2)

lemma gm_check : ∀ a < 8, ∀ b < 8, ∀ c < 8, rc (G (za1 a) (za1 b) (za1 c)) = gm a b c := by
  decide +kernel

lemma zi1 (p c q : za) : rc (G p c q) = gm (rc p) (rc c) (rc q) := by
  have := gm_check (rc p) (zn1 p) (rc c) (zn1 c) (rc q) (zn1 q)
  rwa [zj, zj, zj] at this

lemma zl {k : ℕ} (x y : Fin k → Fin 2) :
    toLex x < toLex y ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := Iff.rfl

lemma row_eq_iff (r s : za) : r = s ↔ r 0 = s 0 ∧ r 1 = s 1 ∧ r 2 = s 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2

lemma rowlt_iff (r s : za) : toLex r < toLex s ↔
    r 0 < s 0 ∨ (r 0 = s 0 ∧ r 1 < s 1) ∨ (r 0 = s 0 ∧ r 1 = s 1 ∧ r 2 < s 2) := by
  rw [zl]
  constructor
  · rintro ⟨i, hi, hlt⟩
    fin_cases i
    · exact Or.inl hlt
    · exact Or.inr (Or.inl ⟨hi 0 (by decide), hlt⟩)
    · exact Or.inr (Or.inr ⟨hi 0 (by decide), hi 1 (by decide), hlt⟩)
  · rintro (h | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
    · refine ⟨1, fun j hj => ?_, h1⟩
      fin_cases j
      · exact h0
      · exact absurd hj (lt_irrefl _)
      · exact absurd hj (by decide)
    · refine ⟨2, fun j hj => ?_, h2⟩
      fin_cases j
      · exact h0
      · exact h1
      · exact absurd hj (lt_irrefl _)

lemma zs {k : ℕ} (x y : Fin k → Fin 2) :
    toLex x ≤ toLex y ↔ toLex x < toLex y ∨ x = y := by
  rw [le_iff_lt_or_eq, toLex_inj]
  exact Iff.rfl

lemma lexlt_irrefl {k : ℕ} (x : Fin k → Fin 2) : ¬ (toLex x < toLex x) := lt_irrefl _

lemma rowle_iff (r s : za) : toLex r ≤ toLex s ↔ rc r ≤ rc s := by
  rw [zs, rowlt_iff, row_eq_iff]
  unfold rc
  simp only [Fin.lt_def, Fin.ext_iff]
  have := (r 0).isLt
  have := (r 1).isLt
  have := (r 2).isLt
  have := (s 0).isLt
  have := (s 1).isLt
  have := (s 2).isLt
  omega

lemma zp {k : ℕ} (u v : Fin k → Fin 2) (a b : Fin 2) :
    toLex (Fin.snoc u a : Fin (k + 1) → Fin 2) < toLex (Fin.snoc v b : Fin (k + 1) → Fin 2) ↔
      toLex u < toLex v ∨ (u = v ∧ a < b) := by
  rw [zl, zl]
  constructor
  · rintro ⟨i, hi, hlt⟩
    cases i using Fin.lastCases with
    | last =>
      refine Or.inr ⟨funext fun j => ?_, by simpa using hlt⟩
      simpa using hi j.castSucc (Fin.castSucc_lt_last j)
    | cast i =>
      refine Or.inl ⟨i, fun j hj => ?_, by simpa using hlt⟩
      simpa using hi j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
  · rintro (⟨i, hi, hlt⟩ | ⟨rfl, h⟩)
    · refine ⟨i.castSucc, fun j hj => ?_, by simpa using hlt⟩
      cases j using Fin.lastCases with
      | last => exact absurd hj (not_lt.mpr (Fin.le_last _))
      | cast j => simpa using hi j (Fin.castSucc_lt_castSucc_iff.mp hj)
    · refine ⟨Fin.last k, fun j hj => ?_, by simpa using h⟩
      cases j using Fin.lastCases with
      | last => exact absurd hj (lt_irrefl _)
      | cast j => simp

/-! ### Column states -/

/-- The comparison state of two words: 0 if they are equal, 1 if the first one is
lexicographically smaller, 2 otherwise. -/
noncomputable def ps {m : ℕ} (u v : Fin m → Fin 2) : ℕ := by
  classical
  exact if u = v then 0 else if toLex u < toLex v then 1 else 2

/-- The comparison state after appending the letters `a` and `b` to words in state `f`. -/
def zh1 (f a b : ℕ) : ℕ :=
  if f = 0 then (if a = b then 0 else if a < b then 1 else 2) else f

lemma zg1 {m : ℕ} (u v : Fin m → Fin 2) (a b : Fin 2) :
    ps (Fin.snoc u a : Fin (m + 1) → Fin 2) (Fin.snoc v b) = zh1 (ps u v) a.val b.val := by
  classical
  unfold ps zh1
  by_cases huv : u = v
  · subst huv
    simp only [Fin.snoc_inj, true_and, zp, lexlt_irrefl, false_or, if_true]
    by_cases h1 : a = b
    · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (Fin.ext h))]
      by_cases h2 : a < b
      · rw [if_pos h2, if_pos (show a.val < b.val from h2)]
      · rw [if_neg h2, if_neg (show ¬ a.val < b.val from h2)]
  · simp only [Fin.snoc_inj, huv, false_and, if_false, zp, or_false]
    split_ifs <;> simp_all

lemma ps_lt {m : ℕ} (u v : Fin m → Fin 2) : ps u v < 3 := by
  unfold ps
  split_ifs <;> norm_num

lemma zo {m : ℕ} (u v : Fin m → Fin 2) : toLex u ≤ toLex v ↔ ps u v ≤ 1 := by
  classical
  rw [zs]
  unfold ps
  split_ifs with ha hb
  · exact ⟨fun _ => by norm_num, fun _ => Or.inr ha⟩
  · exact ⟨fun _ => by norm_num, fun _ => Or.inl hb⟩
  · constructor
    · rintro (h | h)
      · exact absurd h hb
      · exact absurd h ha
    · intro h
      omega

lemma zf1 (u v : Fin 0 → Fin 2) : ps u v = 0 := by
  unfold ps
  rw [if_pos (funext fun i => Fin.elim0 i)]

/-- The two comparison states of the column pairs (0, 1) and (1, 2), packed into `0..3`, or 4 if
one of them is 2. -/
def zo1 (a b : ℕ) : ℕ := if a ≤ 1 ∧ b ≤ 1 then a + 2 * b else 4

/-- The column state of `A`. -/
noncomputable def cs {n : ℕ} (A : Fin n → za) : ℕ :=
  zo1 (ps (fun i => A i 0) (fun i => A i 1)) (ps (fun i => A i 1) (fun i => A i 2))

/-- The column state after adding a row with code `x` to an array with column state `f`. -/
def zh (f x : ℕ) : ℕ :=
  if f < 4 then zo1 (zh1 (f % 2) (x / 4) (x / 2 % 2)) (zh1 (f / 2) (x / 2 % 2) (x % 2))
  else 4

lemma fstep_check : ∀ p < 3, ∀ q < 3, ∀ a < 2, ∀ b < 2, ∀ c < 2,
    zo1 (zh1 p a b) (zh1 q b c) = zh (zo1 p q) (4 * a + 2 * b + c) := by
  decide +kernel

lemma col_snoc {m : ℕ} (A : Fin m → za) (x : za) (j : Fin 3) :
    (fun i => (Fin.snoc A x : Fin (m + 1) → za) i j) = Fin.snoc (fun i => A i j) (x j) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simp

lemma zu {m : ℕ} (A : Fin m → za) (x : za) :
    cs (Fin.snoc A x : Fin (m + 1) → za) = zh (cs A) (rc x) := by
  unfold cs
  rw [col_snoc A x 0, col_snoc A x 1, col_snoc A x 2, zg1, zg1]
  exact fstep_check _ (ps_lt _ _) _ (ps_lt _ _) _ (x 0).isLt _ (x 1).isLt _ (x 2).isLt

lemma mono3_iff {α : Type*} [Preorder α] (f : Fin 3 → α) :
    Monotone f ↔ f 0 ≤ f 1 ∧ f 1 ≤ f 2 := by
  rw [Fin.monotone_iff_le_succ]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1

lemma zg {n : ℕ} (A : Fin n → za) :
    Monotone (fun j => toLex (fun i => A i j)) ↔ cs A ≤ 3 := by
  rw [mono3_iff]
  show toLex (fun i => A i 0) ≤ toLex (fun i => A i 1) ∧
      toLex (fun i => A i 1) ≤ toLex (fun i => A i 2) ↔ cs A ≤ 3
  rw [zo, zo]
  unfold cs zo1
  split_ifs with h
  · exact ⟨fun _ => by omega, fun _ => h⟩
  · exact ⟨fun h' => absurd h' h, fun h' => absurd h' (by norm_num)⟩

lemma rowsMono_snoc {m : ℕ} (A : Fin (m + 1) → za) (x : za) :
    Monotone (fun i => toLex ((Fin.snoc A x : Fin (m + 2) → za) i)) ↔
      Monotone (fun i => toLex (A i)) ∧ toLex (A (Fin.last m)) ≤ toLex x := by
  rw [Fin.monotone_iff_le_succ, Fin.monotone_iff_le_succ, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc]

lemma zn {m : ℕ} (A : Fin (m + 1) → za) (x : za) :
    Sorted (Fin.snoc A x : Fin (m + 2) → za) ↔
      Sorted A ∧ rc (A (Fin.last m)) ≤ rc x ∧ zh (cs A) (rc x) ≤ 3 := by
  unfold Sorted
  rw [rowsMono_snoc, zg, zg, zu, rowle_iff]
  have : zh (cs A) (rc x) ≤ 3 → cs A ≤ 3 := by
    unfold zh
    split_ifs <;> omega
  tauto

lemma cs_zero (A : Fin 0 → za) : cs A = 0 := by
  unfold cs
  rw [zf1, zf1]
  rfl

lemma zb1 (A : Fin 1 → za) : cs A = zh 0 (rc (A 0)) := by
  have h := zu (Fin.init A) (A (Fin.last 0))
  rw [Fin.snoc_init_self, cs_zero] at h
  exact h

lemma zr (A : Fin 1 → za) : Sorted A ↔ cs A ≤ 3 := by
  unfold Sorted
  rw [zg]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i j _ => ?_, h⟩
    rw [Subsingleton.elim i j]

/-! ### The filter -/

/-- za `k` of `A`, or the padding row `(1, 1, 1)` if there is no such row. -/
def zt1 {n : ℕ} (A : Fin n → za) (k : ℕ) : za := if h : k < n then A ⟨k, h⟩ else zq1

/-- The row above row `i`, or the padding row if `i` is the first row. -/
def zs1 {n : ℕ} (A : Fin n → za) (i : Fin n) : za :=
  if i.val = 0 then zq1 else zt1 A (i.val - 1)

/-- The array of minima. -/
noncomputable def M {n : ℕ} (A : Fin n → za) : Fin n → za := fun i j => minNbr A (i, j)

lemma le_topR (v : Fin 2) (j : Fin 3) : v ≤ zq1 j := Fin.le_last v

lemma zb {n : ℕ} (p q : Fin n × Fin 3) : IsNbr p q ↔
    (((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = 0) ∨ ((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = 1) ∨
     ((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = -1) ∨ ((q.1 : ℤ) - p.1 = -1 ∧ (q.2 : ℤ) - p.2 = 1) ∨
     ((q.1 : ℤ) - p.1 = 1 ∧ (q.2 : ℤ) - p.2 = -1)) := by
  unfold IsNbr
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

lemma inf_le_cell {n : ℕ} (A : Fin n → za) (p q : Fin n × Fin 3) (h : IsNbr p q) :
    minNbr A p ≤ A q.1 q.2 := by
  classical
  unfold minNbr
  exact Finset.inf_le (f := fun q => A q.1 q.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

lemma le_minNbr {n : ℕ} (A : Fin n → za) (p : Fin n × Fin 3) (v : Fin 2)
    (h : ∀ q, IsNbr p q → v ≤ A q.1 q.2) : v ≤ minNbr A p := by
  classical
  unfold minNbr
  exact Finset.le_inf fun q hq => h q (Finset.mem_filter.mp hq).2

lemma prv_eq {n : ℕ} (A : Fin n → za) (i q : Fin n) (h : (q : ℤ) - i = -1) :
    zs1 A i = A q := by
  unfold zs1 zt1
  rw [if_neg (by omega), dif_pos (by omega)]
  congr 1
  exact Fin.ext (by simp only; omega)

lemma pad_eq {n : ℕ} (A : Fin n → za) (i q : Fin n) (h : (q : ℤ) - i = 1) :
    zt1 A (i.val + 1) = A q := by
  unfold zt1
  rw [dif_pos (by omega)]
  congr 1
  exact Fin.ext (by simp only; omega)

lemma minNbr_zero {n : ℕ} (A : Fin n → za) (i : Fin n) :
    minNbr A (i, 0) = A i 0 ⊓ A i 1 ⊓ zs1 A i 1 := by
  have hi := i.isLt
  apply le_antisymm
  · refine le_inf (le_inf ?_ ?_) ?_
    · exact inf_le_cell A (i, 0) (i, 0) (by rw [zb]; simp)
    · exact inf_le_cell A (i, 0) (i, 1) (by rw [zb]; simp)
    · unfold zs1
      split_ifs with h0
      · exact le_topR _ _
      · have h' : i.val - 1 < n := by omega
        unfold zt1
        rw [dif_pos h']
        exact inf_le_cell A (i, 0) (⟨i.val - 1, h'⟩, 1) (by rw [zb]; simp; omega)
  · apply le_minNbr
    rintro ⟨q1, q2⟩ hq
    rw [zb] at hq
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at hq
    show _ ≤ A q1 q2
    have h1 := q1.isLt
    have h2 := q2.isLt
    rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain rfl : q1 = i := Fin.ext (by omega)
      obtain rfl : q2 = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      simp
    · obtain rfl : q1 = i := Fin.ext (by omega)
      obtain rfl : q2 = 1 := Fin.ext (by rw [Fin.val_one]; omega)
      simp
    · omega
    · obtain rfl : q2 = 1 := Fin.ext (by rw [Fin.val_one]; omega)
      rw [prv_eq A i q1 ha]
      simp
    · omega

lemma minNbr_one {n : ℕ} (A : Fin n → za) (i : Fin n) :
    minNbr A (i, 1) = A i 0 ⊓ A i 1 ⊓ A i 2 ⊓ zs1 A i 2 ⊓ zt1 A (i.val + 1) 0 := by
  have hi := i.isLt
  apply le_antisymm
  · refine le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_
    · exact inf_le_cell A (i, 1) (i, 0) (by rw [zb]; simp)
    · exact inf_le_cell A (i, 1) (i, 1) (by rw [zb]; simp)
    · exact inf_le_cell A (i, 1) (i, 2) (by rw [zb]; simp)
    · unfold zs1
      split_ifs with h0
      · exact le_topR _ _
      · have h' : i.val - 1 < n := by omega
        unfold zt1
        rw [dif_pos h']
        exact inf_le_cell A (i, 1) (⟨i.val - 1, h'⟩, 2) (by rw [zb]; simp; omega)
    · unfold zt1
      split_ifs with h'
      · exact inf_le_cell A (i, 1) (⟨i.val + 1, h'⟩, 0) (by rw [zb]; simp)
      · exact le_topR _ _
  · apply le_minNbr
    rintro ⟨q1, q2⟩ hq
    rw [zb] at hq
    simp only [Fin.val_one, Nat.cast_one] at hq
    show _ ≤ A q1 q2
    have h1 := q1.isLt
    have h2 := q2.isLt
    rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain rfl : q1 = i := Fin.ext (by omega)
      obtain rfl : q2 = 1 := Fin.ext (by rw [Fin.val_one]; omega)
      simp
    · obtain rfl : q1 = i := Fin.ext (by omega)
      obtain rfl : q2 = 2 := Fin.ext (by rw [Fin.val_two]; omega)
      simp
    · obtain rfl : q1 = i := Fin.ext (by omega)
      obtain rfl : q2 = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      simp
    · obtain rfl : q2 = 2 := Fin.ext (by rw [Fin.val_two]; omega)
      rw [prv_eq A i q1 ha]
      simp
    · obtain rfl : q2 = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [pad_eq A i q1 ha]
      simp

lemma minNbr_two {n : ℕ} (A : Fin n → za) (i : Fin n) :
    minNbr A (i, 2) = A i 1 ⊓ A i 2 ⊓ zt1 A (i.val + 1) 1 := by
  have hi := i.isLt
  apply le_antisymm
  · refine le_inf (le_inf ?_ ?_) ?_
    · exact inf_le_cell A (i, 2) (i, 1) (by rw [zb]; simp)
    · exact inf_le_cell A (i, 2) (i, 2) (by rw [zb]; simp)
    · unfold zt1
      split_ifs with h'
      · exact inf_le_cell A (i, 2) (⟨i.val + 1, h'⟩, 1) (by rw [zb]; simp)
      · exact le_topR _ _
  · apply le_minNbr
    rintro ⟨q1, q2⟩ hq
    rw [zb] at hq
    simp only [Fin.val_two, Nat.cast_ofNat] at hq
    show _ ≤ A q1 q2
    have h1 := q1.isLt
    have h2 := q2.isLt
    rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain rfl : q1 = i := Fin.ext (by omega)
      obtain rfl : q2 = 2 := Fin.ext (by rw [Fin.val_two]; omega)
      simp
    · omega
    · obtain rfl : q1 = i := Fin.ext (by omega)
      obtain rfl : q2 = 1 := Fin.ext (by rw [Fin.val_one]; omega)
      simp
    · omega
    · obtain rfl : q2 = 1 := Fin.ext (by rw [Fin.val_one]; omega)
      rw [pad_eq A i q1 ha]
      simp

lemma zj1 {n : ℕ} (A : Fin n → za) (i : Fin n) :
    M A i = G (zs1 A i) (A i) (zt1 A (i.val + 1)) := by
  funext j
  fin_cases j
  · exact minNbr_zero A i
  · exact minNbr_one A i
  · exact minNbr_two A i

/-! ### Adding a row at the bottom -/

lemma pad_snoc_lt {m : ℕ} (A : Fin (m + 1) → za) (x : za) (k : ℕ) (hk : k < m + 1) :
    zt1 (Fin.snoc A x : Fin (m + 2) → za) k = zt1 A k := by
  unfold zt1
  rw [dif_pos (by omega), dif_pos hk]
  exact Fin.snoc_castSucc (α := fun _ => za) (i := ⟨k, hk⟩) (p := A) (x := x)

lemma pad_snoc_last {m : ℕ} (A : Fin (m + 1) → za) (x : za) :
    zt1 (Fin.snoc A x : Fin (m + 2) → za) (m + 1) = x := by
  unfold zt1
  rw [dif_pos (by omega)]
  exact Fin.snoc_last (α := fun _ => za) (p := A) (x := x)

lemma zk {m : ℕ} (A : Fin (m + 1) → za) (x : za) (i : Fin (m + 1)) :
    zs1 (Fin.snoc A x : Fin (m + 2) → za) i.castSucc = zs1 A i := by
  have hi := i.isLt
  unfold zs1
  simp only [Fin.val_castSucc]
  split_ifs with h
  · rfl
  · exact pad_snoc_lt A x _ (by omega)

lemma prv_snoc_last {m : ℕ} (A : Fin (m + 1) → za) (x : za) :
    zs1 (Fin.snoc A x : Fin (m + 2) → za) (Fin.last (m + 1)) = A (Fin.last m) := by
  unfold zs1
  simp only [Fin.val_last]
  rw [if_neg (by omega), show m + 1 - 1 = m by omega, pad_snoc_lt A x m (by omega)]
  unfold zt1
  rw [dif_pos (by omega)]
  rfl

/-- The array of minima without its last row. -/
noncomputable def P {m : ℕ} (A : Fin (m + 1) → za) : Fin m → za := Fin.init (M A)

lemma zl1 {m : ℕ} (A : Fin (m + 1) → za) (x : za) :
    P (Fin.snoc A x : Fin (m + 2) → za) =
      Fin.snoc (P A) (G (zs1 A (Fin.last m)) (A (Fin.last m)) x) := by
  funext i
  unfold P
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    show M (Fin.snoc A x : Fin (m + 2) → za) (Fin.last m).castSucc = _
    rw [zj1, zk, Fin.snoc_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pad_snoc_last]
  | cast i =>
    rw [Fin.snoc_castSucc]
    show M (Fin.snoc A x : Fin (m + 2) → za) i.castSucc.castSucc = M A i.castSucc
    have hi := i.isLt
    rw [zj1, zj1, zk, Fin.snoc_castSucc]
    simp only [Fin.val_castSucc]
    rw [pad_snoc_lt A x _ (by omega)]

lemma zm1 {m : ℕ} (A : Fin (m + 1) → za) :
    M A (Fin.last m) = G (zs1 A (Fin.last m)) (A (Fin.last m)) zq1 := by
  rw [zj1]
  congr 1
  unfold zt1
  rw [dif_neg (by simp)]

/-! ### The automaton -/

/-- The code of a tail: the row above the last row (`p`, the padding row 7 if there is none),
the last row (`b`) and the column state (`f`). -/
def tc (p b f : ℕ) : ℕ := 4 * (8 * p + b) + f

lemma zq (p b f : ℕ) (hb : b < 8) (hf : f ≤ 3) :
    tc p b f / 32 = p ∧ tc p b f / 4 % 8 = b ∧ tc p b f % 4 = f := by
  unfold tc
  omega

/-- The tail of an array with at least one row. -/
noncomputable def tl {m : ℕ} (A : Fin (m + 1) → za) : ℕ :=
  tc (rc (zs1 A (Fin.last m))) (rc (A (Fin.last m))) (cs A)

lemma zd1 {m : ℕ} (A : Fin (m + 1) → za) (x : za) :
    tl (Fin.snoc A x : Fin (m + 2) → za) =
      tc (rc (A (Fin.last m))) (rc x) (zh (cs A) (rc x)) := by
  unfold tl
  rw [prv_snoc_last, Fin.snoc_last, zu]

lemma zk1 (A : Fin 1 → za) : tl A = tc 7 (rc (A 0)) (zh 0 (rc (A 0))) := by
  unfold tl
  rw [zb1]
  have : zs1 A (Fin.last 0) = zq1 := by
    unfold zs1
    rw [if_pos (Fin.val_last 0)]
  rw [this, zt]
  rfl

lemma cs_le_of_sorted {n : ℕ} (A : Fin n → za) (h : Sorted A) : cs A ≤ 3 :=
  (zg A).mp h.2

/-- The zz of the 24 live states. -/
def TS : List (List ℕ) :=
  [[224, 230, 237, 252],
   [0, 6, 13, 28, 38, 43, 47, 58, 62, 113, 119],
   [109, 125],
   [252],
   [0, 6, 13, 28, 38, 43, 47, 58, 62, 75, 79, 83, 87, 91, 95, 113, 115, 119, 145, 151, 157, 183,
    187, 191, 218, 222],
   [109, 111, 123, 125, 127, 252],
   [254],
   [113, 119],
   [253],
   [0, 6, 13, 28, 38, 43, 47, 58, 62, 75, 79, 83, 87, 91, 95, 113, 115, 119, 145, 147, 151, 155,
    157, 159, 183, 187, 191, 218, 219, 222, 223],
   [109, 111, 123, 125, 127, 252, 253],
   [254, 255],
   [218, 219, 222, 223],
   [113, 115, 119],
   [109, 111, 123, 125, 127],
   [219, 223],
   [252, 253, 255],
   [145, 151, 157, 183, 187, 191],
   [109, 111, 123, 125, 127, 252, 253, 255],
   [145, 147, 151, 155, 157, 159, 183, 187, 191],
   [253, 255],
   [255],
   [145, 151, 157, 183, 187, 191, 219, 223],
   [145, 147, 151, 155, 157, 159, 183, 187, 191, 219, 223]]

/-- The zz of the state `s` (none for the dead state 24). -/
def zz (s : ℕ) : List ℕ := if s < 24 then TS.getD s [] else []

/-- The transitions of the 24 live states on the letters 0..7. -/
def TT : List (List ℕ) :=
  [[1, 2, 24, 24, 24, 24, 24, 3],
   [4, 5, 24, 6],
   [7, 2, 24, 24, 24, 24, 24, 8],
   [24, 24, 24, 24, 24, 24, 24, 3],
   [9, 10, 24, 11, 12, 11],
   [13, 14, 24, 24, 15, 24, 24, 16],
   [24, 24, 24, 24, 24, 24, 24, 6],
   [17],
   [24, 24, 24, 24, 24, 24, 24, 8],
   [9, 18, 24, 11, 12, 11],
   [13, 14, 24, 24, 15, 24, 24, 16],
   [24, 24, 24, 24, 24, 24, 24, 11],
   [24, 24, 24, 24, 12, 11],
   [19],
   [13, 14, 24, 24, 15, 24, 24, 20],
   [24, 24, 24, 24, 15, 21],
   [24, 24, 24, 24, 24, 24, 24, 16],
   [22, 8, 24, 21],
   [13, 14, 24, 24, 15, 24, 24, 16],
   [23, 20, 24, 21],
   [24, 24, 24, 24, 24, 24, 24, 20],
   [24, 24, 24, 24, 24, 24, 24, 21],
   [22, 8, 24, 21, 15, 21],
   [23, 20, 24, 21, 15, 21]]

/-- The transition of the automaton (24 is the dead state). -/
def zr1 (s g : ℕ) : ℕ := if s < 24 ∧ g < 8 then (TT.getD s []).getD g 24 else 24

/-- The automaton read on the word `β` of rows of the array of minima. -/
def run : (m : ℕ) → (Fin m → za) → ℕ
  | 0, _ => 0
  | m + 1, β => zr1 (run m (Fin.init β)) (rc (β (Fin.last m)))

lemma zc1 {m : ℕ} (β : Fin m → za) (γ : za) :
    run (m + 1) (Fin.snoc β γ) = zr1 (run m β) (rc γ) := by
  show zr1 (run m (Fin.init (Fin.snoc β γ : Fin (m + 1) → za)))
    (rc ((Fin.snoc β γ : Fin (m + 1) → za) (Fin.last m))) = _
  rw [Fin.init_snoc, Fin.snoc_last]

lemma chk_init_a : ∀ r < 8, zh 0 r ≤ 3 → tc 7 r (zh 0 r) ∈ zz 0 := by
  decide +kernel

lemma chk_init_b : ∀ t ∈ zz 0,
    t / 32 = 7 ∧ zh 0 (t / 4 % 8) ≤ 3 ∧ t % 4 = zh 0 (t / 4 % 8) := by
  decide +kernel

lemma chk_fwd : ∀ s < 24, ∀ t ∈ zz s, ∀ x < 8, t / 4 % 8 ≤ x → zh (t % 4) x ≤ 3 →
    tc (t / 4 % 8) x (zh (t % 4) x) ∈ zz (zr1 s (gm (t / 32) (t / 4 % 8) x)) := by
  decide +kernel

lemma chk_bwd : ∀ s < 24, ∀ g < 8, ∀ u ∈ zz (zr1 s g), ∃ t ∈ zz s,
    t / 4 % 8 ≤ u / 4 % 8 ∧ zh (t % 4) (u / 4 % 8) ≤ 3 ∧
      gm (t / 32) (t / 4 % 8) (u / 4 % 8) = g ∧
      u = tc (t / 4 % 8) (u / 4 % 8) (zh (t % 4) (u / 4 % 8)) := by
  decide +kernel

lemma lt24_of_mem {s t : ℕ} (h : t ∈ zz s) : s < 24 := by
  by_contra hs
  unfold zz at h
  rw [if_neg hs] at h
  exact absurd h List.not_mem_nil

lemma sound : ∀ (m : ℕ) (A : Fin (m + 1) → za), Sorted A → tl A ∈ zz (run m (P A)) := by
  intro m
  induction m with
  | zero =>
    intro A hA
    rw [zr, zb1] at hA
    rw [zk1]
    exact chk_init_a (rc (A 0)) (zn1 _) hA
  | succ m ih =>
    intro A hA
    obtain ⟨A0, x, rfl⟩ : ∃ (A0 : Fin (m + 1) → za) (x : za), A = Fin.snoc A0 x :=
      ⟨Fin.init A, A (Fin.last _), (Fin.snoc_init_self A).symm⟩
    rw [zn] at hA
    obtain ⟨hA0, hle, hf⟩ := hA
    have ih' := ih A0 hA0
    rw [zl1, zc1, zd1, zi1]
    have key := chk_fwd _ (lt24_of_mem ih') (tl A0) ih' (rc x) (zn1 x)
    obtain ⟨d1, d2, d3⟩ := zq (rc (zs1 A0 (Fin.last m))) (rc (A0 (Fin.last m))) (cs A0)
      (zn1 _) (cs_le_of_sorted A0 hA0)
    unfold tl at key
    rw [d1, d2, d3] at key
    exact key hle hf

lemma complete : ∀ (m : ℕ) (β : Fin m → za) (t : ℕ), t ∈ zz (run m β) →
    ∃ A : Fin (m + 1) → za, Sorted A ∧ P A = β ∧ tl A = t := by
  intro m
  induction m with
  | zero =>
    intro β t ht
    obtain ⟨h1, h2, h3⟩ := chk_init_b t ht
    have hr : t / 4 % 8 < 8 := Nat.mod_lt _ (by norm_num)
    refine ⟨fun _ => za1 (t / 4 % 8), ?_, ?_, ?_⟩
    · rw [zr, zb1, rc_rowOf _ hr]
      exact h2
    · funext i
      exact Fin.elim0 i
    · rw [zk1, rc_rowOf _ hr]
      unfold tc
      omega
  | succ m ih =>
    intro β u hu
    obtain ⟨β0, γ, rfl⟩ : ∃ (β0 : Fin m → za) (γ : za), β = Fin.snoc β0 γ :=
      ⟨Fin.init β, β (Fin.last _), (Fin.snoc_init_self β).symm⟩
    rw [zc1] at hu
    have hs : run m β0 < 24 := by
      by_contra h
      have : zr1 (run m β0) (rc γ) = 24 := by
        unfold zr1
        rw [if_neg (by omega)]
      rw [this] at hu
      exact absurd (lt24_of_mem hu) (lt_irrefl _)
    obtain ⟨t, ht, c1, c2, c3, c4⟩ := chk_bwd _ hs (rc γ) (zn1 γ) u hu
    obtain ⟨A0, hA0, hP, htl⟩ := ih β0 t ht
    obtain ⟨d1, d2, d3⟩ := zq (rc (zs1 A0 (Fin.last m))) (rc (A0 (Fin.last m))) (cs A0)
      (zn1 _) (cs_le_of_sorted A0 hA0)
    unfold tl at htl
    rw [htl] at d1 d2 d3
    have hx : u / 4 % 8 < 8 := Nat.mod_lt _ (by norm_num)
    refine ⟨Fin.snoc A0 (za1 (u / 4 % 8)), ?_, ?_, ?_⟩
    · rw [zn, rc_rowOf _ hx]
      refine ⟨hA0, ?_, ?_⟩
      · rw [← d2]
        exact c1
      · rw [← d3]
        exact c2
    · rw [zl1, hP]
      congr 1
      apply rc_inj
      rw [zi1, rc_rowOf _ hx, ← d1, ← d2]
      exact c3
    · rw [zd1, rc_rowOf _ hx, ← d2, ← d3]
      exact c4.symm

/-- The letter `g` (a row code) can end a word that leads to the state `s`. -/
def finOK (s g : ℕ) : Prop := ∃ t ∈ zz s, gm (t / 32) (t / 4 % 8) 7 = g

instance (s g : ℕ) : Decidable (finOK s g) := by
  unfold finOK
  infer_instance

lemma mem_image_iff (m : ℕ) [DecidablePred fun A : Fin (m + 1) → Fin 3 → Fin 2 => Sorted A]
    [DecidableEq (Fin (m + 1) → Fin 3 → Fin 2)] (B : Fin (m + 1) → za) :
    B ∈ (Finset.univ.filter (fun A : Fin (m + 1) → Fin 3 → Fin 2 => Sorted A)).image
      (fun A => fun i j => minNbr A (i, j)) ↔
      finOK (run m (Fin.init B)) (rc (B (Fin.last m))) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hA' := (Finset.mem_filter.mp hA).2
    refine ⟨tl A, sound m A hA', ?_⟩
    obtain ⟨d1, d2, d3⟩ := zq (rc (zs1 A (Fin.last m))) (rc (A (Fin.last m))) (cs A)
      (zn1 _) (cs_le_of_sorted A hA')
    unfold tl
    rw [d1, d2]
    show gm _ _ 7 = rc (M A (Fin.last m))
    rw [zm1, zi1, zt]
  · rintro ⟨t, ht, hg⟩
    obtain ⟨A, hA, hP, htl⟩ := complete m (Fin.init B) t ht
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, ?_⟩
    show M A = B
    obtain ⟨d1, d2, d3⟩ := zq (rc (zs1 A (Fin.last m))) (rc (A (Fin.last m))) (cs A)
      (zn1 _) (cs_le_of_sorted A hA)
    unfold tl at htl
    rw [htl] at d1 d2 d3
    rw [← Fin.snoc_init_self (M A), ← Fin.snoc_init_self B]
    congr 1
    apply rc_inj
    rw [zm1, zi1, zt, ← d1, ← d2]
    exact hg

/-! ### Counting -/

lemma card_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (I : Finset α) :
    I.card = ∑ x, if x ∈ I then 1 else 0 := by
  rw [← Finset.card_filter, Finset.filter_univ_mem]

lemma sum_snoc (m : ℕ) (F : (Fin m → za) → za → ℕ) :
    ∑ B : Fin (m + 1) → za, F (Fin.init B) (B (Fin.last m)) =
      ∑ β : Fin m → za, ∑ γ : za, F β γ := by
  calc ∑ B : Fin (m + 1) → za, F (Fin.init B) (B (Fin.last m))
      = ∑ p : za × (Fin m → za), F p.2 p.1 :=
        (Fintype.sum_equiv (Fin.snocEquiv (fun _ => za)) (fun p => F p.2 p.1) _
          (fun p => by
            rw [show (Fin.snocEquiv (fun _ => za)) p = Fin.snoc p.2 p.1 from rfl,
              Fin.init_snoc, Fin.snoc_last])).symm
    _ = ∑ γ : za, ∑ β : Fin m → za, F β γ := Fintype.sum_prod_type' (fun γ β => F β γ)
    _ = ∑ β : Fin m → za, ∑ γ : za, F β γ := Finset.sum_comm

lemma ze1 (F : ℕ → ℕ) : ∑ γ : za, F (rc γ) = ∑ c ∈ range 8, F c :=
  Finset.sum_nbij' rc za1 (fun γ _ => Finset.mem_range.mpr (zn1 γ))
    (fun _ _ => Finset.mem_univ _) (fun γ _ => zj γ)
    (fun c hc => rc_rowOf c (Finset.mem_range.mp hc)) (fun _ _ => rfl)

lemma zw {X : Type*} [Fintype X] (r : X → ℕ) (hr : ∀ x, r x < 25) (h : ℕ → ℕ) :
    ∑ x, h (r x) = ∑ s ∈ range 25, (∑ x, if r x = s then 1 else 0) * h s := by
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (hr x))]

lemma chk_tau : ∀ s < 24, ∀ g < 8, (TT.getD s []).getD g 24 < 25 := by
  decide +kernel

lemma tau_lt (s g : ℕ) : zr1 s g < 25 := by
  unfold zr1
  split_ifs with h
  · exact chk_tau s h.1 g h.2
  · norm_num

lemma run_lt : ∀ (m : ℕ) (β : Fin m → za), run m β < 25
  | 0, _ => by
    show 0 < 25
    norm_num
  | _ + 1, _ => tau_lt _ _

/-- The number of letters that can end a word leading to the state `s`. -/
def w (s : ℕ) : ℕ := ∑ c ∈ range 8, if finOK s c then 1 else 0

/-- The number of letters leading from the state `s` to the state `s'`. -/
def cnt (s s' : ℕ) : ℕ := ∑ c ∈ range 8, if zr1 s c = s' then 1 else 0

/-- The number of words of length `m` leading to the state `s`. -/
def N (m s : ℕ) : ℕ := ∑ β : Fin m → za, if run m β = s then 1 else 0

/-- One step of the counts of the live states. -/
def zp1 (f : ℕ → ℕ) (s' : ℕ) : ℕ := ∑ s ∈ range 24, f s * cnt s s'

/-- The number of arrays of minima from the counts of the live states. -/
def zy (f : ℕ → ℕ) : ℕ := ∑ s ∈ range 24, f s * w s

lemma w_dead : w 24 = 0 := by
  unfold w
  refine Finset.sum_eq_zero fun c _ => if_neg ?_
  rintro ⟨t, ht, -⟩
  exact absurd (lt24_of_mem ht) (lt_irrefl _)

lemma cnt_dead (s' : ℕ) (hs' : s' < 24) : cnt 24 s' = 0 := by
  unfold cnt
  refine Finset.sum_eq_zero fun c _ => if_neg ?_
  unfold zr1
  rw [if_neg (by omega)]
  omega

lemma zm (m : ℕ) : a (m + 1) = zy (N m) := by
  classical
  have h1 : a (m + 1) = ∑ B : Fin (m + 1) → za,
      if finOK (run m (Fin.init B)) (rc (B (Fin.last m))) then 1 else 0 := by
    unfold a
    rw [card_eq_sum]
    exact Finset.sum_congr rfl fun B _ => if_congr (mem_image_iff m B) rfl rfl
  have h2 : (∑ B : Fin (m + 1) → za,
      if finOK (run m (Fin.init B)) (rc (B (Fin.last m))) then 1 else 0) =
      ∑ β : Fin m → za, ∑ γ : za, if finOK (run m β) (rc γ) then 1 else 0 :=
    sum_snoc m (fun β γ => if finOK (run m β) (rc γ) then 1 else 0)
  have h3 : ∀ β : Fin m → za, (∑ γ : za, if finOK (run m β) (rc γ) then 1 else 0) =
      w (run m β) := fun β => ze1 (fun c => if finOK (run m β) c then 1 else 0)
  rw [h1, h2, Finset.sum_congr rfl (fun β _ => h3 β),
    zw (fun β : Fin m → za => run m β) (run_lt m) w, Finset.sum_range_succ, w_dead,
    mul_zero, add_zero]
  rfl

lemma N_zero (s : ℕ) : N 0 s = if s = 0 then 1 else 0 := by
  unfold N
  rw [Fintype.sum_unique]
  show (if 0 = s then 1 else 0) = _
  by_cases h : s = 0
  · subst h
    rfl
  · rw [if_neg (Ne.symm h), if_neg h]

lemma N_succ (m s' : ℕ) (hs' : s' < 24) : N (m + 1) s' = zp1 (N m) s' := by
  have h1 : N (m + 1) s' = ∑ β : Fin m → za, ∑ γ : za,
      if zr1 (run m β) (rc γ) = s' then 1 else 0 :=
    sum_snoc m (fun β γ => if zr1 (run m β) (rc γ) = s' then 1 else 0)
  have h3 : ∀ β : Fin m → za, (∑ γ : za, if zr1 (run m β) (rc γ) = s' then 1 else 0) =
      cnt (run m β) s' := fun β => ze1 (fun c => if zr1 (run m β) c = s' then 1 else 0)
  rw [h1, Finset.sum_congr rfl (fun β _ => h3 β),
    zw (fun β : Fin m → za => run m β) (run_lt m) (fun s => cnt s s'),
    Finset.sum_range_succ, cnt_dead s' hs', mul_zero, add_zero]
  rfl

/-- The counts `N m` of the live states for `m ≤ 4`. -/
def NV : List (List ℕ) :=
  [[1],
   [0, 1, 1, 1],
   [0, 0, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 1, 1, 0, 0, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1],
   [0, 0, 1, 1, 0, 0, 1, 1, 4, 1, 0, 5, 2, 2, 2, 3, 2, 1, 1, 1, 1, 2, 1]]

def nv (m s : ℕ) : ℕ := (NV.getD m []).getD s 0

/-- The coefficients `K j` of `N (k + 4) = Sum_j C(k, j) K j`. -/
def KT : List (List ℕ) :=
  [[0, 0, 1, 1, 0, 0, 1, 1, 4, 1, 0, 5, 2, 2, 2, 3, 2, 1, 1, 1, 1, 2, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 1, 1, 1, 4, 1, 0, 0, 1, 3, 7, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 3, 9, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 5],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

def K (j s : ℕ) : ℕ := (KT.getD j []).getD s 0

lemma chk_nv0 : ∀ s < 24, nv 0 s = if s = 0 then 1 else 0 := by
  decide +kernel

lemma chk_nv : ∀ m < 4, ∀ s < 24, zp1 (nv m) s = nv (m + 1) s := by
  decide +kernel

lemma chk_K0 : ∀ s < 24, K 0 s = nv 4 s := by
  decide +kernel

lemma chk_K : ∀ j < 5, ∀ s < 24, zp1 (K j) s = K j s + K (j + 1) s := by
  decide +kernel

lemma chk_A : zy (nv 0) = 3 ∧ zy (nv 1) = 6 ∧ zy (nv 2) = 14 ∧ zy (nv 3) = 29 := by
  decide +kernel

lemma chk_AK : zy (K 0) = 56 ∧ zy (K 1) = 45 ∧ zy (K 2) = 25 ∧ zy (K 3) = 8 ∧
    zy (K 4) = 1 := by
  decide +kernel

lemma K_five (s : ℕ) : K 5 s = 0 := rfl

lemma zx {f g : ℕ → ℕ} (h : ∀ s < 24, f s = g s) (s' : ℕ) : zp1 f s' = zp1 g s' := by
  unfold zp1
  exact Finset.sum_congr rfl fun s hs => by rw [h s (Finset.mem_range.mp hs)]

lemma zf {f g : ℕ → ℕ} (h : ∀ s < 24, f s = g s) : zy f = zy g := by
  unfold zy
  exact Finset.sum_congr rfl fun s hs => by rw [h s (Finset.mem_range.mp hs)]

lemma Mop_lin (S : Finset ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (s' : ℕ) :
    zp1 (fun s => ∑ j ∈ S, c j * F j s) s' = ∑ j ∈ S, c j * zp1 (F j) s' := by
  unfold zp1
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma Aop_lin (S : Finset ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ) :
    zy (fun s => ∑ j ∈ S, c j * F j s) = ∑ j ∈ S, c j * zy (F j) := by
  unfold zy
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma N_small : ∀ m ≤ 4, ∀ s < 24, N m s = nv m s := by
  intro m
  induction m with
  | zero =>
    intro _ s hs
    rw [N_zero, chk_nv0 s hs]
  | succ m ih =>
    intro hm s hs
    rw [N_succ m s hs, zx (g := nv m) (fun s' hs' => ih (by omega) s' hs') s,
      chk_nv m (by omega) s hs]

lemma N_big (k : ℕ) : ∀ s < 24, N (k + 4) s = ∑ j ∈ range 5, k.choose j * K j s := by
  induction k with
  | zero =>
    intro s hs
    rw [Nat.zero_add, N_small 4 le_rfl s hs, ← chk_K0 s hs]
    simp [Finset.sum_range_succ]
  | succ k ih =>
    intro s hs
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, N_succ _ s hs,
      zx (g := fun s => ∑ j ∈ range 5, k.choose j * K j s) ih, Mop_lin]
    rw [Finset.sum_congr rfl (fun j hj => by rw [chk_K j (Finset.mem_range.mp hj) s hs])]
    have h5 := K_five s
    have p1 : (k + 1).choose 1 = k.choose 0 + k.choose 1 := Nat.choose_succ_succ k 0
    have p2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    have p3 : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
    have p4 : (k + 1).choose 4 = k.choose 3 + k.choose 4 := Nat.choose_succ_succ k 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p1, p2, p3, p4,
      Nat.choose_zero_right, h5]
    ring

lemma zv : a 1 = 3 ∧ a 2 = 6 ∧ a 3 = 14 ∧ a 4 = 29 := by
  obtain ⟨h0, h1, h2, h3⟩ := chk_A
  refine ⟨?_, ?_, ?_, ?_⟩
  · show a (0 + 1) = 3
    rw [zm, zf (fun s hs => N_small 0 (by norm_num) s hs), h0]
  · show a (1 + 1) = 6
    rw [zm, zf (fun s hs => N_small 1 (by norm_num) s hs), h1]
  · show a (2 + 1) = 14
    rw [zm, zf (fun s hs => N_small 2 (by norm_num) s hs), h2]
  · show a (3 + 1) = 29
    rw [zm, zf (fun s hs => N_small 3 (by norm_num) s hs), h3]

lemma a_big (k : ℕ) :
    a (k + 5) = 56 + 45 * k + 25 * k.choose 2 + 8 * k.choose 3 + k.choose 4 := by
  rw [show k + 5 = (k + 4) + 1 by omega, zm,
    zf (g := fun s => ∑ j ∈ range 5, k.choose j * K j s) (N_big k), Aop_lin]
  obtain ⟨c0, c1, c2, c3, c4⟩ := chk_AK
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4,
    Nat.choose_zero_right, Nat.choose_one_right]
  ring

lemma ze (m : ℕ) : (m.choose 2 : ℚ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

lemma zd (m : ℕ) : (m.choose 3 : ℚ) = m * (m - 1) * (m - 2) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, ze]
    push_cast
    ring

lemma zi (m : ℕ) : (m.choose 4 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, zd]
    push_cast
    ring

lemma zc (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) =
      ((n : ℚ) ^ 4 + 6 * (n : ℚ) ^ 3 - 25 * (n : ℚ) ^ 2 + 138 * (n : ℚ) - 96) / 24 := by
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n
    · rw [zv.2.1]
      norm_num
    · rw [zv.2.2.1]
      norm_num
    · rw [zv.2.2.2]
      norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    rw [a_big]
    push_cast
    rw [ze, zd, zi]
    ring

lemma recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) -
      5 * a (n - 4) + a (n - 5) := by
  have h : ((a n : ℤ) : ℚ) = ((5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) -
      5 * a (n - 4) + a (n - 5) : ℤ) : ℚ) := by
    push_cast
    rw [zc n (by omega), zc (n - 1) (by omega), zc (n - 2) (by omega),
      zc (n - 3) (by omega), zc (n - 4) (by omega), zc (n - 5) (by omega)]
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega]
    ring
  exact_mod_cast h

lemma a_mid : a 5 = 56 ∧ a 6 = 101 := by
  refine ⟨?_, ?_⟩
  · have h := a_big 0
    norm_num [Nat.choose] at h
    exact h
  · have h := a_big 1
    norm_num [Nat.choose] at h
    exact h

open PowerSeries in
lemma gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
        X * (1 - 2 * X + 2 * X ^ 2) * (3 - 3 * X + 2 * X ^ 2 - X ^ 3) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - X) ^ 5 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 5 * (PowerSeries.mk F * X ^ 1) +
        C 10 * (PowerSeries.mk F * X ^ 2) - C 10 * (PowerSeries.mk F * X ^ 3) +
        C 5 * (PowerSeries.mk F * X ^ 4) - C 1 * (PowerSeries.mk F * X ^ 5) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℚ⟦X⟧) * (1 - 2 * X + 2 * X ^ 2) * (3 - 3 * X + 2 * X ^ 2 - X ^ 3) =
      C 3 * X ^ 1 - C 9 * X ^ 2 + C 14 * X ^ 3 - C 11 * X ^ 4 + C 6 * X ^ 5 - C 2 * X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  obtain ⟨v1, v2, v3, v4⟩ := zv
  obtain ⟨v5, v6⟩ := a_mid
  by_cases hk : k < 7
  · interval_cases k <;> norm_num [hF, v1, v2, v3, v4, v5, v6]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
    simp only [show 0 ≤ j + 7 by omega, show 1 ≤ j + 7 by omega, show 2 ≤ j + 7 by omega,
      show 3 ≤ j + 7 by omega, show 4 ≤ j + 7 by omega, show 5 ≤ j + 7 by omega,
      show j + 7 - 0 = j + 7 by omega, show j + 7 - 1 = j + 6 by omega,
      show j + 7 - 2 = j + 5 by omega, show j + 7 - 3 = j + 4 by omega,
      show j + 7 - 4 = j + 3 by omega, show j + 7 - 5 = j + 2 by omega,
      show ¬ (j + 7 = 1) by omega, show ¬ (j + 7 = 2) by omega, show ¬ (j + 7 = 3) by omega,
      show ¬ (j + 7 = 4) by omega, show ¬ (j + 7 = 5) by omega, show ¬ (j + 7 = 6) by omega,
      show ¬ (j + 7 = 0) by omega,
      show ¬ (j + 6 = 0) by omega, show ¬ (j + 5 = 0) by omega, show ¬ (j + 4 = 0) by omega,
      show ¬ (j + 3 = 0) by omega, show ¬ (j + 2 = 0) by omega, if_true, if_false, hF]
    rw [zc (j + 7) (by omega), zc (j + 6) (by omega), zc (j + 5) (by omega),
      zc (j + 4) (by omega), zc (j + 3) (by omega), zc (j + 2) (by omega)]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a219768.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
