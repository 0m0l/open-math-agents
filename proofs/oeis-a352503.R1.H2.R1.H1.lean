import OMAReductions.R_oeis_a352503_R1_H2_R1

/-!
# A352503: four weighted cubes and a sixth power, through a billion

The large certificate uses *no* sixth power. A bit at offset r in the
state with index w represents w³+r. Check the low (w+1)³-w³ bits,
remove them and insert the residual table for the new cube. The table
need not contain every representation. Its cap of 292000000 bits is
only a search parameter. Each checkpoint supplied by `eval%` is
independently checked by `decide +kernel`.

The small range uses a separate, exhaustive table. The resulting two
exception lists classify the least t exactly (0, 1 or 2). See `classify`,
`gap_counts` and `bounded` below.
-/

namespace CubeGaps

def Four (n : ℕ) : Prop := ∃ w x y z : ℕ, 0 < w ∧ n = w^3 + 2*x^3 + 4*y^3 + 5*z^3

/- The residual table. Entries need only be sound, not exhaustive. -/
private def Marks (P : ℕ → Prop) (b : ℕ) : Prop := ∀ n, b.testBit n = true → P n

private def trim (lim b : ℕ) := b % (1 <<< lim)

private theorem cut {P : ℕ → Prop} {lim b : ℕ} (h : Marks P b) : Marks P (trim lim b) := by
  intro n hn
  rw [trim, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hn
  exact h _ hn.2

-- A balanced tree for the sparse first set of cubes; offsets are relative
-- to the first cube of the subtree until the two subtrees are merged.
private def tree : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, i =>
    let j := i + (1 <<< k)
    tree k i ||| (tree k j <<< (2*j^3-2*i^3))

private theorem leaves (k i : ℕ) : Marks (fun n => ∃ x : ℕ, 2*i^3+n = 2*x^3) (tree k i) := by
  induction k generalizing i with
  | zero =>
    intro n hn
    rw [tree, Nat.testBit_one_eq_true_iff_self_eq_zero] at hn
    exact ⟨i, by rw [hn, Nat.add_zero]⟩
  | succ k ih =>
    intro n hn
    let j := i + (1 <<< k)
    rw [tree, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at hn
    rcases hn with h|⟨h1,h2⟩
    · exact ih i n h
    · obtain ⟨x,hx⟩ := ih j _ h2
      have hle : i^3 ≤ j^3 := Nat.pow_le_pow_left (Nat.le_add_right i _) _
      change 2*j^3 - 2*i^3 ≤ n at h1
      change 2*j^3 + (n - (2*j^3-2*i^3)) = 2*x^3 at hx
      exact ⟨x, by omega⟩

private def initial := tree 9 0 ||| (tree 6 512 <<< (2*512^3))

private theorem initial_ok : Marks (fun n => ∃ x : ℕ, n = 2*x^3) initial := by
  intro n hn
  rw [initial, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at hn
  rcases hn with h|⟨h1,h2⟩
  · simpa using leaves 9 0 n h
  · rw [← Nat.add_sub_of_le h1]
    exact leaves 6 512 _ h2

-- Add one more term d*i³ for i in [start,start+k), keeping previous hits.
private def grow (d base start prev : ℕ) : ℕ → ℕ :=
  Nat.rec prev fun i a => a ||| (base <<< (d * (start+i)^3))

private theorem grow_iff {d base start prev k n : ℕ} :
    (grow d base start prev k).testBit n = true ↔ prev.testBit n = true ∨
      ∃ i < k, ∃ m, base.testBit m = true ∧ n = m + d*(start+i)^3 := by
  induction k with
  | zero => simp [grow]
  | succ k ih =>
    change (grow d base start prev k ||| (base <<< (d * (start+k)^3))).testBit n = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ((h|⟨i,hi,m,hm,e⟩)|⟨hl,hb⟩)
      · exact .inl h
      · exact .inr ⟨i,by omega,m,hm,e⟩
      · exact .inr ⟨k,by omega,_,hb,Nat.sub_add_cancel hl |>.symm⟩
    · rintro (h|⟨i,hi,m,hm,rfl⟩)
      · exact .inl (.inl h)
      · obtain rfl|lt := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)
        · exact .inr ⟨Nat.le_add_left _ _, by simpa only [Nat.add_sub_cancel]⟩
        · exact .inl (.inr ⟨i,lt,m,hm,rfl⟩)

private def AddCube (P : ℕ → Prop) (d n : ℕ) := ∃ m i : ℕ, P m ∧ n = m+d*i^3
private def gen (d base start prev k lim : ℕ) := trim lim (grow d base start prev k)

private theorem extend {P : ℕ → Prop} {d base start prev k lim b : ℕ}
    (hb : Marks P base) (hp : Marks (AddCube P d) prev)
    (e : gen d base start prev k lim = b) : Marks (AddCube P d) b := by
  rw [← e]
  apply cut
  intro n hn
  rcases grow_iff.mp hn with h|⟨i,_,m,hm,rfl⟩
  · exact hp _ h
  · exact ⟨m,start+i,hb _ hm,rfl⟩

private theorem empty {P : ℕ → Prop} : Marks P 0 := by intro n hn; simp at hn

-- The current bit at r needs to represent w³+r. Ignore n ≤ 400828 here;
-- we will check that part separately, exactly and in both directions.
private def Good (n : ℕ) : Prop := n ≤ 400828 ∨ Four n
private def Fits (w a : ℕ) := Marks (fun r => Good (w^3+r)) a

private theorem ready {b : ℕ}
    (h : Marks (AddCube (AddCube (fun n => ∃ x : ℕ, n = 2*x^3) 4) 5) b)
    {w : ℕ} (hw : 0 < w) : Fits w b := by
  intro r hr
  obtain ⟨m,z,⟨k,y,⟨x,rfl⟩,rfl⟩,rfl⟩ := h r hr
  exact .inr ⟨w,x,y,z,hw,by omega⟩

private def gap (w : ℕ) := (w+1)^3 - w^3
private def step (b w a : ℕ) := (a >>> gap w) ||| b

private theorem shift {w a b : ℕ} (ha : Fits w a) (hb : Fits (w+1) b) :
    Fits (w+1) (step b w a) := by
  intro r h
  rw [step, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
  rcases h with old | new
  · have hw : w^3 ≤ (w+1)^3 := Nat.pow_le_pow_left (Nat.le_succ w) 3
    rw [show (w+1)^3 + r = w^3 + (gap w + r) by unfold gap; omega]
    exact ha _ old
  · exact hb _ new

private theorem fill {w a n : ℕ} (ha : Fits w a)
    (hall : a % 2^(gap w) + 1 = 2^(gap w)) (lo : w^3 ≤ n) (hi : n < (w+1)^3) : Good n := by
  have h : n-w^3 < gap w := by unfold gap; omega
  have hmask := congrArg (fun j : ℕ => j.testBit (n-w^3))
    (show a % 2^(gap w) = 2^(gap w) - 1 by omega)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, h, decide_true,
    Bool.true_and] at hmask
  simpa only [Nat.add_sub_of_le lo] using ha _ hmask

-- Zero is a permanent failure: a nonempty gap cannot be filled from zero.
private def roll (b s a : ℕ) : ℕ → ℕ := Nat.rec a fun i r =>
  if r % 2^(gap (s+i)) + 1 = 2^(gap (s+i)) then step b (s+i) r else 0

private def Reached (w a : ℕ) : Prop := Fits w a ∧ ∀ n < w^3, Good n

private theorem lowBits (k r : ℕ) : ((1 <<< k)-1 : ℕ).testBit r = true ↔ r < k := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private theorem beginAt {a b : ℕ} (hb : Fits 1 b) (e : b ||| ((1 <<< 400828)-1) = a) :
    Reached 1 a := by
  subst a
  constructor
  · intro r h
    rw [Nat.testBit_or, Bool.or_eq_true, lowBits] at h
    exact h.elim (hb r) fun hr => .inl (by norm_num; omega)
  · intro n hn
    exact .inl (by norm_num at hn; omega)

private theorem advance {s a b k c : ℕ} (hb : ∀ {w}, 0 < w → Fits w b)
    (ha : Reached s a) (e : roll b s a k = c) (ok : c ≠ 0) : Reached (s+k) c := by
  subst c
  induction k with
  | zero => exact ha
  | succ k ih =>
    let w := s+k
    let r := roll b s a k
    have eq : roll b s a (k+1) =
        if r % 2^(gap w) + 1 = 2^(gap w) then step b w r else 0 := rfl
    rw [eq] at ok ⊢
    split at ok
    next h =>
      rw [if_pos h]
      have hr : r ≠ 0 := by
        intro he
        have pos : 0 < gap w := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
        have gt := Nat.one_lt_pow pos.ne' (show 1 < 2 by decide)
        rw [he, Nat.zero_mod] at h
        omega
      obtain ⟨fit, done⟩ := ih hr
      refine ⟨shift fit (hb (by omega)), ?_⟩
      intro n hn
      by_cases h' : n < w^3
      · exact done n h'
      · exact fill fit h (Nat.le_of_not_gt h') hn
    next => contradiction

/-! ### Checkpoints for residual sums and the moving window -/

private def x : ℕ := eval% (trim 292000000 initial)
private def y38 : ℕ := eval% (gen 4 x 0 0 38 292000000)
private def y76 : ℕ := eval% (gen 4 x 38 y38 38 292000000)
private def y114 : ℕ := eval% (gen 4 x 76 y76 38 292000000)
private def y151 : ℕ := eval% (gen 4 x 114 y114 37 292000000)
private def y187 : ℕ := eval% (gen 4 x 151 y151 36 292000000)
private def y222 : ℕ := eval% (gen 4 x 187 y187 35 292000000)
private def y255 : ℕ := eval% (gen 4 x 222 y222 33 292000000)
private def y286 : ℕ := eval% (gen 4 x 255 y255 31 292000000)
private def y315 : ℕ := eval% (gen 4 x 286 y286 29 292000000)
private def y341 : ℕ := eval% (gen 4 x 315 y315 26 292000000)
private def y365 : ℕ := eval% (gen 4 x 341 y341 24 292000000)
private def y388 : ℕ := eval% (gen 4 x 365 y365 23 292000000)
private def y409 : ℕ := eval% (gen 4 x 388 y388 21 292000000)
private def y418 : ℕ := eval% (gen 4 x 409 y409 9 292000000)
private def z38 : ℕ := eval% (gen 5 y418 0 0 38 292000000)
private def z76 : ℕ := eval% (gen 5 y418 38 z38 38 292000000)
private def z114 : ℕ := eval% (gen 5 y418 76 z76 38 292000000)
private def z151 : ℕ := eval% (gen 5 y418 114 z114 37 292000000)
private def z187 : ℕ := eval% (gen 5 y418 151 z151 36 292000000)
private def z221 : ℕ := eval% (gen 5 y418 187 z187 34 292000000)
private def z253 : ℕ := eval% (gen 5 y418 221 z221 32 292000000)
private def z283 : ℕ := eval% (gen 5 y418 253 z253 30 292000000)
private def z310 : ℕ := eval% (gen 5 y418 283 z283 27 292000000)
private def z335 : ℕ := eval% (gen 5 y418 310 z310 25 292000000)
private def z358 : ℕ := eval% (gen 5 y418 335 z335 23 292000000)
private def z379 : ℕ := eval% (gen 5 y418 358 z358 21 292000000)
private def z388 : ℕ := eval% (gen 5 y418 379 z379 9 292000000)
private def r1 : ℕ := eval% (z388 ||| ((1 <<< 400828) - 1))
private def r40 : ℕ := eval% (roll z388 1 r1 39)
private def r79 : ℕ := eval% (roll z388 40 r40 39)
private def r118 : ℕ := eval% (roll z388 79 r79 39)
private def r157 : ℕ := eval% (roll z388 118 r118 39)
private def r196 : ℕ := eval% (roll z388 157 r157 39)
private def r235 : ℕ := eval% (roll z388 196 r196 39)
private def r274 : ℕ := eval% (roll z388 235 r235 39)
private def r313 : ℕ := eval% (roll z388 274 r274 39)
private def r352 : ℕ := eval% (roll z388 313 r313 39)
private def r391 : ℕ := eval% (roll z388 352 r352 39)
private def r430 : ℕ := eval% (roll z388 391 r391 39)
private def r469 : ℕ := eval% (roll z388 430 r430 39)
private def r508 : ℕ := eval% (roll z388 469 r469 39)
private def r547 : ℕ := eval% (roll z388 508 r508 39)
private def r586 : ℕ := eval% (roll z388 547 r547 39)
private def r625 : ℕ := eval% (roll z388 586 r586 39)
private def r664 : ℕ := eval% (roll z388 625 r625 39)
private def r703 : ℕ := eval% (roll z388 664 r664 39)
private def r742 : ℕ := eval% (roll z388 703 r703 39)
private def r781 : ℕ := eval% (roll z388 742 r742 39)
private def r820 : ℕ := eval% (roll z388 781 r781 39)
private def r859 : ℕ := eval% (roll z388 820 r820 39)
private def r898 : ℕ := eval% (roll z388 859 r859 39)
private def r937 : ℕ := eval% (roll z388 898 r898 39)
private def r976 : ℕ := eval% (roll z388 937 r937 39)
private def r1001 : ℕ := eval% (roll z388 976 r976 25)

set_option maxHeartbeats 8000000 in
private theorem above {n : ℕ} (lo : 400828 < n) (hi : n ≤ 1000000000) : Four n := by
  have ex : trim 292000000 initial = x := by decide +kernel
  have ey38 : gen 4 x 0 0 38 292000000 = y38 := by decide +kernel
  have ey76 : gen 4 x 38 y38 38 292000000 = y76 := by decide +kernel
  have ey114 : gen 4 x 76 y76 38 292000000 = y114 := by decide +kernel
  have ey151 : gen 4 x 114 y114 37 292000000 = y151 := by decide +kernel
  have ey187 : gen 4 x 151 y151 36 292000000 = y187 := by decide +kernel
  have ey222 : gen 4 x 187 y187 35 292000000 = y222 := by decide +kernel
  have ey255 : gen 4 x 222 y222 33 292000000 = y255 := by decide +kernel
  have ey286 : gen 4 x 255 y255 31 292000000 = y286 := by decide +kernel
  have ey315 : gen 4 x 286 y286 29 292000000 = y315 := by decide +kernel
  have ey341 : gen 4 x 315 y315 26 292000000 = y341 := by decide +kernel
  have ey365 : gen 4 x 341 y341 24 292000000 = y365 := by decide +kernel
  have ey388 : gen 4 x 365 y365 23 292000000 = y388 := by decide +kernel
  have ey409 : gen 4 x 388 y388 21 292000000 = y409 := by decide +kernel
  have ey418 : gen 4 x 409 y409 9 292000000 = y418 := by decide +kernel
  have ez38 : gen 5 y418 0 0 38 292000000 = z38 := by decide +kernel
  have ez76 : gen 5 y418 38 z38 38 292000000 = z76 := by decide +kernel
  have ez114 : gen 5 y418 76 z76 38 292000000 = z114 := by decide +kernel
  have ez151 : gen 5 y418 114 z114 37 292000000 = z151 := by decide +kernel
  have ez187 : gen 5 y418 151 z151 36 292000000 = z187 := by decide +kernel
  have ez221 : gen 5 y418 187 z187 34 292000000 = z221 := by decide +kernel
  have ez253 : gen 5 y418 221 z221 32 292000000 = z253 := by decide +kernel
  have ez283 : gen 5 y418 253 z253 30 292000000 = z283 := by decide +kernel
  have ez310 : gen 5 y418 283 z283 27 292000000 = z310 := by decide +kernel
  have ez335 : gen 5 y418 310 z310 25 292000000 = z335 := by decide +kernel
  have ez358 : gen 5 y418 335 z335 23 292000000 = z358 := by decide +kernel
  have ez379 : gen 5 y418 358 z358 21 292000000 = z379 := by decide +kernel
  have ez388 : gen 5 y418 379 z379 9 292000000 = z388 := by decide +kernel
  have er1 : z388 ||| ((1 <<< 400828) - 1) = r1 := by decide +kernel
  have er40 : roll z388 1 r1 39 = r40 := by decide +kernel
  have er79 : roll z388 40 r40 39 = r79 := by decide +kernel
  have er118 : roll z388 79 r79 39 = r118 := by decide +kernel
  have er157 : roll z388 118 r118 39 = r157 := by decide +kernel
  have er196 : roll z388 157 r157 39 = r196 := by decide +kernel
  have er235 : roll z388 196 r196 39 = r235 := by decide +kernel
  have er274 : roll z388 235 r235 39 = r274 := by decide +kernel
  have er313 : roll z388 274 r274 39 = r313 := by decide +kernel
  have er352 : roll z388 313 r313 39 = r352 := by decide +kernel
  have er391 : roll z388 352 r352 39 = r391 := by decide +kernel
  have er430 : roll z388 391 r391 39 = r430 := by decide +kernel
  have er469 : roll z388 430 r430 39 = r469 := by decide +kernel
  have er508 : roll z388 469 r469 39 = r508 := by decide +kernel
  have er547 : roll z388 508 r508 39 = r547 := by decide +kernel
  have er586 : roll z388 547 r547 39 = r586 := by decide +kernel
  have er625 : roll z388 586 r586 39 = r625 := by decide +kernel
  have er664 : roll z388 625 r625 39 = r664 := by decide +kernel
  have er703 : roll z388 664 r664 39 = r703 := by decide +kernel
  have er742 : roll z388 703 r703 39 = r742 := by decide +kernel
  have er781 : roll z388 742 r742 39 = r781 := by decide +kernel
  have er820 : roll z388 781 r781 39 = r820 := by decide +kernel
  have er859 : roll z388 820 r820 39 = r859 := by decide +kernel
  have er898 : roll z388 859 r859 39 = r898 := by decide +kernel
  have er937 : roll z388 898 r898 39 = r937 := by decide +kernel
  have er976 : roll z388 937 r937 39 = r976 := by decide +kernel
  have er1001 : roll z388 976 r976 25 = r1001 := by decide +kernel
  have hx : Marks (fun n => ∃ i : ℕ, n = 2*i^3) x := by rw [← ex]; exact cut initial_ok
  have hy38 := extend hx empty ey38
  have hy76 := extend hx hy38 ey76
  have hy114 := extend hx hy76 ey114
  have hy151 := extend hx hy114 ey151
  have hy187 := extend hx hy151 ey187
  have hy222 := extend hx hy187 ey222
  have hy255 := extend hx hy222 ey255
  have hy286 := extend hx hy255 ey286
  have hy315 := extend hx hy286 ey315
  have hy341 := extend hx hy315 ey341
  have hy365 := extend hx hy341 ey365
  have hy388 := extend hx hy365 ey388
  have hy409 := extend hx hy388 ey409
  have hy418 := extend hx hy409 ey418
  have hz38 := extend hy418 empty ez38
  have hz76 := extend hy418 hz38 ez76
  have hz114 := extend hy418 hz76 ez114
  have hz151 := extend hy418 hz114 ez151
  have hz187 := extend hy418 hz151 ez187
  have hz221 := extend hy418 hz187 ez221
  have hz253 := extend hy418 hz221 ez253
  have hz283 := extend hy418 hz253 ez283
  have hz310 := extend hy418 hz283 ez310
  have hz335 := extend hy418 hz310 ez335
  have hz358 := extend hy418 hz335 ez358
  have hz379 := extend hy418 hz358 ez379
  have hz388 := extend hy418 hz379 ez388
  have valid : ∀ {w}, 0 < w → Fits w z388 := fun hw => ready hz388 hw
  have h1 := beginAt (valid (by decide)) er1
  have h40 : Reached 40 r40 := advance @valid h1 er40 (by decide +kernel)
  have h79 : Reached 79 r79 := advance @valid h40 er79 (by decide +kernel)
  have h118 : Reached 118 r118 := advance @valid h79 er118 (by decide +kernel)
  have h157 : Reached 157 r157 := advance @valid h118 er157 (by decide +kernel)
  have h196 : Reached 196 r196 := advance @valid h157 er196 (by decide +kernel)
  have h235 : Reached 235 r235 := advance @valid h196 er235 (by decide +kernel)
  have h274 : Reached 274 r274 := advance @valid h235 er274 (by decide +kernel)
  have h313 : Reached 313 r313 := advance @valid h274 er313 (by decide +kernel)
  have h352 : Reached 352 r352 := advance @valid h313 er352 (by decide +kernel)
  have h391 : Reached 391 r391 := advance @valid h352 er391 (by decide +kernel)
  have h430 : Reached 430 r430 := advance @valid h391 er430 (by decide +kernel)
  have h469 : Reached 469 r469 := advance @valid h430 er469 (by decide +kernel)
  have h508 : Reached 508 r508 := advance @valid h469 er508 (by decide +kernel)
  have h547 : Reached 547 r547 := advance @valid h508 er547 (by decide +kernel)
  have h586 : Reached 586 r586 := advance @valid h547 er586 (by decide +kernel)
  have h625 : Reached 625 r625 := advance @valid h586 er625 (by decide +kernel)
  have h664 : Reached 664 r664 := advance @valid h625 er664 (by decide +kernel)
  have h703 : Reached 703 r703 := advance @valid h664 er703 (by decide +kernel)
  have h742 : Reached 742 r742 := advance @valid h703 er742 (by decide +kernel)
  have h781 : Reached 781 r781 := advance @valid h742 er781 (by decide +kernel)
  have h820 : Reached 820 r820 := advance @valid h781 er820 (by decide +kernel)
  have h859 : Reached 859 r859 := advance @valid h820 er859 (by decide +kernel)
  have h898 : Reached 898 r898 := advance @valid h859 er898 (by decide +kernel)
  have h937 : Reached 937 r937 := advance @valid h898 er937 (by decide +kernel)
  have h976 : Reached 976 r976 := advance @valid h937 er976 (by decide +kernel)
  have h1001 : Reached 1001 r1001 := advance @valid h976 er1001 (by decide +kernel)
  have hn : n < 1001^3 := hi.trans_lt (by decide)
  exact (h1001.2 n hn).resolve_left (Nat.not_le_of_gt lo)

/-! ### Exact classification of the small inputs -/

-- The count bounds below include every possible w,x,y,z for n ≤ 400828.
private def a := grow 1 1 1 0 74
private def b := grow 2 a 0 0 60
private def c := grow 4 b 0 0 50
private def small := grow 5 c 0 0 45

private theorem small_iff {n : ℕ} (hn : n ≤ 400828) : small.testBit n = true ↔ Four n := by
  simp only [small, c, b, a, grow_iff, Nat.testBit_one_eq_true_iff_self_eq_zero,
    Nat.zero_testBit, Bool.false_eq_true, false_or, Nat.zero_add, one_mul]
  constructor
  · rintro ⟨z,_,_,⟨y,_,_,⟨x,_,_,⟨w,_,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨1+w,x,y,z,by omega,by rw [Nat.zero_add]⟩
  · rintro ⟨w,x,y,z,hw,rfl⟩
    have bw : w < 75 := by
      by_contra! h
      have : 421875 ≤ w^3 := Nat.pow_le_pow_left h 3
      omega
    have bx : x < 60 := by
      by_contra! h
      have : 216000 ≤ x^3 := Nat.pow_le_pow_left h 3
      omega
    have by' : y < 50 := by
      by_contra! h
      have : 125000 ≤ y^3 := Nat.pow_le_pow_left h 3
      omega
    have bz : z < 45 := by
      by_contra! h
      have : 91125 ≤ z^3 := Nat.pow_le_pow_left h 3
      omega
    exact ⟨z,bz,_,⟨y,by',_,⟨x,bx,w^3,⟨w-1,by omega,0,rfl,by
      rw [show 1+(w-1) = w by omega, Nat.zero_add]⟩,rfl⟩,rfl⟩,rfl⟩

-- Bits with index 1 through 400828, excluding the zeroth bit.
private def domain := (2^400829-1 : ℕ) ^^^ 1
private def marked : List ℕ → ℕ
  | [] => 0
  | m::ms => (1 <<< m) ||| marked ms

private theorem marked_iff {n : ℕ} {xs : List ℕ} :
    (marked xs).testBit n = true ↔ n ∈ xs := by
  induction xs with
  | nil => simp [marked]
  | cons m ms ih =>
    rw [marked, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero,
      ih, List.mem_cons]
    exact or_congr (by omega) Iff.rfl

private theorem misses {n : ℕ} {table : ℕ} {xs : List ℕ} (hn : 0 < n)
    (eq : domain ^^^ (domain &&& table) = marked xs) :
    n ∈ xs ↔ n ≤ 400828 ∧ ¬table.testBit n = true := by
  rw [← marked_iff, ← eq, Nat.testBit_xor, Nat.testBit_and]
  have h : (1:ℕ).testBit n = false := Bool.eq_false_iff.mpr fun he =>
    hn.ne' (Nat.testBit_one_eq_true_iff_self_eq_zero.mp he)
  rw [domain, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, h]
  by_cases h' : n < 400829
  · have ht : n ≤ 400828 := by omega
    cases e : table.testBit n <;> simp [h', ht]
  · have ht : ¬n ≤ 400828 := by omega
    simp [h', ht]

private def adjacent := small ||| (small <<< 1)

/-- No representation by the four weighted cubes alone. -/
def gaps : List ℕ :=
  [2,4,9,11,16,18,20,23,25,30,37,39,44,
   46,51,53,58,63,65,72,74,76,77,78,79,88,
   91,93,97,100,105,107,119,126,128,139,144,148,154,
   186,198,200,202,204,206,207,209,217,230,234,239,243,
   245,252,261,265,301,312,315,333,335,338,356,365,373,
   410,413,424,426,428,430,439,443,450,454,485,486,487,
   489,495,497,502,504,525,530,535,539,559,563,576,591,
   592,596,608,611,612,613,616,617,624,650,673,675,682,
   704,707,708,725,730,744,746,774,778,781,805,840,856,
   871,892,916,932,941,952,954,958,963,967,977,995,997,
   1013,1089,1105,1112,1119,1156,1175,1184,1197,1210,1219,1232,1251,
   1292,1308,1318,1327,1355,1369,1414,1431,1450,1451,1488,1535,1561,
   1611,1622,1638,1672,1697,1710,1751,1789,1804,1858,1899,1912,1916,
   1944,1953,1980,1993,2016,2034,2047,2170,2246,2265,2317,2350,2422,
   2425,2435,2457,2520,2545,2601,2618,2664,2709,2774,2806,2867,2962,
   2975,2979,2988,3028,3047,3079,3110,3119,3123,3222,3262,3408,3411,
   3440,3458,3460,3495,3521,3606,3639,3654,3710,3976,3980,4091,4094,
   4109,4113,4230,4302,4318,4419,4423,4451,4477,4518,4527,4599,4605,
   4730,4740,4770,4821,4825,4988,5036,5117,5119,5243,5301,5307,5355,
   5537,5553,5632,5826,5953,6070,6089,6111,6138,6300,6381,6398,6440,
   6775,6845,6848,6948,7161,7190,7326,7333,7427,7465,7515,7569,7736,
   7785,7918,7921,7972,8001,8010,8106,8239,8557,8595,8731,8766,9175,
   9279,9472,9513,9518,9684,9797,9856,9981,10008,10143,10305,10323,10481,
   10490,10534,10535,10544,10598,10602,10778,10926,10927,11350,11515,11619,11754,
   11965,12092,12834,12861,12974,13270,13302,13363,13437,13489,13491,14008,14151,
   14466,14493,14508,14895,14975,15007,15075,15192,16035,16037,16191,16245,16339,
   16367,16515,16612,16650,16839,16907,16975,17298,17802,17910,17919,18043,18139,
   18477,18540,18800,19355,19431,19987,19994,20025,20070,20160,20267,20531,20610,
   21251,21442,21483,22423,22486,23188,23234,23503,23556,23607,23751,23800,23833,
   23904,24210,24849,24952,25069,25362,25610,26127,26230,26609,26721,26775,27288,
   27927,28413,28710,29803,30487,30839,31086,31612,33012,33548,33575,34555,34964,
   35163,35514,35555,35816,36414,36698,38898,39129,39573,39595,40428,40887,43153,
   43974,45004,45085,46454,46639,47524,48591,49104,50166,50427,54751,55355,57663,
   59517,62927,64080,64197,65121,65394,68760,75766,77445,80721,83819,85869,86746,
   97650,102888,106416,133200,140769,163486,178749,190008,191232,211509,324212,357975,400828]

/-- No representation even allowing the extra summand 1. -/
def pairs : List ℕ := [77,78,79,207,486,487,592,612,613,617,708,1451,10535,10927]

set_option maxRecDepth 4096 in
private theorem test0 : domain ^^^ (domain &&& small) = marked gaps := by decide +kernel

private theorem test1 : domain ^^^ (domain &&& adjacent) = marked pairs := by decide +kernel

private theorem test2 : marked pairs &&& (small <<< 64) = marked pairs := by decide +kernel

set_option maxRecDepth 4096 in
theorem gap_counts : gaps.toFinset.card = 455 ∧ pairs.toFinset.card = 14 := by
  have g : gaps.IsChain (· < ·) := by decide +kernel
  have p : pairs.IsChain (· < ·) := by decide +kernel
  rw [List.toFinset_card_of_nodup g.pairwise.nodup, List.toFinset_card_of_nodup p.pairwise.nodup]
  decide +kernel

/-- The exceptional pairs can all be filled by adding 2⁶. -/
theorem fill_pairs {n : ℕ} (hn : 0 < n) (h : n ∈ pairs) :
    ∃ m, Four m ∧ n = m+2^6 := by
  have smallN := ((misses hn test1).mp h).1
  have hit := marked_iff.mpr h
  rw [← test2, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at hit
  exact ⟨_, (small_iff (by omega : n-64 ≤ 400828)).mp hit.2.2, (Nat.sub_add_cancel hit.2.1).symm⟩

/-- A classification by the least possible sixth-power index, through one billion.
`gaps` contains precisely the inputs needing t ≥ 1, and `pairs` those needing t ≥ 2. -/
theorem classify {n : ℕ} (lo : 0 < n) (hi : n ≤ 1000000000) :
    (n ∈ gaps ↔ ¬Four n) ∧ (n ∈ pairs ↔ ¬(Four n ∨ Four (n-1))) := by
  rw [misses lo test0, misses lo test1]
  by_cases h : n ≤ 400828
  · have step1 : (small <<< 1).testBit n = true ↔ Four (n-1) := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact (and_iff_right (show n ≥ 1 from lo)).trans (small_iff (by omega))
    rw [adjacent, Nat.testBit_or, Bool.or_eq_true, step1, small_iff h, and_iff_right h,
      and_iff_right h]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · have rep := above (Nat.lt_of_not_ge h) hi
    simp only [h, rep, not_true_eq_false, true_or, false_and, and_self]

/-- At most three choices of the sixth power are needed: 0, 1 and 64. -/
theorem bounded {n : ℕ} (lo : 0 < n) (hi : n ≤ 1000000000) :
    ∃ w x y z t : ℕ, 0 < w ∧ t ≤ 2 ∧ n = w^3 + 2*x^3 + 4*y^3 + 5*z^3 + t^6 := by
  by_cases h : n ∈ pairs
  · obtain ⟨_, ⟨w,x,y,z,hw,rfl⟩, e⟩ := fill_pairs lo h
    exact ⟨w,x,y,z,2,hw,le_rfl,e⟩
  · rcases not_not.mp (mt (classify lo hi).2.mpr h) with h0|h1
    · obtain ⟨w,x,y,z,hw,e⟩ := h0
      exact ⟨w,x,y,z,0,hw,by decide,by simpa using e⟩
    · obtain ⟨w,x,y,z,hw,e⟩ := h1
      exact ⟨w,x,y,z,1,hw,by decide,by rw [← e, one_pow]; omega⟩

end CubeGaps

theorem OMA.solution : OMA.R_oeis_a352503_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨w,x,y,z,t,hw,_,e⟩ := CubeGaps.bounded (by omega) hi
  exact ⟨w,x,y,z,t,hw,e⟩
