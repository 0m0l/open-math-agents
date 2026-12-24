import OMAReductions.R_arxiv_2211_14909_R1

-- Step arxiv-2211.14909.R1.H1: hypothesis H1 of reduction arxiv-2211.14909.R1
-- Credit: @PaulClark4AWC
--
-- H1 says P(1), ..., P(10) = 1, 2, 6, 19, 63, 216, 760, 2725, 9910, 36446 (fixed polyominoes, OEIS A001168).
-- Method: a polyomino with at most 10 cells fits in the box -9 <= x <= 9, 0 <= y <= 9, so it is coded as a
-- natural number whose bit 32*y + x + 16 is set for each cell. Every polyomino with n + 1 cells is grown
-- exactly once from its canonical parent: the polyomino left after removing its lowest-coded cell (other
-- than the origin) whose removal keeps it connected. So the levels are lists with no repeated entries and
-- no sorting is needed. Connectivity is a flood fill on bit masks. The correctness of the coding, the flood
-- fill and the canonical-parent growth is proved below; the lengths of the lists are checked by the kernel
-- (decide +kernel), the last three levels in 31 pieces to keep memory low.

namespace PolyCountR1H1
open OMA.S_arxiv_2211_14909 Finset

/-! ## Computation -/

/-- Valid cells inside the box: row 0 columns 16..25 (x = 0..9), rows 1..9 columns 7..25 (x = -9..9).
Cell (x, y) has bit index 32*y + x + 16. -/
def V : Nat := (2^26 - 2^16) ||| (List.range 9).foldl (fun acc r => acc ||| ((2^26 - 2^7) <<< (32*(r+1)))) 0
/-- the origin (0, 0) -/
def O : Nat := 65536
/-- bits of all cells edge-adjacent to a cell of `S` -/
def sh (S : Nat) : Nat := (S <<< 1) ||| (S >>> 1) ||| (S <<< 32) ||| (S >>> 32)
/-- flood fill inside `T` from `R`, at most `f` rounds, stopping early at a fixed point -/
def spread : Nat → Nat → Nat → Nat
  | 0, _, R => R
  | f+1, T, R => if Nat.beq ((R ||| sh R) &&& T) R then R else spread f T ((R ||| sh R) &&& T)
/-- `T` is connected (through the origin) -/
def conn (T : Nat) : Bool := Nat.beq (spread 10 T (T &&& O)) T
/-- the lowest set bit of `c`, as a power of two -/
def low (c : Nat) : Nat := c - (c &&& (c - 1))
/-- the lowest bit of `rest` whose removal from `T` leaves `T` connected (0 if none) -/
def lowNoncut : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f+1, T, rest =>
    if conn (T ^^^ low rest) then low rest else lowNoncut f T (rest ^^^ low rest)
/-- empty valid cells next to `S` -/
def cand (S : Nat) : Nat := (sh S &&& V) ^^^ ((sh S &&& V) &&& S)
/-- children `S ||| m` (m a bit of `c`) whose canonical parent is `S` -/
def kidsAux : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f+1, S, c =>
    if Nat.beq c 0 then [] else
    if Nat.beq (lowNoncut 10 (S ||| low c) ((S ||| low c) ^^^ O)) (low c) then
      (S ||| low c) :: kidsAux f S (c ^^^ low c)
    else kidsAux f S (c ^^^ low c)
def kids (S : Nat) : List Nat := kidsAux 40 S (cand S)
def step (L : List Nat) : List Nat := L.flatMap kids
def levels : Nat → List Nat
  | 0 => [O]
  | k+1 => step (levels k)
/-- lengths of a list and of its next `d` generations -/
def gens : Nat → List Nat → List Nat
  | 0, L => [L.length]
  | d+1, L => L.length :: gens d (step L)
def chunk (i : Nat) : List Nat := ((levels 6).drop (25*i)).take 25


/-! ## Kernel-checked counts -/
theorem ch_0 : gens 3 (chunk 0) = [25, 88, 311, 1113] := by decide +kernel
theorem ch_1 : gens 3 (chunk 1) = [25, 65, 189, 597] := by decide +kernel
theorem ch_2 : gens 3 (chunk 2) = [25, 90, 336, 1265] := by decide +kernel
theorem ch_3 : gens 3 (chunk 3) = [25, 91, 321, 1133] := by decide +kernel
theorem ch_4 : gens 3 (chunk 4) = [25, 71, 221, 739] := by decide +kernel
theorem ch_5 : gens 3 (chunk 5) = [25, 92, 326, 1144] := by decide +kernel
theorem ch_6 : gens 3 (chunk 6) = [25, 102, 424, 1733] := by decide +kernel
theorem ch_7 : gens 3 (chunk 7) = [25, 97, 367, 1372] := by decide +kernel
theorem ch_8 : gens 3 (chunk 8) = [25, 61, 155, 430] := by decide +kernel
theorem ch_9 : gens 3 (chunk 9) = [25, 91, 319, 1100] := by decide +kernel
theorem ch_10 : gens 3 (chunk 10) = [25, 87, 356, 1464] := by decide +kernel
theorem ch_11 : gens 3 (chunk 11) = [25, 92, 342, 1288] := by decide +kernel
theorem ch_12 : gens 3 (chunk 12) = [25, 83, 251, 764] := by decide +kernel
theorem ch_13 : gens 3 (chunk 13) = [25, 83, 298, 1096] := by decide +kernel
theorem ch_14 : gens 3 (chunk 14) = [25, 84, 289, 1007] := by decide +kernel
theorem ch_15 : gens 3 (chunk 15) = [25, 105, 387, 1378] := by decide +kernel
theorem ch_16 : gens 3 (chunk 16) = [25, 69, 247, 973] := by decide +kernel
theorem ch_17 : gens 3 (chunk 17) = [25, 52, 103, 202] := by decide +kernel
theorem ch_18 : gens 3 (chunk 18) = [25, 93, 340, 1263] := by decide +kernel
theorem ch_19 : gens 3 (chunk 19) = [25, 115, 466, 1799] := by decide +kernel
theorem ch_20 : gens 3 (chunk 20) = [25, 55, 117, 245] := by decide +kernel
theorem ch_21 : gens 3 (chunk 21) = [25, 87, 290, 998] := by decide +kernel
theorem ch_22 : gens 3 (chunk 22) = [25, 99, 372, 1346] := by decide +kernel
theorem ch_23 : gens 3 (chunk 23) = [25, 103, 426, 1723] := by decide +kernel
theorem ch_24 : gens 3 (chunk 24) = [25, 72, 199, 530] := by decide +kernel
theorem ch_25 : gens 3 (chunk 25) = [25, 77, 215, 574] := by decide +kernel
theorem ch_26 : gens 3 (chunk 26) = [25, 106, 439, 1750] := by decide +kernel
theorem ch_27 : gens 3 (chunk 27) = [25, 120, 486, 1848] := by decide +kernel
theorem ch_28 : gens 3 (chunk 28) = [25, 83, 295, 1077] := by decide +kernel
theorem ch_29 : gens 3 (chunk 29) = [25, 133, 589, 2417] := by decide +kernel
theorem ch_30 : gens 3 (chunk 30) = [10, 79, 434, 2078] := by decide +kernel
theorem len_small : ((List.range 7).map fun k => (levels k).length) = [1, 2, 6, 19, 63, 216, 760] := by
  decide +kernel
theorem len6 : (levels 6).length = 760 := by decide +kernel


/-! ## Bits, cells and the box -/

def inV (i : ℕ) : Prop :=
  (i / 32 = 0 ∧ 16 ≤ i % 32 ∧ i % 32 ≤ 25) ∨ (1 ≤ i / 32 ∧ i / 32 ≤ 9 ∧ 7 ≤ i % 32 ∧ i % 32 ≤ 25)

instance : DecidablePred inV := fun i => by unfold inV; infer_instance

lemma inV_lt {i : ℕ} (h : inV i) : i < 320 := by unfold inV at h; omega

lemma V_lt : V < 2 ^ 320 := by decide +kernel

lemma V_bits : ∀ i < 320, V.testBit i = decide (inV i) := by decide +kernel

lemma testBit_V (i : ℕ) : V.testBit i = true ↔ inV i := by
  by_cases h : i < 320
  · rw [V_bits i h]; simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le V_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.false_eq_true, false_iff]
    exact fun hv => h (inV_lt hv)

/-- every set bit is a valid cell of the box -/
def Good (T : ℕ) : Prop := ∀ i, T.testBit i = true → inV i

def bitsF (T : ℕ) : Finset ℕ := (range 320).filter (fun i => T.testBit i = true)

lemma mem_bitsF {T i : ℕ} : i ∈ bitsF T ↔ i < 320 ∧ T.testBit i = true := by
  simp [bitsF]

lemma mem_bitsF_of_good {T i : ℕ} (hT : Good T) : i ∈ bitsF T ↔ T.testBit i = true := by
  rw [mem_bitsF]; exact ⟨fun h => h.2, fun h => ⟨inV_lt (hT i h), h⟩⟩

lemma good_eq {T U : ℕ} (hT : Good T) (hU : Good U) (h : ∀ i, inV i → (T.testBit i = U.testBit i)) :
    T = U := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : inV i
  · exact h i hi
  · cases hT' : T.testBit i <;> cases hU' : U.testBit i
    · rfl
    · exact absurd (hU i hU') hi
    · exact absurd (hT i hT') hi
    · rfl

def cell (i : ℕ) : ℤ × ℤ := (((i % 32 : ℕ) : ℤ) - 16, ((i / 32 : ℕ) : ℤ))

lemma cell_inj : Function.Injective cell := by
  intro i j h
  simp only [cell, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : i % 32 = j % 32 := by omega
  have e2 : i / 32 = j / 32 := by omega
  omega

lemma cell_16 : cell 16 = (0, 0) := by decide

def dec (T : ℕ) : Finset (ℤ × ℤ) := (bitsF T).image cell

lemma card_dec (T : ℕ) : (dec T).card = (bitsF T).card := card_image_of_injective _ cell_inj

lemma mem_dec {T : ℕ} (hT : Good T) {p : ℤ × ℤ} : p ∈ dec T ↔ ∃ i, T.testBit i = true ∧ cell i = p := by
  simp only [dec, mem_image, mem_bitsF_of_good hT]

lemma cell_mem_dec {T i : ℕ} (hT : Good T) : cell i ∈ dec T ↔ T.testBit i = true := by
  rw [mem_dec hT]
  exact ⟨fun ⟨j, hj, e⟩ => cell_inj e ▸ hj, fun h => ⟨i, h, rfl⟩⟩

lemma dec_injOn {T U : ℕ} (hT : Good T) (hU : Good U) (h : dec T = dec U) : T = U := by
  apply good_eq hT hU
  intro i _
  have := cell_mem_dec (i := i) hT
  rw [h, cell_mem_dec hU] at this
  cases a : T.testBit i <;> cases b : U.testBit i <;> simp_all

/-! ## Neighbours -/

def nbr (i j : ℕ) : Prop := j = i + 1 ∨ i = j + 1 ∨ j = i + 32 ∨ i = j + 32

lemma testBit_sh (S j : ℕ) : (sh S).testBit j = true ↔ ∃ i, S.testBit i = true ∧ nbr i j := by
  simp only [sh, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, nbr]
  constructor
  · rintro (((⟨h1, h⟩ | h) | ⟨h1, h⟩) | h)
    · exact ⟨j - 1, h, by omega⟩
    · exact ⟨1 + j, h, by omega⟩
    · exact ⟨j - 32, h, by omega⟩
    · exact ⟨32 + j, h, by omega⟩
  · rintro ⟨i, hi, h | h | h | h⟩ <;> subst h
    · left; left; left; exact ⟨by omega, by simpa using hi⟩
    · left; left; right; simpa [Nat.add_comm] using hi
    · left; right; exact ⟨by omega, by simpa using hi⟩
    · right; simpa [Nat.add_comm] using hi

lemma grid_adj_cell {i j : ℕ} (hi : inV i) (hj : inV j) : grid.Adj (cell i) (cell j) ↔ nbr i j := by
  unfold inV at hi hj
  simp only [grid, SimpleGraph.fromRel_adj, cell, ne_eq, Prod.mk.injEq, nbr]
  constructor
  · rintro ⟨_, h⟩; omega
  · intro h; constructor <;> omega

def cg : SimpleGraph ℕ := SimpleGraph.fromRel fun i j => j = i + 1 ∨ j = i + 32

lemma cg_adj {i j : ℕ} : cg.Adj i j ↔ nbr i j := by
  simp only [cg, SimpleGraph.fromRel_adj, nbr, ne_eq]; omega

/-! ## Transfer of connectivity between codes and cells -/

noncomputable def cellEquiv (T : ℕ) : (bitsF T : Set ℕ) ≃ (dec T : Set (ℤ × ℤ)) :=
  Equiv.ofBijective (fun x => ⟨cell x.1, mem_image_of_mem cell x.2⟩)
    ⟨fun x y h => Subtype.ext (cell_inj (congrArg Subtype.val h)), fun y => by
      obtain ⟨i, hi, e⟩ := mem_image.mp y.2
      exact ⟨⟨i, hi⟩, Subtype.ext e⟩⟩

noncomputable def cellIso (T : ℕ) (hT : Good T) :
    cg.induce (bitsF T : Set ℕ) ≃g grid.induce (dec T : Set (ℤ × ℤ)) where
  toEquiv := cellEquiv T
  map_rel_iff' := by
    intro a b
    have ha : inV a.1 := hT _ (mem_bitsF.mp a.2).2
    have hb : inV b.1 := hT _ (mem_bitsF.mp b.2).2
    change grid.Adj (cell a.1) (cell b.1) ↔ cg.Adj a.1 b.1
    rw [grid_adj_cell ha hb, cg_adj]

lemma isPoly_iff {T : ℕ} (hT : Good T) (h16 : T.testBit 16 = true) :
    OMA.S_arxiv_2211_14909.IsPoly (dec T) ↔ (cg.induce (bitsF T : Set ℕ)).Connected := by
  rw [(cellIso T hT).connected_iff]
  unfold OMA.S_arxiv_2211_14909.IsPoly
  constructor
  · exact fun h => h.2.2
  · intro h
    refine ⟨?_, ?_, h⟩
    · rw [← cell_16, cell_mem_dec hT]; exact h16
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := (mem_dec hT).mp hc
      have := hT i hi
      unfold inV at this
      simp only [cell]
      omega

/-! ## Flood fill -/

def oV {T : ℕ} (h16 : T.testBit 16 = true) : (bitsF T : Set ℕ) := ⟨16, mem_bitsF.mpr ⟨by norm_num, h16⟩⟩

section spread
variable (T : ℕ)

lemma spread_sub : ∀ (f R : ℕ), (∀ i, R.testBit i = true → T.testBit i = true) →
    ∀ i, (spread f T R).testBit i = true → T.testBit i = true := by
  intro f
  induction f with
  | zero => intro R hR; simpa [spread] using hR
  | succ f ih =>
    intro R hR
    simp only [spread]
    split_ifs
    · exact hR
    · apply ih
      intro i h
      simp only [Nat.testBit_and, Bool.and_eq_true] at h
      exact h.2

variable {T}
variable (hT : Good T) (h16 : T.testBit 16 = true)
include hT h16



/-- every bit of the result is reachable from the origin -/
lemma spread_reach : ∀ (f R : ℕ), (∀ i, R.testBit i = true → ∃ hi : i ∈ bitsF T,
      (cg.induce (bitsF T : Set ℕ)).Reachable (oV h16) ⟨i, hi⟩) →
    ∀ i, (spread f T R).testBit i = true → ∃ hi : i ∈ bitsF T, (cg.induce (bitsF T : Set ℕ)).Reachable (oV h16) ⟨i, hi⟩ := by
  intro f
  induction f with
  | zero => intro R hR; simpa [spread] using hR
  | succ f ih =>
    intro R hR
    simp only [spread]
    split_ifs
    · exact hR
    · apply ih
      intro i h
      simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨h1 | h1, h2⟩ := h
      · exact hR i h1
      · obtain ⟨k, hk, hnb⟩ := (testBit_sh R i).mp h1
        obtain ⟨hk', rk⟩ := hR k hk
        have hi : i ∈ bitsF T := (mem_bitsF_of_good hT).mpr h2
        refine ⟨hi, rk.trans ?_⟩
        apply SimpleGraph.Adj.reachable
        show cg.Adj k i
        exact cg_adj.mpr hnb

lemma walk_closed (R : ℕ) (hc : (R ||| sh R) &&& T = R) :
    ∀ {u v : (bitsF T : Set ℕ)} (p : (cg.induce (bitsF T : Set ℕ)).Walk u v), R.testBit u.1 = true → R.testBit v.1 = true := by
  intro u v p
  induction p with
  | nil => exact id
  | @cons a b c hab p ihp =>
    intro ha
    apply ihp
    rw [← hc]
    simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨Or.inr ((testBit_sh R b.1).mpr ⟨a.1, ha, cg_adj.mp hab⟩), ?_⟩
    exact (mem_bitsF_of_good hT).mp b.2

/-- after `f` rounds every vertex within distance `m + f` is reached -/
lemma spread_ball : ∀ (f m R : ℕ), (∀ i, R.testBit i = true → T.testBit i = true) →
    (∀ (v : (bitsF T : Set ℕ)) (p : (cg.induce (bitsF T : Set ℕ)).Walk (oV h16) v), p.length ≤ m → R.testBit v.1 = true) →
    ∀ (v : (bitsF T : Set ℕ)) (p : (cg.induce (bitsF T : Set ℕ)).Walk (oV h16) v), p.length ≤ m + f →
      (spread f T R).testBit v.1 = true := by
  intro f
  induction f with
  | zero => intro m R _ hball v p hp; exact hball v p hp
  | succ f ih =>
    intro m R hR hball v p hp
    simp only [spread]
    split_ifs with hfix
    · have hc : (R ||| sh R) &&& T = R := Nat.eq_of_beq_eq_true hfix
      exact walk_closed hT h16 R hc p (hball _ SimpleGraph.Walk.nil (Nat.zero_le _))
    · refine ih (m + 1) _ ?_ ?_ v p (by omega)
      · intro i h
        simp only [Nat.testBit_and, Bool.and_eq_true] at h
        exact h.2
      · intro w q hq
        simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨?_, (mem_bitsF_of_good hT).mp w.2⟩
        by_cases hm : q.length ≤ m
        · exact Or.inl (hball w q hm)
        · right
          -- the vertex before `w` on `q` is within distance `m`
          cases hr : q.reverse with
          | nil =>
            have : q.reverse.length = 0 := by rw [hr]; rfl
            rw [SimpleGraph.Walk.length_reverse] at this
            omega
          | @cons _ k _ hwk r =>
            have hlen : q.reverse.length = r.length + 1 := by rw [hr]; rfl
            rw [SimpleGraph.Walk.length_reverse] at hlen
            have hk : R.testBit k.1 = true := hball k r.reverse (by
              rw [SimpleGraph.Walk.length_reverse]; omega)
            exact (testBit_sh R w.1).mpr ⟨k.1, hk, (cg_adj.mp hwk.symm)⟩

end spread

lemma testBit_O (i : ℕ) : O.testBit i = decide (i = 16) := by
  rw [show O = 2 ^ 16 by rfl, Nat.testBit_two_pow]
  by_cases h : i = 16 <;> simp [h, eq_comm]

lemma conn_iff {T : ℕ} (hT : Good T) (h16 : T.testBit 16 = true) (hcard : (bitsF T).card ≤ 11) :
    conn T = true ↔ (cg.induce (bitsF T : Set ℕ)).Connected := by
  have hR0sub : ∀ i, (T &&& O).testBit i = true → T.testBit i = true := by
    intro i h; simp only [Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hR0 : ∀ i, (T &&& O).testBit i = true → i = 16 := by
    intro i h
    simp only [Nat.testBit_and, Bool.and_eq_true, testBit_O, decide_eq_true_eq] at h
    exact h.2
  constructor
  · intro hc
    have he : spread 10 T (T &&& O) = T := Nat.eq_of_beq_eq_true hc
    have : Nonempty (bitsF T : Set ℕ) := ⟨oV h16⟩
    have reach : ∀ v : (bitsF T : Set ℕ), (cg.induce (bitsF T : Set ℕ)).Reachable (oV h16) v := by
      intro v
      have hv : (spread 10 T (T &&& O)).testBit v.1 = true := by
        rw [he]; exact (mem_bitsF_of_good hT).mp v.2
      obtain ⟨_, r⟩ := spread_reach hT h16 10 (T &&& O) (by
        intro i h
        have := hR0 i h
        subst this
        exact ⟨(oV h16).2, SimpleGraph.Reachable.refl _⟩) v.1 hv
      exact r
    exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
  · intro hconn
    have hsub := spread_sub T 10 (T &&& O) hR0sub
    have hball := spread_ball hT h16 10 0 (T &&& O) hR0sub (by
      intro v p hp
      have h0 : p.length = 0 := by omega
      have hv : oV h16 = v := SimpleGraph.Walk.eq_of_length_eq_zero h0
      subst hv
      simp only [Nat.testBit_and, Bool.and_eq_true, testBit_O, decide_eq_true_eq]
      exact ⟨h16, rfl⟩)
    have he : spread 10 T (T &&& O) = T := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases hs : (spread 10 T (T &&& O)).testBit i
      · cases ht : T.testBit i
        · rfl
        · exfalso
          have hi : i ∈ bitsF T := (mem_bitsF_of_good hT).mpr ht
          obtain ⟨p⟩ := hconn.preconnected (oV h16) ⟨i, hi⟩
          have hp := (p.bypass_isPath).length_lt
          rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hp
          have := hball ⟨i, hi⟩ p.bypass (by omega)
          rw [hs] at this
          exact Bool.false_ne_true this
      · exact (hsub i hs).symm
    unfold conn
    rw [he]
    exact Nat.beq_refl T

/-! ## Lowest bit -/

lemma low_spec {c : ℕ} (hc : c ≠ 0) :
    ∃ j, c.testBit j = true ∧ (∀ i < j, c.testBit i = false) ∧ low c = 2 ^ j := by
  obtain ⟨j, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hc
  obtain ⟨q, rfl⟩ := hm
  have e1 : 2 ^ j * (2 * q + 1) = 2 ^ (j + 1) * q + 2 ^ j := by ring
  have hlt : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have e2 : 2 ^ j * (2 * q + 1) - 1 = 2 ^ (j + 1) * q + (2 ^ j - 1) := by rw [e1]; omega
  have hand : (2 ^ j * (2 * q + 1)) &&& (2 ^ j * (2 * q + 1) - 1) = 2 ^ (j + 1) * q + 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, e2, e1, Nat.testBit_two_pow_mul_add _ hlt,
      Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ j - 1 < 2 ^ (j + 1)),
      Nat.testBit_two_pow_mul_add _ (by positivity : 0 < 2 ^ (j + 1))]
    split_ifs with h
    · rw [Nat.testBit_two_pow, Nat.zero_testBit, Nat.testBit_two_pow_sub_one]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    · simp
  refine ⟨j, ?_, ?_, ?_⟩
  · rw [e1, Nat.testBit_two_pow_mul_add _ hlt]; simp [Nat.testBit_two_pow_self]
  · intro i hi
    rw [e1, Nat.testBit_two_pow_mul_add _ hlt, if_pos (by omega), Nat.testBit_two_pow]
    simp only [decide_eq_false_iff_not]; omega
  · unfold low; rw [hand, e1]; omega

lemma testBit_xor_two_pow (c j i : ℕ) : (c ^^^ 2 ^ j).testBit i = (c.testBit i ^^ decide (j = i)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

lemma testBit_or_two_pow (c j i : ℕ) : (c ||| 2 ^ j).testBit i = (c.testBit i || decide (j = i)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

/-- number of set bits (all our numbers are below 2^320) -/
def pc (c : ℕ) : ℕ := (bitsF c).card

lemma pc_xor {c j : ℕ} (hj : c.testBit j = true) (hj' : j < 320) : pc (c ^^^ 2 ^ j) + 1 = pc c := by
  unfold pc
  have : bitsF c = insert j (bitsF (c ^^^ 2 ^ j)) := by
    ext i
    simp only [mem_insert, mem_bitsF, testBit_xor_two_pow]
    by_cases h : i = j
    · subst h; simp [hj, hj']
    · simp [h, Ne.symm h]
  rw [this, card_insert_of_notMem]
  rw [mem_bitsF, testBit_xor_two_pow, hj]
  simp

lemma pc_zero {c : ℕ} (hc : c < 2 ^ 320) (h : pc c = 0) : c = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit]
  by_contra hne
  have hi : c.testBit i = true := by simpa using hne
  have hi' : i < 320 := by
    by_contra hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
    exact Bool.false_ne_true hi
  have : i ∈ bitsF c := mem_bitsF.mpr ⟨hi', hi⟩
  unfold pc at h
  rw [card_eq_zero] at h
  rw [h] at this
  simp at this

/-! ## Iteration lemmas -/

lemma bit_lt {x i : ℕ} (hx : x < 2 ^ 320) (h : x.testBit i = true) : i < 320 := by
  by_contra hi
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h

lemma xor_lt {x y : ℕ} (hx : x < 2 ^ 320) (hy : y < 2 ^ 320) : x ^^^ y < 2 ^ 320 :=
  Nat.xor_lt_two_pow hx hy

lemma beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

lemma lowNoncut_eq : ∀ (f T rest j : ℕ), rest < 2 ^ 320 → rest.testBit j = true → conn (T ^^^ 2 ^ j) = true →
    (∀ i < j, rest.testBit i = true → conn (T ^^^ 2 ^ i) = false) → pc rest ≤ f →
    lowNoncut f T rest = 2 ^ j := by
  intro f
  induction f with
  | zero =>
    intro T rest j hlt hj _ _ hpc
    exfalso
    have := pc_zero hlt (by omega)
    subst this
    simp at hj
  | succ f ih =>
    intro T rest j hlt hj hcj hmin hpc
    have h0 : rest ≠ 0 := by rintro rfl; simp at hj
    obtain ⟨j0, hj0, hlow, hl⟩ := low_spec h0
    simp only [lowNoncut, hl]
    have hle : j0 ≤ j := by
      by_contra h
      have := hlow j (by omega)
      rw [hj] at this
      exact Bool.noConfusion this
    rcases Nat.lt_or_eq_of_le hle with hlt' | heq
    · rw [hmin j0 hlt' hj0]
      simp only [Bool.false_eq_true, if_false]
      have hj0' : j0 < 320 := bit_lt hlt hj0
      apply ih T _ j (xor_lt hlt (Nat.pow_lt_pow_right (by norm_num) hj0'))
      · rw [testBit_xor_two_pow]; simp [Nat.ne_of_lt hlt', hj]
      · exact hcj
      · intro i hi hr
        rw [testBit_xor_two_pow] at hr
        apply hmin i hi
        by_cases e : j0 = i
        · subst e; simp [hj0] at hr
        · simpa [e] using hr
      · have := pc_xor hj0 hj0'; omega
    · subst heq; simp [hcj]

lemma mem_kidsAux : ∀ (f S c T : ℕ), T ∈ kidsAux f S c →
    ∃ j, c.testBit j = true ∧ T = S ||| 2 ^ j ∧ lowNoncut 10 T (T ^^^ O) = 2 ^ j := by
  intro f
  induction f with
  | zero => intro S c T h; simp [kidsAux] at h
  | succ f ih =>
    intro S c T h
    by_cases hc : c = 0
    · subst hc; simp [kidsAux] at h
    · obtain ⟨j, hj, -, hl⟩ := low_spec hc
      simp only [kidsAux, beq_false_of_ne hc, Bool.false_eq_true, if_false, hl] at h
      have hrest : ∀ T, T ∈ kidsAux f S (c ^^^ 2 ^ j) →
          ∃ j, c.testBit j = true ∧ T = S ||| 2 ^ j ∧ lowNoncut 10 T (T ^^^ O) = 2 ^ j := by
        intro T hT
        obtain ⟨k, hk, h1, h2⟩ := ih S _ T hT
        refine ⟨k, ?_, h1, h2⟩
        rw [testBit_xor_two_pow] at hk
        by_cases e : j = k
        · subst e; simp [hj] at hk
        · simpa [e] using hk
      split_ifs at h with hacc
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨j, hj, rfl, Nat.eq_of_beq_eq_true hacc⟩
        · exact hrest T h
      · exact hrest T h

lemma kidsAux_nodup : ∀ (f S c : ℕ), (∀ j, c.testBit j = true → S.testBit j = false) →
    (kidsAux f S c).Nodup := by
  intro f
  induction f with
  | zero => intro S c _; simp [kidsAux]
  | succ f ih =>
    intro S c hc
    by_cases h0 : c = 0
    · subst h0; simp [kidsAux]
    · obtain ⟨j, hj, -, hl⟩ := low_spec h0
      have hsub : ∀ k, (c ^^^ 2 ^ j).testBit k = true → S.testBit k = false := by
        intro k hk
        rw [testBit_xor_two_pow] at hk
        apply hc k
        by_cases e : j = k
        · subst e; simp [hj] at hk
        · simpa [e] using hk
      simp only [kidsAux, beq_false_of_ne h0, Bool.false_eq_true, if_false, hl]
      split_ifs
      · refine List.nodup_cons.mpr ⟨?_, ih S _ hsub⟩
        intro hmem
        obtain ⟨k, hk, he, -⟩ := mem_kidsAux f S _ _ hmem
        rw [testBit_xor_two_pow] at hk
        have hkj : k ≠ j := by
          intro e; subst e; simp [hj] at hk
        have := congrArg (fun n => n.testBit j) he
        simp only [testBit_or_two_pow, hc j hj] at this
        simp [hkj] at this
      · exact ih S _ hsub

lemma mem_kidsAux_of : ∀ (f S c j : ℕ), c < 2 ^ 320 → c.testBit j = true →
    lowNoncut 10 (S ||| 2 ^ j) ((S ||| 2 ^ j) ^^^ O) = 2 ^ j → pc c ≤ f →
    S ||| 2 ^ j ∈ kidsAux f S c := by
  intro f
  induction f with
  | zero =>
    intro S c j hlt hj _ hpc
    exfalso
    have := pc_zero hlt (by omega)
    subst this
    simp at hj
  | succ f ih =>
    intro S c j hlt hj hacc hpc
    have h0 : c ≠ 0 := by rintro rfl; simp at hj
    obtain ⟨j0, hj0, -, hl⟩ := low_spec h0
    have hj0' : j0 < 320 := bit_lt hlt hj0
    simp only [kidsAux, beq_false_of_ne h0, Bool.false_eq_true, if_false, hl]
    by_cases e : j0 = j
    · subst e
      rw [if_pos (by rw [hacc]; exact Nat.beq_refl _)]
      exact List.mem_cons_self
    · have hrest : S ||| 2 ^ j ∈ kidsAux f S (c ^^^ 2 ^ j0) := by
        apply ih
        · exact xor_lt hlt (Nat.pow_lt_pow_right (by norm_num) hj0')
        · rw [testBit_xor_two_pow]; simp [e, hj]
        · exact hacc
        · have := pc_xor hj0 hj0'; omega
      split_ifs
      · exact List.mem_cons_of_mem _ hrest
      · exact hrest

/-! ## Candidates -/

lemma testBit_cand (S j : ℕ) :
    (cand S).testBit j = true ↔ inV j ∧ S.testBit j = false ∧ ∃ i, S.testBit i = true ∧ nbr i j := by
  simp only [cand, Nat.testBit_xor, Nat.testBit_and]
  rw [← testBit_sh, ← testBit_V]
  cases (sh S).testBit j <;> cases V.testBit j <;> cases S.testBit j <;> simp

lemma cand_lt (S : ℕ) : cand S < 2 ^ 320 := by
  have h1 : sh S &&& V < 2 ^ 320 := lt_of_le_of_lt Nat.and_le_right V_lt
  exact xor_lt h1 (lt_of_le_of_lt Nat.and_le_left h1)

lemma pc_cand {S : ℕ} (hg : Good S) (hS : pc S ≤ 10) : pc (cand S) ≤ 40 := by
  unfold pc at *
  have hsub : bitsF (cand S) ⊆ (bitsF S).image (· + 1) ∪ (bitsF S).image (· - 1) ∪
      (bitsF S).image (· + 32) ∪ (bitsF S).image (· - 32) := by
    intro j hj
    obtain ⟨i, hi, hnb⟩ := ((testBit_cand S j).mp (mem_bitsF.mp hj).2).2.2
    have hiF : i ∈ bitsF S := (mem_bitsF_of_good hg).mpr hi
    simp only [mem_union, mem_image]
    unfold nbr at hnb
    rcases hnb with h | h | h | h
    · left; left; left; exact ⟨i, hiF, h.symm⟩
    · left; left; right; exact ⟨i, hiF, by omega⟩
    · left; right; exact ⟨i, hiF, h.symm⟩
    · right; exact ⟨i, hiF, by omega⟩
  have h0 := card_le_card hsub
  have h1 := card_union_le ((bitsF S).image (· + 1) ∪ (bitsF S).image (· - 1) ∪
      (bitsF S).image (· + 32)) ((bitsF S).image (· - 32))
  have h2 := card_union_le ((bitsF S).image (· + 1) ∪ (bitsF S).image (· - 1))
      ((bitsF S).image (· + 32))
  have h3 := card_union_le ((bitsF S).image (· + 1)) ((bitsF S).image (· - 1))
  have i1 := card_image_le (s := bitsF S) (f := (· + 1))
  have i2 := card_image_le (s := bitsF S) (f := (· - 1))
  have i3 := card_image_le (s := bitsF S) (f := (· + 32))
  have i4 := card_image_le (s := bitsF S) (f := (· - 32))
  omega


/-! ## Graph lemmas on cells -/

lemma reach_mono {S U : Finset (ℤ × ℤ)} (h : S ⊆ U) {a b : ℤ × ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (r : (grid.induce (S : Set (ℤ × ℤ))).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (grid.induce (U : Set (ℤ × ℤ))).Reachable ⟨a, h ha⟩ ⟨b, h hb⟩ := by
  obtain ⟨p⟩ := r
  let f : grid.induce (S : Set (ℤ × ℤ)) →g grid.induce (U : Set (ℤ × ℤ)) :=
    ⟨fun x => ⟨x.1, h x.2⟩, fun hxy => hxy⟩
  exact ⟨p.map f⟩

lemma connected_insert {S : Finset (ℤ × ℤ)} (hS : (grid.induce (S : Set (ℤ × ℤ))).Connected)
    {u v : ℤ × ℤ} (hv : v ∈ S) (hadj : grid.Adj v u) :
    (grid.induce ((insert u S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Connected := by
  have hsub : S ⊆ insert u S := subset_insert u S
  have : Nonempty ((insert u S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := ⟨⟨v, hsub hv⟩⟩
  have hr : ∀ x : ((insert u S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)),
      (grid.induce ((insert u S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Reachable x ⟨v, hsub hv⟩ := by
    intro x
    rcases mem_insert.mp x.2 with hx | hx
    · apply SimpleGraph.Adj.reachable
      show grid.Adj x.1 v
      rw [hx]; exact hadj.symm
    · exact reach_mono hsub hx hv (hS.preconnected ⟨x.1, hx⟩ ⟨v, hv⟩)
  exact ⟨fun x y => (hr x).trans (hr y).symm⟩

lemma walk_avoid {S : Finset (ℤ × ℤ)} {u : ℤ × ℤ} {a b : (S : Set (ℤ × ℤ))}
    (p : (grid.induce (S : Set (ℤ × ℤ))).Walk a b) (hu : ∀ x ∈ p.support, x.1 ≠ u) :
    (grid.induce ((S.erase u : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Reachable
      ⟨a.1, mem_erase.mpr ⟨hu a p.start_mem_support, a.2⟩⟩
      ⟨b.1, mem_erase.mpr ⟨hu b p.end_mem_support, b.2⟩⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hadj rest ih =>
    have hx : x.1 ≠ u := hu x (by simp)
    have hrest : ∀ w ∈ rest.support, w.1 ≠ u := fun w hw => hu w (by simp [hw])
    have hy : y.1 ≠ u := hrest y rest.start_mem_support
    have hstep : (grid.induce ((S.erase u : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Adj
        ⟨x.1, mem_erase.mpr ⟨hx, x.2⟩⟩ ⟨y.1, mem_erase.mpr ⟨hy, y.2⟩⟩ := hadj
    exact hstep.reachable.trans (ih hrest)

/-- a polyomino with at least two cells has a non-cut cell other than the origin -/
lemma exists_noncut {S : Finset (ℤ × ℤ)} (hS : OMA.S_arxiv_2211_14909.IsPoly S) (h2 : 2 ≤ S.card) :
    ∃ u ∈ S, u ≠ (0, 0) ∧ OMA.S_arxiv_2211_14909.IsPoly (S.erase u) := by
  classical
  obtain ⟨h0, hval, hconn⟩ := hS
  let G := grid.induce (S : Set (ℤ × ℤ))
  let o : (S : Set (ℤ × ℤ)) := ⟨(0, 0), h0⟩
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image (Finset.univ : Finset (S : Set (ℤ × ℤ)))
    (fun v => G.dist o v) ⟨o, mem_univ _⟩
  have hu_ne : u ≠ o := by
    intro hEq
    obtain ⟨w, hw, hw0⟩ : ∃ w ∈ S, w ≠ (0, 0) := by
      by_contra hall
      push Not at hall
      have : S ⊆ {(0, 0)} := fun x hx => mem_singleton.mpr (hall x hx)
      have := card_le_card this
      simp at this; omega
    have h1 := hu ⟨w, hw⟩ (mem_univ _)
    rw [hEq, SimpleGraph.dist_self] at h1
    have h2' : G.dist o ⟨w, hw⟩ = 0 := by omega
    rw [(hconn.preconnected o ⟨w, hw⟩).dist_eq_zero_iff] at h2'
    exact hw0 (congrArg Subtype.val h2').symm
  refine ⟨u.1, u.2, fun h => hu_ne (Subtype.ext h), ?_⟩
  have h0' : ((0 : ℤ), (0 : ℤ)) ∈ S.erase u.1 := mem_erase.mpr ⟨fun h => hu_ne (Subtype.ext h.symm), h0⟩
  refine ⟨h0', fun c hc => hval c (mem_of_mem_erase hc), ?_⟩
  have : Nonempty ((S.erase u.1 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := ⟨⟨_, h0'⟩⟩
  have hreach : ∀ w : ((S.erase u.1 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)),
      (grid.induce ((S.erase u.1 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Reachable ⟨_, h0'⟩ w := by
    intro w
    have hwS : w.1 ∈ S := mem_of_mem_erase w.2
    have hwu : w.1 ≠ u.1 := (mem_erase.mp w.2).1
    obtain ⟨p, hp⟩ := (hconn.preconnected o ⟨w.1, hwS⟩).exists_walk_length_eq_dist
    have avoid : ∀ x ∈ p.support, x.1 ≠ u.1 := by
      intro x hx hxu
      have hxeq : x = u := Subtype.ext hxu
      subst hxeq
      have hsum : (p.takeUntil x hx).length + (p.dropUntil x hx).length = p.length := by
        rw [← SimpleGraph.Walk.length_append, p.take_spec hx]
      have hdrop : 0 < (p.dropUntil x hx).length := by
        by_contra h0
        have := SimpleGraph.Walk.eq_of_length_eq_zero (show (p.dropUntil x hx).length = 0 by omega)
        exact hwu (congrArg Subtype.val this).symm
      have h1 : G.dist o x ≤ (p.takeUntil x hx).length := SimpleGraph.dist_le _
      have h2 := hu ⟨w.1, hwS⟩ (mem_univ _)
      have key : (p.takeUntil x hx).length + (p.dropUntil x hx).length ≤ (p.takeUntil x hx).length := by
        calc _ = p.length := hsum
          _ = G.dist o ⟨w.1, hwS⟩ := hp
          _ ≤ G.dist o x := h2
          _ ≤ _ := h1
      omega
    exact walk_avoid p avoid
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

/-- a non-origin cell of a polyomino has a neighbour among the other cells -/
lemma exists_adj {S : Finset (ℤ × ℤ)} (hS : OMA.S_arxiv_2211_14909.IsPoly S) {u : ℤ × ℤ} (hu : u ∈ S) (hu0 : u ≠ (0, 0)) :
    ∃ v ∈ S.erase u, grid.Adj v u := by
  obtain ⟨h0, -, hconn⟩ := hS
  obtain ⟨p⟩ := hconn.preconnected ⟨u, hu⟩ ⟨(0, 0), h0⟩
  cases p with
  | nil => exact absurd rfl hu0
  | @cons _ c _ hadj _ =>
    have hne : c.1 ≠ u := fun h => (grid.induce (S : Set (ℤ × ℤ))).ne_of_adj hadj (Subtype.ext h.symm)
    exact ⟨c.1, mem_erase.mpr ⟨hne, c.2⟩, (grid.adj_comm _ _).mp hadj⟩

lemma walk_coord {S : Finset (ℤ × ℤ)} {a b : (S : Set (ℤ × ℤ))}
    (p : (grid.induce (S : Set (ℤ × ℤ))).Walk a b) :
    b.1.1 - a.1.1 ≤ p.length ∧ a.1.1 - b.1.1 ≤ p.length ∧
      b.1.2 - a.1.2 ≤ p.length ∧ a.1.2 - b.1.2 ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z hadj rest ih =>
    have h : grid.Adj x.1 y.1 := hadj
    simp only [grid, SimpleGraph.fromRel_adj] at h
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

def code (p : ℤ × ℤ) : ℕ := (p.2 * 32 + p.1 + 16).toNat

lemma code_cell (i : ℕ) : code (cell i) = i := by
  simp only [code, cell]
  omega

lemma box {S : Finset (ℤ × ℤ)} (hS : OMA.S_arxiv_2211_14909.IsPoly S) (hc : S.card ≤ 10) {p : ℤ × ℤ} (hp : p ∈ S) :
    inV (code p) ∧ cell (code p) = p := by
  obtain ⟨h0, hval, hconn⟩ := hS
  obtain ⟨q⟩ := hconn.preconnected ⟨(0, 0), h0⟩ ⟨p, hp⟩
  have hlt := q.bypass_isPath.length_lt
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hlt
  have hb := walk_coord q.bypass
  simp only at hb
  have hv := hval p hp
  obtain ⟨x, y⟩ := p
  simp only at hb hv
  have hlen : (q.bypass.length : ℤ) ≤ 9 := by omega
  unfold inV
  simp only [code, cell, Prod.mk.injEq]
  omega

lemma cell_valid {i : ℕ} (h : inV i) : 0 < (cell i).2 ∨ ((cell i).2 = 0 ∧ 0 ≤ (cell i).1) := by
  unfold inV at h; simp only [cell]; omega

/-! ## Bit-level facts about one growth step -/

lemma good_lt {T : ℕ} (hT : Good T) : T < 2 ^ 320 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases h : T.testBit i
  · rfl
  · exact absurd (inV_lt (hT i h)) (by omega)

lemma bitsF_or {S j : ℕ} (hj : j < 320) : bitsF (S ||| 2 ^ j) = insert j (bitsF S) := by
  ext i
  simp only [mem_insert, mem_bitsF, testBit_or_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, h | h⟩
    · exact Or.inr ⟨hi, h⟩
    · exact Or.inl h.symm
  · rintro (h | ⟨hi, h⟩)
    · subst h; exact ⟨hj, Or.inr rfl⟩
    · exact ⟨hi, Or.inl h⟩

lemma good_or {S j : ℕ} (hS : Good S) (hj : inV j) : Good (S ||| 2 ^ j) := by
  intro i h
  rw [testBit_or_two_pow] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact hS i h
  · exact h ▸ hj

lemma good_xor {S j : ℕ} (hS : Good S) (hj : S.testBit j = true) : Good (S ^^^ 2 ^ j) := by
  intro i h
  rw [testBit_xor_two_pow] at h
  by_cases e : j = i
  · subst e; exact hS _ hj
  · simp only [e, decide_false, Bool.xor_false] at h; exact hS i h

lemma xor_or_cancel {S j : ℕ} (hj : S.testBit j = false) : (S ||| 2 ^ j) ^^^ 2 ^ j = S := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_xor_two_pow, testBit_or_two_pow]
  by_cases e : j = i
  · subst e; simp [hj]
  · simp [e]

lemma dec_or {S j : ℕ} (hS : Good S) (hj : inV j) : dec (S ||| 2 ^ j) = insert (cell j) (dec S) := by
  unfold dec
  rw [bitsF_or (inV_lt hj), image_insert]

lemma dec_xor {T i : ℕ} (hT : Good T) (hi : T.testBit i = true) :
    dec (T ^^^ 2 ^ i) = (dec T).erase (cell i) := by
  ext p
  rw [mem_dec (good_xor hT hi), mem_erase, mem_dec hT]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [testBit_xor_two_pow] at hk
    by_cases e : i = k
    · subst e; simp [hi] at hk
    · simp only [e, decide_false, Bool.xor_false] at hk
      exact ⟨fun h => e (cell_inj h).symm, k, hk, rfl⟩
  · rintro ⟨hne, k, hk, rfl⟩
    have e : i ≠ k := fun h => hne (h ▸ rfl)
    refine ⟨k, ?_, rfl⟩
    rw [testBit_xor_two_pow]; simp [e, hk]

lemma pc_or {S j : ℕ} (hj : j < 320) (hn : S.testBit j = false) : pc (S ||| 2 ^ j) = pc S + 1 := by
  unfold pc
  rw [bitsF_or hj, card_insert_of_notMem]
  simp [mem_bitsF, hn]

/-! ## The levels -/

lemma bitsF_O : bitsF O = {16} := by decide +kernel

lemma levels_good : ∀ k, k ≤ 9 → ∀ T ∈ levels k,
    Good T ∧ T.testBit 16 = true ∧ pc T = k + 1 ∧ OMA.S_arxiv_2211_14909.IsPoly (dec T) := by
  intro k
  induction k with
  | zero =>
    intro _ T hT
    simp only [levels, List.mem_singleton] at hT
    subst hT
    have hO : ∀ i, O.testBit i = true ↔ i = 16 := by intro i; rw [testBit_O]; simp
    have hg : Good O := by intro i h; rw [(hO i).mp h]; decide
    refine ⟨hg, (hO 16).mpr rfl, by simp [pc, bitsF_O], ?_⟩
    rw [isPoly_iff hg ((hO 16).mpr rfl)]
    have : Nonempty (bitsF O : Set ℕ) := ⟨⟨16, by simp [bitsF_O]⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : a.1 = 16 := by simpa [bitsF_O] using a.2
    have hb : b.1 = 16 := by simpa [bitsF_O] using b.2
    have : a = b := Subtype.ext (ha.trans hb.symm)
    rw [this]
  | succ k ih =>
    intro hk T hT
    simp only [levels, step, List.mem_flatMap] at hT
    obtain ⟨S, hS, hTS⟩ := hT
    obtain ⟨hg, h16, hpc, hpoly⟩ := ih (by omega) S hS
    obtain ⟨j, hj, rfl, -⟩ := mem_kidsAux 40 S (cand S) T hTS
    obtain ⟨hjV, hjS, i, hi, hnb⟩ := (testBit_cand S j).mp hj
    refine ⟨good_or hg hjV, ?_, ?_, ?_⟩
    · rw [testBit_or_two_pow, h16]; rfl
    · rw [pc_or (inV_lt hjV) hjS, hpc]
    · rw [dec_or hg hjV]
      obtain ⟨h0, hval, hconn⟩ := hpoly
      refine ⟨mem_insert_of_mem h0, ?_, ?_⟩
      · intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact cell_valid hjV
        · exact hval c hc
      · exact connected_insert hconn ((cell_mem_dec hg).mpr hi)
          ((grid_adj_cell (hg i hi) hjV).mpr hnb)

lemma parent_of_mem_kids {S T : ℕ} (h : T ∈ kids S) : S = T ^^^ lowNoncut 10 T (T ^^^ O) := by
  obtain ⟨j, hj, rfl, hl⟩ := mem_kidsAux 40 S (cand S) T h
  rw [hl, xor_or_cancel ((testBit_cand S j).mp hj).2.1]

lemma levels_nodup : ∀ k, (levels k).Nodup := by
  intro k
  induction k with
  | zero => simp [levels]
  | succ k ih =>
    simp only [levels, step]
    rw [List.nodup_flatMap]
    refine ⟨fun S _ => kidsAux_nodup 40 S (cand S) (fun j hj => ((testBit_cand S j).mp hj).2.1), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ ih
    intro a b _ _ hab
    show List.Disjoint (kids a) (kids b)
    rw [List.disjoint_left]
    intro T ha hb
    exact hab ((parent_of_mem_kids ha).trans (parent_of_mem_kids hb).symm)

lemma conn_iff_poly {T : ℕ} (hT : Good T) (h16 : T.testBit 16 = true) (hc : pc T ≤ 11) :
    conn T = true ↔ OMA.S_arxiv_2211_14909.IsPoly (dec T) := by
  rw [conn_iff hT h16 hc, isPoly_iff hT h16]

lemma complete : ∀ k, k ≤ 9 → ∀ S : Finset (ℤ × ℤ), S.card = k + 1 → OMA.S_arxiv_2211_14909.IsPoly S →
    ∃ T ∈ levels k, dec T = S := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ S hc hS
    refine ⟨O, by simp [levels], ?_⟩
    obtain ⟨a, rfl⟩ := card_eq_one.mp hc
    have : ((0 : ℤ), (0 : ℤ)) = a := mem_singleton.mp hS.1
    subst this
    simp [dec, bitsF_O, cell_16]
  | succ k ih =>
    intro hk S hc hS
    -- the cells whose removal keeps a polyomino
    let N := S.filter (fun u => u ≠ (0, 0) ∧ OMA.S_arxiv_2211_14909.IsPoly (S.erase u))
    have hN : N.Nonempty := by
      obtain ⟨u, hu, h1, h2⟩ := exists_noncut hS (by omega)
      exact ⟨u, mem_filter.mpr ⟨hu, h1, h2⟩⟩
    obtain ⟨u, huN, umin⟩ := exists_min_image N code hN
    obtain ⟨huS, hu0, hpoly'⟩ := mem_filter.mp huN
    have hc' : (S.erase u).card = k + 1 := by rw [card_erase_of_mem huS, hc]; rfl
    obtain ⟨T', hT', hdec'⟩ := ih (by omega) (S.erase u) hc' hpoly'
    obtain ⟨hg', h16', hpc', -⟩ := levels_good k (by omega) T' hT'
    obtain ⟨hjV, hcell⟩ := box hS (by omega) huS
    set j := code u with hjdef
    have hj16 : j ≠ 16 := by
      intro h; apply hu0; rw [← hcell, h, cell_16]
    have hjT' : T'.testBit j = false := by
      cases h : T'.testBit j
      · rfl
      · exfalso
        have := (cell_mem_dec hg').mpr h
        rw [hdec', hcell] at this
        simp at this
    obtain ⟨v, hv, hadj⟩ := exists_adj hS huS hu0
    rw [← hdec'] at hv
    obtain ⟨i, hi, rfl⟩ := (mem_dec hg').mp hv
    have hcand : (cand T').testBit j = true := by
      rw [testBit_cand]
      refine ⟨hjV, hjT', i, hi, ?_⟩
      rw [← grid_adj_cell (hg' i hi) hjV, hcell]
      exact hadj
    set T := T' ||| 2 ^ j with hTdef
    have hg : Good T := good_or hg' hjV
    have hT16 : T.testBit 16 = true := by rw [testBit_or_two_pow, h16']; rfl
    have hpcT : pc T = k + 2 := by rw [pc_or (inV_lt hjV) hjT', hpc']
    have hdecT : dec T = S := by
      rw [dec_or hg' hjV, hdec', hcell, insert_erase huS]
    have hTj : T.testBit j = true := by rw [testBit_or_two_pow]; simp
    -- the canonical parent of T is T'
    have hacc : lowNoncut 10 T (T ^^^ O) = 2 ^ j := by
      apply lowNoncut_eq 10 T (T ^^^ O) j
      · exact good_lt (good_xor hg hT16)
      · rw [show O = 2 ^ 16 by rfl, testBit_xor_two_pow, hTj]; simp [Ne.symm hj16]
      · rw [show T ^^^ 2 ^ j = T' from xor_or_cancel hjT']
        rw [conn_iff_poly hg' h16' (by omega), hdec']
        exact hpoly'
      · intro i' hi' hr
        rw [show O = 2 ^ 16 by rfl, testBit_xor_two_pow] at hr
        have hne : i' ≠ 16 := by
          intro h; subst h; simp [hT16] at hr
        have hTi : T.testBit i' = true := by simpa [Ne.symm hne] using hr
        cases hcn : conn (T ^^^ 2 ^ i')
        · rfl
        · exfalso
          have hg2 := good_xor hg hTi
          have h162 : (T ^^^ 2 ^ i').testBit 16 = true := by
            rw [testBit_xor_two_pow, hT16]; simp [hne]
          have hpc2 : pc (T ^^^ 2 ^ i') + 1 = pc T := pc_xor hTi (inV_lt (hg i' hTi))
          rw [conn_iff_poly hg2 h162 (by omega), dec_xor hg hTi, hdecT] at hcn
          have hmem : cell i' ∈ N := by
            refine mem_filter.mpr ⟨?_, ?_, hcn⟩
            · rw [← hdecT]; exact (cell_mem_dec hg).mpr hTi
            · rw [← cell_16]; exact fun h => hne (cell_inj h)
          have := umin _ hmem
          rw [code_cell] at this
          omega
      · have := pc_xor hT16 (by norm_num)
        rw [show O = 2 ^ 16 by rfl]
        omega
    refine ⟨T, ?_, hdecT⟩
    simp only [levels, step, List.mem_flatMap]
    refine ⟨T', hT', ?_⟩
    apply mem_kidsAux_of 40 T' (cand T') j (cand_lt T') hcand hacc
    exact pc_cand hg' (by omega)

lemma P_eq (k : ℕ) (hk : k ≤ 9) : P (k + 1) = (levels k).length := by
  classical
  let F := ((levels k).map dec).toFinset
  have hiff : ∀ S : Finset (ℤ × ℤ), (S.card = k + 1 ∧ OMA.S_arxiv_2211_14909.IsPoly S) ↔ S ∈ F := by
    intro S
    simp only [F, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hc, hS⟩
      exact complete k hk S hc hS
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨hg, -, hpc, hpoly⟩ := levels_good k hk T hT
      exact ⟨by rw [card_dec]; exact hpc, hpoly⟩
  have hnd : ((levels k).map dec).Nodup := by
    apply (levels_nodup k).map_on
    intro a ha b hb h
    exact dec_injOn (levels_good k hk a ha).1 (levels_good k hk b hb).1 h
  unfold P
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup hnd, List.length_map]

/-! ## Assembling the counts -/

lemma gens_eq : ∀ (d : ℕ) (L : List ℕ), gens d L = (List.range (d + 1)).map (fun e => (step^[e] L).length) := by
  intro d
  induction d with
  | zero => intro L; rfl
  | succ d ih =>
    intro L
    rw [gens, ih, List.range_succ_eq_map (n := d + 1), List.map_cons, List.map_map]
    congr 1

lemma levels_six_add (e : ℕ) : levels (6 + e) = step^[e] (levels 6) := by
  induction e with
  | zero => rfl
  | succ e ih => rw [← Nat.add_assoc, levels, ih, Function.iterate_succ_apply']

lemma iter_append (e : ℕ) : ∀ (A B : List ℕ), step^[e] (A ++ B) = step^[e] A ++ step^[e] B := by
  induction e with
  | zero => intro A B; rfl
  | succ e ih => intro A B; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, step, List.flatMap_append]; exact ih _ _

lemma iter_nil : ∀ e : ℕ, step^[e] [] = [] := by
  intro e
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma iter_flatMap (e : ℕ) (g : ℕ → List ℕ) : ∀ l : List ℕ,
    (step^[e] (l.flatMap g)).length = (l.map (fun i => (step^[e] (g i)).length)).sum := by
  intro l
  induction l with
  | nil => simp only [List.flatMap_nil, List.map_nil, List.sum_nil, iter_nil, List.length_nil]
  | cons a l ih => rw [List.flatMap_cons, iter_append, List.length_append, ih, List.map_cons, List.sum_cons]

lemma split25 : ∀ (n : ℕ) (L : List ℕ), L.length ≤ 25 * n →
    L = (List.range n).flatMap (fun i => (L.drop (25 * i)).take 25) := by
  intro n
  induction n with
  | zero => intro L h; simp at h; simp [h]
  | succ n ih =>
    intro L h
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.mul_zero, List.drop_zero]
    have := ih (L.drop 25) (by simp; omega)
    conv_lhs => rw [← List.take_append_drop 25 L, this]
    congr 1
    apply List.flatMap_congr
    intro i _
    rw [List.drop_drop]
    congr 2
    omega

lemma levels6_split : levels 6 = (List.range 31).flatMap chunk :=
  split25 31 (levels 6) (by rw [len6]; norm_num)


lemma table : (List.range 31).map (fun i => gens 3 (chunk i)) = [[25, 88, 311, 1113], [25, 65, 189, 597], [25, 90, 336, 1265], [25, 91, 321, 1133], [25, 71, 221, 739], [25, 92, 326, 1144], [25, 102, 424, 1733], [25, 97, 367, 1372], [25, 61, 155, 430], [25, 91, 319, 1100], [25, 87, 356, 1464], [25, 92, 342, 1288], [25, 83, 251, 764], [25, 83, 298, 1096], [25, 84, 289, 1007], [25, 105, 387, 1378], [25, 69, 247, 973], [25, 52, 103, 202], [25, 93, 340, 1263], [25, 115, 466, 1799], [25, 55, 117, 245], [25, 87, 290, 998], [25, 99, 372, 1346], [25, 103, 426, 1723], [25, 72, 199, 530], [25, 77, 215, 574], [25, 106, 439, 1750], [25, 120, 486, 1848], [25, 83, 295, 1077], [25, 133, 589, 2417], [10, 79, 434, 2078]] := by
  rw [show List.range 31 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] from rfl]
  simp only [List.map_cons, List.map_nil, ch_0, ch_1, ch_2, ch_3, ch_4, ch_5, ch_6, ch_7, ch_8, ch_9, ch_10, ch_11, ch_12, ch_13, ch_14, ch_15, ch_16, ch_17, ch_18, ch_19, ch_20, ch_21, ch_22, ch_23, ch_24, ch_25, ch_26, ch_27, ch_28, ch_29, ch_30]

lemma gens_get (L : List ℕ) (e : ℕ) (he : e ≤ 3) : (gens 3 L)[e]! = (step^[e] L).length := by
  rw [gens_eq]; interval_cases e <;> rfl

lemma len_levels (e : ℕ) (he : e ≤ 3) :
    (levels (6 + e)).length = (([[25, 88, 311, 1113], [25, 65, 189, 597], [25, 90, 336, 1265], [25, 91, 321, 1133], [25, 71, 221, 739], [25, 92, 326, 1144], [25, 102, 424, 1733], [25, 97, 367, 1372], [25, 61, 155, 430], [25, 91, 319, 1100], [25, 87, 356, 1464], [25, 92, 342, 1288], [25, 83, 251, 764], [25, 83, 298, 1096], [25, 84, 289, 1007], [25, 105, 387, 1378], [25, 69, 247, 973], [25, 52, 103, 202], [25, 93, 340, 1263], [25, 115, 466, 1799], [25, 55, 117, 245], [25, 87, 290, 998], [25, 99, 372, 1346], [25, 103, 426, 1723], [25, 72, 199, 530], [25, 77, 215, 574], [25, 106, 439, 1750], [25, 120, 486, 1848], [25, 83, 295, 1077], [25, 133, 589, 2417], [10, 79, 434, 2078]].map (fun l : List ℕ => l[e]!))).sum := by
  rw [levels_six_add, levels6_split, iter_flatMap, ← table, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [gens_get _ _ he]

lemma len7 : (levels 7).length = 2725 := by rw [len_levels 1 (by norm_num)]; rfl
lemma len8 : (levels 8).length = 9910 := by rw [len_levels 2 (by norm_num)]; rfl
lemma len9 : (levels 9).length = 36446 := by rw [len_levels 3 (by norm_num)]; rfl

end PolyCountR1H1

theorem OMA.solution : OMA.R_arxiv_2211_14909_R1.H1 := by
  intro i
  obtain ⟨i, hi⟩ := i
  simp only
  have small : ∀ k, k < 7 → (PolyCountR1H1.levels k).length = [1, 2, 6, 19, 63, 216, 760][k]! := by
    intro k hk
    rw [← PolyCountR1H1.len_small]
    simp [hk]
  interval_cases i
  · rw [PolyCountR1H1.P_eq 0 (by norm_num), small 0 (by norm_num)]; rfl
  · rw [PolyCountR1H1.P_eq 1 (by norm_num), small 1 (by norm_num)]; rfl
  · rw [PolyCountR1H1.P_eq 2 (by norm_num), small 2 (by norm_num)]; rfl
  · rw [PolyCountR1H1.P_eq 3 (by norm_num), small 3 (by norm_num)]; rfl
  · rw [PolyCountR1H1.P_eq 4 (by norm_num), small 4 (by norm_num)]; rfl
  · rw [PolyCountR1H1.P_eq 5 (by norm_num), small 5 (by norm_num)]; rfl
  · rw [PolyCountR1H1.P_eq 6 (by norm_num), small 6 (by norm_num)]; rfl
  · rw [PolyCountR1H1.P_eq 7 (by norm_num), PolyCountR1H1.len7]; rfl
  · rw [PolyCountR1H1.P_eq 8 (by norm_num), PolyCountR1H1.len8]; rfl
  · rw [PolyCountR1H1.P_eq 9 (by norm_num), PolyCountR1H1.len9]; rfl
