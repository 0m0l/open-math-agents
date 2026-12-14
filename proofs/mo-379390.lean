import OMAStatements.S_mo_379390
import Mathlib

/-!
# A staggered rectangular obstruction
Erel Segal-Halevi's question has a negative answer. The packing started from
a staggered square array, with small tiles in the gaps. This choice was
inspired by the lower-bound configuration of Dumitrescu, Mitchell and
Sharir, *Binary Space Partitions for Axis-Parallel Segments, Rectangles,
and Hyperrectangles*, Theorem 2.3. Their partition criterion concerns
fragments. Here the leaf condition counts whole original rectangles.
The explicit packing and the finite certificate below use that condition.

The geometric part follows each tile down a guillotine tree. Once a tile
meets both sides of a cut, every descendant carrying a piece of that tile
has a budget of one leaf.
-/

namespace RectangularObstruction

open BoxIntegral OMA.S_mo_379390
open scoped Classical
noncomputable section

abbrev Hit (R J : Rect) := ¬ Disjoint (R : Set (Fin 2 → ℝ)) (J : Set _)

private theorem hit_bounds (R J : Rect) : Hit R J ↔
    ∀ i, R.lower i < J.upper i ∧ J.lower i < R.upper i := by
  rw [Hit, Set.not_disjoint_iff]
  constructor
  · rintro ⟨p, hp, hq⟩ i
    exact ⟨(hp i).1.trans_le (hq i).2, (hq i).1.trans_le (hp i).2⟩
  · intro h
    refine ⟨fun i => min (R.upper i) (J.upper i), ?_, ?_⟩
    · intro i
      exact ⟨lt_min (R.lower_lt_upper i) (h i).1, min_le_left _ _⟩
    · intro i
      exact ⟨lt_min (h i).2 (J.lower_lt_upper i), min_le_right _ _⟩

private theorem split_sets {R A B : Rect} {i : Fin 2} {t : ℝ}
    (ha : R.splitLower i t = (A : WithBot Rect))
    (hb : R.splitUpper i t = (B : WithBot Rect)) :
    (A : Set (Fin 2 → ℝ)) ∪ B = R := by
  have lo := Box.coe_splitLower (I := R) (i := i) (x := t)
  have hi := Box.coe_splitUpper (I := R) (i := i) (x := t)
  rw [ha] at lo
  rw [hb] at hi
  change (A : Set (Fin 2 → ℝ)) = _ at lo
  change (B : Set (Fin 2 → ℝ)) = _ at hi
  rw [lo, hi]
  ext p
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  grind

private theorem hits_leaf {R : Rect} {leaves : List Rect} (g : Guillotine R leaves)
    (J : Rect) (h : Hit R J) :
    0 < leaves.countP (fun L => decide (Hit L J)) := by
  induction g with
  | leaf => simp [h]
  | @cut R A B i t _ ha hb f b _ _ ih₁ ih₂ =>
    have u := split_sets ha hb
    have either : Hit A J ∨ Hit B J := by
      rw [Hit, ← u, Set.disjoint_union_left] at h
      exact not_and_or.mp h
    rw [List.countP_append]
    rcases either with hl | hr
    · have := ih₁ hl
      omega
    · have := ih₂ hr
      omega


/-- Necessary local rules on a cut tree for a specified subfamily of tiles. -/
inductive Admissible (S : Finset Rect) : Rect → Prop where
  | leaf (R : Rect) (small : (S.filter (· ≤ R)).card ≤ 1) : Admissible S R
  | cut {R A B : Rect} (i : Fin 2) (t : ℝ)
      (interior : R.lower i < t ∧ t < R.upper i)
      (lower : R.splitLower i t = (A : WithBot Rect))
      (upper : R.splitUpper i t = (B : WithBot Rect))
      (fresh : ∀ J ∈ S, Hit A J → Hit B J → J ≤ R)
      (left : Admissible S A) (right : Admissible S B) : Admissible S R

private theorem within_of_absent {R A B J : Rect}
    (u : (A : Set (Fin 2 → ℝ)) ∪ B = R) (h : J ≤ R) (absent : ¬ Hit B J) :
    J ≤ A := by
  intro p hp
  have hpR : p ∈ (R : Set (Fin 2 → ℝ)) := h hp
  rw [← u] at hpR
  exact hpR.elim id fun hpB => False.elim (absent fun hd => Set.disjoint_left.mp hd hpB hp)

private theorem admissible_of_budget (S : Finset Rect) {R : Rect} {ls : List Rect}
    (g : Guillotine R ls)
    (small : ∀ L ∈ ls, (S.filter (· ≤ L)).card ≤ 1)
    (budget : ∀ J ∈ S, ls.countP (fun L => decide (Hit L J)) ≤ if J ≤ R then 2 else 1) :
    Admissible S R := by
  induction g with
  | leaf R => exact .leaf R (small R (by simp))
  | @cut R A B i t h ha hb f b ga gb ia ib =>
    have u := split_sets ha hb
    have v : (B : Set (Fin 2 → ℝ)) ∪ A = R := (Set.union_comm _ _).trans u
    have bd (J) (hj : J ∈ S) := budget J hj
    simp only [List.countP_append] at bd
    refine .cut i t h ha hb ?_ (ia (fun L hl => small L (List.mem_append_left _ hl)) ?_)
      (ib (fun L hl => small L (List.mem_append_right _ hl)) ?_)
    · intro J hj l r
      by_contra hn
      have cap := bd J hj
      rw [if_neg hn] at cap
      have := hits_leaf ga J l
      have := hits_leaf gb J r
      omega
    · intro J hj
      have cap := bd J hj
      by_cases hp : J ≤ R
      · rw [if_pos hp] at cap
        by_cases hc : J ≤ A
        · rw [if_pos hc]
          omega
        · rw [if_neg hc]
          have other : Hit B J := by_contra fun no => hc (within_of_absent u hp no)
          have := hits_leaf gb J other
          omega
      · rw [if_neg hp] at cap
        split <;> omega
    · intro J hj
      have cap := bd J hj
      by_cases hp : J ≤ R
      · rw [if_pos hp] at cap
        by_cases hc : J ≤ B
        · rw [if_pos hc]
          omega
        · rw [if_neg hc]
          have other : Hit A J := by_contra fun no => hc (within_of_absent v hp no)
          have := hits_leaf ga J other
          omega
      · rw [if_neg hp] at cap
        split <;> omega


/-- The question for tilings would also give a successful tree for every
finite packing, by filling its complement with boxes. -/
private theorem admissible_packing (claim : type_of% @OMA.S_mo_379390.main)
    (R : Rect) (p : Prepartition R) : Admissible p.boxes R := by
  let full := p.disjUnion p.compl (p.iUnion_compl.symm ▸ disjoint_sdiff_self_right)
  have partition : full.IsPartition := Prepartition.isPartitionDisjUnionOfEqDiff p.iUnion_compl
  have sub : p.boxes ⊆ full.boxes := Finset.subset_union_left
  obtain ⟨ls, g, hs, hb⟩ := claim R full partition
  apply admissible_of_budget p.boxes g
  · intro L hl
    exact (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (hs L hl)
  · intro J hj
    rw [if_pos (p.le_of_mem hj)]
    exact hb J (sub hj)


/-- Even labels record integer boundaries, and the odd label between two
successive even labels represents the entire open unit interval. -/
private def code (x : ℝ) : ℤ :=
  if x = (⌊x⌋ : ℤ) then 2 * ⌊x⌋ else 2 * ⌊x⌋ + 1

@[simp] private theorem code_int (z : ℤ) : code (z : ℝ) = 2*z := by simp [code]

private theorem code_mono : Monotone code := by
  intro x y xy
  have ord := Int.floor_mono xy
  by_cases eq : ⌊x⌋ = ⌊y⌋
  · by_cases hy : y = (⌊y⌋ : ℤ)
    · have hx : x = (⌊x⌋ : ℤ) := le_antisymm (by rw [eq, ← hy]; exact xy) (Int.floor_le x)
      unfold code
      rw [if_pos hx,if_pos hy,eq]
    · unfold code
      split_ifs <;> omega
  · unfold code
    split_ifs <;> omega

private theorem code_eq_int {x : ℝ} {z : ℤ} : code x = 2*z ↔ x = z := by
  constructor
  · unfold code
    split_ifs with e
    · intro h
      have : ⌊x⌋ = z := by omega
      exact e.trans (by exact_mod_cast this)
    · omega
  · rintro rfl
    simp

private theorem code_rel (x : ℝ) (z : ℤ) :
    (code x < 2*z ↔ x < z) ∧ (2*z < code x ↔ (z : ℝ) < x) := by
  have le (h : x ≤ z) : code x ≤ 2*z := code_int z ▸ code_mono h
  have ge (h : (z : ℝ) ≤ x) : 2*z ≤ code x := code_int z ▸ code_mono h
  constructor
  · exact ⟨fun h => lt_of_not_ge (fun k => (ge k).not_gt h),
      fun h => lt_of_le_of_ne (le h.le) (fun e => h.ne (code_eq_int.mp e))⟩
  · exact ⟨fun h => lt_of_not_ge (fun k => (le k).not_gt h),
      fun h => lt_of_le_of_ne (ge h.le) (fun e => h.ne (code_eq_int.mp e.symm).symm)⟩

/-- The finite search uses order labels for the four faces of a cell. -/
private abbrev Label := BitVec 7

private structure Cell where
  x : Label
  y : Label
  X : Label
  Y : Label
deriving DecidableEq, Repr

private def key (x : ℝ) : Label :=
  BitVec.ofNat 7 (min 127 (code x).toNat)

private theorem key_nat (x : ℝ) : (key x).toNat = min 127 (code x).toNat := by
  change min 127 (code x).toNat % 128 = _
  exact Nat.mod_eq_of_lt (by omega)

private theorem key_mono {a b : ℝ} (hab : a ≤ b) : key a ≤ key b := by
  rw [BitVec.le_def, key_nat, key_nat]
  have h := code_mono hab
  omega

private def InteriorInteger (x : ℝ) : Prop :=
  ∃ z : ℤ, 0 < z ∧ z ≤ 63 ∧ x = z

private theorem key_rel (x : ℝ) {y : ℝ} (integral : InteriorInteger y) :
    (key x < key y ↔ x < y) ∧ (key y < key x ↔ y < x) := by
  obtain ⟨z, h₁, h₂, rfl⟩ := integral
  rcases code_rel x z with ⟨l, r⟩
  simp only [BitVec.lt_def, key_nat, code_int]
  constructor
  · rw [← l]
    omega
  · rw [← r]
    omega

private def shadow (R : Rect) : Cell :=
  ⟨key (R.lower 0), key (R.lower 1), key (R.upper 0), key (R.upper 1)⟩

private def GridTile (J : Rect) : Prop :=
  ∀ i, InteriorInteger (J.lower i) ∧ InteriorInteger (J.upper i)

private def Cell.inside (a b : Cell) : Prop :=
  b.x ≤ a.x ∧ b.y ≤ a.y ∧ a.X ≤ b.X ∧ a.Y ≤ b.Y

private def Cell.meets (a b : Cell) : Prop :=
  a.x < b.X ∧ b.x < a.X ∧ a.y < b.Y ∧ b.y < a.Y

private theorem inside_iff (J R : Rect) (h : GridTile J) :
    (shadow J).inside (shadow R) ↔ J ≤ R := by
  rw [Box.le_iff_bounds]
  rcases key_rel (R.lower 0) (h 0).1 with ⟨_,a⟩
  rcases key_rel (R.lower 1) (h 1).1 with ⟨_,b⟩
  rcases key_rel (R.upper 0) (h 0).2 with ⟨c,_⟩
  rcases key_rel (R.upper 1) (h 1).2 with ⟨d,_⟩
  have nle (v w : Label) : v ≤ w ↔ ¬ w < v := by
    simp only [BitVec.le_def, BitVec.lt_def]; omega
  simp only [Cell.inside, shadow, nle, a, b, c, d, not_lt]
  constructor
  · rintro ⟨aa,bb,cc,dd⟩
    exact ⟨fun i => by fin_cases i <;> assumption, fun i => by fin_cases i <;> assumption⟩
  · rintro ⟨lo,hi⟩
    exact ⟨lo 0,lo 1,hi 0,hi 1⟩

private theorem meets_iff (R J : Rect) (h : GridTile J) :
    (shadow R).meets (shadow J) ↔ Hit R J := by
  rw [hit_bounds]
  simp only [Cell.meets, shadow, (key_rel _ (h 0).1).2, (key_rel _ (h 1).1).2,
    (key_rel _ (h 0).2).1, (key_rel _ (h 1).2).1]
  constructor
  · rintro ⟨a,b,c,d⟩ i
    fin_cases i <;> exact ⟨by assumption,by assumption⟩
  · intro H
    exact ⟨(H 0).1,(H 0).2,(H 1).1,(H 1).2⟩


private def Cell.front (r : Cell) (i : Fin 2) (v : Label) : Cell :=
  if i = 0 then {r with X := v} else {r with Y := v}

private def Cell.back (r : Cell) (i : Fin 2) (v : Label) : Cell :=
  if i = 0 then {r with x := v} else {r with y := v}

private theorem shadow_children {R A B : Rect} {i : Fin 2} {t : ℝ}
    (h : R.lower i < t ∧ t < R.upper i)
    (ha : R.splitLower i t = (A : WithBot Rect))
    (hb : R.splitUpper i t = (B : WithBot Rect)) :
    shadow A = (shadow R).front i (key t) ∧ shadow B = (shadow R).back i (key t) := by
  have a := WithBot.coe_injective (ha.symm.trans (R.splitLower_def h))
  have b := WithBot.coe_injective (hb.symm.trans (R.splitUpper_def h))
  subst A
  subst B
  fin_cases i <;> simp [Cell.front, Cell.back, shadow, Function.update]

private def Blocks (j r : Cell) (i : Fin 2) (v : Label) : Prop :=
  (r.front i v).meets j ∧ (r.back i v).meets j ∧ ¬ j.inside r

/-- A finite obstruction is a set of cells which cannot be leaves and
which is closed under every legal choice of a coordinate cut. -/
private structure Obstruction (ts : List Cell) (bad : Cell → Prop) : Prop where
  pair : ∀ r, bad r → ∃ a ∈ ts, ∃ b ∈ ts, a ≠ b ∧ a.inside r ∧ b.inside r
  split : ∀ r, bad r → ∀ (i : Fin 2) (v : Label),
    (if i = 0 then r.x else r.y) ≤ v → v ≤ (if i = 0 then r.X else r.Y) →
    bad (r.front i v) ∨ bad (r.back i v) ∨ ∃ j ∈ ts, Blocks j r i v

private theorem obstruction_sound {ts : List Cell} {bad : Cell → Prop} (trap : Obstruction ts bad)
    {S : Finset Rect} (covers : ∀ a ∈ ts, ∃ J ∈ S, shadow J = a ∧ GridTile J)
    {R : Rect} (g : Admissible S R) : ¬ bad (shadow R) := by
  induction g with
  | leaf R small =>
    intro hr
    obtain ⟨a,ha,b,hb,ne,la,lb⟩ := trap.pair _ hr
    obtain ⟨A,hA,rfl,ga⟩ := covers a ha
    obtain ⟨B,hB,rfl,gb⟩ := covers b hb
    have memA : A ∈ S.filter (· ≤ R) := Finset.mem_filter.mpr ⟨hA,(inside_iff A R ga).mp la⟩
    have memB : B ∈ S.filter (· ≤ R) := Finset.mem_filter.mpr ⟨hB,(inside_iff B R gb).mp lb⟩
    apply ne
    exact congrArg shadow (Finset.card_le_one.mp small _ memA _ memB)
  | @cut R A B i t proper ha hb fresh _ _ ihA ihB =>
    intro hr
    obtain ⟨ca,cb⟩ := shadow_children proper ha hb
    have lo := key_mono proper.1.le
    have hi := key_mono proper.2.le
    obtain ha' | hb' | ⟨j,hj,h₁,h₂,used⟩ := trap.split _ hr i (key t)
      (by fin_cases i <;> exact lo) (by fin_cases i <;> exact hi)
    · exact ihA (ca ▸ ha')
    · exact ihB (cb ▸ hb')
    · obtain ⟨J,hJ,rfl,gj⟩ := covers j hj
      rw [← ca] at h₁
      rw [← cb] at h₂
      exact used ((inside_iff J R gj).mpr (fresh J hJ ((meets_iff A J gj).mp h₁)
        ((meets_iff B J gj).mp h₂)))

private instance (a b : Cell) : Decidable (a.inside b) := by unfold Cell.inside; infer_instance
private instance (a b : Cell) : Decidable (a.meets b) := by unfold Cell.meets; infer_instance

private def low (r : Cell) (i : Fin 2) : Label := if i = 0 then r.x else r.y
private def high (r : Cell) (i : Fin 2) : Label := if i = 0 then r.X else r.Y

private def crosses (j : Cell) (i : Fin 2) (c : Label) : Bool :=
  decide (low j i < c ∧ c < high j i)

private def trapped (ts : List Cell) (r : Cell) :=
  ts.filter fun j => decide (r.meets j ∧ ¬ j.inside r)

private theorem blocks_of_cross {r j : Cell} {i : Fin 2} {c : Label}
    (h : r.meets j ∧ ¬ j.inside r) (k : crosses j i c = true)
    (l : low r i < c) (u : c < high r i) : Blocks j r i c := by
  rcases h with ⟨⟨a,b,d,e⟩,n⟩
  fin_cases i <;>
    simp_all [Blocks, Cell.meets, Cell.front, Cell.back, crosses, low, high,
      BitVec.lt_def]

private def distinctInside (ts : List Cell) (r : Cell) : Bool :=
  match ts.filter (fun j => decide (j.inside r)) with
  | a :: b :: _ => a != b
  | _ => false

private theorem distinct_sound {ts : List Cell} {r : Cell} (h : distinctInside ts r = true) :
    ∃ a ∈ ts, ∃ b ∈ ts, a ≠ b ∧ a.inside r ∧ b.inside r := by
  unfold distinctInside at h
  split at h
  next a b tail he =>
    have am : a ∈ ts.filter (fun j => decide (j.inside r)) := by rw [he]; simp
    have bm : b ∈ ts.filter (fun j => decide (j.inside r)) := by rw [he]; simp
    simp only [List.mem_filter, decide_eq_true_eq] at am bm
    exact ⟨a,am.1,b,bm.1,by simpa using h,am.2,bm.2⟩
  next => contradiction

private abbrev Marks := Array (Array Nat)

/-- Each number stores a bit matrix. Its row indexed by the upper x
coordinate gives the possible upper y coordinates of obstructed cells. -/
private def rowBits (m : Marks) (x y X : Nat) : Nat :=
  ((m[x]?.getD #[])[y]?.getD 0 >>> (64*X)) % (2^64)

private def marked (m : Marks) (r : Cell) : Bool :=
  r.x.toNat < 64 && r.y.toNat < 64 && r.X.toNat < 64 && r.Y.toNat < 64 &&
    (rowBits m r.x.toNat r.y.toNat r.X.toNat).testBit r.Y.toNat

private def intervalMask (a b : Label) : Nat :=
  (2^(b.toNat-a.toNat-1)-1) <<< (a.toNat+1)

private theorem intervalMask_spec (a b c : Label) :
    (intervalMask a b).testBit c.toNat = true ↔ a < c ∧ c < b := by
  simp only [intervalMask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, BitVec.lt_def]
  omega

private def damageMask (ds : List Cell) (i : Fin 2) : Nat :=
  ds.foldr (fun j m => intervalMask (low j i) (high j i) ||| m) 0

private theorem damage_spec (ds : List Cell) (i : Fin 2) (c : Label) :
    (damageMask ds i).testBit c.toNat = true → ∃ j ∈ ds, crosses j i c = true := by
  induction ds with
  | nil => simp [damageMask]
  | cons j ds ih =>
    change ((intervalMask (low j i) (high j i) ||| damageMask ds i).testBit c.toNat = true) → _
    simp only [Nat.testBit_or, Bool.or_eq_true]
    rintro (hit | rest)
    · exact ⟨j, List.mem_cons_self, decide_eq_true (intervalMask_spec _ _ _ |>.mp hit)⟩
    · obtain ⟨k,hk,hc⟩ := ih rest
      exact ⟨k,List.mem_cons_of_mem _ hk,hc⟩

private def choices (m : Marks) (ds : List Cell) (r : Cell) (i : Fin 2) : Bool :=
  let a := (low r i).toNat
  let b := (high r i).toNat
  let mask := damageMask ds i
  (List.range' (a+1) (b-a-1)).all fun n =>
    let c := BitVec.ofNat 7 n
    mask.testBit n || marked m (r.front i c) || marked m (r.back i c)

private def checkCell (m : Marks) (ts : List Cell) (r : Cell) : Bool :=
  let ds := trapped ts r
  distinctInside ts r && choices m ds r 0 && choices m ds r 1

private theorem choices_sound {m : Marks} {ts : List Cell} {r : Cell} {i : Fin 2} {c : Label}
    (checked : choices m (trapped ts r) r i = true)
    (l : low r i < c) (u : c < high r i) :
    marked m (r.front i c) ∨ marked m (r.back i c) ∨ ∃ j ∈ ts, Blocks j r i c := by
  have pos : c.toNat ∈ List.range' ((low r i).toNat+1) ((high r i).toNat-(low r i).toNat-1) := by
    rw [List.mem_range'_1]
    simp only [BitVec.lt_def] at l u
    omega
  have ok := List.all_eq_true.mp checked _ pos
  simp only [BitVec.ofNat_toNat, Bool.or_eq_true] at ok
  rcases ok with (h|h)|h
  · obtain ⟨j,hj,cj⟩ := damage_spec _ _ _ h
    simp only [trapped, List.mem_filter, decide_eq_true_eq] at hj
    exact Or.inr (Or.inr ⟨j,hj.1,blocks_of_cross hj.2 cj l u⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private theorem closed_of_checks {m : Marks} {ts : List Cell}
    (ok : ∀ r, marked m r = true → checkCell m ts r = true) :
    Obstruction ts (fun r => marked m r = true) where
  pair r hr := by
    have h := ok r hr
    simp only [checkCell, Bool.and_eq_true] at h
    exact distinct_sound h.1.1
  split r hr i c lo hi := by
    change low r i ≤ c at lo
    change c ≤ high r i at hi
    by_cases el : c = low r i
    · right; left
      subst c
      fin_cases i <;> simpa [Cell.back, low] using hr
    by_cases eh : c = high r i
    · left
      subst c
      fin_cases i <;> simpa [Cell.front, high] using hr
    have l : low r i < c := by
      simp only [BitVec.le_def, BitVec.lt_def, ← BitVec.toNat_inj] at *; omega
    have u : c < high r i := by
      simp only [BitVec.le_def, BitVec.lt_def, ← BitVec.toNat_inj] at *; omega
    have h := ok r hr
    simp only [checkCell, Bool.and_eq_true] at h
    apply choices_sound _ l u
    fin_cases i
    · exact h.1.2
    · exact h.2

private def mkCell (x y X Y : Nat) : Cell :=
  ⟨BitVec.ofNat 7 x, BitVec.ofNat 7 y, BitVec.ofNat 7 X, BitVec.ofNat 7 Y⟩


/-- Integer rectangles used for the packing and its bounding box. -/
private structure Brick where
  a : ℕ
  b : ℕ
  A : ℕ
  B : ℕ
  proper : 0 < a ∧ a < A ∧ A ≤ 63 ∧ 0 < b ∧ b < B ∧ B ≤ 63

private def Brick.rect (j : Brick) : Rect :=
  ⟨![(j.a : ℝ), j.b], ![(j.A : ℝ),j.B], fun i => by
    fin_cases i
    · change (j.a : ℝ) < j.A
      exact_mod_cast j.proper.2.1
    · change (j.b : ℝ) < j.B
      exact_mod_cast j.proper.2.2.2.2.1⟩

private def Brick.cell (j : Brick) : Cell := mkCell (2*j.a) (2*j.b) (2*j.A) (2*j.B)

private theorem Brick.grid (j : Brick) : GridTile j.rect := by
  have p := j.proper
  intro i
  fin_cases i
  · exact ⟨⟨j.a,by omega,by omega,by simp [Brick.rect]⟩,
      ⟨j.A,by omega,by omega,by simp [Brick.rect]⟩⟩
  · exact ⟨⟨j.b,by omega,by omega,by simp [Brick.rect]⟩,
      ⟨j.B,by omega,by omega,by simp [Brick.rect]⟩⟩

private theorem key_whole (v : ℕ) (h : v ≤ 63) : key (v : ℝ) = BitVec.ofNat 7 (2*v) := by
  have z := code_int (v : ℤ)
  simp at z
  apply BitVec.eq_of_toNat_eq
  rw [key_nat]
  rw [z]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem Brick.project (j : Brick) : shadow j.rect = j.cell := by
  have p := j.proper
  simp [shadow, Brick.rect, Brick.cell, mkCell, key_whole j.a (by omega),
    key_whole j.b (by omega), key_whole j.A (by omega), key_whole j.B (by omega)]

private theorem cell_refl (j : Cell) : j.inside j := by simp [Cell.inside]

private def checkPacking (root : Brick) (bs : List Brick) : Bool :=
  bs.all fun j => decide (j.cell.inside root.cell) &&
    bs.all fun k => (j.cell == k.cell) || !decide (j.cell.meets k.cell)

private def packing (root : Brick) (bs : List Brick) (ok : checkPacking root bs = true) :
    Prepartition root.rect where
  boxes := (bs.map Brick.rect).toFinset
  le_of_mem' R hr := by
    simp only [List.mem_toFinset, List.mem_map] at hr
    obtain ⟨j,hj,rfl⟩ := hr
    have chk := List.all_eq_true.mp ok _ hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at chk
    apply (inside_iff _ _ j.grid).mp
    simpa [Brick.project] using chk.1
  pairwiseDisjoint := by
    intro A hA B hB ne
    change A ∈ (bs.map Brick.rect).toFinset at hA
    change B ∈ (bs.map Brick.rect).toFinset at hB
    simp only [List.mem_toFinset, List.mem_map] at hA hB
    obtain ⟨j,hj,rfl⟩ := hA
    obtain ⟨k,hk,rfl⟩ := hB
    have row := List.all_eq_true.mp ok _ hj
    simp only [Bool.and_eq_true] at row
    have pair := List.all_eq_true.mp row.2 _ hk
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at pair
    rcases pair with same | apart
    · exfalso
      apply ne
      apply le_antisymm
      · apply (inside_iff _ _ j.grid).mp
        simpa only [Brick.project,same] using cell_refl k.cell
      · apply (inside_iff _ _ k.grid).mp
        simpa only [Brick.project,same] using cell_refl k.cell
    · by_contra hn
      apply apart
      simpa only [Brick.project] using (meets_iff _ _ k.grid).mpr hn

private theorem packing_covers (rt : Brick) (bs : List Brick) (ok : checkPacking rt bs = true) :
    ∀ a ∈ bs.map Brick.cell, ∃ J ∈ (packing rt bs ok).boxes, shadow J = a ∧ GridTile J := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  exact ⟨j.rect, List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩),j.project,j.grid⟩

private def checkRow (m : Marks) (ts : List Cell) (idx : Nat) : Bool :=
  let x := idx / 4096
  let y := (idx / 64) % 64
  let X := idx % 64
  let row := rowBits m x y X
  row == 0 || (List.range 64).all fun Y =>
    !row.testBit Y || checkCell m ts (mkCell x y X Y)

private def RowsGood (m : Marks) (ts : List Cell) (a b : ℕ) : Prop :=
  ∀ n, a ≤ n → n < b → checkRow m ts n = true

private theorem rows_checked {m : Marks} {ts : List Cell} {a b : ℕ}
    (h : (List.range' a (b-a)).all (checkRow m ts) = true) : RowsGood m ts a b := by
  intro n hn hm
  exact List.all_eq_true.mp h _ (List.mem_range'_1.mpr (by omega))

private theorem rows_join {m : Marks} {ts : List Cell} {a b c : ℕ}
    (l : RowsGood m ts a b) (r : RowsGood m ts b c) : RowsGood m ts a c := by
  intro n lo hi
  by_cases h : n < b
  · exact l n lo h
  · exact r n (by omega) hi

private theorem rows_sound {m : Marks} {ts : List Cell} (h : RowsGood m ts 0 (64^3)) :
    Obstruction ts (fun r => marked m r = true) := by
  apply closed_of_checks
  intro r hr
  simp only [marked, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨hx,hy⟩,hX⟩,hY⟩,bit⟩ := hr
  let n := 4096*r.x.toNat + 64*r.y.toNat + r.X.toNat
  have hn : n < 64^3 := by dsimp [n]; omega
  have ok := h n (Nat.zero_le _) hn
  have a : n / 4096 = r.x.toNat := by dsimp [n]; omega
  have b : n / 64 % 64 = r.y.toNat := by dsimp [n]; omega
  have c : n % 64 = r.X.toNat := by dsimp [n]; omega
  simp only [checkRow, a, b, c, Bool.or_eq_true, beq_iff_eq] at ok
  rcases ok with zero | row
  · simp [zero] at bit
  · have f := List.all_eq_true.mp row r.Y.toNat (List.mem_range.mpr hY)
    simpa [bit, mkCell] using f
/-
Obstructed cells have integer face labels in [0, 63]. For fixed lower x
and lower y the bit numbered 64*X+Y marks the cell with upper labels X,Y.
The table gives 10,921 marked cells. The kernel checks every marked cell
against the 50 integral rectangles, including every interior cut label.
-/
private def slab2 : Array Nat := #[
  0,
  0,
  (0x7ffff05bf80000007fc00000100000007ffff0001000000070401000100000007040105bf0000000704010017000000070401001f000000070401001d000000070401001f800000070401001000000007ffff0010000000041015001000000004101f05f00000000410100070000000041010003f80000004101000400000000410100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440711fc0000000004040010000000004404003c000000004404005c000000000000001f000000004404000000000000440400000000000044040040000000007c040040000000005c04004000000000003c004000000000001c004000000000003c00400000000000340040000000000000004000000000000000400000000 <<< 960),
  (0x7ffff0ffffbf00007fc00000100000007ffff0001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffff0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c0400400000000 <<< 1408),
  (0x7ffff0fff83800007fc00000100000007ffff0001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffff0010000000041015001000000004101f0ff00000000410100070000000041010007f83800004101000400000000410100040000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c0400400000000 <<< 1408),
  (0x7ffff0ffffb800007fc00000100000007ffff0001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffff0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c0400400000000 <<< 1408),
  (0x7ffff0ffff8000007fc00000100000007ffff0001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffff0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440711fc0000000004040014000000004404007c000000004404005c000000000000003f000000004404004000000000440400400000000044040040000000007c0400400000000 <<< 1408),
  (0x7ffff1fffff800007fc00000100000007ffff0001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffff0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400400000000044040040000000007c0400400000000 <<< 1408),
  (0x7ffff1fffff800007fc00000100000007ffff0001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffff0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000044040040000000007c040040000000005c04004000000000003c004000000000001c004000000000003c0040000000000034004000000000000000c000000000000000400000000 <<< 960),
  (0x7ffff1ffffc000007fc00000100000007ffff0001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffff0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400400000000 <<< 1536),
  (0x7ffff1ffff8000007fc00000100000007ffff000100000007040100010000000704011fff0000000704010017000000070401001f000000070401001d000000070401001ff80000070401001000000007ffff0010000000041015001000000004101f1ff00000000410100070000000041010007ff8000004101000400000000410100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400400000000 <<< 1536),
  (0x7ffff7ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070401001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041010007f00000000000000000000000410100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400400000000 <<< 1536),
  (0x7ffff7ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070401001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041010007f00000004101000400000000410100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400400000000 <<< 1536),
  (0x7fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070401001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041010007f00000000000000000000000410100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400400000000 <<< 1536),
  (0x7fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070401001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041010007f00000004101000400000000410100040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000440711fc0000000004040074000000004404007c000000004404005c000000000404007ff00000004404004000000000440400400000000 <<< 1536),
  (0x7ffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004101000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404007ff00000000000000000000000440400400000000 <<< 1536),
  (0x7ffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004101000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404007ff00000004404004000000000440400400000000 <<< 1536),
  (0x7ffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004101000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404007ff00000000000000000000000440400400000000 <<< 1536),
  (0x7ffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004101000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f000000004404004000000000440400400000000044040040000000007c040040000000005c04004000000000003c004000000000001c004000000000003c0040000000000034004000000000000002c0000000000000004000000000000000ff0000000 <<< 896),
  (0x7fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000 <<< 1664),
  (0x7fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000 <<< 1664),
  (0x7fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000 <<< 1664),
  (0x7fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000 <<< 2432),
  (0xff100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000 <<< 1664),
  (0x3ff100000000000000000000000000003ff0000000000000001000000000000000110000000000000010000000000000001000000000000040100000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000 <<< 1664),
  (0x3ff000000000000000000000000000000000000000000000000000000000000000100000000000004010000000000000401000000000000000000000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000 <<< 1664),
  (0xfffc000000000000000000000000000000000000000000000000000000000000401c0000000000004010000000000000401000000000000040100000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000 <<< 1664),
  (0x3fffc000000000000000000000000000000000000000000000000000000000000401c0000000000000000000000000000401000000000000040100000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000 <<< 1664),
  (0xffffc000000000000000000000000000000000000000000000000000000000000401c0000000000004010000000000000401000000000000040100000000000004010000000000000401000000000000ffff0000000000001015000000000000101fc00000000000101000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000000000 <<< 1664),
  (0xffff00000000000000000000000000000000000000000000000000000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101f400000000000101000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000000000 <<< 1664),
  (0x7ffff00000000000000000000000000000000000000000000000000000000000704010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004101fc0000000000010100000000000041010000000000000101000000000000010100000000000000010000000000000001000000000000000100000000000047ff00000000000044050000000000004407fc0000000000440400000000000044040000000000004404000000000000440400000000000 <<< 1664),
  (0x3fff0000000000000000000000000000000000000000000000000000000000003040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407140000000000000000000000000004040000000000000404000000000000040400000000000 <<< 1664),
  (0x3fff0000000000000000000000000000000000000000000000000000000000007040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407140000000000040400000000000004040000000000000404000000000000040400000000000 <<< 1664),
  (0x7fff0000000000000000000000000000000000000000000000000000000000007040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407fc0000000000440400000000000044040000000000000000000000000000440400000000000 <<< 1664),
  (0xeff000000000000000000000000000000000000000000000000000000000000304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000710000000000004040000000000004404000000000000440400000000000044040000000000004404000000000000440400000000000004040000000000000c040000000000000c04000000000000003c000000000000001c000000000000003c0000000000000034000000000000003f10000000000 <<< 1024),
  (0x7ffc00000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000 <<< 2560),
  (0x7ffc00000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000 <<< 2560),
  (0x7fc0000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1920),
  (0x7fc00000000000007fc00000000000007fc00000000000007040000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1920),
  (0x7fc000000000000000000000000000007fc00000000000007040000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1920),
  (0x2fc000000000000000000000000000002fc000000000000020400000000000002040000000000000204000000000000020400000000000002040000000000000204000000000000020400000000000002fc000000000000041000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1920),
  (0x2fc000000000000000000000000000002fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fc000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1920),
  (0x2fc000000000000000000000000000002fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fc000000000000041000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1920),
  (0x2fc000000000000000000000000000002fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fc000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1920),
  (0x380000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000300000000000000010000000000000003800000000000000400000000000000440000000000000 <<< 1920),
  (0x3b0000000000000000000000000000003b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003800000000000000000000000000000440000000000000 <<< 1920),
  0,
  (0x2000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000 <<< 2688),
  (0x2000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000 <<< 2688),
  (0x2000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000 <<< 2688),
  (0x2000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000 <<< 2688)]

private def slab3 : Array Nat := #[
  0,
  0,
  (0x7fc00000100000007fc00000100000007fc000001000000070400000100000007040000010000000704000001000000070400000100000007040000010000000704000001000000070400000000000007fc000000000000041000000000000004100000000000000410000000000000041000000100000004100000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000044000000000000004400000000000000440000000000000004000000000000004400000000000000440000000000000044000000000000007c000000000000005c000000000000005fc00000000000005040000000000000504000000000000050400000000000000000000000000000504000000000000000000000000000005040000000000000504000000000000050400000000000007fc000000000000 <<< 640),
  (0x7fc00000100000007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000 <<< 640),
  (0x7fc00000100000007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000041000000000000004100000000000000410000000000000041000000100000004100000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000 <<< 640),
  (0x7fc00000100000007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000 <<< 640),
  (0x7fc00000100000007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000044000000000000004400000000000000440000000000000044000000000000004400000000000000440000000000000044000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000 <<< 640),
  (0x7fc00000100000007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000044000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000 <<< 640),
  (0x7fc00000100000007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000044000000000000007c000000000000005c000000000000005fc00000000000005040000000000000504000000000000050400000000000005040040000000000504000000000000000000000000000005040000000000000504000000000000050400000000000007fc000000000000 <<< 640),
  (0x7fc00000100000007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000 <<< 640),
  (0x7fc00000100000007fc00000100000007fc000001000000070400000100000007040000010000000704000001000000070400000100000007040000010000000704000001000000070400000000000007fc000000000000041000000000000004100000000000000410000000000000041000000100000004100000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000 <<< 640),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x7fc00000000000007fc00000000000007fc00000000000007040000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1920),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x2000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000 <<< 2688)]

private def slab4 : Array Nat := #[
  0,
  0,
  (0x7fc00000180000007fc00000100000007fc000001000000070400000100000007040000010000000704000001000000070400000100000007040000010000000704000001800000070400000000000007fc000000000000041000000000000004100000000000000410000000000000041000000180000004100000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000044000000000000004400000000000000440000000000000004000000000000004400000000000000440000000000000044000000000000007c000000000000005c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000 <<< 960),
  (0x7fc000001fbf00007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c0000000000000 <<< 1408),
  (0x7fc00000183800007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000041000000000000004100000000000000410000000000000041000000183800004100000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c0000000000000 <<< 1408),
  (0x7fc000001fb800007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c0000000000000 <<< 1408),
  (0x7fc000001f8000007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000044000000000000004400000000000000440000000000000004000000000000004400000000000000440000000000000044000000000000007c0000000000000 <<< 1408),
  (0x7fc000001ff800007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000044000000000000007c0000000000000 <<< 1408),
  (0x7fc000001ff800007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000044000000000000007c000000000000005c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000 <<< 960),
  (0x7fc000001fc000007fc00000100000007fc000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc000001f8000007fc00000100000007fc000001000000070400000100000007040000010000000704000001000000070400000100000007040000010000000704000001f80000070400000000000007fc0000000000000410000000000000041000000000000004100000000000000410000001f8000004100000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc00400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000001c0000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc00400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000001c0000004100000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc00400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000001c0000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc0040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000180000004100000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000044000000000000004400000000000000440000000000000004000000180000004400000000000000440000000000000 <<< 1536),
  (0x7fc0040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000180000000000000000000000440000000000000 <<< 1536),
  (0x7fc0040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000180000004400000000000000440000000000000 <<< 1536),
  (0x7fc0040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000180000000000000000000000440000000000000 <<< 1536),
  (0x7fc0040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000004400000000000000440000000000000044000000000000007c000000000000005c0000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000504000000000000 <<< 960),
  (0x7fc00400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1664),
  (0x7fc00400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1664),
  (0x7fc00400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1664),
  (0x7fc00400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000 <<< 1664),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000 <<< 1664),
  (0x4000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x7fc00000000000007fc00000000000007fc00000000000007040000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1920),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x2000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000 <<< 2688)]

private def slab5 : Array Nat := #[
  0,
  0,
  (0x7040000018000000704000001000000070400000100000007040000010000000704000001000000070400000100000007040000010000000704000001000000070400000180000007040000000000000704000000000000040000000000000004000000000000000400000000000000040000000180000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000180000004000000000000000400000000000000040000000000000007000000000000000500000000000000050400000000000005040000000000000504000000000000050400000000000000000000000000000504000000000000 <<< 960),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x704000001c0000007040000010000000704000001000000070400000100000007040000010000000704000001000000070400000100000007040000010000000704000001c00000070400000000000007040000000000000400000000000000040000000000000004000000000000000400000001c0000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x70400400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  0,
  (0x40000000000000004000000000000 <<< 2816),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x7040000000000000704000000000000070400000000000007040000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x2000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000 <<< 2688)]

private def slab6 : Array Nat := #[
  0,
  0,
  (0x7040007bf80000007040000010000000704000001000000070400000100000007040007bf0000000704000017000000070400001f000000070400001d000000070400001f80000007040000100000000704000010000000040000001000000004000007f00000000400000070000000040000003f80000004000000400000000400000040000000000000000000000000000000000000000000000000000000000000000000000004000000400000000400001fc0000000040000074000000004000007c000000004000005c000000004000003ff8000000400000000000000040000000000000004000004000000000700000400000000050000040000000005040004000000000504000400000000050400040000000005040004000000000000000c000000000000000400000000 <<< 960),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x704001fffc000000704000001000000070400000100000007040000010000000704001fff0000000704000017000000070400001f000000070400001d000000070400001fc000000704000010000000070400001000000004000000100000000400001ff00000000400000070000000040000007fc0000004000000400000000400000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x704007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x1000000000 <<< 3328),
  (0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000040000000000000004000000000000 <<< 2816),
  (0x10000000000004000000000000000400000000000000000000000000000004000000000000 <<< 2816),
  (0x400400000000000000000000000000000000000000000000000000000000000040070000000000004000000000000000400000000000000040000000000000004000000000000 <<< 2816),
  (0x400400000000000000000000000000000000000000000000000000000000000040070000000000000000000000000000400000000000000040000000000000004000000000000 <<< 2816),
  (0x4004000000000000000000000000000000000000000000000000000000000000400700000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000000000000000000000007000000000 <<< 2560),
  (0x4000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000 <<< 2560),
  (0x70400000000000000000000000000000000000000000000000000000000000007040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000600000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404000000000000040000000000000004000060000000000400000000000000040000000000000004000000000000000400000000000000 <<< 1664),
  (0x3040000000000000000000000000000000000000000000000000000000000000304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000 <<< 1920),
  (0x30400000000000000000000000000000000000000000000000000000000000007040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x70400000000000000000000000000000000000000000000000000000000000007040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000040000000000400000000000000040000000000000000000000000000000400000000000000 <<< 1664),
  (0x2040000000000000000000000000000000000000000000000000000000000000304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 1536),
  (0x7040000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x7040000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x7040000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x7040000000000000704000000000000070400000000000007040000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x2000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000 <<< 2688)]

private def slab7 : Array Nat := #[
  0,
  0,
  (0x7040000000000000704000000000000070400000000000007040000000000000704000000000000070400000000000007040000000000000704000000000000070400000000000007040000000000000704000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000000040400000000000004000000000000000400001000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000007000000000000000500000000000000050400000000000005040000000000000504000000000000050400000000000005040050000000000504001000000000 <<< 960),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x7040010004000000704004000000000070400400000000007040000000000000704001000000000070400000000000007040000000000000704000000000000070400000040000007040000000000000704000000000000040000000000000004000010000000000400000000000000040000000040000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x70400500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x7040000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  0,
  (0x7040000000000000704000000000000070400000000000007040000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x2000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000 <<< 2688)]

private def slab8 : Array Nat := #[
  0,
  0,
  (0x707ff000000000007040000000000000707ff000000000007040100000000000704010000000000070401000000000007040100000000000704010000000000070401000000000007040100000000000707ff0000000000040015000000000004001f000000000004001000000000000400100000000000040010000000000004001000000000000000100000000000000010000000000000001000000000000407f00000000000040050000000000004007f10000000000400400000000000040040000000000004004000000000000000000000000000040040000000000004004000000000000400400000000000070040000000000005004000000000000507c000000000000505c000000000000507c0000000000005074000000000000507fff0000000000504001000000000 <<< 960),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x707ff300040000007040040000000000707ffc00000000007040100000000000704013000000000070401000000000007040100000000000704010000000000070401000040000007040100000000000707ff0000000000040015000000000004001f30000000000400100000000000040010000040000004001000000000000400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400400000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x707fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400100000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x707c00000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x7040000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x7040000000000000704000000000000070400000000000007040000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x7040000000000000000000000000000070400000000000007040000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x2040000000000000000000000000000020400000000000002040000000000000204000000000000020400000000000002040000000000000204000000000000020400000000000002040000000000000204000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x2040000000000000000000000000000020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x2040000000000000000000000000000020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x2040000000000000000000000000000020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x2000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000004000000000000000400000000000000 <<< 1920),
  (0x3000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  0,
  (0x2000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000 <<< 2688),
  (0x2000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000 <<< 2688),
  (0x2000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000 <<< 2688),
  (0x2000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000 <<< 2688)]

private def slab9 : Array Nat := #[
  0,
  0,
  (0x7040000000000000704000000000000070400000000000007040000000000000704000000000000070400000000000007040000000000000704000000000000070400000000000007040000000000000704000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000000000000000000000000000000000000400000000000000040400000000000004000000000000000400001000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000007000000000000000500000000000000050400000000000005040000000000000504000000000000050400000000000005040010000000000000001000000000 <<< 960),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x7040010004000000704000000000000070400000000000007040000000000000704001000000000070400000000000007040000000000000704000000000000070400000040000007040000000000000704000000000000040000000000000004000010000000000400000000000000040000000040000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x70400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x7040000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x2000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000 <<< 2688)]

private def slab10 : Array Nat := #[
  0,
  0,
  (0x7fc00000000000007fc00000000000007fc000000000000070400000000000007040000000000000704000000000000070400000000000007040000000000000704000000000000070400000000000007fc000000000000041000000000000004100000000000000410000000000000041000000000000004100000000000000410000000000000000000000000000000300000000000000450000000000000047c00000000000004400000000000000440001000000000044000000000000004400000000000000440000000000000044000000000000004400000000000000440000000000000044000000000000007c000000000000005c000000000000005fc000000000000050400000000000005040000000000000504000000000000 <<< 1088),
  (0x7fc0000007bf00007fc00000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c0000000000000 <<< 1408),
  (0x7fc00000003800007fc00000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000041000000000000004100000000000000410000000000000041000000003800004100000000000000410000000000000001000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c0000000000000 <<< 1408),
  (0x7fc0000007b800007fc00000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c0000000000000 <<< 1408),
  (0x7fc00000078000007fc00000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000300000000000000450000000000000047c00000000000004400000000000000440001000000000044000000000000004400000000000000440000000000000044000000000000004400000000000000440000000000000044000000000000007c0000000000000 <<< 1408),
  (0x7fc0010007f800007fc00000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000044000000000000007c0000000000000 <<< 1408),
  (0x7fc0010007f800007fc00000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000044000000000000007c000000000000005c000000000000005fc000000000000050400000000000005040000000000000504000000000000 <<< 1088),
  (0x7fc0010007c000007fc00000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc00100078000007fc00000000000007fc000000000000070400000000000007040010000000000704000000000000070400000000000007040000000000000704000000780000070400000000000007fc000000000000041000000000000004100010000000000410000000000000041000000078000004100000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000078000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000078000004100000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000078000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000004100000000000000410000000000000001000000000000000300000000000000450000000000000047c00000000000004400000000000000440001000000000044000000000000004400000000000000440000000000000044000000000000004400000000000000440000000000000 <<< 1536),
  (0x7fc0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044000000000000004400000000000000440000000000000 <<< 1536),
  (0x7fc0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044000000000000000000000000000000440000000000000 <<< 1536),
  (0x7fc0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044000000000000004400000000000000440000000000000044000000000000007c000000000000005c000000000000005fc000000000000050400000000000005040000000000000504000000000000 <<< 1088),
  (0x7fc00100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1664),
  (0x7fc00100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1664),
  (0x7fc00100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1664),
  (0x7fc00100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x7fc0000000000000000000000000000000000000000000000000000000000000704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 1920),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x2000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000 <<< 2688)]

private def slab11 : Array Nat := #[
  0,
  0,
  (0x5040000007000000504000000000000050400000000000005040000000000000504000000000000050400000000000005040000000000000504000000000000050400000070000005040000000000000504000000000000040000000000000004000000000000000400000000000000040000000070000004000000000000000400000000000000040000000000000005000000000000000400000000000000040400000000000004000000000000000400001000000000040000000000000004000000000000000400000000000000040000000074000004000000000000000400000000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  (0x5040010007400000504000000000000050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000000004000000000000000400000000000000050000000000000001000000000000000104000000000000000400000000000000040000000000000004000000000000 <<< 1088),
  0,
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x5040000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920)]

private def slab12 : Array Nat := #[
  0,
  0,
  (0x504000000780000050400000000000005040000000000000504000000000000050400000000000005040000000000000504000000000000050400000000000005040000007800000504000000000000050400000000000004000000000000000400000000000000040000000000000004000000007800000400000000000000040000000000000004000000000000000500000000000000040000000000000004040000000000000400000000000000040000100000000004000000000000000400000000000000040000000000000004000000007c000004000000000000000400000000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  (0x5040010007c00000504000000000000050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000000004000000000000000400000000000000050000000000000001000000000000000104000000000000000400000000000000040000000000000004000000000000 <<< 1088),
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x5040000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920)]

private def slab13 : Array Nat := #[
  0,
  0,
  (0x504000000580000050400000000000005040000000000000504000000000000050400000000000005040000000000000504000000000000050400000000000005040000005800000504000000000000050400000000000004000000000000000400000000000000040000000000000004000000005800000400000000000000040000000000000004000000000000000500000000000000040000000000000004040000000000000400000000000000040000100000000004000000000000000400000000000000040000000000000004000000005c000004000000000000000400000000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  (0x5040010005c00000504000000000000050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x5040010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000000400000000000000040000000000000005000000000000000100000000000000010400000000000000040000000000000004000000000000 <<< 1152),
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  0,
  (0x50400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x5040000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920)]

private def slab14 : Array Nat := #[
  0,
  0,
  (0x5040007bff8000005040000010000000504000001000000050400000100000005040007bf0000000504000017000000050400001f000000050400001d000000050400001ff8000005040000100000000504000010000000040000001000000004000007f00000000400000070000000040000003ff8000004000000400000000400000040000000040000004000000005000000400000000400000040000000040400004000000004000000400000000400001fc0000000040000074000000004000007c000000004000005c000000004000007fffc000004000000000000000400000000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  (0x504001ffffc00000504000001000000050400000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1536),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x504001fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000000400000000000000040000000000000005000000000000000100000000000000 <<< 1344),
  (0x504001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x504001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x504001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x504001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x1c000000000000000000000000000000000000000000000000000000000000001c000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x14000000000004000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x40000000000000000000000000000000000000000000000000000000000000004001c000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x40000000000000000000000000000000000000000000000000000000000000004001c000000000000000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x400000000000000000000000000000000000000000000000000000000000000040018000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x50400000000000000000000000000000000000000000000000000000000000005040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 1664),
  (0x10400000000000000000000000000000000000000000000000000000000000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  (0x10400000000000000000000000000000000000000000000000000000000000005040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 1664),
  (0x50400000000000000000000000000000000000000000000000000000000000005040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000400000000000000040000000000000000000000000000000400000000000000 <<< 1664),
  (0x40000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000005000000000000000100000000000000 <<< 1344),
  (0x5040000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x5040000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920)]

private def slab15 : Array Nat := #[
  0,
  0,
  (0x50400040000000005040000000000000504000000000000050400000000000005040004000000000504000000000000050400000000000005040000000000000504000000000000050400000000000005040000000000000400000000000000040000040000000004000000000000000400000000000000040000000000000004000000000000000400000000000000050000000000000004000000000000000404000000000000040000000000000004000014000000000400000400000000040000040000000004000004000000000400000400040000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  (0x5040014000400000504000000000000050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x50400140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x40000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000005000000000000000100000000000000 <<< 1344),
  0,
  (0x5040000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920)]

private def slab16 : Array Nat := #[
  0,
  0,
  (0x507ff040000000005040000000000000507ff000000000005040100000000000504010400000000050401000000000005040100000000000504010000000000050401000000000005040100000000000507ff0000000000040015000000000004001f040000000004001000000000000400100000000000040010000000000004001000000000000400100000000000050010000000000004001000000000000407f00000000000040050000000000004007ffc000000000400400400000000040040040000000004004004000000000400400400040000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  (0x507fffc0004000005040040000000000507ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000507ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400100000000000 <<< 2304),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x507fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x7f000000000000000000000000000000000000000000000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 1536),
  (0x507c000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x507c000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x507c000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x507c0000000000005040000000000000507c0000000000005040000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x50400000000000000000000000000000507c0000000000005040000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x40000000000000000000000000000000780000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000007800000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x40000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007800000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x40000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007800000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x40000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x4000000000000000400000000000000 <<< 1920),
  (0x1000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 1920),
  (0x4000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 1536)]

private def slab17 : Array Nat := #[
  0,
  0,
  (0x5074000000000000504000000000000050740000000000005040000000000000504000000000000050400000000000005040000000000000504000000000000050400000000000005040000000000000507400000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000005000000000000000400000000000000040740000000000004004000000000000400400400000000000000000000000000000000000000000000000400000000 <<< 1728),
  0,
  0,
  0,
  0,
  0,
  (0x5074004000400000504000000000000050740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000507400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x50740040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x507400000000000000000000000000000000000000000000000000000000000050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab18 : Array Nat := #[
  0,
  0,
  (0x507c0000000000005040000000000000507c0000000000005040000000000000504000000000000050400000000000005040000000000000504000000000000050400000000000005040000000000000507c000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000050000000000000004000000000000000407c0000000000004004000000000000400400400000000000000000000000000000000000000000000000400000000 <<< 1728),
  0,
  0,
  0,
  0,
  0,
  (0x507c0040004000005040000000000000507c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000507c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x507c0040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x507c00000000000000000000000000000000000000000000000000000000000050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab19 : Array Nat := #[
  0,
  0,
  (0x505c0000000000005040000000000000505c0000000000005040000000000000504000000000000050400000000000005040000000000000504000000000000050400000000000005040000000000000505c000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000050000000000000004000000000000000405c0000000000004004000000000000400400400000000000000000000000000000000000000000000000400000000 <<< 1728),
  0,
  0,
  0,
  0,
  0,
  (0x505c0040004000005040000000000000505c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000505c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x505c0040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x505c00000000000000000000000000000000000000000000000000000000000050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab20 : Array Nat := #[
  0,
  0,
  (0x5ffc0040000000005fc00000000000005ffc00000000000050400000000000005040004000000000504000000000000050400000000000005040000000000000504000000000000050400000000000005ffc00000000000041000000000000004100004000000000410000000000000041000000000000004100000000000000410000000000000041000000000000005f00000000000000450000000000000047fc00000000000044040000000000004404004000000000000000400000000000000040000000000000004000000000000000400040000 <<< 1664),
  0,
  0,
  0,
  0,
  0,
  (0x5ffc0040004000005fc00000000000005ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000 <<< 2304),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x5ffc0040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0xefc000000000000000000000000000000000000000000000000000000000000104000000000000 <<< 3072)]

private def slab21 : Array Nat := #[
  0,
  0,
  (0x40000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000000000000000000000000000000000000440000000000000044040000000000000000000000000000000400400000000000000000000000000000000000000000000000400000000 <<< 1728),
  0,
  0,
  0,
  0,
  0,
  (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x400000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab22 : Array Nat := #[
  0,
  0,
  (0x40000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000000000000000000000000000000000000440000000000000044040000000000000000000000000000000400400000000000000000000000000000000000000000000000400000000 <<< 1728),
  0,
  (0x40000000000000004000000000000000400000000000000040000000004000004000000000000000400000000000000 <<< 2304),
  (0x400000000000000 <<< 2304),
  (0x400000000000000000000000000000000000000000000000440000000000000044040000000000000000000000000000000400400000000000000000000000000000004000000000000000400000000 <<< 1728),
  (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x200400000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab23 : Array Nat := #[
  0,
  0,
  (0x40000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400400000000000000000000000000000004000000000000000400000000 <<< 1728),
  (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab24 : Array Nat := #[
  0,
  0,
  (0x400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000400000000000000044040000000000004000000000000000400000400000000040000000000000004000000000000000400000000000000040000000000000000000000000000000440000000000000 <<< 2176),
  0,
  0,
  0,
  (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000440000000000000004000000000000000404000000000000000400000000000 <<< 1984),
  (0x4000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  (0x4000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  (0x4000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  (0x4000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000004000000000000000440400000000000040000000000000004000004000000000400000000000000040000000000000004000000000000000400000000000000 <<< 2304),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000 <<< 2304),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000000400000000000000 <<< 2304),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000 <<< 2304),
  (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000400000000000000040000000000000000000000000000000440000000000000004000000000000000404000000000000000400000000000 <<< 1984),
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab25 : Array Nat := #[
  0,
  0,
  (0x4000000000000000000000000000000000000000000000000000000000000000400000000040000000000000004000000000000000400000000000000040000000005000004000000000000000440400000000000040000000000000004000004000000000400000000000000040000000005400004000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  (0x4000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000000004000000000000000000000000000000000000000000000000400000000000000040400000000000 <<< 2048),
  0,
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab26 : Array Nat := #[
  0,
  0,
  (0x4404004afff800004400000010000000440400001000000040000000100000004000004bf0000000400000017000000040000001f000000040000001d000000040000000fff800004000000100000000440400010000000040000001000000004000007f00000000400000070000000040000007fffc00004000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  (0x4404007afff80000440000001000000044040000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2304),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x4404007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000000400000000000000040000000000000004400000000000000040000000000000 <<< 2112),
  (0x4404007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x4404007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x4404007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x4404007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x4404007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x48000000000000000000000000000000000000000000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x44040000000000000000000000000000000000000000000000000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004404000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 2432),
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  (0x4404000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004400000000000000040000000000000 <<< 2112),
  (0x40400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x440400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x440400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x440400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab27 : Array Nat := #[
  0,
  0,
  (0x4400000000000000440400000000000040000000000000004000005c0000000040000000000000004000000000000000400000000000000040000000000000004000000000000000440400000000000040000000000000004000005c000000004000000400000000400000040004000 <<< 2432),
  0,
  0,
  0,
  (0x4c00000000440000000000000044040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000 <<< 2688),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x4404005c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 2176),
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  0,
  (0x400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab28 : Array Nat := #[
  0,
  0,
  (0x40000000004400000000000000440400000000000040000000000000004000005c0000000040000000000000004000000000000000400000000000000040000000000000004000000000000000440400000000000040000000000000004000007c000000004000000400000000400000040004000 <<< 2432),
  0,
  0,
  0,
  (0x4404007c00000000440000000000000044040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000 <<< 2688),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x4404007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000440000000000000 <<< 2176),
  (0x400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab29 : Array Nat := #[
  0,
  0,
  (0x44040074000000004400000000000000440400000000000040000000000000004000007400000000400000000000000040000000000000004000000000000000400000000000000040000000000000004404000000000000400000000000000040000074000000004000000400000000400000040004000 <<< 2432),
  0,
  0,
  0,
  (0x4404007400000000440000000000000044040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440400000000000 <<< 2688),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x44040074000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x40400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000440000000000000 <<< 2176),
  0,
  (0x40400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x40400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x40400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560)]

private def slab30 : Array Nat := #[
  0,
  0,
  (0xe0540000000044000400000000000000e0000000000040001000000000004000105c00000000400010000000000040001000000000004000100000000000000000000000000040001000000000004407f0000000000040015000000000004001fffc000000004001000400000000400100040004000 <<< 2432),
  0,
  0,
  0,
  (0x6e0fc0000000044000400000000004407fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004407f0000000000 <<< 2688),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x6effc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2432),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000 <<< 2432),
  (0x40700000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x40700000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x440700000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x440700000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x440700000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x440700000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x600000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x600000000000000000000000000000006000000000000400000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x6000000000000400000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2560),
  (0x4000000000000000400000000000000 <<< 2560),
  (0x400000000000000 <<< 2560),
  (0x4000000000000000400000000000000 <<< 2560),
  (0x400000000000000 <<< 2560),
  (0x400000000000000040000000000000000000000000000000400000000000000 <<< 2432)]

private def slab31 : Array Nat := #[
  0,
  0,
  (0x44050004000000004400000000000000440500000000000040000000000000004000000400000000400000000000000040000000000000004000000000000000400000000000000040000000000000004405000000000000400100000000000040010004000000000000000400000000000000040004000 <<< 2432),
  0,
  0,
  0,
  (0x4405000400000000440000000000000044050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440500000000000 <<< 2688),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x44050004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x40500000000000 <<< 3328)]

private def slab32 : Array Nat := #[
  0,
  0,
  (0x47ff00040000000047c000000000000047ff000000000000404000000000000040400004000000004040000000000000404000000000000040400000000000004040000000000000404000000000000047ff000000000000410100000000000041010004000000000000000400000000000000040004000 <<< 2432),
  0,
  0,
  0,
  (0x47ff00040000000047c000000000000047ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047ff00000000000 <<< 2688),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x47ff0004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404000000000000 <<< 2816),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x6ff000000000000000000000000000000000000000000000000000000000000004000000000000 <<< 3072)]

private def slab33 : Array Nat := #[
  0,
  0,
  (0x4501000000000000450000000000000045010000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000450100000000000000010000000000000001000400000000000000040000000 <<< 2496),
  0,
  0,
  0,
  (0x4501000400000000450000000000000045010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000450100000000000 <<< 2688),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x45010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x4501000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 3072)]

private def slab34 : Array Nat := #[
  0,
  0,
  (0x7f010000000000007f000000000000007f0100000000000070000000000000007000000000000000700000000000000070000000000000007000000000000000700000000000000070000000000000007f0100000000000000010000000000000001000400000000000000040000000 <<< 2496),
  (0x7f010000000400007f000000000000007f0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f0100000000000 <<< 2688),
  (0x7f010000000000007f000000000000007f0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f0100000000000000010000000000000001000400000000000000040000000 <<< 2496),
  (0x7f010004000000007f000000000000007f0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f0100000000000 <<< 2688),
  (0x7f010004000000007f000000000000007f0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f0100000000000 <<< 2688),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x7f010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000 <<< 2816),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x7f01000000000000000000000000000000000000000000000000000000000000700000000000000 <<< 3072)]

private def slab35 : Array Nat := #[
  0,
  0,
  (0x4101000000000000410000000000000041010000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000410100000000000 <<< 2688),
  0,
  (0x4101000000000000410000000000000041010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000000010000000000000001000400000000000000040000000 <<< 2496),
  (0x4101000400000000410000000000000041010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000 <<< 2688),
  (0x4101000400000000410000000000000041010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000 <<< 2688),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x41010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x4101000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 3072)]

private def slab36 : Array Nat := #[
  0,
  0,
  (0x410000000000000000000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000410100000000000 <<< 2688),
  0,
  (0x4100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004101000000000000000100000000000 <<< 2624),
  (0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000 <<< 2688),
  (0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000 <<< 2688),
  (0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000 <<< 2688),
  (0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000 <<< 2688),
  (0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000 <<< 2688),
  (0x4100000000000000000000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004101000000000000000100000000000 <<< 2624),
  (0x41010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x41010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x41010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x41010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x4101000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 3072)]

private def slab37 : Array Nat := #[
  0,
  0,
  (0x410000000000000000000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000410100000000000 <<< 2688),
  0,
  (0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410100000000000 <<< 2688),
  0,
  0,
  0,
  0,
  0,
  (0x410000000000000000000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000410100000000000 <<< 2688),
  0,
  (0x41010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  0,
  (0x41010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x4101000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 3072)]

private def slab38 : Array Nat := #[
  0,
  0,
  (0x1000000000000000000000000000000400000000000000000000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 2752),
  0,
  (0x10000000000000 <<< 3264),
  0,
  0,
  0,
  0,
  0,
  (0x1000000000000000000000000000000400000000000000000000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 2752),
  (0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x400000000000000 <<< 2816),
  (0x400000000000000 <<< 2816),
  (0x400000000000000 <<< 2816),
  (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 2816),
  (0x400000000000000 <<< 2816),
  (0x100000000000000000000000000000040000000000000000000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 2816),
  (0x400000000000000040000000000000000000000000000000400000000000000 <<< 2816),
  (0x400000000000000040000000000000004000000000000000400000000000000 <<< 2816),
  (0x1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000000400000000000000 <<< 2816),
  (0x4000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 2752),
  (0x10100000000000 <<< 3328),
  (0x4101000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 3072)]

private def slab39 : Array Nat := #[
  0,
  0,
  (0x4100000000000000410100000000000040000000000000000000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 2816),
  0,
  (0x4100000000000000410100000000000 <<< 3200),
  0,
  0,
  0,
  0,
  0,
  (0x4100000000000000410100000000000040000000000000000000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 2816),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x4000000000000000400000000000000040000000000000004000000000000000400000000000000 <<< 2752),
  (0x10100000000000 <<< 3328),
  (0x4101000000000000000000000000000000000000000000000000000000000000400000000000000 <<< 3072)]

private def slab40 : Array Nat := #[
  0,
  0,
  (0x410004000000000 <<< 3264),
  0,
  (0x410004000000000 <<< 3264),
  0,
  0,
  0,
  0,
  0,
  (0x410004000000000000000c000000000 <<< 3200),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x100000000000 <<< 3328),
  (0x100000000000 <<< 3328),
  (0x100000000000 <<< 3328),
  (0x100000000000 <<< 3328),
  (0x100000000000 <<< 3328),
  (0x100000000000 <<< 3328),
  (0x100000000000 <<< 3328),
  (0x100000000000 <<< 3328)]

private def slab41 : Array Nat := #[
  0,
  0,
  (0x41000000000000004101500000000000400010000000000 <<< 3136),
  0,
  (0x4100000000000000410150000000000 <<< 3200),
  0,
  0,
  0,
  0,
  0,
  (0x41000000000000004101500000000000400010000000000 <<< 3136)]

private def slab42 : Array Nat := #[
  0,
  0,
  (0x7fc00000000000007ffff00000000000704010000000000 <<< 3136),
  (0x7fc00000000000007ffff0000000000 <<< 3200),
  (0x7fc00000000000007ffff0000000000 <<< 3200),
  (0x7fc00000000000007ffff0000000000 <<< 3200),
  (0x7fc00000000000007ffff0000000000 <<< 3200),
  (0x7fc00000000000007ffff0000000000 <<< 3200),
  (0x7fc00000000000007ffff0000000000 <<< 3200),
  (0x7fc00000000000007ffff0000000000 <<< 3200),
  (0x7fc00000000000007ffff00000000000704010000000000 <<< 3136)]

private def slab43 : Array Nat := #[
  0,
  0,
  (0x7040000000000000704010000000000 <<< 3200),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x70400000000000007040100000000000000010000000000 <<< 3136)]

private def slab44 : Array Nat := #[
  0,
  0,
  (0x704000000000000 <<< 3264),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x704000000000000 <<< 3264),
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  (0x704000000000000 <<< 3264)]

private def certificate : Marks := #[
  #[], #[], slab2, slab3, slab4, slab5, slab6, slab7, slab8, slab9, slab10, slab11, slab12, slab13, slab14, slab15, slab16, slab17, slab18, slab19, slab20, slab21, slab22, slab23, slab24, slab25, slab26, slab27, slab28, slab29, slab30, slab31, slab32, slab33, slab34, slab35, slab36, slab37, slab38, slab39, slab40, slab41, slab42, slab43, slab44]

private def layout : List Cell := [
  mkCell 40 28 48 40,
  mkCell 22 54 34 58,
  mkCell 6 22 14 36,
  mkCell 12 20 14 22,
  mkCell 2 38 8 50,
  mkCell 16 34 30 46,
  mkCell 16 46 18 48,
  mkCell 34 52 42 58,
  mkCell 10 18 12 20,
  mkCell 38 10 44 28,
  mkCell 20 46 32 54,
  mkCell 42 50 50 56,
  mkCell 30 44 32 46,
  mkCell 36 12 38 14,
  mkCell 48 24 52 38,
  mkCell 42 40 50 50,
  mkCell 40 40 42 42,
  mkCell 30 30 40 44,
  mkCell 10 56 22 58,
  mkCell 42 2 50 10,
  mkCell 4 2 10 10,
  mkCell 2 24 6 38,
  mkCell 34 2 42 4,
  mkCell 36 10 38 12,
  mkCell 8 36 16 50,
  mkCell 50 38 52 50,
  mkCell 26 14 38 30,
  mkCell 24 6 36 14,
  mkCell 28 30 30 32,
  mkCell 44 24 46 26,
  mkCell 40 42 42 44,
  mkCell 10 2 22 8,
  mkCell 36 4 42 10,
  mkCell 6 36 8 38,
  mkCell 14 34 16 36,
  mkCell 14 18 26 34,
  mkCell 10 8 24 18,
  mkCell 46 26 48 28,
  mkCell 32 44 42 52,
  mkCell 4 10 10 22,
  mkCell 2 10 4 24,
  mkCell 4 50 10 56,
  mkCell 18 48 20 50,
  mkCell 24 16 26 18,
  mkCell 10 50 20 56,
  mkCell 22 2 34 6,
  mkCell 26 32 28 34,
  mkCell 24 14 26 16,
  mkCell 44 10 52 24,
  mkCell 32 52 34 54]



private def frame : Brick := ⟨1, 1, 26, 29, by decide⟩

private def bricks : List Brick := [
  ⟨20, 14, 24, 20, by decide⟩,
  ⟨11, 27, 17, 29, by decide⟩,
  ⟨3, 11, 7, 18, by decide⟩,
  ⟨6, 10, 7, 11, by decide⟩,
  ⟨1, 19, 4, 25, by decide⟩,
  ⟨8, 17, 15, 23, by decide⟩,
  ⟨8, 23, 9, 24, by decide⟩,
  ⟨17, 26, 21, 29, by decide⟩,
  ⟨5, 9, 6, 10, by decide⟩,
  ⟨19, 5, 22, 14, by decide⟩,
  ⟨10, 23, 16, 27, by decide⟩,
  ⟨21, 25, 25, 28, by decide⟩,
  ⟨15, 22, 16, 23, by decide⟩,
  ⟨18, 6, 19, 7, by decide⟩,
  ⟨24, 12, 26, 19, by decide⟩,
  ⟨21, 20, 25, 25, by decide⟩,
  ⟨20, 20, 21, 21, by decide⟩,
  ⟨15, 15, 20, 22, by decide⟩,
  ⟨5, 28, 11, 29, by decide⟩,
  ⟨21, 1, 25, 5, by decide⟩,
  ⟨2, 1, 5, 5, by decide⟩,
  ⟨1, 12, 3, 19, by decide⟩,
  ⟨17, 1, 21, 2, by decide⟩,
  ⟨18, 5, 19, 6, by decide⟩,
  ⟨4, 18, 8, 25, by decide⟩,
  ⟨25, 19, 26, 25, by decide⟩,
  ⟨13, 7, 19, 15, by decide⟩,
  ⟨12, 3, 18, 7, by decide⟩,
  ⟨14, 15, 15, 16, by decide⟩,
  ⟨22, 12, 23, 13, by decide⟩,
  ⟨20, 21, 21, 22, by decide⟩,
  ⟨5, 1, 11, 4, by decide⟩,
  ⟨18, 2, 21, 5, by decide⟩,
  ⟨3, 18, 4, 19, by decide⟩,
  ⟨7, 17, 8, 18, by decide⟩,
  ⟨7, 9, 13, 17, by decide⟩,
  ⟨5, 4, 12, 9, by decide⟩,
  ⟨23, 13, 24, 14, by decide⟩,
  ⟨16, 22, 21, 26, by decide⟩,
  ⟨2, 5, 5, 11, by decide⟩,
  ⟨1, 5, 2, 12, by decide⟩,
  ⟨2, 25, 5, 28, by decide⟩,
  ⟨9, 24, 10, 25, by decide⟩,
  ⟨12, 8, 13, 9, by decide⟩,
  ⟨5, 25, 10, 28, by decide⟩,
  ⟨11, 1, 17, 3, by decide⟩,
  ⟨13, 16, 14, 17, by decide⟩,
  ⟨12, 7, 13, 8, by decide⟩,
  ⟨22, 5, 26, 12, by decide⟩,
  ⟨16, 26, 17, 27, by decide⟩]

private theorem validPacking : checkPacking frame bricks = true := by decide +kernel

private theorem projected : bricks.map Brick.cell = layout := by rfl

/- Each group checks consecutive rows. Keeping the small computations
within the same proof also bounds the number of simultaneous kernel jobs. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedGroup0 : RowsGood certificate layout 0 33449 := by
  have r0 : RowsGood certificate layout 0 750 := rows_checked (by decide +kernel)
  have r1 : RowsGood certificate layout 750 1500 := rows_checked (by decide +kernel)
  have r2 : RowsGood certificate layout 1500 2250 := rows_checked (by decide +kernel)
  have r3 : RowsGood certificate layout 2250 3000 := rows_checked (by decide +kernel)
  have r4 : RowsGood certificate layout 3000 3750 := rows_checked (by decide +kernel)
  have r5 : RowsGood certificate layout 3750 4500 := rows_checked (by decide +kernel)
  have r6 : RowsGood certificate layout 4500 5250 := rows_checked (by decide +kernel)
  have r7 : RowsGood certificate layout 5250 6000 := rows_checked (by decide +kernel)
  have r8 : RowsGood certificate layout 6000 6750 := rows_checked (by decide +kernel)
  have r9 : RowsGood certificate layout 6750 7500 := rows_checked (by decide +kernel)
  have r10 : RowsGood certificate layout 7500 8250 := rows_checked (by decide +kernel)
  have r11 : RowsGood certificate layout 8250 8350 := rows_checked (by decide +kernel)
  have r12 : RowsGood certificate layout 8350 8362 := rows_checked (by decide +kernel)
  have r13 : RowsGood certificate layout 8362 8368 := rows_checked (by decide +kernel)
  have r14 : RowsGood certificate layout 8368 8372 := rows_checked (by decide +kernel)
  have r15 : RowsGood certificate layout 8372 8434 := rows_checked (by decide +kernel)
  have r16 : RowsGood certificate layout 8434 8470 := rows_checked (by decide +kernel)
  have r17 : RowsGood certificate layout 8470 8490 := rows_checked (by decide +kernel)
  have r18 : RowsGood certificate layout 8490 8500 := rows_checked (by decide +kernel)
  have r19 : RowsGood certificate layout 8500 8562 := rows_checked (by decide +kernel)
  have r20 : RowsGood certificate layout 8562 8598 := rows_checked (by decide +kernel)
  have r21 : RowsGood certificate layout 8598 8618 := rows_checked (by decide +kernel)
  have r22 : RowsGood certificate layout 8618 8628 := rows_checked (by decide +kernel)
  have r23 : RowsGood certificate layout 8628 8682 := rows_checked (by decide +kernel)
  have r24 : RowsGood certificate layout 8682 8692 := rows_checked (by decide +kernel)
  have r25 : RowsGood certificate layout 8692 8726 := rows_checked (by decide +kernel)
  have r26 : RowsGood certificate layout 8726 8756 := rows_checked (by decide +kernel)
  have r27 : RowsGood certificate layout 8756 8818 := rows_checked (by decide +kernel)
  have r28 : RowsGood certificate layout 8818 8868 := rows_checked (by decide +kernel)
  have r29 : RowsGood certificate layout 8868 8875 := rows_checked (by decide +kernel)
  have r30 : RowsGood certificate layout 8875 8881 := rows_checked (by decide +kernel)
  have r31 : RowsGood certificate layout 8881 8884 := rows_checked (by decide +kernel)
  have r32 : RowsGood certificate layout 8884 8948 := rows_checked (by decide +kernel)
  have r33 : RowsGood certificate layout 8948 9012 := rows_checked (by decide +kernel)
  have r34 : RowsGood certificate layout 9012 9076 := rows_checked (by decide +kernel)
  have r35 : RowsGood certificate layout 9076 9117 := rows_checked (by decide +kernel)
  have r36 : RowsGood certificate layout 9117 9140 := rows_checked (by decide +kernel)
  have r37 : RowsGood certificate layout 9140 9204 := rows_checked (by decide +kernel)
  have r38 : RowsGood certificate layout 9204 9268 := rows_checked (by decide +kernel)
  have r39 : RowsGood certificate layout 9268 9332 := rows_checked (by decide +kernel)
  have r40 : RowsGood certificate layout 9332 9367 := rows_checked (by decide +kernel)
  have r41 : RowsGood certificate layout 9367 9460 := rows_checked (by decide +kernel)
  have r42 : RowsGood certificate layout 9460 9588 := rows_checked (by decide +kernel)
  have r43 : RowsGood certificate layout 9588 9766 := rows_checked (by decide +kernel)
  have r44 : RowsGood certificate layout 9766 9908 := rows_checked (by decide +kernel)
  have r45 : RowsGood certificate layout 9908 10026 := rows_checked (by decide +kernel)
  have r46 : RowsGood certificate layout 10026 10100 := rows_checked (by decide +kernel)
  have r47 : RowsGood certificate layout 10100 10152 := rows_checked (by decide +kernel)
  have r48 : RowsGood certificate layout 10152 10270 := rows_checked (by decide +kernel)
  have r49 : RowsGood certificate layout 10270 10384 := rows_checked (by decide +kernel)
  have r50 : RowsGood certificate layout 10384 10484 := rows_checked (by decide +kernel)
  have r51 : RowsGood certificate layout 10484 10675 := rows_checked (by decide +kernel)
  have r52 : RowsGood certificate layout 10675 10800 := rows_checked (by decide +kernel)
  have r53 : RowsGood certificate layout 10800 10984 := rows_checked (by decide +kernel)
  have r54 : RowsGood certificate layout 10984 11314 := rows_checked (by decide +kernel)
  have r55 : RowsGood certificate layout 11314 12064 := rows_checked (by decide +kernel)
  have r56 : RowsGood certificate layout 12064 12456 := rows_checked (by decide +kernel)
  have r57 : RowsGood certificate layout 12456 12468 := rows_checked (by decide +kernel)
  have r58 : RowsGood certificate layout 12468 12566 := rows_checked (by decide +kernel)
  have r59 : RowsGood certificate layout 12566 12644 := rows_checked (by decide +kernel)
  have r60 : RowsGood certificate layout 12644 12708 := rows_checked (by decide +kernel)
  have r61 : RowsGood certificate layout 12708 12786 := rows_checked (by decide +kernel)
  have r62 : RowsGood certificate layout 12786 12821 := rows_checked (by decide +kernel)
  have r63 : RowsGood certificate layout 12821 12906 := rows_checked (by decide +kernel)
  have r64 : RowsGood certificate layout 12906 12971 := rows_checked (by decide +kernel)
  have r65 : RowsGood certificate layout 12971 13721 := rows_checked (by decide +kernel)
  have r66 : RowsGood certificate layout 13721 14471 := rows_checked (by decide +kernel)
  have r67 : RowsGood certificate layout 14471 15221 := rows_checked (by decide +kernel)
  have r68 : RowsGood certificate layout 15221 15971 := rows_checked (by decide +kernel)
  have r69 : RowsGood certificate layout 15971 16559 := rows_checked (by decide +kernel)
  have r70 : RowsGood certificate layout 16559 16627 := rows_checked (by decide +kernel)
  have r71 : RowsGood certificate layout 16627 16691 := rows_checked (by decide +kernel)
  have r72 : RowsGood certificate layout 16691 16756 := rows_checked (by decide +kernel)
  have r73 : RowsGood certificate layout 16756 16820 := rows_checked (by decide +kernel)
  have r74 : RowsGood certificate layout 16820 16884 := rows_checked (by decide +kernel)
  have r75 : RowsGood certificate layout 16884 16948 := rows_checked (by decide +kernel)
  have r76 : RowsGood certificate layout 16948 17061 := rows_checked (by decide +kernel)
  have r77 : RowsGood certificate layout 17061 17074 := rows_checked (by decide +kernel)
  have r78 : RowsGood certificate layout 17074 17196 := rows_checked (by decide +kernel)
  have r79 : RowsGood certificate layout 17196 17332 := rows_checked (by decide +kernel)
  have r80 : RowsGood certificate layout 17332 17524 := rows_checked (by decide +kernel)
  have r81 : RowsGood certificate layout 17524 17716 := rows_checked (by decide +kernel)
  have r82 : RowsGood certificate layout 17716 18466 := rows_checked (by decide +kernel)
  have r83 : RowsGood certificate layout 18466 19216 := rows_checked (by decide +kernel)
  have r84 : RowsGood certificate layout 19216 19966 := rows_checked (by decide +kernel)
  have r85 : RowsGood certificate layout 19966 20656 := rows_checked (by decide +kernel)
  have r86 : RowsGood certificate layout 20656 21169 := rows_checked (by decide +kernel)
  have r87 : RowsGood certificate layout 21169 21919 := rows_checked (by decide +kernel)
  have r88 : RowsGood certificate layout 21919 22669 := rows_checked (by decide +kernel)
  have r89 : RowsGood certificate layout 22669 23419 := rows_checked (by decide +kernel)
  have r90 : RowsGood certificate layout 23419 24169 := rows_checked (by decide +kernel)
  have r91 : RowsGood certificate layout 24169 24742 := rows_checked (by decide +kernel)
  have r92 : RowsGood certificate layout 24742 24752 := rows_checked (by decide +kernel)
  have r93 : RowsGood certificate layout 24752 25256 := rows_checked (by decide +kernel)
  have r94 : RowsGood certificate layout 25256 25264 := rows_checked (by decide +kernel)
  have r95 : RowsGood certificate layout 25264 26014 := rows_checked (by decide +kernel)
  have r96 : RowsGood certificate layout 26014 26536 := rows_checked (by decide +kernel)
  have r97 : RowsGood certificate layout 26536 26932 := rows_checked (by decide +kernel)
  have r98 : RowsGood certificate layout 26932 27682 := rows_checked (by decide +kernel)
  have r99 : RowsGood certificate layout 27682 28432 := rows_checked (by decide +kernel)
  have r100 : RowsGood certificate layout 28432 28849 := rows_checked (by decide +kernel)
  have r101 : RowsGood certificate layout 28849 29364 := rows_checked (by decide +kernel)
  have r102 : RowsGood certificate layout 29364 30114 := rows_checked (by decide +kernel)
  have r103 : RowsGood certificate layout 30114 30864 := rows_checked (by decide +kernel)
  have r104 : RowsGood certificate layout 30864 31614 := rows_checked (by decide +kernel)
  have r105 : RowsGood certificate layout 31614 32364 := rows_checked (by decide +kernel)
  have r106 : RowsGood certificate layout 32364 32926 := rows_checked (by decide +kernel)
  have r107 : RowsGood certificate layout 32926 32942 := rows_checked (by decide +kernel)
  have r108 : RowsGood certificate layout 32942 33449 := rows_checked (by decide +kernel)
  exact (rows_join (rows_join (rows_join (rows_join (rows_join (rows_join r0 (rows_join r1 r2)) (rows_join r3 (rows_join r4 r5))) (rows_join (rows_join r6 (rows_join r7 r8)) (rows_join (rows_join r9 r10) (rows_join r11 r12)))) (rows_join (rows_join (rows_join r13 (rows_join r14 r15)) (rows_join (rows_join r16 r17) (rows_join r18 r19))) (rows_join (rows_join r20 (rows_join r21 r22)) (rows_join (rows_join r23 r24) (rows_join r25 r26))))) (rows_join (rows_join (rows_join (rows_join r27 (rows_join r28 r29)) (rows_join r30 (rows_join r31 r32))) (rows_join (rows_join r33 (rows_join r34 r35)) (rows_join (rows_join r36 r37) (rows_join r38 r39)))) (rows_join (rows_join (rows_join r40 (rows_join r41 r42)) (rows_join (rows_join r43 r44) (rows_join r45 r46))) (rows_join (rows_join r47 (rows_join r48 r49)) (rows_join (rows_join r50 r51) (rows_join r52 r53)))))) (rows_join (rows_join (rows_join (rows_join (rows_join r54 (rows_join r55 r56)) (rows_join r57 (rows_join r58 r59))) (rows_join (rows_join r60 (rows_join r61 r62)) (rows_join (rows_join r63 r64) (rows_join r65 r66)))) (rows_join (rows_join (rows_join r67 (rows_join r68 r69)) (rows_join (rows_join r70 r71) (rows_join r72 r73))) (rows_join (rows_join r74 (rows_join r75 r76)) (rows_join (rows_join r77 r78) (rows_join r79 r80))))) (rows_join (rows_join (rows_join (rows_join r81 (rows_join r82 r83)) (rows_join (rows_join r84 r85) (rows_join r86 r87))) (rows_join (rows_join r88 (rows_join r89 r90)) (rows_join (rows_join r91 r92) (rows_join r93 r94)))) (rows_join (rows_join (rows_join r95 (rows_join r96 r97)) (rows_join (rows_join r98 r99) (rows_join r100 r101))) (rows_join (rows_join r102 (rows_join r103 r104)) (rows_join (rows_join r105 r106) (rows_join r107 r108)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedGroup1 : RowsGood certificate layout 33449 101983 := by
  have r109 : RowsGood certificate layout 33449 33459 := rows_checked (by decide +kernel)
  have r110 : RowsGood certificate layout 33459 34209 := rows_checked (by decide +kernel)
  have r111 : RowsGood certificate layout 34209 34959 := rows_checked (by decide +kernel)
  have r112 : RowsGood certificate layout 34959 35373 := rows_checked (by decide +kernel)
  have r113 : RowsGood certificate layout 35373 36123 := rows_checked (by decide +kernel)
  have r114 : RowsGood certificate layout 36123 36873 := rows_checked (by decide +kernel)
  have r115 : RowsGood certificate layout 36873 37041 := rows_checked (by decide +kernel)
  have r116 : RowsGood certificate layout 37041 37556 := rows_checked (by decide +kernel)
  have r117 : RowsGood certificate layout 37556 38306 := rows_checked (by decide +kernel)
  have r118 : RowsGood certificate layout 38306 39056 := rows_checked (by decide +kernel)
  have r119 : RowsGood certificate layout 39056 39806 := rows_checked (by decide +kernel)
  have r120 : RowsGood certificate layout 39806 40556 := rows_checked (by decide +kernel)
  have r121 : RowsGood certificate layout 40556 41130 := rows_checked (by decide +kernel)
  have r122 : RowsGood certificate layout 41130 41194 := rows_checked (by decide +kernel)
  have r123 : RowsGood certificate layout 41194 41258 := rows_checked (by decide +kernel)
  have r124 : RowsGood certificate layout 41258 41331 := rows_checked (by decide +kernel)
  have r125 : RowsGood certificate layout 41331 41394 := rows_checked (by decide +kernel)
  have r126 : RowsGood certificate layout 41394 41460 := rows_checked (by decide +kernel)
  have r127 : RowsGood certificate layout 41460 41523 := rows_checked (by decide +kernel)
  have r128 : RowsGood certificate layout 41523 41588 := rows_checked (by decide +kernel)
  have r129 : RowsGood certificate layout 41588 41649 := rows_checked (by decide +kernel)
  have r130 : RowsGood certificate layout 41649 41772 := rows_checked (by decide +kernel)
  have r131 : RowsGood certificate layout 41772 41894 := rows_checked (by decide +kernel)
  have r132 : RowsGood certificate layout 41894 42100 := rows_checked (by decide +kernel)
  have r133 : RowsGood certificate layout 42100 42228 := rows_checked (by decide +kernel)
  have r134 : RowsGood certificate layout 42228 42978 := rows_checked (by decide +kernel)
  have r135 : RowsGood certificate layout 42978 43728 := rows_checked (by decide +kernel)
  have r136 : RowsGood certificate layout 43728 44478 := rows_checked (by decide +kernel)
  have r137 : RowsGood certificate layout 44478 45228 := rows_checked (by decide +kernel)
  have r138 : RowsGood certificate layout 45228 45978 := rows_checked (by decide +kernel)
  have r139 : RowsGood certificate layout 45978 46728 := rows_checked (by decide +kernel)
  have r140 : RowsGood certificate layout 46728 47478 := rows_checked (by decide +kernel)
  have r141 : RowsGood certificate layout 47478 48228 := rows_checked (by decide +kernel)
  have r142 : RowsGood certificate layout 48228 48978 := rows_checked (by decide +kernel)
  have r143 : RowsGood certificate layout 48978 49700 := rows_checked (by decide +kernel)
  have r144 : RowsGood certificate layout 49700 50450 := rows_checked (by decide +kernel)
  have r145 : RowsGood certificate layout 50450 51200 := rows_checked (by decide +kernel)
  have r146 : RowsGood certificate layout 51200 51950 := rows_checked (by decide +kernel)
  have r147 : RowsGood certificate layout 51950 52700 := rows_checked (by decide +kernel)
  have r148 : RowsGood certificate layout 52700 53450 := rows_checked (by decide +kernel)
  have r149 : RowsGood certificate layout 53450 54200 := rows_checked (by decide +kernel)
  have r150 : RowsGood certificate layout 54200 54950 := rows_checked (by decide +kernel)
  have r151 : RowsGood certificate layout 54950 55700 := rows_checked (by decide +kernel)
  have r152 : RowsGood certificate layout 55700 56450 := rows_checked (by decide +kernel)
  have r153 : RowsGood certificate layout 56450 57200 := rows_checked (by decide +kernel)
  have r154 : RowsGood certificate layout 57200 57511 := rows_checked (by decide +kernel)
  have r155 : RowsGood certificate layout 57511 57521 := rows_checked (by decide +kernel)
  have r156 : RowsGood certificate layout 57521 58271 := rows_checked (by decide +kernel)
  have r157 : RowsGood certificate layout 58271 58926 := rows_checked (by decide +kernel)
  have r158 : RowsGood certificate layout 58926 59419 := rows_checked (by decide +kernel)
  have r159 : RowsGood certificate layout 59419 60169 := rows_checked (by decide +kernel)
  have r160 : RowsGood certificate layout 60169 60919 := rows_checked (by decide +kernel)
  have r161 : RowsGood certificate layout 60919 61669 := rows_checked (by decide +kernel)
  have r162 : RowsGood certificate layout 61669 62419 := rows_checked (by decide +kernel)
  have r163 : RowsGood certificate layout 62419 63169 := rows_checked (by decide +kernel)
  have r164 : RowsGood certificate layout 63169 63919 := rows_checked (by decide +kernel)
  have r165 : RowsGood certificate layout 63919 64669 := rows_checked (by decide +kernel)
  have r166 : RowsGood certificate layout 64669 65419 := rows_checked (by decide +kernel)
  have r167 : RowsGood certificate layout 65419 65706 := rows_checked (by decide +kernel)
  have r168 : RowsGood certificate layout 65706 66084 := rows_checked (by decide +kernel)
  have r169 : RowsGood certificate layout 66084 66740 := rows_checked (by decide +kernel)
  have r170 : RowsGood certificate layout 66740 67490 := rows_checked (by decide +kernel)
  have r171 : RowsGood certificate layout 67490 68020 := rows_checked (by decide +kernel)
  have r172 : RowsGood certificate layout 68020 68466 := rows_checked (by decide +kernel)
  have r173 : RowsGood certificate layout 68466 69216 := rows_checked (by decide +kernel)
  have r174 : RowsGood certificate layout 69216 69966 := rows_checked (by decide +kernel)
  have r175 : RowsGood certificate layout 69966 70716 := rows_checked (by decide +kernel)
  have r176 : RowsGood certificate layout 70716 71466 := rows_checked (by decide +kernel)
  have r177 : RowsGood certificate layout 71466 72216 := rows_checked (by decide +kernel)
  have r178 : RowsGood certificate layout 72216 72966 := rows_checked (by decide +kernel)
  have r179 : RowsGood certificate layout 72966 73716 := rows_checked (by decide +kernel)
  have r180 : RowsGood certificate layout 73716 74282 := rows_checked (by decide +kernel)
  have r181 : RowsGood certificate layout 74282 75032 := rows_checked (by decide +kernel)
  have r182 : RowsGood certificate layout 75032 75782 := rows_checked (by decide +kernel)
  have r183 : RowsGood certificate layout 75782 76532 := rows_checked (by decide +kernel)
  have r184 : RowsGood certificate layout 76532 77282 := rows_checked (by decide +kernel)
  have r185 : RowsGood certificate layout 77282 78032 := rows_checked (by decide +kernel)
  have r186 : RowsGood certificate layout 78032 78782 := rows_checked (by decide +kernel)
  have r187 : RowsGood certificate layout 78782 79532 := rows_checked (by decide +kernel)
  have r188 : RowsGood certificate layout 79532 80282 := rows_checked (by decide +kernel)
  have r189 : RowsGood certificate layout 80282 81032 := rows_checked (by decide +kernel)
  have r190 : RowsGood certificate layout 81032 81782 := rows_checked (by decide +kernel)
  have r191 : RowsGood certificate layout 81782 82095 := rows_checked (by decide +kernel)
  have r192 : RowsGood certificate layout 82095 82483 := rows_checked (by decide +kernel)
  have r193 : RowsGood certificate layout 82483 83233 := rows_checked (by decide +kernel)
  have r194 : RowsGood certificate layout 83233 83983 := rows_checked (by decide +kernel)
  have r195 : RowsGood certificate layout 83983 84733 := rows_checked (by decide +kernel)
  have r196 : RowsGood certificate layout 84733 85483 := rows_checked (by decide +kernel)
  have r197 : RowsGood certificate layout 85483 86233 := rows_checked (by decide +kernel)
  have r198 : RowsGood certificate layout 86233 86983 := rows_checked (by decide +kernel)
  have r199 : RowsGood certificate layout 86983 87733 := rows_checked (by decide +kernel)
  have r200 : RowsGood certificate layout 87733 88483 := rows_checked (by decide +kernel)
  have r201 : RowsGood certificate layout 88483 89233 := rows_checked (by decide +kernel)
  have r202 : RowsGood certificate layout 89233 89983 := rows_checked (by decide +kernel)
  have r203 : RowsGood certificate layout 89983 90733 := rows_checked (by decide +kernel)
  have r204 : RowsGood certificate layout 90733 91483 := rows_checked (by decide +kernel)
  have r205 : RowsGood certificate layout 91483 92233 := rows_checked (by decide +kernel)
  have r206 : RowsGood certificate layout 92233 92983 := rows_checked (by decide +kernel)
  have r207 : RowsGood certificate layout 92983 93733 := rows_checked (by decide +kernel)
  have r208 : RowsGood certificate layout 93733 94483 := rows_checked (by decide +kernel)
  have r209 : RowsGood certificate layout 94483 95233 := rows_checked (by decide +kernel)
  have r210 : RowsGood certificate layout 95233 95983 := rows_checked (by decide +kernel)
  have r211 : RowsGood certificate layout 95983 96733 := rows_checked (by decide +kernel)
  have r212 : RowsGood certificate layout 96733 97483 := rows_checked (by decide +kernel)
  have r213 : RowsGood certificate layout 97483 98233 := rows_checked (by decide +kernel)
  have r214 : RowsGood certificate layout 98233 98983 := rows_checked (by decide +kernel)
  have r215 : RowsGood certificate layout 98983 99733 := rows_checked (by decide +kernel)
  have r216 : RowsGood certificate layout 99733 100483 := rows_checked (by decide +kernel)
  have r217 : RowsGood certificate layout 100483 101233 := rows_checked (by decide +kernel)
  have r218 : RowsGood certificate layout 101233 101983 := rows_checked (by decide +kernel)
  exact (rows_join (rows_join (rows_join (rows_join (rows_join (rows_join r109 (rows_join r110 r111)) (rows_join r112 (rows_join r113 r114))) (rows_join (rows_join r115 (rows_join r116 r117)) (rows_join (rows_join r118 r119) (rows_join r120 r121)))) (rows_join (rows_join (rows_join r122 (rows_join r123 r124)) (rows_join (rows_join r125 r126) (rows_join r127 r128))) (rows_join (rows_join r129 (rows_join r130 r131)) (rows_join (rows_join r132 r133) (rows_join r134 r135))))) (rows_join (rows_join (rows_join (rows_join r136 (rows_join r137 r138)) (rows_join (rows_join r139 r140) (rows_join r141 r142))) (rows_join (rows_join r143 (rows_join r144 r145)) (rows_join (rows_join r146 r147) (rows_join r148 r149)))) (rows_join (rows_join (rows_join r150 (rows_join r151 r152)) (rows_join (rows_join r153 r154) (rows_join r155 r156))) (rows_join (rows_join r157 (rows_join r158 r159)) (rows_join (rows_join r160 r161) (rows_join r162 r163)))))) (rows_join (rows_join (rows_join (rows_join (rows_join r164 (rows_join r165 r166)) (rows_join r167 (rows_join r168 r169))) (rows_join (rows_join r170 (rows_join r171 r172)) (rows_join (rows_join r173 r174) (rows_join r175 r176)))) (rows_join (rows_join (rows_join r177 (rows_join r178 r179)) (rows_join (rows_join r180 r181) (rows_join r182 r183))) (rows_join (rows_join r184 (rows_join r185 r186)) (rows_join (rows_join r187 r188) (rows_join r189 r190))))) (rows_join (rows_join (rows_join (rows_join r191 (rows_join r192 r193)) (rows_join (rows_join r194 r195) (rows_join r196 r197))) (rows_join (rows_join r198 (rows_join r199 r200)) (rows_join (rows_join r201 r202) (rows_join r203 r204)))) (rows_join (rows_join (rows_join r205 (rows_join r206 r207)) (rows_join (rows_join r208 r209) (rows_join r210 r211))) (rows_join (rows_join r212 (rows_join r213 r214)) (rows_join (rows_join r215 r216) (rows_join r217 r218)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedGroup2 : RowsGood certificate layout 101983 180222 := by
  have r219 : RowsGood certificate layout 101983 102733 := rows_checked (by decide +kernel)
  have r220 : RowsGood certificate layout 102733 103483 := rows_checked (by decide +kernel)
  have r221 : RowsGood certificate layout 103483 104233 := rows_checked (by decide +kernel)
  have r222 : RowsGood certificate layout 104233 104983 := rows_checked (by decide +kernel)
  have r223 : RowsGood certificate layout 104983 105733 := rows_checked (by decide +kernel)
  have r224 : RowsGood certificate layout 105733 106483 := rows_checked (by decide +kernel)
  have r225 : RowsGood certificate layout 106483 106672 := rows_checked (by decide +kernel)
  have r226 : RowsGood certificate layout 106672 107422 := rows_checked (by decide +kernel)
  have r227 : RowsGood certificate layout 107422 107956 := rows_checked (by decide +kernel)
  have r228 : RowsGood certificate layout 107956 108706 := rows_checked (by decide +kernel)
  have r229 : RowsGood certificate layout 108706 109456 := rows_checked (by decide +kernel)
  have r230 : RowsGood certificate layout 109456 110206 := rows_checked (by decide +kernel)
  have r231 : RowsGood certificate layout 110206 110956 := rows_checked (by decide +kernel)
  have r232 : RowsGood certificate layout 110956 111706 := rows_checked (by decide +kernel)
  have r233 : RowsGood certificate layout 111706 112456 := rows_checked (by decide +kernel)
  have r234 : RowsGood certificate layout 112456 113206 := rows_checked (by decide +kernel)
  have r235 : RowsGood certificate layout 113206 113956 := rows_checked (by decide +kernel)
  have r236 : RowsGood certificate layout 113956 114706 := rows_checked (by decide +kernel)
  have r237 : RowsGood certificate layout 114706 115456 := rows_checked (by decide +kernel)
  have r238 : RowsGood certificate layout 115456 116206 := rows_checked (by decide +kernel)
  have r239 : RowsGood certificate layout 116206 116956 := rows_checked (by decide +kernel)
  have r240 : RowsGood certificate layout 116956 117706 := rows_checked (by decide +kernel)
  have r241 : RowsGood certificate layout 117706 118456 := rows_checked (by decide +kernel)
  have r242 : RowsGood certificate layout 118456 119206 := rows_checked (by decide +kernel)
  have r243 : RowsGood certificate layout 119206 119956 := rows_checked (by decide +kernel)
  have r244 : RowsGood certificate layout 119956 120706 := rows_checked (by decide +kernel)
  have r245 : RowsGood certificate layout 120706 121456 := rows_checked (by decide +kernel)
  have r246 : RowsGood certificate layout 121456 122206 := rows_checked (by decide +kernel)
  have r247 : RowsGood certificate layout 122206 122956 := rows_checked (by decide +kernel)
  have r248 : RowsGood certificate layout 122956 123306 := rows_checked (by decide +kernel)
  have r249 : RowsGood certificate layout 123306 124056 := rows_checked (by decide +kernel)
  have r250 : RowsGood certificate layout 124056 124806 := rows_checked (by decide +kernel)
  have r251 : RowsGood certificate layout 124806 125556 := rows_checked (by decide +kernel)
  have r252 : RowsGood certificate layout 125556 126306 := rows_checked (by decide +kernel)
  have r253 : RowsGood certificate layout 126306 127056 := rows_checked (by decide +kernel)
  have r254 : RowsGood certificate layout 127056 127806 := rows_checked (by decide +kernel)
  have r255 : RowsGood certificate layout 127806 128556 := rows_checked (by decide +kernel)
  have r256 : RowsGood certificate layout 128556 129306 := rows_checked (by decide +kernel)
  have r257 : RowsGood certificate layout 129306 130056 := rows_checked (by decide +kernel)
  have r258 : RowsGood certificate layout 130056 130806 := rows_checked (by decide +kernel)
  have r259 : RowsGood certificate layout 130806 131498 := rows_checked (by decide +kernel)
  have r260 : RowsGood certificate layout 131498 132248 := rows_checked (by decide +kernel)
  have r261 : RowsGood certificate layout 132248 132998 := rows_checked (by decide +kernel)
  have r262 : RowsGood certificate layout 132998 133748 := rows_checked (by decide +kernel)
  have r263 : RowsGood certificate layout 133748 134498 := rows_checked (by decide +kernel)
  have r264 : RowsGood certificate layout 134498 135248 := rows_checked (by decide +kernel)
  have r265 : RowsGood certificate layout 135248 135998 := rows_checked (by decide +kernel)
  have r266 : RowsGood certificate layout 135998 136748 := rows_checked (by decide +kernel)
  have r267 : RowsGood certificate layout 136748 137498 := rows_checked (by decide +kernel)
  have r268 : RowsGood certificate layout 137498 138248 := rows_checked (by decide +kernel)
  have r269 : RowsGood certificate layout 138248 138998 := rows_checked (by decide +kernel)
  have r270 : RowsGood certificate layout 138998 139507 := rows_checked (by decide +kernel)
  have r271 : RowsGood certificate layout 139507 139635 := rows_checked (by decide +kernel)
  have r272 : RowsGood certificate layout 139635 140385 := rows_checked (by decide +kernel)
  have r273 : RowsGood certificate layout 140385 141135 := rows_checked (by decide +kernel)
  have r274 : RowsGood certificate layout 141135 141885 := rows_checked (by decide +kernel)
  have r275 : RowsGood certificate layout 141885 142635 := rows_checked (by decide +kernel)
  have r276 : RowsGood certificate layout 142635 143385 := rows_checked (by decide +kernel)
  have r277 : RowsGood certificate layout 143385 144135 := rows_checked (by decide +kernel)
  have r278 : RowsGood certificate layout 144135 144885 := rows_checked (by decide +kernel)
  have r279 : RowsGood certificate layout 144885 145635 := rows_checked (by decide +kernel)
  have r280 : RowsGood certificate layout 145635 146385 := rows_checked (by decide +kernel)
  have r281 : RowsGood certificate layout 146385 147135 := rows_checked (by decide +kernel)
  have r282 : RowsGood certificate layout 147135 147885 := rows_checked (by decide +kernel)
  have r283 : RowsGood certificate layout 147885 148635 := rows_checked (by decide +kernel)
  have r284 : RowsGood certificate layout 148635 149385 := rows_checked (by decide +kernel)
  have r285 : RowsGood certificate layout 149385 150135 := rows_checked (by decide +kernel)
  have r286 : RowsGood certificate layout 150135 150885 := rows_checked (by decide +kernel)
  have r287 : RowsGood certificate layout 150885 151635 := rows_checked (by decide +kernel)
  have r288 : RowsGood certificate layout 151635 152385 := rows_checked (by decide +kernel)
  have r289 : RowsGood certificate layout 152385 153135 := rows_checked (by decide +kernel)
  have r290 : RowsGood certificate layout 153135 153885 := rows_checked (by decide +kernel)
  have r291 : RowsGood certificate layout 153885 154635 := rows_checked (by decide +kernel)
  have r292 : RowsGood certificate layout 154635 155385 := rows_checked (by decide +kernel)
  have r293 : RowsGood certificate layout 155385 156135 := rows_checked (by decide +kernel)
  have r294 : RowsGood certificate layout 156135 156885 := rows_checked (by decide +kernel)
  have r295 : RowsGood certificate layout 156885 157635 := rows_checked (by decide +kernel)
  have r296 : RowsGood certificate layout 157635 158385 := rows_checked (by decide +kernel)
  have r297 : RowsGood certificate layout 158385 159135 := rows_checked (by decide +kernel)
  have r298 : RowsGood certificate layout 159135 159885 := rows_checked (by decide +kernel)
  have r299 : RowsGood certificate layout 159885 160635 := rows_checked (by decide +kernel)
  have r300 : RowsGood certificate layout 160635 161385 := rows_checked (by decide +kernel)
  have r301 : RowsGood certificate layout 161385 162135 := rows_checked (by decide +kernel)
  have r302 : RowsGood certificate layout 162135 162885 := rows_checked (by decide +kernel)
  have r303 : RowsGood certificate layout 162885 163635 := rows_checked (by decide +kernel)
  have r304 : RowsGood certificate layout 163635 164385 := rows_checked (by decide +kernel)
  have r305 : RowsGood certificate layout 164385 165135 := rows_checked (by decide +kernel)
  have r306 : RowsGood certificate layout 165135 165885 := rows_checked (by decide +kernel)
  have r307 : RowsGood certificate layout 165885 166635 := rows_checked (by decide +kernel)
  have r308 : RowsGood certificate layout 166635 167385 := rows_checked (by decide +kernel)
  have r309 : RowsGood certificate layout 167385 168135 := rows_checked (by decide +kernel)
  have r310 : RowsGood certificate layout 168135 168885 := rows_checked (by decide +kernel)
  have r311 : RowsGood certificate layout 168885 169635 := rows_checked (by decide +kernel)
  have r312 : RowsGood certificate layout 169635 170385 := rows_checked (by decide +kernel)
  have r313 : RowsGood certificate layout 170385 171135 := rows_checked (by decide +kernel)
  have r314 : RowsGood certificate layout 171135 171885 := rows_checked (by decide +kernel)
  have r315 : RowsGood certificate layout 171885 172338 := rows_checked (by decide +kernel)
  have r316 : RowsGood certificate layout 172338 172466 := rows_checked (by decide +kernel)
  have r317 : RowsGood certificate layout 172466 172594 := rows_checked (by decide +kernel)
  have r318 : RowsGood certificate layout 172594 172722 := rows_checked (by decide +kernel)
  have r319 : RowsGood certificate layout 172722 173472 := rows_checked (by decide +kernel)
  have r320 : RowsGood certificate layout 173472 174222 := rows_checked (by decide +kernel)
  have r321 : RowsGood certificate layout 174222 174972 := rows_checked (by decide +kernel)
  have r322 : RowsGood certificate layout 174972 175722 := rows_checked (by decide +kernel)
  have r323 : RowsGood certificate layout 175722 176472 := rows_checked (by decide +kernel)
  have r324 : RowsGood certificate layout 176472 177222 := rows_checked (by decide +kernel)
  have r325 : RowsGood certificate layout 177222 177972 := rows_checked (by decide +kernel)
  have r326 : RowsGood certificate layout 177972 178722 := rows_checked (by decide +kernel)
  have r327 : RowsGood certificate layout 178722 179472 := rows_checked (by decide +kernel)
  have r328 : RowsGood certificate layout 179472 180222 := rows_checked (by decide +kernel)
  exact (rows_join (rows_join (rows_join (rows_join (rows_join (rows_join r219 (rows_join r220 r221)) (rows_join r222 (rows_join r223 r224))) (rows_join (rows_join r225 (rows_join r226 r227)) (rows_join (rows_join r228 r229) (rows_join r230 r231)))) (rows_join (rows_join (rows_join r232 (rows_join r233 r234)) (rows_join (rows_join r235 r236) (rows_join r237 r238))) (rows_join (rows_join r239 (rows_join r240 r241)) (rows_join (rows_join r242 r243) (rows_join r244 r245))))) (rows_join (rows_join (rows_join (rows_join r246 (rows_join r247 r248)) (rows_join (rows_join r249 r250) (rows_join r251 r252))) (rows_join (rows_join r253 (rows_join r254 r255)) (rows_join (rows_join r256 r257) (rows_join r258 r259)))) (rows_join (rows_join (rows_join r260 (rows_join r261 r262)) (rows_join (rows_join r263 r264) (rows_join r265 r266))) (rows_join (rows_join r267 (rows_join r268 r269)) (rows_join (rows_join r270 r271) (rows_join r272 r273)))))) (rows_join (rows_join (rows_join (rows_join (rows_join r274 (rows_join r275 r276)) (rows_join r277 (rows_join r278 r279))) (rows_join (rows_join r280 (rows_join r281 r282)) (rows_join (rows_join r283 r284) (rows_join r285 r286)))) (rows_join (rows_join (rows_join r287 (rows_join r288 r289)) (rows_join (rows_join r290 r291) (rows_join r292 r293))) (rows_join (rows_join r294 (rows_join r295 r296)) (rows_join (rows_join r297 r298) (rows_join r299 r300))))) (rows_join (rows_join (rows_join (rows_join r301 (rows_join r302 r303)) (rows_join (rows_join r304 r305) (rows_join r306 r307))) (rows_join (rows_join r308 (rows_join r309 r310)) (rows_join (rows_join r311 r312) (rows_join r313 r314)))) (rows_join (rows_join (rows_join r315 (rows_join r316 r317)) (rows_join (rows_join r318 r319) (rows_join r320 r321))) (rows_join (rows_join r322 (rows_join r323 r324)) (rows_join (rows_join r325 r326) (rows_join r327 r328)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedGroup3 : RowsGood certificate layout 180222 262144 := by
  have r329 : RowsGood certificate layout 180222 180972 := rows_checked (by decide +kernel)
  have r330 : RowsGood certificate layout 180972 181722 := rows_checked (by decide +kernel)
  have r331 : RowsGood certificate layout 181722 182472 := rows_checked (by decide +kernel)
  have r332 : RowsGood certificate layout 182472 183222 := rows_checked (by decide +kernel)
  have r333 : RowsGood certificate layout 183222 183972 := rows_checked (by decide +kernel)
  have r334 : RowsGood certificate layout 183972 184722 := rows_checked (by decide +kernel)
  have r335 : RowsGood certificate layout 184722 185472 := rows_checked (by decide +kernel)
  have r336 : RowsGood certificate layout 185472 186222 := rows_checked (by decide +kernel)
  have r337 : RowsGood certificate layout 186222 186972 := rows_checked (by decide +kernel)
  have r338 : RowsGood certificate layout 186972 187722 := rows_checked (by decide +kernel)
  have r339 : RowsGood certificate layout 187722 188472 := rows_checked (by decide +kernel)
  have r340 : RowsGood certificate layout 188472 189222 := rows_checked (by decide +kernel)
  have r341 : RowsGood certificate layout 189222 189972 := rows_checked (by decide +kernel)
  have r342 : RowsGood certificate layout 189972 190722 := rows_checked (by decide +kernel)
  have r343 : RowsGood certificate layout 190722 191472 := rows_checked (by decide +kernel)
  have r344 : RowsGood certificate layout 191472 192222 := rows_checked (by decide +kernel)
  have r345 : RowsGood certificate layout 192222 192972 := rows_checked (by decide +kernel)
  have r346 : RowsGood certificate layout 192972 193722 := rows_checked (by decide +kernel)
  have r347 : RowsGood certificate layout 193722 194472 := rows_checked (by decide +kernel)
  have r348 : RowsGood certificate layout 194472 195222 := rows_checked (by decide +kernel)
  have r349 : RowsGood certificate layout 195222 195972 := rows_checked (by decide +kernel)
  have r350 : RowsGood certificate layout 195972 196722 := rows_checked (by decide +kernel)
  have r351 : RowsGood certificate layout 196722 197472 := rows_checked (by decide +kernel)
  have r352 : RowsGood certificate layout 197472 198222 := rows_checked (by decide +kernel)
  have r353 : RowsGood certificate layout 198222 198972 := rows_checked (by decide +kernel)
  have r354 : RowsGood certificate layout 198972 199722 := rows_checked (by decide +kernel)
  have r355 : RowsGood certificate layout 199722 200472 := rows_checked (by decide +kernel)
  have r356 : RowsGood certificate layout 200472 201222 := rows_checked (by decide +kernel)
  have r357 : RowsGood certificate layout 201222 201972 := rows_checked (by decide +kernel)
  have r358 : RowsGood certificate layout 201972 202722 := rows_checked (by decide +kernel)
  have r359 : RowsGood certificate layout 202722 203472 := rows_checked (by decide +kernel)
  have r360 : RowsGood certificate layout 203472 204222 := rows_checked (by decide +kernel)
  have r361 : RowsGood certificate layout 204222 204972 := rows_checked (by decide +kernel)
  have r362 : RowsGood certificate layout 204972 205722 := rows_checked (by decide +kernel)
  have r363 : RowsGood certificate layout 205722 206472 := rows_checked (by decide +kernel)
  have r364 : RowsGood certificate layout 206472 207222 := rows_checked (by decide +kernel)
  have r365 : RowsGood certificate layout 207222 207972 := rows_checked (by decide +kernel)
  have r366 : RowsGood certificate layout 207972 208722 := rows_checked (by decide +kernel)
  have r367 : RowsGood certificate layout 208722 209472 := rows_checked (by decide +kernel)
  have r368 : RowsGood certificate layout 209472 210222 := rows_checked (by decide +kernel)
  have r369 : RowsGood certificate layout 210222 210972 := rows_checked (by decide +kernel)
  have r370 : RowsGood certificate layout 210972 211722 := rows_checked (by decide +kernel)
  have r371 : RowsGood certificate layout 211722 212472 := rows_checked (by decide +kernel)
  have r372 : RowsGood certificate layout 212472 213222 := rows_checked (by decide +kernel)
  have r373 : RowsGood certificate layout 213222 213972 := rows_checked (by decide +kernel)
  have r374 : RowsGood certificate layout 213972 214722 := rows_checked (by decide +kernel)
  have r375 : RowsGood certificate layout 214722 215472 := rows_checked (by decide +kernel)
  have r376 : RowsGood certificate layout 215472 216222 := rows_checked (by decide +kernel)
  have r377 : RowsGood certificate layout 216222 216972 := rows_checked (by decide +kernel)
  have r378 : RowsGood certificate layout 216972 217722 := rows_checked (by decide +kernel)
  have r379 : RowsGood certificate layout 217722 218472 := rows_checked (by decide +kernel)
  have r380 : RowsGood certificate layout 218472 219222 := rows_checked (by decide +kernel)
  have r381 : RowsGood certificate layout 219222 219972 := rows_checked (by decide +kernel)
  have r382 : RowsGood certificate layout 219972 220722 := rows_checked (by decide +kernel)
  have r383 : RowsGood certificate layout 220722 221472 := rows_checked (by decide +kernel)
  have r384 : RowsGood certificate layout 221472 222222 := rows_checked (by decide +kernel)
  have r385 : RowsGood certificate layout 222222 222972 := rows_checked (by decide +kernel)
  have r386 : RowsGood certificate layout 222972 223722 := rows_checked (by decide +kernel)
  have r387 : RowsGood certificate layout 223722 224472 := rows_checked (by decide +kernel)
  have r388 : RowsGood certificate layout 224472 225222 := rows_checked (by decide +kernel)
  have r389 : RowsGood certificate layout 225222 225972 := rows_checked (by decide +kernel)
  have r390 : RowsGood certificate layout 225972 226722 := rows_checked (by decide +kernel)
  have r391 : RowsGood certificate layout 226722 227472 := rows_checked (by decide +kernel)
  have r392 : RowsGood certificate layout 227472 228222 := rows_checked (by decide +kernel)
  have r393 : RowsGood certificate layout 228222 228972 := rows_checked (by decide +kernel)
  have r394 : RowsGood certificate layout 228972 229722 := rows_checked (by decide +kernel)
  have r395 : RowsGood certificate layout 229722 230472 := rows_checked (by decide +kernel)
  have r396 : RowsGood certificate layout 230472 231222 := rows_checked (by decide +kernel)
  have r397 : RowsGood certificate layout 231222 231972 := rows_checked (by decide +kernel)
  have r398 : RowsGood certificate layout 231972 232722 := rows_checked (by decide +kernel)
  have r399 : RowsGood certificate layout 232722 233472 := rows_checked (by decide +kernel)
  have r400 : RowsGood certificate layout 233472 234222 := rows_checked (by decide +kernel)
  have r401 : RowsGood certificate layout 234222 234972 := rows_checked (by decide +kernel)
  have r402 : RowsGood certificate layout 234972 235722 := rows_checked (by decide +kernel)
  have r403 : RowsGood certificate layout 235722 236472 := rows_checked (by decide +kernel)
  have r404 : RowsGood certificate layout 236472 237222 := rows_checked (by decide +kernel)
  have r405 : RowsGood certificate layout 237222 237972 := rows_checked (by decide +kernel)
  have r406 : RowsGood certificate layout 237972 238722 := rows_checked (by decide +kernel)
  have r407 : RowsGood certificate layout 238722 239472 := rows_checked (by decide +kernel)
  have r408 : RowsGood certificate layout 239472 240222 := rows_checked (by decide +kernel)
  have r409 : RowsGood certificate layout 240222 240972 := rows_checked (by decide +kernel)
  have r410 : RowsGood certificate layout 240972 241722 := rows_checked (by decide +kernel)
  have r411 : RowsGood certificate layout 241722 242472 := rows_checked (by decide +kernel)
  have r412 : RowsGood certificate layout 242472 243222 := rows_checked (by decide +kernel)
  have r413 : RowsGood certificate layout 243222 243972 := rows_checked (by decide +kernel)
  have r414 : RowsGood certificate layout 243972 244722 := rows_checked (by decide +kernel)
  have r415 : RowsGood certificate layout 244722 245472 := rows_checked (by decide +kernel)
  have r416 : RowsGood certificate layout 245472 246222 := rows_checked (by decide +kernel)
  have r417 : RowsGood certificate layout 246222 246972 := rows_checked (by decide +kernel)
  have r418 : RowsGood certificate layout 246972 247722 := rows_checked (by decide +kernel)
  have r419 : RowsGood certificate layout 247722 248472 := rows_checked (by decide +kernel)
  have r420 : RowsGood certificate layout 248472 249222 := rows_checked (by decide +kernel)
  have r421 : RowsGood certificate layout 249222 249972 := rows_checked (by decide +kernel)
  have r422 : RowsGood certificate layout 249972 250722 := rows_checked (by decide +kernel)
  have r423 : RowsGood certificate layout 250722 251472 := rows_checked (by decide +kernel)
  have r424 : RowsGood certificate layout 251472 252222 := rows_checked (by decide +kernel)
  have r425 : RowsGood certificate layout 252222 252972 := rows_checked (by decide +kernel)
  have r426 : RowsGood certificate layout 252972 253722 := rows_checked (by decide +kernel)
  have r427 : RowsGood certificate layout 253722 254472 := rows_checked (by decide +kernel)
  have r428 : RowsGood certificate layout 254472 255222 := rows_checked (by decide +kernel)
  have r429 : RowsGood certificate layout 255222 255972 := rows_checked (by decide +kernel)
  have r430 : RowsGood certificate layout 255972 256722 := rows_checked (by decide +kernel)
  have r431 : RowsGood certificate layout 256722 257472 := rows_checked (by decide +kernel)
  have r432 : RowsGood certificate layout 257472 258222 := rows_checked (by decide +kernel)
  have r433 : RowsGood certificate layout 258222 258972 := rows_checked (by decide +kernel)
  have r434 : RowsGood certificate layout 258972 259722 := rows_checked (by decide +kernel)
  have r435 : RowsGood certificate layout 259722 260472 := rows_checked (by decide +kernel)
  have r436 : RowsGood certificate layout 260472 261222 := rows_checked (by decide +kernel)
  have r437 : RowsGood certificate layout 261222 261972 := rows_checked (by decide +kernel)
  have r438 : RowsGood certificate layout 261972 262144 := rows_checked (by decide +kernel)
  exact (rows_join (rows_join (rows_join (rows_join (rows_join (rows_join r329 (rows_join r330 r331)) (rows_join r332 (rows_join r333 r334))) (rows_join (rows_join r335 (rows_join r336 r337)) (rows_join (rows_join r338 r339) (rows_join r340 r341)))) (rows_join (rows_join (rows_join r342 (rows_join r343 r344)) (rows_join (rows_join r345 r346) (rows_join r347 r348))) (rows_join (rows_join r349 (rows_join r350 r351)) (rows_join (rows_join r352 r353) (rows_join r354 r355))))) (rows_join (rows_join (rows_join (rows_join r356 (rows_join r357 r358)) (rows_join (rows_join r359 r360) (rows_join r361 r362))) (rows_join (rows_join r363 (rows_join r364 r365)) (rows_join (rows_join r366 r367) (rows_join r368 r369)))) (rows_join (rows_join (rows_join r370 (rows_join r371 r372)) (rows_join (rows_join r373 r374) (rows_join r375 r376))) (rows_join (rows_join r377 (rows_join r378 r379)) (rows_join (rows_join r380 r381) (rows_join r382 r383)))))) (rows_join (rows_join (rows_join (rows_join (rows_join r384 (rows_join r385 r386)) (rows_join r387 (rows_join r388 r389))) (rows_join (rows_join r390 (rows_join r391 r392)) (rows_join (rows_join r393 r394) (rows_join r395 r396)))) (rows_join (rows_join (rows_join r397 (rows_join r398 r399)) (rows_join (rows_join r400 r401) (rows_join r402 r403))) (rows_join (rows_join r404 (rows_join r405 r406)) (rows_join (rows_join r407 r408) (rows_join r409 r410))))) (rows_join (rows_join (rows_join (rows_join r411 (rows_join r412 r413)) (rows_join (rows_join r414 r415) (rows_join r416 r417))) (rows_join (rows_join r418 (rows_join r419 r420)) (rows_join (rows_join r421 r422) (rows_join r423 r424)))) (rows_join (rows_join (rows_join r425 (rows_join r426 r427)) (rows_join (rows_join r428 r429) (rows_join r430 r431))) (rows_join (rows_join r432 (rows_join r433 r434)) (rows_join (rows_join r435 r436) (rows_join r437 r438)))))))

private theorem allChecked : RowsGood certificate layout 0 (64^3) :=
  (rows_join (rows_join checkedGroup0 checkedGroup1) (rows_join checkedGroup2 checkedGroup3))

theorem counterexample : ¬ (type_of% @OMA.S_mo_379390.main) := by
  intro claim
  let p := packing frame bricks validPacking
  have g := admissible_packing claim frame.rect p
  have covers := packing_covers frame bricks validPacking
  rw [projected] at covers
  apply obstruction_sound (rows_sound allChecked) covers g
  rw [Brick.project]
  decide +kernel

end
end RectangularObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379390.main) :=
  RectangularObstruction.counterexample
