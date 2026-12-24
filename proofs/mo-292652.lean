import OMAStatements.S_mo_292652

/-!
A countably infinite semi-minimal Boolean group. Credit: @damred.
Source: Taras Banakh, MathOverflow 292652 (conjecture).

Use finite binary strings padded with zeros, written multiplicatively.
Color them so that if an element first appears at level j+1, the coloring
on some translate of level j is unchanged while on its mate under this
element we see any prescribed shift of the level-j coloring. Put the
orbit topology of the coloring on the group.

Here is the finite test forcing minimality. In the target Hausdorff group
separate the identity and the first bit; let m be sufficiently large for
both neighborhoods to contain the corresponding m-block cylinders. Then
separate the identity from every nonidentity element of level m, taking n
large enough for all these new tests. Each element x has a representative
p in level n which agrees with its colored n-block. If f(x) is sufficiently
near the identity and p is in level m then p must be the identity. Otherwise
p first appears at level j+1 with m ≤ j < n, and some translation z in
level n sees the identity m-block at z and the first-bit m-block at xz.
That is impossible for f(x) sufficiently near the identity, since only
finitely many right translations by f(z) have to be controlled. No joint
continuity assumption is needed.
-/

open Set Filter OMA.S_mo_292652
noncomputable section
namespace MinShift

/- Finite windows of the ambient Boolean group. -/
section

abbrev Bit := Multiplicative (ZMod 2)
abbrev W := ℕ → Bit
abbrev Cell := W × Bit

def tick : Bit := Multiplicative.ofAdd 1

lemma tick_ne : tick ≠ 1 := by decide
lemma sqBit (b : Bit) : b * b = 1 := by
  revert b
  decide

lemma sq (u : W) : u * u = 1 := by
  funext i
  exact sqBit (u i)

lemma sqCell (a : Cell) : a * a = 1 := by
  exact Prod.ext (sq a.1) (sqBit a.2)

lemma cancel (u v : W) : u * (u * v) = v := by rw [← mul_assoc, sq, one_mul]

def H (k : ℕ) : Set W := {u | ∀ i, k ≤ i → u i = 1}

lemma idH (k : ℕ) : 1 ∈ H k := fun _ _ => rfl

lemma mulH {k : ℕ} {u v : W} (hu : u ∈ H k) (hv : v ∈ H k) : u * v ∈ H k := by
  intro i hi
  rw [Pi.mul_apply, hu i hi, hv i hi, one_mul]

lemma subH {k l : ℕ} (h : k ≤ l) : H k ⊆ H l :=
  fun _ hu i hi => hu i (h.trans hi)

lemma finiteH (k : ℕ) : (H k).Finite := by
  let f : H k → (Fin k → Bit) := fun x j => x.val j
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext j
    by_cases hj : j < k
    · exact congrFun he ⟨j,hj⟩
    · rw [x.property j (le_of_not_gt hj), y.property j (le_of_not_gt hj)]
  exact Finite.of_injective f hf

def partAt (k d : ℕ) (u : W) : W := fun i => if i < k then u (d+i) else 1

lemma partH (k d : ℕ) (u : W) : partAt k d u ∈ H k := by
  intro i h
  exact if_neg (not_lt.mpr h)

lemma partId {k : ℕ} {u : W} (hu : u ∈ H k) : partAt k 0 u = u := by
  funext i
  simp only [partAt, zero_add]
  split
  · rfl
  · exact (hu i (by omega)).symm

lemma partMul (k d : ℕ) (u v : W) :
    partAt k d (u*v) = partAt k d u * partAt k d v := by
  funext i
  simp only [partAt, Pi.mul_apply]
  split
  · rfl
  · exact (one_mul _).symm

def cell (k d : ℕ) (u : W) : Cell := (partAt k d u, u (d+k))

lemma cellMul (k d : ℕ) (u v : W) :
    cell k d (u*v) = cell k d u * cell k d v :=
  Prod.ext (partMul k d u v) rfl

lemma cellId {k d : ℕ} {u : W} (hu : u ∈ H k) (hd : k ≤ d) :
    cell k d u = 1 := by
  apply Prod.ext
  · funext i
    change (if i < k then u (d+i) else 1) = 1
    rw [hu (d+i) (by omega), ite_self]
  · exact hu (d+k) (by omega)

lemma cellCoord {k d i : ℕ} {u : W} (hu : cell k d u = 1) (hi : i ≤ k) :
    u (d+i) = 1 := by
  rcases hi.eq_or_lt with rfl | hl
  · exact congrArg Prod.snd hu
  · have h : partAt k d u i = 1 := congrFun (congrArg Prod.fst hu) i
    exact (if_pos hl).symm.trans h

def left (k : ℕ) (x : W) : Cell := cell k k x
def right (k : ℕ) (x : W) : Cell := cell k (2*k+1) x

lemma outer {k : ℕ} {x : W} (hx : x ∈ H (3*k+2)) (hn : x ∉ H k) :
    left k x ≠ 1 ∨ right k x ≠ 1 := by
  by_contra! h
  apply hn
  intro i hi
  by_cases hu : i ≤ 2*k
  · have hl := cellCoord (i := i-k) (d := k) (k := k) (u := x) h.1 (by omega)
    rwa [Nat.add_sub_of_le hi] at hl
  by_cases hw : i ≤ 3*k+1
  · have hr := cellCoord (i := i-(2*k+1)) (d := 2*k+1) (k := k) (u := x) h.2 (by omega)
    rwa [Nat.add_sub_of_le (by omega : 2*k+1 ≤ i)] at hr
  exact hx i (by omega)

end

/- Assemble a larger window and choose offsets with a prescribed difference. -/
section

def pack (k : ℕ) (u : W) (l r : Cell) : W := fun i =>
  if i < k then u i
  else if i < 2*k then l.1 (i-k)
  else if i = 2*k then l.2
  else if i ≤ 3*k then r.1 (i-(2*k+1))
  else if i = 3*k+1 then r.2 else 1

lemma packH (k : ℕ) (u : W) (l r : Cell) : pack k u l r ∈ H (3*k+2) := by
  intro i hi
  unfold pack
  split_ifs <;> first | rfl | omega

lemma packPart {k : ℕ} {u : W} (hu : u ∈ H k) (l r : Cell) :
    partAt k 0 (pack k u l r) = u := by
  funext i
  simp only [partAt, zero_add]
  by_cases h : i < k
  · rw [if_pos h, pack, if_pos h]
  · rw [if_neg h, hu i (le_of_not_gt h)]

lemma packLeft {k : ℕ} (u : W) {l : Cell} (hl : l.1 ∈ H k) (r : Cell) :
    left k (pack k u l r) = l := by
  apply Prod.ext
  · funext i
    change partAt k k (pack k u l r) i = l.1 i
    by_cases h : i < k
    · rw [partAt, if_pos h, pack, if_neg (by omega : ¬ k+i < k),
        if_pos (by omega : k+i < 2*k), Nat.add_sub_cancel_left]
    · rw [partAt, if_neg h, hl i (le_of_not_gt h)]
  · change pack k u l r (k+k) = l.2
    unfold pack
    split_ifs <;> first | rfl | omega

lemma packRight {k : ℕ} (u : W) (l : Cell) {r : Cell} (hr : r.1 ∈ H k) :
    right k (pack k u l r) = r := by
  apply Prod.ext
  · funext i
    change partAt k (2*k+1) (pack k u l r) i = r.1 i
    by_cases h : i < k
    · rw [partAt, if_pos h, pack, if_neg (by omega : ¬ 2*k+1+i < k),
        if_neg (by omega : ¬ 2*k+1+i < 2*k), if_neg (by omega : 2*k+1+i ≠ 2*k),
        if_pos (by omega : 2*k+1+i ≤ 3*k), Nat.add_sub_cancel_left]
    · rw [partAt, if_neg h, hr i (le_of_not_gt h)]
  · change pack k u l r (2*k+1+k) = r.2
    unfold pack
    split_ifs <;> first | rfl | omega

def offset (l r : Cell) : W := by
  classical
  exact if l = 1 ∨ r = 1 then 1 else l.1 * r.1

lemma offsetId {l r : Cell} (h : l = 1 ∨ r = 1) : offset l r = 1 := by
  classical
  exact if_pos h

lemma offsetBoth {l r : Cell} (hl : l ≠ 1) (hr : r ≠ 1) :
    offset l r = l.1 * r.1 := by
  classical
  exact if_neg (not_or.mpr ⟨hl,hr⟩)

lemma offsetH {k : ℕ} {l r : Cell} (hl : l.1 ∈ H k) (hr : r.1 ∈ H k) :
    offset l r ∈ H k := by
  by_cases h : l = 1 ∨ r = 1
  · rw [offsetId h]
    exact idH _
  · rw [offsetBoth (not_or.mp h).1 (not_or.mp h).2]
    exact mulH hl hr

lemma offsetPair {k : ℕ} {l r : Cell} (hl : l.1 ∈ H k) (hr : r.1 ∈ H k)
    (h : l ≠ 1 ∨ r ≠ 1) {w : W} (hw : w ∈ H k) :
    ∃ a b : Cell, a.1 ∈ H k ∧ b.1 ∈ H k ∧ offset a b = w ∧
      offset (l*a) (r*b) = 1 := by
  rcases h with hn | hn
  · let b : Cell := (l.1*w, tick)
    have hb : b ≠ 1 := fun e => tick_ne (congrArg Prod.snd e)
    refine ⟨l,b,hl,mulH hl hw,?_,offsetId (.inl (sqCell l))⟩
    rw [offsetBoth hn hb]
    exact cancel _ _
  · let a : Cell := (r.1*w, tick)
    have ha : a ≠ 1 := fun e => tick_ne (congrArg Prod.snd e)
    refine ⟨a,r,mulH hr hw,hr,?_,offsetId (.inr (sqCell r))⟩
    rw [offsetBoth ha hn, mul_comm]
    exact cancel _ _

end

/- Each new displacement pairs two copies of the old pattern with arbitrary relative shift. -/
section

def foldBit (k : ℕ) (u : W) : W := partAt k 0 u * offset (left k u) (right k u)

lemma foldH (k : ℕ) (u : W) : foldBit k u ∈ H k :=
  mulH (partH _ _ _) (offsetH (partH k k u) (partH k (2*k+1) u))

lemma foldId {k : ℕ} {u : W} (hu : u ∈ H k) : foldBit k u = u := by
  have h : left k u = 1 := cellId hu le_rfl
  rw [foldBit, partId hu, offsetId (.inl h), mul_one]

lemma foldMul {k : ℕ} (x : W) {u : W} (hu : u ∈ H k) :
    foldBit k (x*u) = foldBit k x * u := by
  have hl : left k (x*u) = left k x := by
    rw [left, cellMul, cellId hu le_rfl, mul_one]
    rfl
  have hr : right k (x*u) = right k x := by
    rw [right, cellMul, cellId hu (by omega : k ≤ 2*k+1), mul_one]
    rfl
  rw [foldBit, hl, hr, partMul, partId hu, foldBit, mul_right_comm]

lemma twoCopies {k : ℕ} {x g : W} (hx : x ∈ H (3*k+2)) (hn : x ∉ H k) (hg : g ∈ H k) :
    ∃ h ∈ H (3*k+2), foldBit k h = 1 ∧ foldBit k (x*h) = g := by
  let w := partAt k 0 x * g
  have hw : w ∈ H k := mulH (partH _ _ _) hg
  obtain ⟨a,b,ha,hb,habs,hs⟩ :=
    offsetPair (l := left k x) (r := right k x) (partH k k x) (partH k (2*k+1) x) (outer hx hn) hw
  let z := pack k w a b
  have h0 : partAt k 0 z = w := packPart hw _ _
  have hl : left k z = a := packLeft _ ha _
  have hr : right k z = b := packRight _ _ hb
  have hl' : left k (x*z) = left k x * a := (cellMul k k x z).trans (congrArg (left k x * ·) hl)
  have hr' : right k (x*z) = right k x * b := (cellMul k (2*k+1) x z).trans (congrArg (right k x * ·) hr)
  refine ⟨z, packH _ _ _ _, ?_, ?_⟩
  · rw [foldBit, h0, hl, hr, habs, sq]
  · rw [foldBit, partMul, h0, hl', hr', hs, mul_one]
    exact cancel _ _

def width : ℕ → ℕ
  | 0 => 1
  | n+1 => 3 * width n + 2

def tier (n : ℕ) : Set W := H (width n)

lemma tierMono : Monotone tier := by
  apply monotone_nat_of_le_succ
  intro i
  exact subH (by change width i ≤ 3 * width i + 2; omega : width i ≤ width (i+1))

lemma levelOf {n m : ℕ} (h : m ≤ n) {x : W} (hx : x ∈ tier n) (hy : x ∉ tier m) :
    ∃ j, m ≤ j ∧ j < n ∧ x ∈ tier (j+1) ∧ x ∉ tier j := by
  induction n with
  | zero => exact (hy (tierMono (by omega : 0 ≤ m) hx)).elim
  | succ n ih =>
    by_cases hz : x ∈ tier n
    · obtain ⟨j,hj,hj',ha,hb⟩ := ih (by
        by_contra! h'
        exact hy (tierMono h'.le hz)) hz
      exact ⟨j,hj,by omega,ha,hb⟩
    · exact ⟨n,by
        by_contra! h'
        exact hy (tierMono h' hx),by omega,hx,hz⟩

end

/- Extend the coloring indefinitely, keeping every finite-level window represented. -/
section

def finiteColor : ℕ → W → Bit
  | 0, x => x 0
  | n+1, x => finiteColor n (foldBit (width n) x)

lemma extendColor {m n : ℕ} (hmn : m ≤ n) {x : W} (hx : x ∈ tier m) :
    finiteColor n x = finiteColor m x := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [finiteColor, foldId (tierMono hl hx), ih]

def color (x : W) : Bit := by
  classical
  exact if h : ∃ n, x ∈ tier n then finiteColor h.choose x else 1

lemma readColor {n : ℕ} {x : W} (hx : x ∈ tier n) : color x = finiteColor n x := by
  classical
  have he : ∃ k, x ∈ tier k := ⟨n,hx⟩
  rw [color, dif_pos he]
  rcases le_total n he.choose with h | h
  · exact extendColor h hx
  · exact (extendColor h he.choose_spec).symm

lemma colorStep {n : ℕ} {x u : W} (hx : x ∈ tier (n+1)) (hu : u ∈ tier n) :
    color (x*u) = color (foldBit (width n) x * u) := by
  have ht : x*u ∈ tier (n+1) := mulH hx (tierMono (Nat.le_succ n) hu)
  have hz : foldBit (width n) x * u ∈ tier n := mulH (foldH _ _) hu
  rw [readColor ht, finiteColor, foldMul x hu, readColor hz]

def Near (n : ℕ) (x y : W) : Prop := ∀ u ∈ tier n, color (x*u) = color (y*u)

lemma Near.shrink {m n : ℕ} (h : m ≤ n) {x y : W} (e : Near n x y) :
    Near m x y := fun u hu => e u (tierMono h hu)

lemma Near.trans {n : ℕ} {x y z : W} (e : Near n x y) (f : Near n y z) :
    Near n x z := fun u hu => (e u hu).trans (f u hu)

lemma Near.shift {n : ℕ} {x y v : W} (e : Near n x y) (hv : v ∈ tier n) :
    Near n (x*v) (y*v) := by
  intro u hu
  rw [mul_assoc, mul_assoc]
  exact e (v*u) (mulH hv hu)

lemma representAt {n m : ℕ} (h : n ≤ m) {x : W} (hx : x ∈ tier m) :
    ∃ p ∈ tier n, Near n x p := by
  induction m, h using Nat.le_induction generalizing x with
  | base => exact ⟨x,hx,fun _ _ => rfl⟩
  | succ l hl ih =>
    have hq : foldBit (width l) x ∈ tier l := foldH _ _
    obtain ⟨p,hp,e⟩ := ih hq
    refine ⟨p,hp,fun u hu => ?_⟩
    exact (colorStep hx (tierMono hl hu)).trans (e u hu)

lemma mate {n m : ℕ} (h : m ≤ n) {x g : W} (hx : x ∈ tier n)
    (hy : x ∉ tier m) (hg : g ∈ tier m) :
    ∃ z ∈ tier n, Near m z 1 ∧ Near m (x*z) g := by
  obtain ⟨j,hj,hj',ha,hb⟩ := levelOf h hx hy
  obtain ⟨z,hz,h0,h1⟩ := twoCopies (k := width j) ha hb (tierMono hj hg)
  have hz' : z ∈ tier (j+1) := hz
  have hxz : x*z ∈ tier (j+1) := mulH ha hz'
  refine ⟨z,tierMono hj' hz',fun u hu => ?_,fun u hu => ?_⟩
  · rw [colorStep hz' (tierMono hj hu),h0]
  · rw [colorStep hxz (tierMono hj hu),h1]

def flag : W := fun i => if i = 0 then tick else 1

lemma flagTier : flag ∈ tier 0 := by
  intro i hi
  change 1 ≤ i at hi
  exact if_neg (by omega)

lemma flagNe : flag ≠ 1 := by
  intro h
  exact tick_ne (congrFun h 0)

lemma tierZero {x : W} (hx : x ∈ tier 0) (hn : x ≠ 1) : color x ≠ color 1 := by
  rw [readColor hx, readColor (show (1 : W) ∈ tier 0 from idH _)]
  intro h
  apply hn
  funext i
  cases i with
  | zero => exact h
  | succ j => exact hx _ (Nat.succ_pos j)

lemma witness {n : ℕ} {x : W} (hx : x ∈ tier n) (hn : x ≠ 1) :
    ∃ z ∈ tier n, color z ≠ color (x*z) := by
  by_cases hb : x ∈ tier 0
  · refine ⟨1,idH _,?_⟩
    rw [mul_one]
    exact (tierZero hb hn).symm
  obtain ⟨z,hz,h0,h1⟩ := mate (Nat.zero_le n) hx hb flagTier
  have hz0 := h0 1 (idH _)
  have hz1 := h1 1 (idH _)
  simp only [mul_one] at hz0 hz1
  exact ⟨z,hz,by rw [hz0,hz1]; exact (tierZero flagTier flagNe).symm⟩

end

/- The orbit of the coloring with the topology of finite observations. -/
section

def small : Subgroup W where
  carrier := {x | ∃ n, x ∈ tier n}
  one_mem' := ⟨0,idH _⟩
  mul_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    exact ⟨max n m, mulH (tierMono (le_max_left _ _) hx) (tierMono (le_max_right _ _) hy)⟩
  inv_mem' := by
    rintro x ⟨n,hx⟩
    refine ⟨n, fun i hi => ?_⟩
    rw [Pi.inv_apply, hx i hi, inv_one]

abbrev G := ↥small

lemma booleanG (x : G) : x * x = 1 := Subtype.ext (sq x.1)

lemma countG : Countable G := by
  have he : (small : Set W) = ⋃ n, tier n := by
    ext x
    exact Set.mem_iUnion.symm
  have hs : (small : Set W).Countable := by
    rw [he]
    exact Set.countable_iUnion fun n => (finiteH (width n)).countable
  exact hs.to_subtype

lemma widthGt (n : ℕ) : n < width n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [width]; omega

def singleBit (n : ℕ) : G :=
  ⟨fun i => if i = n then tick else 1, n, fun _ hi => if_neg (ne_of_gt ((widthGt n).trans_le hi))⟩

lemma infiniteG : Infinite G := by
  apply Infinite.of_injective singleBit
  intro i j h
  by_contra hn
  have e := congrFun (congrArg Subtype.val h) i
  apply tick_ne
  change (if i = i then tick else 1) = (if i = j then tick else 1) at e
  rwa [if_pos rfl, if_neg hn] at e

def layer (n : ℕ) : Set G := {x | x.1 ∈ tier n}

lemma finiteLayer (n : ℕ) : (layer n).Finite := by
  exact (finiteH (width n)).preimage (show Set.InjOn (fun x : G => x.1) (layer n) from
    Subtype.val_injective.injOn)

lemma inLayer (x : G) : ∃ n, x.1 ∈ tier n := x.2

lemma represent (x : G) (n : ℕ) : ∃ p ∈ layer n, Near n x.1 p.1 := by
  obtain ⟨j,hj⟩ := inLayer x
  obtain ⟨p,hp,e⟩ := representAt (le_max_left n j) (tierMono (le_max_right n j) hj)
  exact ⟨⟨p,n,hp⟩,hp,e⟩

lemma distinguish {x y : G} (hne : x ≠ y) :
    ∃ v : G, color (x.1*v.1) ≠ color (y.1*v.1) := by
  have hh : y.1*x.1 ≠ 1 := by
    intro he
    apply hne
    apply Subtype.ext
    have hz := congrArg (y.1 * ·) he
    rwa [cancel, mul_one] at hz
  obtain ⟨n,hn⟩ := inLayer (y*x)
  obtain ⟨z,hz,h⟩ := witness (x := y.1*x.1) hn hh
  let z' : G := ⟨z,n,hz⟩
  refine ⟨x*z', ?_⟩
  change color (x.1 * (x.1*z)) ≠ color (y.1 * (x.1*z))
  rw [cancel, ← mul_assoc]
  exact h

abbrev topo : TopologicalSpace G where
  IsOpen U := ∀ x ∈ U, ∃ n, ∀ y : G, Near n y.1 x.1 → y ∈ U
  isOpen_univ := fun _ _ => ⟨0,fun _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨m,hm⟩ := hU x hx.1
    obtain ⟨n,hn⟩ := hV x hx.2
    exact ⟨max m n,fun y e => ⟨hm y (e.shrink (le_max_left _ _)),
      hn y (e.shrink (le_max_right _ _))⟩⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U,hU,hxU⟩ := Set.mem_sUnion.mp hx
    obtain ⟨n,hn⟩ := hS U hU x hxU
    exact ⟨n,fun y e => Set.mem_sUnion.mpr ⟨U,hU,hn y e⟩⟩

lemma colorOpen (v : G) (b : Bit) : @IsOpen G topo {x : G | color (x.1*v.1) = b} := by
  intro x hx
  obtain ⟨n,hv⟩ := inLayer v
  exact ⟨n,fun _ e => (e _ hv).trans hx⟩

lemma topoT2 : @T2Space G topo := by
  let : TopologicalSpace G := topo
  refine ⟨?_⟩
  intro x y hxy
  obtain ⟨v,hv⟩ := distinguish hxy
  refine ⟨_,_,colorOpen v (color (x.1*v.1)),colorOpen v (color (y.1*v.1)),rfl,rfl,?_⟩
  exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
    hv ((show color (_ * v.1) = _ from h₁).symm.trans h₂)

lemma moveRight (v : G) : @Continuous G G topo topo (fun x : G => x*v) := by
  let : TopologicalSpace G := topo
  apply continuous_def.mpr
  intro U hU x hx
  obtain ⟨n,hn⟩ := hU (x*v) hx
  obtain ⟨m,hm⟩ := inLayer v
  refine ⟨max n m,fun y e => hn (y*v) ?_⟩
  exact (e.shift (tierMono (le_max_right n m) hm)).shrink (le_max_left n m)

lemma semiTopo : @IsSemitopologicalGroup G _ topo := by
  refine ⟨topoT2, fun v => ⟨?_,moveRight v⟩⟩
  rw [show (fun x : G => v*x) = fun x => x*v from funext (mul_comm v)]
  exact moveRight v

end

/- Finitely many separation and translation tests recover each cylinder. -/
section

open scoped Topology

variable {Y : Type} [Group Y] [TopologicalSpace Y]

lemma separateAt (hY : IsSemitopologicalGroup Y) (f : G →* Y) (hf : Function.Injective f)
    (hc : @Continuous G Y topo _ f) {g : G} (hg : g ≠ 1) :
    ∃ k, ∀ z : G, Near k z.1 1 →
      ∀ᶠ y in 𝓝 (1 : Y), ∀ x : G, f x = y → ¬ Near k (x.1*z.1) g.1 := by
  let : T2Space Y := hY.1
  let : TopologicalSpace G := topo
  obtain ⟨U,V,hU,hV,h₁,h₂,hd⟩ := t2_separation (hf.ne hg.symm)
  obtain ⟨m,hm⟩ := (hU.preimage hc) 1 h₁
  obtain ⟨n,hn⟩ := (hV.preimage hc) g h₂
  refine ⟨max m n,fun z hz => ?_⟩
  have hzu : f z ∈ U := hm z (hz.shrink (le_max_left m n))
  have ev : ∀ᶠ y in 𝓝 (1 : Y), y * f z ∈ U :=
    ((hY.2 (f z)).2.tendsto 1).eventually (hU.eventually_mem (by simpa using hzu))
  filter_upwards [ev] with y hy x hxy e
  have hxz : f (x*z) ∈ V := hn (x*z) (e.shrink (le_max_right m n))
  rw [map_mul,hxy] at hxz
  exact Set.disjoint_left.mp hd hy hxz

lemma smallTests (hY : IsSemitopologicalGroup Y) (f : G →* Y) (hf : Function.Injective f)
    (hc : @Continuous G Y topo _ f) (m : ℕ) :
    ∃ n ≥ m, ∀ᶠ y in 𝓝 (1 : Y), ∀ p ∈ layer m,
      ∀ x : G, f x = y → Near n x.1 p.1 → p = 1 := by
  have hall : ∀ᶠ n in atTop, ∀ p ∈ layer m, ∀ᶠ y in 𝓝 (1 : Y),
      ∀ x : G, f x = y → Near n x.1 p.1 → p = 1 := by
    refine (eventually_all_finite (finiteLayer m)).2 (fun p _ => ?_)
    by_cases hp : p = 1
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ _ => hp
    obtain ⟨k,hk⟩ := separateAt hY f hf hc hp
    filter_upwards [eventually_ge_atTop k] with n hn
    filter_upwards [hk 1 (fun _ _ => rfl)] with y hy x hx e
    apply (hy x hx ?_).elim
    rw [show (1 : G).1 = (1 : W) from rfl, mul_one]
    exact e.shrink hn
  obtain ⟨n,hn,e⟩ := ((eventually_ge_atTop m).and hall).exists
  exact ⟨n,hn,(eventually_all_finite (finiteLayer m)).2 e⟩

def marker : G := ⟨flag,0,flagTier⟩

lemma markerNe : marker ≠ 1 := fun e => flagNe (congrArg Subtype.val e)

lemma markedTest (hY : IsSemitopologicalGroup Y) (f : G →* Y) (hf : Function.Injective f)
    (hc : @Continuous G Y topo _ f) (r : ℕ) :
    ∀ᶠ y in 𝓝 (1 : Y), ∀ x : G, f x = y → Near r x.1 1 := by
  obtain ⟨k,hk⟩ := separateAt hY f hf hc markerNe
  let m := max r k
  obtain ⟨n,hm,hn⟩ := smallTests hY f hf hc m
  have hkn : k ≤ n := (le_max_right r k).trans hm
  have hall : ∀ᶠ y in 𝓝 (1 : Y), ∀ z ∈ layer n, Near k z.1 1 →
      ∀ x : G, f x = y → ¬ Near k (x.1*z.1) flag := by
    refine (eventually_all_finite (finiteLayer n)).2 (fun z _ => ?_)
    by_cases hz : Near k z.1 1
    · filter_upwards [hk z hz] with y hy _
      exact hy
    · exact Eventually.of_forall fun _ h => (hz h).elim
  filter_upwards [hn,hall] with y hsmall hlarge x hx
  obtain ⟨p,hp,e⟩ := represent x n
  by_cases hs : p ∈ layer m
  · have he := hsmall p hs x hx e
    subst p
    exact e.shrink ((le_max_left r k).trans hm)
  · obtain ⟨z,hz,h0,h1⟩ := mate hm (x := p.1) hp hs (tierMono (Nat.zero_le m) flagTier)
    let z' : G := ⟨z,n,hz⟩
    have hkm : k ≤ m := le_max_right _ _
    apply (hlarge z' hz (h0.shrink hkm) x hx ?_).elim
    exact ((e.shift hz).shrink hkn).trans (h1.shrink hkm)

end

/- A continuous bijective homomorphism has to be open. -/
section

open scoped Topology

lemma minimalTopo : @IsSemiMinimal G _ topo := by
  let : TopologicalSpace G := topo
  intro Y _ _ hY f hf hc U hU
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hn⟩ := hU x hx
  obtain ⟨j,hj⟩ := inLayer x
  let m := max n j
  have he : ∀ᶠ y in 𝓝 (f x * (f x)⁻¹), ∀ z : G, f z = y → Near m z.1 1 := by
    rw [mul_inv_cancel]
    exact markedTest hY f hf.1 hc m
  have ht := ((hY.2 (f x)⁻¹).2.tendsto (f x)).eventually he
  change ∀ᶠ y in 𝓝 (f x), y ∈ f '' U
  filter_upwards [ht] with y hy
  obtain ⟨z,hz⟩ := hf.2 (y * (f x)⁻¹)
  have hc' := (hy z hz).shift (tierMono (le_max_right n j) hj)
  rw [one_mul] at hc'
  refine ⟨z*x, hn _ (hc'.shrink (le_max_left n j)), ?_⟩
  rw [map_mul,hz,inv_mul_cancel_right]

end

end MinShift
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292652.main) := by
  intro h
  exact @h MinShift.G _ MinShift.topo MinShift.countG MinShift.infiniteG
    MinShift.booleanG MinShift.semiTopo MinShift.minimalTopo
