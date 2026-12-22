import OMAStatements.S_mo_265373

namespace OMA.S_mo_265373

universe u v

namespace WalkCounts

variable {σ : Type u}

abbrev Step (σ : Type u) := σ → List (σ × Bool)
abbrev Path (σ : Type u) := List (σ × Bool)

/-- Every legal walk of exactly `n` edges, written in traversal order. -/
def enumerate (step : Step σ) : Nat → σ → List (Path σ)
  | 0, _ => [[]]
  | n + 1, s => (step s).flatMap fun e => (enumerate step n e.1).map (e :: ·)

/-- Each edge in a path must be offered by the state the path has reached. -/
def Legal (step : Step σ) : σ → Path σ → Prop
  | _, [] => True
  | s, e :: tail => e ∈ step s ∧ Legal step e.1 tail

theorem mem_enumerate_iff (step : Step σ) (n : Nat) (s : σ) (p : Path σ) :
    p ∈ enumerate step n s ↔ p.length = n ∧ Legal step s p := by
  induction n generalizing s p with
  | zero => cases p <;> simp [enumerate, Legal]
  | succ n ih =>
    cases p with
    | nil => simp [enumerate]
    | cons e p =>
      simp only [enumerate, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, Legal]
      constructor
      · rintro ⟨_, he, _, hp, rfl, rfl⟩
        exact ⟨((ih _ _).mp hp).1, he, ((ih _ _).mp hp).2⟩
      · rintro ⟨hlen, he, hp⟩
        exact ⟨e, he, p, (ih _ _).mpr ⟨hlen, hp⟩, rfl, rfl⟩

def descents (p : Path σ) : Nat := p.countP Prod.snd

/-- Coefficientwise addition with implicit trailing zeros. -/
def add : List Nat → List Nat → List Nat
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: add as bs

private theorem add_nil (a : List Nat) : add a [] = a := by cases a <;> rfl

private theorem add_assoc (a b c : List Nat) : add (add a b) c = add a (add b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons a as ih => cases b <;> cases c <;> simp [add, Nat.add_assoc, ih, add_nil]

/-- Polynomial consisting of one monomial of degree `n`. -/
def single : Nat → List Nat
  | 0 => [1]
  | n + 1 => 0 :: single n

/-- Each individual path contributes one to precisely its own descent degree. -/
def histogram : List (Path σ) → List Nat
  | [] => []
  | p :: ps => add (single (descents p)) (histogram ps)

/-- Out-of-range coefficients are zero. -/
def coefficient (counts : List Nat) (k : Nat) : Nat := counts[k]?.getD 0

private theorem coefficient_add (a b : List Nat) (k : Nat) :
    coefficient (add a b) k = coefficient a k + coefficient b k := by
  induction a generalizing b k with
  | nil => simp [add, coefficient]
  | cons a as ih =>
    cases b <;> cases k <;> simp [coefficient, add] at *
    apply ih

private theorem coefficient_single (d k : Nat) :
    coefficient (single d) k = if d = k then 1 else 0 := by
  induction d generalizing k with
  | zero => cases k <;> simp [single, coefficient]
  | succ d ih =>
    cases k <;> simp [single, coefficient] at *
    apply ih

theorem coefficient_histogram (ps : List (Path σ)) (k : Nat) :
    coefficient (histogram ps) k = ps.countP (fun p => descents p == k) := by
  induction ps with
  | nil => simp [histogram, coefficient]
  | cons p ps ih => simp [histogram, coefficient_add, coefficient_single, ih,
                          List.countP_cons, Nat.add_comm]

theorem histogram_append (a b : List (Path σ)) :
    histogram (a ++ b) = add (histogram a) (histogram b) := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [histogram, ih, add_assoc]

/-- Shift a nonzero distribution by one if the new edge creates a descent. -/
def mark : Bool → List Nat → List Nat
  | false, a => a
  | true, [] => []
  | true, a :: as => 0 :: a :: as

private theorem mark_add (b : Bool) (p q : List Nat) :
    mark b (add p q) = add (mark b p) (mark b q) := by
  cases b <;> cases p <;> cases q <;> rfl

private theorem mark_single (e : σ × Bool) (p : Path σ) :
    single (descents (e :: p)) = mark e.2 (single (descents p)) := by
  rcases e with ⟨s, b⟩
  cases b <;> simp [descents, single, mark]
  cases p.countP Prod.snd <;> rfl

theorem histogram_map_cons (e : σ × Bool) (ps : List (Path σ)) :
    histogram (ps.map (e :: ·)) = mark e.2 (histogram ps) := by
  induction ps with
  | nil => cases e.2 <;> rfl
  | cons p ps ih => simp [histogram, mark_add, mark_single, ih]

end WalkCounts

namespace OrderedCover

private theorem cellCount_cons (b : Band) (bs : List Band) (y : Int) :
    cellCount (b :: bs) y = cellCount bs y + if Covers b y then 1 else 0 := by
  simp [cellCount, List.countP_cons]

private theorem cellCount_below (bs : List Band) (y : Int)
    (h : ∀ b ∈ bs, y < b.1) : cellCount bs y = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hlo : y < b.1 := h b (.head _)
    have htail := ih (fun c hc => h c (.tail _ hc))
    have hnot : ¬ Covers b y := fun hc => (Int.not_le.mpr hlo) hc.1
    simp [cellCount_cons, hnot, htail]

/-- Direct geometric test. Each cell of the board is covered exactly once.
Every tile band is nonempty and contained in the board. Among bands in the
same column, the list order must respect vertical precedence. -/
structure ColumnExact (bottom top : Int) (bands : List Band) : Prop where
  orderedBoard : bottom ≤ top
  bounded : ∀ b ∈ bands, bottom ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ top
  precedence : bands.Pairwise (fun lower upper => lower.2 ≤ upper.1)
  exactlyOnce : ∀ y, bottom ≤ y → y < top → cellCount bands y = 1

/-- The current height starts at `bottom`. Each next interval attaches to
that height and raises it to the upper edge, and the final height is `top`. -/
def ColumnBuilds (bottom : Int) : List Band → Int → Prop
  | [], top => bottom = top
  | b :: bs, top => b.1 = bottom ∧ b.1 < b.2 ∧ ColumnBuilds b.2 bs top

theorem columnBuilds_iff_exact (bottom top : Int) (bands : List Band) :
    ColumnBuilds bottom bands top ↔ ColumnExact bottom top bands := by
  induction bands generalizing bottom with
  | nil =>
    constructor
    · rintro rfl
      exact ⟨by omega, by simp, .nil, by omega⟩
    · intro h
      have hbt := h.orderedBoard
      change bottom = top
      apply Classical.byContradiction
      intro hne
      have hx := h.exactlyOnce bottom (by omega) (by omega)
      simp [cellCount] at hx
  | cons b bs ih =>
    constructor
    · rintro ⟨rfl, hpos, rest⟩
      have tail := (ih _).mp rest
      have hbt := tail.orderedBoard
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨by omega, hpos, hbt⟩
        · obtain ⟨hl, hp, hu⟩ := tail.bounded c hc
          exact ⟨by omega, hp, hu⟩
      · exact List.pairwise_cons.mpr ⟨fun c hc => (tail.bounded c hc).1, tail.precedence⟩
      · intro y hy ht
        by_cases h : y < b.2
        · have hc : Covers b y := ⟨hy, h⟩
          have hz := cellCount_below bs y (fun c hmem => Int.lt_of_lt_of_le h (tail.bounded c hmem).1)
          simp [cellCount_cons, hc, hz]
        · have hn : ¬ Covers b y := fun hc => h hc.2
          have ho := tail.exactlyOnce y (by omega) ht
          simp [cellCount_cons, hn, ho]
    · intro full
      obtain ⟨hlo, hpos, hhi⟩ := full.bounded b (.head _)
      obtain ⟨ordered, prest⟩ := List.pairwise_cons.mp full.precedence
      have starts : b.1 = bottom := by
        apply Classical.byContradiction
        intro hne
        have ht : bottom < top := by omega
        have ho := full.exactlyOnce bottom (by omega) ht
        have hz := cellCount_below (b :: bs) bottom (by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hr
          · omega
          · have hb := ordered c hr
            omega)
        omega
      refine ⟨starts, hpos, (ih _).mpr ⟨hhi, ?_, prest, ?_⟩⟩
      · intro c hc
        exact ⟨ordered c hc, (full.bounded c (.tail _ hc)).2⟩
      · intro y hl hu
        have hn : ¬ Covers b y := fun hc => (Int.not_lt.mpr hl) hc.2
        have ho := full.exactlyOnce y (by omega) hu
        simpa [cellCount_cons, hn] using ho

variable {Tile : Type u} {Col : Type v}

/-- The list order is the given label order; dropping an absent tile does
not affect the relative order of tiles meeting the column. -/
def ExactCover (foot : Tile → Col → Option Band) (bottom top : Col → Int)
    (tiles : List Tile) : Prop :=
  ∀ c, ColumnExact (bottom c) (top c) (tiles.filterMap fun t => foot t c)

def Fits (foot : Tile → Col → Option Band) (height : Col → Int) (t : Tile) : Prop :=
  ∀ c b, foot t c = some b → b.1 = height c ∧ b.1 < b.2



/-- Global placement order. A tile is added simultaneously in all columns
it meets, and every covered part must attach to the current skyline. -/
def Builds (foot : Tile → Col → Option Band) (height : Col → Int) :
    List Tile → (Col → Int) → Prop
  | [], top => height = top
  | t :: ts, top => Fits foot height t ∧ Builds foot (lift foot height t) ts top

private theorem builds_iff_columns (foot : Tile → Col → Option Band)
    (bottom top : Col → Int) (tiles : List Tile) :
    Builds foot bottom tiles top ↔ ∀ c,
      ColumnBuilds (bottom c) (tiles.filterMap fun t => foot t c) (top c) := by
  induction tiles generalizing bottom with
  | nil =>
    change (bottom = top) ↔ ∀ c, bottom c = top c
    exact ⟨fun h => congrFun h, fun h => funext h⟩
  | cons t ts ih =>
    constructor
    · rintro ⟨fits, tail⟩ c
      have hr := (ih _).mp tail c
      cases hc : foot t c with
      | none => simpa [hc, lift] using hr
      | some b =>
        obtain ⟨hlo, hp⟩ := fits c b hc
        simpa [hc, lift, ColumnBuilds] using And.intro hlo (And.intro hp hr)
    · intro h
      constructor
      · intro c b hc
        have whole := h c
        simp [hc, ColumnBuilds] at whole
        exact ⟨whole.1, whole.2.1⟩
      · apply (ih _).mpr
        intro c
        have whole := h c
        cases hc : foot t c with
        | none => simpa [hc, lift] using whole
        | some b =>
          simp [hc, ColumnBuilds] at whole
          simpa [hc, lift] using whole.2.2

/-- A label-ordered sequence builds the target skyline if and only if its
projected tiles form an exact cover respecting vertical precedence. -/
theorem builds_iff_exactCover (foot : Tile → Col → Option Band)
    (bottom top : Col → Int) (tiles : List Tile) :
    Builds foot bottom tiles top ↔ ExactCover foot bottom top tiles := by
  rw [builds_iff_columns]
  exact forall_congr' fun c => columnBuilds_iff_exact _ _ _

end OrderedCover

namespace OrderedCover

private theorem count_head (b : Band) (bs : List Band) (y : Int) :
    cellCount (b :: bs) y = cellCount bs y + if Covers b y then 1 else 0 := by
  simp [cellCount, List.countP_cons]

private theorem covered_of_positive {bs : List Band} {y : Int} (h : 0 < cellCount bs y) :
    ∃ b ∈ bs, Covers b y := by
  simpa only [cellCount, List.countP_pos_iff, decide_eq_true_eq] using h

private theorem missing_of_zero {bs : List Band} {y : Int} (h : cellCount bs y = 0) :
    ∀ b ∈ bs, ¬ Covers b y := by
  simpa only [cellCount, List.countP_eq_zero, decide_eq_true_eq] using h

private theorem head_alone {bottom top : Int} {b : Band} {bs : List Band}
    (h : ColumnEdges bottom top (b::bs)) (y : Int) (hy : Covers b y) :
    ∀ other ∈ bs, ¬ Covers other y := by
  obtain ⟨lo,_,hi⟩ := h.bounded b (.head _)
  have one := h.exactlyOnce y (Int.le_trans lo hy.1) (Int.lt_of_lt_of_le hy.2 hi)
  rw [count_head, if_pos hy] at one
  exact missing_of_zero (by omega)

private theorem first_at_bottom {bottom top : Int} {b : Band} {bs : List Band}
    (h : ColumnEdges bottom top (b::bs)) : b.1 = bottom := by
  obtain ⟨lo,pos,hi⟩ := h.bounded b (.head _)
  apply Classical.byContradiction
  intro wrong
  have one := h.exactlyOnce (b.1-1) (by omega) (by omega)
  have outside : ¬ Covers b (b.1-1) := by intro bad; have := bad.1; omega
  rw [count_head, if_neg outside] at one
  obtain ⟨other,mem,hy⟩ := covered_of_positive (by omega : 0 < cellCount bs (b.1-1))
  have avoids := head_alone h b.1 ⟨Int.le_refl _,pos⟩ other mem
  have hotherLo := hy.1
  have hotherHi := hy.2
  have touching : other.2 = b.1 := by
    unfold Covers at avoids
    omega
  exact (List.pairwise_cons.mp h.edgeOrder).1 other mem touching

private theorem edges_build {bottom top : Int} {bs : List Band}
    (h : ColumnEdges bottom top bs) : ColumnBuilds bottom bs top := by
  induction bs generalizing bottom with
  | nil =>
    change bottom = top
    have bound := h.orderedBoard
    apply Classical.byContradiction
    intro wrong
    have one := h.exactlyOnce bottom (Int.le_refl _) (by omega)
    simp [cellCount] at one
  | cons b bs ih =>
    obtain ⟨_,pos,hi⟩ := h.bounded b (.head _)
    have start := first_at_bottom h
    refine ⟨start,pos,ih ?_⟩
    refine ⟨hi,?_,?_,(List.pairwise_cons.mp h.edgeOrder).2⟩
    · intro other hm
      obtain ⟨lo,opos,ohi⟩ := h.bounded other (.tail _ hm)
      refine ⟨?_,opos,ohi⟩
      apply Classical.byContradiction
      intro overlap
      have here : Covers b other.1 := ⟨by omega,by omega⟩
      exact (head_alone h other.1 here other hm) ⟨Int.le_refl _,opos⟩
    · intro y hy ht
      have orig := h.exactlyOnce y (by omega) ht
      have outside : ¬ Covers b y := by intro bad; have := bad.2; omega
      simpa [count_head, outside] using orig

private theorem order_edges (bands : List Band)
    (pos : ∀ b ∈ bands, b.1 < b.2)
    (order : bands.Pairwise (fun lower upper => lower.2 ≤ upper.1)) :
    bands.Pairwise (fun earlier later => later.2 ≠ earlier.1) := by
  induction bands with
  | nil => exact .nil
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    refine List.pairwise_cons.mpr ⟨?_,ih (fun c hc => pos c (.tail _ hc)) tail⟩
    intro c hc
    have h₁ := pos b (.head _)
    have h₂ := pos c (.tail _ hc)
    have h₃ := head c hc
    omega

theorem columnEdges_iff_exact (bottom top : Int) (bands : List Band) :
    ColumnEdges bottom top bands ↔ ColumnExact bottom top bands := by
  constructor
  · intro h
    exact (columnBuilds_iff_exact bottom top bands).mp (edges_build h)
  · intro h
    exact ⟨h.orderedBoard,h.bounded,h.exactlyOnce,
      order_edges bands (fun b hb => (h.bounded b hb).2.1) h.precedence⟩



theorem edgeExactCover_iff_exactCover {Tile : Type u} {Col : Type v}
    (foot : Tile → Col → Option Band) (bottom top : Col → Int) (tiles : List Tile) :
    EdgeExactCover foot bottom top tiles ↔ ExactCover foot bottom top tiles :=
  forall_congr' fun c => columnEdges_iff_exact (bottom c) (top c) _

end OrderedCover

namespace MO265373.Geometry

def key (f : Face) : Point :=
  let (x,y,z) := center2 f
  (-z, y, if z % 2 = 1 then -x else x)

def isBefore (u v : Point) : Bool :=
  u.1 < v.1 || (u.1 == v.1 &&
    (u.2.1 < v.2.1 || (u.2.1 == v.2.1 && u.2.2 < v.2.2)))

theorem key_before_iff (f g : Face) :
    isBefore (key f) (key g) = true ↔ facetBefore f g := by
  unfold key facetBefore
  generalize center2 f = q
  generalize center2 g = r
  rcases q with ⟨x,y,z⟩
  rcases r with ⟨x',y',z'⟩
  by_cases h : z = z'
  · subst z'
    by_cases parity : z % 2 = 1 <;> simp [isBefore, parity]
  · simp [isBefore, h]

end MO265373.Geometry

namespace MO265373.Hexagon

open Geometry (Plane)

abbrev State := Sky × Option Geometry.Point

def initial : State := (bottom, none)

def catalog : List Tile :=
  ((List.range 12).flatMap fun x => (List.range 9).flatMap fun (y : Nat) =>
    [Plane.ab, .ac, .bc].map fun p => Tile.mk x ((y : Int)-4) p).filter inside

def fits (s : Sky) (t : Tile) : Bool :=
  (List.finRange 12).all fun c => match foot t c with
    | none => true
    | some b => decide (b.1 = s[c] ∧ b.1 < b.2)

theorem fits_iff (s : Sky) (t : Tile) :
    fits s t = true ↔ OrderedCover.Fits foot (atCol s) t := by
  simp only [fits, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h c b hb
    simpa [hb, atCol] using h c
  · intro h c
    cases hc : foot t c with
    | none => rfl
    | some b => simpa [atCol] using h c b hc

@[simp] theorem at_place (s : Sky) (t : Tile) :
    atCol (place s t) = OrderedCover.lift foot (atCol s) t := by
  funext c
  simp [atCol, place]

def before (u v : Geometry.Point) : Bool :=
  decide (u.1 < v.1 ∨ u.1 = v.1 ∧
    (u.2.1 < v.2.1 ∨ u.2.1 = v.2.1 ∧ u.2.2 < v.2.2))

def play (s : State) (t : Tile) : State :=
  (place s.1 t, some (Geometry.key (lifted s.1 t)))

def accept (s : State) (t : Tile) : Bool := fits s.1 t

def flag (s : State) (t : Tile) : Bool :=
  s.2.any (before (Geometry.key (lifted s.1 t)))

def step (s : State) : List (State × Bool) :=
  (catalog.filter (accept s)).map fun t => (play s t, flag s t)

end MO265373.Hexagon

namespace MO265373.Hexagon

private def totalOn (cols : List Col) (f : Col → Int) : Int := (cols.map f).sum

def area (s : Sky) : Int := totalOn (List.finRange 12) (atCol s)

private def thickness (t : Tile) (c : Col) : Int :=
  match foot t c with
  | none => 0
  | some b => b.2 - b.1

set_option maxRecDepth 10000 in
private theorem catalog_thickness_check :
    catalog.all (fun t => totalOn (List.finRange 12) (thickness t) == 4) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem catalog_nodup : catalog.Nodup := by decide +kernel

private theorem total_thickness {t : Tile} (ht : t ∈ catalog) :
    totalOn (List.finRange 12) (thickness t) = 4 := by
  simpa using (List.all_eq_true.mp catalog_thickness_check) t ht

theorem board_area : area top - area bottom = 128 := by decide +kernel

private theorem inside_top (t : Tile) (ht : t ∈ catalog) (c : Col)
    (b : OrderedCover.Band) (hb : foot t c = some b) : b.2 ≤ atCol top c := by
  have hi := (List.mem_filter.mp ht).2
  simp only [inside, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at hi
  have hc := hi.2 c
  simpa [hb, atCol] using (show b.2 ≤ top[c] from (by simpa [hb] using hc :
    bottom[c] ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ top[c]).2.2)

private theorem col_add (s : Sky) (t : Tile) (hf : fits s t = true) (c : Col) :
    atCol (place s t) c = atCol s c + thickness t c := by
  rw [at_place]
  cases h : foot t c with
  | none => simp [OrderedCover.lift, thickness, h]
  | some b =>
    have hbase := ((fits_iff s t).mp hf c b h).1
    simp [OrderedCover.lift, thickness, h]
    omega

private theorem total_add (cs : List Col) (f g h : Col → Int)
    (hh : ∀ c, h c = f c + g c) :
    totalOn cs h = totalOn cs f + totalOn cs g := by
  induction cs with
  | nil => simp [totalOn]
  | cons c cs ih =>
    simp [totalOn] at ih ⊢
    rw [hh]
    omega

theorem area_place (s : Sky) (t : Tile) (ht : t ∈ catalog) (hf : fits s t = true) :
    area (place s t) = area s + 4 := by
  unfold area
  rw [total_add _ (atCol s) (thickness t) _ (col_add s t hf), total_thickness ht]

def FitsList (s : Sky) : List Tile → Prop
  | [] => True
  | t :: ts => t ∈ catalog ∧ fits s t = true ∧ FitsList (place s t) ts

def finish (s : Sky) : List Tile → Sky
  | [] => s
  | t :: ts => finish (place s t) ts

theorem area_finish (s : Sky) (ts : List Tile) (h : FitsList s ts) :
    area (finish s ts) = area s + 4 * (ts.length : Int) := by
  induction ts generalizing s with
  | nil => simp [finish]
  | cons t ts ih =>
    obtain ⟨ht,hf,hr⟩ := h
    simp [finish, ih _ hr, area_place s t ht hf]
    omega

private theorem bounded_finish (s : Sky) (ts : List Tile) (h : FitsList s ts)
    (hb : ∀ c, atCol s c ≤ atCol top c) : ∀ c, atCol (finish s ts) c ≤ atCol top c := by
  induction ts generalizing s with
  | nil => exact hb
  | cons t ts ih =>
    obtain ⟨ht,_,hr⟩ := h
    apply ih _ hr
    intro c
    rw [at_place]
    cases hfoot : foot t c with
    | none => simpa [OrderedCover.lift, hfoot] using hb c
    | some b => simpa [OrderedCover.lift, hfoot] using inside_top t ht c b hfoot

private theorem total_le (cs : List Col) (f g : Col → Int) (hle : ∀ c, f c ≤ g c) :
    totalOn cs f ≤ totalOn cs g := by
  induction cs with
  | nil => exact Int.le_refl _
  | cons c cs ih =>
    simp [totalOn] at ih ⊢
    have hc := hle c
    omega

private theorem eq_at_of_total_eq (cs : List Col) (f g : Col → Int)
    (hle : ∀ c, f c ≤ g c) (he : totalOn cs f = totalOn cs g) :
    ∀ c ∈ cs, f c = g c := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    have htail := total_le cs f g hle
    have ha := hle a
    change f a + totalOn cs f = g a + totalOn cs g at he
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · apply ih (by omega) _ hc

theorem complete_iff_length (ts : List Tile) (h : FitsList bottom ts) :
    finish bottom ts = top ↔ ts.length = 32 := by
  have hc := area_finish bottom ts h
  have hd := board_area
  constructor
  · intro hh
    rw [hh] at hc
    omega
  · intro hlen
    have boardBound : ∀ c, atCol bottom c ≤ atCol top c := by decide +kernel
    have hb := bounded_finish bottom ts h boardBound
    have he : area (finish bottom ts) = area top := by omega
    have eqAt := eq_at_of_total_eq (List.finRange 12) _ _ hb he
    apply Vector.ext
    intro i hi
    exact eqAt ⟨i,hi⟩ (List.mem_finRange _)

end MO265373.Hexagon

namespace CoverWalks

variable {Tile : Type u} {σ : Type v}

def step (catalog : List Tile) (play : σ → Tile → σ) (accept flag : σ → Tile → Bool)
    (s : σ) : List (σ × Bool) :=
  (catalog.filter (accept s)).map fun t => (play s t, flag s t)

/-- List the accepted sequences of exactly `n` placements. -/
def tileLists (catalog : List Tile) (play : σ → Tile → σ) (accept : σ → Tile → Bool) :
    Nat → σ → List (List Tile)
  | 0, _ => [[]]
  | n + 1, s => (catalog.filter (accept s)).flatMap fun t =>
      (tileLists catalog play accept n (play s t)).map (t :: ·)

/-- At each prefix, the next tile must belong to the catalog and pass the
placement test in the state reached by replaying that prefix. -/
def Legal (catalog : List Tile) (play : σ → Tile → σ) (accept : σ → Tile → Bool)
    (s : σ) : List Tile → Prop
  | [] => True
  | t :: ts => t ∈ catalog ∧ accept s t = true ∧ Legal catalog play accept (play s t) ts

theorem mem_tileLists_iff (catalog : List Tile) (play : σ → Tile → σ)
    (accept : σ → Tile → Bool) (n : Nat) (s : σ) (ts : List Tile) :
    ts ∈ tileLists catalog play accept n s ↔ ts.length = n ∧ Legal catalog play accept s ts := by
  induction n generalizing s ts with
  | zero => cases ts <;> simp [tileLists, Legal]
  | succ n ih =>
    cases ts with
    | nil => simp [tileLists]
    | cons t ts =>
      simp only [tileLists, List.mem_flatMap, List.mem_filter, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, Legal]
      constructor
      · rintro ⟨_, ⟨ht, ok⟩, _, h, rfl, rfl⟩
        exact ⟨((ih _ _).mp h).1, ht, ok, ((ih _ _).mp h).2⟩
      · rintro ⟨hlen, ht, ok, h⟩
        exact ⟨t, ⟨ht, ok⟩, ts, (ih _ _).mpr ⟨hlen, h⟩, rfl, rfl⟩

/-- Distinct first-tile branches are disjoint, so a list of individually
distinct catalog entries does not produce duplicate labeled sequences. -/
theorem nodup_tileLists (catalog : List Tile) (play : σ → Tile → σ)
    (accept : σ → Tile → Bool) (hCatalog : catalog.Nodup) (n : Nat) (s : σ) :
    (tileLists catalog play accept n s).Nodup := by
  induction n generalizing s with
  | zero => simp [tileLists]
  | succ n ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro t _
      apply List.Pairwise.map _ _ (ih (play s t))
      intro xs ys h eq
      exact h (List.cons.inj eq).2
    · apply (hCatalog.filter (accept s)).imp
      intro t u neq x hx y hy eq
      obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hy
      exact neq (List.cons.inj eq).1

/-- Graph edges visited during deterministic replay of a tile sequence. -/
def replay (play : σ → Tile → σ) (flag : σ → Tile → Bool) (s : σ) :
    List Tile → WalkCounts.Path σ
  | [] => []
  | t :: ts => (play s t, flag s t) :: replay play flag (play s t) ts

/-- Count descents directly in the tile list using the state before each placement. -/
def score (play : σ → Tile → σ) (flag : σ → Tile → Bool) (s : σ) : List Tile → Nat
  | [] => 0
  | t :: ts => score play flag (play s t) ts + if flag s t then 1 else 0

theorem descents_replay (play : σ → Tile → σ) (flag : σ → Tile → Bool)
    (s : σ) (ts : List Tile) : WalkCounts.descents (replay play flag s ts) = score play flag s ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [replay, WalkCounts.descents, List.countP_cons, score]
    rw [← ih (play s t)]
    rfl

/-- Equality of ordered lists, preserving the multiplicity of every branch. -/
theorem enumerate_eq_replay (catalog : List Tile) (play : σ → Tile → σ)
    (accept flag : σ → Tile → Bool) (n : Nat) (s : σ) :
    WalkCounts.enumerate (step catalog play accept flag) n s =
      (tileLists catalog play accept n s).map (replay play flag s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [WalkCounts.enumerate, tileLists, step, List.flatMap_map, List.map_flatMap,
      ih, List.map_map]
    rfl

end CoverWalks

namespace MO265373.Hexagon

theorem mem_catalog_iff (t : Tile) : t ∈ catalog ↔ boardTile t := by
  obtain ⟨x,y,k⟩ := t
  simp only [catalog, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, Tile.mk.injEq, boardTile]
  constructor
  · rintro ⟨⟨j,hj,i,hi,p,_,rfl,hy,rfl⟩,h⟩
    exact ⟨hj, by omega, by omega,h⟩
  · rintro ⟨hx,hl,hu,h⟩
    refine ⟨⟨x,hx,(y+4).toNat,by omega,k,?_,rfl,by omega,rfl⟩,h⟩
    cases k <;> simp

private theorem sky_ext {s q : Sky} : atCol s = atCol q ↔ s = q := by
  constructor
  · intro h
    apply Vector.ext
    intro i hi
    exact congrFun h ⟨i, hi⟩
  · rintro rfl
    rfl

private theorem builds_iff_finish (s q : Sky) (ts : List Tile) :
    ((∀ t ∈ ts, t ∈ catalog) ∧ OrderedCover.Builds foot (atCol s) ts (atCol q)) ↔
      FitsList s ts ∧ finish s ts = q := by
  induction ts generalizing s with
  | nil => simp [OrderedCover.Builds, FitsList, finish, sky_ext]
  | cons t ts ih =>
    simp only [List.mem_cons, forall_eq_or_imp, OrderedCover.Builds, FitsList, finish,
      ← at_place, ← fits_iff]
    constructor
    · rintro ⟨⟨ht,hc⟩,hf,hb⟩
      have h := (ih (place s t)).mp ⟨hc,hb⟩
      exact ⟨⟨ht,hf,h.1⟩,h.2⟩
    · rintro ⟨⟨ht,hf,hr⟩,hq⟩
      have h := (ih (place s t)).mpr ⟨hr,hq⟩
      exact ⟨⟨ht,h.1⟩,hf,h.2⟩

private theorem legal_iff (s : State) (ts : List Tile) :
    CoverWalks.Legal catalog play accept s ts ↔ FitsList s.1 ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => simp only [CoverWalks.Legal, FitsList, ih, play, accept]

def numberings := CoverWalks.tileLists catalog play accept 32 initial

theorem mem_numberings (ts : List Tile) : ts ∈ numberings ↔ LabeledTiling ts := by
  simp only [numberings, CoverWalks.mem_tileLists_iff, legal_iff, initial, LabeledTiling,
    ← mem_catalog_iff, OrderedCover.edgeExactCover_iff_exactCover,
    ← OrderedCover.builds_iff_exactCover, builds_iff_finish]
  exact ⟨fun ⟨hl,h⟩ => ⟨h,(complete_iff_length ts h).mpr hl⟩,
    fun ⟨h,ht⟩ => ⟨(complete_iff_length ts h).mp ht,h⟩⟩

theorem numberings_nodup : numberings.Nodup :=
  CoverWalks.nodup_tileLists _ _ _ catalog_nodup _ _

private theorem same_before (u v : Geometry.Point) : before u v = Geometry.isBefore u v := by
  apply Bool.eq_iff_iff.mpr
  simp [before, Geometry.isBefore]

private theorem paper_before (f g : Geometry.Face) :
    before (Geometry.key f) (Geometry.key g) = decide (Geometry.facetBefore f g) := by
  apply Bool.eq_iff_iff.mpr
  simp [same_before, Geometry.key_before_iff]

theorem score_eq_drops (s : Sky) (last : Option Geometry.Face) (ts : List Tile) :
    CoverWalks.score play flag (s,last.map Geometry.key) ts = drops last (faces s ts) := by
  induction ts generalizing s last with
  | nil => rfl
  | cons t ts ih =>
    simp only [CoverWalks.score, play, flag, faces, Frontiers.faces, drops]
    rw [show (some (Geometry.key (lifted s t))) =
      (some (lifted s t)).map Geometry.key from rfl, ih]
    cases last <;> simp [paper_before]

end MO265373.Hexagon

end OMA.S_mo_265373

namespace OMA.S_mo_265373.WalkCounts

/-- Read coefficients in increasing degree as digits in base B. -/
def radixValue (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * radixValue B xs

theorem radixValue_add (B : Nat) (xs ys : List Nat) :
    radixValue B (add xs ys) = radixValue B xs + radixValue B ys := by
  induction xs generalizing ys with
  | nil => simp [radixValue, add]
  | cons x xs ih =>
    cases ys with
    | nil => simp [radixValue, add]
    | cons y ys => simp only [add, radixValue, ih, Nat.mul_add]; omega

theorem radixValue_mark (B : Nat) (b : Bool) (v : List Nat) :
    radixValue B (mark b v) = (if b then B else 1) * radixValue B v := by
  cases b <;> cases v <;> simp [mark, radixValue]

def radixDigit (B v : Nat) : Nat → Nat
  | 0 => v % B
  | j + 1 => radixDigit B (v / B) j

private theorem radixDigit_zero (B j : Nat) : radixDigit B 0 j = 0 := by
  induction j with
  | zero => simp [radixDigit]
  | succ j ih => simpa [radixDigit] using ih

theorem radixDigit_value (B : Nat) (hb : 0 < B) (xs : List Nat)
    (h : ∀ v ∈ xs, v < B) (j : Nat) :
    radixDigit B (radixValue B xs) j = coefficient xs j := by
  induction xs generalizing j with
  | nil => simp [radixValue, radixDigit_zero, coefficient]
  | cons x xs ih =>
    have hx := h x (.head _)
    have hr := ih (fun v hv => h v (.tail _ hv))
    cases j with
    | zero => simp [radixDigit, radixValue, coefficient, Nat.mod_eq_of_lt hx]
    | succ j =>
      simpa [radixDigit, radixValue, coefficient, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt hx] using hr j

private theorem flatMap_length_bound (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ a, (f a).length ≤ m) : (xs.flatMap f).length ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x
    omega

theorem walk_length_bound (step : Step σ) (r : Nat) (h : ∀ s, (step s).length ≤ r)
    (n : Nat) (s : σ) : (enumerate step n s).length ≤ r^n := by
  induction n generalizing s with
  | zero => simp [enumerate]
  | succ n ih =>
    unfold enumerate
    have hh := flatMap_length_bound (step s)
      (fun e => (enumerate step n e.1).map (e :: ·)) (r^n) (fun e => by simpa using ih e.1)
    exact Nat.le_trans hh (by rw [Nat.pow_succ, Nat.mul_comm (r^n) r]; exact Nat.mul_le_mul_right _ (h s))

theorem histogram_digits_lt (ps : List (Path σ)) (lim : Nat) (h : ps.length < lim) :
    ∀ v ∈ histogram ps, v < lim := by
  intro v hv
  obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp hv
  have hc := coefficient_histogram ps i
  simp only [coefficient, List.getElem?_eq_getElem hi, Option.getD_some] at hc
  rw [← hv, hc]
  exact Nat.lt_of_le_of_lt List.countP_le_length h

end OMA.S_mo_265373.WalkCounts

namespace OMA.S_mo_265373.MO265373.Hexagon
open OMA.S_mo_265373.WalkCounts

private theorem geometric_branch_bound (s : State) : (step s).length ≤ 86 := by
  have hc : catalog.length = 86 := by decide +kernel
  change ((catalog.filter (accept s)).map _).length ≤ 86
  rw [List.length_map, ← hc]
  apply List.length_filter_le

private theorem histogram_digits_bounded :
    ∀ v ∈ histogram (enumerate step 32 initial), v < 2^256 :=
  histogram_digits_lt _ _ (Nat.lt_of_le_of_lt
    (walk_length_bound step 86 geometric_branch_bound 32 initial) (by decide +kernel))

theorem coefficients_of_radix
    (h : radixValue (2^256) (histogram (enumerate step 32 initial)) =
      radixValue (2^256) MO265373.coefficients) (j : Nat) :
    coefficient (histogram (enumerate step 32 initial)) j = coefficient MO265373.coefficients j := by
  have hall : MO265373.coefficients.all (fun x => decide (x < 2^256)) = true := by decide +kernel
  have ha : ∀ x ∈ MO265373.coefficients, x < 2^256 :=
    fun x hx => of_decide_eq_true ((List.all_eq_true.mp hall) x hx)
  have hp : 0 < 2^256 := by decide +kernel
  exact (radixDigit_value _ hp _ histogram_digits_bounded j).symm.trans
    ((congrArg (fun v => radixDigit (2^256) v j) h).trans (radixDigit_value _ hp _ ha j))

end OMA.S_mo_265373.MO265373.Hexagon

namespace OMA.S_mo_265373.LayerValues

def base : Nat := 2^256

def rowValue (children : Array Nat) (refs : List Nat) : Nat :=
  (refs.map (fun r => (children[r/2]?.getD 0) * (if r%2 = 1 then base else 1))).sum

def levelValue (rows : List (List Nat)) (children : Array Nat) : Array Nat :=
  (rows.map (rowValue children)).toArray

end OMA.S_mo_265373.LayerValues

namespace OMA.S_mo_265373

namespace MO265373.Hexagon.Certificate

open WalkCounts LayerValues

/-- A frontier, its successor indices in the preceding layer and its incoming-label rows.
Digits of the latter encode the previous facet and the descent bits in catalog order. -/
abbrev Block := Nat × Nat × List Nat

def unpack (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, v => if v=0 then [] else (v % (2^bits)-1) :: unpack bits fuel (v/(2^bits))

def skyData (v : Nat) : Sky :=
  Vector.ofFn fun c => ((v >>> (5*c.val))%32 : Nat) - (8 : Int)

def lastData (v : Nat) : Option Geometry.Point :=
  let k := v%4096
  if k=0 then none else
    let w := k-1
    some ((w%16 : Nat)-(8 : Int), ((w/16)%16 : Nat), (w/256 : Nat)-(4 : Int))

def parents (b : Block) := b.2.2
def refs (b : Block) := unpack 10 9 b.2.1

def markedRow (b : Block) (p : Nat) :=
  (refs b).mapIdx (fun i r => 2*r + ((p >>> (12+i))%2))

def rowGraph (blocks : List Block) : List (List Nat) :=
  blocks.flatMap fun b => (parents b).map (markedRow b)

def states (blocks : List Block) : Array State :=
  (blocks.flatMap fun b => (parents b).map fun p => (skyData b.1,lastData p)).toArray

def radHist (n : Nat) (s : State) : Nat :=
  radixValue base (histogram (enumerate step n s))

private theorem radFlat (n : Nat) (es : List (State × Bool)) :
    radixValue base (histogram (es.flatMap fun e => (enumerate step n e.1).map (e :: ·))) =
    (es.map fun e => radHist n e.1 * (if e.2 then base else 1)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, histogram_append, radixValue_add, histogram_map_cons,
      radixValue_mark, ih, List.map_cons, List.sum_cons, radHist, Nat.mul_comm]

theorem radHist_step (n : Nat) (s : State) :
    radHist (n+1) s = ((step s).map fun e => radHist n e.1 * (if e.2 then base else 1)).sum :=
  radFlat n (step s)

def fromRefs (xs : Array State) (rs : List Nat) :=
  rs.map fun r => ((xs[r/2]?).getD initial, r%2 == 1)

def options (ts : List Tile) (s : Sky) : List State :=
  (ts.filter (fits s)).map fun t => play (s,none) t

def withMarks (prev : Option Geometry.Point) (ss : List State) :=
  ss.map (fun z => (z, prev.any fun k => z.2.any (fun j => before j k)))

theorem step_options (s : Sky) (p : Option Geometry.Point) :
    step (s,p) = withMarks p (options catalog s) := by
  simp only [step, withMarks, options, List.map_map, Function.comp_def, play, flag]
  rfl

def checkBlock (prev : Array State) (b : Block) : Bool :=
  let dests := options catalog (skyData b.1)
  (parents b).all fun p =>
    let rs := markedRow b p
    rs.all (fun r => r/2 < prev.size) &&
    (fromRefs prev rs == withMarks (lastData p) dests)

private theorem sum_row (n : Nat) (prev : Array State) (rs : List Nat)
    (hb : ∀ r ∈ rs, r / 2 < prev.size) :
    (((fromRefs prev rs).map fun e => radHist n e.1 * (if e.2 then base else 1)).sum) =
      rowValue (prev.map (radHist n)) rs := by
  unfold fromRefs rowValue
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  have h := hb r hr
  simp [h]

private theorem oneRow (n : Nat) (prev : Array State) (b : Block)
    (hc : checkBlock prev b = true) (p : Nat) (hp : p ∈ parents b) :
    radHist (n+1) (skyData b.1,lastData p) =
      rowValue (prev.map (radHist n)) (markedRow b p) := by
  have h := List.all_eq_true.mp hc p hp
  have ht := Bool.and_eq_true_iff.mp h
  have hbounds := List.all_eq_true.mp ht.1
  rw [radHist_step, step_options, ← eq_of_beq ht.2]
  apply sum_row
  simpa using hbounds

theorem level_correct (n : Nat) (prev : Array State) (bs : List Block)
    (hc : bs.all (checkBlock prev) = true) :
    (states bs).map (radHist (n+1)) = levelValue (rowGraph bs) (prev.map (radHist n)) := by
  unfold states rowGraph levelValue
  simp only [List.map_toArray, List.map_flatMap]
  congr 1
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true_iff] at hc
    simp only [List.flatMap_cons, List.map_map]
    simp only [List.map_map] at ih
    rw [ih hc.2]
    congr 1
    apply List.map_congr_left
    intro p hp
    exact oneRow n prev b hc.1 p hp

end MO265373.Hexagon.Certificate

end OMA.S_mo_265373
namespace OMA.S_mo_265373
namespace MO265373.Hexagon.Certificate
abbrev SparseTest := Col × Int × Int
abbrev TestTile := Tile × List SparseTest
def tileCells (t : Tile) : List SparseTest :=
  (List.finRange 12).filterMap fun c => (foot t c).map (fun b => (c,b))

def testSparse (v : Nat) (cell : SparseTest) : Bool :=
  decide (cell.2.1 = (((v >>> (5*cell.1.val))%32 : Nat) - (8 : Int)) ∧ cell.2.1 < cell.2.2)

theorem fits_sparse (v : Nat) (t : Tile) : fits (skyData v) t = (tileCells t).all (testSparse v) := by
  unfold fits tileCells
  rw [List.all_filterMap]
  congr 1
  funext c
  cases h : foot t c with
  | none => rfl
  | some b => simp [testSparse, skyData]

structure Window where
  tile : Tile
  three : Bool
  key : Nat
  deriving DecidableEq
def limit (w : Window) : Nat := if w.three then 32768 else 1024
def snap (v : Nat) (w : Window) : Bool := ((v >>> (5*w.tile.x)) % limit w) == w.key
abbrev Limb := Nat × Int × Bool
def normal (cs : List SparseTest) : List Limb :=
  cs.map fun t => (t.1.val, t.2.1, decide (t.2.1 < t.2.2))
def limb (v : Nat) (c : Limb) : Bool :=
  decide (c.2.1 = (((v >>> (5*c.1))%32 : Nat) - (8 : Int))) && c.2.2
def windowCells (w : Window) : List Limb :=
  let mk (i d : Nat) : Limb := (w.tile.x+i,(d%32 : Nat)-(8 : Int),true)
  [mk 0 w.key, mk 1 (w.key/32)] ++ (if w.three then [mk 2 (w.key/1024)] else [])
def validW (w : Window) : Bool :=
  decide (w.key < limit w) && (normal (tileCells w.tile) == windowCells w)
private theorem norm_test (v : Nat) (xs : List SparseTest) :
    xs.all (testSparse v) = (normal xs).all (limb v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [normal, List.map_cons, List.all_cons] at *
    rw [ih]; congr 1
    simp [testSparse,limb]
private theorem sh1 (v i : Nat) : v >>> (5*(i+1)) = (v >>> (5*i))/32 := by
  rw [Nat.mul_add, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (v >>> _)]
private theorem sh2 (v i : Nat) : v >>> (5*(i+2)) = (v >>> (5*i))/1024 := by
  rw [Nat.mul_add, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (v >>> _)]
private theorem eqwin2 (x k : Nat) (h : k < 1024) :
    (x % 1024 == k) = ((k%32 == x%32) && (k/32%32 == x/32%32)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true_iff]
  omega
private theorem eqwin3 (x k : Nat) (h : k < 32768) :
    (x % 32768 == k) = ((k%32 == x%32) && ((k/32%32 == x/32%32) && (k/1024%32 == x/1024%32))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true_iff]
  omega
private theorem sameLimb (a b : Nat) :
    decide ((a : Int)-8 = (b : Int)-8) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp; omega
theorem snap_correct (v : Nat) (w : Window) (hw : validW w = true) :
    fits (skyData v) w.tile = snap v w := by
  obtain ⟨size, cells⟩ := Bool.and_eq_true_iff.mp hw
  rw [fits_sparse, norm_test, eq_of_beq cells]
  cases w with
  | mk t three k =>
    cases three <;> simp only [windowCells, limb, snap, limit, Bool.false_eq_true,
      if_false, if_true, List.append_nil, List.cons_append, List.nil_append,
      List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero, sameLimb,sh2,sh1] at *
    · exact (eqwin2 _ _ (of_decide_eq_true size)).symm
    · exact (eqwin3 _ _ (of_decide_eq_true size)).symm
def referenced (prev : Array State) (ids : List Nat) := ids.map fun i => (prev[i]?).getD initial
private theorem row_fst (prev : Array State) (b : Block) (p : Nat) :
    (fromRefs prev (markedRow b p)).map Prod.fst = referenced prev (refs b) := by
  apply List.ext_getElem
  · simp [fromRefs, markedRow, referenced]
  · intro i hi hj
    simp only [fromRefs,markedRow,referenced,List.getElem_map,List.getElem_mapIdx]
    congr 2
    omega

private theorem unzip_ext {a b : List (α × β)} (h1 : a.map Prod.fst = b.map Prod.fst)
    (h2 : a.map Prod.snd = b.map Prod.snd) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h1
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at *
      exact ⟨Prod.ext h1.1 h2.1, ih h1.2 h2.2⟩

def checkRows (prev : Array State) (b : Block) (ds : List State) : Bool :=
  (referenced prev (refs b) == ds) &&
  (parents b).all (fun p =>
    let rs := markedRow b p
    rs.all (fun r => r/2 < prev.size) &&
    (rs.map (fun r => r%2 == 1) == ds.map (fun z => (lastData p).any fun k => z.2.any fun j => before j k)))

theorem checkRows_sound (prev : Array State) (b : Block) (ds : List State)
    (hc : checkRows prev b ds = true) :
    (parents b).all (fun p =>
      let rs := markedRow b p
      rs.all (fun r => r/2 < prev.size) &&
      (fromRefs prev rs == withMarks (lastData p) ds)) = true := by
  obtain ⟨hs,hr⟩ := Bool.and_eq_true_iff.mp hc
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hb, hm⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hr p hp)
  refine Bool.and_eq_true_iff.mpr ⟨hb, ?_⟩
  apply beq_iff_eq.mpr
  apply unzip_ext
  · rw [row_fst]; simpa [withMarks,Function.comp_def] using (eq_of_beq hs)
  · simpa [withMarks,fromRefs,Function.comp_def] using (eq_of_beq hm)

def catalogWindows : List Window := [⟨⟨0,0,.ab⟩,true,6343⟩,
⟨⟨0,0,.ac⟩,false,231⟩,
⟨⟨0,0,.bc⟩,true,9480⟩,
⟨⟨1,-1,.ab⟩,true,4229⟩,
⟨⟨1,-1,.ac⟩,false,165⟩,
⟨⟨1,-1,.bc⟩,true,7366⟩,
⟨⟨1,1,.ab⟩,true,8457⟩,
⟨⟨1,1,.ac⟩,false,297⟩,
⟨⟨1,1,.bc⟩,true,11594⟩,
⟨⟨2,-2,.ab⟩,true,2115⟩,
⟨⟨2,-2,.ac⟩,false,99⟩,
⟨⟨2,-2,.bc⟩,true,5252⟩,
⟨⟨2,0,.ab⟩,true,6343⟩,
⟨⟨2,0,.ac⟩,false,231⟩,
⟨⟨2,0,.bc⟩,true,9480⟩,
⟨⟨2,2,.ab⟩,true,10571⟩,
⟨⟨2,2,.ac⟩,false,363⟩,
⟨⟨2,2,.bc⟩,true,13708⟩,
⟨⟨3,-3,.ab⟩,true,1⟩,
⟨⟨3,-3,.ac⟩,false,33⟩,
⟨⟨3,-3,.bc⟩,true,3138⟩,
⟨⟨3,-1,.ab⟩,true,4229⟩,
⟨⟨3,-1,.ac⟩,false,165⟩,
⟨⟨3,-1,.bc⟩,true,7366⟩,
⟨⟨3,1,.ab⟩,true,8457⟩,
⟨⟨3,1,.ac⟩,false,297⟩,
⟨⟨3,1,.bc⟩,true,11594⟩,
⟨⟨3,3,.ab⟩,true,12685⟩,
⟨⟨3,3,.ac⟩,false,429⟩,
⟨⟨3,3,.bc⟩,true,15822⟩,
⟨⟨4,-4,.bc⟩,true,1024⟩,
⟨⟨4,-2,.ab⟩,true,2115⟩,
⟨⟨4,-2,.ac⟩,false,99⟩,
⟨⟨4,-2,.bc⟩,true,5252⟩,
⟨⟨4,0,.ab⟩,true,6343⟩,
⟨⟨4,0,.ac⟩,false,231⟩,
⟨⟨4,0,.bc⟩,true,9480⟩,
⟨⟨4,2,.ab⟩,true,10571⟩,
⟨⟨4,2,.ac⟩,false,363⟩,
⟨⟨4,2,.bc⟩,true,13708⟩,
⟨⟨4,4,.ab⟩,true,14799⟩,
⟨⟨5,-3,.ab⟩,true,1⟩,
⟨⟨5,-3,.ac⟩,false,33⟩,
⟨⟨5,-3,.bc⟩,true,3138⟩,
⟨⟨5,-1,.ab⟩,true,4229⟩,
⟨⟨5,-1,.ac⟩,false,165⟩,
⟨⟨5,-1,.bc⟩,true,7366⟩,
⟨⟨5,1,.ab⟩,true,8457⟩,
⟨⟨5,1,.ac⟩,false,297⟩,
⟨⟨5,1,.bc⟩,true,11594⟩,
⟨⟨5,3,.ab⟩,true,12685⟩,
⟨⟨5,3,.ac⟩,false,429⟩,
⟨⟨5,3,.bc⟩,true,15822⟩,
⟨⟨6,-4,.bc⟩,true,1024⟩,
⟨⟨6,-2,.ab⟩,true,2115⟩,
⟨⟨6,-2,.ac⟩,false,99⟩,
⟨⟨6,-2,.bc⟩,true,5252⟩,
⟨⟨6,0,.ab⟩,true,6343⟩,
⟨⟨6,0,.ac⟩,false,231⟩,
⟨⟨6,0,.bc⟩,true,9480⟩,
⟨⟨6,2,.ab⟩,true,10571⟩,
⟨⟨6,2,.ac⟩,false,363⟩,
⟨⟨6,2,.bc⟩,true,13708⟩,
⟨⟨6,4,.ab⟩,true,14799⟩,
⟨⟨7,-3,.ac⟩,false,33⟩,
⟨⟨7,-3,.bc⟩,true,3138⟩,
⟨⟨7,-1,.ab⟩,true,4229⟩,
⟨⟨7,-1,.ac⟩,false,165⟩,
⟨⟨7,-1,.bc⟩,true,7366⟩,
⟨⟨7,1,.ab⟩,true,8457⟩,
⟨⟨7,1,.ac⟩,false,297⟩,
⟨⟨7,1,.bc⟩,true,11594⟩,
⟨⟨7,3,.ab⟩,true,12685⟩,
⟨⟨7,3,.ac⟩,false,429⟩,
⟨⟨8,-2,.ac⟩,false,99⟩,
⟨⟨8,-2,.bc⟩,true,5252⟩,
⟨⟨8,0,.ab⟩,true,6343⟩,
⟨⟨8,0,.ac⟩,false,231⟩,
⟨⟨8,0,.bc⟩,true,9480⟩,
⟨⟨8,2,.ab⟩,true,10571⟩,
⟨⟨8,2,.ac⟩,false,363⟩,
⟨⟨9,-1,.ac⟩,false,165⟩,
⟨⟨9,-1,.bc⟩,true,7366⟩,
⟨⟨9,1,.ab⟩,true,8457⟩,
⟨⟨9,1,.ac⟩,false,297⟩,
⟨⟨10,0,.ac⟩,false,231⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem windows_checked : catalogWindows.map Window.tile = catalog ∧ catalogWindows.all validW = true := by decide +kernel

def windowOptions (ww : List Window) (v : Nat) : List State :=
  (ww.filter (snap v)).map fun w => play (skyData v,none) w.tile

theorem window_options (v : Nat) (ww : List Window) (h : ww.all validW = true) :
    options (ww.map Window.tile) (skyData v) = windowOptions ww v := by
  induction ww with
  | nil => rfl
  | cons w ww ih =>
    obtain ⟨hw, ht⟩ := Bool.and_eq_true_iff.mp h
    have hrec := ih ht
    simp only [options,windowOptions,List.map_cons,List.filter_cons] at *
    simp only [snap_correct v w hw]
    split <;> simp_all

theorem options_window (v : Nat) : options catalog (skyData v) = windowOptions catalogWindows v := by
  rw [← windows_checked.1]
  exact window_options v _ windows_checked.2

def fastCandidate (size : Nat) (lookup : Nat → Option State) (b : Block) : Bool :=
  let ds := windowOptions catalogWindows b.1
  ((refs b).map (fun i => (lookup i).getD initial) == ds) &&
  (parents b).all (fun p =>
    let rs := markedRow b p
    rs.all (fun r => r/2 < size) &&
    (rs.map (fun r => r%2 == 1) == ds.map (fun z => (lastData p).any fun k => z.2.any fun j => before j k)))

theorem certCandidate {prev : Array State} {b : Block}
    (h : fastCandidate prev.size (fun i => prev[i]?) b = true) : checkBlock prev b = true := by
  unfold checkBlock
  rw [options_window]
  exact checkRows_sound prev b _ h

end MO265373.Hexagon.Certificate
end OMA.S_mo_265373
namespace OMA.S_mo_265373

namespace MO265373.Hexagon.Certificate

/-- A lane stores the ordinal of a frontier within the layer and its preceding
facet code. Separate dense tables let a proposed outgoing edge be checked by
index without constructing the whole preceding geometric layer. -/
structure Layout where
  size : Nat
  skyBits : Nat
  entries : Nat

def metaRows (bs : List Block) : List (Nat × Nat) :=
  bs.flatMap fun b => (parents b).map fun p => (b.1,p%4096)

def decodeMeta (m : Nat × Nat) : State := (skyData m.1, lastData m.2)

private def dictionary1 : Nat := 0x7b569735696b569631695ad695a9495a5295a5085a4e752d69529495252952508524e74ad694a9494a5294a5084a4e74212942108420e739d2939d0839ce7398c7394a731d2931d0831ce7318c7314a729d2929d0829ce7298c7294a7210a718ca710ca708ca7
private def dictionary2 : Nat := 0x84210841ee841ed7b9ce7b9cd7b58c7b56a7b56973e1073dee73ded739cf739cd735ae735ad7358c7356b7356a735696be106bdee6bded6b9cf6b9ce6b9cd6b5ae6b5ad6b58c6b56b6b56a6b569631af631ae631ad6318c6316b6316a631695adae5adad5ad8c5ad6b5ad6a5ad695a94b5a94a5a9495a52b5a52a5a5295a5085a4e75a4e65a4e552daf52dae52dad52d8c52d6b52d6a52d695294b529495252b5252a5252952508524e7524e6524e54adaf4adae4adad4ad8c4ad6b4ad6a4ad694a94b4a94a4a9494a52b4a52a4a5294a5084a4e74a4e64a4e54212b4212a4212942108420e7420e6420e539d2b39d2a39d2939d0839ce739ce639ce5398c7398c6398c5394a7394a6394a53948439463394623946131d2b31d2a31d2931d0831ce731ce631ce5318c7318c5314a7314a6314a53148431463314623146129d2b29d2a29d2929d0829ce729ce629ce5298c7298c6298c5294a7294a6294a5294842946329462210a7210a6210a52108421063210622106118ca718ca618ca518c8418c6318c6218843188421884118423184221840010ca710ca610ca510c8410c6310c62108431084110423104221040008ca708ca608c840884308842000230002200000
private def dictionary3 : Nat := 0x4adaf4adae4adad4ad8c4ad6b4ad6a4ad694a94b4a94a4a9494a52b4a52a4a5294a5084a4e74a4e64a4e54212b4212a4212942108420e7420e6420e539d2b39d2a39d2939d0839ce739ce639ce5398c7398c6398c5394a7394a6394a539484394633946239461
private def readSky (z i : Nat) : Nat :=
  let v := (z >>> (20*i)) % 1048576
  let a := (dictionary1 >>> (20*(v%64))) % 1048576
  let b := (dictionary2 >>> (20*((v/64)%256))) % 1048576
  let c := (dictionary3 >>> (20*(v/16384))) % 1048576
  a + b*1048576 + c*1099511627776

def readMeta (l : Layout) (i : Nat) : Nat × Nat :=
  let v := (l.entries >>> (25*i))%33554432
  (readSky l.skyBits (v/131072), v%4096)

def lookup (l : Layout) (i : Nat) : Option State :=
  if i<l.size then some (decodeMeta (readMeta l i)) else none

private theorem lastData_mod (p : Nat) : lastData (p%4096) = lastData p := by
  simp [lastData]

theorem states_meta (bs : List Block) :
    states bs = ((metaRows bs).map decodeMeta).toArray := by
  unfold states metaRows
  congr 1
  simp [List.map_flatMap, List.map_map, Function.comp_def, decodeMeta, lastData_mod]

def verifiedLayout (bs : List Block) (l : Layout) : Bool :=
  metaRows bs == (List.range l.size).map (readMeta l)

theorem lookup_spec {bs : List Block} {l : Layout} (h : verifiedLayout bs l = true) :
    (states bs).size = l.size ∧ (fun i => (states bs)[i]?) = lookup l := by
  have hm : metaRows bs = (List.range l.size).map (readMeta l) := eq_of_beq h
  rw [states_meta, hm]
  constructor
  · simp
  · funext i
    by_cases hi : i < l.size <;> simp [lookup, List.getElem?_range, hi]
end MO265373.Hexagon.Certificate

end OMA.S_mo_265373

namespace OMA.S_mo_265373.MO265373.Hexagon.Certificate

def lane (v i : Nat) : Nat := (v >>> (5*i)) % (2^5)
def keep (w : Window) : Nat := (2^60-1) ^^^ ((limit w-1) <<< (5*w.tile.x))
def writeWord (w : Window) : Nat :=
  (w.key + if w.three then 1089 else 66) <<< (5*w.tile.x)
def updateWord (v : Nat) (w : Window) : Nat := (v &&& keep w) ||| writeWord w

def updateOK (w : Window) : Bool :=
  (List.finRange 12).all fun c =>
    match foot w.tile c with
    | none => decide (lane (keep w) c.val = 31 ∧ lane (writeWord w) c.val = 0)
    | some b => decide (lane (keep w) c.val = 0 ∧ (lane (writeWord w) c.val : Int)-8=b.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def update_catalog : catalogWindows.all updateOK = true := by decide +kernel

private theorem lane_update (v : Nat) (w : Window) (i : Nat) :
    lane (updateWord v w) i = ((lane v i &&& lane (keep w) i) ||| lane (writeWord w) i) := by
  unfold lane updateWord
  rw [Nat.shiftRight_or_distrib, Nat.or_mod_two_pow, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem sky_update (v : Nat) (w : Window) (hw : updateOK w = true) :
    skyData (updateWord v w) = place (skyData v) w.tile := by
  apply Vector.ext
  intro i hi
  let c : Col := ⟨i,hi⟩
  have ht := List.all_eq_true.mp hw c (List.mem_finRange c)
  change (skyData (updateWord v w))[c] = (place (skyData v) w.tile)[c]
  simp only [skyData, place, Fin.getElem_fin, Vector.getElem_ofFn, OrderedCover.lift, atCol]
  change (lane (updateWord v w) i : Int)-8 =
    match foot w.tile c with
    | none => (lane v i : Int)-8
    | some b => b.2
  rw [lane_update]
  cases h : foot w.tile c with
  | none =>
    simp only [h, decide_eq_true_eq] at ht
    rw [ht.1, ht.2, Nat.or_zero]
    have vl : lane v i < 2^5 := Nat.mod_lt _ (by decide)
    rw [show (31:Nat)=2^5-1 by decide, Nat.and_two_pow_sub_one_of_lt_two_pow vl]
  | some b =>
    simp only [h, decide_eq_true_eq] at ht
    rw [ht.1, Nat.and_zero, Nat.zero_or]
    exact ht.2
def countEven (v x : Nat) : Nat :=
  ((List.finRange 12).take x).countP (fun c => (lane v c.val)%2 == 0)

private theorem countEven_spec (v x : Nat) :
    ((skyData v).toList.take x).countP (fun k => k%2 == 0) = countEven v x := by
  let f (c : Col) : Int := (lane v c.val : Int)-8
  have ls : (skyData v).toList = (List.finRange 12).map f := by
    simp only [skyData,Vector.toList_ofFn,List.finRange,List.map_ofFn]
    rfl
  rw [ls, ← List.map_take, List.countP_map]
  unfold countEven
  apply congrArg (fun pred => List.countP pred ((List.finRange 12).take x))
  funext c
  change (((lane v c.val : Int) - 8) % 2 == 0) = (lane v c.val % 2 == 0)
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega

def intKey (v : Nat) (t : Tile) : Geometry.Point :=
  let h : Int := countEven v t.x
  let a := ((t.x : Int) - h - t.y)/2
  let c := ((t.x : Int) - h + t.y)/2
  Geometry.key ⟨(h/2, 4-a, 4-c), t.plane⟩

private theorem intKey_spec (v : Nat) (t : Tile) :
    Geometry.key (lifted (skyData v) t) = intKey v t := by
  unfold intKey lifted
  rw [countEven_spec]
abbrev RawDest := Nat × Option Geometry.Point

def decodeDest (z : RawDest) : State := (skyData z.1,z.2)

def rawTargets (v : Nat) : List RawDest :=
  (catalogWindows.filter (snap v)).map fun w => (updateWord v w, some (intKey v w.tile))

private theorem raw_options (v : Nat) :
    windowOptions catalogWindows v = (rawTargets v).map decodeDest := by
  unfold windowOptions rawTargets
  rw [List.map_map]
  apply List.map_congr_left
  intro w hw
  have mem := (List.mem_filter.mp hw).1
  have hg := List.all_eq_true.mp update_catalog w mem
  simp [play, decodeDest,Function.comp_def,sky_update v w hg,intKey_spec]

def keyAt (get : Nat → Nat × Nat) (i : Nat) : RawDest :=
  let m := get i
  (m.1,lastData m.2)

def fastRaw (size : Nat) (get : Nat → Nat × Nat) (b : Block) : Bool :=
  let ds := rawTargets b.1
  (refs b).all (fun i => decide (i<size)) &&
  ((refs b).map (keyAt get) == ds) &&
  (parents b).all (fun p =>
    let rs := markedRow b p
    rs.all (fun r => r/2 < size) &&
    (rs.map (fun r => r%2 == 1) == ds.map (fun z => (lastData p).any fun k => z.2.any fun j => before j k)))

theorem rawToCandidate {l : Layout} {b : Block} (h : fastRaw l.size (readMeta l) b = true) :
    fastCandidate l.size (lookup l) b = true := by
  rcases Bool.and_eq_true_iff.mp h with ⟨ab, hm⟩
  obtain ⟨hb, hg⟩ := Bool.and_eq_true_iff.mp ab
  have hlim := List.all_eq_true.mp hb
  have hdst : (refs b).map (fun i => (lookup l i).getD initial) =
      (rawTargets b.1).map decodeDest := by
    rw [← eq_of_beq hg, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hlt : i < l.size := of_decide_eq_true (hlim i hi)
    simp [lookup, hlt,decodeDest,decodeMeta,keyAt,Function.comp_def]
  unfold fastCandidate
  rw [raw_options,hdst]
  simp only [beq_self_eq_true, Bool.true_and]
  simpa only [List.map_map, Function.comp_def, decodeDest] using hm
end OMA.S_mo_265373.MO265373.Hexagon.Certificate
namespace OMA.S_mo_265373.MO265373.Hexagon.Certificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
section
def chunk (t : Layout) (start row : Nat) : List Nat → List Block
  | [] => []
  | x :: xs =>
      let n := x%8
      let ps := (List.range n).map fun k => (t.entries >>> (25*(row+k))) % 131072
      (readSky t.skyBits start, x/8, ps) :: chunk t (start+1) (row+n) xs
private theorem transfer {prev : List Block} {l : Layout} {bs : List Block}
    (hl : verifiedLayout prev l = true) (h : bs.all (fastRaw l.size (readMeta l)) = true) :
    bs.all (checkBlock (states prev)) = true := by
  have hp := lookup_spec hl
  apply List.all_eq_true.mpr
  intro b hb
  apply certCandidate
  rw [hp.1, hp.2]
  exact rawToCandidate (List.all_eq_true.mp h b hb)
private theorem joinTest {f : Block → Bool} {x y : List Block}
    (h : x.all f = true) (t : y.all f = true) : (x ++ y).all f = true := by
  simp [List.all_append, h, t]
def m00 : Layout := ⟨2,0xa2d28,0xef2000388⟩
def b0000 := chunk m00 0 0 [2]
def layer00 := b0000
def m01 : Layout := ⟨6,0x9eb28a2ce7,0x40eb20205790101c40005de400070c000188⟩
def b0100 := chunk m01 0 0 [11,19]
def layer01 := b0100
def m02 : Layout := ⟨13,0x968689ea689eae7a2c67a2ca5,0x80739040abc8200e200c0eb2060478020bac8100e180804f002038601003c0005de4000708001188⟩
def b0200 := chunk m02 0 0 [19,10,0x6023,42,51]
def layer02 := b0200
def m03 : Layout := ⟨28,0x86868967a8968279a7679e9e79ea269eaa5a2c25a2ca3,0x8038c84055e42007100e07390702ac83811e0182e720c038606013c0281ddc14070c0a0058040bac82015dc10070c080168030bac81811d80c06d00417590201c201049e004070802018601083c0005de4000704001188⟩
def b0300 := chunk m03 0 0 [19,8235,0x603b,75,52,35,0x1005b,0x14063,107]
def layer03 := b0300
def m04 : Layout := ⟨51,0x5e868867a8965688682792767966e79a527967269e966967e59a7259e9a5a2be59ea249eaa3a2c23a2ca1,0x8055e44007101e07190f12ac87811e0380e721c04780d0b8c8680e183404f01807770c01c306000e02c2e721605770b01c30580960280aee1403860a082c0485ce4242ab21204760901b4040dd642008ec101168070b9c8380e101c24f00c17770601c203006181820b00a37590501c202809d81422d008038404083c0185d640c08e8061368020bac8100e080824f00203820108c300841e0002ef2001188⟩
def b0400 := chunk m04 0 0 [18,8243,0x6043,91,42,0xe074,0x8094,0x120ab,0x1407b,0x180bc]
def b0401 := chunk m04 10 31 [0x1a09b,0x200a4,139,0x2c0d3,194,0x320db,226]
def layer04 := b0400 ++ b0401
def m05 : Layout := ⟨84,0x5e7a8865685e8277a767866e792527963a786726964e6966669a4a6867e592725966a59a4e59a6659e925967249e964967e39a7239e9a3a2be39ea229eaa1a2c21,0x1912ac8c811e0600e3230053918023c0b80e185c04f02c07771601c30b00060542e322a05771501c30a80960500eae2805771401c30a040e04c2e722605771301c30980520482e3224355912023b0900da0442e7222047611022c080dce44008ec2012580f023b0784160382e321c03840e093c0685ddc3407081a01860d081c060dce43007081802760c092c0580e102c04ec1630580a01c205001d82820b01217590902ba8480e102422d0101739080aac84011d02026d00e375907023a0380d981c22d00c17390601c103049e0142eee0a03820508c30284160106eb208038204093b02045a00c070406018403183c0105d640808e4041368010bac80849e000230c001078⟩
def b0500 := chunk m05 0 0 [8234,0x403a,83,0x806b,0xc084,0x60a4,0x100bb,0x120d4,0x160ec,124]
def b0501 := chunk m05 10 33 [0x1809b,0x702a10b,0x882c124,0x24144,0x3015b,0x32112,0xd83812b,0x3c16b,0x3e17c,284]
def b0502 := chunk m05 20 66 [0x4014c,0x4c154,315,0x58192,0x5c183,0x6219a]
def layer05 := b0500 ++ b0501 ++ b0502
def m06 : Layout := ⟨133,0x5e56881fa8427675e6e77a527863a78df675e726864e686666924a696326964665e7e57a725866a5924e596365926659a325966259a46586724964e4966649a4a49e8df867e392723966a39a4e39a6639e923a2b9e967229e962967e19a7219e9a1a2be19ea20,0x50253928023c1381c649c08f04c07772601c312815dc94070c4a02582403ab92015dc90070c481018230b8c91815dc8c070c460238220abb9100e1888207042355921023b1080da0802e3240153920023b10011607c6e323e04761f092c0f01d5c7808ec3c10381d1b9c8e8155c7408ec3a11481c0b9c8e011d87006903603841b093c0d05ddc6807083401861a080c0c8dc6464070832027619092c0c05d5c60070830027618181c0b8dce45c07082e02761708a40b00e105800ec2c10381503ba8a80e105420b02817391402ba8a00e105024b02605751301c209805984c20b0241719121aac89011d04826d022173911023a0885160406e722004741001b308049603c08e81e03660f082c070dd643808e81c31680d0b8c8680e083424f01817770c01c106046183020701637390b01c105849d82c24b01403820a093b050c16024070412018409083b048c160206eb210038208013a040c5a01c07040e1078060b9c83055641808e40c1368051bac82811c81426cc0a1168040b9c82049e00c2eee06118603082c010dd640824ec0411680108c2008c1e0002eb2001368⟩
def b0600 := chunk m06 0 0 [50,0x4052,0x606b,8331,0x80a2,0xa0c4,0xe0dc,74,0x180fc,0x4020124]
def b0601 := chunk m06 10 30 [0x582413b,0x7026154,0x1e174,0x2a18b,0x2e103,0x2c1a3,0xc8341b4,0x381cb,0x3a1e4,0x3c134]
def b0602 := chunk m06 20 65 [0x4214c,283,0x4416b,0x50204,0x1285e224,0x15860244,0x58264,0x6427a,451,0x6a20c]
def b0603 := chunk m06 30 100 [0x6622b,0x1b87624b,0x1d07a284,0x7c29b,0x7e233,0x8423c,0x8626c,0x94273,602,650]
def b0604 := chunk m06 40 131 [0xa42a2]
def layer06 := b0600 ++ b0601 ++ b0602 ++ b0603 ++ b0604
def m07 : Layout := ⟨195,0x59fa8425275e3a775f677db675e4e681f265e6667a4a6863268dee68646696226427255e6a57a4e5863658df257a665923258662592465962e59a2255e724864e486664924a49632496464965df9a41f5e7e37a723866a3924e396363926639a323966239a4639a5de9e89986722964e2966629a4a29e8dd867e192721966a19a4e19a6619e921a2b9c967209e960,0x1c01464e008f06e07573702bb9b80e18d80aee6c038636011c1a81cdcd42aee6a038635080c1a05c64d00aee68038634009419954e4cc08ec660458320b8c99011d8c808b062047631092c1801d5cc008ec6010182f1b8c978155cbc08ec5e12382e02ab97011d8b860705a17192d0a9c96811d8b406905837392c023b1604520ac2eee5603842b00c31500e10a804ec541258290bab9480e10a404ec523018281b8c9400e10a004ec5012382701c213809d89c60704c038426003b1304060940eea4a038425002b12840e0902e324805752401c212049608c2eae4605752301c211805988c20704437392202ba9100e108804ac4411482102ba9080e108460b040355920023a1004da07c2e323e15391f023a0f85160786e323c04741e01b30f04960742eae3a04741d01b30e840e0706e723815571c023a0e00d987022903637391b023a0d811586c26903437391a023a0d0c9606408e832116619182c0c00e086024f02e17771701c10b846185c20302c37191601c10b049d85824b02a17571501c10a849d85460702837391401c10a049d85022902603821300c209841d84c60702417751201c109006104860b02237391101c108809d04464b020038210013a08045984060b01e03820f083b0784160382eb21c05730e01c107045a0342e321a35590d02390684da0302e721804720c0a2c058dce42c08e41613660b092c05011c82826cc141058091bac84811c82406c8123168080b8c84049e01c2eee0e118607081c030dce41824ec0c125805093b028c16010230808107604182c018dd640c24e80631680200c1010c1e0042e720215590109b4000dd640026cc001168⟩
def b0700 := chunk m07 0 0 [8315,0x4093,0x80b2,0xc0cb,0x18120f3,0x281410a,0x3816123,0x10143,0x1815a,0x1c174]
def b0701 := chunk m07 10 28 [0x1a193,0x80221ac,0x261c3,0x281dc,196,0x2a0eb,0xb840204,0xd04621c,0x3823c,0xd84e25c]
def b0702 := chunk m07 20 65 [0x44274,0xf852294,0x128542b4,0x4c2d4,0x582ea,0x1686220b,0x17868223,0x6e2fc,0x66315,0x60334]
def b0703 := chunk m07 30 102 [0x1b07434c,0x1c878364,0x7a383,0x7e243,0x8426d,0x7c28d,0x8a2ac,0x8c254,0x922cb,0x260a639b]
def b0704 := chunk m07 40 140 [0x278a83b4,0x280b63d4,0x2b8b83f3,0xb0403,0xbc31b,0xc035c,0x308ce3a3,0x320d03bc,0xca3db,0x350de3fa]
def b0705 := chunk m07 50 173 [0xda413,0x370e2423,940,0xe43e4,0xf03eb,0xf240b,0x10642a]
def layer07 := b0700 ++ b0701 ++ b0702 ++ b0703 ++ b0704 ++ b0705
def m08 : Layout := ⟨269,0x51ba83df6755b676db6759f26424a65e32675ee67dae65e46681ea6862268dde6424e55e36575f257db25426657a32589ae55e6257a465862e58dea592225961655e4e481f245e6647a4a4863248dee48646496224865df9241f9629f9a1df963da427235e6a37a4e3863638df237a663923238662392463962e39a223925de9a29e965999a3d95e722864e286662924a29632296462965dd9a41d9e8955e7e17a721866a1924e196361926619a321966219a4619a5dc9e897a2b5486720964e0966609a4a09e8db,0x9e04784e039ba7055dd38070c9a05774d01c32680861302aee9803864c080c25854652c08ec9604584a03aba5011d9240aae92047649091c2401cdd200aae90047648180c238dc651c0aae8e0476470894230d4e51808ec8c0348450b8ca2811d914087088371944023b22048e10c08ec861038420baba100e110804ec82038441013b20848e1002e6e80038440013b200c060fc6e327e03843f013b1f844a0f807087c00763d03ba9e80e10f400ac7a10183c03ba9e00e10f020707605753b01c21d84960e82eae7405753a01c21d00598e820307237193902ba9c80e10e404ac7212383802ba9c00e10e004ac7030383702ba9b80e10dc20ac6e3038360b9c9b015d4d807086c1148352a9c9a811d0d428b068171934023a1a05160cc08e866036633092c1905d5cc808e864036632080c188dc64c42aae6204743101b318848e0c02aae6004743001b3180c0e0bc6e325e35392f023a1781158bc26905c77392e023a1701158b862905a37192d023a168c960b06eae5804742c08b3160c0e0acee725604742b092b158c520a808e8543058290b9c94811d0a426905017772801c114046189c07044e127627092c1305d5c9807044c127626180c128dc649407044a127625091c1200e089024ec4830382301c111806108c20ec463018220bba9100e0888030844105622181c108dc6484070442027421192c100dd5c8007044002742008b3100c0e07cee723e03821f013a0f849587c62903c03821e013a0f1c1607407043a10761d081c0e00e087000e83830581b0b9c8d815cc6c07043612581a02b98d00e086822cc341058191aac8c811c86426d0301719180a9c8c011c86028b02e37191702390b84d985c24b02c17571602390b04d985820702a3739150aab8a811c85426cc2a1148141b9c8a011c85028ac281348131b9c89811c84c06c82632581202390900d904822cc243058111bac88811c84462d02012780f0bbb87846183c20301c37190e093b0704960342eae1a12760d181c060dce43024ec1811480b08c205841d82c60701417750a08c2050c160246e7212127409192c04049d02022cc1030580700c1038c1d81c60b00c3759060139030c5a01420f0081719041aac8204da00c2e72061458021b9c8104d980824b002136601082c000dd640026c8003168⟩
def b0800 := chunk m08 0 0 [0x40db,8442,0x1808113,0xa12a,0xc143,65,0x14163,0x381c18b,0x48201ab,0x58241c3]
def b0801 := chunk m08 10 26 [0x1a1e3,0x602a20b,0x22223,0x782c243,0x982e263,0x28283,0x30299,0x3416b,0xc83c2b4,0xe0422c4]
def b0802 := chunk m08 20 56 [0x482e4,0x40305,0x3a32c,0x1184e34c,0x13052364,0x54383,0x561a4,0x5c1bc,0x601db,0x5e203]
def b0803 := chunk m08 30 94 [0x1987a39b,0x1b0863bd,0x1908e3e5,0x1c896404,0x1d07e42d,0x1f09e44c,0x21092463,0x2289447c,0x230a249c,0x268a44bb]
def b0804 := chunk m08 40 134 [0x9c4cb,731,0xaa3a2,0x2b8be3c4,0x2a0c83ec,0x2c8d040b,0x2d0c24e4,0x2e8d64fd,0x2f0cc51c,0x310ce535]
def b0805 := chunk m08 50 171 [0xc6554,0x350de56b,0xda57b,0x370e2593,948,0x390f6434,0x3a8fc45c,0x3c8fe475,0xf4495,0x1044b3]
def b0806 := chunk m08 60 209 [1059,0x106444,0x10e4c2,0x11a5ac,0x451285cc,0x4812a5eb,0x489345fb,0x136522,0x4e93c53b,0x140573]
def b0807 := chunk m08 70 240 [0x14258b,0x14a5b4,0x511565d4,0x541585f3,0x152602,0x58166613,0x1685db,0x16e5e3,0x17060b,1561]
def layer08 := b0800 ++ b0801 ++ b0802 ++ b0803 ++ b0804 ++ b0805 ++ b0806 ++ b0807
def m09 : Layout := ⟨358,0x35b674db6751b263dee655ae66dae659ea65e22675de67d9e681d663df2555b256db254232571ae5424655e2e575ea57daa57a225899e5861658dd6559f24424a45e32475ee47dae45e46481ea4862248dde45e5df7a41f8629f8de5f921df9611f863da9619a424e35e36375f237db23426637a32389ae35e6237a463862e38dea392223961637a5de9229e9a11e86599923d9962599a1995e4e281f225e6627a4a2863228dee28646296222865dd9241d9629d9a1dd963d8965959a3d5427215e6a17a4e1863618df217a661923218662192461962e19a221925dc9a29c965979a3d79a5949e8915e720864e086660924a09632096460965db9a41b9e893,0x1940e2eca15776501c332015dd90070cc8010863023b3181161880e6ec4055762023b308155d8408ecc212186012abb0011d9806030be15195f023b2f810e17808ecbc12385d039bae811d9742030b837195c029bae011d9702250b617195b023b2d80ca1682e6eb403845a013b2c80e116404ecb212185801c22c009d9606030ae07755701c22b80159580eeaac038456001b2b04061542eaeaa05755501c22a80599500aeaa8038454012b2a048e14c2e6ea605755301c229809594c6030a437195202baa900e114804aca411285102baa880e114420aca230185003aaa8015d5400708a030384f0b8ca7815d53c07089e12384e02baa700e1138028c9c10384d0a8ca6811d13428b09817574c023a2600d992c2aae9604744b01b325848e1282e6e9415574a023a2500d99286030923719490aaba4811d12406cc921128483a9ca4011d12008ac901348471b8ca3811d11c08ac8e1438463b8ca3011d11808ac8c323845023a228115914607088047444192c218dd5d0c08e886116643180c211dc650808e884125642191c20811d10424ac82703840023a20041590060707e37393f02aa9f811d0fc62907c17193e0a9c9f011d0f826907a37393d023a1e80d18f422907817573c01c11e049d8ec07047612763b091c1d05cdce807047412763a180c1c8dc64e407047212763908941c00e08e00308701076370bba9b80e08dc03086e105637180c1b05dd4d807046c018436181c1a80e08d404e86a3258341bab9a00e08d004e868116634180c199dc64cc070466027433092b198c8e0c8070464027432092b191c0e0c4070462027431182b189c0e0c06e7260038230013a180c520bc07045e10762f080c1700e08b800e85c10562e181c1681dccb407045a10582c0b8c96015ccb007045812582b0bab95815ccac07045611662b081c150dce4a80ae65403822a092b1504520a40ae65203822900b2148c160a0aa72500472280a2c1385c649c08e44e14582602391304d989824b04a17572502391284d98942030483719240aab92011c89026cc481238230aab91811c88c26cc463038221b8c910d4e48808e44414562209a4109dce48408e44214562118a4100dc648008e440036420192c0f8dd5c7c08e43e03641f08b30f8c0e078ee723c04721e01b20f049587862903a04721d01b20e8c160706e723804721c022a0e0cd206c6e723604721b192c0d011c86862cc343058190bbb8c846186024ec301258170bab8b849d85c60302c371916093b0b048e05424ec2a30381408c20a041d85060302617751308c209841584c607024371912093a090c960446eae2212741108b3088c0e040ee7220127410092b080c5203c24e81e70580e00c1070c1d83860701a01820d083a069c160306e721802720c192c05809c82c62cc1630580a083b0504160242eb21205710908b4040d5642026d00e1719070a9c8385160186e320c136606092c0285d5c1426cc0a1038041b9c820555c1026cc081148031b9c81851580c26900437390209b2010c9600426c802116601182c000dd640006c4003168⟩
def b0900 := chunk m09 0 0 [0x417b,0x80a1a3,0x180e1bb,0x121db,0xc1fc,0x8223,0x4016243,0x501825b,0x1a27a,131]
def b0901 := chunk m09 10 30 [0x1c0a2,0x782e29b,0x88322b3,0x98382db,0x90402f3,0xb03a30a,0xc04432c,0xa84a354,0xd050373,0xd83e39c]
def b0902 := chunk m09 20 61 [0xf0563c3,0x1084c3da,0x1184e3f3,0x12058413,0x1485a432,0x54442,0x170662a3,0x1806c2bb,0x7445c,0x64473]
def b0903 := chunk m09 30 89 [0x1a87c48d,0x188864ad,0x1c08e4c4,0x1c8804e4,0x1e094505,0x1e88a52c,0x2088c54d,0x84574,0x2489c593,0x985a3]
def b0904 := chunk m09 40 131 [0x268a05bb,0xa4304,0xaa325,0xa234d,0xb036c,723,0x2c8ba394,0xb83bb,0xc65d4,0xbe340e85fc]
def b0905 := chunk m09 50 170 [0xc4358f461c,0xcc360fa63d,0x33902665,0x3790a683,0xe269c,0x380ec6bd,0x3a90e6d3,0xf86ec,0x3c90670c,0x3f90872b]
def b0906 := chunk m09 60 210 [0x4011273b,0x1144dc,0x1184fc,0x1205dc,0x46928603,0x11e4b148623,0x1244b950644,0x4995a66c,0x4c96268a,0x4d14c753]
def b0907 := chunk m09 70 244 [0x13a4f154764,0x5096677c,0x5116c794,0x14e7ad,0x5195e7cd,0x559607ec,0x1587fb,0x5a970813,0x172614,0x178634]
def b0908 := chunk m09 80 284 [0x17c6a4,0x5e9966c4,0x18a6e5,0x6099c705,0x6499e724,0x194734,0x1a46b4,0x1aa6cb,0x6d9c482b,0x6f1c6843]
def b0909 := chunk m09 90 323 [0x6f9d0853,1907,0x1d67b4,0x1d27d3,0x769e27f2,0x781e680b,0x7a1f6833,0x7b9f884b,0x7c20085b,0x20686a]
def b0910 := chunk m09 100 352 [2107,0x208863]
def layer09 := b0900 ++ b0901 ++ b0902 ++ b0903 ++ b0904 ++ b0905 ++ b0906 ++ b0907 ++ b0908 ++ b0909 ++ b0910
def m10 : Layout := ⟨452,0x25b6735ae64dae651aa63dde6559e66d9e659d667d76635b254db2539ae569ae53dea555aa56daa542225719e55e16575d657d9258976551b243dee455ae46dae459ea45e22475de47d9e481d644241f5e29f75e5f7da5f7a1df8999f8611f8dd1f5e3da81e1a8619a8dd9a9609a3df2355b236db234232371ae3424635e2e375ea37daa37a223899e3861638dd63425de7a29e89a5e9211e5e5997a3d9862598de1992199960d99a09959f22424a25e32275ee27dae25e46281ea2862228dde25e5dd7a41d8629d8de5d921dd9611d863d89619886595923d5962559a195963d2424e15e36175f217db21426617a32189ae15e6217a461862e18dea192221961617a5dc9229c9a11c86597923d7962579a197925949a254965919a3d15e4e081f205e6607a4a0863208dee08646096220865db9241b9629b9a1db963d6965939a3d39e88f,0x810abbc080e1a000e2f00255780023b3f8155dfc08ecfe11087e023b3f010e1f40e6efa04767c029bbe011d9f02430f605377b023b3d8c061e82a32f404767a01943c8dc65e408ecf21128780b8bbc00e11e004ecee038477013b3b84421d80eeaec038476001b3a81dd5d40708ea1018740b9bba015d5d00708e802567302bab980e11cc04ace612187202bab900e11c804ace430187102bab880e11c420ace007557002bab800e11c0206ce030186f02bab780e11bc2470dc17376e02bab700e11b8028cdc10186d1b8cb6815d5b40708da02366d089436055d5b00708d830386b023a3585161a82e6ed415576a023a3500d99a42aaed204746901b33484861a06aaed004746801b3340c0619c6a32ce047467022b33850e19808e8cc045666191c3285cdd9408e8ca045665180c321dc65902a6ec8047464022b320c4a18c6e32c6047463022b3184ca1886eaec404746208b330811d18424acc23238601b9bb0011d18024acc070185f3b8caf811d17c24acbe31285e023a2f04159786030ba07555d023a2e8c0e1706e32b805555c023a2e0c8e16c0aaab604745b08a32d8c0e1686a72b404745a09a42c85c656408e8b21438581b8cac011d160068cb0123857023a2b80d195c2070ac373956023a2b0c521542e6eaa038255093b2a00e095024eca812185301c129849d94c6030a417755201c129006114820aca217755101c1288061144206ca23018501baba800e094004e8a011664f01c127809d13c24ac9e32384e1b9ba700e093804e89c12564e380c269dc653407049a02744d092b268c4a13007049802744c182b261c0612c2eaa9603824b013a259c0e1286e329403824a013a250c8e12407049202744908a3248c0e12007049010764701c123801d11c20ac8e30184601c123001d11860708a07734501c122841591420708805734401c122049610c2eae8605734301c121845990c20308437194202b9a100e090824ac8412384102b9a080e090424ac8230384002b9a000e090002c880105640181c1f8dce4fc0ae67e03823f012a1f8c520f80ae67c03823e182c1e85464f408e47a14583c0bab9e011c8f026cc7615573b02391d84d98ec24707417373a0aab9d011c8e826cc743018391b8c9c8555ce408e47213663908941c1d4e4e008e47014563809a41b8dc64dc08e46e1456370a1c1b1dc64d808e46c145636191c1a811c8d428ac6a30383402391a00d90d064b06637573302391980d90cc22cc663018323b8c99011c8c806c864125632191c18811c8c406c862125631381c18011c8c006c860105630181c178dce4bc2aaa5e04722f01b2178c520b86e325c35392e02391701150b866905a77392d02391681150b4268c5a31482c1b8c96011c8b064b05637572b0239158c598ac60705477392a0239150c958a862905204722908b2149c160a02e725004722809a41385d5c9c24ec4c127626091c1285cdc9424ec4a3018241b8c92049d890225046118423083b1105dd488230844105622180c1085dd484230842303820093a100c9607c6eae3e12741f08b30f8c06078ee323c12741e092b0f0c8e07424e83a12561d381c0e049d07060ac3870381b1b9c8d849d06c62903401821a183b0d0c06064030432107419182b0c9c0e0602ee630018218182c0b8dc645c04e42e3258161bab8b009c85862cc2c3038153b9c8a809c85464ac2a31481401390a0459050e0b026107613081c09041d04860b02217391102b88884960400ae220116610082c07954e43c28b01c17190e0a2c0684d983424b01817570c09b306040602c6e321615570b09b305848e0282aae1413660a181c048dc64246a721214560909a4041dce42028ac103148071b8c8384d901c64b00c37570609b203045981860700a77390509b2028495814629008136404182c018dce40c28a8063348021b9c8100d880864b00203620118b3008c160006eb2003168⟩
def b1000 := chunk m10 0 0 [0x40ea,0x80c27b,0x181028b,0x162ab,0xa2ca,0x381c2ec,0x2024314,0x482a333,0x501e353,0x602e374]
def b1001 := chunk m10 10 31 [0x682639b,0x80283bc,0x223e3,0xb034402,0x30412,0xc83642a,0x3811b,0x3c12b,0x4014a,0x3e162]
def b1002 := chunk m10 20 57 [0x1105c44b,0x1206246c,0x1086a494,0x130704b3,0x504d3,0x4e158784fc,0x15080513,0x6052b,0x5a1a07a553,0x5e1b084573]
def b1003 := chunk m10 30 90 [0x641b888594,0x1988e5bc,0x1c8945da,0x765f3,0x1d07e61c,0x1f09663a,0x86653,0x20890673,0x22892692,0x230986a2]
def b1004 := chunk m10 40 119 [675,0x270b0453,0x280b8474,0x268c249c,0x290ca4bb,0x298d26c5,0x2b0da6dd,0xb66fd,0x2b8c0724,0xb4318e473c]
def b1005 := chunk m10 50 159 [0xbc320ec755,0x2f8f6775,0x338fe78b,0x340e87a3,0xd6360f07bc,0x379027dc,0x381087fc,0xea81d,0x388fa845,0x3c8fc86c]
def b1006 := chunk m10 60 201 [0xf4883,0x4190c89b,0x1104db,0x118525,0x4392254d,0x4592856c,0x4792a58d,0x1205b5,0x1305d3,0x1324f4]
def b1007 := chunk m10 70 241 [0x13a5eb,0x4e142614,0x140632,0x519588bc,0x531608d4,0x5417e8f4,0x14e5a98891c,0x5799293d,0x1565c19a965,0x1665c9a298c]
def b1008 := chunk m10 80 280 [0x5a1a69a4,0x5e1829cd,0x6018a9e4,0x6419ea03,0x659a0a1b,0x661aaa2b,0x1ae703,0x1ac79b,0x6c9b47b4,0x1b87d3]
def b1009 := chunk m10 90 315 [0x1ba7f3,0x6f1cc8c4,0x709d28dc,0x1c68fb,0x711da923,0x74204944,0x1ca77a0e96c,0x1d678218993,0x7621e9ab,0x1f2a44]
def b1010 := chunk m10 100 350 [0x7aa08a5d,0x79212a7c,0x1f07ea1ca93,0x1f880224aa4,0x80a14abc,0x82a16ad4,0x83222ae4,0x228b02,0x22c903,0x232935]
def b1011 := chunk m10 110 388 [0x22a95d,0x238983,0x8ea449d5,0x90a669eb,0x92a5c9fc,0x94a5ea14,0x9526ca24,2499,0x26e9db,0x282b13]
def b1012 := chunk m10 120 425 [0x9f28cb23,0x28ea63,0x292a9b,0xa52a0ac3,0xa6aa2adb,0x29caea,0x2aaafa,0x2b2b1b,0xab2bcb2b,0x2c2b32]
def layer10 := b1000 ++ b1001 ++ b1002 ++ b1003 ++ b1004 ++ b1005 ++ b1006 ++ b1007 ++ b1008 ++ b1009 ++ b1010 ++ b1011 ++ b1012
def m11 : Layout := ⟨545,0x25ae6359e64d9e651926557666d76625b2531ae535aa54daa5399e5699e53dd65559256d925717657d5a535ae44dae451aa43dde4559e46d9e459d647d7643de5f55a5f6da5f421df7199f5e11f75d1f7d8df8971f59e1a5e19a75d9a7d95a81cda8609a8dc9a35b234db2339ae369ae33dea355aa36daa342223719e35e16375d637d923897634229e71a5e7a11e898de423d95e25975e197da197a19989959860d98dcd9920999605951b223dee255ae26dae259ea25e22275de27d9e281d624241d5e29d75e5d7da5d7a1dd8999d8611d8dd1d5e3d881e18861988dd98960985e5957a3d5862558de1592195960d59a095863d2961923df2155b216db214232171ae1424615e2e175ea17daa17a221899e1861618dd61425dc7a29c89a5c9211c5e5977a3d7862578de1792197960d79a0977a594922549a0d486591923d1962519a19159f20424a05e32075ee07dae05e46081ea0862208dde05e5db7a41b8629b8de5b921db9611b863d69619686593923d3962539a193963d09658f9a3cf,0x132255799023b4c01c5e600a6f30047697029bcb811da5c22112c047696020c4a811da54243128047694080c4980e124c04ed2407759201c2490005a442e2f2205759101c2488095a400aeb20038490012b48044223c0eab1e05758f01c247840da380eab1c05758e01c2470c062342e6f1a05758d01c2468051a300aeb1803848c011b46048622c0aeb1603848b011b458c062282aeb1403848a081b450c062242e331205758901c244844a2202e2f10355788023a4400d9a1c2aaf0e04748701b343844221808e90c0456860a1c4285cde1408e90a0456840a9bc2011d21008ad083218830a9bc1811d20c08ad067018821a8cc1011d20808ad041328813b8cc0811d20408ad023128801b9bc0011d20024acfe04747f092b3f8c861f808e8fc12567e380c3e811d1f420acf807557c023a3e040d9f06030f605557b023a3d8c8e1e86e6ef405557a023a3d04519e86030f277197902aabc811d1e4246cf231287802aabc011d1e0e070ee151977023a3b850e1d808e8ec034676091c3a85cddd408e8ea034675080c3a0dc65d02a6ee804747401a33a044a1cc6e32e6047473021b3984ca1c86e32e4047472191c38811d1c4228ce23038700b8bb800e09c024ecde03826f093b3784421b82eeadc03826e00c237040d9b42eeada03826d00c2368c061b06e6ed803826c013a3604959ac0704d602746b092b358c861a80704d402746a092b351c061a40704d2027469182b3405d55a00704d0027468181b341c0619c0704ce027467191c330dcdd980704cc02746608a3330c06194ee32ca038265013a32848d9946250c8038264013a321c0e18c0704c6007463082b3100e098800e8c4103662180c3081dcd840704c2105661080c3001dcd800704c0005460181c2f85d5d7c0ae6be03825f08b32f015cd780704bc12565e091c2e85cdd740ae6ba03825d092b2e8c061706e32b805735c01c12e04959702250b605735b01c12d805916c20acb630185a0baaad015cd680704b401645a181c2c8dc65640ae6b2038259012a2c8c8e1600ae6b0038258012a2c04519606070ae05735701c12b8c1595c6070ac17395602b9ab00e09582290aa0472550a2c2a05cdd502aaea804725409b3298555d4c08e4a6136653090c290d55d4808e4a4136652180c288d4654408e4a21456510a1c28011c94028aca032384f0b9ba7811c93c28ac9e30184e3b8ca7054dd3808e49c14564e1894268dc653408e49a14564d0994260dd5d3008e49803644c08b325811c92c06c89612564b191c250dcdd2808e49403644a092b251c06124ee329204724901b224849592462509004724801b224041592060308e17554702392380d911c60708c3719460aaaa3011c91806c88c3238450aaaa2811c91406c88a114645181c221d4e51008e48804544419a4218dc650c08e4860454431a1c211dc650808e48404544209a3210c8e10408e48204544109a3208c0e100ee7280047240022a201c520fc08e47e32583e1bab9f011c8f862cc7c30183d3b8c9e811c8f464ac7a32383c02391e0c958f0e0707604723b08b21d8c158ece0707477393a02391d04950e8e29072047239182c1c05c64e02a727004723809a41b8dce4dc08e46e13463708a41b05cdcd824ec6a127635090c1a049d8d060306617753308c21984158c82eea64118432081b190c060c46eae6212743108b318049d0c024ac6032382f1b9b97849d0bc24ac5e70182e3b8c97049d0b824ac5c31282d093a168c158b4e0305817552c093a161c0e0ac6e325612742b191c15049d0a8228c5430382900c1148c1d8a0030450107428182b141c0609c03044e107427381c1305dcc9803044c305626181c12809c89464b0483757240139120c598906030467719230139118c9588c647044027222192b111c0e08404e442116421182b109c0e080ee7240027220092a101c5207c04e43e70581e083b0f040607420e83a10561d181c0e001c87060b03617191b02b88d84960682eae3405711a08b30d040e0646e7232057119092b0c84520600ae230116418182c0b854645c28b02c17571609b30a8555c5426cc2a1238140b9b8a0555c5026cc283018131b8c898555c4c26cc261128123a9c8905158482690223719110a2b08850e040ee3220145610191c07851583c60701c13640e192c068dd5c3426c81a11660d180c061dc643026c81812560c191c0584d902c24ac1670380a09b20504158286070123739090aaa8484d90246290103719081a9c84051502066900e7739070a2a0384d181c62900c37190601b1030c960146eae0a03620518b3028c0e010ee7208036204192b020c5200c06c406116403382c010dce40808a4043348011b9c808c9600062cc003058⟩
def b1100 := chunk m11 0 0 [0x80a192,0x100e1a2,0x143cb,0x201a3eb,0x3020404,0x1828424,0x402e43b,0x4834464,0x583a484,0x1e4ac]
def b1101 := chunk m11 10 33 [0x60264db,0x1c0a8424fb,0x220b04851c,0x9050544,0xc056562,0xc84457a,0x360e04a593,0xf0585b3,0xf85c5d3,0x465f4]
def b1102 := chunk m11 20 64 [0x1005261c,0x13054643,0x4e65a,0x1685e672,0x621e3,0x661fc,0x6021c,0x6a233,0x6e24a,0x1b072273]
def b1103 := chunk m11 30 94 [0x7028a,0x1d89468a,0x1f0a66ac,0x74210ae6dc,0x7a220b46fb,0x80228ba71c,0x208c2744,0x238c8762,0x2409a784,0x260cc7a3]
def b1104 := chunk m11 40 126 [0x96280d47c4,0x278da7d2,0x290b27f3,0x2a0b880b,0x2b0ce82b,0xaa300d6853,0x2d8de874,0xb0310e489c,0xbc318ea8c3,0x2f8ec8db]
def b1105 := chunk m11 50 158 [0x328d2904,0x340d8923,0x370e6942,0x380e895a,0x388ee96a,0xf045c,0xf447c,0xf8692,0x3f9286b4,0xf6419346e4]
def b1106 := chunk m11 60 189 [0xfc4293c703,0x10243144724,0x4114e74c,0x4415676a,0x4512c984,0x4495c9a4,0x11a471629bd,0x4896a9d4,0x491729ec,0x4993aa0d]
def b1107 := chunk m11 70 228 [0x4b942a25,0x132a44,0x4c14ca64,0x5017aa7d,0x13854984a9d,0x1485518eabc,0x52994acc,0x168aec,0x5817eb0d,0x56988b34]
def b1108 := chunk m11 80 272 [0x1665c192b53,0x16e5d99ab6c,0x5e18ab8c,0x6018cbac,0x60998bc4,0x19ebe2,1700,0x681b478c,0x699bc7ed,0x6b9c4805]
def b1109 := chunk m11 90 311 [0x1b2825,0x6c1ce84d,0x1c286d,0x6e9d4895,0x729d68bc,0x1cc8d4,0x1de79c,0x1dc7bc,0x791ec8fc,0x7a9f291b]
def b1110 := chunk m11 100 354 [0x7e20cbf3,0x7fa18c15,0x7da22c3d,0x8122cc5b,0x20684242c7d,0x20e8ca4ac9b,0x2168a24ecbc,0x21e8aa54cdc,0x2208e258cf4,0x23cd14]
def b1111 := chunk m11 110 394 [0x8ea44d2c,0x252d4b,0x9325cd5b,0x97a66a13,0x98a6ca2b,0x272ae4,0x26ab05,0x264b2c,0x9c278b4b,0x9da7cb63]
def b1112 := chunk m11 120 429 [0xa0292bfb,0xa1a9cc1d,0x9faa4c45,0xa32acc63,0xa3a96c84,0xa52b0ca2,0x29aaa2e0cc3,0x2a0aaae8ce3,0x2a2ad2eecfb,0xadac4d74]
def b1113 := chunk m11 130 464 [0xaf2d6d8c,0x2beb3ae4da4,0x2c6b42ecdbc,0xb22f2dcb,0xb72f6de3,0x2e6df4,0xb7af4e04,3084,0xbeb0cc8c,0xc0312cb4]
def b1114 := chunk m11 140 502 [0xc2314cd4,0x30acec,0x31cd1c,0xc6b24d34,0x332d44,0xcab40d54,0x342d23,0xd3b58e1a,0x35adaa,0xd7b60dc2]
def b1115 := chunk m11 150 535 [0x364dda,0x36cdfb,0xd9b74e0b,0xdeb84e22]
def layer11 := b1100 ++ b1101 ++ b1102 ++ b1103 ++ b1104 ++ b1105 ++ b1106 ++ b1107 ++ b1108 ++ b1109 ++ b1110 ++ b1111 ++ b1112 ++ b1113 ++ b1114 ++ b1115
def m12 : Layout := ⟨636,0x259e6357664d766515a619ae525aa5319e5359254d9253976569765555a56d5a525ae4359e44d9e451924557646d76435a5f4da5f3999f6999f3dd1f558df6d8df7171f7d55f51a1a3dd9a5595a6d95a59cda7d6da5e09a75c9a7d85a8969a81c5a25b2331ae335aa34daa3399e3699e33dd63559236d923717637d5a339a5e69a5e4211e718de8955e3de1955a196da1942199719595e0d975cd97d899896d97a09989859860598dc5935ae24dae251aa23dde2559e26d9e259d627d7623de5d55a5d6da5d421dd7199d5e11d75d1d7d8dd8971d59e185e19875d987d95881cd8860988dc98423d55e25575e157da157a19589955860d58dcd592095960555e3d281e12861928dd929609235b214db2139ae169ae13dea155aa16daa142221719e15e16175d617d921897614229c71a5c7a11c898dc423d75e25775e177da177a19789957860d78dcd79209796057425947a25489a14920d49a0545e5917a3d1862518de1192191960d19a09151b203dee055ae06dae059ea05e22075de07d9e081d604241b5e29b75e5b7da5b7a1db8999b8611b8dd1b5e3d681e16861968dd96960965e5937a3d3862538de1392193960d39a093863d0961908658f923cf9624f9a18f963ce,0xb5129bda811dad00e2f680476b3028bd9811dacc2211640476b201845881dd6c40709600575b001c2580095abc0eab5e0575af01c2578405ab82e2f5c0575ae01c257008dab40aeb5a0384ad011b5684422b02aeb580384ac081b5581cd6ac2aeb560384ab180c55015d6a80709541218a902bad480e12a4024d521018a81aabd4011d2a006cd4e1717a70a9bd3811d29c08ad4c1537a6023a530115a9862114a0474a5022b52850629008e9480456a4190c51811d28c08ad463018a21b8bd1011d28824ad420474a1092b508c422800eab400474a0081b4f81d567c08e93e30189e1b9bcf015567808e93c11469d02aace811d274246d3a32189c02aace011d270246d3870189b02aacd811d26c606d3670189a1b8ccd015566808e934312899023a4c850e2602e6f3004749801a34b854de5c08e92e034697090c4b054de5808e92c034696180c4a8d4665408e92a04369509944a1dc665008e928043694189449811d24c647124373792023a490451a48603122771991023a48848da44625120047490181c4785c663c08e91e13288e01c147049da342eeb1a03828d00c2468405a306e2f1803828c013a460495a2c07051602748b092b458c422282eab1403828a013a450c0da242eab12038289013a449c062206e6f10038288013a440451a1c07050e027487091b438c8621807050c027486091b431c0621407050a027485181b429c062106e3308038284013a420c4a20c070506007483081b4100e0a0800e90430188103b9c080e0a0420ad0007738001c1400015200206d0030187f03b9bf80e09fc2070fc17377e02b9bf00e09f824acfa05737d01c13e84959f42430f805737c01c13e04959f06030f605737b01c13d80591ec20acf417557a02b9bd00e09e802c8f410367a180c3c815cde40704f2025479191c3c0dcdde00ae6f0038278012a3c04519e06030ee77197702b9bb80e09dc04a8ee12367718943b015cdd80704ec025476381c3a815cdd40704ea305675180c3a015cdd00704e8105474381c3985c65cc0ae6e6038273091c39015cdc80704e4114672081c3885c5dc46aaee204727109b3380555dc008e4e0136670088437811c9bc28acde14386e0b9bb7011c9b828acda15376d02393685159b46430d815376c02393605159b0e030d635196b02393585159ac2650d477196a02393505159a86250d237376902393480d91a424acd004726801b23404959a06430ce04726701b233849599ce030cc04726601b23304159942eaaca04726501b232840d9946030c815556402393200d91906470c63737630aaab1811c98c06c8c6114663180c311dc65882aaac404726201b231048d9886250c215556102393080d9184e070c035196002393001151806870be04725f022a2f84d197c6470bc37375e02392f0115178268cbc30185d3b8cae8d4dd7408e4ba04545d09a32e8c4a170ee32b804725c022a2e050d9706650b677195b02392d811516ce470b404725a022a2d0c51968e070b237575902392c8c5996008e4b0325658191c2b8dcdd5c08e4ae325657380c2b1dc655808e4ac32565618942a811c95422c8aa305655380c2a0dd555008e4a8116454381c299dc654c08e4a6125453391c29011c94824a8a4314652381c28811c94460aca23038501b9ca80154d4008e4a031484f1a9ca7811c93c26909c17194e023927050e1346e329a04724d09a326848e13008e49813464c081c258dce52c08e49603444b18a42505c5d2824ec9212764908842405dd5202308901036470bbaa3846111c60308c373746093a23049591424e88a125645190c22049d11024ac88701843093a218c159082eaa84127442181b211c0610424e8823238401b9ba0049d100228c8030183f3b8c9f849d0fc246c7e31283e093a1f1c0e0f403047a10743d182b1e00608f020e87830363c380c1d85dccec03047630563b180c1d05dcce803047410543a381c1c8dd5ce404e47231663801391c0c958e064706e37373701391b8c958dce0306c77193601391b0c958d862506a02723508b21a8c158d4e0306837553401391a04590d0e0706677193301391984950cce47064027232092a190c518c8e07062027231382b189c0e0c06e726002723018a417841d8b820e85c10562e180c16841d0b460705800722c182b160c0e0ac0ee25610582a02b89504960a42eae5205712908b31484060a06e3250057128092b14048e09c0ae24e125627181c13015c49822c84c105626181c128dce4940ae24a12542518a412015c49002c4483058230a2c1105cdc882aae441366210aab9084d988424304035572009b3100c0607c6a323e14561f0a1c0f051587864703a17371d0a2b0e8c06070ee323815371c0a2b0e0c4a06c6e323614561b09940d0dd5c6826c83411661909b20c849586464703037371809b20c0495860e0302e77191709b20b849585c62502c136416082b0b0c060542eaa2a136415181c0a0dc64502aaa28136414191c09855544c26c826114613181c091d4e44828a8243348111b8c8885150446870207719100a2a0804d184064701e14540f09a3078c0e038ee721c14540e38a40680d883464b01837570c01b1060c5983060301677190b01b1058c9582c64701403620a192b051c0e02406c412116409182b049c0e020ee7210036208092a041c5201c06c40e3058061b8c830d4e41808a40c3348053b9c828114814668c0a3148041b8c820c9600c6eae06316603181c011dce40864ac0431480118b2009c160002e72001348⟩
def b1200 := chunk m12 0 0 [50,0x1014272,0x181a28b,0x8222ab,0x20282c2,0x2830574,0x383658c,0x125aa,0x603e5c4,0x10080485ec]
def b1201 := chunk m12 10 30 [0x160904e603,0x1c0985461c,0x785c63c,0xa862652,0xb84066b,0xb066693,0x320d06a6b4,0xe0706d3,0xe8766f3,0xf04c71c]
def b1202 := chunk m12 20 63 [0x1085273c,0x46763,0x1105a78b,0x1407c7ac,0x4a178847d4,0x561808c7fb,0x16090813,0x6e833,0x1a07e854,0x1908687b]
def b1203 := chunk m12 30 97 [0x6c1d08e89a,0x721e0948b3,0x1e8888d3,0x2008a8f3,0x2089290b,0x96929,0x9a313,0xa032c,0x260a8354,0x278ac36b]
def b1204 := chunk m12 40 126 [0x290ae384,0xa63a4,0xb23ba,730,0x2d0bc3d3,0xba3f2,0x2e0c0413,0xbe421,0xc893b,0xc2348f6963]
def b1205 := chunk m12 50 153 [0xc63610e98c,0xcc379129ac,0x341189d4,0xce39920a04,0x37126a24,0xd63a92ea4c,0xe23b136a73,0x3913aa8b,0x3c8faab4,0x3c102ad4]
def b1206 := chunk m12 60 191 [0xf840142afc,0xfe41948b13,0x4311ab2a,0x44124b4c,0x4292cb74,0x45134b92,0x11647944bb4,0x11c4e14abd2,0x1224c14ebf3,0x1284c952c13]
def b1207 := chunk m12 70 222 [0x12a4f154c2b,0x140c4b,0x4f946c6b,0x150c8a,0x53156c9a,0x15a664,0x15868b,0x579606ac,0x1646cb,0x1666eb]
def b1208 := chunk m12 80 252 [0x16e944,0x5a17896b,0x16c5f9c4994,0x172611cc9b4,0x5d9d69dc,0x174631e0a0c,0x609e8a2c,0x17c641f2a54,0x188649fca7b,0x62a02a93]
def b1209 := chunk m12 90 289 [0x196681c8cbc,0x19c6a1d0ccc,0x6c20aced,0x69a12d0e,0x67a1cd35,0x1ae6e224d54,0x1b66fa2ad64,0x709dad7c,0x729e6d9e,0x701f0dc6]
def b1210 := chunk m12 100 337 [0x749fade4,0x751dee05,0x77200e1b,0x1e47da32e34,0x1ec7e23ae4c,0x1ee81a40e5c,0x82216e7c,0x83a28e9c,0x21088236ebc,0x21888a3eedc]
def b1211 := chunk m12 110 377 [0x86a44ef3,0x8ba48f13,0x238f2c,0x8c246f44,0x24c984,0x2529a4,0x95a72abc,0x9527eadc,0x97a78b24,0x99a86b46]
def b1212 := chunk m12 120 417 [0x97290b6e,0x9ba9ab8c,0x9c27cbae,0x9eaa0bcc,0xa1296bec,0xa3298c0c,0xa3aa6c24,2731,0xaa2b2af5,0x2b0b0b]
def b1213 := chunk m12 130 460 [0x2bac43,0xae2c0c63,0x2cef64,0x2c6b62eef8c,0x2ccb7af8fac,0x2d4b8300fcc,0xb5b06fe4,0xba315004,0x2e6bc31d024,0xbfb2104c]
def b1214 := chunk m12 140 498 [0x2f6c3325064,0xc3b17084,0xc7b2909a,3299,0x32cd82,0xcc340da4,0xcab4adcc,0xcd352dea,0xcdb44e74,0xcf356e94]
def b1215 := chunk m12 150 531 [0xcfb4eeb4,0xd1b50ed4,0x348eeb,0x35af0a,0x364f6c,0x35cdbb82f94,0x362dd38afb4,0x36addb90fd4,0xdb394fec,0x37f00b]
def b1216 := chunk m12 160 567 [0xdf38502b,0xe3bc9053,0x388e63cf06b,0xe6bb10ab,0x3a0e8bb90bb,0xea3c10cb,0xecbcd0dc,0x3aaefbd30ec,0xf1bd5103,0x3d6fa4]
def b1217 := chunk m12 170 600 [0x3dcfc3,0x3e1014,0xf7bf7033,0x3ef044,0xf9bfd05c,0xffc0708c,0x103c1d093,4218,4290,0x42d0e3]
def b1218 := chunk m12 180 632 [0x4290f2,0x10d43f10a]
def layer12 := b1200 ++ b1201 ++ b1202 ++ b1203 ++ b1204 ++ b1205 ++ b1206 ++ b1207 ++ b1208 ++ b1209 ++ b1210 ++ b1211 ++ b1212 ++ b1213 ++ b1214 ++ b1215 ++ b1216 ++ b1217 ++ b1218
def m13 : Layout := ⟨711,0x2576649166199e52592531765355a54d5a565165259e4357644d764515a425a5f3199f358df4d8df3971f6971f5555f6d55f3595a4d95a5189a556da6d6da3dc9a5585a6d85a7169a7d4da59c5a7d65a19ae325aa3319e3359234d9233976369763555a36d5a331a5e398de698de7155e35a194da1939959699593dcd9558996d899716d97d5194209971859894d95e05975c597d8198965925ae2359e24d9e251922557626d76235a5d4da5d3999d6999d3dd1d558dd6d8dd7171d7d55d51a183dd98559586d95859cd87d6d85e09875c987d8588969881c583de1555a156da1542195719555e0d575cd57d895896d57a09589855860558dc5559e125e19275d927d95281cd2860928dc929600d25b2131ae135aa14daa1399e1699e13dd61559216d921717617d5a139a5c69a5c4211c718dc8955c3de1755a176da1742197719575e0d775cd77d897896d77a09789857860578dc574225471a147a0d48989492054423d15e25175e117da117a19189951860d18dcd192091960519a00c35ae04dae051aa03dde0559e06d9e059d607d7603de5b55a5b6da5b421db7199b5e11b75d1b7d8db8971b59e165e19675d967d95681cd6860968dc96423d35e25375e137da137a19389953860d38dcd392093960535e3d081e10861908dd90960905e58f7a3cf8624f8de0f9218f960cf9a08f863ce9618e,0x640145f2008ed8e0476c708846301d57180aeb8c0384c502bae280e1314046d880735c40abae200e1310202d861717c302bae180e130c024d840575c201c2610085b082211821575c101c2608c06300aa6f800474c0022b5f85c5efc08e97e0456be0a8bdf011d2f808ad7c3108bd023a5e8115af42611780474bc092b5d81d56ec08e9761016ba1b8bdd01556e808e9741236b902aadc811d2e4246d723108b802aadc011d2e0606d6e0735b702aadb811d2dce0316c0555b6023a5b0c862d40aab6a0474b508935a8c062d02e2f681537b4023a5a00d1acc2a6f660474b301a35984422c808e9640436b20a0c58811d2c4086d623218b0023a58010dac060315e3737af023a578451ab808e95c1236ae190c56811d2b4246d5a7018ac023a56040dab06031563719ab029ad5811d2ac6251541519aa023a5504ca2a46e33520474a9019354844a2a02eeb500382a800c25380e0a9c04e94e1256a60baad300e0a9804e94c3016a51b8bd280e0a9404e94a1236a401c152009d290246d483108a301c151809d28c606d441735a201c151009d288e031420382a1013a508c862800705400274a00893500c0627c07053e00749f080b4f01dce7807053c00549e081b4e81dce7407053a00549d180c4e01dce7007053810369c080c4d85c5e6c0ae73603829b092b4d015ce6807053412569a08844c85d56640ae73203829900b24c840da602eab3005739801c14c005926060312e37379702b9cb80e0a5c04a92e11469602b9cb00e0a5804a92c123696190c4a815ce5407052a025495091b4a9c062500ae728038294012a4a0c0da50e0312637199302b9c980e0a4c04a92631289202b9c900e0a4860ad2205739101c1488415244606d2270189003a9c8015ce4007052030388f02b9c780e0a3c24711c17378e02b9c700e0a38228d1c10188d1b8cc6815ce3407051a12368d089446015ce3007051801448c181c458d55e2c08e51613668a0b8bc5054de2808e5141456890a9bc4811ca2428ad123108880239440515a2028310e0472870a2b438c8621808e50c145686180c428dc5e1408e50a036485092b42011ca1006c90812568418844185d560c08e506036483081b4105d560808e504036482180c408dcde042aab0204728101b2408451a002aab0004728001b240048da006430fe15557f02393f80d91fc246cfe70187e0aaabf011c9f806c8fc30367e380c3e8dc65f42aaafa04727d01b23e8c4a1f008e4f804547c1a1c3d8dcddec08e4f604547b09a33d0d4dde808e4f404547a09a33d0c861e46a6ef2047279022a3c84d19e4e030f075197802393c01151e0286cf03328777b8cbb811c9dc08a8ee14367738943b011c9d808a8ec7238753b9bba811c9d408a8ea314675380c3a3dc65d008e4e8045474191b3a1c4a1cc08e4e6045473381c390dc65c808e4e40454721994388dcddc408e4e23256700239380c959c06430de04726f192b379c061b808e4dc11646e182b368dd55b408e4da11646d181b369c061b008e4d812546c391c359dcddac08e4d612546b18a3359c061a9ee32d404726a092a350c8d9a8e250d2047269092a34bc0e1a008e4d0305668180c33811c99c20a8ce7038661b8cb30154d9808e4cc32386502a9b2811c994628cca3038640a8cb2011c9902870c604726309a331848e1882e6ec404726209a33104061846e32c215376102393084d19842250c0371960023930050d9802650be37195f02392f80d117c6470bc04725e01a22f04519786070ba37395d02392e8c5217024ecb617755b08c22d84059686e2eb412745a092b2c849d16424acb23108580baaac049d160606cae175557093a2b9c061586e6eac12745608a32a849d154246caa321854093a2a048d950e030a6127453181b299c061486e32a4127452189428806094420e8a230365000c128041d140e0309e17734f00c1278c159382ee69c01824e082a270c0d938e0309a17734d00c1268c0e1306e6e9802724c192b25809c92c64ac9632184a0139250c95928e0309202724908b2248c159206eaa9002724808b2240c0d920e0308e027247092a239c8e118ee6e8c027246092a230c51918e0308af719450139228495114646c8a7128440139220495111e07086027243382b219c0610804e484305442781c208dc650404e4823238400139200c5190060707e10743f082b1f041d0f8206c7c30183d00391e8c158f460307800723c082a1e1c0e0ec0ee27610563b081c1d05d5ce80ae27411663902b89c84958e424707017373802b89c04958e060306e37193702b89b84958dc22506c05713608b21b04158d860306a17553502b89a84590d460706837193402b89a04950d0647066057133092a1984518cc60706405713200b1190c158c860706237393102b89880948c4629060057130182c1785c5cbc6aae5e13662e0aab9704d98b822105a14562d0a1c1605cdcb028ac5615372b0a2b158c860a82a6e5414562a380c148d464a428ac521328283b8c9405158a062504e37372709b213849589826c84c125626190c1284d909424ac4a70182409b212041588c2eaa46136423081b118c060882aaa44136422191c108dcdc842aaa4213642108a3108c06080ee324015552009b210048d88062503e15551f09b20f9c0e0786a323c14541e1a1c0e8515074268c3a32381c1b9b8e0515070268c3830181b3b8c8d8d4dc6c28a83613461b18940d1dc646828a83414361a19940c9dc646428a8327238180a2a0c0c51860e0702e37571701b10b8c5985806c42c325616191c0a8dcdc5406c42a325615380c0a1dc645006c42832561418940980d884c22c826305613380c090dd544806c424116412381c089dc644406c422125411391c0800d884024a820314610381c0780d883c60ac1e30380e1b9c870554c3806c41c31480d3a9c86811483466901837190c0229060d0e02cee321604520b19a3058c8e02808a41433460a181c049dce42408a41213440938a4040c9601c6eae0e316607180c031dc641864ac0c323805192b029c0e01062c808305604381c019dce40c64a80671480208b1011c160042e320215390109a4000dce400268c001148⟩
def b1300 := chunk m13 0 0 [8315,0x4093,0x202c39a,0x30323b3,0x60483c3db,0xa050423f2,0xe0584840b,0x405042b,0x6056441,0x705a774]
def b1301 := chunk m13 10 27 [0x6862793,0x20088687ac,0x986e7c3,0xa0747db,0x307f4,0xa83a81b,0x2e1007c83c,0x3411882854,0xe08a874,0x361389289c]
def b1302 := chunk m13 20 63 [0x110988b4,0x3e148a08d4,0x4a150a88f3,0x130ac903,0x581807e92b,0x5c19884943,0x1b0b296c,0x190b8995,0x178c09c4,0x6a1c8c69eb]
def b1303 := chunk m13 30 99 [0x701d8caa03,0x1e88ca23,0x20096a4d,0x1e09ea7d,0x218a6aa3,0x22090acc,0x238aaaea,0x94288d0b0b,0x9a290d6b2b,0x9c2b8dab43]
def b1304 := chunk m13 40 133 [0x2c0bab63,0x2d0c8b83,0xb6308d2ba3,0xbc310d8bc3,0x2f8dcbda,0x330e0bfa,0xd4c13,0x338dec2b,0xe4452,0xea4ac]
def b1305 := chunk m13 50 161 [0x388f44cc,0x3a0fa4ec,0x3b900504,0xf2524,0x3c10854c,0xfe564,0x3e10c584,0x4110e5a3,0x1065b3,0x11246b]
def b1306 := chunk m13 60 198 [0x4611e5d3,0x459245f3,0x4712261b,0x48126632,0x4a138c53,0x4b13ec6b,0x13051976c93,0x12e5417ecb3,0x13652990cd3,0x13c55996cfd]
def b1307 := chunk m13 70 229 [0x1345799ed2d,0x142599a4d53,0x144539aad7d,0x14c5a9b0da3,0x154589b6dc3,0x15a591bcde3,0x15c5b9c0dfb,0x172e1b,0x1705e984e45,0x5e18ae5b]
def b1308 := chunk m13 80 265 [0x609c6e7b,0x180621cce93,0x194eab,0x18e671aced3,0x192681b4ef3,0x198689baf13,0x669bef2b,0x6a1c8f4b,0x1a66b9cef6b,0x6e1d2f93]
def b1309 := chunk m13 90 295 [0x1b2709d4fab,0x711cafcb,0x741d6fe1,0x1da7fb,0x761e2924,0x779e893c,0x1ee964,0x1e698d,0x1e09bc,0x7b1f49e3]
def b1310 := chunk m13 100 329 [0x7c9f89fb,0x7ea0cc5c,0x80212c74,0x8121ac9b,0x80a24cbb,0x20a87a86cdb,0x2108aa90d05,0x2088ca9cd35,0x2168eaa6d5b,0x21888ab0d85]
def b1311 := chunk m13 110 367 [0x2208fab8dab,0x2288dac0dcb,0x22e8e2c8deb,0x23090acee03,0x256ff4,0x91a8b00b,0x24c98295025,0x2449b2a1045,0x2529daab05b,0x25499ad7075]
def b1312 := chunk m13 120 404 [0x25c9f2df095,0x25e9cae70b5,0x2689d2ef0d5,0x9aaf50ec,0xa0afd103,0x28f115,0x284a6ab513d,0x28ca8abf15d,0x296a92c717d,0xa62cd195]
def b1313 := chunk m13 130 451 [0x2af1b4,0xab2b71cc,0xb13031ec,0x2bcb4b091fc,0xb52eb21b,0x2dab72f3233,0xb8afb24b,0xbb307264,0x2e4be30d27c,0xc030f29b]
def b1314 := chunk m13 140 487 [0x312ccc,0x318cf5,0x310d25,0x31ed4b,0x322e24,0x320cab5ce4d,0xca366e63,0x33aea5,0x330d1b62ecd,0x338d3b6eeed]
def b1315 := chunk m13 150 531 [0x342d4376f0d,0xd137cf25,0x35af45,0xd6364f65,0x374f8c,0xdb382fa4,0x384e3c,0x38ce74,0xe2b94e8c,0xe6ba0fc3]
def b1316 := chunk m13 160 574 [0xe9bb92bc,0xeb3c12d3,0xec3d52ec,0x3aef1bdd30b,0xefbe132c,0x3b6f33e7344,0x3cef5bf5364,0x3defb3f7383,0x3ef393,0x3fb06c]
def b1317 := chunk m13 170 610 [0x3ff08b,0x40711c,0x10040f143,0x40504c2b163,0x40b05433183,0x10343919b,0x10642f213,0x41f0843722b,0x109c3f243,0x43125c]
def b1318 := chunk m13 180 642 [0x10a43d274,0x110c552c4,0x11245d2db,0x11346f2f4,0x44b18c75313,0x116c79334,0x4531a47d34c,0x11ac7136b,0x477204a538a,0x48f3ab]
def b1319 := chunk m13 190 676 [0x12249b3bc,0x120ca13cb,0x49528ca93db,0x4ad2fb,0x4b3324,0x4ab33c,0x12e4c1374,0x131cd537b,0x4d739b,0x4e93c2]
def b1320 := chunk m13 200 709 [0x13b4f53e2]
def layer13 := b1300 ++ b1301 ++ b1302 ++ b1303 ++ b1304 ++ b1305 ++ b1306 ++ b1307 ++ b1308 ++ b1309 ++ b1310 ++ b1311 ++ b1312 ++ b1313 ++ b1314 ++ b1315 ++ b1316 ++ b1317 ++ b1318 ++ b1319 ++ b1320
def m14 : Layout := ⟨763,0x2116619765255a52d16544d6525764491641999f258df3171f3555f4d55f6511f2595a356da4d6da5151a3585a4d85a3969a6969a554da6d4da5181a5565a6d65a7d3da199e32592331763355a34d5a36516319a5e318de3955e6955e25a1931959358994d899396d9696d9555196d5193985969859714d93dc59558196d819716597d499893d9259e2357624d762515a225a5d3199d358dd4d8dd3971d6971d5555d6d55d359584d95851898556d86d6d83dc98558586d858716987d4d859c587d65835a154da1539955699553dcd5558956d895716d57d5154209571855894d55e05575c557d8158965551a123dd92559526d95259cd27d6d25e09275c927d8528969281c528600d8dc0d19ae125aa1319e1359214d9213976169761555a16d5a131a5c398dc698dc7155c35a174da1739957699573dcd7558976d897716d77d5174209771857894d75e05775c577d8178965739a1469a14420d471894895147a054898143de1155a116da1142191719515e0d175cd17d891896d17a09189851860518dc519200c95fc725ae0359e04d9e051920557606d76035a5b4da5b3999b6999b3dd1b558db6d8db7171b7d55b51a163dd96559566d95659cd67d6d65e09675c967d8568969681c563de1355a136da1342193719535e0d375cd37d893896d37a09389853860538dc5359e105e19075d907d95081cd0860908dc909600b423cf5e24f75e0f7da0f7a18f8994f860cf8dccf9208f9604f9a00a5e3ce81e0e8618e8dd8e9608e,0x6e011db6c0e6bb61575db01c26d015d7680709b40216d90abaec80e1364202db00575d801c26c044235c2a2fae0474d7022b6b011d35808adac3108d503aaea811d3500aaba80474d4091b6981cd74c0aaba60474d3180b690dc5f480aaba40474d2089368815574408e9a21216d1188468095574008e9a07018cf1a9be7811d33c068d9c1717ce023a67010db342a2f9a0474cd021b668c4233008e9980436cc0984658dc5f2c08e9961236ca023a65048db286211920474c9081b6401cd72008e9903018c7029ae3811d31c64318c0535c6023a630449b1860318a0474c50a0c62011d310064d881218c3023a6180c9b0c2031843719c2023a610c4a3042eab820382c1013a6000e0b0004e9801236bf0b9adf80e0afc04e97e3016be1b8bdf00e0af804e97c1126bd01c15e809d2f4242d7a3108bc01c15e009d2f0e031760382bb003a5d01dcee80705740054ba080b5c81dcee40705721036b803b9dc00e0ae00069703018b702b9db80e0adc24ad6c1755b602b9db00e0ad802c96c1016b51b8bda815ced407056a0254b5091b5a015ced00705680254b4091b5a0c422cc0ae7660382b3012a598c0dac82e6b640573b201c15900952c8e031620573b101c15880952c46431600573b001c15800952c0224d603018af02b9d780e0abc20a95e3036ae02b9d700e0ab820a95c7018ad03a9d6815ceb407055a3036ad180c5605cdeb00ae7580382ac08a355815ceac0705561236ab090c55015cea80705541236aa180c54815cea40705520144a9081b548c062a06e33500573a801c154008d2a062514e1573a701c1538c0e298aa6f4c0472a60a2b5285c5e9408e54a1456a40a8bd2011ca9028ad483108a30239518515a8c2611440472a201b2510495a842eab420472a101b2508405a806e2f401555a002395000d9280246d3e15559f02394f80d927c246d3e31089e0aaacf011ca7806c93c30369d0b9ace855567408e53a03649d380c4e055567008e53803649c190c4d855566c08e53603649b08934d8c062686e2f3435379a02394d0115268268d3235379902394c8115264268d3231089802394c0115260286d3034189702394b811525c286d2e72189602394b0115258286d2c7018953b9bca811ca5408a92a31469402394a0115250646d28721893023949811524c646d26f018920239490115248606d247018913b8cc8854d64408e5220454913894480d4664008e5200454901994479dc663c08e51e04548f0993478c4a2386e2f1c04728e192b46811ca3464ad1a31088c1baac6011ca3022c91830368b1baac5811ca2c22c91670188a3b9bc5011ca2824a9143146890239448495224646d127218880239440495220646d10f01887023943849521ce06d0ef018863b8cc3011ca1824a90c7128850239428c15a1008e508105484181b421c0620c0ea706047283181c410154e0808e5043238811b9bc08154e0408e502314681180c401dc66000aa700047280191b400c4a1fc0aa6fe04727f08a23f9c0e1f808e4fc14387d0b9bbe811c9f4268cf815377c02393e04d19f02430f615377b02393d84d19ec6030f435197a02393d050d9e82650f277197902393c850d9e46250f004727801a23c0c8e1dc6e6eee04727701a23b84519dc6030ec77197602393b00d11d8246cec31287502393a80d11d46070e837197402393a010d1d06650e63719730239398c8e1c808e4e4314672181c3885dd5c42308e0127470092b3785d55bc24e8de30166e1b8bb7049d1b8246cda12746d091b368c421b024e8d830366b0b9ab5849d1ace030d412746a190c34849d1a4224cd230186800c134041d1a0602cce17736700c133841519c606ccc17736600c1330415198e030ca17736500c1328c0d9946030c83717640139320c9598c04e4c63256631884310dd558804e4c4116462181b308dd558404e4c2116461380c301dcdd8004e4c012546018a32f809c97c24a8be32365f390c2f009c97824a8bc32365e780c2e809c97424a8ba70365d780c2e1dc657004e4b812545c38942d809c96ce0acb402725a182a2d1c0d969e030b217535901392c9c0e16004e4b03238571b9bab809c95c628cae3018563b8cab009c958646cac31285501392a8451154e070a8107454081b29841d14c6030a4007252182b28801c94420a8a2303651380c28001c94060709e07714f082b2784061380ee29c10544e181c2685cdd340ae29a12564c02b8a6049593024309605714b092b258c061280ae29411644a082b2485d55240ae292116449081b248c061200ae290125448191c238dcdd1c0ae28e12544708a3238c06118ee328c057146092a23048d91862508a057145092a229c0e1100ae288016244182b220c0610c0ae286016243082a219c0e1086e32840571420129210c8e1040ae28202524118a3208c0e1000ae280305640181c1f85ce4fc0ae27e11483e1aab9f04d98f42e2e7a15373d0a2b1e054dcf028ac7831083b0a2b1d85060e828ac743218390a2b1c8c060e06e2e70136438092b1b84d90dc24ac6e3108360baa9b04d90d8206c6a17553509b21a8c060d06e6e6815553409b21a04518cc2aaa66136433091b198c860c82aaa64136432091b191c060c42aaa62136431181b189c060c06e326015553009b2180c4a0bc28a85e34382e1b9b9705150b8268c5a35372d0a2a1684d18b464305835372c0a2a1604d18b0e0305675192b0a2a15850d8ac665054f7192a0a2a15050d8a8e25052145429391c141dcdca028a850314628380c13bdc649c28a84e3236273894130515098e0704a3719250a2a128cca0906e6e48036224192b1180d888c64ac4632182201b1110c95888e0304203622108b2108c158806eaa4003622008b2100c0d880e0303e03621f092a0f9c8e078ee6e3c03621e092a0f0c51878e0303af7191d01b10e8495074646c3a71281c01b10e0495071e0703603621b182b0d8c0606806c43410541a381c0c8dc64642aa632036219191c0c0554c6006c430314618181c0b8d4645c08a42e34381602290b0cd185864702a37371502290a8cd18546030287719141a9b8a0114850668c283128133b8c89811484c686c263328123b8c89011484826882472381102290884d1044628c227038103b9c880114840e2901e37570f18b3070c9583864701a37370d192b069c06030ee321832560c1894058c5902c60ac1670180a1baa850c59028e07012771909192a049c8e02064a810314608381c03845881ce0ac0e7038063b9c830494818e2900a3058041a9c8204d200c2e32061438021b8c8104d1808247002134601081c000dce4002688003148⟩
def b1400 := chunk m14 0 0 [0x40d3,8434,0x180810b,0xa122,0xc13a,0x104e9,0x5054503,0xe0705e52b,0x120806654b,0x160906c563]
def b1401 := chunk m14 10 25 [0x6874583,0x180a87e5ab,0x88845c3,0x1e0b08c5e3,0x260b894602,0xa098612,0xc856983,0x300e8a09ac,0x36100a49c4,0x118ac9e4]
def b1402 := chunk m14 20 56 [0xf8b4a05,0xe0bea2c,0x44130c6a4b,0x4a140caa5b,0x14864a7c,0x1606aa94,0x17072abb,0x1687cad3,0x621d8d0aeb,0x68208d8b0d]
def b1403 := chunk m14 30 93 [0x60228e2b35,0x6e248eab53,0x701e8f2b75,0x78258f8b93,0x80238febab,0x8624104bc3,0x8826908bd3,0xaabf3,0x278d2c12,0xa22c8dac34]
def b1404 := chunk m14 40 127 [0x9c2f0e4c5c,0xa6310ecc7a,0xa82d90ec9c,0xae32114cc4,0xb03011acec,0xb830920d14,0x2e924d33,0x3312ad52,0xd6d6c,0xce380f4d9c]
def b1405 := chunk m14 50 162 [0xd4398fcdc4,0xdc3a102dec,0x37906e0c,0xf0e33,0x3b8f6e53,0x4012ee7b,0xfa42932e93,0x4311ceb2,0x11044922eca,0x45928ee2]
def b1406 := chunk m14 60 192 [0x47930efb,0x11849934f13,0x4b136f32,1275,0x4e148633,0x4f1506a4,0x509566b4,0x5195e6d4,0x511686ec,0x53962703]
def b1407 := chunk m14 70 225 [0x5516e725,0x5317674d,0x5697e76b,0x5716678d,0x591827ab,0x5b17a7c3,0x5c97c7db,0x5d1867eb,0x18a64b,0x188663]
def b1408 := chunk m14 80 261 [0x190802,0x18e6599e82c,0x651a2842,0x19c862,0x669a087a,0x699bef53,0x6a9c6f74,0x691d0f9c,0x6b9d8fba,0x6ca02fd3]
def b1409 := chunk m14 90 289 [0x6c1b87820d004,0x1b67a21301a,0x7122303c,0x6f1ce7922b06c,0x709d47ba31094,0x729d67d2370bc,0x1cc7e23b0dc,0x77a41104,0x1dc79a4712c,0x7ca4f153]
def b1410 := chunk m14 100 326 [0x1ec7f25316b,0x7fa09194,0x81a171b4,0x20483a1d1d4,0x21486a591f3,0x8822f213,0x8923522a,0x8a243243,0x2268e249262,0x8ca4d283]
def b1411 := chunk m14 110 357 [0x22c8f25129b,0x23e9125b2bb,0x24a9525d2da,0x2572ea,0x97a68a83,0x98a6ea9b,0x276bec,0x266c0b,0x9b27ec2d,0x99288c55]
def b1412 := chunk m14 120 390 [0x9ca90c73,0x9d282c94,0x9ea94cbc,0x9f28cce4,0xa128ed0c,0x286d2b,0x298d4a,0xa72b8f5c,0xa8ac0f7d,0xa6acafa5]
def b1413 := chunk m14 130 428 [0xaa2d2fc3,0x2acfdb,0x2aaacadb00c,0xac2e3022,0xafb59044,0xadac8b7b65074,0xaf2ceba36f09c,0xb12d0bbb790c4,0x2c6bcb810e4,0xb638b10c]
def b1414 := chunk m14 140 464 [0x2d6b8393134,0xbb39d15b,0x2e6bdba3173,0xbe32330d,0xbfb2d324,0xc235d33d,0x300c4b69364,0xc1b18cdb7337c,0xc3b1ad037d394,0x310d23853a4]
def b1415 := chunk m14 150 504 [0x320cf3ab3c4,0xca32ad1bb13dc,0x332d43b73f4,0xcfbbd40d,0x334d3bc3425,0xd5b6d44d,0xd7b77464,0xd8b8f47d,0x360dfb9749c,0xdd39b4bd]
def b1416 := chunk m14 160 549 [0x36ae1ba14d5,0xe23914f4,0x398e9bcb50b,0x3b5523,0xebbc153c,0xea3c7553,0x3baf23cf56b,0x3d2fe3,0x3db035,0xf43e5065]
def b1417 := chunk m14 170 587 [0xf63eb08c,0xf83ed0b4,0x3e30d4,0xfcbff19d,0xff43f1bc,0x3fb014491dc,0x102c2120d,0x104c2b224,0x105c4523d,0x4150cc4f25c]
def b1418 := chunk m14 180 630 [0x10a45327d,0x41f0ec59295,0x10f4472b5,0x11445f2d3,0x4631ac,0x4611cb,0x11a4711ec,0x4792e2,0x120493583,0x121c9d5a4]
def b1419 := chunk m14 190 668 [0x11fca35bc,0x48d254b15dc,0x49b2a4b35fb,0x12acbd60b,0x4c1343,0x4bf3bb,0x1314c73d3,0x4cb3ea,0x1334dd454,0x134ce346b]
def b1420 := chunk m14 200 700 [0x4d7483,0x1354e74a2,0x1385014c3,0x4db3ad074db,0x4f951b,0x13cd05534,0x13b50b54b,0x13fd0d563,0x14452358b,0x145d2d5ac]
def b1421 := chunk m14 210 731 [0x143d335c4,0x51d4953f5e4,0x52b4e541603,0x53b612,0x15155162b,0x54b55d5d633,5531,0x157d6d5eb,0x1595735f3,0x57561b]
def b1422 := chunk m14 220 762 [0x589639]
def layer14 := b1400 ++ b1401 ++ b1402 ++ b1403 ++ b1404 ++ b1405 ++ b1406 ++ b1407 ++ b1408 ++ b1409 ++ b1410 ++ b1411 ++ b1412 ++ b1413 ++ b1414 ++ b1415 ++ b1416 ++ b1417 ++ b1418 ++ b1419 ++ b1420 ++ b1421 ++ b1422
def m15 : Layout := ⟨794,0x151651cd65211641971f2555f2d11f44d1f256da490da2585a3169a354da4d4da6509a3565a4d65a5149a553da6d3da19763255a32d16344d63198de3155e60d1e1995925899316d9355194d519650d931859394d9694d9358194d8193965969659554996d499713d97d31925762491621999d258dd3171d3555d4d55d6511d25958356d84d6d851518358584d8583969869698554d86d4d851818556586d6587d3d825a1531955358954d895396d5696d5555156d5153985569855714d53dc55558156d815716557d495893d5359524d95251892556d26d6d23dc92558526d852716927d4d259c527d6525e00d75c0d7d7cd8960d81bc8199e12592131761355a14d5a16516119a5c318dc3955c6955c25a1731957358974d897396d7696d7555176d5173985769857714d73dc57558176d817716577d497893d731a1439894698947151442054718148949435a114da1139951699513dcd1558916d891716d17d5114209171851894d15e05175c517d811896517a00c897cc85fc78dbc7259e0357604d760515a025a5b3199b358db4d8db3971b6971b5555b6d55b359564d95651896556d66d6d63dc96558566d856716967d4d659c567d65635a134da1339953699533dcd3558936d893716d37d5134209371853894d35e05375c537d8138965351a103dd90559506d95059cd07d6d05e09075c907d8508969081c508600b8dc0b3de0f55a0f6da0f4218f7194f5e0cf75ccf7d88f896cf7a08f8984f8604f8dc4f9200a95fc559e0e5e18e75d8e7d94e81cce8608e8dc8e96009,0x3900e2bc81575e401c271815d78c0709c60106e2023a710115b840e6bc20555e1023a70015578008e9c01216df12aaef811d37c602dbc0555de023a6f0c423742a2fba0474dd021b6e011d370086db83108db023a6d848db680e6bb40474da080b6c8dc5f640a6bb20474d908936c014d76008e9b01216d818846b814d75c08e9ae7018d60b8beb011d358064daa1517d5023a6a80c9b542211a80474d4020b6a04c234c08e9a63218d2023a690449b486031a21735d101c168809d3400705a00274d0090b6780e0b3c04e99e3016ce01c167009d33862119a0773cd01c16680153300ee7980382cc001a660405b2c0ee7960382cb080c6505d57280ae7940382ca00b264815cf240705920254c9091b6405cd7200ae7900382c8012a640c05b1c6e2f8e0573c701c163809531c224d8c0573c601c1630095318242d8c3108c502b9e280e0b1404a98a7018c402b9e200e0b1020a9883016c303a9e1815cf0c0705863036c203a9e1015cf080705841034c2380c6085c5f040ae7820382c1091b60015cf000705801236c008845f815cefc07057e0144bf081b5f05cd6f80ae77c0382be00a25f0c062f40ae77a0382bd011a5e8c862f00ae7780382bc011a5e0449af06031761573bb01c15d8c0daec6031741719ba02b9dd00e0ae82251721517b902395c8515ae008e5701456b818845b85d56dc08e56e0364b60aaadb011cad806c96c1236b50b9ada85556d408e56a0364b5180b5a0dc5ed02aab680472b401b25a0449acc2aab660472b301b2598485acc6211643555b202395900d92c8e031627537b102395881152c4268d603717b002395801152c0286d5e3517af02395781152bc286d5e7108ae02395701152b8286d5c3308ad3b8bd6811cab408a95a3236ac02395601152b0646d587108ab02395581152ac606d541735aa02395501152a8e031521535a902395481152a4e431501535a802395401152a0624d507018a7023953811529c68314c0472a6022a5304c9a9864314a0472a5022a5284c9a946031487719a40239520115290e251460472a3192b510dd568808e5441164a2180b509dc5e8408e5421254a1191b50011ca8024a9403236a038844f811ca7c24a93e70369e1b9acf011ca7824a93cf0189d02394e8495274e4313804729c092a4e0c49a70e0313604729b082a4d8c0da6808e53410549a380c4c81d4e6408e532303699180c4c0dcde600aa73004729818a34b8154e5c08e52e323697190c4b0154e5808e52c323696380c4a8154e5408e52a114495181b4a9c06250ee332805539402394a048d250e251260553930239499c0e2482e2f2415379202394904d1a442a6f2204729109a348844224008e5201436900a0c47811ca3c286d1e32188e023947050da3860311a37378d02394680d1234228d1804728c01a246048da3064311604728b01a245848da2ce0311404728a01a245040da286031123719890a9ac4811ca240689123128881a8cc4011ca200869103328873b8cc3811ca1c08690e132687189443011ca1864710a3737850239428c51a146031087719840239420c8da1062510604728308a2419c0e2082e330404728209944085d560424e900127480091b3f85cd5fc24e8fe30167e1b8bbf049d1f8224cfa12747d090b3e8c421f024e8f870187b00c13d841d1e82ee6f401827a082a3d0c059e42ee6f2018279181b3c05dcde00304f0103478380c3b809c9dc64acec37557601393b04591d8602cea77177501393a84951d4646ce8027274092a3a0c8d9d0e210e6027273092a399c0d9c86e6ae4027272092a393c061c404e4e2125471390c38009c9c024a8e0312670380c37809c9bc60a8de70366e0139370c151b9e030da17536d0139369c0d9b4e030d837376c0139360c519ac04e4d632366b190c35009c9a8646cd470186901393484511a4606cd27018683b8cb4009c9a02468d07128670139339c0e19820e8cc1016650039328415194606cc8007264082a321c0618c00e4c6303663180c3101dc58820acc2077161082a30840d9846030c00771600029300c0e17c2e2ebe05715f092b2f015c57824acbc11085d0baaae815c57422c8ba10365c0baaae015c57022c8b830185b1b9bad815c56c24a8b611465a02b8ad0495168246cb432185902b8ac8495164246cb270185802b8ac0495160606cb07018571b8cab815c55c24a8ae31285602b8ab005895860acaa05715500b12a8415154606caa7018540ba9aa015c55002c4a830385302b8a9809494c6470a437375202b8a90094948628ca43018513b8ca8815c54404a4a2323651189428015c54004a4a0114450381c27815c53c60ac9e30184e02b8a70c15138e0709a17194d02b8a6848e1300ae29811464c081c25954dd2c28ac9417174a0a2b248545d2428ac923108480a2b2404c211c26c88e1256460baaa304d9118202c8a3717450aaaa284d9114246c8815554409b222048d91062108615554309b2218c0d9082e6a8415554209b2211c061042aaa82136441190c20055550026c880112640180c1f8dc5cfc6a6e7e14543f09a31f0d4dcf828a87c13463e18841e85150f4286c7a34183c0a2a1e050d8f0e4307614543b0a1b1d9c060e8ee6e7414543a18a31c85150e4646c727218380a2a1c0c8d8e1e0306e145437181b1b9c060d8ee326c1535360a2a1b1c4a0d46a326a14543519941a1dc64d028a8681326341894198dc5ccc06c46632563201b1190c958c862106237553101b11884590c4606c6037553001b11804590c0e0305e77372f01b11784950bc628c5c03622e092a170c8d8b8e4305a03622d092a168c8d8b5e0305803622c092a161c0d8b1e0305677192b01b11584950ace2505403622a182b1480d88a420a852303629380c1405d4ca006c4503038270aa99380d889c64704c3737260aa99300d8898628c4c3018253b8c928554c9406c44a3236251894120554c9006c448114424381c11811488c6870443737220229110cd18846a6e4204522119a3108c860806a6e4004522019a3101c0607cea323e04521f1a1b0f8cca079ee323c04521e1a1b0f1c4a07408a43a13441d391c0e1dcdc7008a43813441c18a30e1c0606dee323604521b09a20d8c8d86ce2503404521a09a20d1c0e064ee32320452190a1a0c9cca060ee3230045218391c0b811485ce28c2e7038161b9b8b0c9585464ac2a321814192b0a1c0604c62c8263056121baa890c59048606c24701811192a089c8e040ee6e2032541018a3081c0603dee321e32540f191b079c4a03864a81cf0380d08b1069c15834e0301811620c182a063c0e02cee321612520b391c050494828e28c14703809182b048c0e0206e721005510818a403854641c28700c134606091c0285cdc14268c0a1018041b8c82054dc10268c081128031b8c81850d80c26500437190209a2010c8e004268802114601181c000dce4000684003148⟩
def b1500 := chunk m15 0 0 [0x415b,0x80a183,0x180e19b,0x121bb,0xc1dc,0x8203,0x4016222,0x5018232,0x1e653,0x6826672]
def b1501 := chunk m15 10 28 [0x1c0b094693,0x200c09a6ab,0x240d8a46d3,0x220f8aa6f3,0x2a0e0b070a,0x2e108b872c,0x28120c2754,0x32138ca772,0x340f0d2794,0x3a140da7b2]
def b1502 := chunk m15 20 58 [0x40128e07ca,0x44130e67e2,0x46148ea7f2,0x5417896b93,0x581909cba3,0x1b0f0bc4,0x170f6be3,0x621d0fcc05,0x5a1f904c2d,0x682190ac4b]
def b1503 := chunk m15 30 90 [0x6a1e110c64,0x7022918c84,0x7220920ca4,0x7a21128cc4,0x1f12ecdb,0x23934cf2,0x248aed0c,0x260b6d2d,0x240c0d55,0x278c8d73]
def b1504 := chunk m15 40 128 [0xa2d8b,0xa02a0d0db4,0x298d8dc2,0x2d138ddc,0x2b0be35142e04,0x2c8c43794ae24,0x2e8c639152e44,0xbc3a158e5c,0x33960e7c,0xcc35966e9c]
def b1505 := chunk m15 50 165 [0x3896eebb,0xdc3b172ecb,0x3b90eef4,0x3c916f13,0x3e93af34,0xf440944f63,0x3e1064794cf83,0x3f90849954fa3,0x1004b15afbb,0x10c48978fe3]
def b1506 := chunk m15 60 197 [0x449144a97d003,0x11a4c981023,0x49185044,0x11c4c189064,0x4d949094,0x4f1510b3,0x501630d4,0x13e559690fb,0x5396d124,0x14657171144]
def b1507 := chunk m15 70 233 [0x5796516b,0x16a5d18f18a,0x17f1a2,0x5e9871bb,0x5d98b1d2,0x182631911ea,0x19268b,0x1966a3,0x669b2813,0x661ba82b]
def b1508 := chunk m15 80 259 [0x681c08a4,0x699c88bd,0x679d28dd,0x6b1da8f3,0x1b0904,0x1ae6e1e292d,0x6d9ea93b,0x1c6954,0x1be741e697c,0x1c4759f099c]
def b1509 := chunk m15 90 300 [0x1cc761f69bc,0x739fa9d4,0x1e09f4,0x779e8a14,0x1f4a33,0x7b9fea43,0x20283b,0x8020885c,0x20686a,0x83214a63]
def b1510 := chunk m15 100 334 [0x84a1ea83,0x21086222aa3,0x87220ac2,0x89a43202,0x8b253224,0x2248d25d254,0x22a8e265273,0x2308ea6d293,0x8ca732ab,0x23e9229b2d4]
def b1511 := chunk m15 110 365 [0x2469eaa32fb,0x9124ca0aab31b,0x25098ab7344,0x2569aabb363,0x25a9fabf384,0x96270a1ac53ab,0x268a2acb3d4,0x98276a3acf3f4,0x278a02d541c,0x288a4adb43a]
def b1512 := chunk m15 120 399 [0xa5a9f45c,0xa52a7473,0x29ca92af494,0xab2dd4aa,0xad2c14c2,0xae2c94e3,0xacacd4fb,0x2bcb0ad751b,0x2c6b42d953a,0xb4adf54a]
def b1513 := chunk m15 130 427 [3003,0xb8af6d13,0xb9afed34,0xb8308d5c,0xbab10d7a,0xbb316eed,0xbcb1ef0c,0x2fcf2d,0xbd306f5c,0x2fac3326f7c]
def b1514 := chunk m15 140 465 [0x302c3b2ef9c,0xc1334fb4,0xc532afdb,0x31ac7332ffb,0xc8b3b01b,0x32d03c,0xc933905c,0xd036520b,0xd237522d,0x33ed4b7f25d]
def b1515 := chunk m15 150 503 [0x346d638727c,0x34ed6b8f29c,0xd43952b4,0xd836b2dc,0xda39d303,0x366dbba5323,0x372e142334c,0x378e342b36b,0x37ce843338c,0xdeb92ea43d3b3]
def b1516 := chunk m15 160 539 [0x38aeb4473dc,0xe0b98ec44f3fc,0x39ae8c59424,0x3aaed461442,0xee3cf564,0xedbf5584,0x3bef03fd59c,0xf1c055ab,0x3c8f74275c5,0x3d0f942f5dc]
def b1517 := chunk m15 170 577 [0xf54375f4,0x3d2fac4160b,0x3e30344b624,0xf6bf105453634,0x100c67654,0x3fb04c6d66d,0x3f306c73684,0x40b0747969c,0x1084396b4,0x10a4456d5]
def b1518 := chunk m15 180 618 [0x107c4d6ed,0x4310ec5d70d,0x4431545f72c,0x45773b,0x11947175b,0x46b1dc7d76b,4636,0x11fc932e4,0x12149b33d,0x1234a335c]
def b1519 := chunk m15 190 658 [0x49137d,0x123ca93a4,0x4a13cc,0x1264af3ec,0x12ccbd465,0x12c4c547c,0x4bb30d0549c,0x1334e54bc,0x1354f14dd,0x132cf94f5]
def b1520 := chunk m15 200 702 [0x4dd39d0b515,0x4ef4050d534,0x503544,5203,0x144d1b48c,0x5214a3,0x535783,0x52d4ed4979b,0x5335054b7b3,0x150d557c3]
def b1521 := chunk m15 210 737 [0x155d5f5cb,0x156d655e2,0x56964b,0x563664,0x55d67b,0x15bd7f6bb,0x15d5876dc,0x15b58b6f4,0x15ed81713,0x58563da5732]
def b1522 := chunk m15 220 768 [0x16459d753,0x59768da9763,0x5b378b,0x5ab6e5c77a3,0x5b16fdc97bb,0x1705d17cb,0x174ddd7da,0x5df7ab,0x5e57d3]
def layer15 := b1500 ++ b1501 ++ b1502 ++ b1503 ++ b1504 ++ b1505 ++ b1506 ++ b1507 ++ b1508 ++ b1509 ++ b1510 ++ b1511 ++ b1512 ++ b1513 ++ b1514 ++ b1515 ++ b1516 ++ b1517 ++ b1518 ++ b1519 ++ b1520 ++ b1521 ++ b1522
def m16 : Layout := ⟨794,0xcd651511f1cd1f210da1969a254da2d09a44c9a2565a4905a353da4d3da64f9a5131a151631cd631955e28d1e196d9255192d0d944cd919859314d960c992581931659354994d49965059393d9693d9553196d319211621971d2555d2d11d44d1d256d8490d82585831698354d84d4d865098356584d65851498553d86d3d81995525895316d5355154d515650d531855394d5694d5358154d8153965569655554956d495713d57d31525952356d24d6d251512358524d8523969269692554d26d4d251812556526d6527d3d23dc0d557cd6d7cd7160d7d44d8938d59bc87d5c819761255a12d16144d61198dc3155c60d1c1995725897316d7355174d517650d731857394d7694d7358174d8173965769657554976d497713d77d31719a143189439514695143981469814714948931425a1131951358914d891396d1696d1555116d5113985169851714d13dc51558116d811716517d491893d14200c717cc8944c5dfc775bc77d787895c725760491601999b258db3171b3555b4d55b6511b25956356d64d6d651516358564d8563969669696554d66d4d651816556566d6567d3d625a1331953358934d893396d3696d3555136d5133985369853714d33dc53558136d813716537d493893d3359504d95051890556d06d6d03dc90558506d850716907d4d059c507d6505e00b75c0b7d7cb8960b81bc635a0f4da0f3994f6994f3dccf5588f6d88f716cf7d50f4208f7184f894cf5e04f75c4f7d80f8964f7a00a897ca85fc58dbc551a0e3dd8e5594e6d94e59cce7d6ce5e08e75c8e7d84e8968e81c4e860098dc0995fc3,0x3ac2aebd60384ea038af509557a808e9d20555e9023a748441ba008e9d00436e7039af3811d3980a6bcc0474e6090b72814d79408e9ca3016e4029af2011d3906211c61517e3023a7180c9b8808e9c40416e21884708dc5f8408e9c21126e0023a700485b806211be0474df180c6f011d3782611ba1715dd01c16e809d3700705b80274dc08836d81dcf6c0705b60034da03b9ed00e0b68202db21735d902b9ec80e0b6404a9b00573d801c16c0095360242dae0573d701c16b809535c602dac0573d601c16b00953586211aa0573d501c16a84153500ea7a80573d401c16a040d350602da60753d302b9e980e0b4c6031a40573d201c169048db442e6ba20573d101c1688051344202da03717d002b9e800e0b400469a01126cf02b9e780e0b3c04699e1216cf188467015cf3807059c0234ce380c66855cf3407059a3036cc0ab9e600e0b302069987018cb02b9e580e0b2c2431940573ca01c1650449b282031920472c90a2b6405cd7202aab900472c801b263855571c08e58e0364c7090b630d5571808e58c0364c6180b62855571408e58a0364c51884620d45f1008e5880454c40a1b61811cb0c08a9861436c3388461011cb0808a9843236c10b9ae0811cb0408a9823016c03b8be0054d70008e5800454c018935f854d6fc08e57e0454bf190b5f9c422f82a6b7c0472be022a5f3c062f46e2f7a0472bd022a5e84c9af06a2f780472bc022a5e04c9af06211760472bb022a5d8505aec6611740472ba022a5d1c862e408e5720454b918935c9c062e06eab700472b808b25b811cadc24a96e3236b61b9adb011cad824a96c7016b53b8bda811cad424a96a3126b402395a04952d0642d687108b302395984952cde031640472b2082a590c05ac40ea7620472b1181b5801d4ec008e5601034b0380c578dc5ebc0aa75e0472af191b570154eb808e55c3236ae1884568154eb408e55a1144ad181b560dcd6b00aa7580472ac08a2561c062ac0aa7560472ab091a559c862a80aa7540472aa091a550c49aa8e031520553a90239549c0daa4e031503719a802a9d4011caa062514e3537a702395384d1a982e2f4c0472a60a1b528545e9408e54a1436a5188452011ca90286d481308a31b8bd1811ca8c0689461236a202395100d1288246d443108a102395080d1284206d401735a002395000d128060313e15359f02394f80d127c64313c15359e02394f00d1278224d3c30189d02394e810d27468313804729c021a4e04c9a7064313604729b021a4d84c9a6c60313477199a02394d010d268e2513237379902394c8c51a6008e530323698190c4b811ca5c646d2e70189602394b0451258606d2c7018953b8cca811ca5424692a71289402394a0c0e24c2a33260472930994490dc664808e52413269208944885cd64424e920127490090b47849d23c602d1c12748e18844685dce3403051a10548c0bb9c60060a3020691830168b0bb9c58060a2c60311437558a013945045922404e512125489191b440dcd62004e510125488380b439dc5e1c04e50e125487189343009ca1824a90c321686388442809ca1424a90af018840139420c15210e02d061753830139419c0da082ea704027282181a413c062046e2f02027281191b40009ca00646d0031087f01393f84511fc606cfc37357e01393f04511f8e030fa02727d091a3e9c861f004e4f812347c18933e1c061ec04e4f670367b380c3d0dc65e804e4f4312879083a3c001c9e020a8f030167700393b8c0d9d800e4ec103476380c3a81dc5d420a8ea10367403b8ba04151d06030e60771730029398c0d9cc6030e4077172081c38815c5c424ace017557002b8b804591c0202cde37176f02b8b784951bc246cdc05716e092a37048d9b86210da05716d092a368c0d9b02e6ad805716c092a361c061ac0ae2d612546b190c35015c5a824a8d411266a180c34815c5a402c4d2105469181b34015c5a002c4d0105468380c3385d4d9c0ae2ce016267181b338c061986e6ecc0571660129330c519940ae2ca025265191b328c861900ae2c8025264191b321c0618c0ae2c602526308a2318c0d98ce030c477196202b8b100949882468c471286102b8b08094984e070c0057160182b2f815c57c60a8be30365f380c2f015c57820a4bc70385d02b8ae848e1702e6eb805715c08a32e040616c6e32b605715b091b2d844a1680ae2b411445a181c2c8545d6428acb014565818842b85d555c26c8ac15555609b22b048d9542e6aaa15555509b22a8c059506e2ea815555409b22a044994c2aaaa6136453090b298c421486aaaa4136452380c289d4dd4428a8a21346501b8ba80515140286c9e35174f0a2a27850d93ce2109c14544e0a1b270cc2134ee2e9a14544d191b260515130646c9871084b0a2a258c0d9282e6a9414544a380c24854d52428a8927218480a9aa40515120624c907018470a2a238d0611828a88c132646190c228515114264c8a3018443b8ca20515110e25086036243192b210dd550806c484116442180b209dc5d0406c482125441191b2000d890024a88032364038841f80d88fc24a87e70363e1b9a9f00d88f824a87cf0183d01b11e84950f4e4307803623c092a1e0c498f0e0307603623b082a1d8c0d8e806c47410543a380c1c85d4ce406c472303639180c1c0dcdce02aa67003623818a31b8554cdc06c46e323637190c1b0554cd806c46c323636380c1a8554cd406c46a114435181b1a9c060d0ee326815533401b11a048d0d0e2506615533301b1199c0e0c86e2e643537320229190cd18c46a6e6204523119a3188c420c008a4603436301a0c1781148bc686c5e72182e0229170d0d8b8e0305a77372d02291684d10b4628c5804522c09a2160c8d8b0e4305604522b09a2158c8d8ade0305404522a09a2150c0d8a8e030527719291a9a9481148a42688527128283a8c9401148a02868507328277b8c93811489c28684e3326273894130114898e4704a7737250229129c51894e03048f719240229121c8d890e2504604522318a211bc0e0886e32440452221994108dc5c8464ac4032562018840f8dd547c62c83e30361e1baa8f0c59078e0303a77371d192a0e8c5187064a83832361c390c0d8c9506c646c36f0181a192a0d1c0d869e03032771919192a0c9c4a06022c43070561708b10b8c1505ce06c2ef018161ba98b0458858e0702a125215391c0a1dcdc5024a428714614380c09bdc644c24a4267236133894090494848628824f03811182b088c0604060a82070380f1b8c87815443c64701c05510e18a3070c0e03428701817370c09a305854dc2c268c1612180a0a9b8504d18286030123519090a1b0484ca020ee321014360818940384d101c64700c37370609a203045181860300a77190509a202848d814625008134404181c018dc640c2868063328021b8c8100d080864700203420118a3008c0e0006e72003148⟩
def b1600 := chunk m16 0 0 [0x40ca,0x80c21b,0x181022b,0x1624b,0xa26a,0x381c28c,0x20242b4,0x482a2d2,0x501e2eb,0x602c30b]
def b1601 := chunk m16 10 29 [0x682632b,0x802834b,0x22362,0x2e379,0xc03e7d3,0xd0427e3,0xe04a802,0xd85081a,0x3c150e483b,0x40168ec85c]
def b1602 := chunk m16 20 55 [0x3a188f6884,0x441a0fe8a2,0x121048bb,0x1184e1b90e8ec,0x4c1d112902,0x1611891b,0x148601c122943,0x158641e12a963,0x170661f132983,0x5e1f93899b]
def b1603 := chunk m16 30 85 [0x1b1409bb,0x6a1c9489db,0x1e9509fa,0x7620154a0a,0x90d6b,0x84260e6d8b,0x88280eeda4,0x822a8f8dc4,0x8c2c900dda,0x8e2e15cdfd]
def b1604 := chunk m16 40 116 [0x9430162e1c,0x27968e3d,0x962a172e6c,0x270ae32178e8c,0x290b03417eeac,0xa635982ec4,0xb63318aee3,0x2f0be35190efb,0xc437196f13,0x3399cf2c]
def b1605 := chunk m16 50 154 [0xc6369a2f44,0x38906f63,0x3a916f85,0xe03d120fb5,0xe83e928fd4,0xf03f130ff4,0x3c93700c,0x4090d034,0x4293f053,0x1084414706b]
def b1606 := chunk m16 60 193 [0x114499ad08c,0x11a4b9b30a3,0x11e509b90bc,0x47134529c10db,0x12c539c90fc,0x4913a549cf114,0x13c511d7134,0x14c559dd14a,0x5696b163,0x5618918b]
def b1607 := chunk m16 70 227 [0x15e5818f1ab,0x591951c2,0x1665d9af1e4,0x16c5f1b5203,0x5c1bb223,0x16e601c3242,0x17a669cb263,0x5d184681d127b,0x649e12a3,0x18c679e52c4]
def b1608 := chunk m16 80 257 [0x186691e92e3,0x198699ed303,0x6a9bd323,0x6c1c734c,0x6a1cd36c,0x1b66f9d9394,0x1c4749db3bb,0x1d53d2,0x779e73f2,0x1e27a9ef402]
def b1609 := chunk m16 90 287 [0x1f2833,0x1f6854,0x1f087c,0x1fa89a,0x7fa2ca2b,0x1fc81238a4c,0x80a3ea5a,0x82a30ac3,0x84a44add,0x2088724eb05]
def b1610 := chunk m16 100 322 [0x21088a56b1c,0x2188925eb34,0x86a64b44,0x8aa36b65,0x8d26cb84,0x2328f274b9c,0x90a54bbc,0x9225cbd3,0x93270bec,0x24a98a78c0b]
def b1611 := chunk m16 110 361 [0x96a7cc2c,0x2529a280c44,0x9aa72c64,0x9ea84c7a,2594,0xa1a90a74,0x28ea8b,0xa3294aa3,0xa6aa0c93,0xa62a6caa]
def b1612 := chunk m16 120 392 [0x29ea92acccb,0x2aace1,0x2b541b,0x2aeafadb443,0x2b2b12ed46c,0x2b8b2af348b,0xaf2f94ac,0x2bab3b014d3,0xb23094f3,0x2c2b4b0f50b]
def b1613 := chunk m16 130 422 [0x2d6b7b27534,0x2d4b932d553,0xb72e2c5b3557b,0x2eabf33d59b,0x2f0c1b435c4,0x2e8c33475e4,0xbdafec6b4d60c,0xc1312c7353633,0xc535564b,0x32366b]
def b1614 := chunk m16 140 456 [0x320ca33168c,0xcbb376a3,0x3416c2,0x33ad134f6da,0x33ed23516f2,0xd2b57702,0x358df4,0x35ce13,0x360f6a,0xd9b8cf8c]
def b1615 := chunk m16 150 484 [0x35edbb98fbc,0x364dcba0fdb,0x36add3a8ffb,0xdb3af013,0xdeb9115c,0xde3b7184,0x380e0bbd1a4,0xe23c31bb,0xe2b9f1dd,0xe4ba71fc]
def b1616 := chunk m16 160 521 [0x39721c,0xe53ad23b,0xe93c925c,0x39cecbcf274,0x3c129b,0xeebcd2bc,0xed3d32db,0xf1bd52fb,0x3df424,0x3d6fac0f44c]
def b1617 := chunk m16 170 557 [0x3dcfcc21475,0x3e4fec27494,0xfa42d4b5,0x3e7004354dc,0xfe43d4fc,0x3f101c43514,0x102c1353c,0x10241955b,0x41105c4b583,0x41f0c4c75a3]
def b1618 := chunk m16 180 596 [0x4250ecd15cc,0x41d104d95ec,0x10ac3313ce3614,0x10e447144ed63b,0x1124f3653,0x45517c7b724,0x45b19c83733,0x11b4a574c,0x1194ad765,0x1174b577c]
def b1619 := chunk m16 190 634 [0x47522ccb794,0x47d254d57b5,0x47326cdd7cd,0x485234e77ec,0x124ca12f4f1803,0x4a32ccfb81c,0x12acbb30cff82c,0x4cf844,0x4c535ce985c,0x4cd37ceb874]
def b1620 := chunk m16 200 675 [0x1384f7884,0x13e5038a2,0x505464,0x50b483,0x143d29544,0x143533563,0x145d2f594,0x147d3b5bd,0x1455415dd,0x149d31605]
def b1621 := chunk m16 210 714 [0x14e54762b,0x54b674,0x54954d5d695,0x156d916ab,0x56d6bc,0x5635d5876d4,0x56b5f5896ec,0x15fd976fc,0x599683,0x59f69b]
def b1622 := chunk m16 220 751 [0x16b5b98b3,0x16cdc38c3,5954,0x5c779a,0x172dd77bb,0x1715dd7d3,0x173ddb813,0x1755e1823,0x5eb84b,0x5e37c5fd863]
def b1623 := chunk m16 230 779 [0x5e97ddff87b,0x5f988a,0x180e0d89a,0x183e1b8bb,0x1856258cb,0x62b8d2]
def layer16 := b1600 ++ b1601 ++ b1602 ++ b1603 ++ b1604 ++ b1605 ++ b1606 ++ b1607 ++ b1608 ++ b1609 ++ b1610 ++ b1611 ++ b1612 ++ b1613 ++ b1614 ++ b1615 ++ b1616 ++ b1617 ++ b1618 ++ b1619 ++ b1620 ++ b1621 ++ b1622 ++ b1623
def m17 : Layout := ⟨763,0xcd1f1509a1cc9a2105a253da2cf9a44b9a48f1a0cd6310d1e150d91ccd9194d928c9919659254992d05944c59313d960b99353194d31964f191511d1cd1d210d819698254d82d09844c982565849058353d84d3d864f9851318196d5255152d0d544cd519855314d560c952581531655354954d49565055393d5693d5553156d315256d2490d22585231692354d24d4d265092356524d65251492553d26d3d2357cd4d7cd3960d6960d5544d6d44d7138d7d2cd51788555c86d5c87d348151611cd611955c28d1c196d7255172d0d744cd719857314d760c972581731657354974d49765057393d7693d7553176d317198943151460cd4318143949469494713141995125891316d1355114d511650d131851394d1694d1358114d8113965169651554916d491713d17d311397cc697cc7144c892cc3dbc7557876d787715c77d40789347211601971b2555b2d11b44d1b256d6490d62585631696354d64d4d665096356564d65651496553d66d3d61995325893316d3355134d513650d331853394d3694d3358134d8133965369653554936d493713d37d31325950356d04d6d051510358504d8503969069690554d06d4d051810556506d6507d3d03dc0b557cb6d7cb7160b7d44b8938b59bc67d5c625a0f3194f3588f4d88f396cf696cf5550f6d50f3984f6984f714cf3dc4f5580f6d80f7164f7d48f893cf4200a717ca8944a5dfc575bc57d785895c53594e4d94e5188e556ce6d6ce3dc8e5584e6d84e7168e7d4ce59c4e7d64e5e00975c097d7c98960981bc485fc38dbc3,0x72095579008e9c60715e3029af1811d3880a6bc40474e2088370811d384082dc00474e0090b6f811d37c202dbc0515de023a6f0c4237408e9ba0306dd08846e00e0b7004e9b60773db01c16d80053682e2bb40573da01c16d00953640ae7b20382d9012a6c8441b600ea7b00573d801c16c040d35c0ea7ae0573d701c16b8c05b582e6bac0573d601c16b00513540ae7aa0382d5011a6a8485b500ae7a80382d4011a6a0c05b4c0ae7a60382d3011a698c423482ae7a40382d2081a690c05b440e67a21573d101c1688c063402e2fa00573d001c1680449b3c0ae79e0382cf090b6784423380ae79c0382ce0092670c063342e2b9a3555cd02396680d93302aab980472cc01b2660441b2c08e5960454cb0a1b6505cd72808e5940454c90a9ae4811cb2408a9923216c80a9ae4011cb2008a9907016c70a9ae3811cb1c08a98e7108c61a8be3011cb1808a98c1326c50239628115314282d8a7108c43b8be2011cb1008a9883126c3023961811530c642d867108c20239610115308e031820472c1022a608cc23006e6b800472c0092a5f811cafc24a97e3216be02395f04952f8e02d7a0472bd092a5e9c422f008e5781054bb03a9dd811caec2069763016ba03a9dd011cae86031720553b902395c8c8dae06e6b700553b802395c04512e0602d6e7717b702a9db811cadc24696e3126b602a9db011cad824696c3216b638845a8154ed408e56a1234b5780c5a0154ed008e5687036b302a9d9811cacc606966f018b202a9d9011cac86431620553b10239588c49ac46031601517b0023958050dabc08e55e1436af188457011cab806895c1236ad0b9ad6811cab406895a1016ac1b8bd6054d6b008e5580344ac089355854d6ac08e5560344ab090b558c422a82a6b540472aa01a2551c062a46e2f520472a9021a5484c9aa06a2f500472a8021a5404c9aa062114e0472a7021a538505a9c66114c0472a6021a531c8629408e54a0434a51893529c062906e2f480472a4191b51811ca8c646d463108a20239510451288606d423735a10239508451284e031400472a0091a501c8627c08e53e12349f18934f9c0627808e53c30369e180c4e8dc66740a673a04729d18944e011ca7028313604729b09934d848626808e53413269a080c4c8dc666408e53203249918944c05c566024e92e12749708834b05dce5803052c1034950bb9ca8060a54602d2837359401394a049524c04e526125493190b49009ca4824a9247016910139488495244e21120027290182a4785d4e3c04e51e30348f380b4705d4e3804e51c70188d0139468c8da306e6b1802728c08a2460c05a2cee2f1602728b091a458c49a2804e51412348a190b451c4222404e512123489780c44009ca20e06d0e027287181a43bc0621804e50c3218850139428c49a14603108007284082a41801ca0c2069063016820039410c062040ee302105481080b4001dc60000a50030367f03b8bf80149fc2068fe70187e03b8bf040d9f82030fa17557d02b8be84591f00ae2f812547c091b3d85cd5ec0ae2f612547b180b3d0dc5de80ae2f412547a08933c815c5e424a8f212167918843c015c5e024a8f070187702b8bb80589dc20a8ee3016760ba9bb015c5d802c4ec3036750ba9ba815c5d402c4ea103475380c3a0dc5dd00ae2e8025274191b39815c5cc04a4e6323673188439015c5c804a4e4114472181b388dcd5c40ae2e202527108a2389c061c00ae2e0025270091a381c861bc0ae2de02526f091a378c499bce030dc05716e0129371c0d9b8e030da37196d02b8b680949b46250d805716c182a360c0d9ac0ae2d630546b380c35015c5a820a4d470366a380c3481d45a40ae2d23038680b9bb4015c5a0228cce057167091b3384861980ae2cc123666180c32815c5942288ca103665180c320dc65900ae2c8123464189431815c58c0284c63038620a2b3085cd5842aaac21364600aaab004d9180242cbe35555f09b22f8c059782aaabc13645e18842e8d45d7428a8ba14365c0a2a2e050d970e210b614545b191b2d05cd56828a8b43016593b8bac854d56428a8b23126580a9aac0515160642cb07108570a9aab851515de030ac3717560a2a2b04c99546a2eaa14545509932a8c4215028a8a8141654198429851514ce430a41454521893291c061446eaaa203625108b22800d894024a8a032364f1b9aa780d893c24a89e70164e3b8ba700d893824a89c31264d01b1268495134642c9a71084c01b1260495131e0309603624b082a258c059282ea69403624a181b2485d4d2406c492103449380c240dc5d202aa690036248191b238554d1c06c48e3236471884230554d1806c48c114446181b228dcd5142aa68a03624508a2229c061102aa688036244091a221c8610c2aa686036243091a218c4990ce0308415534201b1211c0d908e030823719410aa9a080d89046250807537400229200cd18fc6e2e7e04523f1a1b1f0d45cf808a47c34363e38841e81148f4686c7a33083c3b8b9e01148f026887832363b02291d84d10ec646c7671083a02291d04d10e8606c7237353902291c84d10e4e0307035353802291c04d10e0e4306e35353702291b84d10dc624c6e70183602291b050d0d8e8306a0452350a1a1a8cc98d4e430680452340a1a1a0cc98d0e03066f71933022919850d0cde250647737320229191c518c408a462723631390c1801148c0e46c60f0182f0229178c510bce06c5ef0182e7b8c9701148b864685cf1282d0229169c0e0b06a325804522c1994159dc64ac08a45633262b1894150c958a46eaa52316429180b141dc5ca064a850323627192a138c8d89ce2104c325426381b128dcd49464a84af01824192a121c8608c64a846312623380c11045888860a84470362108b1108c15085e0304037532008b1101c0d880e0303e77371f09290f9c5187824a43c72361e390c0e8494874e46c3af0181c09290e0c51070e06c38f0181b7b8c8d849486c646836f1281a09290d3c0e06460ac30305418181b0c1c0605c20a42e70381602a88b0c8e0546e6e2a05511518a30a8c06050ee3228055114191b0a0c4a04c0aa226314413381c0905c5c482a6e241346110a9b8884d18442210201436100a0c07850d83c64301c14360e180c068dcdc3426881a11460c09a206048d83064301613440b091b059c0602826881410360a180c048dc64242a6a121344091894040d464202868103328073b8c83850d01c264c0e31280601a1030c8e0146e6e0a03420518a3028c06010ee3208034204191b020c4a00c068406114403381c010dc64080864043328011b8c808c8e000628c003038⟩
def b1700 := chunk m17 0 0 [0x80a14a,0x100e15a,0x1430b,0x201a32b,0x3020344,0x1828364,0x402e37a,0x483239c,0x58383bb,0x1e3dc]
def b1701 := chunk m17 10 31 [0x602640b,0x1c0a83e42b,0x220b04444b,0x9048463,0xc040482,0x340d84649a,0xe84c4b2,0x424cb,0xf04a4e3,0x14066913]
def b1702 := chunk m17 20 58 [0x1506c92c,0x1387494c,0x1607a962,0x1707e97a,0x5a1808899b,0x1788c9a9,0x64201409c2,0x6a241489e4,0x1887226154a14,0x1a0762795ca33]
def b1703 := chunk m17 30 87 [0x1b87829164a53,0x702a16aa6b,0x7c21974a94,0x842b97cabb,0x2088a2d182adb,0x8e2718aafb,0x9228990b12,0x962c196b2b,0x250a62d99eb4a,0xa02e9a6b6b]
def b1704 := chunk m17 40 116 [0x268aa2f1acb83,0xac2c9b4ba3,0xb82f9babb9,0x300e4ed4,0x310eceeb,0x32142f02,0xce3d14af1c,0x318d640156f44,0x330da4215ef5b,0x348dc44166f73]
def b1705 := chunk m17 50 146 [0xd44596cf83,0xe23e1befa4,0xe0479c6fcc,0x3a0ea491ccfec,0xf04a9d1003,0xf2419d7025,0xfa439dd044,0x3f9e3064,0xfc451e9083,0x10c4c1ef0a4]
def b1706 := chunk m17 60 184 [0x4111a4d9f30bc,0x4a1fb0db,0x1224d2010f4,0x11c4ea0710b,0x12e4f20d123,0x14713c,0x13e54977164,0x1445698918d,0x14c5898f1ac,0x541951cd]
def b1707 := chunk m17 70 223 [0x14e5a19d1f4,0x581a5214,0x1585b9ab22c,0x5c97b254,0x5c18126b,0x1785f9b328b,0x186662132a3,0x18c68a1b2c4,0x1846a2212dc,0x6499a6da292fc]
def b1708 := chunk m17 80 260 [0x681ae6e23131b,0x6c23532b,0x1bc711d9353,0x1c0729df36a,0x739f938b,0x721ff3ac,0x70a053cb,0x1d4792153eb,0x1da7b21d414,0x1d27c223434]
def b1709 := chunk m17 90 292 [0x1e079a2b45b,0x7a9f482a3347a,0x1f680a3b49b,0x7f20883a3d4b3,0x2194d3,0x21087a2d4f3,0x2168922f513,0x89a3752b,0x8e23f549,0x2429bb]
def b1710 := chunk m17 100 319 [0x2489dc,0x90250a0c,0x91a54a2b,0x93256a4b,0x24ea63,0x25cbcb,0x25a992a2bec,0x98aacc03,0x2609a2b4c1b,0x274c74]
def b1711 := chunk m17 110 353 [0x26ca02a6c94,0x272a22bccb5,0x27aa42c2ccc,0x9fac8ce5,0x27ca5ad0d04,0xa3ad8d1c,0x286a72ded2c,0xa82aad4d,0xa7ab2d64,0x2a8ac2e6d84]
def b1712 := chunk m17 120 396 [0xaeaccd9b,0xb02d6dbc,0xae2dcdd4,0x2c6b3aeadf4,0x2d4b8aece13,0x2e4e23,0x2f0be3,0xbdafec34,0xbd304c43,0xbf302c5b]
def b1713 := chunk m17 130 430 [0x30ae3a,0x308c3b14e5b,0xc4b18e72,0xc6b2b563,0xc7b3157a,0x322cdb5559b,0x320cfb5b5b2,0x328ceb655d3,0x32ed136d5fc,0x326d237361c]
def b1714 := chunk m17 140 458 [0x334cf37b644,0x342d3383662,0xd439167b,0xd3b56d7b996a4,0x35ce1b9f6c2,0xdaba36e3,0xd8b70dfba7703,0xda376e03ab723,0x378e2bad73b,0xe339575b]
def b1715 := chunk m17 150 488 [0xe4b9b773,0xe83a9792,0xe93af7a2,0x3b2f9c,0x3b0fc3,0xedbb8fe3,0x3bcffa,0x3c5144,0xefbcf16b,0x3c2f5407194]
def b1716 := chunk m17 160 518 [0x3c8f6c0f1b3,0xf34171d4,0x3caf7c1f1fb,0xf642721b,0x3d2f8c2d233,0x3e4fbc0b34c,0x3eafdc13363,0xff435384,0xfd43b3a5,0xfb4413c4]
def b1717 := chunk m17 170 554 [0x10141b3e4,0x10342540d,0x100c2b42d,0x10541d454,0x4230c447473,0x10cc3f493,0x4391144b4ab,0x11346156c,0x114c69583,0x4571c4975a4]
def b1718 := chunk m17 180 592 [0x4551ec9d5bb,0x45f1dca75dc,0x46720caf605,0x45d224b5625,0x46f1e4bd64d,0x48123cc566b,0x493683,0x491264a16ac,0x127cc96ca,0x12b5336eb]
def b1719 := chunk m17 190 629 [0x1294b33053b70b,0x12acb930d4372b,0x4bb33549743,0x4df7bb,0x1344fd7cb,0x4d739d077e4,0x4cf3bd0f7f4,0x4dd3b523814,0x4e53d529824,0x14053783c]
def b1720 := chunk m17 200 664 [0x13dd094653f854,0x13fd1146d4786c,0x144d4d87b,0x5214bd51893,0x14c5418a4,0x14e54f8b4,0x5575cc,0x55d5f4,0x555614,0x56568c]
def b1721 := chunk m17 210 702 [0x5635ad8f6b4,0x57b6dc,0x57160d956fc,0x57962d9771c,0x58d734,0x1675a7764,0x1695af77c,0x16d5c578c,0x16f5d379c,0x5d576b]
def b1722 := chunk m17 220 741 [0x1785eb8ca,0x5ed80b,0x5f7843,0x17c5fb85a,0x5f57fe07872,0x18060b88a,0x1836198ab,0x184e218bb,0x189e318d2]
def layer17 := b1700 ++ b1701 ++ b1702 ++ b1703 ++ b1704 ++ b1705 ++ b1706 ++ b1707 ++ b1708 ++ b1709 ++ b1710 ++ b1711 ++ b1712 ++ b1713 ++ b1714 ++ b1715 ++ b1716 ++ b1717 ++ b1718 ++ b1719 ++ b1720 ++ b1721 ++ b1722
def m18 : Layout := ⟨711,0xcc9a14f9a1cb9a20f1a4495a08d1e0ccd910c99150591cc59193d928b99253192cf1944ad9609590cd1d150981cc9821058253d82cf9844b9848f18150d51ccd5194d528c9519655254952d05544c55313d560b95353154d31564f15210d219692254d22d09244c922565249052353d24d3d264f9251312257cd3160d3544d4d44d6500d3938d6938d552cd6d2cd355c84d5c851408553486d3487d2480cd6110d1c150d71ccd7194d728c9719657254972d05744c57313d760b97353174d31764f171951428cd4198143149460c543931469314196d1255112d0d144cd119851314d160c912581131651354914d49165051393d1693d1553116d311317cc3944c6944c712cc357874d787395c7695c7554076d407713477d287892471511b1cd1b210d619696254d62d09644c962565649056353d64d3d664f9651316196d3255132d0d344cd319853314d360c932581331653354934d49365053393d3693d3553136d313256d0490d02585031690354d04d4d065090356504d65051490553d06d3d0357cb4d7cb3960b6960b5544b6d44b7138b7d2cb51786555c66d5c67d3461994f2588f316cf3550f4d50f650cf3184f394cf694cf3580f4d80f3964f6964f5548f6d48f713cf7d30f397ca697ca7144a892ca3dbc5557856d785715c57d405893452594e356ce4d6ce5150e3584e4d84e3968e6968e554ce6d4ce5180e5564e6d64e7d3ce3dc09557c96d7c9716097d4498938959bc47d5c45dfc375bc37d783895c381bc2,0x6e094d77008e9b60715db023a6d014576808e9b41106d9023a6c80c1b6008e9b03108d703b9eb80e0b580ae7ac0382d6012a6a81d4f540ae7aa0382d5080a6a05c57500ae7a80382d4011a69815cf4c0705a60234d3088369055cf480705a41034d10399e8855cf440705a23016d002b9e800e0b40242d9e0573cf01c167804933c202d9c0573ce01c167008533862119a1573cd01c1668c063306aab980472cc01b26585c572c2a6b960472cb022a65054d72808e5940454ca188364811cb2408a9921416c80239640115320642d8e0472c7022a638c05b182a2b8c0472c6022a631c4231408e58a0454c50983628c423106e2b880472c4092a61811cb0c24a9863106c203a9e1011cb082069820753c10239608c05b006e6b800553c002396004512fc0aa77e0472bf091a5f8c85af80aa77c0472be091a5f1c05af40aa77a0472bd091a5e9c422f00aa7780472bc181a5e1c05aec0e67760553bb02395d9c062e86e2f740553ba02395d0c49ae40aa7720472b9190b5c8c422e00aa7700472b808925c1c062dc08e56e1436b60b9adb011cad806896a1535b502395a80d12d4242d681535b402395a00d12d0602d661535b302395980d12cc6211643517b2023959010d2c8264d620472b1021a588505ac4e211607717b0023958010d2c0624d5e0472af021a578c85abce2115c0472ae021a571c062b408e55a0434ad198456011cab0646d563735ab02395584512ac602d547717aa023955048d2a8624d520472a9091a548c85aa4e211500472a8091a543c0629c08e54e3036a6023953040d298e0314a0533a50239528c862900a67480472a41893520c0628c2e2f460472a30993510545e8808e5441326a2088450811ca84282d421308a002395000c928064313e04729f01924f8449a7c60313c37199e02394f0c4a27424e93817739c00c14e040526c6e2b3602729b092a4d009ca6824a9343106990ba9cc809ca6460693017539801394c1c05a5c6e6b2e02729708a24b009ca5824692c32169501394a848d254e02d28027294091a4a1c4224c04e526303493380b4905cce4804e5247018911b8bc8809ca44624d20027290190b480c4223c04e51e11248f380c47001ca3820691a00728d180b4601dc63020a91607718b002945840d22c602d1407718a0029450c062240ee31210368803b8c4040d22060310e17358702b8c384952180ae30c125486090b42815c61424a90a30168402b8c2049521062110605718300b14184152082ea70405718200b141040d208602d0217538102b8c08058a046031000571800129400c8d9fc6e6afe05717f01293f84511fc602cfc77177e02b8bf00949f82468fc31267d02b8be80949f42468fa32167d38843e015c5f004a4f812347c780c3d815c5ec04a4f670367a02b8bd00949e86068f4f0187902b8bc80949e46430f005717801293c0c499e06030ee057177182a3b8c059d80ae2ec105276381b3a815c5d420a4ea303475780c3a01d45d00ae2e8303674180c3985c5dcc0ae2e612367202b8b9048d9c82210e205717108a238840d9c02e6ae005717008a2380c061bc0ae2de12346f190c37015c5b82468dc11266e180c36815c5b40284da30366d180c360dc65b00ae2d802326c189435855c5ac6070d417156a1aaab504d91a42aaad213646908833405151a0286cce1735670a2a33054d59828a8cc3216650a9ab28515194e02cc81535640a2a321c4218c6a2ec61454630993310515188282cc47108613b8bb08515184624cc0145460190b301c4217c28a8be70185e0a2a2f0cc21746e6aba03625d092a2e00d897024a8b832165b01b12d849516ce02cb403625a092a2d1c4216406c4b21054580ba9ac00d89602068b03016570ba9ab80d895c6030ac15535601b12b0c8d9546e6aaa15535501b12a8451154602ca87717540aa9aa00d89502468a83126530aa9a980d894c2468a63216533884290554d4806c4a4123452780c288554d4406c4a27036500aa9a800d89406068a0f0184f0aa9a780d893c64309c15534e01b1270c4993860309a35174d0229268d0d93008a49834364c388425811492c26889632364a1b9aa501149282688943016493b8ba48d4d52408a4921344491893240d4d52008a490134448190b241c4211c6a6a8e04524709a223bc06118ee2e8c0452460a1a230cc9914ea2e8a0452450a1a228cc9914e210880452440a1a220d05910e610860452430a1a21bc8610808a4841434423893213c06104ee2e82045241391b200114900e46c8071083f02291f8c510fce06c7c77353e02291f0c510f9e0307a04523d191a1ebc860f008a47832343c38931e3c060ec08a47670363b380c1d1dc64e82a667404523a38941c81148e468307004523819931c0c860dc08a46e332637180c1b1dc64d808a46c13243638941a8dd54d462c868325434191b198dcd4cc64a8667016323b8b990c950c8624c62325431190b189c420c064a860f0182f08b1178c150bce02c5c37532e08b1171c0d8b46ea65a11622d181a16bc060b0ee2e5812522c391b1584948ace46c5671082a0929150c510a8e06c527735290929148c510a5e03050125228191a143c8609c24a44e323427389313bc0609824a44cf03626780c129dc649424a44a712824182a120c0d88c60a8467018220829111c0d888e03042075121181c100dcdc800aa24031461f02a88f8c8d87c64303c05511e191b0f1c060740aa23a31441d181b0e9c06070ee323805511c191a0e1c4a06c0aa23611421b381c0d0d4dc68268c321717190a1b0c0545c60286c303108170a1b0b84c20586e2e2c134416091b0a84d1054246c2a31081409a20a040d84c2e6a26134413180c09054d4482688243218110a9a8884d1044224c223018100a1a080d0603c28681e13260f190c07050d038264c1c30180d3b8c86850d034e2501837370c01a1060c5182c06841632360b190c0500d0828646c1470180901a1048451024606c127018083b8c8400d082024681071280701a1038c0e0186a320c0432061994029dc641408640a3326051894020c8e00c6e6e06314603180c011dc6408646c0431280118a2009c0e0002e32001328⟩
def b1800 := chunk m18 0 0 [50,0x10141d2,0x181a1eb,0x82220b,0x2028221,0x282e3f4,0x383440b,0x12422,0x603a43c,0x1008044464]
def b1801 := chunk m18 10 28 [0x160904a47b,0x1c09850493,0x78544a3,0xb03c4c3,0xa85a4eb,0x300c85e50b,0xd862522,0xe048544,0xf84e563,0x42583]
def b1802 := chunk m18 20 58 [0x100525a2,0x130665c3,0x461586a5db,0x605fa,0x17068613,0x1606c62a,0x1906e642,0x1c8989fb,0x1e09ea14,0x70200a8a3c]
def b1803 := chunk m18 30 86 [0x76210aea53,0x7c218b4a6b,0x1f8b8a7b,0x8ca92,0x8a248c0abb,0x240c8ad2,0x8e250ceaea,0x27196b03,0x258a6309a0b2b,0x268ac351aab54]
def b1804 := chunk m18 40 114 [0x280b2361b2b73,0xa4371bab94,0x288b6389c4bbb,0xb03a1ccbdb,0x2a8ba3b1d2bf3,0xbe319dcc1c,0xbc331e2c3b,0x310ca3c9eac63,0xd2379f0c7a,0xd6399f8c9b]
def b1805 := chunk m18 50 145 [0xd03a9fecb3,0x368e03d206cd3,0x390ee3da0ecf2,0x3c212d02,0x3e92ef94,0x3e138fb3,0xfe40140fcb,0x41146fda,0x43198fec,0x106459a3013]
def b1806 := chunk m18 60 174 [0x4291c539ad034,0x44122559b504b,0x114579bd064,0x44926599c7083,0x1205b9cf09b,0x4692a5d1d50ab,0x4b13654a1b0d4,0x4c93e56a1f0eb,0x1445f22510c,0x13c60a2b12d]
def b1807 := chunk m18 70 210 [0x1346223114c,0x14c58a3716c,0x1545b23f195,0x14a5ca451b5,0x15c5924d1dc,0x5a97863a531fb,0x17a61a59213,0x6018c64a5d223,0x651a9244,0x669b125b]
def b1808 := chunk m18 80 248 [0x19e6e1df27c,0x19c709e5293,0x1a66f9ef2b4,0x1ae729f72dd,0x1a4741fd2fd,0x1b670205325,0x1c875a0d343,0x1db35b,0x1d8781e937c,0x79a11392]
def b1809 := chunk m18 90 286 [0x7d2633ab,0x7b1fa822693c3,0x7ca0082a6f3db,0x202852733eb,0x22340a,0x86239422,0x21c8a241443,0x2168ba4745b,0x2208b257483,0x2268ca5b49b]
def b1810 := chunk m18 100 314 [0x8f2654bb,0x8d24293a6b4db,0x8ea48942714fb,0x92a75512,0x25497a79532,0x9826d54b,0x99a77563,0x27ca9a,0x282afc,0x9ea8cb24]
def b1811 := chunk m18 110 343 [0xa0292b4c,0xa1a98b6b,0x28ab8c,0xa229cbb3,0x296bd3,0xa42a0beb,0xa8aacd24,0x2aaacb04d44,0x2a8ae30cd5b,0x2b0adb16d73]
def b1812 := chunk m18 120 377 [0xaf2d0dc4,0xb0ad8dd3,0x2c6b8308dec,0x2c4bab10dfb,0x2ceb9b1ce14,0x2d6bcb24e35,0x2ccbe32ae4d,0x2deba332e6d,0x2f0bfb3ae83,0x302e94]
def b1813 := chunk m18 130 417 [0x300c2b14eb5,0xc4b3eecb,0x322ee3,0x31aca336efb,0x320cbb38f13,0xcc342f23,0x346d3b,0x344d52,0x34cd83,0x34ad4b5ad9c]
def b1814 := chunk m18 140 449 [0x358daa,0xd7b64f3a,0xd8b68f52,0xdbb8358b,0xdcb8b5ab,0xdb3915c3,0xde3a75e3,0xddb7ce63af60b,0xe23b762b,0xe038ee73bd64b]
def b1815 := chunk m18 150 476 [0xe1b94e7bc366b,0xe5bc7683,0x3a2eabd16a3,0x3a8ec3d76c3,0x3b4f03db6eb,0x3baf2bdd703,0xf33d3723,0xf63df739,0x3e2ff3,0xf83eb0cc]
def b1816 := chunk m18 160 505 [0xf9bf10e3,0x3f5103,0x3ef124,0x3e9143,0xfe40b24c,0xffc11263,0x100c17283,0x10041f29a,0x40906c592bb,0x40f094632e4]
def b1817 := chunk m18 170 537 [0x4070a46b304,0x4150747532c,0x4230b47d34a,0x43f403,0x10c45d41b,0x43711c6743c,0x42f13c6f454,0x43d1348347c,0x44515487494,0x4614b4]
def b1818 := chunk m18 180 573 [0x4571a4794d4,0x45f1c47b4f4,0x47350b,0x12048b52a,0x123cab594,0x1254b55b4,0x1234bd5cc,0x1274d95ec,0x126ca331ce1614,0x12cce9634]
def b1819 := chunk m18 190 610 [0x12a4bb334ef654,0x12c4c333cf5674,0x1314f968c,0x1354dd6ab,0x136ce36cb,0x4e73cd516f3,0x4ed3f55770b,0x13fd1d754,0x143531764,0x50544d3977b]
def b1820 := chunk m18 200 645 [0x142d1948d4178b,0x51b4a54979b,0x52b4ed557ac,0x53351d5b7bc,0x153d5d7d3,0x5615f3,0x569624,0x157d6f644,0x159d75663,0x15dd816b4]
def b1821 := chunk m18 210 680 [0x15fd9f6d3,0x161d976e4,0x163da56fc,0x169daf72c,0x16ddc5733,5914,0x5d376a,0x5d1792,0x175de17b3,0x5dd7c2]
def b1822 := chunk m18 220 709 [0x17a5f37da]
def layer18 := b1800 ++ b1801 ++ b1802 ++ b1803 ++ b1804 ++ b1805 ++ b1806 ++ b1807 ++ b1808 ++ b1809 ++ b1810 ++ b1811 ++ b1812 ++ b1813 ++ b1814 ++ b1815 ++ b1816 ++ b1817 ++ b1818 ++ b1819 ++ b1820 ++ b1821 ++ b1822
def m19 : Layout := ⟨636,0xcb9a1c95a08c990cc5910b9914f191cad928959447990cc9814f981cb9820f18449580ccd510c95150551cc55193d528b95253152cf1544ad560955150921cc9221052253d22cf9244b9248f121960d2544d2d00d44c0d3138d60b4d352cd4d2cd64ecd255c848fc8353484d34864f4851288552486d24808d1c0ccd710c97150571cc57193d728b97253172cf1744ad76095710cd41949428c543131460ad4150d11ccd1194d128c9119651254912d05144c51313d160b91353114d31164f11197cc3144c60c0c392cc692cc25787315c7354074d40764fc73934769347552876d287712477d2070cd1b150961cc9621056253d62cf9644b9648f16150d31ccd3194d328c9319653254932d05344c53313d360b93353134d31364f13210d019690254d02d09044c902565049050353d04d3d064f9051310257cb3160b3544b4d44b6500b3938b6938b552cb6d2cb355c64d5c651406553466d3467d246196cf2550f2d0cf44ccf1984f314cf60c8f2580f3164f3548f4d48f6504f393cf693cf5530f6d30f317ca3944a6944a712ca357854d785395c5695c5554056d405713457d28589245256ce490ce2584e3168e354ce4d4ce6508e3564e4d64e5148e553ce6d3ce357c94d7c93960969609554496d449713897d2c951784555c46d5c47d3443dbc3557836d783715c37d4038934359bc27d5c2,0xc8028ae4011d31c08e98e1106c603a9e3015cf1807058a0573c501c162808d3100e67881573c401c162040530c2e2b860573c301c16180493080ae7840382c2010a610441b042ae7820382c1180b60015cf000705801108bf2a9adf811cafc08a97c1715be02395f01152f42a2b7a0472bd022a5e8c41af008e5780454bc09835d811caec08a9767108ba02395d04952e40ea7720472b9080a5c0dc56e00aa7700472b8091a5b8154edc08e56e1234b718835b0154ed808e56c3034b50399da8154ed408e56a7016b402a9da011cad0642d660553b302395984492cc602d640553b202395904852c8e211622553b10239589c062c02e2b601535b002395800d12bc2a6b5e0472af01a2578441ab808e55c0434ae0a0b56811cab408695a3216ac023956010d2b0602d561515ab023955810d2ace211540472aa021a5504c1aa86211523735a902395484512a008e5501234a8190b53811ca9c24694e7016a6023953048d298e2114a0472a5081a528c05a900e67480472a4180c518dc5e8c0a67460472a3189351014ce8808e5443216a2188450814ce8408e5421124a1380c500545e8008e54013269f02394f8505a7c62113c37179e02394f00c9278224d3a04729d01924e8485a7462113804729c01924e0c0626c08e53604149b19844d011ca6864313204729918934c8c062602ee73001829701394b84952582ea72c027296180a4a8dc565404e52a12349401394a048d250620d26027293181a4905cce4804e5247016910139488c85a4004e520112490180b47809ca3c24291e71088e0139471c0623400e51a10148c03b8c60014a3020691607718b0029458c05a280ee31410348a080b4481dc6240065123018880b8ac4015c62024a90e057187092a438441a182ea70c05718600b143040d2142ea70a05718500b1428c05a106e6b08057184012942045120c0ae306025283091a418c85a080ae304025282091a411c05a040ae302025281091a409c422000ae300025280181a401c059fc2e66fe05717f01293f9c061f86e2efc05717e01293f0c499f40ae2fa02527d190b3e8c421f00ae2f802527c08923e1c061ec0ae2f630547a02b8bd04149e86068f470167902b8bc84149e4e030f007517802b8bc0c0d9dc0ea2ee057177181a3b9c061d80ae2ec1236750b9aba815c5d42288ea1016741b8bba015c5d02468e811267302b8b9848d1cc242ce631087202b8b9048d1c8e030e205717100a1388c0d9c00ae2e0014270081a381c061bc0ae2de02326f190c37015c5b80464dc31266e180c36855c5b4606cda30186c0b8cb6015c5b02250d635556b09b23505c55a82a6ad41454690a9ab485151a4620cd01454680a0b33851519c642ccc145466180b32854559428a8ca7108640a2a3204c19906210c637156301b131849518806c4c412546218833085d4d8406c4c21034600ba9b000d8980602cbe37355f0aa9af80d897c2288bc15535e01b12f048d178642cba15535d01b12e848d174e02cb815535c01b12e048d170e210b615535b01b12d8c0d16ce02cb417335a0aa9ad00d8968e030b23717590aa9ac80d8964624cb015535801b12c0c859606210ae15535701b12b844915ce030ac0452561a1b2a8dcd55408a4aa1344541a9aaa01149502688a83216531a9aa9811494c2688a67016521a9aa901149482688a47108513a8ba881149442868a2332650022928050d140682ca0f1084f7b8ba7811493c28689e71264e022927050d138e42c9cf1084d022926850d135e0309804524c0a1a261cc212c08a49672364a3b9aa501149286288947016497b8ba481149246468927126480229240c8d120e42c90f108470229238c8d11fe0308c045246381b22811491460688af018440a99a20114910e430861533430229219c4990ce030843717420229210cc99046a2e820452411993208c4210008a48034164019841f81148fc26487e72183e02291f04c90f8624c7c70183d3b8c9e81148f4e2507837353c192a1d8c950ec642c7432543a380b1c8c950e4e21070116238182a1b8dd4cdc22c46e303437380b1b0dd4cd822c46c70183509291a9c8d8d0ee6a6812523418a21a1c058cdee2e66125233191a199c498c824a464323432390b193c420c424a462323431f80c1804948c1e06c5e12522f381a17fc060b824a45c72182d0929169c498b4e0305830542c180b1584148ace06c5410522a181a153c060a40ea252303629180c140dc5ca00aa25032362702a8938c8d89c62104c05512618a2130c0d8946e6a4a05512518a2129c060900aa248323424390c11815448c646846312623380c110154488228444703622380c109dc64840aa2421232213894100154480e0703e15171f0a1b0f050d87862103a13441d091b0e05cd47026883810161b1b8b8d854d46c26883611261a0a9a8d04d1068242c343108190a9a8c84d1064e030303717180a1a0c04c985c6a2e2e14341709930b8c4205828682c14161619840a850d054e4302814341418930a1c0604c6e2e26034213191b0900d0848646c2431081101a1088451044606c2037351001a1080451040e0301e03420f091a079c8603806841c12340e1893071c0603406841a30360d180c060dc64302a661803420c189405810c82c68301404320a1993050c86024086412332609180c041dc64200864101324083894038dcdc1c628c0c323606190c028c8d814e03008314404181b021c0600cee32063234033894010450808e070021519010994000dc6400264c001128⟩
def b1900 := chunk m19 0 0 [8307,0x408a,0x2028272,0x302e28b,0x6048382b3,0xa0503e2ca,0xe058442e2,0x40482f2,0x684e4f4,0x6056513]
def b1901 := chunk m19 10 26 [0x1e0805c52b,0x906053a,0x2c54c,0x9836573,0x2a0f066594,0x301086c5ab,0xd0725c4,0x32118785e3,0x1007e5fb,0x3a1288260b]
def b1902 := chunk m19 20 58 [0x4c15068633,0x501686e64a,0x1788866b,0x1608c68c,0x148906ab,0x190746cb,0x1a87c6f4,0x18880714,0x1c07673b,0x7a2109475a]
def b1903 := chunk m19 30 89 [0x2188e772,0x8a24896782,0x268c2a7a,0x280d4a94,0x982a8dcabc,0x9e2c0e4adc,0xa42d8eaaf3,0x2a0f0b0c,0xa62e8f8b2b,0x2d0feb43]
def b1904 := chunk m19 40 120 [0xae2f902b53,0x300c8b73,0xc63310ab9b,0xc434110bb2,0xca33918bca,0xd2389e8beb,0xd63a1eec02,0x368ee431f6c23,0x360f6449fcc3a,0x380f247204c5b]
def b1905 := chunk m19 50 146 [0x398fc48a0ec84,0x3790049a16ca4,0x3b0f44b220ccc,0x3e9044ca28cea,0x4222ed03,0x4190e45a36d2c,0x1144d23cd4a,0x48242d62,0x469244ba48d7a,0x479284c24ed92]
def b1906 := chunk m19 60 175 [0x12a4da52da2,0x4e954fa3,0x1385098afcc,0x13e52190fe3,0x53198ffb,0x519a1014,0x501a902b,0x150589eb04c,0x1565a1f1063,0x15a5b9f9083]
def b1907 := chunk m19 70 207 [0x1585d9ff092,0x581726c2070ab,0x5997c6ea110cc,0x5798070a190e4,0x5b17473223104,0x5e9847522b11a,0x65a59133,0x1886d25d14b,0x6399e6fa6316c,0x619a671a67184]
def b1908 := chunk m19 80 240 [0x651a476a6f1ac,0x671ac77a731c4,0x6e2791e4,0x6b9c07427f204,0x6d9c874a85224,0x72a8923b,0x1d878a8f252,0x79a0326c,0x7b20d28c,0x792152a4]
def b1909 := chunk m19 90 277 [0x7d2312c4,0x7c9fa87a392ec,0x82a4130c,0x802128924732c,0x8221a89a4d34c,0x87251364,0x8b235383,0x8ca3b39b,0x23e92a933bb,0x244952973cb]
def b1910 := chunk m19 100 313 [0x95a6d3f3,0x9827b40b,0x25a9928142a,0x97a689c287442,0x26a9d28d45a,0x276a0a95473,0x27ca2a9948b,0xa429b4aa,2699,0xa72acb7b]
def b1911 := chunk m19 110 339 [0xa82b4be4,0xa9ababfb,0xaaac0c1c,0xaa2c8c33,0xacac4c53,0xae2cec7c,0xac2d2c9c,0xafac6cc4,0xb32d6ce2,0xb6ae4dc4]
def b1912 := chunk m19 120 374 [0xb62eadd3,0xb8b3edeb,0xb82e8bc348e0c,0xbbb50e1a,0xbdb12e54,0xbf31ce6c,0xbd324e7c,0xc1342e94,0xc0b0acbb4ceb4,0xc6b56ecc]
def b1913 := chunk m19 130 410 [0xc4322cd35cee4,0xc632acdb62efc,0xcb366f0c,0xcf346f24,0xd134ef3c,0xd5360f5b,0xd6b6af6b,0x36ede3,0xdb372e03,0xddb7ee2b]
def b1914 := chunk m19 140 445 [0xdf384e3b,0xe238cf82,0xe4ba74c2,0xe63b14e3,0x390e73b7503,0x396e83bd51a,0x3a2eabcb533,0x3a8f03d1552,0x3aeeebd5573,0x3b4f13d958b]
def b1915 := chunk m19 150 471 [0x3c6f33e35ab,0x3d2f73e55ca,0x3df5da,0xf9bf1053,0xfabf706a,0x3fd12b,0x3ef143,0xfd403164,0xfb40917c,0xfec071a3]
def b1916 := chunk m19 160 500 [0x10040d1bb,0x104429274,0x105c31294,0x103c372ac,0x41f2cb,0x41d08c3f2f3,0x10bc77313,0x109c3510c7f333,0x10b43b11487353,0x10f48d36b]
def b1917 := chunk m19 170 533 [0x1124673ec,0x115c7b404,0x44f17483423,0x1154631b48b43b,0x4651cc93453,0x11d48546c,0x11f491484,0x1264b54cb,0x1284c14ec,0x49729cc950c]
def b1918 := chunk m19 180 569 [0x49f2b4d1523,0x4af2e4e353c,0x4b735ce955b,0x4bf33ced57c,0x4c7374f1594,0x137ce55b3,0x4eb3d5295d2,0x13e5055f3,0x13dd13603,0x4ff4351f614]
def b1919 := chunk m19 190 602 [0x141d25623,0x51949d2d633,5339,0x14bd3f543,0x14d54556c,0x53d584,0x152d535bc,0x1565675c3,0x5695e3,0x15ed7f61a]
def b1920 := chunk m19 200 634 [0x160d8b63a]
def layer19 := b1900 ++ b1901 ++ b1902 ++ b1903 ++ b1904 ++ b1905 ++ b1906 ++ b1907 ++ b1908 ++ b1909 ++ b1910 ++ b1911 ++ b1912 ++ b1913 ++ b1914 ++ b1915 ++ b1916 ++ b1917 ++ b1918 ++ b1919 ++ b1920
def m20 : Layout := ⟨545,0xc95a08b990cad9109591c7990cb981c95808c950cc5510b9514f151cad528955447950cc9214f921cb9220f12449521500d1cc0d1938d28b4d252cd2cecd44a8d6090d20fc8253482cf4844b0848e88352484d24864e485120808c970cc5710b9714f171cad7289574479708cd410c541931428ad4607940ccd110c91150511cc51193d128b91253112cf1144ad1609511944c28c0c312cc60a8c195c7254072cfc744bc73134760b07352874d28764e873924769247552076d2070cc9614f961cb9620f16449560ccd310c93150531cc53193d328b93253132cf1344ad360953150901cc9021050253d02cf9044b9048f101960b2544b2d00b44c0b3138b60b4b352cb4d2cb64ecb255c648fc6353464d34664f4651286552466d246150cf1cccf194cf28c8f1964f2548f2d04f44c4f313cf60b8f3530f4d30f64f0f197ca3144a60c0a392ca692ca25785315c5354054d40564fc53934569345552856d285712457d205210ce1968e254ce2d08e44c8e2564e4904e353ce4d3ce64f8e5130e257c931609354494d449650093938969389552c96d2c9355c44d5c451404553446d3447d244357834d783395c3695c3554036d403713437d2838924351782555c26d5c27d342,0x16a0474b40399da055ced00705660573b301c15980852c82ae7640382b2080a58815cec40705621106b00a8ad8011cac008a95e0472af022a578c41ab80ea75c0472ad02a9d6811cab42469580733ac02a9d6011cab06029563715ab02a9d5811caac2249540553aa02395504852a8620d522553a90239549c05aa00aa7500472a81884538d4d69c08e54e0344a60b8ad3011ca9808694a1515a5023952810d294620d480472a4021a5204c1a8c08e5460434a33884510dc568808e5441234a1023950848d284620d400472a0081a4f81cce7c08e53e30169e0299cf011ca78642d3a05339d02394e8449274602d3805339c02394e0485270e2113605339b02394d9c0626808e53414169902394c80c9264242d3004729801924c0405a5c2a2b2e04729701924b8c4225808e52c04149609834b0c422546e2f2a04729518934a011ca50642d28310893023949844924ce0312404729209844885d4e4404e520027290091a4785cce3c04e51e30148e1b8ac7009ca3822491a02728d090a468c41a3004e51870168b0139458c4222800e51207718900294484052200ee31010348703b8c3800ca1c602d0c077186080c42815c61424a90817538402b8c20058a1020290637158302b8c18094a0c246904057182012941048d208620d020571810129408c0d2002e67000571800129401c059fc0ae2fe02527f190b3f015c5f804a4fc11247e180b3e815c5f404a4fa12147d38843e015c5f004a4f870187b02b8bd84149ec6068f405717a08293d1c059e40ea2f2057179181a3c8c059e00ea2f005717808193c1c061dc2e6aee05717708a23b015c5d82468ec12167502b8ba848d1d4602ce8057174091a3a0c421cc0ae2e6014273081a398c059c82e66e405717200a1390c061c46e2ee20571710119388c499c00ae2e0023270190b380c421bc0ae2de02326f0892379c061b82ae2dc30366d0ab8b68c0d1b4e030d805716c090c35815c5ac224cd610186a2a9ab505151a42e2ad21454680a8ab405151a0620cce1454670983330515198e210ca036265092a3205d4d9006c4c81014631b8ab18554d8c06c4c61234620aa9b100d89882468c43106610aa9b080d89846068c01733600aa9b000d8980e02cbe15535f01b12f8c859782aa6bc03625e08922f0c059742aa6ba03625d090a2e9c421706aa6b803625c380c2d8dc556c6a6ab604525b09a22d0d4d56808a4b413445a18832c81149642868b234165802292c050d160e42cae0452570a1a2b9c059586a2aac0452560a1a2b3c4215408a4aa14345519832a9c42150ee6aa804525418a229811494c6468a67216520229290c8d149e02ca2045251191a28bc4214008a4a0303450380b2785ccd3c08a49e70184e3b8ba7054cd3808a49c71264d0a99a68114934e42c9a71084c0a99a60114930624898f0184b1a8ba5811492c664c9404524a1a0b251c42124ee2e920452490992248c4992008a490132448190b241c4211c08a48e132447380c23011491828288c7308450229229c8611008a488712644380c218dc550c64a8843254421883208dd4d0422c4823034401ba9a00458900e02c7e77353f09291f8c510f824a47c32343e390b1e84948f464687af0163c09291e0c8d0f1e2107612523b381a1dbc058e86e667412523a780c1c9dc5ce424a47271263809291c1c858e0e2106e12523718921bbc060d860a86a105235181a1a9c058d020a46870183303a8998c0d8c80ea264303432380c1881544c4646c6037353002a8980c510c0602c5e77172f02a8978c8d0bc624c5c05512e191a170c858b8e2105a05512d191a16bc060b00aa25811422c381b1581544ac22845630342b780c1501544a824645472182902a894848c8a4e24c5270182802a8941c0d8a0e0304e37192702a8938c4a098286c4a17352509a212054d4902688481216230a9a9184d108c602c4415352209a2110c420846a2e42143421099310050d080282c4071081f3b8b8f850d07c624c3c14341e190b0f1c4207428683a70181c0a1a0e0cc206c06843632361a1b9a8d00d08682288343016193b8b8c80d086424683231261801a10c048d060642c3071081701a10b848d05de0302c034216181b0a80d085420682a7018140a998a00d085064302615331301a1098c4984c6030243717120219090cc98446a2e220432111993088c42040086420341610198407810c83c26481e72180e02190704c9038624c1c70180d3b8c86810c834e2501837170c191b058c8d82c62101431440a181b048dcd424628812701808191a041c8601c64680e312607380c030450818e06c0c7018053b8c82848c814e250083038030a0c0104c9808243002132601080c000dc64002648003128⟩
def b2000 := chunk m20 0 0 [0x40b3,8402,0x18080ea,0xa0f9,0xe2f9,0x4842313,0xc0684c33b,0x100785435b,0x140885a372,0x606038b]
def b2001 := chunk m20 10 23 [0x16090683aa,0x806e3c2,0x1c098723d2,0xa84459b,0x280c87a5c4,0x2e0e07e5db,0xf0845f3,0xd88a60c,0xc090623,0x10052644]
def b2002 := chunk m20 20 53 [0x1185865b,0x1285e67b,0x1206668a,0x50188966a3,0x561b09e6c4,0x4e1c0a46dc,0x5c190ac6fc,0x6a1d0b2712,0x8272a,0x1e098742]
def b2003 := chunk m20 30 82 [0x7c220a0763,0x76238a677b,0x80230b67a3,0x86248b87bb,0x9c7db,0x94288ae7fb,0x9a2a0b081b,0xaa832,0x2d0ba849,0xc2a7b]
def b2004 := chunk m20 40 109 [0xbc330fca9b,0xc035110abc,0xc636914ad3,0xca3811aaf4,0xc83a11eb0b,0xd239124b23,0xd83b92cb44,0xd03c932b5c,0xde3993ab7c,0xec3d940b92]
def b2005 := chunk m20 50 143 [0x3e902bab,0x3e106bc2,0x40144be2,0x3f9044294cc03,0x42152c11,0x10e48a18c33,0x1124aa20c53,0x10c4c226c6b,0x11851a2ec8b,0x1164713853a38cb3]
def b2006 := chunk m20 60 169 [0x12855a40cd3,0x1204b93c56a48cf3,0x1264d13e57a50d13,0x13658256d2b,0x14252a5ed4b,0x14854264d6b,0x1545726cd8a,0x15858a70d9a,0x1645b992f0b,0x1685d198f1a]
def b2007 := chunk m20 70 196 [0x5e9c8f33,0x5b1cef4b,0x172601d6f6c,0x16a619dcf84,0x178611e6fa3,0x17e629ecfb3,0x18e69a1afd4,0x1946ba22ff4,0x18c6d22900c,0x6723102b]
def b2008 := chunk m20 80 231 [0x669a06f23b04b,0x1ac7d243063,0x1a46c9c07f24b07b,0x1aa6e1c281253093,0x1ba82a590a3,0x1c6792790cc,0x1d47e27d0e4,0x731da80283103,0x1d2781ea8228711b,0x789f08428b133]
def b2009 := chunk m20 90 263 [0x1f280a8f14c,0x1fa83a93164,0x85a33183,0x87a3f1a4,0x214892471c4,0x21c8aa4f1db,0x22c8da611f4,0x23495267213,0x23c9326b234,0x24496a6f24c]
def b2010 := chunk m20 100 300 [0x9726326b,0x2689ca99282,0x9da7f29a,0x9d2892b2,0x27aa12912cb,0xa02952e2,0x28ca5a9b2fa,0x29cab3,0x2a0aca,0xa92babb3]
def b2011 := chunk m20 110 324 [0xa8ac0bca,0xaaac6c2c,0xac2cec4c,0xaa2d4c64,0x2b8c84,0x2b6afadccac,0x2ccccb,0x2c4b4ae0ceb,0x2cab62e2d0b,0x2dad23]
def b2012 := chunk m20 120 358 [0xba2f6dbc,0x2e6bbafedd4,0x2f4bf350deb,0x2fac0b58e03,0xc2324e23,0xc4330e3c,0x306c5b38e54,0x30ec7340e63,0x31eca354e74,0x326d1b5ce8b]
def b2013 := chunk m20 130 393 [0x32ecfb60ea4,0x336d3364eb4,0xd3b56ecc,0xd7b68ee2,3506,0xdab72de3,0x370dfa,0xddb7ce13,0x382ee9,0x38d312]
def b2014 := chunk m20 140 420 [0x386e4b9f32a,0x38ae5ba734b,0xe43ab363,0x39ae83b5383,0x3a4ebbb73a2,0xec3bd3b2,3882,0xf03d0fdb,0xf13d8ffb,0xefbdf013]
def b2015 := chunk m20 150 446 [0xf23e70c4,0x3d70dc,0xf3bdd0fb,0x3d4f8beb113,0xf93ef12a,0xfcc0d18b,0xfec171ac,0x3f10041d1cc,0x3f901c231e3,0x1024111fb]
def b2016 := chunk m20 160 479 [0x103c2721a,0x4150845123b,0x41b0ac57253,0x10bc3b293,0x10b4492ab,0x43510c552c4,0x10f45b2db,0x113c5d2f3,0x46731b,0x45f1bc81333]
def b2017 := chunk m20 170 509 [0x4651d48b354,0x11b49136c,0x47b20c9d38c,0x48925c9f3ab,0x4993ba,0x4a32a4b53d3,0x4af2ecc13db,0x4c3343,0x1324d7393,0x133cdd39b]
def b2018 := chunk m20 180 541 [0x4df3c3,0x4f33e1]
def layer20 := b2000 ++ b2001 ++ b2002 ++ b2003 ++ b2004 ++ b2005 ++ b2006 ++ b2007 ++ b2008 ++ b2009 ++ b2010 ++ b2011 ++ b2012 ++ b2013 ++ b2014 ++ b2015 ++ b2016 ++ b2017 ++ b2018
def m21 : Layout := ⟨452,0x89590c7990c95808b950cad5109551c7950cb921c9520cc0d10b4d14ecd1ca8d2890d4474d14f481cb0820e88448c8252482ce4844a086088848e0808b970cad7109571c79708c5410ad42879408c910cc5110b9114f111cad1289514479110c0c192cc28a8c6074c14fc71cbc71934728b07252872ce8744a47608c73124760a07352074d20764e070cb961c95608c930cc5310b9314f131cad328953447930cc9014f901cb9020f10449501500b1cc0b1938b28b4b252cb2cecb44a8b6090b20fc6253462cf4644b0648e86352464d24664e46512060cccf10c8f1504f1cc4f193cf28b8f2530f2cf0f44acf6094f1944a28c0a312ca60a8a195c5254052cfc544bc53134560b05352854d28564e853924569245552056d2051508e1cc8e2104e253ce2cf8e44b8e48f0e19609254492d00944c093138960b49352c94d2c964ec9255c448fc4353444d34464f4451284552446d24425783315c3354034d40364fc33934369343552836d283712437d203355c24d5c251402553426d3427d242,0x990389cc855ce6407053005739801c14c004125c08e52e0454960399cb0154e5808e52a05539502394a84852504aa728047294180a498154e4c08e5263106920a8ac9011ca48086922047291021a488c41a4008e52012348f0399c7811ca3c20291c37158e0299c7011ca3822491a05338d0239468485234620d1805338c0239461c05a2c0a671604728b18844505c562808e5140324890a8ac4811ca240649121106880239440105220260d0e047287020a439c4221808e50c3216850239428449214602d08047284090a421c4220c08e50630188202394104c1a08221102173381013940009ca002428fe02727f180a3f009c9f8620cfa07717d00293e01dc5f00064f810147b03b8bd84059e82ea6f405717a00b13c815c5e404a4f21234780b99bc015c5e004a4f03014771b8abb815c5dc04a4ee11247602b8bb00949d82428ec31067502b8ba80949d4e02ce805717401293a0c421cc0ae2e6105273180a3901d45c80ae2e430347103a8b8815c5c42064e270167003a8b8015c5c06030de17156f02b8b7848d1b80ae2dc12346e088336815c5b40284da10346c0b99b6015c5b00284d830166b02b8b5808c9ac642cd405716a01193504491a8602cd205716901193484851a4e210d00571680119341c0619c2ae2ce303467180b33055c5982064cc7018650b8bb2815c594224cc8057164090b32044218c0ae2c6112463180c31054558828a8c214546118833005d4d8006c4be15535f01b12f848d1782e66bc15535e01b12f0c051746e2aba15535d01b12e84491702aa6b803625c090a2e0c4196c6aa6b603625b380b2d0554d6806c4b43108593a9aac81149642688b037155802292c050d15c6a2aae0452570a1a2b9c4195808a4ac14345619832a81149542868aaf108543b8aaa01149506468a6045253191a299c4194808a4a43034510b99a88114944e02ca01533500229281c8593c2a669e04524f1892279c059382a669c04524e190a273c421342a669a04524d780c260114930682c9604524b0992258c8592808a49413244a180b248d4552408a49213244938842401149202828903306483884239dc5d1c08a48e7126460229231c85918e2108a045245189222bc0611008a488330843192a210dd4d0822c4843014413b8aa08494904646880125240191a201c418fc24a47e70343e1b999f04948f9e02c7a12523d390b1e04948f062487870163b09291d8c850ede2107412523a780c1c84148e4606870105238380b1b81d44dc60686e30163603a89b040c8d8e0306a37353502a89a8c510d00aa268323434190b1981544cc64686670163202a8990c8d0c8e2106205513108a1188c0d0c4e02c6037333002a89804508c0e0305e77172f02a897848c8bce24c5c05512e0919171c858b8e2105a05512d0919168c490b5e0305805512c381b1581544ace06856f0182a02a8950c860a40aa252312629180c1405c54a02a6a501344270a9a9384d109c220c4c1434260a0b12850d094642c48143424180b11854548c2868467108220a1a1104c188862104237352101a1108451080068440123420190b0f80d087c24683e70161e01a10f048d078e2103a03421d081a0e8c058702e663803421c180c0d8dc5c6c2a663603421b18930d054cc6806843432161a18840c854cc64068432112419380c0c0d45c6008643033261702190b8d0585ce2102c77171602190b04c9058624c2a04321509920a8c85854e2102804321409920a1c0604c086426141413398409010c848e430220432113893089c06040646c1e37350f18a2078c05838ee2e1c32340e1893068c8d034642c1a71080c191a063c0602c22841670360a08a1050c0d029e03012123209390c04048c820e24c10701807181b038c060186e320c05310618940285c5c14264c08151704099302044200c282c061308020992010c86004264802112601180c000dc64000644003128⟩
def b2100 := chunk m21 0 0 [0x40fb,0x80a123,0x180e13a,0x10152,0xc16b,0x8182,0x16363,0x481e382,0x14090683a3,0x180a06e3ba]
def b2101 := chunk m21 10 25 [0x1c0b0763db,0x1a0c87a3f2,0x220b88040a,0x260d88842b,0x200e08e443,0x2a0c096463,0x340e89c479,0x3c1186a613,0x4013070622,0x148a063b]
def b2102 := chunk m21 20 50 [0x110a4653,0x4a160aa674,0x42178ae68c,0x50170b66ab,0x56188ba6bb,0x1987e6dc,0x1b0866fc,0x1908c714,0x74733,0x721e094753]
def b2103 := chunk m21 30 85 [0x210c076b,0x1f08a260c6783,0x20890268cc79b,0x248d07ab,0x278b47d3,0x2a0c27eb,0xa22b0c880a,0x298b02e0ce822,0xb22f0d483a,0x2f8ca853]
def b2104 := chunk m21 40 112 [0x310d286b,0x358e69fb,0x368eca0a,0xde3d124a23,0xdc3e928a32,0xe44013aa54,0xea42140a74,0xe243944a8c,0x3c94aaac,0x3c0f845952ad4]
def b2105 := chunk m21 50 145 [0x41958aeb,0x3f90c4695eb03,0x4111247164b1b,0x45168b2b,0x4892cb4b,0x12049932b6b,0x12a4c16eb8a,0x12e4d174ba2,0x13853222bba,0x13e55a2abdb]
def b2106 := chunk m21 60 172 [0x4d94257232bfb,0x4f14658a38c12,0x521505c23ec2b,0x539665da46c4a,0x551605ea4ec6b,0x5696a5f254c83,0x16c5ca5cca3,0x1785fa62cb9,0x18cdaa,0x182649b8dc3]
def b2107 := chunk m21 70 197 [0x186669c0ddb,0x180681c6deb,0x18a6a1f2e14,0x661f8e2c,0x19067a00e4b,0x659a46b206e63,0x1a66c20ce72,0x1b473a24e83,0x1bc7622cea4,0x6c9c277a34ec4]
def b2108 := chunk m21 80 230 [0x6e9c87923aedb,0x1ca74a40ef3,0x1d07a248f0a,0x759e284a50f23,0x771ec86256f33,0x1f07f266f53,0x1ee82a6af6b,0x7da0485a6ef84,0x1fe87272f9b,0x21087a76fb3]
def b2109 := chunk m21 90 260 [0x228fcb,0x2208c242fe3,0x2268da4d004,0x8ba5301c,0x23c9125f03c,0x24a9626105b,0x25b06a,0x2649a27108a,0x26c9d27909a,0x27ca4b]
def b2110 := chunk m21 100 290 [0x280a6b,0x27aa83,0xa1aa8b53,0x284a2ab2b73,0xa42acbb3,0xa62b8bd4,0x28ea7abebf4,0x296a92c4c0b,0xa9ab0c24,0xabac8c43]
def b2111 := chunk m21 110 323 [0xadac2c63,0xaf2ccc7b,0x2d0ccb,0x2ceb62e0ce4,0xb5ae6cf3,0x2deb9326d0b,0x2f2d23,0x2eabeb0cd33,0x2f0c0316d4c,0xbe31cd5c]
def b2112 := chunk m21 120 356 [0x306c3b2ad74,0x314c8b2cd8b,0x324d93,0x330cda,0xcd33ad03,0x33ed12,0xd1b510b2,0x34ad535f0ca,0x34ed63610e2,0xd6b670f2]
def b2113 := chunk m21 130 381 [0x368e0b,0x36ee8a,0xdd388eab,0x36cde390ecb,0x372df396ee2,0xe038cf4b,0xdfb9af63,0xe1b94f7c,0x38ef93,0x3a6fd3]
def b2114 := chunk m21 140 410 [0x39eebbbefeb,0x3a4ed3c700c,0xeb3cb024,0xeebc1043,0x3c4f3beb062,0x3d0f5be3083,0x3dcfa3ef093,0xfc3ff0bb,0x3f7014130d3,0x3fd02c150eb]
def b2115 := chunk m21 150 441 [0x10341d0fb,0x107c2910a,0x42b0db,0x431103]
def layer21 := b2100 ++ b2101 ++ b2102 ++ b2103 ++ b2104 ++ b2105 ++ b2106 ++ b2107 ++ b2108 ++ b2109 ++ b2110 ++ b2111 ++ b2112 ++ b2113 ++ b2114 ++ b2115
def m22 : Layout := ⟨358,0x4499089550c7950c95208b4d0ca8d1090d1c74d0cb081c8c814e481ca0828888446c820e0844848089570c79708ad41079408b910cad1109511c79108c0c10a8c2874c0cbc710b0714e871ca47288c7447071924728a07606c7252072ce07449c7608470c95608b930cad3109531c7930cb901c9500cc0b10b4b14ecb1ca8b2890b4474b14f461cb0620e86448c6252462ce4644a066088648e0608c8f0cc4f10b8f14f0f1cacf2894f4478f10c0a192ca28a8a6074a14fc51cbc51934528b05252852ce8544a45608c53124560a05352054d20564e050cc8e14f8e1cb8e20f0e4494e150091cc091938928b49252c92cec944a896090920fc4253442cf4444b0448e84352444d24464e4451204195c3254032cfc344bc33134360b03352834d28364e833924369243552036d203255c248fc2353424d34264f4251282552426d2427d1c1,0x2042ae7020382800389c00954e0008e4fe05537f02393f84411f808e4fc04347d0399be811c9f00a66f804727c090a3d814cdec08e4f630147a0299bd011c9e8620cf215157902393c80c91e008e4f004147818833b8dc55dc08e4ee11247602393b04851d8620cea047275180b3a0144dd008e4e831087302393984c19c808e4e403047218843885c4dc404e4e002727008823781dc5bc0064dc07716e080a3685ccdb40ae2da02526c02b8b600949b02428d605716b0129358c051a80ae2d402526a188334815c5a420a4d007516802b8b4040c9a06028ce07516702b8b38c059980ae2cc1234650b99b2815c5940284ca1014641b8ab2015c5900464c811246302b8b1808c98c2428c631066202b8b1008c988e02cc20571610119308c421802ae2c030345f0ab8af840c97ce02cbc07315e0ab8af0c061740ae2ba12165c02b8ae0449170202cb605715b090a2d8c421680ae2b401225a180c2c85151602e66b015535801b12b8554d5c06c4ae1214561aa9ab00d89586028aa15535501b12a8c419506a2aa80452540a1a29811494c2868a67106520229290c8d1442e66a2045251180a281dc55402a66a0045250189227854cd3c08a49e32144f388327054cd3808a49cf0164d0a99a68114934e2109837154c02292604c912c6a2a9604524b0992258c4192808a49414144a1983248114924282892f108480229241c8591c08a48e312447380b23011491864288cf108450229229c0611008a4883306441884218dd4d0c22c484125242191a208dccd0424a4827014403b8aa0049490062487e12523f190a1f9c418f824a47cf0163d09291e9c420f020a47830143b03a89d8c0d0e80ea27410323a380b1c81d44e460307037153802a89c0c8d0dc0aa26e32343718831b01544d822846c3034351b999a81544d422846a70163402a89a048c8d0e42c660551330919198c490cce02c640551320919190c850c9e21062055131091918bc060c00aa260703430380b1781544bc60645ef0182e1b8b9701544b8624c5a05512d190b168c420b00aa25831242c380c158d4d4ac26885417152a0a1a1485454a42868523106280a1a1404c189c28684e7108261b8a9300d089824684a034225091a128c418900684481034230b999180d088c602c4415332201a1110c858842a66420342210892108c058802a6640034220090a101c4207c2a663e03421f380c0f010c878682c3a04321d09920e8c8587008643813241c180b0d8d4546c08643613241b38840d010c86828283433061a38840c9dc5c6408643271261802190c1c85860e2102e04321718920bbc0605808642c3308151b9a8a8c51050646828321613191a099c0584864682471081108a1088c0d044e02c2037331008a1081c0603cee2e1e12320f389307048c838e42c1c71080d0919068c49035e0301830360b181a059c060280a62143218090298848c49824603010151708099303850581c62100c371706099203044981426480a12160518840204c901060300614140319840100c88086430020322011893008c060006e32003128⟩
def b2200 := chunk m22 0 0 [0x408a,0x80c16b,0x181017a,0x14192,0xa1aa,0x38181cb,0x201c1e3,0x481a202,0x581e212,0x802e3b3]
def b2201 := chunk m22 10 24 [0x90323c2,0xa0383da,0x983c3e9,0x2c1008c40b,0x301189442b,0x2a1289a443,0xd8a2463,0xd03a140aa48b,0x110b04a2,0xf848148b64ba]
def b2202 := chunk m22 20 48 [0x1084c150bc4d2,0x138c04e2,0x62612,0x581a08e62b,0x5c1c096643,0x561d89c653,0x601f8c867c,0x1b8cc694,0x661d0d26b3,0x1b07a208d66cb]
def b2203 := chunk m22 30 77 [0x7c218da6da,0x228a46eb,0x248ae70c,0x88260b472c,0x90278ba743,0x280a875b,0x298be772,0xac2e0de78b,0xb2308e279b,0x318ce7ba]
def b2204 := chunk m22 40 106 [0x310d87d2,0xca350e07eb,0x340e4802,0x370e681a,0x3a900913,0x3b90892b,0x3a10e93b,0xf44594095b,0x3c8f848146973,0xfe4695298b]
def b2205 := chunk m22 50 133 [0x106499589ac,0x3f10c4b15e9cc,0x411124c9629e3,0x114479669fc,0x11c4d96ca1b,0x1244c172a33,0x12a4e976a43,0x13ea5a,0x13c5114aa7b,0x5094ea92]
def b2206 := chunk m22 60 164 [0x1485317cab2,0x55a0caca,0x5415c5a212ae2,0x551605c21ab03,0x15a5d220b1b,0x5916a5fa28b3b,0x5b97860230b5a,0x5ea34b6a,0x6099cc03,0x621bcc12]
def b2207 := chunk m22 70 188 [0x18e689c4c2b,0x619926a9ccc43,0x631966c1d2c52,0x19a699ecc6b,0x1986d1f2c83,0x1a06b9f8c9c,0x6a1fecb3,0x7020eccb,0x6e1c876214ce3,0x6f9ce7821cd04]
def b2208 := chunk m22 80 219 [0x1c679222d1c,0x1d476a2ad3b,0x779e881232d52,0x7a9f07f23ad6b,0x7da028223cd7b,0x82a18d93,0x21087a2cdab,0x2168922edc3,0x89a36dd3,0x8e23edf1]
def b2209 := chunk m22 90 247 [0x242983,0x2489a3,0x9024c9c3,0x91a509da,0x254a63,0x25296a7ca83,0x96284a9a,0x266ac3,0x25e9ba80adb,0x2649d28aafc]
def b2210 := chunk m22 100 276 [0x9b28eb14,0x9ea82b34,0xa2292b52,0xa529cb83,0x29aa8aaab9c,0xaa2d8baa,0xababcbbb,0x2b4b0ad0bcb,0x2bab22d2bdb,0xb2adcbe3]
def b2211 := chunk m22 110 307 [0x2deb92,0x2e2ba2,0xbb2f4e02,0xbc2fae12,0x2fec63,0x2fcc7a,0x308cd3,0xc0b0ecea,0x306c4b24d0b,0xc332ad23]
def b2212 := chunk m22 120 331 [0x316c7328d63,0xc8b2ed73,0xcc33ed9b,0x336d1350db3,0x33cd2b52dcb,0x34cdda,0xd5b60dea,0xd8b6ee0b,0xda378e1b,0x37ee22]
def layer22 := b2200 ++ b2201 ++ b2202 ++ b2203 ++ b2204 ++ b2205 ++ b2206 ++ b2207 ++ b2208 ++ b2209 ++ b2210 ++ b2211 ++ b2212
def m23 : Layout := ⟨269,0x44950890d0c74d0c8c80ca08108881c6c81c848446080449708794089510c79108a8c1074c08b070ca47108c71c70710a07286c714e071c9c7288474468760607089530c7930c95008b4b0ca8b1090b1c74b0cb061c8c614e461ca0628886446c620e064484608b8f0cacf1094f1c78f08c0a10a8a2874a0cbc510b0514e851ca45288c5447051924528a05606c5252052ce05449c5608450cb8e1c94e0cc0910b4914ec91ca89289094474914f441cb0420e84448c4252442ce4444a046088448e0414fc31cbc31934328b03252832ce8344a43608c33124360a03352034d20364e0320fc2253422cf4244b0248e82352424d24264e4251202551c16d1c1,0xca25536502393201c4d900a66c80472630299b1811c98c2208c4047262020a30811c9842428c0047260080a2f8144d7c08e4be31065e02392f00c1178220cba04725d18842e009c96c0ee2b600125a0b89ad015c56804a4b205715901292c84411600ea2b005715808192b81d455c0ae2ae3014560b99ab015c5580284aa05715501192a84851500ae2a8023254180a29815c54c0464a63106520ab8a9040c9486028a20731510ab8a88c059402e2aa0057150089227815c53c24289e11064e02b8a70048938602c9a05714d0109268c421302ae29830184b0b89a58d54d2c06c49415534a01b125044112408a4921434480b99a4011491c2a668e045247190a23054cd1808a48c7014450a99a28114914e20c8835154402292204c910c08a4861414433883211dc550808a4843124410229208c85104e20c80045240380b1f8544cfc08a47e71083e02291f0cc18f408a47a13043d38841e0dcccf024a47612523b190a1d04948e8e0287212523938831c04148dc0ea26e103237180a1b01d44d8602c6a055135191a1a0dcccd00aa268114234180a199dc54cc0aa26612323318921901544c824646432143238831881544c4246462f0163002a898048c8c0e2105e05512f381a1701544b860645cf0162d03989681544b4e0305805512c190b1581544ac62485630162a02a8950c850a8e210520551290891149c060a02a2a501434270a1a138c4189806844c1234250b999280d08942028483715240a999200d089022484615332301a111848508c620c4415332201a1111c058842a66420342211884100dc548008644013241f1a8a8f810c87c26483e31061e02190f0505078660c3a04321d0a0a0ebc4207008643872161b02190d8c4906ce02c3404321a190a0d3c4206408643270181802190c0cc186062102e371517191a0b0c8d058620c2a114215181a0a0dccc502284287016130919099c85848246424312412380b08848c844642822f108100919083c0603c60681e30160e0819071c060346e2e1a05310d189306014c430642c1831080b0298858c4902ce0301414160909920484858202648101016070a8a8384c901c62100c1414060983030c420146e2e0a03220518930200c8810642c08310803019101844900ce030040412021984008c86000624c003018⟩
def b2300 := chunk m23 0 0 [0x80a0c2,0x100e0d1,0x121b2,0x20161cb,0x301c1e3,0x18201f3,0x402621b,0x1a233,0x501e252,0x180882826a]
def b2301 := chunk m23 10 24 [0x902a279,0xb8403b3,0xc8463cb,0xb04a3db,0xe0503fa,0x360e858412,0x3e148a242a,0x44170aa44b,0xf048180b246b,0x1084c190b8482]
def b2302 := chunk m23 20 48 [0x4e158be49b,0x54198c44ba,0x5a188ca4d2,0x5e1a0ce4e2,0x1a8845d3,0x1c0a45e2,0x76228ac5fb,0x1b87a248b4613,0x1d07e260ba622,0x82238d463b]
def b2303 := chunk m23 30 73 [0x80270d8653,0x88258dc66c,0x240e0683,0xa869b,0xa02c0c06b3,0xa62d8c86d4,0x2b8cc6ec,0x2f0c270b,0xc6340e4722,0xd2358de73a]
def b2304 := chunk m23 40 104 [0xda388e674a,0x3a9087d3,0x3c1107eb,0xe83d118803,0xee3e11e812,0x3f13e823,0x3e90249144843,0x1004b148852,0x4395086b,0x419164a154883]
def b2305 := chunk m23 50 131 [0x4311c4c95a8a4,0x1144d95e8bc,0x1224a9648dc,0x1304e96a8f2,0x4f142902,0x1405194c923,0x5296c939,0x14e561d8952,0x5495c599de96a,0x559605a1e4982]
def b2306 := chunk m23 60 157 [0x1625b9e8992,0x5c98c9f3,0x5c192a02,0x5f1a8a13,0x176609aea2a,0x5e986661b6a43,0x180679bca53,0x62990671cca73,0x196689d0a83,0x1a46c9daa9b]
def b2307 := chunk m23 70 184 [0x6a9b8711e0ab3,0x6c1be719e6acb,0x701eaada,0x1ca751eeaf2,0x759e2b03,0x771ecb13,0x1f282a,0x1f8863,0x7c1fe87b,0x7da0289b]
def b2308 := chunk m23 80 211 [0x1fc8b3,0x81a0e90b,0x20c84a3492b,0x85a2494b,0x21c8aa38963,0x2228c23a97b,0x23298b,0x8fa469ab,0x9124c9bb,0x9425c9cb]
def b2309 := chunk m23 90 241 [0x95a669d3,0x2689b2,0x9c276b29,0x27aa1a,0x9e27ea6b,0xa0a8eaa3,0xa2292aba,0x28ca5a9ead2,0xa62a2aea,0xa92b0b0b]
def b2310 := chunk m23 100 264 [0xaaab8b1b,0xafac8b32]
def layer23 := b2300 ++ b2301 ++ b2302 ++ b2303 ++ b2304 ++ b2305 ++ b2306 ++ b2307 ++ b2308 ++ b2309 ++ b2310
def m24 : Layout := ⟨195,0x444d088880c6c80c8481c608001d4044910874c088c70c70708a07106c70c9c7108471c6872860744547044930890b0c74b0c8c60ca06108861c6c61c846446060894f0c78f08a8a1074a08b050ca45108c51c70510a05286c514e051c9c52884544685606050c94e08b490ca89109091c7490cb041c8c414e441ca0428884446c420e04448440cbc310b0314e831ca43288c3447031924328a03606c3252032ce03449c36084314f421cb0220e82448c2252422ce4244a026088248e02351c14d1c164dc151180,0x27894cd3c08e49c07134e0239268144d3408e49a11044c02392600c112c08e49631064a03b8a4815c52404a49007514802b8a4040491c2e268e057147011923015c51804648c1104450ab8a2840c9100e6288157144180a21815c50c24288405714200912104051040ae282021241188320055c500602c7e05713f08841f0d54cf806c47a17133d0a999e81148f02a667804523c18821d81148ec28287404523a190a1c81148e460287015133802291c1c418dc08a46e13043718831b01148d8e2106a37133509291a04948d062086607513308191901d44c860286237333102a89884508c00aa260123230190a1781544bc24645e70142e02a897048c8b8e20c5a05512d1819169c050b00e625805512c380b158dc54ac0aa25631242a02a8950c850a8620c520551290891149c058a00aa250121228388413895449ce0304c1434250b999280d08902a6648034224090a11854cc8c0684463014220a999100d0888620c4235152102191084c908008644014142038830f9dc547c08643e31241e02190f0c85078e20c3a04321d380b0e0544c7008643871081b02190d8cc186808643413041a38840c8c8d0606e6630114218180a0b9dc545c24642e31241609190b0c85058e20c2a123215780b0a048c850e210263034120819091c058440e62223018100298880c8583c0a621e31240f180b07014c43864281c71080d0298868448834e0301817150c099205854542c26481611060a0a0a0504c18242828127108080191040c8581c06440e112407180b0300c881824280c7108050191028c060100824083306041884018dc5c0c624c043216021884008c49004e030001308⟩
def b2400 := chunk m24 0 0 [41,0x10100e2,0x18160fa,0x81a10a,0x20221e3,0xe1f2,0x502620b,0xc0602c223,0x1207030232,0x802824a]
def b2401 := chunk m24 10 22 [0x7832262,0x902e27b,0x2a292,0xd85036b,0xf056383,0x341005c39b,0x3a110603aa,0x483ba,0x46130643da,0x1286a3e9]
def b2402 := chunk m24 20 45 [0x150aa402,0x1385a198b041a,0x1485e1b8b843b,0x581c0be453,0x621a0c6473,0x6c1c8cc489,0x1d890513,0x1d096522,0x200ac533,0x7a218b254a]
def b2403 := chunk m24 30 69 [0x1f88a270ba563,0x84288c0573,0x23894280d0593,0x9a298d25a3,0x2a0b65bb,0xae2f0c85d3,0xb4308ca5eb,0xc45fa,0x338d4611,0x360f0652]
def b2404 := chunk m24 40 95 [0x378fe66b,0xd639104683,0xdc3a10c69b,0x389126ab,0xec3d1266c3,0x3c8f84692c6e3,0xfc429326fb,0x4091047936713,0x421164813a72b,0x4613c73b]
def b2405 := chunk m24 50 125 [0x4912a752,0x4a12e76a,0x1304e18878a,0x1344f98c79a,0x5094e7ca,0x140519627e3,0x14a559707f3,0x1505697680a,0x5515e5997c81a,0x1605a98282a]
def b2406 := chunk m24 60 147 [0x16c5e18a83b,0x1726018e84b,0x61990862,1634,0x6499e6ca,0x659a46f3,0x671a870b,0x689ac722,0x6b9b675b,0x6d1cc772]
def b2407 := chunk m24 70 172 [0x6e9c6783,0x701d0793,0x749d87b3,0x779e87ba,1961,0x7c1f67fa,0x1f4822,0x7ea04843,0x200852,0x8321686a]
def layer24 := b2400 ++ b2401 ++ b2402 ++ b2403 ++ b2404 ++ b2405 ++ b2406 ++ b2407
def m25 : Layout := ⟨133,0x43c80c6080018c04407086c7088470c687106071c5470444b088860c6c60c8461c6060448f0874a088c50c70508a05106c50c9c5108451c6852860544545089090c7490c8c40ca04108841c6c41c8444460408b030ca43108c31c70310a03286c314e031c9c32884344683606030cb021c8c214e421ca0228882446c220e0244842251c12cdc1449816080148d80,0x7005133802391b811c8dc22086c07513602b89a815c4d40464680731340ab89a04048cc2e2666057133009119015c4c80424641104310ab8988c050c00ae26011062f2a999781148b82e265c04522d0a899681148b462085804522c09821581148ace20c5412522903a89484048a06e2650055128091913815449c24644e31042602a8930c0c8940e624a055125380a1201544906428460551230891118c050880aa2441212223883108954484e02c4005512018840f85c4c7c2a663e03421e0a998f00d087822083a04321d0a0a0e010c87064283604321b180a0d0544c6808643471061902190c84c1064620c3004321838840b8dccc5c22842c123216190a0a848c854e02828123214388309840c84c602824073112180b088dc54440a62223124100298880c85040620c1e05310f0891079c058380a621c12120e388406814c434e0301815150c099205850502c620c1437150a019105044902406441212140918830400c8820602c0e1513070191038c4201808240c33060502090284c1014e210083216031892018c058086428047108010891009c06000260c001108⟩
def b2500 := chunk m25 0 0 [8274,0x1818102,0x281e11a,0x403024132,0x803828141,0x482c1f3,0x4030202,0x1c213,0x582222a,0x1a09834243]
def b2501 := chunk m25 10 22 [0x8038253,0x2a0b836272,0xc83a282,0xf8542fa,0x1105e313,0x3c1286232b,0x4213868343,0x1206c353,0x1485836a,0x561687238a]
def b2502 := chunk m25 20 47 [0x5c198a63a2,0x1806a1d0ac3ba,0x1906e1d8b23d2,0x1c0b63e2,0x1e88643a,0x781f89a453,0x82238a8463,0x88248ae47a,0x23096278b448a,0x98288ba49a]
def b2503 := chunk m25 30 69 [0x290b04ab,0x2a8b84bb,0xc24ea,0xbc320dc4fa,0xc0338e6513,0xc6348ec52b,0xcc358f253a,0xd8380fe54b,0xde3d902562,0xe43c10657b]
def b2504 := chunk m25 40 95 [0xea3e90858b,0x3f1005a2,0x104429345b9,0x10c4491a5d2,0x441245e2,0x1164812c5f3,0x47130602,0x1284c936612,0x13850a,0x4f148552]
def b2505 := chunk m25 50 116 [0x5014c573,0x146583,0x541565ab,0x569645b2,0x1665c2,0x5c9765fa,0x5e98261a]
def layer25 := b2500 ++ b2501 ++ b2502 ++ b2503 ++ b2504 ++ b2505
def m26 : Layout := ⟨84,0x43080014704387086070c547043c60c6060018a04405086c5088450c685106051c54504449088840c6c40c8441c604088c30c70308a03106c30c9c3108431c68328603445430c8c20ca02108821c6c21c8424460214dc11c9812880144641605c120d80447c0,0x2802391381cc49c2ae24c057126010912855c4942024480571240882118544c8c08a44404522218821081d44800aa24012321f03988f815447c60243c37131e02a88f04488740aa23a12121d18820e0954470e0283605511b18830d0d4cc6806843217131902190c0544c6008643031041702190b84c105808642c7106151b898a848c85024642831041308190901cc448602822053111190a08014c44022442030140f029887848483ce20c1c05310e380b06814c43462101814140b01910584850280644141014090a898480c8824620c100412080982040c4181c08240e7108061b8a830c4901464280a3106040891021c0580c242406710802180c0084c18002608003108⟩
def b2600 := chunk m26 0 0 [0x4062,8305,0x80f9,0x3020112,0x60402612a,0xa0482c142,0x3830152,0x58221ca,0x14068361e3,0x782a1f3]
def b2601 := chunk m26 10 20 [0x902e20a,0x280c83821a,0xd03a229,0x4226a,0x3c1205a27a,0x4013862293,0x46148662ab,0x4c1586a2ba,0x1605e2ca,0x1706c2e1]
def b2602 := chunk m26 20 40 [0x601a08e2fa,0x641b89230a,0x701d87e33a,0x1d08834a,0x7a2109035b,0x2009436a,0x2309637a,0x260a2392,0x9c2a0b43a2,0xa02b0bc3bb]
def b2603 := chunk m26 30 62 [0x298c03cb,0xb02d8c83e3,0xba310ca3fa,0xc6401,0xcc340d841a,0xd4370e0422,0xe23b2,0x398f03ea,0x3a8f43f2,0xf640a]
def b2604 := chunk m26 40 83 [0x104429]
def layer26 := b2600 ++ b2601 ++ b2602 ++ b2603 ++ b2604
def m27 : Layout := ⟨51,0x10704287043060014504385086050c545043c40c60404403086c3088430c683106031c543088820c6c20c8421c6020c981108011c641285c1445011c7c044580,0xc81c44642ae23005711800810b81148580e622c05511502a88a84848504aa22830121302a8898c410482a26240432110219088c4104024641e07310f0809070dc4c380a621c11220d029886848483462081805310c380a05814c42c620c1417130a0191048544c2406441211040802090404c101c08240e710606190a0284488146028081212043883018c058080a220431080109820084418000604003108⟩
def b2700 := chunk m27 0 0 [0x4072,0x80608a,0xc0da,0x20100e9,0xa05026102,0xe0582c11a,0x1206030129,0x1a08028172,0x7832182,0x902e193]
def b2701 := chunk m27 10 19 [0x2a1a2,0xd03e1ca,0x381104e1da,0x3c120541f3,0x10856203,0x1305021a,0x521606c231,0x5a1786624a,0x621a86e252,0x1c07a26a]
def b2702 := chunk m27 20 40 [0x741f88827a,0x782088a28a,0x2108e292,0x240962a1,0x98282,0x9c29a]
def layer27 := b2700 ++ b2701 ++ b2702
def m28 : Layout := ⟨28,0x870010504285043040014304383086030c543043c20c602088010c641105c11c5010c7c01c580444c0,0x100ab88781c443c4aa21c05510e088106810c8300e621605310b090905014c4286024120531091882040544c2006440e0412071882030dc4c1822440a1212051882020c0500c0a220631060209820080c0804620c003108⟩
def b2800 := chunk m28 0 0 [0x4031,0x808072,0x6081,0x28120ba,0x38160c9,0x10060240e2,0x50280f2,0x1a07826122,0x882a12a,0xb036142]
def b2801 := chunk m28 10 17 [0x300e842152,0x340f844162,0x40169,0x1184c179,0x1385618a,0x1485c192,0x60199]
def layer28 := b2800 ++ b2801
def m29 : Layout := ⟨13,0x8500103042830430204341085c10c5010c5801c4c0,0x10255107038883814c4180a620c110205020902048480c20240405110218820080c08042208003106⟩
def b2900 := chunk m29 0 0 [0x806031,0x100806a,0x281208a,0x3814099,0x100581c0a9,0x601e0b9,0x80280ca,0x902c0d2,0xc0360e1]
def layer29 := b2900
def m30 : Layout := ⟨6,0x83000c104241042c00c4c0,0x104a620607110202888104408040604003104⟩
def b3000 := chunk m30 0 0 [0x806029,0x4041,0x200e052,0xc059,0x4818069]
def layer30 := b3000
def m31 : Layout := ⟨2,0x4104200,0x40a22001102⟩
def b3100 := chunk m31 0 0 [0x804021,0x180a031]
def layer31 := b3100
def m32 : Layout := ⟨1,0,0⟩
def b3200 := chunk m32 0 0 [8209]
def layer32 := b3200

end
end OMA.S_mo_265373.MO265373.Hexagon.Certificate

namespace OMA.S_mo_265373.MO265373.Hexagon.Certificate

def segmentRows (t : Layout) (start n : Nat) := (List.range' start n).map (readMeta t)

private theorem segmentJoin (xs : List Block) (n m : Nat) {ys : List Block} {t : Layout} {s : Nat}
    (h : metaRows xs = segmentRows t s n) (k : metaRows ys = segmentRows t (s+n) m) :
    metaRows (xs ++ ys) = segmentRows t s (n+m) := by
  rw [metaRows, List.flatMap_append]
  change metaRows xs ++ metaRows ys = _
  rw [h,k]
  unfold segmentRows
  rw [← List.map_append, List.range'_append_1]

private theorem segmentDone {xs : List Block} {t : Layout}
    (h : metaRows xs = segmentRows t 0 t.size) : verifiedLayout xs t = true := by
  unfold verifiedLayout
  simpa only [beq_iff_eq, segmentRows, List.range_eq_range'] using h

end OMA.S_mo_265373.MO265373.Hexagon.Certificate

namespace OMA.S_mo_265373.MO265373.Hexagon.Certificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
section
private theorem merge1 (f : Block → Bool) (x0 : List Block) (h0 : x0.all f = true) :
    (x0).all f = true := by
  simp only [List.all_append, h0, Bool.and_self]

private theorem merge2 (f : Block → Bool) (x0 x1 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) :
    (x0 ++ x1).all f = true := by
  simp only [List.all_append, h0, h1, Bool.and_self]

private theorem merge3 (f : Block → Bool) (x0 x1 x2 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) (h2 : x2.all f = true) :
    (x0 ++ x1 ++ x2).all f = true := by
  simp only [List.all_append, h0, h1, h2, Bool.and_self]

private theorem merge5 (f : Block → Bool) (x0 x1 x2 x3 x4 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) (h2 : x2.all f = true) (h3 : x3.all f = true) (h4 : x4.all f = true) :
    (x0 ++ x1 ++ x2 ++ x3 ++ x4).all f = true := by
  simp only [List.all_append, h0, h1, h2, h3, h4, Bool.and_self]

private theorem merge6 (f : Block → Bool) (x0 x1 x2 x3 x4 x5 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) (h2 : x2.all f = true) (h3 : x3.all f = true) (h4 : x4.all f = true) (h5 : x5.all f = true) :
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5).all f = true := by
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, Bool.and_self]

private theorem merge8 (f : Block → Bool) (x0 x1 x2 x3 x4 x5 x6 x7 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) (h2 : x2.all f = true) (h3 : x3.all f = true) (h4 : x4.all f = true) (h5 : x5.all f = true) (h6 : x6.all f = true) (h7 : x7.all f = true) :
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7).all f = true := by
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]

private theorem merge11 (f : Block → Bool) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) (h2 : x2.all f = true) (h3 : x3.all f = true) (h4 : x4.all f = true) (h5 : x5.all f = true) (h6 : x6.all f = true) (h7 : x7.all f = true) (h8 : x8.all f = true) (h9 : x9.all f = true) (h10 : x10.all f = true) :
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7 ++ x8 ++ x9 ++ x10).all f = true := by
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.and_self]

private theorem merge13 (f : Block → Bool) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) (h2 : x2.all f = true) (h3 : x3.all f = true) (h4 : x4.all f = true) (h5 : x5.all f = true) (h6 : x6.all f = true) (h7 : x7.all f = true) (h8 : x8.all f = true) (h9 : x9.all f = true) (h10 : x10.all f = true) (h11 : x11.all f = true) (h12 : x12.all f = true) :
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7 ++ x8 ++ x9 ++ x10 ++ x11 ++ x12).all f = true := by
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.and_self]

private theorem merge16 (f : Block → Bool) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) (h2 : x2.all f = true) (h3 : x3.all f = true) (h4 : x4.all f = true) (h5 : x5.all f = true) (h6 : x6.all f = true) (h7 : x7.all f = true) (h8 : x8.all f = true) (h9 : x9.all f = true) (h10 : x10.all f = true) (h11 : x11.all f = true) (h12 : x12.all f = true) (h13 : x13.all f = true) (h14 : x14.all f = true) (h15 : x15.all f = true) :
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7 ++ x8 ++ x9 ++ x10 ++ x11 ++ x12 ++ x13 ++ x14 ++ x15).all f = true := by
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Bool.and_self]

private theorem merge19 (f : Block → Bool) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) (h2 : x2.all f = true) (h3 : x3.all f = true) (h4 : x4.all f = true) (h5 : x5.all f = true) (h6 : x6.all f = true) (h7 : x7.all f = true) (h8 : x8.all f = true) (h9 : x9.all f = true) (h10 : x10.all f = true) (h11 : x11.all f = true) (h12 : x12.all f = true) (h13 : x13.all f = true) (h14 : x14.all f = true) (h15 : x15.all f = true) (h16 : x16.all f = true) (h17 : x17.all f = true) (h18 : x18.all f = true) :
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7 ++ x8 ++ x9 ++ x10 ++ x11 ++ x12 ++ x13 ++ x14 ++ x15 ++ x16 ++ x17 ++ x18).all f = true := by
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, Bool.and_self]

private theorem merge21 (f : Block → Bool) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) (h2 : x2.all f = true) (h3 : x3.all f = true) (h4 : x4.all f = true) (h5 : x5.all f = true) (h6 : x6.all f = true) (h7 : x7.all f = true) (h8 : x8.all f = true) (h9 : x9.all f = true) (h10 : x10.all f = true) (h11 : x11.all f = true) (h12 : x12.all f = true) (h13 : x13.all f = true) (h14 : x14.all f = true) (h15 : x15.all f = true) (h16 : x16.all f = true) (h17 : x17.all f = true) (h18 : x18.all f = true) (h19 : x19.all f = true) (h20 : x20.all f = true) :
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7 ++ x8 ++ x9 ++ x10 ++ x11 ++ x12 ++ x13 ++ x14 ++ x15 ++ x16 ++ x17 ++ x18 ++ x19 ++ x20).all f = true := by
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, Bool.and_self]

private theorem merge23 (f : Block → Bool) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) (h2 : x2.all f = true) (h3 : x3.all f = true) (h4 : x4.all f = true) (h5 : x5.all f = true) (h6 : x6.all f = true) (h7 : x7.all f = true) (h8 : x8.all f = true) (h9 : x9.all f = true) (h10 : x10.all f = true) (h11 : x11.all f = true) (h12 : x12.all f = true) (h13 : x13.all f = true) (h14 : x14.all f = true) (h15 : x15.all f = true) (h16 : x16.all f = true) (h17 : x17.all f = true) (h18 : x18.all f = true) (h19 : x19.all f = true) (h20 : x20.all f = true) (h21 : x21.all f = true) (h22 : x22.all f = true) :
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7 ++ x8 ++ x9 ++ x10 ++ x11 ++ x12 ++ x13 ++ x14 ++ x15 ++ x16 ++ x17 ++ x18 ++ x19 ++ x20 ++ x21 ++ x22).all f = true := by
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, Bool.and_self]

private theorem merge24 (f : Block → Bool) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : List Block) (h0 : x0.all f = true) (h1 : x1.all f = true) (h2 : x2.all f = true) (h3 : x3.all f = true) (h4 : x4.all f = true) (h5 : x5.all f = true) (h6 : x6.all f = true) (h7 : x7.all f = true) (h8 : x8.all f = true) (h9 : x9.all f = true) (h10 : x10.all f = true) (h11 : x11.all f = true) (h12 : x12.all f = true) (h13 : x13.all f = true) (h14 : x14.all f = true) (h15 : x15.all f = true) (h16 : x16.all f = true) (h17 : x17.all f = true) (h18 : x18.all f = true) (h19 : x19.all f = true) (h20 : x20.all f = true) (h21 : x21.all f = true) (h22 : x22.all f = true) (h23 : x23.all f = true) :
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7 ++ x8 ++ x9 ++ x10 ++ x11 ++ x12 ++ x13 ++ x14 ++ x15 ++ x16 ++ x17 ++ x18 ++ x19 ++ x20 ++ x21 ++ x22 ++ x23).all f = true := by
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, Bool.and_self]
def l00 : verifiedLayout layer00 m00 = true := by decide +kernel
private abbrev f01 := fastRaw m00.size (readMeta m00)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok01 : layer01.all (checkBlock (states layer00)) = true := by
  have p0100 : b0100.all f01 = true := by decide +kernel
  exact @transfer layer00 m00 layer01 l00 (merge1 f01 b0100 p0100)
def l01 : verifiedLayout layer01 m01 = true := by decide +kernel
private abbrev f02 := fastRaw m01.size (readMeta m01)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok02 : layer02.all (checkBlock (states layer01)) = true := by
  have p0200 : b0200.all f02 = true := by decide +kernel
  exact @transfer layer01 m01 layer02 l01 (merge1 f02 b0200 p0200)
def l02 : verifiedLayout layer02 m02 = true := by decide +kernel
private abbrev f03 := fastRaw m02.size (readMeta m02)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok03 : layer03.all (checkBlock (states layer02)) = true := by
  have p0300 : b0300.all f03 = true := by decide +kernel
  exact @transfer layer02 m02 layer03 l02 (merge1 f03 b0300 p0300)
def l03 : verifiedLayout layer03 m03 = true := by decide +kernel
private abbrev f04 := fastRaw m03.size (readMeta m03)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok04 : layer04.all (checkBlock (states layer03)) = true := by
  have p0400 : b0400.all f04 = true := by decide +kernel
  have p0401 : b0401.all f04 = true := by decide +kernel
  exact @transfer layer03 m03 layer04 l03 (merge2 f04 b0400 b0401 p0400 p0401)
def l04 : verifiedLayout layer04 m04 = true := by decide +kernel
private abbrev f05 := fastRaw m04.size (readMeta m04)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok05 : layer05.all (checkBlock (states layer04)) = true := by
  have p0500 : b0500.all f05 = true := by decide +kernel
  have p0501 : b0501.all f05 = true := by decide +kernel
  have p0502 : b0502.all f05 = true := by decide +kernel
  exact @transfer layer04 m04 layer05 l04 (merge3 f05 b0500 b0501 b0502 p0500 p0501 p0502)
def l05 : verifiedLayout layer05 m05 = true := by decide +kernel
private abbrev f06 := fastRaw m05.size (readMeta m05)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok06 : layer06.all (checkBlock (states layer05)) = true := by
  have p0600 : b0600.all f06 = true := by decide +kernel
  have p0601 : b0601.all f06 = true := by decide +kernel
  have p0602 : b0602.all f06 = true := by decide +kernel
  have p0603 : b0603.all f06 = true := by decide +kernel
  have p0604 : b0604.all f06 = true := by decide +kernel
  exact @transfer layer05 m05 layer06 l05 (merge5 f06 b0600 b0601 b0602 b0603 b0604 p0600 p0601 p0602 p0603 p0604)
def l06 : verifiedLayout layer06 m06 = true := segmentDone (segmentJoin b0600 30 103 (by decide +kernel) (segmentJoin b0601 35 68 (by decide +kernel) (segmentJoin b0602 35 33 (by decide +kernel) (segmentJoin b0603 31 2 (by decide +kernel) (by decide +kernel)))))
private abbrev f07 := fastRaw m06.size (readMeta m06)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok07 : layer07.all (checkBlock (states layer06)) = true := by
  have p0700 : b0700.all f07 = true := by decide +kernel
  have p0701 : b0701.all f07 = true := by decide +kernel
  have p0702 : b0702.all f07 = true := by decide +kernel
  have p0703 : b0703.all f07 = true := by decide +kernel
  have p0704 : b0704.all f07 = true := by decide +kernel
  have p0705 : b0705.all f07 = true := by decide +kernel
  exact @transfer layer06 m06 layer07 l06 (merge6 f07 b0700 b0701 b0702 b0703 b0704 b0705 p0700 p0701 p0702 p0703 p0704 p0705)
def l07 : verifiedLayout layer07 m07 = true := segmentDone (segmentJoin b0700 28 167 (by decide +kernel) (segmentJoin b0701 37 130 (by decide +kernel) (segmentJoin b0702 37 93 (by decide +kernel) (segmentJoin b0703 38 55 (by decide +kernel) (segmentJoin b0704 33 22 (by decide +kernel) (by decide +kernel))))))
private abbrev f08 := fastRaw m07.size (readMeta m07)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok08 : layer08.all (checkBlock (states layer07)) = true := by
  have p0800 : b0800.all f08 = true := by decide +kernel
  have p0801 : b0801.all f08 = true := by decide +kernel
  have p0802 : b0802.all f08 = true := by decide +kernel
  have p0803 : b0803.all f08 = true := by decide +kernel
  have p0804 : b0804.all f08 = true := by decide +kernel
  have p0805 : b0805.all f08 = true := by decide +kernel
  have p0806 : b0806.all f08 = true := by decide +kernel
  have p0807 : b0807.all f08 = true := by decide +kernel
  exact @transfer layer07 m07 layer08 l07 (merge8 f08 b0800 b0801 b0802 b0803 b0804 b0805 b0806 b0807 p0800 p0801 p0802 p0803 p0804 p0805 p0806 p0807)
def l08 : verifiedLayout layer08 m08 = true := segmentDone (segmentJoin b0800 26 243 (by decide +kernel) (segmentJoin b0801 30 213 (by decide +kernel) (segmentJoin b0802 38 175 (by decide +kernel) (segmentJoin b0803 40 135 (by decide +kernel) (segmentJoin b0804 37 98 (by decide +kernel) (segmentJoin b0805 38 60 (by decide +kernel) (segmentJoin b0806 31 29 (by decide +kernel) (by decide +kernel))))))))
private abbrev f09 := fastRaw m08.size (readMeta m08)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok09 : layer09.all (checkBlock (states layer08)) = true := by
  have p0900 : b0900.all f09 = true := by decide +kernel
  have p0901 : b0901.all f09 = true := by decide +kernel
  have p0902 : b0902.all f09 = true := by decide +kernel
  have p0903 : b0903.all f09 = true := by decide +kernel
  have p0904 : b0904.all f09 = true := by decide +kernel
  have p0905 : b0905.all f09 = true := by decide +kernel
  have p0906 : b0906.all f09 = true := by decide +kernel
  have p0907 : b0907.all f09 = true := by decide +kernel
  have p0908 : b0908.all f09 = true := by decide +kernel
  have p0909 : b0909.all f09 = true := by decide +kernel
  have p0910 : b0910.all f09 = true := by decide +kernel
  exact @transfer layer08 m08 layer09 l08 (merge11 f09 b0900 b0901 b0902 b0903 b0904 b0905 b0906 b0907 b0908 b0909 b0910 p0900 p0901 p0902 p0903 p0904 p0905 p0906 p0907 p0908 p0909 p0910)
def l09 : verifiedLayout layer09 m09 = true := segmentDone (segmentJoin b0900 30 328 (by decide +kernel) (segmentJoin b0901 31 297 (by decide +kernel) (segmentJoin b0902 28 269 (by decide +kernel) (segmentJoin b0903 42 227 (by decide +kernel) (segmentJoin b0904 39 188 (by decide +kernel) (segmentJoin b0905 40 148 (by decide +kernel) (segmentJoin b0906 34 114 (by decide +kernel) (segmentJoin b0907 40 74 (by decide +kernel) (segmentJoin b0908 39 35 (by decide +kernel) (segmentJoin b0909 29 6 (by decide +kernel) (by decide +kernel)))))))))))
private abbrev f10 := fastRaw m09.size (readMeta m09)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok10 : layer10.all (checkBlock (states layer09)) = true := by
  have p1000 : b1000.all f10 = true := by decide +kernel
  have p1001 : b1001.all f10 = true := by decide +kernel
  have p1002 : b1002.all f10 = true := by decide +kernel
  have p1003 : b1003.all f10 = true := by decide +kernel
  have p1004 : b1004.all f10 = true := by decide +kernel
  have p1005 : b1005.all f10 = true := by decide +kernel
  have p1006 : b1006.all f10 = true := by decide +kernel
  have p1007 : b1007.all f10 = true := by decide +kernel
  have p1008 : b1008.all f10 = true := by decide +kernel
  have p1009 : b1009.all f10 = true := by decide +kernel
  have p1010 : b1010.all f10 = true := by decide +kernel
  have p1011 : b1011.all f10 = true := by decide +kernel
  have p1012 : b1012.all f10 = true := by decide +kernel
  exact @transfer layer09 m09 layer10 l09 (merge13 f10 b1000 b1001 b1002 b1003 b1004 b1005 b1006 b1007 b1008 b1009 b1010 b1011 b1012 p1000 p1001 p1002 p1003 p1004 p1005 p1006 p1007 p1008 p1009 p1010 p1011 p1012)
def l10 : verifiedLayout layer10 m10 = true := segmentDone (segmentJoin b1000 31 421 (by decide +kernel) (segmentJoin b1001 26 395 (by decide +kernel) (segmentJoin b1002 33 362 (by decide +kernel) (segmentJoin b1003 29 333 (by decide +kernel) (segmentJoin b1004 40 293 (by decide +kernel) (segmentJoin b1005 42 251 (by decide +kernel) (segmentJoin b1006 40 211 (by decide +kernel) (segmentJoin b1007 39 172 (by decide +kernel) (segmentJoin b1008 35 137 (by decide +kernel) (segmentJoin b1009 35 102 (by decide +kernel) (segmentJoin b1010 38 64 (by decide +kernel) (segmentJoin b1011 37 27 (by decide +kernel) (by decide +kernel)))))))))))))
private abbrev f11 := fastRaw m10.size (readMeta m10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok11 : layer11.all (checkBlock (states layer10)) = true := by
  have p1100 : b1100.all f11 = true := by decide +kernel
  have p1101 : b1101.all f11 = true := by decide +kernel
  have p1102 : b1102.all f11 = true := by decide +kernel
  have p1103 : b1103.all f11 = true := by decide +kernel
  have p1104 : b1104.all f11 = true := by decide +kernel
  have p1105 : b1105.all f11 = true := by decide +kernel
  have p1106 : b1106.all f11 = true := by decide +kernel
  have p1107 : b1107.all f11 = true := by decide +kernel
  have p1108 : b1108.all f11 = true := by decide +kernel
  have p1109 : b1109.all f11 = true := by decide +kernel
  have p1110 : b1110.all f11 = true := by decide +kernel
  have p1111 : b1111.all f11 = true := by decide +kernel
  have p1112 : b1112.all f11 = true := by decide +kernel
  have p1113 : b1113.all f11 = true := by decide +kernel
  have p1114 : b1114.all f11 = true := by decide +kernel
  have p1115 : b1115.all f11 = true := by decide +kernel
  exact @transfer layer10 m10 layer11 l10 (merge16 f11 b1100 b1101 b1102 b1103 b1104 b1105 b1106 b1107 b1108 b1109 b1110 b1111 b1112 b1113 b1114 b1115 p1100 p1101 p1102 p1103 p1104 p1105 p1106 p1107 p1108 p1109 p1110 p1111 p1112 p1113 p1114 p1115)
def l11 : verifiedLayout layer11 m11 = true := segmentDone (segmentJoin b1100 33 512 (by decide +kernel) (segmentJoin b1101 31 481 (by decide +kernel) (segmentJoin b1102 30 451 (by decide +kernel) (segmentJoin b1103 32 419 (by decide +kernel) (segmentJoin b1104 32 387 (by decide +kernel) (segmentJoin b1105 31 356 (by decide +kernel) (segmentJoin b1106 39 317 (by decide +kernel) (segmentJoin b1107 44 273 (by decide +kernel) (segmentJoin b1108 39 234 (by decide +kernel) (segmentJoin b1109 43 191 (by decide +kernel) (segmentJoin b1110 40 151 (by decide +kernel) (segmentJoin b1111 35 116 (by decide +kernel) (segmentJoin b1112 35 81 (by decide +kernel) (segmentJoin b1113 38 43 (by decide +kernel) (segmentJoin b1114 33 10 (by decide +kernel) (by decide +kernel))))))))))))))))
private abbrev f12 := fastRaw m11.size (readMeta m11)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok12 : layer12.all (checkBlock (states layer11)) = true := by
  have p1200 : b1200.all f12 = true := by decide +kernel
  have p1201 : b1201.all f12 = true := by decide +kernel
  have p1202 : b1202.all f12 = true := by decide +kernel
  have p1203 : b1203.all f12 = true := by decide +kernel
  have p1204 : b1204.all f12 = true := by decide +kernel
  have p1205 : b1205.all f12 = true := by decide +kernel
  have p1206 : b1206.all f12 = true := by decide +kernel
  have p1207 : b1207.all f12 = true := by decide +kernel
  have p1208 : b1208.all f12 = true := by decide +kernel
  have p1209 : b1209.all f12 = true := by decide +kernel
  have p1210 : b1210.all f12 = true := by decide +kernel
  have p1211 : b1211.all f12 = true := by decide +kernel
  have p1212 : b1212.all f12 = true := by decide +kernel
  have p1213 : b1213.all f12 = true := by decide +kernel
  have p1214 : b1214.all f12 = true := by decide +kernel
  have p1215 : b1215.all f12 = true := by decide +kernel
  have p1216 : b1216.all f12 = true := by decide +kernel
  have p1217 : b1217.all f12 = true := by decide +kernel
  have p1218 : b1218.all f12 = true := by decide +kernel
  exact @transfer layer11 m11 layer12 l11 (merge19 f12 b1200 b1201 b1202 b1203 b1204 b1205 b1206 b1207 b1208 b1209 b1210 b1211 b1212 b1213 b1214 b1215 b1216 b1217 b1218 p1200 p1201 p1202 p1203 p1204 p1205 p1206 p1207 p1208 p1209 p1210 p1211 p1212 p1213 p1214 p1215 p1216 p1217 p1218)
def l12 : verifiedLayout layer12 m12 = true := segmentDone (segmentJoin b1200 30 606 (by decide +kernel) (segmentJoin b1201 33 573 (by decide +kernel) (segmentJoin b1202 34 539 (by decide +kernel) (segmentJoin b1203 29 510 (by decide +kernel) (segmentJoin b1204 27 483 (by decide +kernel) (segmentJoin b1205 38 445 (by decide +kernel) (segmentJoin b1206 31 414 (by decide +kernel) (segmentJoin b1207 30 384 (by decide +kernel) (segmentJoin b1208 37 347 (by decide +kernel) (segmentJoin b1209 48 299 (by decide +kernel) (segmentJoin b1210 40 259 (by decide +kernel) (segmentJoin b1211 40 219 (by decide +kernel) (segmentJoin b1212 43 176 (by decide +kernel) (segmentJoin b1213 38 138 (by decide +kernel) (segmentJoin b1214 33 105 (by decide +kernel) (segmentJoin b1215 36 69 (by decide +kernel) (segmentJoin b1216 33 36 (by decide +kernel) (segmentJoin b1217 32 4 (by decide +kernel) (by decide +kernel)))))))))))))))))))
private abbrev f13 := fastRaw m12.size (readMeta m12)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok13 : layer13.all (checkBlock (states layer12)) = true := by
  have p1300 : b1300.all f13 = true := by decide +kernel
  have p1301 : b1301.all f13 = true := by decide +kernel
  have p1302 : b1302.all f13 = true := by decide +kernel
  have p1303 : b1303.all f13 = true := by decide +kernel
  have p1304 : b1304.all f13 = true := by decide +kernel
  have p1305 : b1305.all f13 = true := by decide +kernel
  have p1306 : b1306.all f13 = true := by decide +kernel
  have p1307 : b1307.all f13 = true := by decide +kernel
  have p1308 : b1308.all f13 = true := by decide +kernel
  have p1309 : b1309.all f13 = true := by decide +kernel
  have p1310 : b1310.all f13 = true := by decide +kernel
  have p1311 : b1311.all f13 = true := by decide +kernel
  have p1312 : b1312.all f13 = true := by decide +kernel
  have p1313 : b1313.all f13 = true := by decide +kernel
  have p1314 : b1314.all f13 = true := by decide +kernel
  have p1315 : b1315.all f13 = true := by decide +kernel
  have p1316 : b1316.all f13 = true := by decide +kernel
  have p1317 : b1317.all f13 = true := by decide +kernel
  have p1318 : b1318.all f13 = true := by decide +kernel
  have p1319 : b1319.all f13 = true := by decide +kernel
  have p1320 : b1320.all f13 = true := by decide +kernel
  exact @transfer layer12 m12 layer13 l12 (merge21 f13 b1300 b1301 b1302 b1303 b1304 b1305 b1306 b1307 b1308 b1309 b1310 b1311 b1312 b1313 b1314 b1315 b1316 b1317 b1318 b1319 b1320 p1300 p1301 p1302 p1303 p1304 p1305 p1306 p1307 p1308 p1309 p1310 p1311 p1312 p1313 p1314 p1315 p1316 p1317 p1318 p1319 p1320)
def l13 : verifiedLayout layer13 m13 = true := segmentDone (segmentJoin b1300 27 684 (by decide +kernel) (segmentJoin b1301 36 648 (by decide +kernel) (segmentJoin b1302 36 612 (by decide +kernel) (segmentJoin b1303 34 578 (by decide +kernel) (segmentJoin b1304 28 550 (by decide +kernel) (segmentJoin b1305 37 513 (by decide +kernel) (segmentJoin b1306 31 482 (by decide +kernel) (segmentJoin b1307 36 446 (by decide +kernel) (segmentJoin b1308 30 416 (by decide +kernel) (segmentJoin b1309 34 382 (by decide +kernel) (segmentJoin b1310 38 344 (by decide +kernel) (segmentJoin b1311 37 307 (by decide +kernel) (segmentJoin b1312 47 260 (by decide +kernel) (segmentJoin b1313 36 224 (by decide +kernel) (segmentJoin b1314 44 180 (by decide +kernel) (segmentJoin b1315 43 137 (by decide +kernel) (segmentJoin b1316 36 101 (by decide +kernel) (segmentJoin b1317 32 69 (by decide +kernel) (segmentJoin b1318 34 35 (by decide +kernel) (segmentJoin b1319 33 2 (by decide +kernel) (by decide +kernel)))))))))))))))))))))
private abbrev f14 := fastRaw m13.size (readMeta m13)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok14 : layer14.all (checkBlock (states layer13)) = true := by
  have p1400 : b1400.all f14 = true := by decide +kernel
  have p1401 : b1401.all f14 = true := by decide +kernel
  have p1402 : b1402.all f14 = true := by decide +kernel
  have p1403 : b1403.all f14 = true := by decide +kernel
  have p1404 : b1404.all f14 = true := by decide +kernel
  have p1405 : b1405.all f14 = true := by decide +kernel
  have p1406 : b1406.all f14 = true := by decide +kernel
  have p1407 : b1407.all f14 = true := by decide +kernel
  have p1408 : b1408.all f14 = true := by decide +kernel
  have p1409 : b1409.all f14 = true := by decide +kernel
  have p1410 : b1410.all f14 = true := by decide +kernel
  have p1411 : b1411.all f14 = true := by decide +kernel
  have p1412 : b1412.all f14 = true := by decide +kernel
  have p1413 : b1413.all f14 = true := by decide +kernel
  have p1414 : b1414.all f14 = true := by decide +kernel
  have p1415 : b1415.all f14 = true := by decide +kernel
  have p1416 : b1416.all f14 = true := by decide +kernel
  have p1417 : b1417.all f14 = true := by decide +kernel
  have p1418 : b1418.all f14 = true := by decide +kernel
  have p1419 : b1419.all f14 = true := by decide +kernel
  have p1420 : b1420.all f14 = true := by decide +kernel
  have p1421 : b1421.all f14 = true := by decide +kernel
  have p1422 : b1422.all f14 = true := by decide +kernel
  exact @transfer layer13 m13 layer14 l13 (merge23 f14 b1400 b1401 b1402 b1403 b1404 b1405 b1406 b1407 b1408 b1409 b1410 b1411 b1412 b1413 b1414 b1415 b1416 b1417 b1418 b1419 b1420 b1421 b1422 p1400 p1401 p1402 p1403 p1404 p1405 p1406 p1407 p1408 p1409 p1410 p1411 p1412 p1413 p1414 p1415 p1416 p1417 p1418 p1419 p1420 p1421 p1422)
def l14 : verifiedLayout layer14 m14 = true := segmentDone (segmentJoin b1400 25 738 (by decide +kernel) (segmentJoin b1401 31 707 (by decide +kernel) (segmentJoin b1402 37 670 (by decide +kernel) (segmentJoin b1403 34 636 (by decide +kernel) (segmentJoin b1404 35 601 (by decide +kernel) (segmentJoin b1405 30 571 (by decide +kernel) (segmentJoin b1406 33 538 (by decide +kernel) (segmentJoin b1407 36 502 (by decide +kernel) (segmentJoin b1408 28 474 (by decide +kernel) (segmentJoin b1409 37 437 (by decide +kernel) (segmentJoin b1410 31 406 (by decide +kernel) (segmentJoin b1411 33 373 (by decide +kernel) (segmentJoin b1412 38 335 (by decide +kernel) (segmentJoin b1413 36 299 (by decide +kernel) (segmentJoin b1414 40 259 (by decide +kernel) (segmentJoin b1415 45 214 (by decide +kernel) (segmentJoin b1416 38 176 (by decide +kernel) (segmentJoin b1417 43 133 (by decide +kernel) (segmentJoin b1418 38 95 (by decide +kernel) (segmentJoin b1419 32 63 (by decide +kernel) (segmentJoin b1420 31 32 (by decide +kernel) (segmentJoin b1421 31 1 (by decide +kernel) (by decide +kernel)))))))))))))))))))))))
private abbrev f15 := fastRaw m14.size (readMeta m14)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok15 : layer15.all (checkBlock (states layer14)) = true := by
  have p1500 : b1500.all f15 = true := by decide +kernel
  have p1501 : b1501.all f15 = true := by decide +kernel
  have p1502 : b1502.all f15 = true := by decide +kernel
  have p1503 : b1503.all f15 = true := by decide +kernel
  have p1504 : b1504.all f15 = true := by decide +kernel
  have p1505 : b1505.all f15 = true := by decide +kernel
  have p1506 : b1506.all f15 = true := by decide +kernel
  have p1507 : b1507.all f15 = true := by decide +kernel
  have p1508 : b1508.all f15 = true := by decide +kernel
  have p1509 : b1509.all f15 = true := by decide +kernel
  have p1510 : b1510.all f15 = true := by decide +kernel
  have p1511 : b1511.all f15 = true := by decide +kernel
  have p1512 : b1512.all f15 = true := by decide +kernel
  have p1513 : b1513.all f15 = true := by decide +kernel
  have p1514 : b1514.all f15 = true := by decide +kernel
  have p1515 : b1515.all f15 = true := by decide +kernel
  have p1516 : b1516.all f15 = true := by decide +kernel
  have p1517 : b1517.all f15 = true := by decide +kernel
  have p1518 : b1518.all f15 = true := by decide +kernel
  have p1519 : b1519.all f15 = true := by decide +kernel
  have p1520 : b1520.all f15 = true := by decide +kernel
  have p1521 : b1521.all f15 = true := by decide +kernel
  have p1522 : b1522.all f15 = true := by decide +kernel
  exact @transfer layer14 m14 layer15 l14 (merge23 f15 b1500 b1501 b1502 b1503 b1504 b1505 b1506 b1507 b1508 b1509 b1510 b1511 b1512 b1513 b1514 b1515 b1516 b1517 b1518 b1519 b1520 b1521 b1522 p1500 p1501 p1502 p1503 p1504 p1505 p1506 p1507 p1508 p1509 p1510 p1511 p1512 p1513 p1514 p1515 p1516 p1517 p1518 p1519 p1520 p1521 p1522)
def l15 : verifiedLayout layer15 m15 = true := segmentDone (segmentJoin b1500 28 766 (by decide +kernel) (segmentJoin b1501 30 736 (by decide +kernel) (segmentJoin b1502 32 704 (by decide +kernel) (segmentJoin b1503 38 666 (by decide +kernel) (segmentJoin b1504 37 629 (by decide +kernel) (segmentJoin b1505 32 597 (by decide +kernel) (segmentJoin b1506 36 561 (by decide +kernel) (segmentJoin b1507 26 535 (by decide +kernel) (segmentJoin b1508 41 494 (by decide +kernel) (segmentJoin b1509 34 460 (by decide +kernel) (segmentJoin b1510 31 429 (by decide +kernel) (segmentJoin b1511 34 395 (by decide +kernel) (segmentJoin b1512 28 367 (by decide +kernel) (segmentJoin b1513 38 329 (by decide +kernel) (segmentJoin b1514 38 291 (by decide +kernel) (segmentJoin b1515 36 255 (by decide +kernel) (segmentJoin b1516 38 217 (by decide +kernel) (segmentJoin b1517 41 176 (by decide +kernel) (segmentJoin b1518 40 136 (by decide +kernel) (segmentJoin b1519 44 92 (by decide +kernel) (segmentJoin b1520 35 57 (by decide +kernel) (segmentJoin b1521 31 26 (by decide +kernel) (by decide +kernel)))))))))))))))))))))))
private abbrev f16 := fastRaw m15.size (readMeta m15)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok16 : layer16.all (checkBlock (states layer15)) = true := by
  have p1600 : b1600.all f16 = true := by decide +kernel
  have p1601 : b1601.all f16 = true := by decide +kernel
  have p1602 : b1602.all f16 = true := by decide +kernel
  have p1603 : b1603.all f16 = true := by decide +kernel
  have p1604 : b1604.all f16 = true := by decide +kernel
  have p1605 : b1605.all f16 = true := by decide +kernel
  have p1606 : b1606.all f16 = true := by decide +kernel
  have p1607 : b1607.all f16 = true := by decide +kernel
  have p1608 : b1608.all f16 = true := by decide +kernel
  have p1609 : b1609.all f16 = true := by decide +kernel
  have p1610 : b1610.all f16 = true := by decide +kernel
  have p1611 : b1611.all f16 = true := by decide +kernel
  have p1612 : b1612.all f16 = true := by decide +kernel
  have p1613 : b1613.all f16 = true := by decide +kernel
  have p1614 : b1614.all f16 = true := by decide +kernel
  have p1615 : b1615.all f16 = true := by decide +kernel
  have p1616 : b1616.all f16 = true := by decide +kernel
  have p1617 : b1617.all f16 = true := by decide +kernel
  have p1618 : b1618.all f16 = true := by decide +kernel
  have p1619 : b1619.all f16 = true := by decide +kernel
  have p1620 : b1620.all f16 = true := by decide +kernel
  have p1621 : b1621.all f16 = true := by decide +kernel
  have p1622 : b1622.all f16 = true := by decide +kernel
  have p1623 : b1623.all f16 = true := by decide +kernel
  exact @transfer layer15 m15 layer16 l15 (merge24 f16 b1600 b1601 b1602 b1603 b1604 b1605 b1606 b1607 b1608 b1609 b1610 b1611 b1612 b1613 b1614 b1615 b1616 b1617 b1618 b1619 b1620 b1621 b1622 b1623 p1600 p1601 p1602 p1603 p1604 p1605 p1606 p1607 p1608 p1609 p1610 p1611 p1612 p1613 p1614 p1615 p1616 p1617 p1618 p1619 p1620 p1621 p1622 p1623)
def l16 : verifiedLayout layer16 m16 = true := segmentDone (segmentJoin b1600 29 765 (by decide +kernel) (segmentJoin b1601 26 739 (by decide +kernel) (segmentJoin b1602 30 709 (by decide +kernel) (segmentJoin b1603 31 678 (by decide +kernel) (segmentJoin b1604 38 640 (by decide +kernel) (segmentJoin b1605 39 601 (by decide +kernel) (segmentJoin b1606 34 567 (by decide +kernel) (segmentJoin b1607 30 537 (by decide +kernel) (segmentJoin b1608 30 507 (by decide +kernel) (segmentJoin b1609 35 472 (by decide +kernel) (segmentJoin b1610 39 433 (by decide +kernel) (segmentJoin b1611 31 402 (by decide +kernel) (segmentJoin b1612 30 372 (by decide +kernel) (segmentJoin b1613 34 338 (by decide +kernel) (segmentJoin b1614 28 310 (by decide +kernel) (segmentJoin b1615 37 273 (by decide +kernel) (segmentJoin b1616 36 237 (by decide +kernel) (segmentJoin b1617 39 198 (by decide +kernel) (segmentJoin b1618 38 160 (by decide +kernel) (segmentJoin b1619 41 119 (by decide +kernel) (segmentJoin b1620 39 80 (by decide +kernel) (segmentJoin b1621 37 43 (by decide +kernel) (segmentJoin b1622 28 15 (by decide +kernel) (by decide +kernel))))))))))))))))))))))))
private abbrev f17 := fastRaw m16.size (readMeta m16)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok17 : layer17.all (checkBlock (states layer16)) = true := by
  have p1700 : b1700.all f17 = true := by decide +kernel
  have p1701 : b1701.all f17 = true := by decide +kernel
  have p1702 : b1702.all f17 = true := by decide +kernel
  have p1703 : b1703.all f17 = true := by decide +kernel
  have p1704 : b1704.all f17 = true := by decide +kernel
  have p1705 : b1705.all f17 = true := by decide +kernel
  have p1706 : b1706.all f17 = true := by decide +kernel
  have p1707 : b1707.all f17 = true := by decide +kernel
  have p1708 : b1708.all f17 = true := by decide +kernel
  have p1709 : b1709.all f17 = true := by decide +kernel
  have p1710 : b1710.all f17 = true := by decide +kernel
  have p1711 : b1711.all f17 = true := by decide +kernel
  have p1712 : b1712.all f17 = true := by decide +kernel
  have p1713 : b1713.all f17 = true := by decide +kernel
  have p1714 : b1714.all f17 = true := by decide +kernel
  have p1715 : b1715.all f17 = true := by decide +kernel
  have p1716 : b1716.all f17 = true := by decide +kernel
  have p1717 : b1717.all f17 = true := by decide +kernel
  have p1718 : b1718.all f17 = true := by decide +kernel
  have p1719 : b1719.all f17 = true := by decide +kernel
  have p1720 : b1720.all f17 = true := by decide +kernel
  have p1721 : b1721.all f17 = true := by decide +kernel
  have p1722 : b1722.all f17 = true := by decide +kernel
  exact @transfer layer16 m16 layer17 l16 (merge23 f17 b1700 b1701 b1702 b1703 b1704 b1705 b1706 b1707 b1708 b1709 b1710 b1711 b1712 b1713 b1714 b1715 b1716 b1717 b1718 b1719 b1720 b1721 b1722 p1700 p1701 p1702 p1703 p1704 p1705 p1706 p1707 p1708 p1709 p1710 p1711 p1712 p1713 p1714 p1715 p1716 p1717 p1718 p1719 p1720 p1721 p1722)
def l17 : verifiedLayout layer17 m17 = true := segmentDone (segmentJoin b1700 31 732 (by decide +kernel) (segmentJoin b1701 27 705 (by decide +kernel) (segmentJoin b1702 29 676 (by decide +kernel) (segmentJoin b1703 29 647 (by decide +kernel) (segmentJoin b1704 30 617 (by decide +kernel) (segmentJoin b1705 38 579 (by decide +kernel) (segmentJoin b1706 39 540 (by decide +kernel) (segmentJoin b1707 37 503 (by decide +kernel) (segmentJoin b1708 32 471 (by decide +kernel) (segmentJoin b1709 27 444 (by decide +kernel) (segmentJoin b1710 34 410 (by decide +kernel) (segmentJoin b1711 43 367 (by decide +kernel) (segmentJoin b1712 34 333 (by decide +kernel) (segmentJoin b1713 28 305 (by decide +kernel) (segmentJoin b1714 30 275 (by decide +kernel) (segmentJoin b1715 30 245 (by decide +kernel) (segmentJoin b1716 36 209 (by decide +kernel) (segmentJoin b1717 38 171 (by decide +kernel) (segmentJoin b1718 37 134 (by decide +kernel) (segmentJoin b1719 35 99 (by decide +kernel) (segmentJoin b1720 38 61 (by decide +kernel) (segmentJoin b1721 39 22 (by decide +kernel) (by decide +kernel)))))))))))))))))))))))
private abbrev f18 := fastRaw m17.size (readMeta m17)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok18 : layer18.all (checkBlock (states layer17)) = true := by
  have p1800 : b1800.all f18 = true := by decide +kernel
  have p1801 : b1801.all f18 = true := by decide +kernel
  have p1802 : b1802.all f18 = true := by decide +kernel
  have p1803 : b1803.all f18 = true := by decide +kernel
  have p1804 : b1804.all f18 = true := by decide +kernel
  have p1805 : b1805.all f18 = true := by decide +kernel
  have p1806 : b1806.all f18 = true := by decide +kernel
  have p1807 : b1807.all f18 = true := by decide +kernel
  have p1808 : b1808.all f18 = true := by decide +kernel
  have p1809 : b1809.all f18 = true := by decide +kernel
  have p1810 : b1810.all f18 = true := by decide +kernel
  have p1811 : b1811.all f18 = true := by decide +kernel
  have p1812 : b1812.all f18 = true := by decide +kernel
  have p1813 : b1813.all f18 = true := by decide +kernel
  have p1814 : b1814.all f18 = true := by decide +kernel
  have p1815 : b1815.all f18 = true := by decide +kernel
  have p1816 : b1816.all f18 = true := by decide +kernel
  have p1817 : b1817.all f18 = true := by decide +kernel
  have p1818 : b1818.all f18 = true := by decide +kernel
  have p1819 : b1819.all f18 = true := by decide +kernel
  have p1820 : b1820.all f18 = true := by decide +kernel
  have p1821 : b1821.all f18 = true := by decide +kernel
  have p1822 : b1822.all f18 = true := by decide +kernel
  exact @transfer layer17 m17 layer18 l17 (merge23 f18 b1800 b1801 b1802 b1803 b1804 b1805 b1806 b1807 b1808 b1809 b1810 b1811 b1812 b1813 b1814 b1815 b1816 b1817 b1818 b1819 b1820 b1821 b1822 p1800 p1801 p1802 p1803 p1804 p1805 p1806 p1807 p1808 p1809 p1810 p1811 p1812 p1813 p1814 p1815 p1816 p1817 p1818 p1819 p1820 p1821 p1822)
def l18 : verifiedLayout layer18 m18 = true := segmentDone (segmentJoin b1800 28 683 (by decide +kernel) (segmentJoin b1801 30 653 (by decide +kernel) (segmentJoin b1802 28 625 (by decide +kernel) (segmentJoin b1803 28 597 (by decide +kernel) (segmentJoin b1804 31 566 (by decide +kernel) (segmentJoin b1805 29 537 (by decide +kernel) (segmentJoin b1806 36 501 (by decide +kernel) (segmentJoin b1807 38 463 (by decide +kernel) (segmentJoin b1808 38 425 (by decide +kernel) (segmentJoin b1809 28 397 (by decide +kernel) (segmentJoin b1810 29 368 (by decide +kernel) (segmentJoin b1811 34 334 (by decide +kernel) (segmentJoin b1812 40 294 (by decide +kernel) (segmentJoin b1813 32 262 (by decide +kernel) (segmentJoin b1814 27 235 (by decide +kernel) (segmentJoin b1815 29 206 (by decide +kernel) (segmentJoin b1816 32 174 (by decide +kernel) (segmentJoin b1817 36 138 (by decide +kernel) (segmentJoin b1818 37 101 (by decide +kernel) (segmentJoin b1819 35 66 (by decide +kernel) (segmentJoin b1820 35 31 (by decide +kernel) (segmentJoin b1821 29 2 (by decide +kernel) (by decide +kernel)))))))))))))))))))))))
private abbrev f19 := fastRaw m18.size (readMeta m18)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok19 : layer19.all (checkBlock (states layer18)) = true := by
  have p1900 : b1900.all f19 = true := by decide +kernel
  have p1901 : b1901.all f19 = true := by decide +kernel
  have p1902 : b1902.all f19 = true := by decide +kernel
  have p1903 : b1903.all f19 = true := by decide +kernel
  have p1904 : b1904.all f19 = true := by decide +kernel
  have p1905 : b1905.all f19 = true := by decide +kernel
  have p1906 : b1906.all f19 = true := by decide +kernel
  have p1907 : b1907.all f19 = true := by decide +kernel
  have p1908 : b1908.all f19 = true := by decide +kernel
  have p1909 : b1909.all f19 = true := by decide +kernel
  have p1910 : b1910.all f19 = true := by decide +kernel
  have p1911 : b1911.all f19 = true := by decide +kernel
  have p1912 : b1912.all f19 = true := by decide +kernel
  have p1913 : b1913.all f19 = true := by decide +kernel
  have p1914 : b1914.all f19 = true := by decide +kernel
  have p1915 : b1915.all f19 = true := by decide +kernel
  have p1916 : b1916.all f19 = true := by decide +kernel
  have p1917 : b1917.all f19 = true := by decide +kernel
  have p1918 : b1918.all f19 = true := by decide +kernel
  have p1919 : b1919.all f19 = true := by decide +kernel
  have p1920 : b1920.all f19 = true := by decide +kernel
  exact @transfer layer18 m18 layer19 l18 (merge21 f19 b1900 b1901 b1902 b1903 b1904 b1905 b1906 b1907 b1908 b1909 b1910 b1911 b1912 b1913 b1914 b1915 b1916 b1917 b1918 b1919 b1920 p1900 p1901 p1902 p1903 p1904 p1905 p1906 p1907 p1908 p1909 p1910 p1911 p1912 p1913 p1914 p1915 p1916 p1917 p1918 p1919 p1920)
def l19 : verifiedLayout layer19 m19 = true := segmentDone (segmentJoin b1900 26 610 (by decide +kernel) (segmentJoin b1901 32 578 (by decide +kernel) (segmentJoin b1902 31 547 (by decide +kernel) (segmentJoin b1903 31 516 (by decide +kernel) (segmentJoin b1904 26 490 (by decide +kernel) (segmentJoin b1905 29 461 (by decide +kernel) (segmentJoin b1906 32 429 (by decide +kernel) (segmentJoin b1907 33 396 (by decide +kernel) (segmentJoin b1908 37 359 (by decide +kernel) (segmentJoin b1909 36 323 (by decide +kernel) (segmentJoin b1910 26 297 (by decide +kernel) (segmentJoin b1911 35 262 (by decide +kernel) (segmentJoin b1912 36 226 (by decide +kernel) (segmentJoin b1913 35 191 (by decide +kernel) (segmentJoin b1914 26 165 (by decide +kernel) (segmentJoin b1915 29 136 (by decide +kernel) (segmentJoin b1916 33 103 (by decide +kernel) (segmentJoin b1917 36 67 (by decide +kernel) (segmentJoin b1918 33 34 (by decide +kernel) (segmentJoin b1919 32 2 (by decide +kernel) (by decide +kernel)))))))))))))))))))))
private abbrev f20 := fastRaw m19.size (readMeta m19)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok20 : layer20.all (checkBlock (states layer19)) = true := by
  have p2000 : b2000.all f20 = true := by decide +kernel
  have p2001 : b2001.all f20 = true := by decide +kernel
  have p2002 : b2002.all f20 = true := by decide +kernel
  have p2003 : b2003.all f20 = true := by decide +kernel
  have p2004 : b2004.all f20 = true := by decide +kernel
  have p2005 : b2005.all f20 = true := by decide +kernel
  have p2006 : b2006.all f20 = true := by decide +kernel
  have p2007 : b2007.all f20 = true := by decide +kernel
  have p2008 : b2008.all f20 = true := by decide +kernel
  have p2009 : b2009.all f20 = true := by decide +kernel
  have p2010 : b2010.all f20 = true := by decide +kernel
  have p2011 : b2011.all f20 = true := by decide +kernel
  have p2012 : b2012.all f20 = true := by decide +kernel
  have p2013 : b2013.all f20 = true := by decide +kernel
  have p2014 : b2014.all f20 = true := by decide +kernel
  have p2015 : b2015.all f20 = true := by decide +kernel
  have p2016 : b2016.all f20 = true := by decide +kernel
  have p2017 : b2017.all f20 = true := by decide +kernel
  have p2018 : b2018.all f20 = true := by decide +kernel
  exact @transfer layer19 m19 layer20 l19 (merge19 f20 b2000 b2001 b2002 b2003 b2004 b2005 b2006 b2007 b2008 b2009 b2010 b2011 b2012 b2013 b2014 b2015 b2016 b2017 b2018 p2000 p2001 p2002 p2003 p2004 p2005 p2006 p2007 p2008 p2009 p2010 p2011 p2012 p2013 p2014 p2015 p2016 p2017 p2018)
def l20 : verifiedLayout layer20 m20 = true := segmentDone (segmentJoin b2000 23 522 (by decide +kernel) (segmentJoin b2001 30 492 (by decide +kernel) (segmentJoin b2002 29 463 (by decide +kernel) (segmentJoin b2003 27 436 (by decide +kernel) (segmentJoin b2004 34 402 (by decide +kernel) (segmentJoin b2005 26 376 (by decide +kernel) (segmentJoin b2006 27 349 (by decide +kernel) (segmentJoin b2007 35 314 (by decide +kernel) (segmentJoin b2008 32 282 (by decide +kernel) (segmentJoin b2009 37 245 (by decide +kernel) (segmentJoin b2010 24 221 (by decide +kernel) (segmentJoin b2011 34 187 (by decide +kernel) (segmentJoin b2012 35 152 (by decide +kernel) (segmentJoin b2013 27 125 (by decide +kernel) (segmentJoin b2014 26 99 (by decide +kernel) (segmentJoin b2015 33 66 (by decide +kernel) (segmentJoin b2016 30 36 (by decide +kernel) (segmentJoin b2017 32 4 (by decide +kernel) (by decide +kernel)))))))))))))))))))
private abbrev f21 := fastRaw m20.size (readMeta m20)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok21 : layer21.all (checkBlock (states layer20)) = true := by
  have p2100 : b2100.all f21 = true := by decide +kernel
  have p2101 : b2101.all f21 = true := by decide +kernel
  have p2102 : b2102.all f21 = true := by decide +kernel
  have p2103 : b2103.all f21 = true := by decide +kernel
  have p2104 : b2104.all f21 = true := by decide +kernel
  have p2105 : b2105.all f21 = true := by decide +kernel
  have p2106 : b2106.all f21 = true := by decide +kernel
  have p2107 : b2107.all f21 = true := by decide +kernel
  have p2108 : b2108.all f21 = true := by decide +kernel
  have p2109 : b2109.all f21 = true := by decide +kernel
  have p2110 : b2110.all f21 = true := by decide +kernel
  have p2111 : b2111.all f21 = true := by decide +kernel
  have p2112 : b2112.all f21 = true := by decide +kernel
  have p2113 : b2113.all f21 = true := by decide +kernel
  have p2114 : b2114.all f21 = true := by decide +kernel
  have p2115 : b2115.all f21 = true := by decide +kernel
  exact @transfer layer20 m20 layer21 l20 (merge16 f21 b2100 b2101 b2102 b2103 b2104 b2105 b2106 b2107 b2108 b2109 b2110 b2111 b2112 b2113 b2114 b2115 p2100 p2101 p2102 p2103 p2104 p2105 p2106 p2107 p2108 p2109 p2110 p2111 p2112 p2113 p2114 p2115)
def l21 : verifiedLayout layer21 m21 = true := segmentDone (segmentJoin b2100 25 427 (by decide +kernel) (segmentJoin b2101 25 402 (by decide +kernel) (segmentJoin b2102 35 367 (by decide +kernel) (segmentJoin b2103 27 340 (by decide +kernel) (segmentJoin b2104 33 307 (by decide +kernel) (segmentJoin b2105 27 280 (by decide +kernel) (segmentJoin b2106 25 255 (by decide +kernel) (segmentJoin b2107 33 222 (by decide +kernel) (segmentJoin b2108 30 192 (by decide +kernel) (segmentJoin b2109 30 162 (by decide +kernel) (segmentJoin b2110 33 129 (by decide +kernel) (segmentJoin b2111 33 96 (by decide +kernel) (segmentJoin b2112 25 71 (by decide +kernel) (segmentJoin b2113 29 42 (by decide +kernel) (segmentJoin b2114 31 11 (by decide +kernel) (by decide +kernel))))))))))))))))
private abbrev f22 := fastRaw m21.size (readMeta m21)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok22 : layer22.all (checkBlock (states layer21)) = true := by
  have p2200 : b2200.all f22 = true := by decide +kernel
  have p2201 : b2201.all f22 = true := by decide +kernel
  have p2202 : b2202.all f22 = true := by decide +kernel
  have p2203 : b2203.all f22 = true := by decide +kernel
  have p2204 : b2204.all f22 = true := by decide +kernel
  have p2205 : b2205.all f22 = true := by decide +kernel
  have p2206 : b2206.all f22 = true := by decide +kernel
  have p2207 : b2207.all f22 = true := by decide +kernel
  have p2208 : b2208.all f22 = true := by decide +kernel
  have p2209 : b2209.all f22 = true := by decide +kernel
  have p2210 : b2210.all f22 = true := by decide +kernel
  have p2211 : b2211.all f22 = true := by decide +kernel
  have p2212 : b2212.all f22 = true := by decide +kernel
  exact @transfer layer21 m21 layer22 l21 (merge13 f22 b2200 b2201 b2202 b2203 b2204 b2205 b2206 b2207 b2208 b2209 b2210 b2211 b2212 p2200 p2201 p2202 p2203 p2204 p2205 p2206 p2207 p2208 p2209 p2210 p2211 p2212)
def l22 : verifiedLayout layer22 m22 = true := segmentDone (segmentJoin b2200 24 334 (by decide +kernel) (segmentJoin b2201 24 310 (by decide +kernel) (segmentJoin b2202 29 281 (by decide +kernel) (segmentJoin b2203 29 252 (by decide +kernel) (segmentJoin b2204 27 225 (by decide +kernel) (segmentJoin b2205 31 194 (by decide +kernel) (segmentJoin b2206 24 170 (by decide +kernel) (segmentJoin b2207 31 139 (by decide +kernel) (segmentJoin b2208 28 111 (by decide +kernel) (segmentJoin b2209 29 82 (by decide +kernel) (segmentJoin b2210 31 51 (by decide +kernel) (segmentJoin b2211 24 27 (by decide +kernel) (by decide +kernel)))))))))))))
private abbrev f23 := fastRaw m22.size (readMeta m22)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok23 : layer23.all (checkBlock (states layer22)) = true := by
  have p2300 : b2300.all f23 = true := by decide +kernel
  have p2301 : b2301.all f23 = true := by decide +kernel
  have p2302 : b2302.all f23 = true := by decide +kernel
  have p2303 : b2303.all f23 = true := by decide +kernel
  have p2304 : b2304.all f23 = true := by decide +kernel
  have p2305 : b2305.all f23 = true := by decide +kernel
  have p2306 : b2306.all f23 = true := by decide +kernel
  have p2307 : b2307.all f23 = true := by decide +kernel
  have p2308 : b2308.all f23 = true := by decide +kernel
  have p2309 : b2309.all f23 = true := by decide +kernel
  have p2310 : b2310.all f23 = true := by decide +kernel
  exact @transfer layer22 m22 layer23 l22 (merge11 f23 b2300 b2301 b2302 b2303 b2304 b2305 b2306 b2307 b2308 b2309 b2310 p2300 p2301 p2302 p2303 p2304 p2305 p2306 p2307 p2308 p2309 p2310)
def l23 : verifiedLayout layer23 m23 = true := segmentDone (segmentJoin b2300 24 245 (by decide +kernel) (segmentJoin b2301 24 221 (by decide +kernel) (segmentJoin b2302 25 196 (by decide +kernel) (segmentJoin b2303 31 165 (by decide +kernel) (segmentJoin b2304 27 138 (by decide +kernel) (segmentJoin b2305 26 112 (by decide +kernel) (segmentJoin b2306 27 85 (by decide +kernel) (segmentJoin b2307 27 58 (by decide +kernel) (segmentJoin b2308 30 28 (by decide +kernel) (segmentJoin b2309 23 5 (by decide +kernel) (by decide +kernel)))))))))))
private abbrev f24 := fastRaw m23.size (readMeta m23)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok24 : layer24.all (checkBlock (states layer23)) = true := by
  have p2400 : b2400.all f24 = true := by decide +kernel
  have p2401 : b2401.all f24 = true := by decide +kernel
  have p2402 : b2402.all f24 = true := by decide +kernel
  have p2403 : b2403.all f24 = true := by decide +kernel
  have p2404 : b2404.all f24 = true := by decide +kernel
  have p2405 : b2405.all f24 = true := by decide +kernel
  have p2406 : b2406.all f24 = true := by decide +kernel
  have p2407 : b2407.all f24 = true := by decide +kernel
  exact @transfer layer23 m23 layer24 l23 (merge8 f24 b2400 b2401 b2402 b2403 b2404 b2405 b2406 b2407 p2400 p2401 p2402 p2403 p2404 p2405 p2406 p2407)
def l24 : verifiedLayout layer24 m24 = true := segmentDone (segmentJoin b2400 22 173 (by decide +kernel) (segmentJoin b2401 23 150 (by decide +kernel) (segmentJoin b2402 24 126 (by decide +kernel) (segmentJoin b2403 26 100 (by decide +kernel) (segmentJoin b2404 30 70 (by decide +kernel) (segmentJoin b2405 22 48 (by decide +kernel) (segmentJoin b2406 25 23 (by decide +kernel) (by decide +kernel))))))))
private abbrev f25 := fastRaw m24.size (readMeta m24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok25 : layer25.all (checkBlock (states layer24)) = true := by
  have p2500 : b2500.all f25 = true := by decide +kernel
  have p2501 : b2501.all f25 = true := by decide +kernel
  have p2502 : b2502.all f25 = true := by decide +kernel
  have p2503 : b2503.all f25 = true := by decide +kernel
  have p2504 : b2504.all f25 = true := by decide +kernel
  have p2505 : b2505.all f25 = true := by decide +kernel
  exact @transfer layer24 m24 layer25 l24 (merge6 f25 b2500 b2501 b2502 b2503 b2504 b2505 p2500 p2501 p2502 p2503 p2504 p2505)
def l25 : verifiedLayout layer25 m25 = true := segmentDone (segmentJoin b2500 22 111 (by decide +kernel) (segmentJoin b2501 25 86 (by decide +kernel) (segmentJoin b2502 22 64 (by decide +kernel) (segmentJoin b2503 26 38 (by decide +kernel) (segmentJoin b2504 21 17 (by decide +kernel) (by decide +kernel))))))
private abbrev f26 := fastRaw m25.size (readMeta m25)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok26 : layer26.all (checkBlock (states layer25)) = true := by
  have p2600 : b2600.all f26 = true := by decide +kernel
  have p2601 : b2601.all f26 = true := by decide +kernel
  have p2602 : b2602.all f26 = true := by decide +kernel
  have p2603 : b2603.all f26 = true := by decide +kernel
  have p2604 : b2604.all f26 = true := by decide +kernel
  exact @transfer layer25 m25 layer26 l25 (merge5 f26 b2600 b2601 b2602 b2603 b2604 p2600 p2601 p2602 p2603 p2604)
def l26 : verifiedLayout layer26 m26 = true := segmentDone (segmentJoin b2600 20 64 (by decide +kernel) (segmentJoin b2601 20 44 (by decide +kernel) (segmentJoin b2602 22 22 (by decide +kernel) (segmentJoin b2603 21 1 (by decide +kernel) (by decide +kernel)))))
private abbrev f27 := fastRaw m26.size (readMeta m26)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok27 : layer27.all (checkBlock (states layer26)) = true := by
  have p2700 : b2700.all f27 = true := by decide +kernel
  have p2701 : b2701.all f27 = true := by decide +kernel
  have p2702 : b2702.all f27 = true := by decide +kernel
  exact @transfer layer26 m26 layer27 l26 (merge3 f27 b2700 b2701 b2702 p2700 p2701 p2702)
def l27 : verifiedLayout layer27 m27 = true := by decide +kernel
private abbrev f28 := fastRaw m27.size (readMeta m27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok28 : layer28.all (checkBlock (states layer27)) = true := by
  have p2800 : b2800.all f28 = true := by decide +kernel
  have p2801 : b2801.all f28 = true := by decide +kernel
  exact @transfer layer27 m27 layer28 l27 (merge2 f28 b2800 b2801 p2800 p2801)
def l28 : verifiedLayout layer28 m28 = true := by decide +kernel
private abbrev f29 := fastRaw m28.size (readMeta m28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok29 : layer29.all (checkBlock (states layer28)) = true := by
  have p2900 : b2900.all f29 = true := by decide +kernel
  exact @transfer layer28 m28 layer29 l28 (merge1 f29 b2900 p2900)
def l29 : verifiedLayout layer29 m29 = true := by decide +kernel
private abbrev f30 := fastRaw m29.size (readMeta m29)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok30 : layer30.all (checkBlock (states layer29)) = true := by
  have p3000 : b3000.all f30 = true := by decide +kernel
  exact @transfer layer29 m29 layer30 l29 (merge1 f30 b3000 p3000)
def l30 : verifiedLayout layer30 m30 = true := by decide +kernel
private abbrev f31 := fastRaw m30.size (readMeta m30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok31 : layer31.all (checkBlock (states layer30)) = true := by
  have p3100 : b3100.all f31 = true := by decide +kernel
  exact @transfer layer30 m30 layer31 l30 (merge1 f31 b3100 p3100)
def l31 : verifiedLayout layer31 m31 = true := by decide +kernel
private abbrev f32 := fastRaw m31.size (readMeta m31)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ok32 : layer32.all (checkBlock (states layer31)) = true := by
  have p3200 : b3200.all f32 = true := by decide +kernel
  exact @transfer layer31 m31 layer32 l31 (merge1 f32 b3200 p3200)

end
end OMA.S_mo_265373.MO265373.Hexagon.Certificate

namespace OMA.S_mo_265373.MO265373.Hexagon.Certificate
open LayerValues

/-- A balanced index into the consecutive rows of the certified transfer graph. -/
inductive Slice where
  | leaf (size : Nat) (bs : List Block)
  | branch (size : Nat) (l r : Slice)

def Slice.size : Slice → Nat
  | .leaf n _ | .branch n _ _ => n

def Slice.rows : Slice → List (List Nat)
  | .leaf _ bs => rowGraph bs
  | .branch _ l r => l.rows ++ r.rows

def Slice.row : Slice → Nat → List Nat
  | .leaf _ bs, i => (rowGraph bs)[i]?.getD []
  | .branch _ l r, i => if i < l.size then l.row i else r.row (i - l.size)

def Slice.valid : Slice → Bool
  | .leaf n bs => (rowGraph bs).length == n
  | .branch n l r => (l.size + r.size == n) && l.valid && r.valid

theorem Slice.correct (t : Slice) (h : t.valid = true) :
    t.rows.length = t.size ∧ ∀ i, t.row i = t.rows[i]?.getD [] := by
  induction t with
  | leaf n bs =>
    exact ⟨eq_of_beq h, fun _ => rfl⟩
  | branch n l r hl hr =>
    simp only [Slice.valid, Bool.and_eq_true_iff, beq_iff_eq] at h
    obtain ⟨ls, le⟩ := hl h.1.2
    obtain ⟨rs, re⟩ := hr h.2
    refine ⟨by simpa [rows, size, ls, rs] using h.1.1, ?_⟩
    intro i
    simp only [row, rows]
    split
    · next hi => rw [le, List.getElem?_append_left (by omega : i < l.rows.length)]
    · next hi => rw [re, List.getElem?_append_right (by omega : l.rows.length ≤ i), ls]

theorem numericRowsAppend (xs ys : List Block) :
    rowGraph (xs ++ ys) = rowGraph xs ++ rowGraph ys := by simp [rowGraph]

def Slice.prepend : Slice → List Block → List Block
  | .leaf _ xs, tail => xs ++ tail
  | .branch _ l r, tail => l.prepend (r.prepend tail)

theorem Slice.accRows (t : Slice) (tail : List Block) :
    t.rows ++ rowGraph tail = rowGraph (t.prepend tail) := by
  induction t generalizing tail with
  | leaf _ xs => exact (numericRowsAppend xs tail).symm
  | branch _ l r hl hr =>
    change (l.rows ++ r.rows) ++ rowGraph tail = _
    rw [List.append_assoc, hr, hl]
    rfl

theorem Slice.actual (t : Slice) : t.rows = rowGraph (t.prepend []) := by
  simpa only [rowGraph, List.flatMap_nil, List.append_nil] using t.accRows []

def entry (xs : Array Nat) (i : Nat) := xs[i]?.getD 0

def weighted (g : Nat → Nat) (rs : List Nat) : Nat :=
  (rs.map fun r => g (r/2) * (if r%2 = 1 then base else 1)).sum

def advance (t : Slice) (g : Nat → Nat) (i : Nat) := weighted g (t.row i)

theorem nextEntry (t : Slice) (rs : List (List Nat)) (arr : Array Nat) (v : Nat → Nat)
    (hv : entry arr = v) (ht : t.valid = true) (hs : t.rows = rs) :
    entry (levelValue rs arr) = advance t v := by
  funext i
  subst rs
  subst v
  rw [advance, (t.correct ht).2]
  simp only [entry, levelValue, List.getElem?_toArray, List.getElem?_map]
  cases t.rows[i]? <;> rfl

theorem advance_out (t : Slice) (ht : t.valid = true) (g : Nat → Nat)
    (i : Nat) (hi : t.size ≤ i) : advance t g i = 0 := by
  rw [advance, (t.correct ht).2, List.getElem?_eq_none (by rw [(t.correct ht).1]; exact hi)]
  rfl

/-- Expand a packed polynomial with small coefficients into base 2^256. -/
def stretch : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, b, x => x % (2^b) + (stretch k b (x >>> b) <<< 256)

def point (n digits width ib idx payload i : Nat) : Nat :=
  if i<n then
    let j := (idx >>> (ib*i)) % (2^ib)
    stretch digits width (payload >>> (digits*width*j))
  else 0

def checkN (lhs rhs : Nat → Nat) (i : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (lhs (i+k) == rhs (i+k)) && checkN lhs rhs i k

theorem ofCheckN {lhs rhs : Nat → Nat} {i k : Nat} (h : checkN lhs rhs i k = true) :
    ∀ j, i ≤ j → j < i+k → lhs j = rhs j := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨last, rem⟩ := Bool.and_eq_true_iff.mp h
    intro j low high
    by_cases hlast : j = i+k
    · simpa [hlast] using eq_of_beq last
    · exact ih rem j low (by omega)

/-- Split a finite pointwise certificate into short kernel reductions. -/
def chunks (f g : Nat → Nat) (count first : Nat) : Nat → Prop
  | 0 => True
  | n+1 => checkN f g first count = true ∧ chunks f g count (first+count) n

theorem ofChunks {f g : Nat → Nat} {count first n : Nat}
    (h : chunks f g count first n) : ∀ j, first ≤ j → j < first+count*n → f j = g j := by
  induction n generalizing first with
  | zero => intro j lo hi; simp at hi; omega
  | succ n ih =>
    obtain ⟨head, rest⟩ := h
    intro j lo hi
    by_cases hj : j < first+count
    · exact ofCheckN head j lo hj
    · apply ih rest j (by omega)
      rw [Nat.mul_succ] at hi
      omega

theorem checkpointCorrect (t : Slice) (g : Nat → Nat) (d w ib idx data count groups : Nat)
    (good : t.valid = true) (range : t.size ≤ count*groups)
    (closed : chunks (advance t g) (point t.size d w ib idx data) count 0 groups) :
    advance t g = point t.size d w ib idx data := by
  funext i
  by_cases hi : i < t.size
  · exact ofChunks closed i (Nat.zero_le _) (by omega)
  · rw [advance_out t good g i (by omega)]
    simp [point, hi]

end OMA.S_mo_265373.MO265373.Hexagon.Certificate

namespace OMA.S_mo_265373.MO265373.Hexagon.Certificate
open LayerValues
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
section
def ar00 : Array Nat := #[1,1]
def v00 (i : Nat) : Nat := if i<2 then 1 else 0
theorem ne00 : entry ar00 = v00 := by
  funext i
  rcases i with _|i
  · rfl
  rcases i with _|i <;> rfl
def nt01 : Slice := (.leaf 6 b0100)
def ng01 : nt01.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr01 : nt01.rows = rowGraph layer01 := nt01.actual
def ar01 := levelValue (rowGraph layer01) ar00
def v01 := advance nt01 v00
theorem ne01 : entry ar01 = v01 := nextEntry nt01 _ _ _ ne00 ng01 nr01
def nt02 : Slice := (.leaf 13 b0200)
def ng02 : nt02.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr02 : nt02.rows = rowGraph layer02 := nt02.actual
def ar02 := levelValue (rowGraph layer02) ar01
def v02 := advance nt02 v01
theorem ne02 : entry ar02 = v02 := nextEntry nt02 _ _ _ ne01 ng02 nr02
def nt03 : Slice := (.leaf 28 b0300)
def ng03 : nt03.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr03 : nt03.rows = rowGraph layer03 := nt03.actual
def ar03 := levelValue (rowGraph layer03) ar02
def v03 := point 28 3 2 3 0x20b6fda49cdb04cb1b408 0x314258148044
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nw03 : advance nt03 v02 = v03 := by
  apply checkpointCorrect nt03 v02 _ _ _ _ _ 24 2 ng03 (by decide)
  exact ⟨by decide +kernel, by decide +kernel, trivial⟩
theorem ne03 : entry ar03 = v03 := (nextEntry nt03 _ _ _ ne02 ng03 nr03).trans nw03
def nt04 : Slice := (.branch 51 (.leaf 31 b0400) (.leaf 20 b0401))
def ng04 : nt04.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr04 : nt04.rows = rowGraph layer04 := nt04.actual
def ar04 := levelValue (rowGraph layer04) ar03
def v04 := advance nt04 v03
theorem ne04 : entry ar04 = v04 := nextEntry nt04 _ _ _ ne03 ng04 nr04
def nt05 : Slice := (.branch 84 (.leaf 33 b0500) (.branch 51 (.leaf 33 b0501) (.leaf 18 b0502)))
def ng05 : nt05.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr05 : nt05.rows = rowGraph layer05 := nt05.actual
def ar05 := levelValue (rowGraph layer05) ar04
def v05 := advance nt05 v04
theorem ne05 : entry ar05 = v05 := nextEntry nt05 _ _ _ ne04 ng05 nr05
def nt06 : Slice := (.branch 133 (.branch 65 (.leaf 30 b0600) (.leaf 35 b0601)) (.branch 68 (.leaf 35 b0602) (.branch 33 (.leaf 31 b0603) (.leaf 2 b0604))))
def ng06 : nt06.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr06 : nt06.rows = rowGraph layer06 := nt06.actual
def ar06 := levelValue (rowGraph layer06) ar05
def v06 := point 133 5 5 6 0x288c339e78e3820820adce38e89c8a3659410451d94d5e7b4ce59722cc331c2f28abee596b6c820aea9e7a628a830c2e69e79a59659058d914288286081f79e74270269b6986586175955544d245140f34e38d30b2492892481c71861451440c3081000 0x20018e101102000af3000462420010a109502000473040032020028a000005001d218008a1c00021600018700948080036180001860009480850a100012a0401a86000cc100003284045900001962009660000228c0119800004a3005290808c200001982001880141e2000b25842b914000a9a200de8000cf2800139c20124a00152200026304263040000461004610000020400188000006200043000691800130c0031c2000d0300025180032840000020
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nw06 : advance nt06 v05 = v06 := by
  apply checkpointCorrect nt06 v05 _ _ _ _ _ 24 6 ng06 (by decide)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
theorem ne06 : entry ar06 = v06 := (nextEntry nt06 _ _ _ ne05 ng06 nr06).trans nw06
def nt07 : Slice := (.branch 195 (.branch 102 (.leaf 28 b0700) (.branch 74 (.leaf 37 b0701) (.leaf 37 b0702))) (.branch 93 (.leaf 38 b0703) (.branch 55 (.leaf 33 b0704) (.leaf 22 b0705))))
def ng07 : nt07.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr07 : nt07.rows = rowGraph layer07 := nt07.actual
def ar07 := levelValue (rowGraph layer07) ar06
def v07 := advance nt07 v06
theorem ne07 : entry ar07 = v07 := nextEntry nt07 _ _ _ ne06 ng07 nr07
def nt08 : Slice := (.branch 269 (.branch 134 (.branch 56 (.leaf 26 b0800) (.leaf 30 b0801)) (.branch 78 (.leaf 38 b0802) (.leaf 40 b0803))) (.branch 135 (.branch 75 (.leaf 37 b0804) (.leaf 38 b0805)) (.branch 60 (.leaf 31 b0806) (.leaf 29 b0807))))
def ng08 : nt08.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr08 : nt08.rows = rowGraph layer08 := nt08.actual
def ar08 := levelValue (rowGraph layer08) ar07
def v08 := advance nt08 v07
theorem ne08 : entry ar08 = v08 := nextEntry nt08 _ _ _ ne07 ng08 nr08
def nt09 : Slice := (.branch 358 (.branch 170 (.branch 61 (.leaf 30 b0900) (.leaf 31 b0901)) (.branch 109 (.leaf 28 b0902) (.branch 81 (.leaf 42 b0903) (.leaf 39 b0904)))) (.branch 188 (.branch 114 (.leaf 40 b0905) (.branch 74 (.leaf 34 b0906) (.leaf 40 b0907))) (.branch 74 (.leaf 39 b0908) (.branch 35 (.leaf 29 b0909) (.leaf 6 b0910)))))
def ng09 : nt09.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr09 : nt09.rows = rowGraph layer09 := nt09.actual
def ar09 := levelValue (rowGraph layer09) ar08
def v09 := point 358 7 9 8 0x1aa011010107272b6b6b61313b5b431b35f1818b2b13535b0555656af0f1010aeadad1515ac3333abaaaaaa101010a9a8a7a7a7a6a6a6a5a4383838a359585858a24141a1a0818181829f62629f5656569e251a259d9c9c9a9b9b9a99993c3c9897965b5b96951a1a9493181817926565918585908f8e8c488d8c8b688a898887868584835556565511117211828181807e7f7e7d7c7c7b3e7b7a795d787877777675444475747372727170706f6d4a4a6e6d6c6b6b6a6968686766656564636162626151606018185f5e10100f5c5d5d5c5a5b5b5a5a5958585757565656555453525051504f4e4e4c4d4c4c4b494a49494748474645454443434241403f3d3e3e3d3a3c3c3b3a39383837363535340f10100f3233323130302f2f2e2e2d2d2c2b2a2a292827272625252524222322202121201f1e1e1d1c1b1a191918171614151413121211110f100f0e0d0c0c0c0b0a0a09090908070707060000040504030302000100 0x223111014000312190aa1500800000a1a11c3602000001c3e2104c020000850ba7e1680c00071a1d4b41500800000a160c81e010000c36421c03c020000000485510000000000078a028018000832411681c0000000285a280380000000001419060040000028501e02000000000148dc12000000000151c06804000495986850d004001443b34a60700000001b3f9c0200000000608e298240000030f0f03c030000000048cc921b010000012258f012000084c96550e0080000020a0a02802000000000038360f0000000000385c2e0300008529e500a80400041256c7c090000000068f4aa1e00000001423144240000840925d0f808000001878b24f0780002162a9542c01000000422321181400000145a501180c00010a9c15a470300002112caa0c00d000000a252d9181a00000043a8d578e00600049697c68060000000071049620018000011251402400010bda0fc2a81800010b1e5dcaf14808021b4ec2d0a0f0000002183e2f8aa0800010669a500e80a0005159867c088000001060e0b632030000415279443c0300018545b208300000010404e18018000000010404e1801800020b1387408000000000282a888040000000785408800000a353e9521f008002a9b821dc1800000003c96488680000000f15e6806000062a3e9a43001000000c4046140140000000001e1b84c020000000503605800000007918820c0000000232a89c060000000081e1402800000000c32280780400030c8a01e010000012607327c3c01000a186dc21010000000075127a0a80000001da88a20700039194a750c004000087d774a5d87c0202183aa948c070000a5493c9ca805000000a4a77378740300020cb0c6007c00001132e165a0300000020f21d4633018000c3c542002c0000038d4b626018000001070aa4b09804041c2a92c26010000000141e09008000000c4650168140000048dc961b010000003151f4d2180080430693e8a806000000420492e87c0400030d0cc3302800062634954280100000062634954280100850aa691300c00000083464460f80c020d191183e03000000e382d08804000000016462a05c020001088b438038000000030a06e120080002121b8a00c000000018563c09c04000109cf056060000000008283c1a0180000040988c18000002cb2941c810000000050e2871380800051c238ba0d000000005149606405000042044290580000010589e490680000071912c380200000000b1e118280100008384b1901c0000028a49c23018000000028a49c2301800020e201101e000001042491681c000000048e8a01b00c00092a294a8090000000061495c64050000422442885800000105c9e4806800000f2e9fc580300000000f2e9fc58030000c547b308440000030f5084a0480000000186068230300006181a08c0c0000000082e320c8080001898be3c04000000001880922f038000418220e416000000000140f0180000071e1a45f0480000000f1e0be0e000000028411401200018f9aec41780800010f27dcc600480000041f2e10e140000018685f168120000000325a2082400000008cc8320200000031399082090000014463208804000087d52fa3502800031fb85b03901800000726aecec10000001e77609240a000495986850d00400010d215865604800042b552d068030000006243d1ac280000850ba7e1680c000000858aa550b0040009209904e0300000021220904240100008364b1b8240001091048212008000003149e0c81700808406e37080040000008365a2f878040109140d2270180000020a0a02802000000001050501401000041414050040000000283c0f00800000002060300400000000e190900a0000000305019818000000048943c0480000000184038090000000151c068040000000122d15820000000028320c00800000006100820c000000018258c00c00000000e251783800000002c582a0400000000001028140200000040a0500800
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nw09 : advance nt09 v08 = v09 := by
  apply checkpointCorrect nt09 v08 _ _ _ _ _ 24 15 ng09 (by decide)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
theorem ne09 : entry ar09 = v09 := (nextEntry nt09 _ _ _ ne08 ng09 nr09).trans nw09
def nt10 : Slice := (.branch 452 (.branch 201 (.branch 90 (.leaf 31 b1000) (.branch 59 (.leaf 26 b1001) (.leaf 33 b1002))) (.branch 111 (.leaf 29 b1003) (.branch 82 (.leaf 40 b1004) (.leaf 42 b1005)))) (.branch 251 (.branch 114 (.leaf 40 b1006) (.branch 74 (.leaf 39 b1007) (.leaf 35 b1008))) (.branch 137 (.branch 73 (.leaf 35 b1009) (.leaf 38 b1010)) (.branch 64 (.leaf 37 b1011) (.leaf 27 b1012)))))
def ng10 : nt10.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr10 : nt10.rows = rowGraph layer10 := nt10.actual
def ar10 := levelValue (rowGraph layer10) ar09
def v10 := advance nt10 v09
theorem ne10 : entry ar10 = v10 := nextEntry nt10 _ _ _ ne09 ng10 nr10
def nt11 : Slice := (.branch 545 (.branch 272 (.branch 126 (.branch 64 (.leaf 33 b1100) (.leaf 31 b1101)) (.branch 62 (.leaf 30 b1102) (.leaf 32 b1103))) (.branch 146 (.branch 63 (.leaf 32 b1104) (.leaf 31 b1105)) (.branch 83 (.leaf 39 b1106) (.leaf 44 b1107)))) (.branch 273 (.branch 157 (.branch 82 (.leaf 39 b1108) (.leaf 43 b1109)) (.branch 75 (.leaf 40 b1110) (.leaf 35 b1111))) (.branch 116 (.branch 73 (.leaf 35 b1112) (.leaf 38 b1113)) (.branch 43 (.leaf 33 b1114) (.leaf 10 b1115)))))
def ng11 : nt11.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr11 : nt11.rows = rowGraph layer11 := nt11.actual
def ar11 := levelValue (rowGraph layer11) ar10
def v11 := advance nt11 v10
theorem ne11 : entry ar11 = v11 := nextEntry nt11 _ _ _ ne10 ng11 nr11
def nt12 : Slice := (.branch 636 (.branch 289 (.branch 126 (.branch 63 (.leaf 30 b1200) (.leaf 33 b1201)) (.branch 63 (.leaf 34 b1202) (.leaf 29 b1203))) (.branch 163 (.branch 65 (.leaf 27 b1204) (.leaf 38 b1205)) (.branch 98 (.leaf 31 b1206) (.branch 67 (.leaf 30 b1207) (.leaf 37 b1208))))) (.branch 347 (.branch 209 (.branch 88 (.leaf 48 b1209) (.leaf 40 b1210)) (.branch 121 (.leaf 40 b1211) (.branch 81 (.leaf 43 b1212) (.leaf 38 b1213)))) (.branch 138 (.branch 69 (.leaf 33 b1214) (.leaf 36 b1215)) (.branch 69 (.leaf 33 b1216) (.branch 36 (.leaf 32 b1217) (.leaf 4 b1218))))))
def ng12 : nt12.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr12 : nt12.rows = rowGraph layer12 := nt12.actual
def ar12 := levelValue (rowGraph layer12) ar11
def v12 := point 636 10 14 9 0xbcde01a0d2713aee60305daed75badd41008045d2e61008040a25128dcae171b82aedeab551a4d36e271389d6db65aed76ab505029692a152d06231218d66bb3ad96d66b285ec857b1d8ac361b02b55b5faf576bb5c379beb75a5d2eab3586934aaf56aac3a1d55aa192a752a9544ea75a8d4180c0a7984c462a74462713a6d32974972d2a93158b5228f46a297cc05fa250e840b05d0a82190cd00b2599fcfa7b3c9e4ee74af57ce671379bcd8e4729acd17abd99cc9a8d498cc25f10884be5d2e96ac9652c95cae54d76bb5e532830180bf2693c9e4c7c3e4964ac763c9247229148a43206db6db7208fc7a3d1e8ec6dd2e974c72371a8cc6633188bc5a2d168abf9fd148a44e271288c3e211087c3a1d0d86c2e181c85c28b90a8542611088341e0d053d416090362c0e05014440200ff7f3f5f8fb7d3e9f280403e1eecb65bd9eaf47a3cde4df6fbc9e2f077bbddceb763b5daec75ba9d0e974ba1cee672b95c8e346a35c6e271385c0dd6fb7dbcdd6e365b6db6d365b0d76bb59aad36a351a6d269345a0ce67b399acc6632996ca64b218ec66331588c36130580bf5f2ed7abc5dae972b85bad96ab5269389c4d52ad166b1592c560af572b95aac562a956ab552a552a85429d4ea7532994aa451a8d44a250a81409f4f275389c4da6932984b25d2e964aa51289349245208f47235188b45225108743a18c48642a0d088341205027f401fcfc7d3e1ecf67a3c9e0ee763a9d0e670391c4e06f371b4d86b351a8d0693419ccc6632990c66230984c05f2f174b65c2d96cb4592c160ae562a950a6532913ca250279389c4d2612c964b251289448249208e46231148843219088240200fc7c3d1e8f0763b1d0e872381b8dc6c351a0d06632190c46030178b45c2e168b0582c158a852281309c4c25120904622110843e200f8783a1b0e06c361a0c86030170b0542813090441c10078381a0c05028160a048200e07030180a05028100603010040000 0x1603d832d0fec1ea01400030000000000000601d824a10602d402cc00c0000000001004905d82f50a1c0e3007400100000000000000000400f00c8032003c0010000000000000a035040218d834d0230005000000000000040110131075810300bc002000000000000420a9c6d7168016e0054000000000000280c40e385780c0808c00180000000000000000701fc27611202a2021400600000000000013038432310481f50140003000000000000060144155083812f00f00030000001009012d0d583a30620039000800000000000014068081435c081406800140000000000000002b0648451116418000840000000000000000601f4294134835603000090000000000003308786dd21f43d701f8000000000000200a00e888411db026400d0000000000000380f212908c219a41a40070000000000200f01fd1bd8a841a2c18000600000000000002c0b10d30639128814300600000000000000006510d0c4431f044f0180000000000000000520e64b1d326c58803580070000000002c0ed1484a72229c2d701440020000000003812017f0b411fa41ea00780000000000000000f032433f13042a602100060000000000001b04ac3ec122c1f9013c0030000000001003f052024f063006100180000000000000009610fc8c51a501b7006c000000000000000230704651221c472032800800000000000036098c74020443850230005000000201483402fdd28531fc37e0160002000000602e05933f25244223416d003c000000000000280f11764d69330c50902f4007000000000e02df2ab0f0221481a200500000000000001c07e0c7c7a81e7032501f40050000000004411113dc8bb182c1940070000000000200d016b0ee8418076004c000c0000000000000402805583a90ea415600a00010000000000001b03ac2990b24107005800000000000000006015c19c0bdc21501e80060000001009c19d1abcaf81b3816b0048000000000000180770ae465f174c1db0090000000000000300b30da86bd147c14e0050000000000000180870b144c40ba0095001c000000000100640ce0ba84730adc09600200000000000000c0570b488e42c2451f030c006000000100b41e61d6cb551b1816500480000000000001c0800aa45b9162827a01d0006000000000200910c3c67315d81b4008800000000010080129112c77718f024d01480030000001008c15d150c86d15ac13c00480000000000000401502982360ebc2bf0370014000000100540a608d83af0afc0dc00500000000000000000a03704511ba83c502800050000000000000f04b05321be42df0118000000000000000050168172076c0c30050000000000000000ce1f652ca378c302008c0000000000000009218d51353e5849201540000000000005019f2044d89215c1c70064000000000000782302648dac1b5811800280000000000000003a0a2080b21f82ed01040000000000000002e089875e22d039a01d8003000000000000520c908921f7c26300bc0000000000000000f036436612041f000d8000000000000300b80c4847a091805c000c0000000000000010d1c58c551b3c1210028000000000000000400c4c9d22acc41a01f4003000000000000530ed4ac128f432d00fc0000000003020850a43ed6422e4422e0070000000000b05188f1558937f1ae80c500140000000000003c17022ad220397841501400000000000018c4d03efd1d71d200f5001c000000000000300e014d8b9f276c2f600f40000000000006c1c72004c981c2813e00300000000003014c22913cc45905cc02900040000000000000001a04d03b10f6c16c00a80010000000000002d06f04470d800d5003000000000000018067066c21203b002100040000000000000000a02442120a2411600940010000000000003205b42bd06e805800100000000000001005d07cc366085806b0014000000000000380bc0a6033205c80380008000000000000000480d24a442c0c42c01f8003000000000000d218d4c7820e81b700540000000006032864344091db1d181070024000000000000501c7258505a28b821800680000000000010837831c0f8e1c7811600280000000000000003108cc74321a837901cc003000000000000700f949271b681950054000000000000240b8116c91a1ab81950058000000000000801b51ae4906112c0aa0018000000000100e82bf2c151412c142bf00e80010000013062887a43d0d8210e8075000c000000000000501901f64da2227c1d0005c000000000001083412ba0cd6163c0ce001c00000040300868826328882608680300004000000000100c021a2098ca2209821a00c0001000000301ac3952a8cc55166c0e500240000000009039459b3154aa30e5406b000c0000000000000c04d09246cc20843c40268006000000301342491b308210f1009a00180000000000002c0bb0eb869311040ea00300000000000000401c03ec36411f423c01840040000000000803105583b110c01e10130003000000100700fb0d9047d08f006100100000000000000c05308a44f3116417300a4001000000200f81ce12984a6073803e00080000000000000803405ac3ba10601d801300030000001007c1100db446508cc06100100000000000000003f07d855514c019900740000000000000001f055048716f0277010c0000000000001005808f0542120814c0060000000000000080520a5067d178c1ec00c80010000000001c0aa0f1070c130011600400000000000000000f0334371166435d028c00600000000000024058446e15ac24f00fc000000000100c024a29c92a232e030500bc0000000002014435332a52a029bc20400640000000000001c09e1058a862a643da01800000000000006816e1accbfa1ff01ca0064000000000100c41d81624600097404c0008000000000000180960da868f122411000400000000001008815113106690c7807b00100000000000000402205444c419a431e01ec0040000000000c04508205ca17c020700b40000000001007c11e10806350f0c0da0038000000000000000710f5ca9128b431e00e000000000000000021073879e2e44633040c008000000000000510cd49c32ae43fc0178000000000101043603acd8243cd435c00c40000000002018846943a982233b025b006c0000000000001c0d11834fb53da055601f00000000000008421128611c72d3825800740000000000000000f03583a3174436d02900060000000000002806244be15f024700f80000000000000c03e06d849513b020c00f00000000000002c09a0bbc56c0f3c0e50030000000000100b8239284920b324030d00c0000000000000281101cd11023d4852102300030000003021c4ef3c451411db411100240000000000000804b0b1c9082dd0595039c008000000000200af1170a9729503ba0170000000000000581751bf4c231ee819c004c0000000009036055130b4aff0f48072000c000000000000240d81544c2d2bfc3d201c8003000000100981b41d4ccd8246825b00a80000000002013c30c28f0cee18780f700240000000000000c03d06f053d1a0033901d40000000000000401c045042a1aa845503fc00e0000001007011410a86aa11540ff0038000000000100d422c1c988990f5c0920014000000000000180a813a0ce232d849802180030000000003010e1a4ce4a2cd42f200c4000000000100dc29d2930e831d9013b00300000000000000401c04003a91560309024c0060000000000802d059846315102430104000000000000240830a64551109c1130040000000000301502ad1ebc8350ce806a000c0000000000000c0540ab47af20d433a01a8003000000000180880e948a51d9022900a80000000001008816116f491014dc0fc002c0000000001008c1170b942e5045c023000400000000000004023045c2e50b94117008c0010000000000803805c83320a600bc00380000000000001406b085836607cc05d00100000000000000c0520b609822fac568031c006000000200f825a225cc16197411f00300000000000000803206e460a22444ef042800e0000001006810610d87ff1aac24d01040000000001007813b147c8bc1790162005000000000000000009029433b16bc39702d80070000000000002e073c526142c19e00800000000000002c160284588858e875d0310004000000201d45334bb59cf35cc26e00700000000000000805d0f04cff4410854054800b0000000004817d21c1119343437400ec0000000000006c1f427711a22e6428c0088000000000602f057e3888ddc146009c0010000000000000180bc15f8e2237705180270004000000100e42ac2a10fa823f01d00060000000000000080490a7c8c92e305d103ec0090000000002c0c711dca21276c422029c006000000000340f2157cb6b25782b900d0000000000000581691b2cbf41fa81d1006c000000000000140670a8065217841fb00b40000000000000402205084a21b183d202fc0090000000001005608e859817d42c101fc0060000001008814212886c60f480bf00240000000000002c1221da51163da055702780040000002011829d27990c9337442201dc0030000007035062740310721a640ec0020000000000000180a3125cc5f373464b042c00b0000001008c17f1a64d0a2fa04d4030c008000000100a41e320b8e992b202f900e0000000000201543552d54ed71e34159003c0000000000000802b052443a18603a4032000a000000100700fe0edc61010c011800500000000000000000601b01c3097411400980010000000000c04505ac26705ac045000c00000000000000006019c19b08480ec00840010000000000c040050c21c050c040000c000000000000240970af84730a7008200180000000000000000c02e031211e8246017000300000000018070099847d0bcc0a100200000000000000000400fc148093c18c01840060000000000802603d4234078c08f00280000000000000000300c0101081c18501880060000000000c030040420706140620018000000000000000500e38a2d25c02cb00c8000000000000280dc120c7ee143c118003c0000000000000002e07684ce102811600480000000000000000a026c21c08fc0be003c0000000000001806c070c25d045002600040000000000000019d2e995ca33c824800540000000000000012525c54c33ccc39b00d4000000000704209026b15eca3774236005c000000000b05d0b527659d342b5015200240000000000006426b37d1ac04a3045d0108000000000001f466757859902a781660028000000000000000921680e9130dc34100d4000000000000000e31bccefd2b8c29400980000000000003010c1a58e4d2cbc2f300c80000000000004816e1ef8e8e281025b00900000000000010833d2de8e3718f80db0018000000000302405b34b957c32e441fb0058000000001607ecb915f0d2e516cc090000c000000000000541c826f127733c831f00c4000000000001444483c2d2061e7c102001c000000403a0afcb054504b050afc03a0004000000000301d443a36090f421e818a004c000000000a04607544328ea81340084000c0000000000001808e0f8ca65297037d01300000000003015c2d22390b09147c0c30018000000000000000540cd88611e0425a00e40010000000000007c104890c1ac819c0060000000000000000cd159497815780ef0024000000000000140920f5c8991c9822c00d4001000000000200cc12cc91a195c180005c0000000000003812e176c95b14b00e80024000000000000e82a720288490c0805700080000000000000c0670b88677144815300580000000000000804c097460016241d800c40010000000006816f14b865b0b18063000c0000000000000c052084c4820e6c102004c000000000200f41b810d43e80574028000400000000000000032094c76e205030e0168002000000000000c8150093a14f00ea0024000000000201ec5bd580e03d4b5c42d012c001000001708d8ddd7b29ac52408108001c000000000000481af2a197154d285fb025c003000000001684f14a2182a2da81c400400000000000023067c52d970424f01340024000000403d0bf8c404d38c400bf803d0004000000000100f42fe310134e31002fe00f40010000009041c746476d102190c0ca00180000000000003812c1db91603e9c53b02380030000000005c1aa25192b837d838c00e8000000000000c8308347d35728381ad0040000000000001904933d352311f8011d00240000000000005014f1a98b791b6c14c00380000000000001407f0eac9b626f43a101c4003000000000200b3128caac23b029000c4000000000501fc3ab26d89bd0e84071000c000000000201804163cb5642357c32200f80010000004026c59146a95f52b501ed005c000000403e0c88d5f5908f2d10580600008000000000100c024c28a5285393447201e80030000002013432830ad33031a02fb00c8000000000502484d03ca530724f0185003c000000000e056085b4a1501b159809c0010000000000000100650c58928295c44602400040000002010426320f4acf15140d900200000000000000803906203a30d5812d0090001000000200e41880e8c35604b40240004000000000000000320640334087006e001400000000000040116130070c0f100aa001c00000000000068184165c6d90bc0066000c000000000000180800a184380a180800018000000000100a01560ea43a9055802800040000000000000803d06e04350fa015d00a0001000000100a015d0fa043506e003d000800000000000000001005807102f807100580010000000000401601c40be01c40160004000000000000100760cb0754196020600d0001000000100d020619607540cb007600100000000000000402505844731500239012c002000000000280b40dac5a40d300a0001c000000000803745a9326caa30d7405900080000000000003813e1b74d1225f429200e40010000005026c4832e7cb9f120c09b00140000000000001408c0fb49fb27343a201c4003000000100d023d2068b0a16e0103002c0000000002013c2ea2488aa612940ae0018000000000000140710bbc79e1fd032b01a80030000001009c18f17cc8e014140f5002c0000000002010823c1bec87c0fc80a0001800000000000010063096850110a015700980010000001009815710a0501096806300100000000004018c25a1404428055c02600040000000000000401a030c2520c3c1aa014c004000000100680c3094830f06a805300100000000000000402a0520301099c0a000280000000000000000f02ac27a0d8017a0098000000000000240c1117489f188017500580000000000000402805dc4a3157021900d00000000000000c04f08a055b12c415000580000000000005c18e1a048f0110c0a200140000000000003811815888f015881180038000000000000341321d04eb82a442820094000000000000701fe2548ed621f419e004c0000000000000803a06f84ed155020400c40000000000001006109bc5a512a413b004c000000000000c42331d0c86a0de4073000c000000000000240af102c89b1ae41ca007c0000000000003c10514788ef167c130004000000000000028091084828904580250004000000000000040250458289084809100280000000000000001303302bf0d4012f005c0000000000000000e02a827e0d7c17900980000000000006822c2de147034b02db009c000000000000a42f8362548e2c601f70054000000000000180a611ecaea25f02a400ac0000000000001007f0f28a32289c36d0124000000000000240d91508b8522801fa0064000000000001203492910b0310b007e000c0000000000003010a17f0bca21d82120084000000000000481601c3cc1e1d7017800480000000000000803a06d44bb14701f400c000000000000010062099c56f11c812c00480000000000000401702f42560b8c14f00a00000000000001805706702f7085407a00180000000000002c0f8166cb47214c2180088000000000000b4271238cb29141c0bb0018000000000000180870d587e01d9c29700fc0000000000004011f15888fd157c108002c0000000000006c15210e048506b403000040000000000000c05a09444dc0e4c0de0034000000000000340de0e4c4dc094405a000c0000000000000c05408404320c300c00030000000000000300c00c304320840054000c000000000000881c41ac48ea111c0ab0018000000000000180920f508c91cb41f5008800000000000050150183094113ac0d500200000000000000803105fc42b11541a900b40000000000002007b0a0c4d30d800c500280000000000000401b03f436110741ad00b40000000000001c07f09d84480a88085001800000000000000028091086129d449402780040000000004014c19e8acc19e814c00400000000000000000c02e4360176c3b002e40070000000000c05308f457c137816a0064000000000001203e9388516e1e8810f00200000000000000006d143cfab420861a02c8004000000000c02f130e91c526201bd00500000000000000002d09cc993361c71004cc00b0000000003c1391b2cd66278c28300a40000000000006019f1fb8dc522d41d2005c0000000000000002306785fa22684c10384009000000000140780c547b71e9c2ca0118000000000000280b80fd08581b641f500900000000000004c11e145c8b716ac14400480000000000000001d060454d1a302f601c80040000000001006b0b0c65716081b4009000000000000074181153468c0bd8072001000000000000000004011415109d81d6020800a0000000001004505442760758082002800000000000000004013014f076c0e600880010000000000c03e04b01db042403000080000000000000c03604381d6049803d000c0000000000000000300d810e075812600f40030000000000802803ac1d6052404b0010000000000000180980df46b7127010e003c0000000000000c04c07cc48a0fd4130005c000000000000280d410086360d3408c0014000000000000180900cb860310900fa003c0000000000000c04506a43d00dcc12300680000000000001807609284180b500b3003000000000000000001003c03200c800f0004000
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nw12 : advance nt12 v11 = v12 := by
  apply checkpointCorrect nt12 v11 _ _ _ _ _ 24 27 ng12 (by decide)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
theorem ne12 : entry ar12 = v12 := (nextEntry nt12 _ _ _ ne11 ng12 nr12).trans nw12
def nt13 : Slice := (.branch 711 (.branch 329 (.branch 161 (.branch 63 (.leaf 27 b1300) (.leaf 36 b1301)) (.branch 98 (.leaf 36 b1302) (.branch 62 (.leaf 34 b1303) (.leaf 28 b1304)))) (.branch 168 (.branch 68 (.leaf 37 b1305) (.leaf 31 b1306)) (.branch 100 (.leaf 36 b1307) (.branch 64 (.leaf 30 b1308) (.leaf 34 b1309))))) (.branch 382 (.branch 202 (.branch 75 (.leaf 38 b1310) (.leaf 37 b1311)) (.branch 127 (.leaf 47 b1312) (.branch 80 (.leaf 36 b1313) (.leaf 44 b1314)))) (.branch 180 (.branch 111 (.leaf 43 b1315) (.branch 68 (.leaf 36 b1316) (.leaf 32 b1317))) (.branch 69 (.leaf 34 b1318) (.branch 35 (.leaf 33 b1319) (.leaf 2 b1320))))))
def ng13 : nt13.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr13 : nt13.rows = rowGraph layer13 := nt13.actual
def ar13 := levelValue (rowGraph layer13) ar12
def v13 := advance nt13 v12
theorem ne13 : entry ar13 = v13 := nextEntry nt13 _ _ _ ne12 ng13 nr13
def nt14 : Slice := (.branch 763 (.branch 357 (.branch 162 (.branch 56 (.leaf 25 b1400) (.leaf 31 b1401)) (.branch 106 (.leaf 37 b1402) (.branch 69 (.leaf 34 b1403) (.leaf 35 b1404)))) (.branch 195 (.branch 99 (.leaf 30 b1405) (.branch 69 (.leaf 33 b1406) (.leaf 36 b1407))) (.branch 96 (.leaf 28 b1408) (.branch 68 (.leaf 37 b1409) (.leaf 31 b1410))))) (.branch 406 (.branch 230 (.branch 107 (.leaf 33 b1411) (.branch 74 (.leaf 38 b1412) (.leaf 36 b1413))) (.branch 123 (.leaf 40 b1414) (.branch 83 (.leaf 45 b1415) (.leaf 38 b1416)))) (.branch 176 (.branch 113 (.leaf 43 b1417) (.branch 70 (.leaf 38 b1418) (.leaf 32 b1419))) (.branch 63 (.leaf 31 b1420) (.branch 32 (.leaf 31 b1421) (.leaf 1 b1422))))))
def ng14 : nt14.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr14 : nt14.rows = rowGraph layer14 := nt14.actual
def ar14 := levelValue (rowGraph layer14) ar13
def v14 := advance nt14 v13
theorem ne14 : entry ar14 = v14 := nextEntry nt14 _ _ _ ne13 ng14 nr14
def nt15 : Slice := (.branch 794 (.branch 365 (.branch 165 (.branch 58 (.leaf 28 b1500) (.leaf 30 b1501)) (.branch 107 (.leaf 32 b1502) (.branch 75 (.leaf 38 b1503) (.leaf 37 b1504)))) (.branch 200 (.branch 94 (.leaf 32 b1505) (.branch 62 (.leaf 36 b1506) (.leaf 26 b1507))) (.branch 106 (.leaf 41 b1508) (.branch 65 (.leaf 34 b1509) (.leaf 31 b1510))))) (.branch 429 (.branch 212 (.branch 100 (.leaf 34 b1511) (.branch 66 (.leaf 28 b1512) (.leaf 38 b1513))) (.branch 112 (.leaf 38 b1514) (.branch 74 (.leaf 36 b1515) (.leaf 38 b1516)))) (.branch 217 (.branch 125 (.leaf 41 b1517) (.branch 84 (.leaf 40 b1518) (.leaf 44 b1519))) (.branch 92 (.leaf 35 b1520) (.branch 57 (.leaf 31 b1521) (.leaf 26 b1522))))))
def ng15 : nt15.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr15 : nt15.rows = rowGraph layer15 := nt15.actual
def ar15 := levelValue (rowGraph layer15) ar14
def v15 := point 794 12 19 9 0x3f4008381c0ef9fcfe5f2f97c7e3f0f78abdcb55afb7d9ebf5ae975eaf4fa06432f3f98a251f2afd7fe4f1d02813ef1174bbe164323c2e974f81f3dfb277bbbdcedf6fb5daec8b059d85badfafd6eb7585e2f17f567b3d9e753a7d3e9f4ba5d2e8f406c361b73f9c532994f9ac160b0799cba150a85432090795c9e472391c7a552a95c6a5f14ce67e2b49a5c4e270f87c3e17069d4ea7535f8fc7e702cf67b3eff7dbdc7ef378e874ba5d1baddee979b9dc6df6db6da6d76bb4d9ecc763bd96c760572bec35ec4626bf5dada2d1759abd56ab53a83118b4fa666b374ba4763b347a2d09acd7a06b35b3f9ecee77399ba954b3599804033197b5daf2d95783c3290984e4f2573b9e47218ec7e3f1d8dc6628918bc5624df88c3b670d85c260f0581c0556ff7e81df6f96ebddeaf378bbddabb75ba5cee772b95c2e371b8452296fb7dbadd6db65aed76ab4da2cb67b3d9acb64b258ec5623d58ac2e2b0d85e760b0436bf5eaed72b75aacd66b1198cd5ead55aad52a752a9546a14da7d3a9d4da64aa554ca5d2a9549a451e8d44a2d128943a150683409fcfa793d9e4ee773a9d4e673389bcda6d359acd2673298cc25e4497cba5b2c95ca655299449e4d2425496492339c8a42dc9047e3d1d8e46e35198c45e0b168ac52271288c421f0e86c32170a84c22110683c1a0b048240e0501803fdfcfd7d3f1f6fa7cbe1eef77b3d5e8f3793c5e0ef77bb9daec75badd4e974ba1ce8073b99cae571b91c6e370b89c2e06fb79badd6e36db6da6cb61b0d76b355a8d368349a2d067b3d9ccd66b3196ca64b2190c7633198ac36231186c36130582c0602fd7ebe5eaf176bb5d2e570b65bad96ab45a2cd64b158ac160af572b95aad562b158ab552a954a954aa550a753a994aa552a9146a35128542a15027d3e9e4f2713a9d4e26d369a4ca6530974ba592a9449a49229047a391a8c45a29108944a210c8743215088441a050481401fcfe7c3f1f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b351a4d06533998ca6431988c2602f978ba5c2d968b2562c15cac562a950a65229140a250279389a4b2612c924a249248e48239188a442190c8441200fc7c3d1e0e0763a1c8e06e361a8d06632188c05a2f170b4562c158a85229140a04e271309448241188c4622108803c1f0f8783a1c0e06c34190c05c2e160a85024130904420100783c1a0e06830180b05828140a048201008038180c04028100603010000200 0xa001ca01b140aa881df10260c014f4004680004000000000000018006f00a98074fc27a406acc08ab80507c011a8000f0000000000000000011003440362c1720045ca05fc403a4000dd0000e000000000000068022f0335a1dda07e9a902460fcaa06fd001348000e00000000000009002dd03ef421e6884438f6f40dc460589c00dd80009000000000000050013e01bd010d5c4b9f0a32a0a89804eb400e48000b00000000000007001a202220133604fac89d3b0936a03e3800a300007000000000c00448068b03e0810884218f8204e00dd4002400001800000000000000000a002b0036641cf4472510d2270ab4003618004880000000000000000048016b021c61547864a70e3da0f1f0070b4013b8000e000000000c003d005dc03f9e14ec835e284284025080080c000780000000000000000040019b02cb61ec9499c916c4b194d00c53c023d0001a0000000000000e804570592c2d988acf514125121a80767801290000c000000000000050013501a700f2583ead879c10702c02f0c007e000060000000000002f80863074642aa88760d09d1505f56016a40017000000000000000000b8031103bd01dabc6e168c9470b52004ba800c880009000000000c005080971071802806072080a6ea079e4028f8005600003000000002800cd812c40b382329e870e587a7203bfc00b54000900000000000000000050011701362095f821cb03851028d400b20000c800000000000004001b0035202cfc11c643449045b1027840084000070000000000000000002000a000c8005b001148016c000c800028000020000000000000080030805910437c18264432a85836032da00b10000a000000000000004001600291021400d4742cc50514a04e600268c008b8000a00000000040017002cd025c60f574318804e52038da010400014000000000000000000000024006dc068c027b40664306f2c02e64005800000000000000000000001e005ee05de0252e865be0792403b2c00a08000600000000000009803360494e282749bc3119580ea52053a800ab800050000000000000c003e4054e82c33ca16c10e060c9ee03c740054800000000000000000a0026c031ea1b01069430bbc70944602e680043800000000000010005f8090b051ac13e80236201c76009a600128000080000000000000000000000a0025a024100cb001dce01e1400c70001d0000100000000000002800c800fa0071c0159a01c7000fa0003200002800000000000000000000029007900662020aa84402038b2010c8001380000000000000000000001500470047201b8c0478004eca0230400560000300000000000014006a4091644b49510851c4d71559a06ca800c3800050000000000002580b0d0d40c5e8a91f50181aa0dc5802edc0029000000000000000000d8038d04d182a0e09eb6106900b69402eb4003080000000000000000180059c0691831720a1cb8e9f308f640209c001e800000000000000007d0152e106da4fbb8a7fb09c2503ca800870000480000000000000000168065d07aa238774b43a9002f09b6a02314002080000000000001800ae814230df044375097a609ece0495200ce80009800000000000068021402c3c1648c4e7a07f2d05e2801dc20036800018000000000000000004801830238414718534c09c07084a402fbc0062800030000000000000900298036281b1105b9f886e20536201310001200000000000000000010007000cf4095142ef506b4006da402eec007200004000000000000108033f0327214064384e046b8025c200774000600000000000000000018008200c4c0778020e38443b0420801c080048000030000000000003f00c300af063e3389b880ae480535c00ebc000a80000000000002800ed816db0d58036be0685105c26023840052000030000000000000000007001f502b7a193686c300db4a0cc860512800b80000600000000000018805a4062182a1ac7ce18a2750588401194000e0000000000000000009802250294a1437044900656b03e6800df0000c8000000002001580365031e713f103c28057e003cfd012b6002280001000000000000010006200af007ef629f3468ec87aa703ec800c140009800000000000038011e018820d186324f05b7c04e5201da40044000028000000000000000003000d40122c0a9a82f15866ca06ba8031ec008a800060000000004001a0036602e9e1284c37cf84dd902f0c00aa8000a0000000000000000005001b602b1a1bff085f992f3613e9a09098017c8000e0000000000000a802fb03fb823abc93a391d830f7ea055fc00898000000000000000003000ea015fe0e0383fef081aa06fe60248c003480000000000000c0042006bd04c1e198f042978536302ff400b40000c80000000000000000000000e0029a027bc0f170275802daa015d400310000000000000000000000070018001af40c51827640389c022ac007900006000000000000078030f052f235740f1d11f8771e0020c17401b90000e00000000000012005cb07f684443504fd1cd5116cda072b000a50000000000000000006801a70259c16ad8637f8cd310c38604cb0008d800000000000000000a002590307c1a5a8681a8c2270a73203aa4005f800000000000000003a80b030a0983c040a1570c39b0643e0125c000c800000000000000000c0036c0481e266d895c3113ad0e7a804e98007b00000000000000c005580ae208d9234be097d88d2d2085fa02240002880000000000002c00f7018770f5ee452a490a088a3b038220083000048000000000000000009801f50257813af44e698983d08bae035f0006500000000000000c003f806f3054981e728551c0718b0432e00ec0000c800000000000000004180ace0995c3ba30aa460da8a075880169400108000000000000000004801a502b3e1d0e88de1941d814c260909401628000c000000000000078027403a30235489ab9934bb10de805c04008d8000000000000000016004e00565e291548ffd0e6d609ee00280c0027800000000000000000b802e803b4220a9486399021f0de9804c400077800000000000014008000f130c2e84913ccb7e900330886a01a60001400000000000000800410094008cc83d884c8d612e7a0c85c033ac003c0000000000000380111019e41120054618c2248cbbc05b2c00ee0000980000000000000000040016001e5a0f5f034b8050100348400d48000f00000000000000000070022202990126383624044b002410006cc0005000000000000000005180fe00f8e0671c13a411b88910b1203bb00035000000000000000004280d380d48e5bcc92dc69debc15dc606740008d80000000000002800ee81a0512dd66777d169816a890d68a032900036800000000000030012381fc1168c4746b118c4936ba09394019c800120000000000000000007801f602d441c4cc875c93c7b162ba0af1001f4000140000000000001c005c7064cc2e880a0c690a860cd46040bc0060800000000000000000400101017be0f110479b8a3210af980503800b38000000000000140057808cd06226206445317066bd0393c00c0c000a000000000000010006a80daf0bbbe4c9f4f61017bb2107b604804005880000000020013c036383ae51d70872d80db128c50504ce000af4000600000000000000800338071b06c0e31968b71e152b512b4806fbc00cb800000000000014006980c1909b2e3c59cbdd092c030e2c80488c007300000000000003c012481b661141452330bead8d249066260126c000d0000000000000080040807c605614191a0348e0316401392002c8000180000000000000000090029f0391c1f8d87ad20d54a09f2402d580039000000000000010006780ccb09ef0349387b5107fe40374e0088800050000000000000000003000db014d60d5303d0b8812807c3a0314c005e800000000000008002b804fb040a01890845840593a030c0009b40007800000000000000000100057009a207388292206f8e08a1c0483c00da0000a0000000008002b804d1039c41491037c70450e0241e006d00005000000000000000000480237044483096ceee821908224700ece002418001300000000000014006b8094f04dc2d183c1c3cb13aba05370005f00000000000000000070020902d6a1987c66b90c2a00af020466c00a9800060000000000000880266034641c9fc6d520bca708fb002ad8003880000000000000000a10201a1e148b4301dd802387e1207e035b40027800000000000000004f8119d12d6c86405c136add4423c9a0c4b401880000b00000000000062015c016cfc9ad41d9f2a9d441a184064a8006900000000000002c01298220918c9285d3d64511d79f12af4052b80084000030000000034016d82a431e06497bb968801926e0c7c4026600020000000000000058023603b5525bdea810d593a945a108480013f0000c000000000000000000b803d6061703e3c91df8a646325a740fca8025a000140000000000001d007850980e4f20d2eaa22b8e1e6720bd1401b00000e0000000000004280dd70eb6e672b546fc1df96138a404f240057000000000000000000f803b304cfc29f8ca50b92b590f2e604df40070000000000000000000c80317041d2251209a011332b1267807fd401530000e000000002800cd015070e592473e4a6350b4500550e00ec4000a00000000000002000e501b3c1463870a5932ca9a01d10f0204d48007f8000300002001bc056305e922c4ee9a7a5011a8c80d0437e008580004000000000000010006c00dc80bcc04cab8f9f499e72154d0080b0012c0000b00000000140084810cc0e08e57079067a18042102d2045f0005500000000000004801aa82af81ae1a77c70f97e8f0fe0650a00fa400098000000000000000009802760365c2030c8cfd1240311986075b0011e0000a0000000000001180428051662941c977c106a10d7da04fd000b3800060000000000002a8082e081fc358d49fc78dce7088700210800230000000000000000005801960234c13e045016097300873e03724008e000060000000018007800bb007a1e247a05234856b30284e00710000500000000000000000020009f010500b430384888420091c00479800d60000a00000000080031805e50499819c2c438c053a302ef200a6c000a0000000000000000006801fa02e7c1c0847cd610b0b10dc4076e4012f8000b0000000000003c00aaa0940c3592c8f448b3a606414015440012800000000200184047d84f712714a9425114d40f996064f800fa0000a000000000000004002b007a5084fa40f70f5a61ca8b19c800a5a001908000f0000000034013c0210e160c66c125007292596098ac01efc001a80000000000006801fd02da21acfc74ea8f6b38f8d20700a01334000d800000000000004001e804db0533e2a6ccad201646a167f60a50801cd00014000000000800358076d06fb032570b5da14b7912b5a07dc4014c8000e0000000018008c810a30cde248b8cc4ce8ff16095cc0223c002100000000000004c014d81d3711a1851910bb0f8d25206d2a0167400140000000000000040021004cd047301e3ec649e0a6c00867803104006e000040000000008003b0075e05d5c224cc649e096880704c026c000540000300002001080266823980f1f6324f053600433c0188200370000200000000000000000010005100870061d822c7062ff08b0e05bd8018d0001e0000000008002880438030ec11638317f8458702dec00c68000f000000000000000000a0023f029b814ec04c8987ecb05a1a017cc001980000000000000400230051504b341e58c57f0071ed03eb400cc0000a80000000000000400298060f04f1c1aeb841ca048e2022c600630000480000000000000800410099908d5a37a209c428c438068c2014a8001080000000000001c00a6012550d02240f809404899320441400b3800078000000000000000003000f0017600f43c48f40a4690ad660509c00e20000a0000000004001c003e103ad019d8455b18849e05b1401828001b0000000000000080037006c60587a206b0571106a770383a00b1c0009000000000000000000c0027c02cf615bb44ca087ba60567601688001800000000000000000010006100bca098e0381389a230c3e406a6001470000e00000000000007001bb0239e131ac4a92885580676601ddc0023000000000000014008a812270f24a59498f0ba9268409a8601e20001800000000000002800ef81ae313512629f8e87c8fb7e075d8014b0000f00000000000000000050019a02a0e1cb248e7c94c6a168a00aa1c01d88001400000000040028806c406f4232af8ab6610c390b8c2030b00036000000000000010006800d120ac663f90cad368d85e074a20175400130000000000000000002800af0119a0c44c40c88a62e0cd7a07278018180014000000000400180033d0312a1689c516588e3807112022d4002d000000000000008002e805bb04bc41cfac549d875ae04a5c0127c001400000000000000400190033a02df813c1841c5865b9043f4010f400118000000000000000002000a8011860bd74390b87eaa080900383800920000600000000100054008c305eba1c85c3f550404801c1c00490000300000000000000800380061303e0c11020220401f0600c26001c00001000000000000008002d804be033800fb4c239782524010d4002dc000200000000000000000010005b0097c067001f698472f04a48021a8005b8000400000000000003000d80120609d20255d03e6b02bd400b58000c000000000000004001a0035602b400ef7c251182944013a400378000280000000000000000030011201c9413e2c65b20f291106120763801288000a000000000c0052809f807d742d34c7b2e09be0055c4011ac000f00000000000000000018007f00de60a9303ce50aa380e3160865c01d8000190000000004001d0041f03cde19d5c54750843605d86019bc001e000000000000018008200cf608b182b1b8642486a1a02fb4007c80005000000000000000000300104019ec1163056370c8490d43405f6800f90000a000000000c004b808a40697625774660a082f104a5c01030000f00000000000000000018007500bb6084c82dbe87e6d0ae000723001f50002800000000040016802b5024860f76437bc86cb80715203ce400f380014000000000c003a805db0426416df43f36857000391800fa80014000000000000000000000001000500064002d8008a400b6000640001400001000000000000008002800320016c00452005b000320000a0000080000000000000000000003c00b9a09e20327a869bf05a8c01c980026800000000000000002880c6b0f86a73bf97118a0b951403a04ac0004c000000000000000000f0042405c603371cc6d39541a0f8a6044ec0053000000000000000001e007440879e3eedccc329286b0b9bc02c74002e8000000000000000088017fa1346460784d0268c3fd04b9800a0000048000000000000000017006c3087aa4128cd9cc146d40d478034e0003980000000000001800b6015d10faca4ee20b9480cc8206518013a0001100000000000006c0243032231a2885edb09d25075a6024e000404000180000000000000000050019a026ac1879870ac0eb1c0d33e04824006c000000000000018008900e4a09f1632d9079488830903b1c00944000500000000000000000000001e006ae060501f8e0441603dcc01630002a00001000000000000000002800864070c021e8041a00336800ec0001200000000000000000078028a037041b4105b0e085fc054880145800158000000000000000011804d80561022ac05c6c0690003070007c000048000000000000000002000ec018c40e83037c805cc0041480115800140000000000000000001800bb014be0cec8356e0617404dfc01964002c800010000000000001b8055004938182c03686035700157c00300000180000000000000000018009700ef608c98237e04114035cc012ac00248000100000000000002000be011c609d1824f803e2002d8c00d0c001100000000000000c004b8077b0464c11bf0208a01ae6009560012400008000000000000000014007300a7745b0d15595244191b7d80895800e8800050000000000003e811a313e90836b96a6e9af450d3e00251c0019000000000000000000e8044a05eda32af8b7ea923610c3b40319c0036800000000000000001d8076a08a183e2b8bd498f7b2084ca01924001200000000000000001ea04f573b24f13f162cb61ebb20b30a016c4000a80000000000000000a20229c22494d7a6e580caf4f81a026057d400510000000000000000113033d32d14ef6f664e67272211174602cf4001c00000000000005c0265841a52a6dac0be198bc196420b3d801efc00178000000000000b003f285df734e98d0b717c9913f66073a000f60000800000000000015006750848a40770db1b155e80f27c048a8007b80003000000000000000002700add0e3be76fadb75b2e2692291c0aa04011a800060000000000003880e8c11a5c87df1c80caa9941b51a06a70007080000000000000000c4823221f5a2b4335c4521f4d00e7aa0266c00188000000000000000027808c40a31a4cbd8f91495e8a0cb08029c4002100000000000000000110048b0641c38838e36f9a28a159a6076bc00e300006000000000000188060807be040e34eef41894b1177e04c74005d80000000000008802458320e1c41c71b7cd1450acd303b5e00718000300000000000004001c8033472281aa24f1634016bd60a5e001d700017000000000a006240e318be2344b20b9250ed8108d24023aa0032c00010000000000000140095013aa10b0c681713ac19d087142f4060bc00a580004000000002000d6019cd142d273cb93f101a46e0fb4403bcc0041000000000000038014b023c1194028250d3d8c1671c0af9801f9c00168000000000000e8047605ca12e000a0c4d03068bde003ab0006640002800000000000000001580609084664829112929d6dd165c206f3000ba800040000000000003700c1f0cfe45ae311bcf9922b0f84a03af8003d800000000000000006a0148a1332870ecd1d6793a5008f1c01714000e000000000000000000700259039ec22de4917e111140e3e804ebc00970000400000000000011004ad05c322cdd499fe0ef130a25402af80033800000000000038012c81cf6116f248bf0888a071f40275e004b80002000000000000000000800265035a41e71879a60d9120a6f40315800410000000000000000006001e802d1a1b0f873b28e1d60c568047a8009080004000000001800988108c0b48c364987731075d6030fc007400004000000000000000000d003ea055c22e090ae3112d020e91404a9400828000300000000000076014170fe684f968ada00a702042d2009780005000000000000028013c827211ce10957b16b821a57c0e17c032b0003e80001000040032c08ea88d243b604b925112c80be23038c6006240002800000000000008005980f160ec2e63d193b0c9d9c314a9e0628800a7000040000000068026983c09239f094d751fdc8ff62060fa00d5800070000000000000d003e8852d32abd09c59508bd8ccea04372007f40003800000000000008003e809590923c42cb4ee6a19d3414d6e0727c00de00006000000000c005580beb0aeae4ab58f72418443110d204b38005d80000000000002c010281d93155da6be00f67a0fc0b06c0201080000980000000000009402818345d1c7ba73620df5b0c99304e7a00b1c000600000000000000800450095b079fa2bf00785009f88063ce01b28002b00001000000000c005f00bec090262ffe0785008f5004da2010e4001100000000040022804ad83cfd15f803c2804fc4031e700d9400158000080000000000000000018008400df809d4434650864409ed604fd800e70000a000000000c0042006fc04ea21a328432204f6b027ec007380005000000000000000000a002f8038b018b1047ea05ac802fd0009280007000000000000000000e003f404dde24c4879300b5de07a34021dc003300001000000000000208076c077e42e6007b6e09100047ea00d100009800000000000000004880d160aa9c35d00751606ff402ca600660000380000000000000000048018c022c61238841ca06bae04f1c0183c0029800010000000000000a002df035f0176f044e8058de03070009c0000800000000000002400c601163091c420e5035d70278e00c1e0014c000080000000000000000030011d01a860e92036cc05d14046dc01680002800001000000000c0059009c9062c81a470323402b0a00f8c00204000100000000000000000008004f00a1e070b8201a040340385c0143c0027800010000000000000a0024e024b00dc8023380274c012480031000020000000000000000002800f5017660d260327a05764043bc015e00027800010000000004002780578043bc15d90327a0349801766003d4000280000000000000800450083905768181e02f5c0297a00f3c0020000010000000000000000000800350058c037700f0a01e1401bb800b18001a800010000000004001a802c601bb8078500f0a00ddc0058c000d400008000000000000000050010b8100245fc90f8c511e3108b06018b0001180000000000000400368098d092683a970ab3a0ea5c09268026340036800010000000028010e01c9d120344e7a09cf40901a0393a008700005000000000000000000b0032804732287e8a1ab922ae0e70c04b100084000030000000000002e00980099fa3df2cac800d32106c6e01444000f00000000000000000030011001ba211bf84f5d89f6408dce0340c006a000030000000000000d0033403d061c58c599a07b29046c800edc000c800000000000018008800dd108dfc27aec4fb2046e701a0600350000180000000000000000aa01b941509e65480d39a8c21b049cc009ec0005000000000000000001200570074a03c6b0daea1690210a8605158008800003000000000000550109f0f2b857ee4dfc60fe3e07ab4015c4000f80000000000003801a4031ce237dcb2119a4af1da620f6d6035ec004080001000020020406bd87b6b3b4c4d2579642311bee0639c00d2000070000000004003900a760a80246948d97a93c5d0d50803d7c00664000280000000000000800680123211d9477275704421bbf16df2069a800ad00004000000004001bc03193218c69fd15628496db30a57201c4c00140000000000000f804b00637832efab77692fe08e4c3048d4008440003800000000000004002d80878098024af79138b9dc32177a207c8c00e780006000000001800a701614126306bbd920d69602c0b882023f0001c8000000000000300122020b1177267713916ee92bea08bc00186400118000000000000700240035451f71c84a3902a20e5710563c00ba40006000000000000004002c00704066822811874440a0460668201c10002c00001000000001800a4011c20b84c342886d7c06ac002db60076c00050000000002001600382033411408c3a22050230334100e0800160000080000000000000000098029b0396c20cc8872f100fc0dc8204ed8009b800040000000000005700db40b1d83bb0c8f2289a52046dc00bf0000800000000000000400278067306db6352e8c19a14b0f1020e0548c009b80004000000000c006180db30c12449f24cc5e8fe33086e801a78001500000000000002400dc818501121a55484c2768c9f105a2600eec000a00000000000007001d302752166a65d2f0b3d209de003ab6007d8000400000000000000000048013c019ec0dea8342c855ba03af200ed0000f00000000000000000018008500dea096c82d0d062460613602920006680004000000000c0042806f504b641686831230309b0149000334000200000000000000c006c00eed0c37445ec8bc3c0f2b00918e0252800350000100002001a804a5048c71e5605e1e08bd9061ba01dda003600001800000000000004002600648064e02cb3c95df8f1830b5f203b0c006e80003000000004c0177820cf122f4487948784075ad02c6e0063c0003800000000600324069f853d71d3fc4d4d0627e03ae400f380016c000080000000000000c006480d3f0a7ae3a7f89a9a0c4fc075c801e70002d80001000020016c03ce03ae4189f84d4d074ff053d701a7e0032400018000000000000040021004d7048ce1ffbc700f0c59b0a9dc041c4009c00006000000000c004d0092d0725029cfc77b50a419064240174c0016800000000200108026b824670ffde3807862cd854ee020e2004e0000300000000000000000018008a00efe0aea83927088070900603f0000988000500000000040021804a3040e418f7845d40581302f5600960000780000000000000000018008000d280933c2ec506cdd071c803210007f800050000000004001c803b80332e13c68383f048f4028de00898000780000000000000c0040006940499e17628366e838e401908003fc00028000000000000000002000bf012160a35827d0046c4038ec0134c002500001000000000c004c007a30496c132b024dc0209600c76001c4000100000000000000000018008900d1607c1021108431f0409c01ba80048000030000000008003100523035c80fcb423098246e010a4002dc000200000000000000000178054705f902d48c9a230eb51098b8024b400248000000000000000007002620395822348905d112d80e30a047f800638000000000000000006801e00298017e0864220c1c10a59c036f8005000000000000000400280063f063282c12090be0da1c08f7e0243c002800000000000000c006000c5109e0437ce890318a9cb056aa010cc000e0000000000000000002000c40124809d30233803720024b000938000a0000000000000000007002bd047922c20cbb62162b912152059c4007800000000000000000020009500de008afc27398522004d1001c54002e000000000000000002c80ab80c108563d90cee170480d008028f4001d00000000000000000178068f0872445754ff529ad1d13c060598c006e800000000000008005600daa0c8724e52cdf19123d10a75602500002400000000000001000988157f1146c5ca88dc4b8e812065b600fc0000900000000000000000090027d038d42139c8cb2114540f186051f000798000000000000000010003af0497a265c4923e103410cbea03de000518000000000000000004000fd016f40e74c431e09251090520388000640000000000000080030805e504c701c09c4d11861f20353000a3800070000000000000080040809dd093e03c3e8b4220f7a509514022840023000000000000040015d8216613e1c536a0a08288b99032ee006880003000000000000004001f004fe0524a26644895b8ecdb0bbc603c24005880000000000000c006580dc30ae163abc88f8709df10491600bf00007000000000000000001c80600066f02efd09b1e0e50f08dba01f280019800000000000000000c0031b040b823e8c915810c960d80c0426c0058800000000000004002b0072d076c43517caa3e0f537097f2023c4002480000000000000c006300d3f0b1a040d44a9b18c4e605f1e01054000a80000000000000400330087707a342d77879300931204dde00fd0000e000000000000008005880cc20a04833b187612078200334c007d40004800000000000008004f80d490d7d45cecd1d5718a010ea9c0351c003400000000000005c01bb02a9e1b4607ce6d05fd8f81f0631800e200007800000000000004002280567059cc2ac5499ba904380c73403d3c0057000000000000014008a00ff00bee6400789da28afd30533c00e280009000000000000000001c0062906b82303309b240e081088ee01db00018000000000000000000800246035321ff588b68118ea0f9d805584007f00000000000000000160051705c302b25094c38f0f70b02e03304004280000000000001400a081879171ec97c0dc4a626663169fc05168004f80000000000004c01bd8300221c28aeec5b1069fa57107d60356c002f800000000000060023b83cf229054c31d5a9609a3ff0af9001a60000f000000000000004002f009000a6a45439d3ae2224321aa960833c00b780000000000000c0075811c51027068921410d9d548137e605308006600000000000002000f101e7d17b8081bdd44f8970500b02401e000013000000000000004001d0048404cd42691c97f9924851065205f6c009f8000000000000080036807c00741831a8ca2a60ff020b6b0034700045800000000000014007e80edc0b2903dac0a3a10ceb20743a018700014000000000000004001e00487047ec2120c74ea0c25908fea029e4003780000000000003800fa815bd0c9b4361806da50664302894005c0000300000000000000000048018c021e810ef038d2053900345000c58000c80000000000000800450085c05ab0198a0331402d58010b800228000100000000000000800380067a04a8a177a835a0036d2017760039000020000000000000000003000ed0157e0cb3434e88627c04f300189c0022800000000000004001f8047703dd6164d837fa03d2c01b7c00454000280000000000000000048026504ac4359e9086424ca0247f80eec002138000f0000000000002700a290c36e5d0dd36af1ce2e1241c044480041800000000000000000f004f6071fc3e890ee7019c8413f2e0660800b200004000000000c00808138d10c3e5fe68f53111ac608c0a019f0001400000000000000000030014c024a019b0080c81282b1318208220012d800090000000000000c0033f044ba256609250106bf0d0a8040700057800000000000000001300471055602a88897dc0f5ac0ab0c02c60002f80000000000000000058017802058126604a63887fc06b4c01fc4002780000000000000000010007000da00ab343bf989a600b3900578000ee80009000000000000038011601a181011c46ac88e6f07fb402d3400488000000000000080038006d00559a1dfcc4d30059c802bc0007740004800000000000000004980f560f46e60eb50b92143eb0a21201c80001280000000000000000050026c0479430e18e6969ed1d1d71c0b998018d8000b000000000000148061e082964461cfe721b0f4143dc05d8000758000000000000000022808ef0a9944f91507cd989010fa3203b000039000000000000000006d019911bc08bfeba510034edc222920924000d500004000000003801c1038f22b73ae895a4340aa0d015a12044e4003c00000000000007002de0507b36176ffc122fa1234c40f7ec028e8001c0000000000000dc04d8875ec449811712a08b21b99509ee601488000a000000000000000001a808920c4e06e851ba2a337282bf060ff20020c0000f0000000008006f8146914e1c91449d2672be881dc5608050009d00000000000001000b601d2e1a9e8a59cdd892a6f9e169a60501c004b800000000000044021183edf2bc80d07adc07f9b18a0b00201958000d800000000000000000c003c305c6a3a3c10d1424aee24ea60fc50025e000140000000004002f808ed0a19e5039529fda0abd19ec8082e400bb800000000000010007b811810fe2466e7137769b70610f9a03f98003e80000000000002000f281e60172107bfad338715e0e0aa9201e000014000000000000000000a003250467a26784947b9082c0d5c804928008e800040000000004002c007750758431ac09a938dfba0904c024b4002a80000000000005001928233d133c24a3dc841606ae4024940047400020000000000000000001800ba016381070c56998d3370eaee06e5401220000a00000000000016804d40514e231d86ce48995d05d480154000140000000000000000007001fc02ce41b5207c9f90e60110300756c01210000a00000000040020004ed0505425e68895d0ee950bdde03cf8005a0000000000000080041808fb07d9e3153890998c4ca0756a01a840019000000000000014008800f430afd63982c8d508a0e404f4c00e54000a0000000000000000001800670098a061841cf40419a044e601e00003e80000000000000000008002b005040408418310449205a6c0344c00b60000a0000000004001580282020420c188224902d3601a26005b0000500000000000000c005400b780a6ca44f18d5e5934850c3a802f980032000000000000000000d8047406456365b4cf3f16aca11ebc05e5800aa800040000000034015002302160b2610a4c4d28b6cc048d000a980006000000000000004001e004e405376288b896ad10bed0d8b6045d400658000000000000000005801e002fa81e2f88a2792a1d12ab408094013c8000b000000000c006780e1a0b3d03df749db90b92c05e30011ac000d000000000000068020702ba716d4e54d6c9212872d7026460048c000200000000000000c004e00a3108f14395e4adfc0f80c09dfe0279c002d000000000000000000d0040e0574e2da9ca9ad924250e5ae04c8c0091800040000000030011d01c7e11b264e418a18009a4503fea009d000060000000000000000005001850235a156dc627b0dfb70f82c07da4018a000140000000004001a003c503c2a1c9786c790ce020bb7e04858008880000000000002800c2811ad0ab6e313d86fdb87c1603ed200c50000a00000000000000000030013601e961184843c9074fa0592401bbc002e800010000000004002e806ef059241d3e843c90461201e96004d80003000000000000000000080038006e60597c20a08581906c62037e8009f000060000000000000700170019900c6cc2bfd0463102f6a00b94000b000000000000000000a0033504c362c100af97138860f4f604e4800870000300000000140092012490e1c64ada4b22d8bdf3055aa00e0c00090000000000000000002800f401ac612e845e658d7c50e0440631800fa0000900000000040026805cc0588a25310714d09c3205c900145c0012000000000000008003b807cf06bb829148715c88c320491a00dc0000a00000000000001c00b80127c0acf02ae704c8203cf8014400025c00010000000000000000005801fd02dfe186f8586e08f800673c01e6c0030800010000000008004b80a20079f02641055ce05678024f8005c00003800000000000014007b00d3f08d002856052c584bac01ce8003ec00020000000000000000002800f601a7e11a0050ac0a58b09758039d0007d80004000000000400218052604ec21fd6c5adf8730203d7c00c100009800000000000010006000aba07a4c25f505565856f2025ee0062000040000000000000000009002d00454a2aafcb94616d54141ca0752800e98000600000000000012004b2063b6356b8c81b94ce80ec9003f5c004880000000000002400de018a91140a55218c0b48c67d0576c00e1c00090000000000000000003000e90183a1124858c48d9000f7d207a74015b8000e000000000000060018502364160b463cf0d12e0c4400489400788000000000000040020804f804e4a226686fc58a71506c4c01a0400190000000000000080035806fb06178264a06fd509715058d601368001100000000000003c011c81b0110a60489448fe507fdc02f7800638000300000000000000000078023903602214c0912891fca0ffb805ef000c7000060000000000000f003b604dc629abc9cad1068b0bd90034a8004180000000000000c005400b7109d623af489f698c184063de012f8000e8000000000000180092811050c8ec4112c99ef8a57404c5000d08000900000000000000000018007700d0e099c833f2885900a47805cd0014c0001400000000000003000c9013320c68c3ac5882830869603a90007e00000000000000c003b8068704ce419f9442c80523c02e6800a60000a00000000000000000008003b0069a044a812fa025f40225400d34001d8000100000000000001000620096a0552814740230001a1400794000a000000000000004001d8034d02254097d012fa0112a0069a000ec00008000000000000000002000b4014840fdec57a80daf00f29806f20011b8000a000000000c0048008a907090291286ddd084e90448800d04000a00000000000000000018008000e6e0b4cc40e40aef90dce407c7801b2800190000000008002e0059e04c001db0857e187a0f04b34011bc00118000000000000000015005f6078003a8c0c72992ee50c558030200031000000000000024012c826021c3689030151a416b840aa8201e3c0016800000000000004004100c940d1565a45919261916c0fb0e03c28003e00000000000000c008a81559126c66af85182c94cac0a96a01ff400188000000000000000012004ac05b102c61099200ee9a0a0e80291c002c800000000000004002d80779076e833e08a7040f8cc0a39602994002e00000000000000c006b00e260b6444084ca77a8c53206292011bc000c000000000000028013f827831d00493e555c5717bbb0b54c020d80019000000000000054024a83e8027086a711144eb91e5006b2800e7c0007800000000000008005e00f6c0e6545bef90ebc173460e1bc03510003600000000000001000a78183113bc46ca250dc292e8609018018dc00108000000000000a00352048b225a4a88428e26b8aacd036540061c0002800000000000024010a81f86168ee71b110b9e926d30903001b4c001680000000000003c019b82c511c6de7e2ccfff60ec5f05d3600d640007800000000000004002b80771079d836d74b92c127190d41a03c7c004e00000000000002000cd8165b0f64a4ce48b6258ca680629e011e8000d00000000000000400238055a054d6274488f88908560f196065fc01090000a000000000c006600d2d0a77a3b5889d878c34606b40016c80015000000000000004001e00438040d81da146be30c7450b83e04fd400dc0000a000000000400228052404f3622f88757d0bb04086a6026a8003280000000000002400b5810e30aa3c3253871ed078f80385a009dc000700000000000000c005380a1a080a4311cc98cf0f32a0bddc042200087800040000000038014401eda120d64b0d092550855b0356e0081400050000000000000080036006c905c0c25e4480938e3950ccb20570400ee8000b000000002000c0813e00ce6c3c78c86cc08e870438200c5c00098000000000000080029004430329a125b8352f84b55030fa00cbc000f00000000000000000008002d00486030c00fab027b40308401aa0005a0000500000000040016802430186007d5813da0184200d50002d000028000000000000000007001e0020c80d31823af029e4014780039c000280000000000000000090024e02a5c12a9837f904906027a8007c800060000000000000000001800640087a04c7412ea8216b0194a007180008000000000000000000a80238023900dc6023c00276501182002b0000180000000000000000048012a017140b11823df8325b01d8800658000580000000000000000050012d01208065800ee700f0a00638000e8000080000000000000000020009700b60051280f500144a00b600025c000200000000000000000060017201d040ea0032bc04c840300000af0000a000000000000000000c002800298011548329c8418e023fa0074800060000000000000000003800cf010a608ebc21db039fb02b7800c7c000f00000000000000000058012b015a60a4d422a2834de023840092c000a000000000000000000000004000dc01034082301d6c03004021bc008f0000a000000000000020006e0081a041180eb601802010de00478000500000
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nw15 : advance nt15 v14 = v15 := by
  apply checkpointCorrect nt15 v14 _ _ _ _ _ 24 34 ng15 (by decide)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
theorem ne15 : entry ar15 = v15 := (nextEntry nt15 _ _ _ ne14 ng15 nr15).trans nw15
def nt16 : Slice := (.branch 794 (.branch 392 (.branch 193 (.branch 85 (.leaf 29 b1600) (.branch 56 (.leaf 26 b1601) (.leaf 30 b1602))) (.branch 108 (.leaf 31 b1603) (.branch 77 (.leaf 38 b1604) (.leaf 39 b1605)))) (.branch 199 (.branch 94 (.leaf 34 b1606) (.branch 60 (.leaf 30 b1607) (.leaf 30 b1608))) (.branch 105 (.leaf 35 b1609) (.branch 70 (.leaf 39 b1610) (.leaf 31 b1611))))) (.branch 402 (.branch 204 (.branch 92 (.leaf 30 b1612) (.branch 62 (.leaf 34 b1613) (.leaf 28 b1614))) (.branch 112 (.leaf 37 b1615) (.branch 75 (.leaf 36 b1616) (.leaf 39 b1617)))) (.branch 198 (.branch 118 (.leaf 38 b1618) (.branch 80 (.leaf 41 b1619) (.leaf 39 b1620))) (.branch 80 (.leaf 37 b1621) (.branch 43 (.leaf 28 b1622) (.leaf 15 b1623))))))
def ng16 : nt16.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr16 : nt16.rows = rowGraph layer16 := nt16.actual
def ar16 := levelValue (rowGraph layer16) ar15
def v16 := advance nt16 v15
theorem ne16 : entry ar16 = v16 := nextEntry nt16 _ _ _ ne15 ng16 nr16
def nt17 : Slice := (.branch 763 (.branch 353 (.branch 146 (.branch 58 (.leaf 31 b1700) (.leaf 27 b1701)) (.branch 88 (.leaf 29 b1702) (.branch 59 (.leaf 29 b1703) (.leaf 30 b1704)))) (.branch 207 (.branch 114 (.leaf 38 b1705) (.branch 76 (.leaf 39 b1706) (.leaf 37 b1707))) (.branch 93 (.leaf 32 b1708) (.branch 61 (.leaf 27 b1709) (.leaf 34 b1710))))) (.branch 410 (.branch 201 (.branch 105 (.leaf 43 b1711) (.branch 62 (.leaf 34 b1712) (.leaf 28 b1713))) (.branch 96 (.leaf 30 b1714) (.branch 66 (.leaf 30 b1715) (.leaf 36 b1716)))) (.branch 209 (.branch 110 (.leaf 38 b1717) (.branch 72 (.leaf 37 b1718) (.leaf 35 b1719))) (.branch 99 (.leaf 38 b1720) (.branch 61 (.leaf 39 b1721) (.leaf 22 b1722))))))
def ng17 : nt17.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr17 : nt17.rows = rowGraph layer17 := nt17.actual
def ar17 := levelValue (rowGraph layer17) ar16
def v17 := advance nt17 v16
theorem ne17 : entry ar17 = v17 := nextEntry nt17 _ _ _ ne16 ng17 nr17
def nt18 : Slice := (.branch 711 (.branch 343 (.branch 145 (.branch 58 (.leaf 28 b1800) (.leaf 30 b1801)) (.branch 87 (.leaf 28 b1802) (.branch 59 (.leaf 28 b1803) (.leaf 31 b1804)))) (.branch 198 (.branch 103 (.leaf 29 b1805) (.branch 74 (.leaf 36 b1806) (.leaf 38 b1807))) (.branch 95 (.leaf 38 b1808) (.branch 57 (.leaf 28 b1809) (.leaf 29 b1810))))) (.branch 368 (.branch 194 (.branch 106 (.leaf 34 b1811) (.branch 72 (.leaf 40 b1812) (.leaf 32 b1813))) (.branch 88 (.leaf 27 b1814) (.branch 61 (.leaf 29 b1815) (.leaf 32 b1816)))) (.branch 174 (.branch 108 (.leaf 36 b1817) (.branch 72 (.leaf 37 b1818) (.leaf 35 b1819))) (.branch 66 (.leaf 35 b1820) (.branch 31 (.leaf 29 b1821) (.leaf 2 b1822))))))
def ng18 : nt18.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr18 : nt18.rows = rowGraph layer18 := nt18.actual
def ar18 := levelValue (rowGraph layer18) ar17
def v18 := point 711 14 24 9 0x77bba0d068dc6fdc2311bb707ed76bb3d9ec8201008ec75c2010080e8743aeb753abd43bf4cefd2e8f47a07f3f9ff9f0a8542a13cebcde39bcce672f96140a7287a3de4f2391c7e371b8a8241713870c8670a391ce0f037e17df1037bbcddeef74793cee771b7dbedb6bb5da6cd0c86d96c61f0fd86bd3098d76b6f97cbe6b356c0606ae4d26d56ab0582d4ea34fa6d2e9349a2d1e8f45a146233419f8ac56279ecee7739209066f359963b1f312b95e5f2d86c36129b4da5e5729925564f2591676431f30c7637198bc56271187c3617095bade0f0582c0e0700ddc05fe7b7fbfd46fd7eafd7efb7cbe5eef578bcde2ef7605ddaea19ba10ae772b8dc2df6e3ddb6d96bb55a6d16744d9acb12b258d3762b0d82bf5eaeb0ebb28ae572b75aacd62ae7dab556a89f4fd4ea551a8d429f4ea6d329749a55269147a3a4a8d458cd128742a150680a351d027f3e9ecf6793b9dcea70af57ce671376934a6d359a4d2673298cc2612f974b65b2c95cae5529944a24f26934964abc92492472290c823f1e8ec72391b8dc69cb1a8cc6231178b45a29158a44e25118843e1d0e86c32190b85c26150a84c220f058341609048240e07028140603007fbfdfcfd7ebf1f6fa7d3e5f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e84a39dcce57238dc4e170299c0df6f375b8db6d365aed859361aed66a355a8d368b49a2d067b359ccd6632d94c96431d8cc56230d84c1602fd7ebd5f2f578bb5d2e570b75a2d96ab459ac164b1582b55eae56ab156aa54aa14ea652a9140a351285409f4f275389b4d26530974b255269449a4922914823d1c8d4622d14894421d0c854220d0481409f9007f3f1f4f87b3d1e8f2783c1d4ee763a9d0e873399c8e471381bcde6e371b4d86b351a4d06733194c66431988c0613017cbc5e2e970b65a2c960ae562a950a652289409e4e271309a4c2592c94492411c8e462290c88432110482401f8f87a3c1e0ec703a1c8e06e361a8d06632190c46230178bc5c2d168b0582b150a852291409c4e26128944a241188842211007c3e1e0e074381a0d86832180c05c2c150a04c2411070401e0e06830140b050241007038180a05028100603010040000 0x160003d3003c4e01b051061c6b0bcbb40c758e0732a70234c600556000057600001a000000000000000006000179001cc900fb0304565b0a3f9e0d2d89092ecf035df9009afe000bbd00004200000000000400011000173300e0130447ae0b5e6610ff940e72a106e4ac01c6cf003a9400034000000e000000000000000001000049000651003baf01191b02c64103d2fb02d09d010d65002ed500033500000f000000000000000000000001000041000447001bb700511800732c005118001bb700044700004100000100000000000000000a0002a400341201bb47074ad70fefc8123aae0ab9560318c10066800004f400000f00000000000000000400011700152200a6aa026fb504a50a04a2d10269ad00a1a900139d0000ef000003000000000000000042000b7e00ae430486930e7349170db5127db007411f014afc0016db00006a00000000000000000a0002e9003ef4023e4a09f5a716ed421bfc7911fa2705d87b00e2be000d8e0000370000000000000000000000070001d80026fa0158e205ac460c0bee0d2c38075e210207fe00411f00032300000a00000000000000001300042700465701fc6006ff680cbe150c38bb061cb20187a2002d0c00020300000600000000000000000c0002b0002e7201576704de8e093519093c5b04dc5001499500284c0001ea0000060000000000030000de00138000b9e2035c360801990a029a068319021fcb00522e0004e60000140000000000000000010000820010fc00d92e04f7c10ea33816bf8712ec9408513701d8ee0030840001ed00000500000000000f0004600058eb02d4e70ae0ab15454415d8430bc05203313a00672f00051d0000110000000000000000050001740022390154a406489e0ef4aa1265270ba58b03aa570087980007a400001d0000000000000000000000040000dd000f2e00749701bfa00395e1040ac102805f00d1ba00216000022d00000a00000000000000002b0006dd0063bd02941e0891bf0f09da0e30b107172701c5310031890001b2000000000000000000000006000187001f31011b0e050d5d0c37420fdf270af5b103da7b00a0d2000a090000270000000000000000330008b3008bed0408070ee40a1ce01b1ded13105f6a0479a600893000052e000000000000000008000244003554022b370b606520114831ef072aef0d13d05c0497cd00773d0003c800000000000000000e0003a0004da802e2880dd9a423b6cb32c45427b40d1093b003736e004fbd00023d0000000000000000020000b50013bf00f27805cf4f12c1592090df1e83f00f2ecd03d6c100735f00053b00000f0000000000030000fa00198b01285f06bb1814911a219e2b1d58f80d5ba302fcb80049ce0002370000000000000000020000ea001ee001aa640affa2259fc74508a644574923d9d80981fa0128ff000dd100002800000000001c0007710098000537c217023936d05f48813235050614c130040fc20058dc00026500000000000000000b0002a30039d302381d0ad8431c05df276a5d1e46350c6664028b7e003ad00001b20000000000000000030000f400179000fa2105323a0ef2c717d91c14dad5099a8a0229500034d10001870000000000020000ae0011f800cb89047ec40db52f17326615ad9d0adc4402c19d00521a0003a000000a00000000000000000000000800020a002609012be90478ef08ab95089c7e044adf01030b0019530000bd0000000000000000030000de0013e100c33b0386660804b1092d640545140176fc002e520002200000060000000000000000000000650011ea011a4f07bf821a9f502ec78d2aa1b413cb720465cc0067900002c1000000000000000000000052000f0c00f31606d8bb1851392cbd962b9aef166de605de1300b6b500088c00001900000000000b00036600501803292a0fd3112a1a5c3d7ccb31990215b27c04e7210084f100057100000e00000000000e00042c00600c03b24811ee522dbff83f132f2ee3a3123419036dbf0044e800019000000000000000000000000f00039d00432e02103407c4800edc9a0ed85107bd120209eb00402600031a00000a00000000000000001b0005ec00628b02b3b20917a20f8ec10de4d4067ba301898f002c130001fa000006000000000004000132001ae600fbaa045d3409c7b50b657f06ef860226860051110004d50000140000000000000000000000960017f501495707b3fc163fd720944118966a0963a901b172001f6800009d00000000000000000000002300075b0083ca0400450f1c021d51361de98c0ff86f044ba900887c000687000014000000000000000036000a8a00afd304f1de112eb91e851b1c78580df4cc037b3b00680e0004c000000e0000000000130006ca00ac4206f47e2276a058e5b57c2b335ed26626ec0a082f5a00cd4d0007c9000013000000000021000aa800f43108f037285f8a5f87c17b43ef57a62421cc0d06bd9b00a1e60005ed00000e00000000004d0015ae01b25c0de4fc36959d6f287179345746b74315583a03141d002e0b0000bb00000000000000000a00033400546a03bc5b1487a13a8d0859c1aa4aca73217a3607b8a700d69f00091e000019000000000038000cc800fafb087127238fce4dab075a5a1837f5e711df3802b8b5002ae20000b700000000000000000a00035c004d7102cc050c526e1c3d7923235918013a08dae801ae3f00263900015300000300000600023100375b0231cf0a97161a72d62396851a0beb0a30a90207dd00300d0001b80000040000000000000000070002310036d8024f490c3c7821edc232c19a295b92122a5f0423bc0072eb0004f300000e0000000000110004b9006a4403f02511f8462a0ad933e72621e7ba0b6b4701d936001f8100009600000000000000000700018e001d8f00faa30428d0094cc50b2502072216025e3500611300066600001e00000000000000002400088b0098440476a810536f1f3815201a2211aefb05073b00adaa0009590000220000000000020000e7001b7901492b073b1e14ed5020a77a1be2520cdd0c03115f0058960003f800000c0000000000000000030000ea00162b00e89d04cf850dea2816bef11516ed0ae4ac03028400693a0006090000190000020000a400109300ba05041c0f0cac9016183b15e9b50c2666039ad1008683000822000023000000000000000001000071000e1900bcfb04d2dc105fb31dad571ce03d0ed68a03d8ad00754100055000000f0000000000060001aa002636018b1908097815fd821ffd9218859c09925701c3bb0021980000af00000000000000000000001b00047100443701d6d90647460b244e0a7173051180012e9a001cb10000be000000000000000000000006000152001a3300e980040b880960590b8d89078117027621005ef3000578000014000000000002000114002638020e9c0d28652ab01b493c94433938208afc07f04200e37a0009b400001a00000000001100052e00783f049d98163edd3840864c63683758e114a61c03aaf40043940001560000000000000000060001a400288401c07609a49e1bf93b2bd1a324effd10353d036aff004b1e0001c500000000000000000c0002db003e460265bf0bd94d1f124e2c3ade21ffa10d99de029b580033e500011b0000000000000000060001b40025c20166e9069f0c10951a16633f100c0a05d8fb00ff3200114c0000510000000000000000130004e6006121034f4d0e5e8c205844262981175ec207291801033e000e5300003500000000000000000100008400118900f1660630ee14bf652495da223e4c10c9d804213600772e00052100000e00000000000300013d00236601a1540933b21a555f270d171dfba70b966902195300270d0000c600000000000000000300010b001c070140c806ce271270e4199205122a9d066d1e010d6000117600004e000000000001000067000c05009db50402d20d7a7917cf661637830acb64029e5d004a7b00033100000900000000000000001700053500638f034cfc0e0e831f919d25e4481803b207b7a80127fd00117c00004600000000000000001400047c00550b02d36c0c49dd1cf0c8258a321a862909d2bb01c2ae00213a0000ae00000000000100006d000dcb00bf36052ae413442827bec92d35261bb2dc08bbf8014dcc00140c000054000000000001000076000fff00e7da06532416c5192b705b2c14631765d006399000c34c00095500001e0000000000000000010000ad001b7301a3b40b7f4028bebd4c68184cd42d28d3ee0af0d80157a1000fe900002d0000000000100005b0008c210576501a00e33fc5fe53193b3971a9146081036efb003c00000122000000000000000007000213003299020f820a8a131c7d922a6c9e236a911077ac0417c3007e8900062700001400000000000800025d00399202586a0bead31f7cea2c823a21b45e0d49370287780032ba00011d000000000000000037000d4000f84a07bed11e45993dbf424340d726cd7e0b66010191010015c40000500000000000000000150005bf0078cf04444c1358c12fa9b4424f843485311737ee056fcb009c070006eb00001400000000001700067a008c080507ea16b98235fef545524e2fe400112fc802f58c0035330001090000000000010000860012de010e5c0741e61a8ceb36b39740cf9e2bd2ea105d31032cac0049d900029b00000600000100008f00152e013c5908ad321f6a993d51c5414ab12565d20b0cf6018d0b00168300005a00000000000200010c00242b01e7aa0bff3b269c5c4233923d171a1dde9907671400da3c0009db00001e00000000000000000100006e000e6f00cbaf05756313b04026bd1429f94c18b7430798a8011f2300115300004b000000000007000203002e9201daeb0988601a84df296d4c24c1d61250cb04eccd00a81e00097600002800000100006e000e6f00cbaf05756313b04026bd1429f94c18b7430798a8011f2300115300004b00000000000000000100005d000b0d00929b03cd250d96b11afcad1de41d12232005c2fc00df43000d490000320000000000180004cf0054b902a7630af60318a7bb1ec2e5151f4b07b6250162fb001ad900009600000000000000000100004f000887006b4402b5840992a812eb2c14ecdd0cbdad041a1f00a4a2000aae0000320000000000030000d300140f00d9a304a0980d5ef6151e0412785008eeff02550c004e9600047f00001400000100004f000887006b4402b5840992a812eb2c14ecdd0cbdad041a1f00a4a2000aae0000320000000000020000bd00144f00e8ef0522e20f90fc1a55c018f88b0cf4cd037dc10071f80005c80000140000000000000000020000a400109300ba05041c0f0cac9016183b15e9b50c2666039ad100868300082200002300000100005e000afb008b6d0368990b6ef815718516bc7d0d682004331e00a3cc000a3b00002d00000000000000000100005100081300589d01d8f7050712071aed0532c801e83900531400058e0000190000000000000000030000f500170400e44d0426b309a3240b75e906f8d80219640049fb0003f200000e000000000000000001000066000a3a0063d801b99903c44a043776026cd300b17b00174500012f00000400000000000000000900023a002bf80176b20622c20d5ea10f61de093d3b02c8b500633c00056a00001400000000000000000000000700018e001d8f00faa30428d0094cc50b2502072216025e3500611300066600001e00000000000200008b000d16008bee02e5b707f51e0b7f9d08b075035368009922000b070000370000000000000000040000fb0014d600c3d203913d08b41c0b56d807d9b002cb2000792000085000002800000000000000000000000100004a000675003dc601280d02fd38043c970337f9013ea500396d00041700001400000000000100004a000675003dc601280d02fd38043c970337f9013ea500396d00041700001400000000000000000000000f0003cf004830024e8e094bb8133c071475410ade4002b1ee0045530001ff000000000000000000000005000177001c9d00d8d102ef0e0504240459c001e4290063a100087f0000370000000000000000000000ce002373020ed10d57c12962113fd6f531354312621a0313180031bb0000c9000000000000000000000092001aa901a3100b409125413a3e0c02348511161caf0458370058b900020a00000000000000001400061800896c0518c417976538e5294955bf3251cb11c79e0301bf0035c900011800000000000000001e00088400b3bf0643271b397e3d5ad74922622da1a40e493c020e04001d2600006900000000000000000000003a000d2c00da5b05d00b12ab5f1df9a8187b2009ff4c01ec360026f50000e800000000000000000000002e000add00bafe052c8d11583d1d4781196e9d0b40bb026c92003b080002080000040000000000000000520011a601108d06b8e914104d1e1fdc1728a408f3bc01a306001fa10000b400000000000000000000001e00075600822003b13d0ca21b159b2a12c8d608279a01a9e40023a30000df00000000000000000c0003af004e180294a60a2fb814205f146d750a93ec02ae2a004d8e00033b00000800000000000000000000010d002a52022efb0c4d5420b1672ac01f1ba4df088f5d012aee000f0600002e000000000000000000000040000d3900e4f806959d1709952866b02433871067ca03985b00587e00030f000006000000000000000053001068011101078736191c4c299a9522c2530e642702c7ed003810000148000000000000000025000cc90130200b49f832a2fb747dc28ecdd65df326207b2f0596c8006e440003190000050000000000330010a701780f0d45b1388be57b1fce8de69256c6e41b5b320425090042dd00013d00000000000000008700251902c55715390c4c5fc08b38498449d44120250fee8e01c46c0012e800003100000000000000000f0004e3008015058e6a1d77824f792c70156752b00a1f05c10587d300681b00023d00000000000000006300161b01a0f30d426733de9766d6be69780c377cf10e5e3801ac420012a600003200000000000000000f0005230075620419421100cb23a00f272acc16b56106c22800f6c2000e9c00004100000000000b0003f8005f4c037f0c0f457321d56c279df818c0120817e90150600018700000a600000100000000000000000c0003f600626303fc8613f89333a78f46c0e133310812fbae035e3a003f8700016100000000000000001b0007de00b265067cb51c63393e353f45ecf028135f0b42de016bb100112b00003200000000000000000000000f000360003d6a01e4540751e80e8ff30efe3207ce0701eedf00332200019600000000000000000000000c0002cd0034b101ad8306ba550df74a0f30080885a1025bca004b2f00038000000a00000000000c0002cd0034b101ad8306ba550df74a0f30080885a1025bca004b2f00038000000a000000000000000037000d4300e83d06836f163adf269a1c22efaa1053f203c52800642d0003dd00000900000000000300016d002b3c01f32a0a49271b356125c8a81beaba0aced30216ac002ec00001860000030000000000000000030001030019e701178705d65810ce941afc761825c30bb31302e5740054af0003af00000a000000000004000149001f7f01461f0689ce120c2c1ba32c1752fb0a7159024d270037660001960000000000030001030019e701178705d65810ce941afc761825c30bb31302e5740054af0003af00000a00000000000000000000001a00067a006e2b02e1e708eb0f0dbc420ad39a0454f500d72600125500009000000100000000000000002d000a2c009cff03b6790a4d540e0bec099a2c0338f7007ea500079a00001f000000000000000006000210002d100173e405656209d074090bc40436c800f3f600186e0000e600000200000000000000000000000a0002da00366b01936705583f08f65207a72a034e2d00b0be00102d000088000001000000000000000032000a19008c2d02fdc3077e0209331e05a23a01adba0039c10002f800000a0000000000000000040001b6002d2201bb26079a82105a7411eb9c0a096202c7b40059e800046000000e00000000000000000e00045e00597402c26009f4fe11d2c4105fa807b55501cab80030540001f000000500000000000000000000000400012f00174500b17b026cd304377603c44a01b9990063d8000a3a00006600000100000000000400012f00174500b17b026cd304377603c44a01b9990063d8000a3a0000660000010000000000000000000000030001020015e200b51002a5f704df9a048e8202281e007edd000cdd000079000001000000000001000079000cdd007edd02281e048e8204df9a02a5f700b5100015e20001020000030000000000000000000000030000ee0012fe0095c4021bbb03c44a037332019de2005f910009f90000650000010000000000010000650009f9005f91019de203733203c44a021bbb0095c40012fe0000ee0000030000000000000000030000ee0012fe0095c4021bbb03c44a037332019de2005f910009f9000065000001000000000000000000000048000f420103a7074dee190adc2b303a26348511260503bab5005b1500031d0000060000000000000000d20023a901f1ec0b8df72082f32d69db1fce910ae39e01b1bc001a2b00006a00000000000000001600089000de1e08d14929c09f6475ca7fe73056e8e21ee348057056006d3d00031a0000050000000000500017b601e69f0f9a1e3c39f0762ca979aa724197c111ded20244a8001d160000630000000000000000140006220098600642061f1ab84d7373630f9040e8fc151363032301002e950000b6000000000000000042000fd00138130a51e32a01375700e25de4503490080ebb3301e83c0018c50000550000000000000000140006540085e30452a410847a1faa901f8aec10554004401600835400063b000014000000000006000268003ef9027c740b94641b2ab4217e0015eaae0777f301419c0018070000a6000001000000000000000000000031000b1700c05205711f129e301fd9c11bd39f0c4bd902a05c003ee300021b00000400000000000000007000165e01513c082b5617941f21712b17a25d0821dd0144b600139700004f0000000000000000090003510056370387a7114a652a4e2035284e2244a30af959019d9a0017c900005c00000000000000002000093600bfe0065b651926d93173ea3194d8193db706489100b3a900078b0000140000000000000000000000150004b6004ee10226b4071c270bb09509a73e03e7c200b895000d4e00004100000000000000000000000900024e002d120170d10594890ad0a10ab7740564e501539000256400018b00000400000000000900024e002d120170d10594890ad0a10ab7740564e501539000256400018b0000040000000000000000130007a200ca210828ee2732ab5f7c367ad7555430981e21a4055636006bc500031400000500000000009b00290002e6bb14f24a46deef793b896bf85931d1120b721e013335000c54000020000000000000000014000645009b170625521d483345f729561ed1367e931125b3027b460023ee000089000000000000000042000ff3013aca0a352f282eb24f849850f3912a259f0acd83014081000e1e00002800000000000000020300592604aeec1ab65549ee91698cbe4f4c1e1efa1d0602490086c200046c0000090000000000000000410012360170340be4972ed2f45e562b640dcf37a4c70fa4a0020c67001b1700005f000000000000000091002352026b331153413af188661d825c6da52b67cb0a27a001158d000b5800001e0000000000010000bb001f4701e8af0d5b7f2e9f2155fe1855fe182e9f210d5b7f01e8af001f470000bb0000010000030001bb003d93033361134a1d3a24715c39d04e6ae923692a08286c00e1850009a400001c00000000000900040f0076380529f21a8bdd44caab5e0d4044caab1a8bdd0529f200763800040f00000900000000001c0009a400e18508286c23692a4e6ae95c39d03a2471134a1d033361003d930001bb000003000000000000000009000316004f2b0353171151dc2efba54485d735f786167cf904b78f0073f700044000000a0000000000140005f500868e050445172e9f37470145afde2e37550f90ab0276240027db0000af000000000009000316004f2b0353171151dc2efba54485d735f786167cf904b78f0073f700044000000a0000000000000000030001400027e90208c70c94672797d841511738af51195f5b05922a008b060004ed00000a00000000005000115801301e08f6ff20fdd63e6da83dbaf21f8bb507feac00ebfd000a6b00001e000000000000000003000113001f2601811f090c941c1cef2e3394283f72123bc80418fc006aa000041800000a00000000000f000421005a9f03588c0f81d22548382f637c1f9e3f0ab07e01b1d4001b7f000079000000000003000113001f2601811f090c941c1cef2e3394283f72123bc80418fc006aa000041800000a00000000000000000900035c0052e0031c380ddac11f3bd8252678178ac107cc850147fa0018140000a50000010000060002710040d00299720c54ca1d9349257790196011090ad6019d920021a800010900000200000000000000000600021d003462020dfe09dcf1189e7021411a18879f09b3ed01f589002f010001b4000004000003000132002252018b380856fa16f5e12192321a5cef0af23e024b2100389500021800000500000000000000000b0003ad005833035cff0f51cc22bd782859fe17fdae0710e800f3fc000ccb00002d00000000000000000100008500122000fdb4066e3a14b38a2245a01d86db0d0f0d02d4a30045d90002750000050000000000020000fb001dfb0166af07e148169c152245a01b9e500b9bff026ba80039fe0001ff00000400000000002500083b0095d80494a911352420b90d20303110485c04147a00773a00053a00000f000000000000000001000070000e2900be4104b4200eebd0188ad4152afd0973b70217a80035c000020c0000050000000000020000d2001734010ad405bc3e104347188ad413d386086b9901cb15002cb50001aa0000040000000000050001be002bea01c20f0872201451e219301c1014ea05201800c180000b4300002d000000000001000070000e2900be4104b4200eebd0188ad4152afd0973b70217a80035c000020c00000500000000000000000000000600019a001f430101f304096108459108cc1404cc5d01494e0027aa0001ca00000500000000000400012a00187d00d7fd0399d307df8d08fbaa054ddb018f910036010002d700000a000000000000000028000a7d00c9b3062c1f16d8592ae04329f2101548a70563db00a02700072b000015000000000000000006000268003ef9027c740b94641b2ab4217e0015eaae0777f301419c0018070000a60000010000010000a600180701419c0777f315eaae217e001b2ab40b9464027c74003ef90002680000060000000000000000020000de001b4201558e07d9421796bf259b471fff860e3bf6032466004f960002e200000600000000001e00072400883c04538d11110322a21d24dc6514606d059e0500b56a0008d000001c00000000000000000100006a000cdc00a59d04001f0cc245159bbf137c2b092bc00225dd003a6f00025a00000600000000000a0002ba003ad90210e908ddcd1360731616d20d0f1303db8500863c00071900001900000000000100006a000cdc00a59d04001f0cc245159bbf137c2b092bc00225dd003a6f00025a00000600000000000000000b0003f8005f4c037f0c0f457321d56c279df818c0120817e90150600018700000a600000100000200010b00224401a9fe096daa1acac3281124200ac90d8a1b02e4d60049360002cd0000070000000000070002cd00493602e4d60d8a1b200ac92811241acac3096daa01a9fe00224400010b00000200000000000000000600023100375b0231cf0a97161a72d62396851a0beb0a30a90207dd00300d0001b80000040000010000830011f900f68c06209e13d225222ac81fe04c0fe74f0410e1007cfa0005ef00001300000000000200010600214501979908dbbe18a8332409b11c169c0b866a02617b0039e100021d0000050000000000000000020000ae0011f800cb89047ec40db52f17326615ad9d0adc4402c19d00521a0003a000000a000001000068000c60009cf103cb4e0c7797168bb01680650c1dfe0359ea006f630005b9000014000000000000000001000069000b280076d6024f5d05e00507fbc005e005024f5d0076d6000b28000069000001000001000069000b280076d6024f5d05e00507fbc005e005024f5d0076d6000b280000690000010000000000000000000000030000b9000d170065a50188a9032c4503a365024f1f00c72200207e00022800000a000000000001000049000651003baf01191b02c64103d2fb02d09d010d65002ed500033500000f00000000000000000000003f0009df008f6d03b8570c4af51524481325f808e8c101fbe9002ebe00014100000000000000000000001f00057d005acc02b0a30a2a3313f70214a4750b010302d40e004d8a000270000000000000000004000138001f060156c8074acf14e1ad2054021b07cd0bd61b0286e6003a1f00018b0000000000000000070002240034d50243500c691723aef836a6ec2c5875127f2303b3a9004ec80001ea0000000000000000000000240006590067ba02fc4b0ae0e2149108147d660a8ff202a2e200467a00022c0000000000000000140006bd00aa4806ff8e239ddc5e3f3d857986650eeb27b284078ab9009965000397000000000000000022000a9b00f65e0941d52aedda675d508524e85b9cc020a0a80598020065e100021d000000000000000007000219003825029a010f36bc2e89314c870d43b2871f504f070d9300aabe0004c500000000000000001a00061100816204dbae17346e3a35ed4e96ab38eb5a1562f203dd2f0049d70001990000000000000000070002280034280216da0a782f1b69942662c71c8f650ae93101fdbb0026730000d90000000000020000de001b4201558e07d9421796bf259b471fff860e3bf6032466004f960002e200000600000000000000001600062e0081b004956f145b632e6fc53713a12193510a16c6015d3300119300003500000000000000000300015600289401f8d40bb643234704373cb82d0c4512acaa03b075004d410001d9000000000000000003000120001ffe01803b08884118389e234cd11a867b0a087401ca5b00218f0000b700000000000100007b000f8800d3a4057d5612a8dc212d2c1f009f0efaef0392690061bb0003db00000900000000000000001a00067500842a0492ca13f3e72d5d3f36a7cb2277960ae1350190270015920000460000000000000000030000ff001d8e017d45095cc01e860934ee7630ba9a1721e00547ed00803600038d0000000000000000170005ac00734d03fc39119b1a29845a35a15b25daaf0e2c5102a1210035b700014e0000000000000000090002d000481e03195610a8c22e330d4339bd3303051392a9038bbd0043640001740000000000010000800011ee0106f607453f1b260e37a6e23f18b426f0ba0c91d501f79f0021020000a400000000000100008900145201364308b69a1fdcf63d3fda3e3f8b20dbb20897ab01032e000b5f00001e0000000000000000030000cf0013f400e11b051f461056431d0d971c991e0f207b0406a60077ea00045600000000000100005d000b0d00929b03cd250d96b11afcad1de41d12232005c2fc00df43000d490000320000000000000000000000060001be00214400f3c80328f205207a042d3201af6700512f0006350000230000000000000000030001020015e200b51002a5f704df9a048e8202281e007edd000cdd0000790000010000000000000000000000710013fe0131be080c361a569d2bdec4259eab102cfc033af90041440001640000000000000000000000210007b400934e04c8791341c1278e412a47961743fe0648e100c09600084f000014000000000000000051000f9c00fd1d0704821835db2ab17e271d2812453e04131e00601000029300000000000000000600039f007f45066de32579f76cf915a5fb76864a4638c8ed0becfe011f070009d000001300000000001800095900f8a90a38223255807e3829a74bde75b1032abd4807786f008afa0002f3000000000000000026000d370144bf0c7a6939a57e87563ca6f7406c3ed823ab6c0585b800577600017900000000000000000700029b004de503d04c16c6aa4550876f06895df94728ec61088cdc00bd570004c40000000000000000210008b000c247076ad42353bd56c8fe70b7e74d10e51abac10454a200471c00013a00000000000000000200010b0023c501cd4e0a7dbe1e4fab2d7d0a23e6280ea69e02f07e00430700022a0000040000000000070002a000456202d9800e03ac22ecc42da50c1f57910afb2d01d4810020240000a400000000000200010b0023c501cd4e0a7dbe1e4fab2d7d0a23e6280ea69e02f07e00430700022a00000400000000000000000000000f0003db004b3102707d09c25913d60014e8490b5558030605005c1f00040000000a00000000000000002800083e0085e303a72e0c5ac515565613280f08cc6601f192002de7000140000000000000000003000116001df8015aa4078a7515957620c13e1a84bf0b335d024ff30033ba00015900000000000000000b00032d0046370294ad0bbc691b450b211e3114efb806a43100f836000dee000032000000000000000000000007000189001bc300da450342cc06672b06991403896300ef68001b510000f50000000000000000000000030000c1000fd300908102847d05c61006f228045c03015ff10033120002d700000a0000000000030000c1000fd300908102847d05c61006f228045c03015ff10033120002d700000a00000000000000001000063000a733071a1824850f602a1c8641d16395c02618a306fe940087f00002fc00000000000000000300021c00510e04618d1b09a252c1708436ac6feb623168180aceaf010e2800098e00001300000000002d000fc4016f600d187c3775b0763f498336784b9be315ca1602e15000256900007a0000000000000000080002b00049400348b312289933c4f34e77af3f69c01a99120566530075360002eb0000000000000000160006650093ee05a8cc1a91e73f9b544fafa53403df1103de028d5300257e0000890000000000000000960022f80261b71133733b8389699d2262840b2fdfda0b9949014655000d740000220000000000000000050002a60057a10446fd187af146c32a6c3e4458b40226442108403800cd1d00074d00000f00000000001800076e00af7006c984208c06513eb96cf6104e8f351d8a5b0563f700695100025b000000000000000030000e2b0133360a9e482c91ab5f823e6b8ad13f4ace12b48b028a400021df00007100000000000000001c00092200d4cf07e23023a20b52fdfa672dfc44d829181eca0433de0053fb0002660000040000010000990018ea0194000bd0ff2cdd1a5ab5ec6377c33ab38d11ff0202a8fb0029dd0000c100000000000200013d00301302b95e11debe3a87d56488545bfb172c43be0ab84a013188000d120000240000000000050002c6005c90047d0a193ab946e1b76864d351b6c7217ae706d82500a24b0005a200000c0000000000000000020000f700210001c1c50b47ac252e254197b83ea9fe1ff1b4084c0c00ffd3000bdd00002300000000000800028c00412302d1010f5aa92c02c44447f0397288198b3c05a0310088ce0004000000000000020000f700210001c1c50b47ac252e254197b83ea9fe1ff1b4084c0c00ffd3000bdd00002300000000000000000300010e001f51018e22099d5d1ed30e34bd0230489f170cb2055ab60085780003ce00000000000000000100007300104100f50c06de9b194af5317ebf33df561c9b3607e52300fbdb000b8600001e00000000001e000700008b2404ba041448f12d7408363cfd222c410aeba2019eda0017eb00005a0000000000000000030000e700184f01241506d52b15882624917d21851710336603e0e5006697000343000000000000000001000063000cc700b5b604ea1711bbd8225ea523f9a414021405a5f800bca300097200001e0000000000060001a10026990198d3087f63180b6a251c7a1f48060e09f403248f004e1d000258000000000001000063000cc700b5b604ea1711bbd8225ea523f9a414021405a5f800bca300097200001e0000000000000000090002d00041bd0284170bfa461db4862769a21bd9df0a20c701c25c0020310000aa00000000000000000300012700222d019c7f091cb91a18c02752f71f70780d14d802b03f003f060002190000040000020000d7001aa801553707f913182b8326acc12104d80ecc510351aa0056b70003570000080000000000000000060001c50029b001a9b1086f4c16bded218fe21b23d00bb3210283c4003bea0001b60000000000000000020000bb0015ca010f9806551d13935b20a5761dbcec0e968703ae86006f6a00051d00000f00000100006b000e4500c85005317711a61e1fff401f514c104e00044ff100871b00065b000013000000000000000002000131002a00023e750e53f22e1d2b4d6b18446b801f56150715ec00b7090006b700000e0000000000170006df0098af05b06e1a90f83fbe394fda8633dc7e10d8c90285e90025a100009100000000000000000100008c0013d3011cf3075e57180f4828273922a3600f3878033f32004dde00029e0000050000000000090002c50042cb02b6960d6efb210ff0294c3c1a1ef90818ac0122e0000fa400003700000000000100008300116300f35f06615b15bb3b269b45241bb01192f404466c007a3000054600000f0000000000000000020001510032a402e3c5135d1c40eaa67174f7689c7b321bde0bdd6a01409c000c3e00001a000000000004000240004d2d03fdd61863524a893b761af5618f9928f7e6082ba800ab3300040900000000000000001400075000ba2e0786b224f5115c229a778d28505dfc1aff41042be9003ff30000fc00000000000000000100006b000d7000bcd805129a122ae822e1a42417a013becd05691900aad40007b80000140000000000020000b50014690105c006735a152a4024f74022616d10905803d8ce005f050002ae00000000000000000900024d0033f2020cfe0a4d471b34e6268d761d1cc10b3f670207a40024a10000aa000000000000000040000ee401183108dd77230f114772ce4c41042a199e0b7f550169cb00109100002e0000000000000000020001080024a80202e90d26492b7ea04bbee0462d7422039e08322b00e28b0008ec0000140000000000040001c30037e102c68710870a31d3e14ec1aa418c431bfb7805b7ec007bb700030a000000000000000018000670008da005457b18c5643cd2324f748f36ac581305e90311200031380000cb00000000000000000900033d0059e904003515970b3b403d555f7f40ec181989f704ef21006c3500035c00000600000000001200058d0087e6056b811a74b941de6b55da923a7f001439bc034f800038df00011b0000000000010000890014ab0146be09976a24f2054b524051b9892e6cb50d38e801bb6200167d00004b00000000000200011500278f02362a0e9f61306015530cea4aa9792299af07e44e00ce670007d30000120000000000000000090002400032e3020cf50ab4fa1db6d82c78722380240e8a4302ce5b0036f900011c00000000000000000100006b000e0100c9b80587c314373f27b3cf2a2e4517e23806e39b00ebde000c280000280000000000020000b70015580116c806ff75177b402a29692883831455d80501970086f800045b00000000000100006b000e0100c9b80587c314373f27b3cf2a2e4517e23806e39b00ebde000c2800002800000000000000001c000612006cc3036ec40de8481d429d20405012642c0533cd00aac1000843000019000000000000000001000074000efc00cd210544ea11bcb01f766b1da4ab0e9ca70397cb00661400042e00000a0000000000020000c200164e0115eb068d60143f4520cb481be54b0c28dd028aee00389000017000000000000000000500018b00272b01ac7c08e62d18182a21d1b818823208ddc10179f400186b00006800000000000000000300015c002acc0218cb0c2f6f23469734be8429234310775a03383b004731000239000004000000000006000248003f8202d0060ee5512755323563cc2564a70d2bd9022ea60025bf0000bc00000000000000000f0004ac006ecf044161139c392cee2a348aa31f4f9f0931af013a3500101c00003600000000000100008900134a011f6307ec261be87932797f2f5a1716c39a055f6f0091850005be00000e00000000000000000100009200132500ea5904fb080d51891264bc0d518904fb0800ea590013250000920000010000000000020000f4001c300136ec0603260ea9001264bc0bfa1203f2ea009dc6000a1a0000300000000000000000050001f000305401cab807b555105fa811d2c409f4fe02c26000597400045e00000e00000000000000000e0004600059e802c7b40a096211eb9c105a74079a8201bb26002d220001b600000400000000000000000300012f00262802023a0cd8ce297cfb4589963cc8ea1b363405f04200925500051400000a00000000000600020400394502b7b70fe0372ef3ca47b29f386a10163f1c041c4b004ef70001b20000000000020000df001e0901abe20b3f8626429743d31a3f199c1e54d20733e000c56f0007f20000140000000000000000020000bd00170c01365607f21e1af1f130a9462f34c018502e0662fb00c8ab00099e00001e00000000000400014100229401a4b509dd321ebe3f32dc1e2cc033148180049de800729f00036f000000000001000063000cc800ba4405496b147b182b62a73254711f762a0a2fb301933b00193600006d00000000000100006d000eed00dffe0658d617b78d2ef2ca3185721b6ecc07a69900fbc5000c7c000028000000000000000002000110002823025841104cbf392910694a3966efe534790a0d3c88017ca3000f7100002300000000002c000bfd0100b70920c4285eb15c50716f9ebe46cd7716a15c0357270030f50000b900000000000000000600025a004722037a7e1496203db05360a7264f9f0d21cd950704d200a48300056800000a0000010000a5001b0301b2390c82712e37b1592f2e5b0179307c9d0ceeca01958000133400003c0000000000000000020000de001d60019fd80b050c268ee548372e490e7c273f940aa46b014ffe000f5400002800000000001c0006900085fd04c89f162ca237718c4cb8fc3aae0418196b04f3e00070680003030000000000000000200007b1009f3705af7119d0ef3d9ad14eca6b358bd61290430300f20030b00000cd00000000000000000c0003170044c702a2b10cd23320ba162cbeb32090ec0c275d0222980026100000b4000000000000000001000069000dbf00c64d0572ee13feef2781c42a4bf21824820701d700f05e000c5400002800000000000a00029a003a4b02400a0b25111d8b742b322f22ec490f3aa5035ae6005332000289000000000001000069000dbf00c64d0572ee13feef2781c42a4bf21824820701d700f05e000c5400002800000000000000000b0003c90067f004b5421a1b8749f7f56e74cb5759be23d617073cbf00a62b00056600000a0000020000e4001e8001b2cd0bdb6c2c29875b3b8c693a08428bff161aac038faf003d350001330000000000070002af004fcb03dc1a16bf8c4476be6cd42f5c037228a66d08f1ab00e43b00088f00001400000000000000000600021a003c4502e333112ba6350bd158210e4f7427264a8c096d930114af000c4700002300000100007100102f00fb08077a351e75754521c35892b03f66e11880e404c50f00681b0002c700000000000100007d00130101319c09290e2451754d5b59598386378f7711c10102ae890029540000aa000000000002000100002420020a0b0dcfab2f8a9a568072541ddb2b1ae20b227f0152bf000f7000002d00000000000000000200009900108600cea60527dc11e7bb22afd525833d162f8706d3f400fd60000e3900003200000100005d000b70009e380448a90ff93f2116a82649af1858d30825e60150590015fb0000640000000000000000020000a0000fac00aa1403a0190ab10b116b410f7c770738f301a43700286b00012d00000000000000000100005a000a14007b7c02eca309737310c48b104f3f087aad023c840045b400034600000a00000100005a000a14007b7c02eca309737310c48b104f3f087aad023c840045b400034600000a00000000000000000000000c00036b00409101d78f06237f0a18b608726a03925500bae40010be00008a0000010000000000060001f9002a73015f01052a43099f96092c6a04770901115e001d68000130000003000000000000000000000018000617006fe7034a890bb756150053135d3f0916c902132f0035780001f100000400000000000c000366004790026b4709d35513ec5c14aba80aeaac02d2f40053f70003a900000a0000000000000000000000080001fa0026d601456e051b830a68d00b0c6b061ce601b5fd0039500002f300000a00000000000400011a0018b600ec3d04367f09b3470b8ade0715ba022b54004e2300043f00000f000000000000000000000006000171001c3900f0b303f3c9089a4209d0c405cb7f01b2e0003a210002fc00000a0000000000000000090002040024f2012784048b5c0932eb099eee0513e50145f5002214000112000000000000000006000171001c3900f0b303f3c9089a4209d0c405cb7f01b2e0003a210002fc00000a00000000000000000000002e0009b8009e49043cb60dc5571665d912881007a62d017929001d300000a1000000000000000024000eb30180900f1d4d45f390a278dec4b3907c7abc27ea2a06025e005cd800018a00000000000000001200064b00a2fe06ccc822722c588d61770f1753d19f1df9dc050d640057de0001a800000000000000001b0008e300d6140853c7275f625e6d91764f804d796c19b02203fdd9003f66000113000000000000000075001fa002631a12a2e5448a9f7faa3f7bb1733dda790f466701b1420011b800002b00000000000000001f000af5010ccc0a40102eea3b6d22d7859072560f1b1c434a04615c0046000001350000000000010000d90026b30272b211833e3de39072601a70f90f3b3ccd0fe36202033c001a4a00005f00000000000300022900532b0472201adfa04fe82a7b286e64038e2a320908d03f00d36800074e00000f00000000000000000900033e0057a103d6d414a41139046d5353bc406c7319915004d8340060810002260000000000010000ad001b7301a3b40b7f4028bebd4c68184cd42d28d3ee0af0d80157a1000fe900002d00000000000000000b0003d400610d04042e148ca1367c704d9ddd3c14b918e94b0545090083490004c400000a00000000000d00049f00751904c89817d6fe3c60ba4fefd33768ee138b5d03434c00389a00011300000000000000001600073700a82f064f971cc4344240ea4f303c3110bb0f41a30233c100202200007e000000000000000005000217003bc102af070e7bf52761b037b3942928500f790302c1ac0033190001090000000000000000040001b900321602493c0c9f5823a70b35b25d2bc852131cd60444d200710400046700000a00000000002b000a1d00beab061620183e2e3186e334e4711d54210821f301095a000d1100002a00000000000000000400017000263f01a8a108e6d018ce00253b221e7fb00d7e570317a10055bc0003a400000a0000000000050001be002d9101f16b0a2f461b5095268fff1cc0500b0a8d020ac40028380000e600000000000100008400118900f1660630ee14bf652495da223e4c10c9d804213600772e00052100000e00000000000000002c000d110125330accb431d4927989ada2707c77acc52f862a099ca700e32b0007bb00000f00000000008800245f02c10b15bc55515c309b68aa9bed0151d2c0159d8802a3930020090000640000000000010000b6001e2f01e0c10dccc83416e96ac9167993e44c929819e7c9046db300579e00027a00000400000300021c0050dd0456631a7ae15014e27e9b3c6a9ca52f50f00a9b97011986000b5400001e0000000000000000210008e900c53b076e9123bf255bba308193d06550292af97309610b00f28500092f000014000000000026000ac400f33c091ba62a7c9f6713e6858da95c1dcc20b1c10586140060f60001d900000000000000004e0014cc01a8de0e1969394add7708d881c71149e3451528b102ccec0024e400007d00000000000000001f00088200b8df069b0e1cf4d340c9bd4beba62e6e350e4df4020bf0001d7000006f00000000000000000b0003640054350379e8120613314e4949b7a73ccc201b3ac10650a100b02400077300001400000000000d00041f00676e043d861566d437a38a4cba71382aef15329b03d662004950000191000000000002000114002638020e9c0d28652ab01b493c94433938208afc07f04200e37a0009b400001a000000000002000125002b15027ad21138963e284b7ab97a873aa752bd2f1b481c048f9e0058a100027a00000400000200014a003429031637153afd4959348611ab841a7a4589cd12cdf2026827001fbd0000730000000000170008eb00e831094e3f2cba116ddbb68fb51a651f68259b2c0708870099ab0004f500000a000000000001000090001692016b730ae34d2bb1af609da77874fa54adca20cc4206a47700a32f00062400000f0000010000a3001b5a01c3420d65d433c2c46b1936792cc64a88fd18127c03c836003f63000132000000000002000135002f2c02bde412b0b8404f717556ae737c023cad321056ab021215001aab00005b0000000000050002ec00645304f8c51c8db65243a97d127765fea82c0c0709a11900f8b40009a500001800000000000000000800027a003f1502baf30f13fd2c3afc46f14c3eaafd1e0d26077b8d00e15d000a5800001e00000100008d0015360145020923aa21b908426abe46952727f0fe0b8c910191700015a600005000000000000000000400016d00230c015bf4067db8104bc7166e6f1117440712e60183560026f00001890000040000010000820010fc00d92e04f7c10ea33816bf8712ec9408513701d8ee0030840001ed00000500000000000000002500085e009d21051e17153d7b2e2f1a35a5262119810a7a720192f300187900006900000000000000000d0003770047d20285480b254419a9221f7a9714870e06e5c1011bfc0012c000005a000000000001000071000e1900bcfb04d2dc105fb31dad571ce03d0ed68a03d8ad00754100055000000f00000000000000000400015000219d0174ff07e95616466d2198101b83900c283402cc79004f1500037d00000a000001000070000df300bc9104e38610f1981f83931faee81101f704b0ca009cf000083f00001e000000000000000000000002000084000ab900621101b84603fe4304ec31033a990118a7002dea00031900000f000000000002000084000ab900621101b84603fe4304ec31033a990118a7002dea00031900000f000000000000000001000072000f1200cdaa052f8e113c111ebd9e1dbd2c0f547e040048007a2800056c00000e0000000000180005bf006cd20370e90daa5d1c732b1fd7421306ca05d50e00d755000c4800002f00000000000000000e00048c006ca104405a14c19f34fba548d7043602281511a90415b3005a770002d500000500000500020a003aa402affa0f25a02c7af646b2843d5a401c949606d25b00c31300088e0000190000000000000000050001da00334d0250c00cfd4b2630d83cfe1035495f18fc8705fb1500a99f00072e00001300000100009a0016e0014dbe08d61f1eaee2394ed53a84c8204f3709417c01436d0011c00000430000000000020000f400203301ae960a94c42240963b9948386ab21c9ceb076cb600e640000ae400002200000000000000000500018900273601b80809aaa21d24473094bc2cfaf016aaab05e99500b9450008c600001a000001000074000fc500e40106363a16a5922ceffe3120e91d374609102301587a0014a00000550000000000020000ce0019180144d907f4df1a37462f3a712f06d31984fa073b5d00fb4d000dc400003400000000000000000400015d0022290165e0071fe11303be1b7dbe15aa8409228601f6b200323c0001f4000005000001000077000f0f00c3b604b75a0f137c1a18f618cbd70cc2ea036853006edd0005aa00001400000000000400015d0022290165e0071fe11303be1b7dbe15aa8409228601f6b200323c0001f4000005000000000000000001000055000915006ce40291eb0871650fa549107e8409befb031897007c9c00083e00002800000000000200009b000ead009b7c03456109aefd104bff0fabbc087d4102804a005f5300062500001e000001000055000915006ce40291eb0871650fa549107e8409befb031897007c9c00083e000028000000000000000003000138002080015e7306f0a7118b05169c3a0ec9c804bb7000ae6100097e0000210000000000000000010000920012c200ec68055bbf0f67c4169c9e10f93006537f0115ca0012a10000540000000000000000020000da0017e7010f9b05bada0fa6a31627f6103c7e05f76a01044800117000004f0000000000000000090002d400422402860b0ba9ce1afd75200c86137cd805df0f00cf79000b2300002800000000000000000f000462005e72034ce00de3131d17f71f168e10e2ed048012008ab600065d00001300000000000000000100008800102d00b0be034e2d07a72a08f65205583f01936700366b0002da00000a00000000000000000600024b003c3a028a290cfc022174812c98551eb1a50a89c701a99c001a0e00006a0000000000000000040001a5002e7c02181e0b671a1f51402c98b920e10d0c21d602110500233100009d00000000000000000c0003be0058d40367da0fc45d249e182bbfe21ad03208262b01228b000fbc00003900000000000000001200054c007522042eaf11fda226b89a2ac9ea18364706c72e00ddc8000af60000240000000000000000020000ba0013fa00e8930514f00e960f160faa118ef9071b8201589b0019c200008200000000000000000100005000084b00631b024a40070ae00b75f509d7560452a200e5d600132400006e000000000000000006000152001a3300e980040b880960590b8d89078117027621005ef300057800001400000000000000000b000348004e67030a150e46c521c08129260219c60208038601248000103700003c00000000000000002d000a0a00b8ef05a40414f6de2732cb25a4bb126b6d0468c90078ec0004d600000c0000000000000000060001cb002bf301c994090295176255200a051725d8088de3017fd1001b2700008600000000000000001000042c0057c1030eac0d094b1c1d511f5ac011fc12051c1700a8ea00084e00001a00000000000000000300013e002077013ef80581610bf3fa0d4322078b730221a10046b500039000000c00000000000000000c0003900046b50221a1078b730d43220bf3fa058161013ef800207700013e0000030000000000000000060002230036480229da0a4783185fc61db14b128ffd05c2ba00d1f1000ba000002b0000000000000000140005a400742b03c8c90ea57f1c1c3a1b827a0dae960354c0005d3d0003d600000a0000000000000000020000b100129900d0b10455bf0b9d4610276d0bb8650453c800c213000dcc000045000000000000000008000216002b2f0181020674070e00fd0fb2c0090eef0299980057a000047700000f0000000000000000010000570009f7007d5202f22a08e6aa0dc26a0adb86043f8300c460000e050000450000000000000000070001d80026fa0158e205ac460c0bee0d2c38075e210207fe00411f00032300000a00000000000000000000000c00029f00339301c9dc07dc1c11ed0b159db00da377044c55009caf00083b0000190000000000030001000019b601196705c9e30f92db15fc1f103e97061015010d6100126100005500000000000000000000006d0014fa01597309b8d521e9723c0bdb36cb51196bf605b74100903000051400000a000000000030000af700d0c006baea1aed86371edc3af2fe20baab0917070129dc000ee100003200000000000000000000002d00095d00a9790550ff14f9712abd6f2de12f19bd2d073d1d00ee2c000b9600002300000000000f000419005aed03669c0fd1a025dbe42fca7a1fc0cb0abeb801b68a001c0700007d0000000000000000180005b80074ca04171111e3d92836142f6c0b1d25ab08faf80145d80011e1000041000000000000000000000023000659006c680352b90d1dfa1b54051ea50e125b9205a2d900cece000b7500002800000000000500015e00211e0166910784691518461fa3e41949190a6c4d020c0100298e0000e600000000000000000a00026000330601ecf60945b1176dbf1fbb7816f2da088fcc01851e001be200008c0000000000000000130003ff004ce3029d6b0b57ea19c7ef1f5d091457ba06cc0c01146c0011bc00005000000000000000000000001d0005cf0064a602fed70b1b81150d8e14c3f00a906602aa06004e5200037400000a000000000004000137001df4013dce065ad2109cb816ae2a101a3c05c01000f51a00104200004b00000000000000001d0005cf0064a602fed70b1b81150d8e14c3f00a906602aa06004e5200037400000a0000000000000000000000040000e30011c500a09802d49d06be8508b544061c36024630006b5f0008710000320000000000040000e30011c500a09802d49d06be8508b544061c36024630006b5f00087100003200000000000000000000000400013700189700c16102b9ad04e210047bd402198a007b11000c850000770000010000000000030000f700149100a9f102844c04bffc049de8024eeb00928100108b0000b70000020000000000000000030000d700111c008f3a023a540482f604c4e5029f0e00b9190017a300012f0000040000000000000000000000030000d700111c008f3a023a540482f604c4e5029f0e00b9190017a300012f000004000000000002000097000d160077ca0204f30460e204e6f902d46f00d089001ba900016f0000050000000000000000060001ce0027f801792606d5c9107e981507990e000704ac8c00b857000b1900002d0000000000000000030000df00145900cf88041d160b01100fd79d0c308d04d4da00e8d20011a400005d00000000000000000a0002a400341201bb47074ad70fefc8123aae0ab9560318c10066800004f400000f0000000000000000060001bb00251e0156190618c90e8c23126eaa0c441104200400a5c3000a5b00002d0000000000000000030000d10011f100af7d03661409096c0d25ff0a69ab04585800e2fe001358000078000000000000000006000179001cc900fb0304565b0a3f9e0d2d89092ecf035df9009afe000bbd000042000000000000000000000001000041000447001bb700511800732c005118001bb7000447000041000001000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nw18 : advance nt18 v17 = v18 := by
  apply checkpointCorrect nt18 v17 _ _ _ _ _ 24 30 ng18 (by decide)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
theorem ne18 : entry ar18 = v18 := (nextEntry nt18 _ _ _ ne17 ng18 nr18).trans nw18
def nt19 : Slice := (.branch 636 (.branch 313 (.branch 146 (.branch 58 (.leaf 26 b1900) (.leaf 32 b1901)) (.branch 88 (.leaf 31 b1902) (.branch 57 (.leaf 31 b1903) (.leaf 26 b1904)))) (.branch 167 (.branch 61 (.leaf 29 b1905) (.leaf 32 b1906)) (.branch 106 (.leaf 33 b1907) (.branch 73 (.leaf 37 b1908) (.leaf 36 b1909))))) (.branch 323 (.branch 158 (.branch 61 (.leaf 26 b1910) (.leaf 35 b1911)) (.branch 97 (.leaf 36 b1912) (.branch 61 (.leaf 35 b1913) (.leaf 26 b1914)))) (.branch 165 (.branch 98 (.leaf 29 b1915) (.branch 69 (.leaf 33 b1916) (.leaf 36 b1917))) (.branch 67 (.leaf 33 b1918) (.branch 34 (.leaf 32 b1919) (.leaf 2 b1920))))))
def ng19 : nt19.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr19 : nt19.rows = rowGraph layer19 := nt19.actual
def ar19 := levelValue (rowGraph layer19) ar18
def v19 := advance nt19 v18
theorem ne19 : entry ar19 = v19 := nextEntry nt19 _ _ _ ne18 ng19 nr19
def nt20 : Slice := (.branch 545 (.branch 263 (.branch 109 (.branch 53 (.leaf 23 b2000) (.leaf 30 b2001)) (.branch 56 (.leaf 29 b2002) (.leaf 27 b2003))) (.branch 154 (.branch 60 (.leaf 34 b2004) (.leaf 26 b2005)) (.branch 94 (.leaf 27 b2006) (.branch 67 (.leaf 35 b2007) (.leaf 32 b2008))))) (.branch 282 (.branch 157 (.branch 61 (.leaf 37 b2009) (.leaf 24 b2010)) (.branch 96 (.leaf 34 b2011) (.branch 62 (.leaf 35 b2012) (.leaf 27 b2013)))) (.branch 125 (.branch 59 (.leaf 26 b2014) (.leaf 33 b2015)) (.branch 66 (.leaf 30 b2016) (.branch 36 (.leaf 32 b2017) (.leaf 4 b2018))))))
def ng20 : nt20.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr20 : nt20.rows = rowGraph layer20 := nt20.actual
def ar20 := levelValue (rowGraph layer20) ar19
def v20 := advance nt20 v19
theorem ne20 : entry ar20 = v20 := nextEntry nt20 _ _ _ ne19 ng20 nr20
def nt21 : Slice := (.branch 452 (.branch 230 (.branch 112 (.branch 50 (.leaf 25 b2100) (.leaf 25 b2101)) (.branch 62 (.leaf 35 b2102) (.leaf 27 b2103))) (.branch 118 (.branch 60 (.leaf 33 b2104) (.leaf 27 b2105)) (.branch 58 (.leaf 25 b2106) (.leaf 33 b2107)))) (.branch 222 (.branch 126 (.branch 60 (.leaf 30 b2108) (.leaf 30 b2109)) (.branch 66 (.leaf 33 b2110) (.leaf 33 b2111))) (.branch 96 (.branch 54 (.leaf 25 b2112) (.leaf 29 b2113)) (.branch 42 (.leaf 31 b2114) (.leaf 11 b2115)))))
def ng21 : nt21.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr21 : nt21.rows = rowGraph layer21 := nt21.actual
def ar21 := levelValue (rowGraph layer21) ar20
def v21 := point 452 17 30 9 0xd08020a0502a8341a0502813f9fcfa7a1e9e16cb73b9d4e67260304e26f361309a6b341b0da6666334ca62a4524c1e0f0774bc7c3e971bcdf2e40a065b2c963d2572a5d4a650f993be24d258449249239148640208f9763d1d8e88c471c50c6e35198cc6231178b0a855158a0e07113349a625115329a20f27943c630e86c32190b562b21509844220f0622c18ef0582c120903812bd5f0180401febe5f3f9fafc7e3edf4f97cbe1eef67b3d5eaf479b75e6f278bc5e0ef773b5daec75ba9d2e77439dcce616b95c8e31db8dc46c71385c0a86fb79badc6db69b2d82135dac746ab5106d369345a0cf671219a7a6632d94c9642cd8ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56ab156aa54a9d50a7532954aa451a8942a04fa753c9d4e26d34994c25d2c954a24d24914823d1c8d4622d14894421d0c854220d048240a00fe7d3f1f4f87b3d9e8f2783b9d8ea74399c8e270379b8da6a361acd4693419cce6632990c66230980be5e2e970b65a2d164b2592c160b0572b958aa5429948a451281409e4e26930964a249208e46229108642209007e3e1e8e8783b1d0e470371b8d46c351a0c86632188c05e2e168b0562a148a04e26128904622108803e1e0e874381b0d86c34190c86030170b054281309044200f07034180c0582c120a0482010070381c0c06028100603010000200 0x28000032600013ee40037c5d004fe84403f217601c8ae2c077c0e70121ce18018aa820011fde800066e000000f34000000a0000000000000000000000c000013c0000ae90002c1df005e4218073739d054a4e4025c96b20a4322681ab813f02864b9802183d4000dcd00000253d000001a400000000000000000000000000004400005a8000264dc007306300afc2f009270d2044f949412a85a002e55568040c14c0030af8c001208600002c4c000001e0000000000000000000003400006030003563000cef4501985e201bc7658117074186756d6016b4ff482ee6b920375d8a80237242000b35200001777000000d8000000000000000000001200001ffc0010fb4003ef2c8076c63107b8789c4a029541a1e1b74575d4a40ab85bd80c0711300753b1400235a0000046cc00000270000000000000000000002800003e4000206d0007a47800eeec2c103ed320a3cb3a43cf92e70d78d38c1bff7a50214d4a001588c60006e7340000ebf0000008c000000000000000000000e000014e8000a638002558840459fba04850c3c2b7caab0f6ccc6833da8060664c0a40736dee0046df9800159fb00002c18000001900000000000000300000684000427e0011d7a8025ce6e02b392c41c1846a0aadcb0026566b60509a8c40609302003e81400013d8e0000293c000001700000000000000000000000000001400001dd0000ebc300357cf8065c5ef06ccec1843c7e6618f2c6a4567eeb10acc842c0bdfcc0006988d4001910700001b6c00000000000000000000000000002400003c20002135000860d7011aa85414e90390e72dbb05ee9a2a1730b36c353fc66045a349003104880010d1f400025820000016800000000000000c000016b0000e114003eb7d0090e1c00bc72d8090a2f4842e585212b37ae0320420d04e021b8043c63b001e2ffc0005dc00000055c000000000000000000000000000020000042900029c8000b6c8d019592a81eee03b15b4dacc8f4e1bd22eed2b44f9869b066d23c0047295f0017e0cc00033bb000001e0000000000000000000001d000030780018b0900594c800a65ae60ac4e7106798bb824fa083c7e2b4ef0fed622012824a500bb39c8003a3e1000076a800000420000000000000000000002800003e0000201c00077fc400e588b40f0d6720901e9143240d420a4beda413c00b9015b8c3400d1a790003fb34000084300000050000000000000000000005f00007064002e033008971b00d3565f0b353ea857669a418ed38b0428ab97065c2f4c054e90100233f0c00061d1000004c400000000000000000000000000005c00008f2000494d40109e5f01e9a0f01ef6c07120a1d2c63537041460aa7427a210b02c8d42c01b7b8d000874ac000115e000000a000000000000000c00001d7000159b4006b525010972841676ceb11a64acc8540c4f26655f506c3d7540b80a7bc0b6e69200646824001b9b6000032d0000001a00000000000000a0000142c000c6780034d80c071ac7808693d0c5c3f4bc259d736093389621569fec01cd17b801541f80007d1020001334c00000d20000000000000000000000c00001760000f3cc00463cf00a592240d86e7a0a42e1dc49f447d13ec8fb433074c104be62f803e8d8b001a27ac0004b02000003e8000000000000000000000000000028000034900018ae00055efc009c271409e573d05ccd11c1fd74a3065c765c0b8cd4700b51adc0057436000115dc00000f500000000000000000000004000009600006fb00024c1e0062b7e00928c4807d9b2a03f5f0bd12de2704346b4ba05292a640460430001d24180005015000003cc00000000000000000000000000002000003510001b78400644f000b7fa5c0b54302063a7bcc1f229ab0587b10808c36f3007661000030c350000840c00000620000000000000000000000000000010000020c000155800062a5c00e8641012c42340dc7f9e05d6fb1c16e32ef03347cc403fe647002a0b44000d4fe00001b3c000000f00000000000000000000014000029f0001b0f000782bf010d7afc14cd8340ed3b95863a02ce18b60c00392545204a9be98033ee9e00116f7800025890000015400000000000000400000cb0000aea0003c43d00a145c40e80e550be4afe45b8b3971a0c672c4585254069df94405767bc0023b23400061210000049c000000000000000000000100000230000198d00082ca8015572501f0d4781a9c2070de1642047b7dca0e6391c41c6b8b9021a37c0016a6d20007e13400012cd000000c8000000000000004000009100006cd40023c6d005f9d7c08d2bc1078d7c2c3d743bd12b0f61835eb9e0059d00e00520e8300257aa80007321000006400000000000000000000001000002680001aca0007cdb801232ea017944e01222717089c57302908adb07a040740dd17f800ea480400884750002759c00004b7000000280000000000000000000001000001b00000f670003faf8008af6700aea110084e7ab03eae3d0125c1dd034be62005a673900583338002cf310000a21000000af000000000000001000001b00000f670003faf8008af6700aea110084e7ab03eae3d0125c1dd034be62005a673900583338002cf310000a21000000af000000000000000000000000000002000003900001d140006487000ab847009b9d4c04e0c96015ffba40379d57004d071800379a50001310c000029a000000180000000000000000000000000000000000024000030dc00141430038fde4050f92d03dee4ec1a6487b065427000d817f900f76dd4008d5d200022ef000002a8000000000000000000000000000000000000780000a71000464d000cc47e012980a00e9e7b3066f70a019b1497039b61f4046dcfd002ce680000d376000017a4000000a0000000000000000000004c00008ea0004e4540127ba40232e9502493fc115b2cf8c77eefd51830f7a82cf19dd02e7917c01927a60006667c0000a010000003c000000000000000000001800002b98001733d0055244409d68fd09eb9e405b0c0311e4425485d4d2bc0a3b150409cdf48004c10a400101f7000010f400000000000000000000000000005000007cd0003e76400dd8070191efbc19245d00e6beb804d070590eee26441a5dcd701970e2800c6e840002a96000002d7000000000000000000000100000245000174d40062bcb00cb92880df6f970896dcdc30a0e4f09f6f71c12b2b7a0136f37400a85e20002a9a4000041b00000018000000000000000000000000000000000000a000010e400078b200157de401d205e01494aac07f4d2d01b76ff8034be070036de7c001d3b70000732c00000ad00000004000000000000000000000500000a880005c2d0013e3a0020781701b937180cd3e7203583ddc07d30b700a09ccc006b6f700022174000044900000024000000000000000000000000000008000010800008c38001d404002e0c38025a3a8010d22d804348b600968ea000b830e00075010000230e000004200000002000000000000000000000000000000000000a40000e22000595c800ecc4d013384540d321d104f5da7c107a9c701dcd0e001c1ea5000cb7c0000254c000001dc000000000000000000000000000000000001500001f74000db840028643c03a731e02cd3fd412ee08f04770a4c095bb8f00a987b00061f080001a028000029b000000100000000000000000000028000049ac0027b510093a6b41147826119bed04a2cf31a36578fe0a7d0c421270979c11d08ac008e04b00020b0a00002d60000000f0000000000000000000012c0001f80000f93b4035650405c38a60565a7822d7b65e4daae61e25570fe438a194502d6bd540119fe00002caac00001f100000000000000000000000000001b00002df40018666005a20340a6a97d0a5e96f05c51a051d2a605c53837cf0849be4406f71ea002d6bd40007958000005940000000000000000000000000000c0000133100094f2001f3baa034941382fe149c1883630c72ae40b1319265c1c59d450165c934008950f00015a9c00000f20000000000000000000000000000fa000123ec0072af401415ffc1c46fe1155a64388f5496221da12984792b7e05261bd8030d4c5000d7a4c00016ee0000009c0000000000000000000000000000b4000126900098a380222d0e03cb3f3c39b6def1e9fb5d893b8eff194403dc266326e01ee238c00c0ba90001ec40000015a0000000000000000000001800004000002f69c00e57f5021a9cb42a24eee1dc2f9c0c385f202f2ff44c6a5e03d0885d1a805e6ff00020388800048e2000002dc000000000000000000001a00003558001f8a0007d41940f50aa010143a1c981ee1233e67274a4590b812a2ed1c12c114f009dbed4002705400003be4000001700000000000000000000018000033200022350009c874016527201b9a4821352bf247cd92931d1d69e43dd4f0c0485627002bf760000c8a18000163d000000a0000000000000000000000600000d7c0007e29001d4a34033f27103089854193dbcc0782d1ec149bf290203525001bbcd8000c6098000291a000003400000001000000000000000000000000000009000013a0000ba3c002d3680055a91b0569e51c31113950ff0e4882fc048f05163c9804c62a3002525c000086ae00000bb000000040000000000000000000004800008ab0004b660010ee6001d90c301b45c850de485603fc78a90a4e4ce40eb1e9100b0561c003fa16000094fc000005f000000000000000000000000000002000005840003f70001241b802858ac02eeeff01e34ed10b06f69424c38f60452da740472ec00025b944000942400000dd00000005000000000000000000000840000d260005fb0c0125a7101bdcaac16a70250a4573102a3dac906221ec007db6e30054635c001b06c00003750000001e00000000000000000000000000000600000cf80007a38001da7e40387d83039c93c82153daf0b185fb82247b8c03cabb9403b8c82001e868000075a800000af00000004000000000000002000005600003cd2001165e40267faa02d219681d794ae0b01744425e4ab604a82700051529f002ea270000cbd900001618000000a0000000000000000000000000000000000000c000014c00009f4c001fdca0032433802a77fb0140a144055e32e00d032bc011693f000c37dc0004184000008c800000050000000000000000000000c000014c00009f4c001fdca0032433802a77fb0140a144055e32e00d032bc011693f000c37dc0004184000008c8000000500000000000000000000000000007e0000a2e00045d0600d47e0c145971310cf2ac07c43fb7209919fc4d5e08506555cf80459a880016d4040002fdc000001a8000000000000000000000a00001720000f281004209fc08d18ec0a1bde6068b9b0f2757092c8a40c451195a3dc1420c8d00c434980039b7a00006d60000003700000000000000000000000000000e00001938000e40200381ac806f3521077cf51c490412d199f385452eebf80987c87c099ef39005034c800135c400001c58000000a000000000000000000000c4000133e0009675801f8ab30347088c2e90a6c16f2e4106600e610feba55815d214700f9d07800550e20000b8b4000006a000000000000000000000000000026000038cc001b264005ba9e809c29dc08f90f4449a198315533830378175b04f2e00003ad7ed0014c1640002e8e000001b80000000000000000000004000009180006410001d11d004237d80504d7fc36431e214e7512c49e768c094648440a46b3a005f2168001a0bf00002ce80000014000000000000000000000040000111000114880068eef01269a041ad6bed15bc2224a29b48d2cb01de473905e40aceb5b80906564003f204c000cf270000104c0000005000000000000022000046f800286d00096887c11128521096be1c91928402e4809f4896df250eba3a500e239700072cda0001bd6e00002acc000001100000000000000000000010000026a0001c5a8008bd7f015493ac1bfc0c714dd0dd4907d428247a133854e860206e7d60404c0a8200191e68000352e000001dc000000000000000000000e00001c980011edd004bced009d04390adb86586bf072e26a4dcec806d5f90f50a42810482b80091dd1c0026f20000041f0000001d0000000000000000000000400000db0000bb58003e1ea009b59a00cbdee0095807843f7db4b0fdf6d2c25601e1032f7b80026d668000f87a80002ed60000036c000000100000000000000400000ae400079ed0021a28c046a51304e236cc30363bd111b3ed4386aec106b38ff00722b84004079c8001183a00001e80000000e0000000000000010000036c0002ed6000f87a8026d668032f7b8025601e10fdf6d2c3f7db4b095807840cbdee0009b59a0003e1ea0000bb5800000db0000000400000000000000000000000000001000001f60001266c004a08d0096c8dc0a9cc0706ea3de42a81a0009a2006c144d2a701818af000f3dcd0004ab8c000094b0000005000000000000001000001f60001266c004a08d0096c8dc0a9cc0706ea3de42a81a0009a2006c144d2a701818af000f3dcd0004ab8c000094b0000005000000000000000000000000000003c00006a0000374e800c8d06017373cc17bec3e0e04e6804dd2dde0fda51081dcc64201f2125c010f3b000044fec00006b20000002800000000000000400000b2000090f40031b9a0085f7040c0ffc409bb417c47e6a24131ad5cc2e47e3103e27fc002beb0b000edd5000020500000012c00000000000000000000000000000c00001640000c480002f4e0005d02f80656712040050e417d955f053fb4600ac544800c7dab4007c11d0002585000004a3000000280000000000000040000083000055600018a97003a190404b108d0371fe78175bec705b8cbbc0cd1f3100ff991c00a82d1000353f800006cf0000003c0000000000000000000001000002b40002138000a2ff4017b37301cdd4e8137ebc907876cc01adeaa8036e9f4c03e722700255f5c000aa9400001344000000900000000000000000000000000000600000d7c0007e29001d4a34033f27103089854193dbcc0782d1ec149bf290203525001bbcd8000c6098000291a000003400000001000000000000003000007900004e760014138802721380282851016f87f1078b40d816f87f1028285100272138001413880004e76000007900000003000000000000000000000000000003000006280003912000dc0a801a4a6a01b74c50108f4a905ef4ca8145e52a0295877403010ae001e2fcc000944b0000128c000000a000000000000001000002640001a5e00078b940110287014ba5ac0e62e2405d5ebf016444050315d4b003da72e0028ffcc000d29b00001b3c000000f0000000000000000000000c000018a0000e448003702a006929a806dd3140423d2a417bd32a051794a80a561dd00c042b80078bf30002512c00004a30000002800000000000000000000000000005400008280004340800fdafc01f3bd3022743151617156885ca0411ddb7f383db28c1046cdf68029c110000ae5f00000e3400000000000000000000000000000c000013e0000ac58002a22cc055958b061013703f7b758184a3cfc56b9f990b156cd40c781d700725f2c001cc72000023c400000000000000000000030000060c0003f1e00124d4002b8c4b039cc92c2cee6d614f562dc5e7c32f0ff81794195fae2016c65e800abeca00024ff400002920000000000000000000000000000000000003800004b30001f1500059513008085cc06364f102ae4c140a7f2ce0173617401c23bf001172400004c9100000690000000000000000000000000000000000000700000a480004b76000f151c0182e1a014db58c0a0d17702c062c006d4bbb0096288c006c23800024d2800004dc00000028000000000000000000000f00001fbc0013e77005569c80b747090d585adc8d4d8bf364c46e8c2a35dc191751b41ccb48501145a08004d9bf000084e40000036000000000000000000000900000fe400088980020410503e0f51441870402784b710ddcb20c2d44d878547a65a056640e802cbb95000a15b40000b2800000000000000000000000000000d0000151c000b574002bd3d0056b2ea05e183ac3a384ed14ef3b2c463ad6308778c8c090b128004f5550001341b0000176000000000000000000000000000005000007cb0003f0dc00e3de701a52fc41abacdb0f83c5cc540547610a419401e694e901ed3e840100c0e0003b198000043e0000000000000000000000000000750000915c003dcd800be3a9c12a9b500ff512e47b41eb92213b02c55db18e077e56a4057b81a001e54b000041400000022c00000000000000000000000000006000009ce00054adc014361e027075a4291c35118a72e90897857e1be9735c33f9dc603548a6401bd10c00065d5000007330000000000000000000000c00001ef000181f0007f0ba014ae8341d2dfca178cbae4b358c4432f914b089e1e220d935bb80beb74400562618001134100001114000000000000000000000b000017d4000f9d90045e63809b858b0bb2ac2c7fea05732e4e9b4bdcaa8f199dfbcc1f0b43f013e5aa000612a40000b9880000058000000000000000000000000000026000032d40017693004f4b9408c798b08b8004050ac1fd1ba5c17059dd1f50aa043a80b3743800617db000175f000001bb8000000000000000000000300000638000455d00153cf0034a2a1047715e03786d6e19408d886c0091510c71eb0178319e011890b400646b40000e34c000008200000000000000000000000000000600000bd800068f700181dd802bb01202ac02b417c03e607a9505816fb8050274e558024b20000114318000384b0000038000000000000000000000000000000c000019e0000ffb000419420083ed5808e5ee3056ac9381e8335e063e2f340bb948400c36e9c006a3d70001b11000002a50000001000000000000000c000019e0000ffb000419420083ed5808e5ee3056ac9381e8335e063e2f340bb948400c36e9c006a3d70001b11000002a50000001000000000000000000000000000020c000238d000e203002a78f004366c4c3bfef7c1eed79f09550ad91a2abdbc2972e5102323da000e7a5500026aec00001b8000000000000000000000000000009000010c0000a22c002c0f2006257b30792474055b5d1f237c55c889d557b1358129c18449e100ff7c20004ee2b0000949c00000420000000000000000000003c000066b000399f800ea0e901eaa008238c22217a6694c92c408d2122108c445463004d152c802be795000ad9240000d1800000000000000000000000000002c00003a30001b8df00609d5c0aff6480b1c5d646734fd122e6f1a86d7e9b60c24f4a80b91e2c0055fb4c00103b200000d1400000000000000000000000000005c0000864000456080108e91020da9082437d78170105a488c9e481db4d2503b2ec77040c58a4023f1a90008b1cc0000a570000000000000000000001400002d500020e4400a924f01bb5484281509a216eae5d0676beb4bfef3e8cd5daad13a8c670102d0e20067f374001100d00000be8000000000000000000000200000578000496b001aad5c04dd18907becf68710c99d3c872a3132a890a390dd18461991ef05bce4fc02bd5de000922080000959000000000000000000000380000682000408c00120e0b029acf90358475727dc64e918b22e149201e70b212fe50f5d34b00b620820041c2cc0009a7900000610000000000000000000000000000040000072c0003f9d000f796d01e39cfc1fc2a0212aff37064939e1136ac33c21ef4e90204e63800f8a8500034274000035d00000000000000000000000000001c00002dc0001764700549678099c72209621a0451bb0bc19432ed446f260e06eeaa2805c1a2800251988000612800000444000000000000000000000000000014000026f000180900068f0900e9260811bb1f60c3b985c4d8949e119ad68024155910285833c01728d30006227800009d20000003c000000000000000000000800000e7000084fb002206b80474061051f1f8c356467813e1c410434cdb507ebf74007f5617003f2a38000d58400000d940000000000000000000005000009bc0006024001a3c2403a4982046ec7d830ee61713625278466b5a0090556440a160cf005ca34c001889e00002748000000f0000000000000000000000000000a30000cfc8005bb4b012878741ee57c51c61fa6cee3eaf9486c5f70cb3c3c3140e898010e6753006e579c00122c200000cbc0000000000000000000000000002140002b350013582803f7d5606c01d0c660ec0e37b6c5891e565c73622fe545e9bfe705b75e8002d16a50009bb340000a5e0000000000000000000002800005ab0003f2b801316a902ea99283edb006310ed70d6c84ef26598d0450df8e801a153d1016641d7009d4840001e4b100001cc8000000000000000000000c00001b640013215005c25d00de603512472470dbe7f4360ddf3659256b453ce807d8538c15f03d6c25c015f1ab00032c1400001f400000000000000000000000000000f00001984000e697003a858007a013c08c8a2485d1f72a242e7fa0844d73f118ead2014f0d2500d2d970003eac00000727c0000032000000000000000000000e0000141300098898020560603812650357aa841d3725709534a031be857d830322da02e28734016adbb0004ecfc000055b000000000000000000000000000010000018a4000d4be003463e806a3c18076b96a84bfcf261c63b70c635a4810c89a2100e0bf2e00813f340020cc10000294c0000000000000000000005000009d000065a9001d3dd804425ae056d4c283f319e31ae050c06b9d2cf0fb5c12414d027c00ec822800514400000b22c00000640000000000000000000000800001b500019994009a2b301c106542bd451226f29fb1451a53a64af1e0926754671f09cf941cd5f0100d98758002ca6b00002cd00000000000000000000001000003e40004146001b113c055c04a0903ca9489167de4c35468592561634eae1f908f602f7092a7e4404ee97e0013f6540001ed4000000b40000000000000840001130000a6e6402af5900588f67463e36e440bceadd8ae196958ee8b68badc9710dda06f408bcb2c002a3dbc00050870000026c0000000000000000000002000004f800041cb0017b9f804531d606f0e1946728b7338fd4ad52e88fc93bf434946f0c77a072da00c03d14eb000e509800010980000000000000000000000400000b70000a97800431ad00d3db0016c8c2b168ec3dcd3f97094ad207dcfd7b71f1fa7183023f5b69015c353800643b50000b1e4000004b00000000000000500000a980007a7300271c9c0660192093611487bcf8d13e12d0692bf288236440b705c0e82e05785fe002afc3300095c240000a2c0000000000000000000003c00007500004b9a80155f35030a77d83c81a242b1f105920bcbda475fed74a4dc8140d7857ac09648630032567c0006ab40000039800000000000000000000020000057000044fc0016c3c803b64da054349e8447d2d320ddce5c96312571955fa602768159021b6f8400e9ffb0002c3e000002920000000000000000000000400000c60000b0a0004071f00b749f411833790f3ddf0c7caed4425ea85f06d5ee960b78f0200acac9c0055654c0013e7400001c98000000a00000000000000500000bd000081f2002584f405658ba06ce052c4f78474228e8c3c9084a0e16856c5c20a23aa01a336e000abb790001ed4800001b6000000000000001000003180002c2800101c7c02dd27d0460cde43cf77c31f2bb51097aa17c1b57ba582de3c0802b2b27001559530004f9d000007260000002800000000000000000000000000002000003330001b8a8006b96000dc4f7c0ff4a670ae1f8fc470db2111571f0827d78e8033e37d40239aab000b26dc000122c000000000000000000000000000005000008800004e590014703c02c88e4036b9e2c2789d5c111dbfe04738e6b0afedd2c0fa815600c27cd4004a7dc0000bab8000007d000000000000005000008800004e590014703c02c88e4036b9e2c2789d5c111dbfe04738e6b0afedd2c0fa815600c27cd4004a7dc0000bab8000007d00000000000000000000000000000c00001834000e502003a1a9c075f66c081375004f9dad51c31a2f85c5480d0acec8c80b3adcf0061abd80018fbd0000275c000000f0000000000000020000054000040080014d7780362b3204ba55fc3b083a11a4a746c6ba9be90fb5a2ac145b3c200ddf8e4004813a000093b4000004d000000000000000000000000000014000026f40017716006222300ce653f0eb748b097e7654389117a0c3533ad1821cb001a70cad00f1a44800407c30000689c0000028000000000000000000000780000da70007c2cc01ed5f303db09a042ee5e328f79ff0e66f6c62e90d9f85512bd10545154c029eea9000900c000009650000000000000000000000800001a7000177f000877fd01781ee8227c9581c1d0b84d0dc70337a6cbdc8704a1f0b568bf007fda48002acdd40005a3000000304000000000000000000000000000028000041c00025bb0009dfb001547144194f00e114812606e8d3ec19fea0f838df7c804620c3c02dd862000e3c500001b4e000000c8000000000000000000000f00001710000c82f0031bfa806612f4073a34484b0ef4d1c664ea06457dad0cb9fd1c0e403a2008240e800209e800002844000000000000000000000200000444000308c000f9f14029573d03c6bb2032b51f618dd91c072334b612f362941c372930163ef0000863670001402400000c30000000000000000000000800001220000c91c003db57009b17900d70ca10aa30df84db6923146a0c44309bc2b03f8812c02b116d000db3880001b1c000000d800000000000000000000000000002000003d6000253f8009ccfd014906d817339720eaa9fc454c77e41191cb982101fff0220958001226ce0004812800006d300000028000000000000000000000c00001598000c5ec003156180624b940694f3943f11e00157c6df442a6f40073ab7b406bdf86003215080009fd5000009b0000000000000000000000800000f5800094fe002733f405241b605cce5c83aaa7f11531df9046472e608407ffc088256000489b38001204a00001b4c000000a000000000000000000000000000004000008e4000589a00170f0802f3a27033b737c1fb29490b20cea424004df0424fb5c043630500239ba00008cef00000d68000000500000000000000000000018000031a0001d1880072e0b00dfd2900e93364087af7902d00a410886fc200e873ee00d5cdac006253400013814000012e000000000000000000000000000016000024f80011e1f003b0a60060b8eb0547298028bcaec0b03844c1a95858022e9f04017a87600077f1c0000eba000000740000000000000000000002000004d000036fc0010762c025f6cb02da53301e114e30b293d9025b8e32047f3b2404b39880028b0c0000a43600000fe0000000600000000000000000000000000000600000ac800069c5001d2db004263fc053d43b03d186b21a25a2fc6936cb40f52162413f983f00db06b40046a2500008b5c00000410000000000000020000049c00037c00012149402eca22041dadc434eb3d318d6fe2c6d6d4051174f91819075e7013067d0006ec290000ff10000009600000000000000000000000000000c00001650000d0f60035799806f79d107fe575053d65651fd208806f8e9010ddd189c0f15fa4008706640022d6700003630000001400000000000000600000c980008274002483b4052c515067180d8498d0d41e9130007660d41106fac48144547700d186f4004016500007af8000003c00000000000000000000000000000600000a240005cc400180480033ef8403f345582d0995a1322be984dd5d440bb8d978104a55d00c62404004abc60000ba00000007d000000000000002000003d400027de000ba46c01c4f8e02702680200885d101915b04fe5b380f36c6781bee3e001dd2bb4011578b0004cebc000074c00000000000000000000018000028900017310006012000cfbe100fcd1560b4265684c8afa6137575102ee365e0412957403189010012af180002e80000001f40000000000000000000000000000000000003000005c00002dcd0008fec800d5b9500a4d14004564710104b3ec02213000026aa1c00168560000613c00000a0000000040000000000000000000003000005c00002dcd0008fec800d5b9500a4d14004564710104b3ec02213000026aa1c00168560000613c00000a0000000040000000000000000000000000000a00001257000a0c040261b21048bed484b686442c28f65cedc2c902de885544fb5bd704a49b380221b9d00068d8400005c800000000000000000000000000000e00001ad4000f0800039270c06c047706e1a8fc3f591451513f0cc41695920755a38007650d1003f4b240010286000019b8000000a0000000000000000000004400007f1000460d8010656701e6e95c1e46d7310d8672c559bd600f91a240198701c016a33e800a03a30001e2d800001ab0000000000000000000000000001420001abc400bc19b024d674c3a5258431f337b18061fdd69752f0d0725c8916c41300109839e005c9910000ce230000078400000000000000000000000000027c00038c2001aeb7405b7b6109ec131c9759d1152ade5f9a70812c4f89089c8add8e6088073ec04624170011017000019210000008c00000000000000000000c4000117b8008389501b80de42e963fb2ae3ad7d652a6ea6afc5fad26e72941ca1d6cc17f067e009e1d14001b57c000015ac000000000000000000000b00001c300014bd700667f4c0fb3f8b14f0ffbd00bfc7d74950859fc848a25309dc347f99bb106f084ec033344f000b2a800000eed0000004c0000000000000340000891000661f001f734604bd6be4623cf974829f2e5ef4742f7d5c6c65299bede193e571412a2890006d84b00010f0600000c080000000000000000000016000036200025bdc00ae4d2c189e3151dd24ad946684e3818fd935e144f0b40ba8c344e61052032858bc00fb65d0001f664000010900000000000000000000000000003a000063f80035a6d00c7341417310a6177593b0d77204447c6c0ccdf6cf43191e1e44194e36800d6ee040035d1100005284000001e0000000000000000000021400032c70018020c04f3e47083ddd6077376c83cf576651f4a59a30c1b4444ad3e5603e0e220019882c00046ccc000038900000000000000000000000000003e000060d40030d2400af109413f3fed13d69de4b285b0139be0b54abcbb04120641e41056dcb0075a37c0016553000013980000000000000000000000000000c8000141a000a51f0025a60904613594478dc8b29b79f98e2c9c102d2360885350ac10566fce802f729d000c581c00013c20000007800000000000002800005d30003f5e40123b250298205832cbe7522fc12b0de1950a3318c3706bfb9af07f3501c04ee37b00173d580002ae900000140000000000000000000000400000e9c000d6bc004c49140ccf6cc122ec7d0e8de0026d173e5de6be19350cd17887da002606e2dd640330cd0000b27e40000eeb0000004c0000000000000ac00019cd0010a410045596608bb914495f6db15a8e6489fa29d44671758a4c1ca7f30cbb661c070eb91001dc120000312800000148000000000000000000000400000a740008688002deabc07d12b80ba1ffcc9f933905128e2158c944b548907d407d1bc7007a7f5dc03fd7c5000fd13c00018250000008c0000000000000140000336000290a000ddb160251732035d3bf22c99b86d5ad3d3163bac6a10d6d2321a0bca5c15f3b5f009392a0001a29300001558000000000000000000001200002940001cd050086c244133733c1759a620fe7d7c063cd01f16b494842f7893f037506f4021e83a4009de010001201400000850000000000000000000001000002ef000240e400b15a801a5d4b021a1ac01871a994a78a8f72aeb6bbc68fe7ff0967e848079ad6e0033f98c000a7f100000d18000000400000000000000500000e64000afd3003586e407d0f5d09b252906c5f74b2bff4764a809239177010141dcd7b50148a6780070520000101f800000aa000000000000001000004440004522001a3bbc049a68106b5afb456f088928a6d234b2c07791ce417902b3ad6e0241959000fc81300033c9c00004130000001400000000000000000000000000002c00005010002d17800b18b101663b20192c98610768fc8660f25b177c462032c4b6d03e9dab8029b8d7000d9afc0001cd800000104000000000000014000029f0001b0f000782bf010d7afc14cd8340ed3b95863a02ce18b60c00392545204a9be98033ee9e00116f7800025890000015400000000000000000000000000008c0000f9500082a4401d55ba0348705832a98e81b8259f089cc5ed19111f082a0a52b02781fdc013a9710004aab800006e9000000280000000000000000000055000082d8003be9b00bd983412c84c1100fc6947b6a8b921e9880055594ee078a277405b88e1002233000005532000003c00000000000000000000000000000580000a760005c2800157d9e027ba680276c97d15f972a070ce3c315022e842410566022b7c58011bce0000456a000006a70000002800000000000001800003a300026f1800adc43017dc1241c0a00b1272a2846f63a78184cfb5c30a16c003647bc001ffffa000906f0000102e0000007800000000000000000000000000002800004e30002e81800c07ad018e5c101bb5555114ce914633c3a214921b84271410e029487d4016e1760005fbc400009a60000003c000000000000008000017400012458005dee600e9fb781342dca0e1ab88c5e88c5a16ecf6a033496ff040a819c02bbf5d000e7ff00001f970000012c00000000000000000000000000000800001080000a5cc002d3300062b9700746e5504d771701dcb36c06af09500de83180106029c00a632600033d5c00006ab0000003c0000000000000000000004000007a4000453b0010f5e402168d9023b136815970f70792281018d7c7d02f6e0bc033910d001e85c8000906d000011fc000000a000000000000002000004200002973000b4cc0018ae5c01d1b954135dc5c0772cdb01abc254037a0c6004180a700298c98000cf5700001aac000000f00000000000000000000000000000d00001950000f355003ee62808216c7091f51e05ce9fa7224e1dd87611ca10e9d3708101d9910094d390002847000004288000001a000000000000000000001e000027810010ff280339a5004f2d1f042125741f3498c087cc325153b7dbc1ddc4d1016774c00083d2e00013b7c00000cb00000000000000000000008000023700024e5400e843e02aa1494417627a382ac109bf5501e836bb6f16cb39be24bad9482121b8100face0800379a500004b040000018000000000000025000056e800380a600ed74641ecf84d2278ed2d5f0a06582b89cddcbb3af53b1c6174452af7102b9a6d000d72b40001b1bc00000ec0000000000000000000000400000f20000fff8006c258015cec142533e0623ab4df93e5cc5068f4c0314719e5325099d9c25a19340141b8e80050d2e00007bfc000002d00000000000000d00001e300015a47006925fc0fb6f42143045d4eac74586343f5758a5967039133d344b075910351e5cc0126a5700029ccc000019a000000000000000000000680000d680008986c025c33f0527aee461731714167ba2d9975ea35e27bfb0c9d3da00f52294409fd1270032c66400068f6000003a40000000000000000000001000003cc0003a3f00159ba803c5e860588688c48a4ed42297414c9b6b15f19b8aea0277272e021c1db000f1aad00032974000040b0000001400000000000003400007b60004ea5401460e90292907c2ca3fd51b7714489dcb438215a135041c5ead0497ca8c02c0902000cd99c000186a000000c800000000000000400000f30000e8fc00566ea00f17a181621a2312293b508a5d05326dac57c66e2ba809dc9cb8087076c003c6ab4000ca5d0000102c00000050000000000000000000000400000ce0000c140004cb4100f0fd50199c6ec18d60ad0e2005b74c393670f345ff71c376e381d62a920101ec500042b8e000069e00000028000000000000002000005c40004ded001c2684051300f07f7a6f472866d53c74d8ed2f7d53138892798629b53c061644180333eb8000cdf8c00014110000007800000000000001800003d60002ecf800f171c02649170341a12427f661251bc5731498d23d8b0f9f8f0f0f39000b05d02003f2d340009443000005e40000000000000000000013000026c80018712006a43700e7a0d311330480bab127c4a0ae1dd147a27225a037882e7e30001eed2d800a128f0001581800000c8000000000000000000000000000023000031bc0017040004c373c0810650077a2ea43f0379b1328813435bddad05536cb4048edc6001ed2f000056ab0000043c00000000000000000000000000001800002d10001b0200071bc300f27d6811b25bf0bd0afa049b4e5310de814023e943802b3d60c01bee3c0008cc840001212000000a0000000000000000000000a000011840009cf60026913004ca9380534a4c833aa1f712b7c7b03fd9caa07f48898090afa9005932c0001b2ac000036ac000001e00000000000000600000b440006c08001c6f0c03c9f5a046c96fc2f42be8126d394c437a05008fa50e00acf583006fb8f000233210000484800000280000000000000000000000400000d00000c720004d21d00e54e94169ad37141c968ca75fc8533c36980986c69a1070636c100e35a008562f0002101e000032c80000013000000000000002000005e80005162001c78b804cedd606f09c6c5b0b2892bf4959ccb691aa234b8a8039ef67e03657e2801b5f790006a2ac0000a160000003c0000000000000ac0001302000a1070024a4720430e35c4322a512693e764d09027d29afed204dfe8d8052cfed802f237d000d02d8000171b000000ac0000000000000000000003000008fc000756a0026bcb4062a0d8085cc3fc669a89b2dffcfd4c3c62dc1edad2402d49464025449bc0101d5300034708000041900000014000000000000018000041d0003020400e35e60209be0c283dfd21c5c29dcbcee85f2f2cd94870d96ab09eb842007e5a7900354e8c000aa8c00000d3000000040000000400000f80000f46c005d701010d46e0197d14315a68228ab615dd32496e388c415190e5109b80d3e5340068a03c0018e5d000025dc000000f0000000000000000000000400000b800009ee4003968800a3d8e40fe3a580e3626747947c90272fb4207ac7fcc0e5daf700f912a80093a4fc002b69300005484000002d00000000000000200000538000408d0015016c036889604db6564405e4ad20040b8c9b45de31cb03f3832fb12d034d07b401e2fe70008a45c000108d0000008c000000000000018000034d0002319c009f921016d3a5c1cc6cbf150526609210b0925fea2645ddd5c7085f9f80068e68400290e2c0006bd3000004f000000000000000400000b800009ee4003968800a3d8e40fe3a580e3626747947c90272fb4207ac7fcc0e5daf700f912a80093a4fc002b69300005484000002d00000000000000000000000000000600000b400006ce5001d5824040fb6504fbf9bc38643f417600a485b15b390ce073141066d5100b197780039684000073680000037000000000000002000005100003c1e0012dddc02f17a803fe04303167456164ed0545ec1db50eadaf2014b4d5900fd0fd0005f7bc0000eeec00000a500000000000000000000000000000600000a900006133001933480363d5c0412f7642d5be26128f2238478b1b60a075b280cb650f0089fcf4002d74b000060e8000003700000000000000200000460000306c000eb900024599f031501d8265ee88117de8444b374320bd49734110451700d5754c00538830000dc6c00000a50000000000000000000001800002a4000184cc0064cd200d8f570104bdd90b56f8984a3c88e11e2c6d8281d6ca032d943c0227f3d000b5d2c000183a000000dc000000000000000000000000000020000042700025cfc008da6501048ad0102ac8909225894303bb1e095a004810d16eb010f1558008fa1500023d90000036e0000001400000000000001800003440001f05c0078db200e6c7cc0edc57408b858e42fee59509b63234125df0f013a4a4400b361b0003162000005700000002800000000000000000000000000001800002f90001ae24006641e00c20ca80c9867b078b58082ad937809164bb81240f030151a56c00d4d3f00042654000088a0000004c000000000000010000021600014184005176b00a449a40b49f66072158582a8bdef09727da413cd727017cda5800f89450004fee40000a8c0000006000000000000000000000000000005000006e900035db400c359901702e6017f75a10e422c884e8a0b80f944a201bd39a901a9b22800c6c72000261f000002010000000000000000000000400000bd0000a49c003c7b400ae511c10cea850e9a7cd4756ae93226c9cac5d8a44608f97a70076706a002fe72c0007fbb000005d80000000000000000000001000003440002e4b0010e5e00305cd3049bb4d43e9e8341e5de6f487e3b4f15d0f2401f7343b01842b24009299200016d8400000fc0000000000000000000000400000ff0001047c0069e64014782b821351b91dd6fd2cf473f1f48130b04c2c96c7126a5f840eda086005d5e90000f0b100000aa0000000000000000000000300000a6400090660031d5b8084061e0b9732ac91c770d41e2f6e5145832029b6c8c0388f81e028ef16400e6dcd0002156c00001520000000000000000000000400000a800008af80032ae9009550640f02ad00dc9a9f8766449b255ef8286e256320b8b91f40a78bc5004aecd0000de0500000b5c0000000000000000000002000005180003f7400156bd8039abd3053dfe80450927220ee547092af6a617a2ed202259c8c01ab671400a20410001926c00001120000000000000000000000400000b100008fac0032262008bddb40d357f20b4885a058d71b1194556a841cd5e705f72f3404955ad001b43580004219000002bc000000000000000000000e00001938000e40200381ac806f3521077cf51c490412d199f385452eebf80987c87c099ef39005034c800135c400001c58000000a00000000000000000000000000000c00001648000bc86002a39ac04aec1d046fd910255a25a0b195b941dc179802c09d380225288000ce4b80001f81000001500000000000000000000001000002f800026de000cd5a402000860290794c1c7c57e0b06f694267c24904b1511804f86e6002b2558000acb60000105c0000006000000000000000000000000000018000022a80010e10003bc53006c7d3a06bd46f83ccac9213b966483abc0d4061ff81005715e100258f5800069b200000514000000000000000000000000000008000012d0000d4580041c2900a369240db6b420a6461fc48b15f1126e70dc2adcc3d0374a6540252881000ba5dc000162e000000a0000000000000000000000e00001728000c5e1002f09d405adf6b05fbf334392c25f13ab4fc83e47e0a06f007b806a04d40031841800098340000080c0000000000000000000000000000d40001941000ebba403b09e5075b26547e6f9444c904381abb37c05680b98ca0193480a3e06800571f0a0015860c000201e000000b400000000000000800002130002185c00cffdb025d7b503987c353083599576ddeda68ed33e50edbc55189450ec131751a0073ce84001203a00000c4c000000000000000000000400000eb4000d55e004b5b940c9844411abdc9cdc78e27627d75d197c0d583cbb5ef85137478039e43b401409ca0002d39000001bd00000000000000000000000000001800002b880019d54006cdcc40e8b9ec10fee874b52a19d4642df80fec0e2e2148e14826c3a2701797d04006b5070000b904000004b00000000000000100000388000387b0016e250047660f075edb9c6d03f9d3a1e9d712122bcf34253168552cbdb04ade54c02049650005bd8800004810000000000000000000001000002950002067400af6ba01d69b182a5f9bf2260b94901b613c464a9c40b11bcd90faabdec0bcd9f30044d04c000a2740000067c000000000000000000000000000050000093700054448014ae0702856f842a526e318f35c64870fd131a4f33042e911a002d3fcb4016aff40005440c00007670000002800000000000000400000da0000c958004a29100d088b8134d4560fe8a7ac78131a920b49fd851a96c0071d513405436da001e30d400046a9000002d40000000000000000000014000024dc00151120052b81c0a15be10a949b8c63cd71921c3f44c693ccc10ba446800b4ff2d005abfd0001510300001d9c000000a00000000000000000000000000000e0000164c000c62600327b5006a844d07ca638c541845b214dc14c7c1ce4810c3b8ec144de4f00cef8ec003e15f0000722400000320000000000000010000029c00021f0000c29e0023518d0382b784332dacf1b57473089f8e75197d34ec2b02770027573bc011c3130003529000002c100000000000000000000008000014b0000ff140054c1100e071ac1412ede1045ee5c7a8eb1021c24f5c56646cf07d05ce806112a50024ce300005b82000003e800000000000000000000000000001800002200001127c003ff79007c69cc0870fac054d87b81f5066a06c632e80d7568a00ea3dc0007f8a00001d4dc00001ea000000000000000000000000000001000001e0000135c0005bcfc00e23d00135caa00f4773907111ab81ebb74b04db3c2c06f0edd00550320001fa6300004c9c0000032000000000000001000001e0000135c0005bcfc00e23d00135caa00f4773907111ab81ebb74b04db3c2c06f0edd00550320001fa6300004c9c00000320000000000000000000000400000a400008b2c0032b22009350400e8a5820d1baa5c6e91ff0224c8aa463324710a2a4a4408f7498003df944000affd0000089000000000000000000000000000002c000052b00032aec00d8a0001cfa60c219b00c16186d1086db5b61e01c63c3d95c6a0468dac002a716e000c06e400014f30000008c00000000000000c000020f00019ea800848ad0146ca181aad752137c12e082f7a2a1fed830c47a40ad059de0f803b9b130012ebf00002630000001400000000000000000000003000006f800050c200193df403fd3a305893b90465fe9c209909088d13a6515fffed81ebb622016cbb040082f140001321800000c300000000000000000000000000001a00002e00001991d006204d40bac1960bf8cba86e95b5e24b55c4c707684a0c3ff2a40bbd0db005d033400155cc00001dc8000000a00000000000000c00001878000f4970041009c088b04609a8c9c0627631a242acd8c7b2aa190f03b20c104464a0093fcd00027f660000441c000001e00000000000000000000000000000a0000113c0009d390027c904052345605dd63083ded6eb182d9cf059e3f550c4f7ebc0f7492200a86fbc003879000007c78000004b000000000000001000002440001bbc0009682801a2d5702878240246333e137a4a5c63f750e130e556c21ae11d020d56f0010238c00036004000033d00000000000000000000028000044f000274e4009f2410148d15817758c20f7b5bac60b673c1678fd54313dfaf03dd248802a1bef000e1e400001f1e0000012c00000000000000000000000000001400002f20001f490008a903012daa1815e87010e360e08544bcac11fc1ba022fd975025a77b4015222300058fd400008fb0000003800000000000000400000df0000bde40040cf800ab10900ee3bb60b7628985007fe413fe7f902d79ec1039653780262a89000c281800018c2000000d400000000000000000000000000001400002f80001f4a40086f800119232013450ef0bae6488403b9310c9a5f5c1658d61015b0dc000adbdb000285fc00003950000001400000000000000400000c10000a2b400381aa009362480c86e32094831983dc36400e967e681f21819024900b40166b85000685340000c000000005c00000000000000000000040000093c0006258001b745403be7fb04514ad02c105da0ff0e48834c124a062ed6e406623c30036e7ec000de920000161400000090000000000000000000000800001310000dda40045a3900ae9f300ebf9030b3783504e9b90313f9aafc2ebd31303d42e1002aa00f000e49580001ec20000011800000000000000000000000000001800002c50001ac8800736f000fcfa2412eee720ce561ec519a98512d5f4c8282acd502ff7abc01e392f000906bc00010b400000078000000000000000000001200001b80000e3ca00355430066311106aee5803f3cb96157241284296014073cca3406b8d400030bdc400090fb000007600000000000000000000001000002b00002369000c666402210d3031e48e828ce0ec1315fc74525766b0cb4d7fc117e60b00cbdbac00475ac0000a038000005f00000000000000000000000000000f00001bd4000fffd003fd22407f66f60893a54853114ba1ccfdd385be1db70a6201ec0a4bbb1005447040013fa400001cc0000000a000000000000000000000b400011520008758c01d120603253c702eff3b11882193073c4d76134708b01c5187c015db8f80081b4c000137a000000cb0000000000000000000000c00001cd00015a08006e6e70113caa816cc57010b32b186ef88671a52bab43895051043084c00297d1c000c2ef800016a8000000b0000000000000000000000600000d6c000902d0029094805c021306e2a7c849bc43a1c3e2d2463b215d0c8bb7c40e004c600832e480024903000040b4000001e00000000000000000000000000000300000578000361e000f0700021edcc029d8fe41d64dd30c079ff02e4cb38068329ac0861094005df9500020c6100004c7c000003200000000000000000000024000036b0001cfc0006fb0a00dc364c0ed59950910618433201d30a6b1dec1353b27013932cc009f5bf0002283800002240000000000000000000000c000015e0000d878003c1c00087b7300a763f90759374c301e7fc0b932ce01a0ca6b021842500177e5400083184000131f000000c800000000000000000000000000000400000b200007c680021ac800445f10048256e029f0ffc0dd8f86029f0ffc048256e00445f100021ac800007c6800000b2000000040000000000000000000003000006dc00040b8000f03fc01a5b200181b6040c1d865036dcf2c08c3aac00c655f000941410003560000007d3000000500000000000000000000001000002c80001f1a00086b2001117c4012095b80a7c3ff03763e180a7c3ff012095b801117c400086b200001f1a000002c80000001000000000000000000000000000004000007bc0004eec00164b6803354b90408ce242de57d312b8bd74461fc56094ad4f40acd48b0067d8c0001d0760000316c00000140000000000000030000061c0004101001309f802d4dae03ad6ad82b46edc12530fb8479a6f109f765140c49b13007f2854002735b00004d180000028000000000000000000000000000003000005880003762000f99d002446aa02e9eae422500770eb5b6843b004b20893055c0b462af007fb284002c7610000666c0000041000000000000002000003e80002977000c586001e3f9f028e87981fb17800e5008c83c7af4d093f957c0cc2937009702180036a4600008218000005500000000000000000000004000012b000133e4007690301549fac1ff80801ab7eea8cd7976c3978f6dc94c1f9f0d9114280a9a0480040b128000a1c7000006f000000000000000000000010000032c0002cbf0010638802ef7f5048173003e766ec1f6b7ab89443fee19794dc427c82ed02188ebc00de7e0000261ec00001ce00000000000000000000010000031b0002851000cfd87020250982a31a2d1f0979b4d26db6333c275d875055a00936a6cc061a7ad001eb77c0003cc1000001ec0000000000000000000002000006e400061c000223e8805bfdf80834d794697e541312ce110d707af02236b8683166b4e0266957400ea68d00024d1400001980000000000000000000002400005670003a8b8010a2da0258563c2dd90cd1fdbad24ce44db030e221286b65d55084d4390057a9c1001c1c180003ade0000021c000000000000000000000f000021dc001586b005bdff80c2510d0ddeaffc8f4e76e35792f34b91bc6716ea16a419232e600e662d8003e337000068d8000002d0000000000000000000000400000cb0000b518004213200bbe7c011edad90f8805ac7dcc7dc259b1ee4699a0b90aa083640959a270041dd6c000c46f00000a800000000000000000000008000010a4000a720002db23406564aa07bb80ec56d36b323d386f48bbb4ad13e61a6c19b48f0011ca57c005f8330000ceec00000780000000000000000000000400000b2000090f8003224a008ae5b80d3c1ca0bbfe67c6463d4c20c5ba8c68f4cb70cbd9bd80e921e80094295c002f0ea0000615c00000320000000000000030000079800058bd001b56b00430fcc0598e784447b9ee1ec52a2882fde9214795e741d503f4016d87f0008d9c700016fd4000010e0000000000000000000000400000990000737400264ea0067cc3009c970308a75c8849e7bc1182b56604db4145097ecb1c0af9bd100717d4800251710000518c0000032000000000000001000002880001fae000ad11801de2c902d5f3e027abbb71474e33c644038d121a9e441e1b10301b74eac00c92c00002721400002310000000000000000000002400003c20002135000860d7011aa85414e90390e72dbb05ee9a2a1730b36c353fc66045a349003104880010d1f400025820000016800000000000000000000030000075000051270017877403681f9045f610c350559618947c3870e8a0c13eda65c21bf9e3020d07800111875000442fc000069f0000002800000000000003800006ee0003fbb400fae3701f02eac21797f214a29e5476cd658190ea46030f6e79035ba5d801f4b230008c51c0000fc5000000780000000000000000000002000004b000034b7000fd0a402655ad033d286c2987f6e146eb314642d82c13125d6823729a5026d2850017a30c000741ac0000f0a0000008c000000000000020000040700026d9000a21d80155a37c18ace89106042e066353e31792ac0032ec02e03e9ed0402995bf000d93c00001d3b0000011400000000000000000000020000038c00021740008f31c01419af019bd3b813aa57a0924c18429788ed071419740b5212700a1540400493790000e52c00000d200000000000000000000000000000100000208000134f0004e4ec00a0a9000b7a0b407b84d5032278880c5201101ccd278026a5ee001c0f880009fea00001764000000f00000000000000100000208000134f0004e4ec00a0a9000b7a0b407b84d5032278880c5201101ccd278026a5ee001c0f880009fea00001764000000f0000000000000000000000000000030000050c0002a4800099c680117b270110c538093f5e902d64a9007debae00c14bdc009c64c0003cc48000097a0000006400000000000000000000000000002400003d80001ece40067c4400aacc00094565c046d76e012f201602d544f403b4afa00285340000cfae00001a6c000000e000000000000000000000000000004000007e8000414c000d5b48014bfcc010d22d8077cd1e01df347804348b60052ff3000356d20001053000001fa0000001000000000000000000000000000003000004a600024368007acb800d01c140bd1c9205f7b3f81b27cf10454babc060c79300464cd800182d4000034a8000001e000000000000000000000000000018000022ac000f125002d260c043c723037058ac1916fd506847db80f59901013f7a1400d9d6e00046cc0000092a0000005000000000000000000000000000001c000029300013fe8004573b007a9310075633503f275101360a6b0362d7440548ba800464f14001c80800004bc8000003700000000000000000000000000000b00000f8800071280016d5a002557b702127d2810978d204c241dc0c815de01270b5000e8fb10005a1000000e54000000a000000000000000000000000000000000000040000058000027aa0008058800d610c00c53fb8067bf3801f72ef8057340a0086b028006e3480002ba68000070e0000005000000000000000000000040000058000027aa0008058800d610c00c53fb8067bf3801f72ef8057340a0086b028006e3480002ba68000070e000000500000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nw21 : advance nt21 v20 = v21 := by
  apply checkpointCorrect nt21 v20 _ _ _ _ _ 24 19 ng21 (by decide)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
theorem ne21 : entry ar21 = v21 := (nextEntry nt21 _ _ _ ne20 ng21 nr21).trans nw21
def nt22 : Slice := (.branch 358 (.branch 164 (.branch 77 (.leaf 24 b2200) (.branch 53 (.leaf 24 b2201) (.leaf 29 b2202))) (.branch 87 (.leaf 29 b2203) (.branch 58 (.leaf 27 b2204) (.leaf 31 b2205)))) (.branch 194 (.branch 83 (.leaf 24 b2206) (.branch 59 (.leaf 31 b2207) (.leaf 28 b2208))) (.branch 111 (.branch 60 (.leaf 29 b2209) (.leaf 31 b2210)) (.branch 51 (.leaf 24 b2211) (.leaf 27 b2212)))))
def ng22 : nt22.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr22 : nt22.rows = rowGraph layer22 := nt22.actual
def ar22 := levelValue (rowGraph layer22) ar21
def v22 := advance nt22 v21
theorem ne22 : entry ar22 = v22 := nextEntry nt22 _ _ _ ne21 ng22 nr22
def nt23 : Slice := (.branch 269 (.branch 131 (.branch 48 (.leaf 24 b2300) (.leaf 24 b2301)) (.branch 83 (.leaf 25 b2302) (.branch 58 (.leaf 31 b2303) (.leaf 27 b2304)))) (.branch 138 (.branch 80 (.leaf 26 b2305) (.branch 54 (.leaf 27 b2306) (.leaf 27 b2307))) (.branch 58 (.leaf 30 b2308) (.branch 28 (.leaf 23 b2309) (.leaf 5 b2310)))))
def ng23 : nt23.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr23 : nt23.rows = rowGraph layer23 := nt23.actual
def ar23 := levelValue (rowGraph layer23) ar22
def v23 := advance nt23 v22
theorem ne23 : entry ar23 = v23 := nextEntry nt23 _ _ _ ne22 ng23 nr23
def nt24 : Slice := (.branch 195 (.branch 95 (.branch 45 (.leaf 22 b2400) (.leaf 23 b2401)) (.branch 50 (.leaf 24 b2402) (.leaf 26 b2403))) (.branch 100 (.branch 52 (.leaf 30 b2404) (.leaf 22 b2405)) (.branch 48 (.leaf 25 b2406) (.leaf 23 b2407))))
def ng24 : nt24.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr24 : nt24.rows = rowGraph layer24 := nt24.actual
def ar24 := levelValue (rowGraph layer24) ar23
def v24 := point 195 19 35 8 0x969508081818942121939291909006068f8e0b0b1b1b8d8c8c348b8a89883838875656868584838281807f7f0e7e1d7d7c7b7a793b787759765e7574737271706f6e6d6c366b6a69686766653e64635b626144605f5e5e5d5c495c5b5a5a595857565554535251504f4d4e4d4c404b4a494847464544434241403f3e3d3c3b3a3938373635343332312f302f2e2d2c2b2a292827262524232221201f1e1d1c1c1b1a19181716151514141413131211100f0e0d0c0b0a09080706050504040303020100 0x580000055a80001c59c00044fb0a0058d6688041ba3c401d632ec108314a51e17303f61029eaa7480302f4057022a78d9e00f19db78003c54aa00007d71a0000071a80000001e00000000000000000000000000c000000f340000600000010d2300018aed28014d06cec0aa670d58368363e10b0dd9da816c8b7e281d9c1341017d2cf0600b7b7ea40032277c000070bb9000006d4b0000001ea000000000000000020000002c9000013a2c0003d398000635e0e005c60e0c034363ad8129dc60c844720ced8a3c3a8960ff01bd9010013c5280a292b49803f08e46000e1a6ac0001a882c0000163000000005a0000000000000000000000000180000020700000d71c0002701f0003ab6bf003281fb301a4d53ec088f926e81c41500583b2733bb04dca8a6003ef35f3401e4401f000828f7600011e6e2000010aec000000460000000000000000040000005a000002739800077f4b000be194600abc154005db490a81fe5a51c06e0635fe0f0b6278c14ab17f881171affe008b746ba0026d96a0000576460000052c700000015e000000000000000000000000000000000000000000040000005c8000022ce000053c78000617588003cc00600158d5cb00480d2b200901a56400ac6ae580079800c00030bac40000a78f0000011670000000b90000000020000000000000000000000000a000000dae000058554000f6a7780162339e0120428e408c8431302a3739d407e5bcc310eacc585010b04ab100b4fc7d780460ef29000e796f000016daac00000e1e00000002300000000000000000000000002000000307000013f42000366d140049d5d5803713952017f6e94c064c133281047d34001a02b48c0197dcd3200f02b2380051d2db8000f262f000015f68000000ce40000000200000000000000000000000010800001091000056d72000cd54d400fd011080af8f0da847a82103119afb7a82a04343a03ca32acc834051340019a6036a006dbedd8000e6bf500000c6cf0000002e60000000000000000000000000a000000f7a00006f61800154f3400211061601cbdb9d00edd35bf44bc635208f205efc01e5ac5b1625e6faa941ccabdfe00ccd919800321e3cc0006178bc00004e520000001120000000000000000000000000000000001300000184000008f6500016c803001d87a8701567ec000926fa348260fe3e0061a466d209ad86cc80965c3abc05768e9d001d4027a0005493ac000076dcc0000043300000000a00000000000000000000000009000000b54000041bd2000a4679c00d269a700973ad8e04069164e10c1c2f002b37d7640452d9fc204408553c0282b086400dae9e6000285335000039c5a00000213800000005000000000000000006000000998000047228000e1eaf0016b60e801448946c0a9e1105035c56aa50a747be66140d389c81786b12d8108beefc006b9d1640017cb410000295f0000001d6600000005a00000000000000000000000001000000258000017bb40006112a000c18ad100d19199e083c21b5c322297348bd352b201bf53495c295e4fa2825d8d38f014e1f075006aab10800127148800018cc7000000d5c00000001e00000000000000007800000b1400004c066000df1c34014b021001106e41208390ffa4268df60c46f9fc1708c872914f0dd89747e09390648c0390aba5800c05c6000013ebfa00000d6e400000026800000000000000000000000014000001e180000e34b0002eb22e004e26ce0048a0f9e02777e0720ced7222e297826b7851b709d70622710d60466cc75601d1942b400683d608000b6b6900000822400000018c00000000000000001000000230000014d88000504cb000966e73009890e96059935edc1fc4c33d86fb6d9b30f67f9a5e155a140141265353c8099fd2f7002eff3d40007d6b280000a43a00000056e00000000c00000000000000000000000000000000018000001bd400009cff000187ac0001fbe44601768efb40a5d8a1802d8977ec07e1d97300dcd4ce740f1f43d480a1cb957003f42004000d7f9fc00016799800000ee80000000280000000000000000100000017900000a996000211db800353894803068bff01a5c735408dc2b8dc1dc5070c83e6ab971050a686d603eb25e6c01c32f1c0006e56110000d3eda00000a61c00000023000000000000000000000000000000000008000000e20000066f200012b6b0001a610b00140f7b8008c64692024b3b43805daab810092ced0e008c6469200503dee0001a610b00004adac0000066f200000038800000000800000000000000002000000388000019bc80004adac00069842c00503dee0023191a48092ced0e0176aae04024b3b438023191a480140f7b800069842c00012b6b0000019bc8000000e200000000200000000000000000000000000000000056000004f5400018d170003938210045ef93803116270414c53c30057482dce0e711c73e1825fab50193f202e010169d7b005f637980012ed52c0001b9c0000000d05000000000000000000000000000000000060000007d20000332d000094b23800e1633800c3532880661a884c212843b306c6b11fc0df2ef7b211e1bc7540df1979180659df8700194b2ba000313d2000002638800000077000000000000000000000000198000018750000832aa00148907401b6afc901502626409a7f5c442bb6a78587b6d56ec0d9c66ad00edbea00e09ca9fc4403b7ff63000c01e5e00011b9ee000008774000000000000000000000000100000017800000b0300002487e7003eedc3203dcd40a424a6dcc90d97b5897336868d8e7cc40ba4cc184be1b8bce42a79070a65af60270a594400739d1900009ce3b0000044d60000000000000000000000000e00000133c0000864fc001a02000029f9930026bcd9a215a3b47907920b3ce9b0662af53de3d8d9a5a7e20ce053248ca002e966f8700f23a7c40029f50bc000353960000015dd000000000000000000000000010000001a500000dd9400034aaec0068f10d80772fce80513659902238178249105f8a7984e985b82929888c02b8610ab81c15486800aa134d600236395c0003a16a40000268680000006900000000000000000c0000012700000931f000216168003fcf3d8045c4e4002ddab09512a44b7344c2229014c42de0ca93dab23e913ec047fc0c0d90cfc04318c43000c60e6e00010afdc000007474000000000000000000000000040000008280000518780015c4f2002edb5f0037fa26bc276d4e7890ff00811494abe560c76f1b961561034b016d97f0940edbd6d2405a4c1ca4012bdd3b0001e740d000013d100000003480000000000000001c00000253a0000fabe8002f5682004ad8920043a9d1fe24f25bb04c9a4efd3abc46d1a561546a30689f8ca8cc7ab87e050427b3638014dec7120037ece7c00044e43800001bc0000000000000000000000000058000006e90000303ac0009a2a9801031be980f7f771c08e0844d6323d92714b2d33cff99374482923fe810822019b69bc116af7db0057ce025000ed53d40001294c0000007b30000000000000000000000000180000024d800011a360003b3d300066e15e0065aa9fc83ca2b0bd169c3d6ee55e5929c8d0ddf0529432c15dd138dad8f00b7d5c12803e5d47b800b3b5670000ebf70000006370000000000000000020000003a0000020e14000806e7800fe61ac0119f690c0ba2fcb9c4c274e0513b85304b342a37e2257d7af2d85cdf2fb283c0ecf12016c3d3ee004b9e81c0007b042000004fff0000000d200000000000000000000000000000000038000004080000174838003c8cb700526298e03f9120c41d20d7080822a0bb1166e5523e26337439827c47054818b09d68008bcff64001a0b91800023303800000f380000000000000000000000000300000041200001cf040005d173c009b89310091c1a780502753f81a8eef6e056039d678aac023260ce4445be094a31bf403d91e5a000dc3d4200017dc6c0000106c40000002d8000000000000000000000000000000000180000021800000e3cc0002a227c004069020037fa66201d3ca316097254b541e84c99283d64634904bc4b154037defda801799d8c800557fdf000094ca40000065ec00000011800000000000000006000000860000038f30000a889f00101a40800dfe9988074f28c5825c952d507a13264a0f5918d2412f12c5500df7bf6a005e6763200155ff7c0002532900000197b000000046000000000000000000000000000000000ca00000ccf000044ec3000a8dc4b00d92142c09e54c5bc44787d07920217cd82e9dbaf264a33e8a5447b59446828e54b6100d13dc6200225264c000272da800000d530000000000000000000000000000000005200000559a0001d5cc400493250005fcd49604742a1641f8dacebc88b76e0496f4fa9f4265b31c40278a08ee418a0ea3e808eb7048001c268620002b4b7800001a7700000004100000000000000002c000004740000221de0007028a200bc471e80b25e4ef86560e26e23df1b8288105f6941291c7a439b4b9ae60194459bf60e5a9f08c04cb907e000e127df000143df200000ba100000001b00000000000000001c000002be000014991800428bc7006dad422065c4837838748b45936852a3b4366bd3ba949b89170ceb604710b21763b705be77c0c01adf9f340040ecdb00004472100000157e0000000000000000000000000000000001e0000029bc00010b760002db7b5003f1c028030181aa415561a9585b0b22270edb1687e17dd688b41772e59380dd34f63004b7b65c000e04dd0000146ec800000c1200000001e0000000000000000000000001b00000232e0000d0aac0020e9f98029fc6d401da778f60c3a6d904309d43b10767662120b1e511a40a3b17df405aa19f6001d2afcd000524ad8000072ed40000041c80000000a000000000000000010000001ab00000ca1a000283ea0004005560037cefbb81c2dee350886ae37e1936e57a02de45c1183334d25202273b9be00d85f9b4002ec92f000050bf40000039d20000000b400000000000000000000000000000000258000024d98000b7da80019b6e7001de16a30138263fd077db72f81bc6c58483ee9000585702193484880a4d10235012d4009839cdc001498d5000012b3f0000004b6000000000000000000000000000000000460000053380001f70180054b06d0075a481005b7b279829d2fef38b92e20021f7dec21834dbfc9c43652266482179fbc400be896540024b0d4c00036ea98000020c600000005000000000000000000000000036000003cae00015bca80037926c0049408ab0360351441764f88ec621170028fca7d39e191fa39a418880ec780e6be2e0004ebbce6000ea4ade0001554b400000c7b00000001e00000000000000004c0000084400004332d000e94f8e019979fc818fd4fbc8e67d563b51660b3551fe064b6e833362cdb8aa6783131c7aac7e1a95369c808466d5d80167653c0001dc01000000fc5c000000228000000000000000420000069c000031a39800a04c8001074c2820f1d3daf083aaa79b2c123037294317d5393bcbec8f1a9f8f9f31676fc8440b9288290037df7a5c0093cb0b8000bfc330000064100000000d80000000000000004d000006e420002ec420008994b080ceba7290adcc63c8566887fc1a461e3744f9d199ff9721e2cecb2b51b7d08139c1b183733160f00d22eb5200193cbcc0001466500000049500000000000000000000000005000000819000042a74000f0bdd801bdd3f181cdfd73d11aa78aca698c7f29588650e3e393a5dbb153c318fbc4c161fd1c29ecd62080d77c34e0025cb64a00033e64c00001c998000000410000000000000000e0000011d4000074fab001578858020bbdbd41c275b858e5c8c98347a5b1428de168e651adfa279aa05134eea17b6bd7920a437a260027900f10004ce91400003ee40000000e48000000000000000000000000280000043680001f88b0006283a3009a40eb408628aa3c4504e93a95d76d465459a189688d0c20188b5a7bf85092f8536e048e769a40154779a40036b7178000456770000023a000000004c000000030000005f9000035be4000c7a9f4016da010816dd120b0d54d46de4b800aa3d09f2553c24d5b124d335c70b962c8fa76bc177ba22480736cc8c001357cea000195b3c00000d5780000001d000000000000000000000000038000005ff000030690000a8f6e0012ca55b012abc5d90af26d8143eaeb67b0df772db91f49aa04c2c096e2cc268e90340148bd0de006698e7b001197de400017d16800000d1400000001e000000000000000044000006828000307540009c4aec00ff667ec0e737e7f87a659c382723dd5cc7b324068cf02d2fcb920da5faf0d2dc8eae05a795d7c015938b4800298fc3000021d2c0000007bc00000000000000000000000000000000054000006478000258a300064dbe6008da0a30070c4af40356068500f6eb7ccc2c357cc084ea70f048563d72fc0391d9c5e016044ce4004a35d100007ab910000051860000000dc0000000000000000e0000011fc0000720fc00142797801d9f05101899c73e0c1fc8a403a60b88d8ae393ce51439cd658173c8153c10367f7b006a3a6c00018151fc0002bc46c0000212700000006e0000000000000000000000001200000172800009609a001a7fe780263110201ebb143a0e96f2eca439924fbcc276d23695d329205184eb5fbc107803dd4068bc4960016f8e7d000281c8600001cd70000000590000000000000000000000000300000056880002b6ae0009125e200f258d180dfe5d45079e3a49528a9f8568881a8e679209ee9f9983829b9a1458d41da0a6fb26180322b03a8008424c70000aadea0000059000000000c0000000020000004c0000031b10000d23d9801b0c73201e320cd81392b24a07b2122b11e27d51d34a9b3d78074c9908f472a0f985845073d4e0188bcf3e004d727d00007a095000004f660000000de0000000000000000000000000400000067a00003456c000b8d9f801505815015b09cc40d77fc29053821b0894985c6783415b59d4541f33210559637ab8357873f3013ac600c003fc6bd400065d6c00000415d0000000aa000000000000000030000004aa000023e6200078a2bc00d1273f00ce0e83e07a67dcc22d6e74060abc32e529a0099ac328335b8a427269fd2417710c6a0084a76150019f77c60002854b00000195d80000004100000000400000077c000044400001097e60020a5564023ed232c178e98458992680ab276ea84fc67e7de4bcaee6c1958b9eb7236079f6ef3802f82dc5400a540418001215f800000d3bc0000002a8000000000000000000000000040000007e4000042fc8000e83c90018d05ba01742f3b40cc381a40445350400e47e874e1e2dd8cec284f4320021a83ee8011273aaa0051f9600000d704b8000115dd00000091a000000014000000000000000030000005b400002e24000097efe000f6974700db9e51e072a4bb64248e8d02874c7ad9b0ec5df28e12f52f1ec0f4309ab8078767b30022fa22c000599990000071a30000003ac000000008000000008000000fc8000085f90001d07920031a0b7402e85e76819870348088a6a0801c8fd0e9c3c5bb19d8509e8640043507dd00224e755400a3f2c00001ae097000022bba000001234000000028000000000000000000000000000000000500000059800001f7e40004f7d000068ffdc804f3d1fc0240fdf6c0a3ca5c141d8fab14036a6e6980406165ba02f7a9c180152f65b80056521a0000b5bce00000a4c00000002a80000000000000000600000081c000035c700009c07c000eadafc00ca07ecc069354fb0223e49ba0710540160ec9cceec1372a29800fbcd7cd00791007c0020a3dd8000479b88000042bb0000001180000000000000000000000000600000083800003b9d8000c66578015dadcd016237e660d86d0e9451f13d0c13795e37a2e97f475445a517b9c3fdcfb7c022c08a6f00a9c048c001a6e6380001c30d80000089b0000000000000000000000000000000001b0000019fe00008957c0015034e801b1a639013d9a28808a366c8024b6943506082beee09d11dbe809c4a73fc05c4796b001e991ac00052d3a200005fe20000001fb8000000000000000000000000000000000300000039400001703e00043d3500068875f805b12b7502f0986fa0ecf82bb02e26c2790593edf9506a40692c04c3c13c801fb0ca80007257aa0000c88be000008c300000001900000000000000000400000096c000064b18001b9c3b003b8f2c404616eaa02ffd6c4b13e6d721a51e419356d3455ac2d55c70d63156ec25190d057821004988260400e1792b00014fd5d00000c6e40000001e00000000000000001100000192a0000bbed00026e7760042a71430407615c8251fe5e64d26495632ea03df8b67fae89fc90fe437747c2bc1d203f24c0510120288a20029dda7c00029945000000bcf0000000000000000000000000300000042900001ff3600070285000ce661000d78596d0862a68143354055a8c45771639d7f848a12c567435628f73556816823509006f2922400118000e00012d928000005ce800000000000000000000000030000003d100001aabb00055b3120090f510808bbef54850ad26431cc010a6c66e3cfd3ce85a34a41494ae84d11fb27a9a095c6423002bdac1100068da9500006b39c000001f60000000000000000000000000180000022180000f1a10002f14ae004bf31d80457d8dd0261b147f8cef8d87c2c3764c425f7e50950815eb6b286bd914020356fcdc400eda75cc0021a0330000207210000008e6000000000000000000000000020000003d20000239480008d3f70011a02fb01379a17a0ca4089d4500c447a93be0b7433104ed0604c857683c4a3efcf582bb62eda00efcccb2002cca6b0000414650000025f800000005a0000000040000008900000590d00018531a0034bfbf803ea597882b5cfe6c12307618e4bab99e6cc5192c319412954711439356d80c4bc548c045451ef800d3652f000138ee400000b8100000001b80000000000000000000000004c000005de8000269ee00075899400bd907800aecf2f78606f56a120a5e28826dd5f5458e5d141389287d16e40e70d0c5a068d9795c01a113660003348c80000296e40000009080000000000000000000000000200000045800002bfe0000c020a001a8cde4020846d001755be7c8a28d4b092bd05230a761148188c6bde0570cec9b970081f6954602f632fcc00961c6a8000e7531000008e480000001680000000000000000300000056800002f6cc000b71590016a2747018fbb7cc1036375986617bdd718c91a3c53bba2878458e2be7605061011182ac90efe00cafe1b4001e827b00001f3d800000091d000000000000000000000000010000001e90000120c60004aa850009cd1e980b63da0707ba239ce32a46c300cc7c39e4a01b878e33234bedcc306484c901c207c148097b9119001bd34a600027e3a8000016fc8000000370000000000000000180000025e0000132d8000459cbc00825df700886f68e853c37d261f1276a8a714b4805cff5f691e162833f1f12a7500fe093bee008028be7098005b35930000570ce0000017b000000000000000001000000204000013d5800056072000bfdb4100f00a1640b1b4cfd85051e04a968b415ab3f51a19be6f144cd6c7874e59f84f047d3501e34e534006544fec000a7fc300000727100000015000000000000000000000000017000001c020000b8db00022ad5f003687a86030b84ce419f9de104881442339bc09ab68388fb55784768a9e2436b1a5db0187a7770006043bb2000bb97340000968400000020d000000000000000000000000008000000f80000099ca00029f24c005d60270073cef5d0549e4dc025b91b930a78641df1d355e59f332202cce3789592042487592880df4b9a2002e4ed460004a9cc800002fcf00000007d0000000000000000500000060a800027c220007716ea00bb9f6880a91b9c285bd3a9a41efc033ca69a1ca638e460f1e59370f4af7105fa6f90083d6bbd80256f67c8005728b100005740200000191c0000000000000000000000000c0000014f00000b8730002c4b910056d7f1e05efa4dc03d3949f89810b8d8a5e1b48192e6bfcc18d6249ad0c150b1842e0c15c2a0a0406aeea000ba633c8001064480000093440000001540000000080000011800000bbda00035ca54007c761380a0df92607bb92d3a3adb543511b3193ab3653fa44a6a4498de683147aa1c63d1991002d48d80300b8d4266001813bec000157e480000057d0000000000000000040000009500000693e0001f5dcc004a851b00614867104a34836b225a98ed89ddb565b1c66b2cb23335afd43393f8dfe826d0e4be40f5e4a2300356f67d0005c032a0000412b8000000c8000000000000000000000000008000000c20000064ce00017f13c002fe6b94036e9857826029a2e1066c662a47d4416ecc8d9ae7e965962e3f190524756112fac2c006f2e0c20018bbe7e0002b53c800001e848000000578000000010000001c80000109c80004501c800943c6400b4484ea0835bfb283b614f2110fbcaef5319481e505c343c8f06c0ac6ec84dfea1320216131dc007f50220000f420e00000c3f90000002bc000000000000000000000000030000004a600002333400074151000c5a94d00bf6ea9606faab2ec287d5e01893f1555815446ac721e6fecb781a7ebc4200d845e52003cf725400089deac0000830d800000230000000000000000000000000008000000e6000007dee0001dd4c80039d972003f2db6f0292d5dfc1091487f042f85f958aac7686011143462010e3da2480a0d5cb880373731b000a3ad7a0000eaf1c0000086900000001400000000200000039800001f7b800077532000e765c800fcb6dbc0a4b577f0424521fc10be17e562ab1da1804450d1880438f68920283572e200dcdcc6c0028eb5e80003abc70000021a4000000050000000000000000000000000000000000300000041300001a1540004827700065492e404ea8b7002395a26009ad5f35219c1cf43c2a2c5b8982a3b525d019611662008d42a94001abfdb800027bae0000017de00000003c000000000000000060000008d000003e378000bdeca80124e9d200f881d6607a18d91c23dbb4328668288b70b34ffacc0bec5353007912848002c2eb560008b5f660000d5c000000083780000001500000000000000000000000000000000009000000bc4000049af0000cabc70011f990500e54464606be426cc1ecd794a05674368c09546695609d048c5806263c5b00235243f0006d09d60000a2b100000060e00000000f00000000000000000000000009000000abf00003dda80009d26bc00ce5c9200984b8ae0422b98b01156c5eac2c3cb77f8447404ff03f3aa42a021c5ca8c009dfc9400017038b00001674a000000624000000000000000000000000120000017880000935e00019578e0023f320a01ca88c8c0d7c84d983d9af2940ace86d1812a8cd2ac13a0918b00c4c78b60046a487e000da13ac00014562000000c1c00000001e00000000000000000000000010000001b460000d9f3c002eb50280512c38804e80dae42cb80d168f877a786b597598c4739651ef89afdf07a47eebe64203d5a5b9801087654000240b7f0000215a68000008ca0000000000000000000000000380000059e00002c59a000991604010ddeb7010a2c32f09b7d1d4637c6e9888c903ecf69cc379cfc29ea6aff8268b122a015e0f01d0075d44710015fe1580002096d0000013a8800000032000000000000000020000003328000192ff00056eb9c00991348c0964e95c856e13fd11e8da75c86a8c8e8a4e7ecdad7939f0f5d510417a6ec07fb8994c023284ae0004ee76d00004bc580000014e80000000000000000000000006e0000090ac0003c6c5800b1de59010c6ca4e0e2a114c070eced82a24afb7ae674918d2cc1b9dcd94e0ad96b289de4a564040c7de0800e95e798001a01e20000130cb0000003c600000000000000000000000015000001e420000dc9c8002c150f804877016043420c4a25607d108ce7c50f3ad45d937a65db0500092d8011fc860b226f84b888b6a0192980720049f47440006b02d800003e530000000960000000000000000b8000010f000007dee400198c2c802a5dd83027502b01159559f1c740793be184cd0ada330fbc93042ebc044e35ba2c3c81988eae5006c7b36b000e9963a0000d59d8000003798000000000000000020000005640000408d800137afd002ddc42003b00aaf82ca101a914cffa1b562a42e20f2dd5d1a2e574879c530006ced927170222413ab21d0805d92672000f5632a00013d0d400000a574000000168000000010000002d8000023784000b1206001ab6ff4022d642e41a5753b3cc1435eb0b73aca0d49f92820b52414ec1fd4fec5c490ede230d806412a348017940e70002d2152800024b6800000087c000000000000000010000002b500001f820000926414014898bd818e2eb191171e93e676374df2df0bd09d751eb5651487e8acece8c6475a00584e4af28208a3ebc00698daa0000a9cbbc0000705500000014100000000000000000000000007000000a3400004bce6000f9ece001ac7d4501a1ef1e40f50fa418596484af94b2211f7b11b1f2cb4a9a5779047cce75942ac45e4980f2224f8002f977d80004a62ac00002f4f80000007d0000000020000004c4000035848000fa28c00242ee2c02dedcb9022194ce78f6a1876d458060d4cc586199a16209851b18c51201710f19cfe606d1b389001848f4c8002b32bd00001ffc20000006900000000000000000000000000e0000018100000b3d480022cac80035f5bec02eb0d5381816c3fe87b94c68e19375748c34e319950470c2a2c83c39aa5c01f52eb640098fb1b4001995ba0000219b40000011da0000000280000000080000012c00000bdda0003089500060c5688068c8ccf041e10dae19114b9a45e9a95900dfa9a4ae14af27d1412ec69c780a70f83a803555884000938a440000c6638000006ae00000000f0000000000000000000000000c000000ed800005e0400010c82800191b1f4815698fcf0af36f742375a5b248af878f9695ebf64781b6fbaa54152000b6c09ace1538027d716b00053c04e00004b8300000013b0000000000000000000000000180000023c00001113f0003a9e0a00686d890068e87ff03e8d8d0716dc4c51c539027674c0f7ef8891a298c991038160120936542a4031eb8e800097b7ee0000e8a4c000009400000000190000000010000001f80000129d40004d261000a4874000c5abaa008d6ea3ec3e4f303c1138f3e99302ee93b6553b5935c5e6830af0401ede61019bea24c005c0abb8000a59b2000007cfd0000001a40000000000000000000000000000000000600000075800002f5480008ad84000d5b18a00baff4cc061a1a6a81f4f8349064520c340c9fc63080fea5a7400c5f7cde005bfbbf200182bae0000343e60000030b40000000d2000000000000000018000001d600000bd5200022b61000356c62802ebfd330186869aa07d3e0d241914830d0327f18c203fa969d00317df378016feefc80060aeb80000d0f9800000c2d0000000348000000000000000000000000140000025780001470d0004b066e008a4a91008df6fa3856891a73209556cfa7bfca96312cadd2de1cf8f29ae1c02da406108a1cff005b5d5d600113569500019403a00000eb54000000228000000010000002d8000020b780009308f8013e02400174ed2740ff3b12906abf587d9c08da3674aed5c55e7f791086088959abf85a0cda3b0231e35a20079a5dc8000d2c668000097780000001da000000000000000000000000050000007d200003e8b0000dc38d801907cb9019d4703a100a04d90636f3a21988a8a4bc3e40eb1ec653b6ad2868329f44042332c95018e348b60052beb1800087d1a0000059b00000000f0000000004000000888000058810001825520034a0be003f716ee02d246a8b13c328a1a575136f20f65048f69bc0862351fa750c0a1655e62140960eb40802332749000427ab4000034674000000b5800000000000000000000000010000001c200000e2b5000301a9c005244f8004e8f92802c9d0f020fa7c895437782ebf07cfc6f600b27165f309f1300080562e25c401b2be4b0004a8ce5000063b9000000358c000000078000000010000002440000167f40005af6e000b4f43d00c5adcf007f02ef78321d45050c744dfc01f8cc1a3e32e3fda1433a4d8090202b82da00bcf8f3e00265874c0003dfa580000295e0000000780000000000000000200000038400001c56a00060353800a489f0009d1f2500593a1e041f4f912a86ef05d7e0f9f8dec0164e2cbe613e2600100ac5c4b8803657c960009519ca0000c7720000006b180000000f000000000000000000000000008000000d2000006dc4000193650002fe55e0033cf600021eaee7c0df68cf783b24bbe80a2bad2f9122ca1bb614e1815640f192ad68069f9c50001a927d4000373810000031d28000000d200000000000000000c00000118000007fbd00019a1da002abe07c028cfdcb817b8375708b6fd28821167ef2851e4835a0841457340898e04f405abd4810024a8aa0800892e5c00010e5c800000ec900000003e8000000010000001a400000db88000326ca0005fcabc00679ec00043d5dcf81bed19ef0764977d014575a5f224594376c29c302ac81e3255ad00d3f38a0003524fa80006e7020000063a50000001a40000000000000000000000000100000019a00000cf180002f436000598489005f03c9203b4f728c166b2c1f853686b280bfdf3b4a10f71f5b80e7fdfb20073b4b0b001fbbc760004539ac00003e6b8000000f5000000000000000000000000030000004ab000023f3e00078c5e800ce037480c2ecbf706be3b720240d164007659b4350efe1dda612a8f137e0e01b7004062048ad80178c3a80002cf65400002375800000079800000000000000000000000008000000e8800007a630001b339400303202c02e9bd0c819ffe15008a88fdb21c190d97437fad3ff0443b5a140320c68ea0155f497400503fac000095f680000074200000001880000000000000000000000000200000037000001dad800070eaa000d9b6c800e67fc9008cca1338332342fd0b3c38e361808b76401f218d0b817fd250b00aa070d60028d4c440004cf45000003b350000000c4000000000000000000000000070000009f0000044754000cb9e40013193c700fcc805c079799ef022f8314286206b8ff0a7de9f7e0ae41e96406b61c588025d2ddb000726fbc0000a765c0000061f80000000f0000000000000000000000000000000002d00000338a00013483c0034193c00497817303a99ca521bb90b7547ff2e36216d12c74c28583e69e2bd086a841c95cb2680ac4213b00230c95400037237c0000223800000005500000000000000003c00000556000025b7000075181000ba84de00a63e0dc857524db11be0d3d9657fb1c374ac560f570d025dc3c09811358e040d8dcec00f33f0b8001c58df000015df400000049c0000000000000000000000000000000008c000008c68000313b900080f19000b3df21008ff9b0b84529610c147a75ed03ca21fca07089fde5081e8363205b530e900259d1ce80088097d0000f1d4f00000aca80000001f4000000000000000050000006a800003110c000a509d00122849a01215cd280ab150d043dca84150dd760e711ee55c4542aade1c3823cfd3858119f3f09004ca3f78000a67178000096338000002530000000000000000000000000500000061b0000291380007eb68800cd076800bc3f3c0066ec5436227f2eb5c732d941d8f07a241a137f67c6c0f6bbb264072d06a7001d9992b0003d24a4000034a70000000c80000000000000000000000000000000000e80000101a00005d0a0000f1e1080147588f80f9d762c070ab36521ed3b1a3c52e9f7200892ebac808a3e1450052f30e1401c7d6348005408630000779a00000043d40000000a000000000000000008000000be800005a3700012cc3500202c12c01ebfd3b0113f53d005d7c0a441367d4484279ea6638315a1447024c6054100fd0b582003b2d03c0006ce8780000521b00000010c0000000000000000000000001d0000020340000ba140001e3c210028eb11f01f3aec580e1566ca43da763478a5d3ee401125d75901147c28a00a5e61c28038fac69000a810c60000ef3400000087a8000000140000000000000000000000000000000000400000049000001ce0800053ed280080ba160070af30203b10838413176ec483de8e17207eb330980a31958400821dae8003e634de001106512000267fd4000025e88000000af0000000000000000100000012400000738200014fb4a00202e85801c2bcc080ec420e104c5dbb120f7a385c81faccc26028c65610020876ba000f98d37800441944800099ff50000097a20000002bc0000000000000000000000000000000000c00000127800007d8c000163fae001f7b21401880b5400b1c1ee70309172780823e9a000d75240d00d9e3c58008439e70002e593740008d0ce80000d1c90000007e20000000140000000000000000200000032e000016ddc00045234800682d5f0055de7fc028f324a00bb092d70208fa680037a3b750039f6485c024178f1000cf2403000283a1600003cf78000002548000000060000000000000000000000000180000022900000fb3a0003229fc0052adc4804d2efb702b2d5c3c0ef34da6834109be10723e6f7009c7fd5a0082fa31940407f3f500119244100026412c00002291c000000888000000000000000000000000180000023400000f2b00002cef2200443e53403aa38ac81e2e47f6099836f7a1e872f6c43cbafed204aa84bab037665fa8017df58180059d9c30000a6c49000007f0c0000001a400000000000000000000000006000000834000038748000ac66800112ddca00fb1c6b808ae76db0300013150a849e934177274c8420f88fbe81cae2c4800ee78f6a0045da350000a746000000ab2100000031e0000000000000000000000000600000079a00003000000086918000c5769400a6836760553386ac1b41b1f08586eced40b645bf140ece09a080be96783005bdbf52001913be0000385dc8000036a58000000f500000000000000000000000000000000001000000172000008b3800014f1e000185d62000f3001800563572c012034ac802406959002b1ab96001e60030000c2eb1000029e3c00000459c0000002e400000000800000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nw24 : advance nt24 v23 = v24 := by
  apply checkpointCorrect nt24 v23 _ _ _ _ _ 24 9 ng24 (by decide)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
theorem ne24 : entry ar24 = v24 := (nextEntry nt24 _ _ _ ne23 ng24 nr24).trans nw24
def nt25 : Slice := (.branch 133 (.branch 69 (.leaf 22 b2500) (.branch 47 (.leaf 25 b2501) (.leaf 22 b2502))) (.branch 64 (.leaf 26 b2503) (.branch 38 (.leaf 21 b2504) (.leaf 17 b2505))))
def ng25 : nt25.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr25 : nt25.rows = rowGraph layer25 := nt25.actual
def ar25 := levelValue (rowGraph layer25) ar24
def v25 := advance nt25 v24
theorem ne25 : entry ar25 = v25 := nextEntry nt25 _ _ _ ne24 ng25 nr25
def nt26 : Slice := (.branch 84 (.branch 40 (.leaf 20 b2600) (.leaf 20 b2601)) (.branch 44 (.leaf 22 b2602) (.branch 22 (.leaf 21 b2603) (.leaf 1 b2604))))
def ng26 : nt26.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr26 : nt26.rows = rowGraph layer26 := nt26.actual
def ar26 := levelValue (rowGraph layer26) ar25
def v26 := advance nt26 v25
theorem ne26 : entry ar26 = v26 := nextEntry nt26 _ _ _ ne25 ng26 nr26
def nt27 : Slice := (.branch 51 (.leaf 19 b2700) (.branch 32 (.leaf 21 b2701) (.leaf 11 b2702)))
def ng27 : nt27.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr27 : nt27.rows = rowGraph layer27 := nt27.actual
def ar27 := levelValue (rowGraph layer27) ar26
def v27 := point 51 21 40 6 0x1a041279a69648e252181f59e74e71b41a6585d65544d244f40f38d30b289207185103082040 0xa000000083e00000201df000036da6100030cdeaa0018eb856f007c002ad201861e2fba0319a65c6d041ff19f6d0398b066ef020a975dfb00be12a41c002b1f72530005d9fc20000071e3b20000045d6500000011df00000000140000000000000000000300000002df000000e699000020a6a90002737d20001b868b0700c055123e0367338b6c0a401f446714d031d9501c9dd9f3771a900ee360107afc9ead06b6b1585701bee0b4f60046fb6ce500066e730600004c15c4000001774a00000001ea0000000000000000000000000000110000000eab000003c70f00006d9f9000067836590037d51b82012340628b03b7c16c6207c7c1b22d0a8d985b7f094fadd8ed055201a5e401f1488add0071353848000f705d5800012ee69400000bbdaa00000030b600000000370000000000000000000d0000000e2700000490370000a2fe84000bbf2445007bfc1b01031ddbddd70cbbf969cf21e25a12f53b90ff62d14595fc383635ef697ef11b7dbedcaf090ed4fccd01e05db18f003bf374320004383593000026896c000000936a000000009a0000000000000000001200000012f9000005e8710000cbc9a4000e3183fc0090e9e29a0386c103510df450888a23f672db553d3798fde54538af216d33e9e4cab0199976074a08298b93ef01a340676a0032c2567d000379643f00001ef45700000073f300000000770000000000000000000a0000000998000002e15100006348f800070a1c040049bda6b601d84f57ff078054732c13d44eaf56228fed81a327f6f1fe361ea0ae90ce0f6e3b3d3f05071929c5010803140d0020b1d37a00024a54a8000014e7f4000000505f00000000550000000000000000000e0000000d06000003c4c500007d1fff00088d51af00567a385c02175f2fee0839e94454150c196d66238181937427b8e973f31d7093f18f0e56d57544048462bb2b00e57c6624001b88f7aa0001df911d000010a8e90000003ea30000000041000000000300000003da0000016f10000039a5500004927db900341a1e3001644cbf7705f816a2031085d7cbd01e09ba9621242a4707211cd82ba9c00f1f7df6cf052057892a0117bcd2da0023e8236c00029836fc00001839dd0000005df80000000062000000000000000000000000000014000000118d0000050d1d0000a90d37000bc2baa1007a43f0470311f694d30ca7861b32222f3766f93d38b5f69648e978ea84397a6d419d1d9bd34a2809bceae99901f81ecc94003b0946f30003a103bd0000191b57000000330a00000000000000000000000000000900000008a0000002b65f000062e06000077642100053d2fcd3024477a7b00a0c99fa101d2e1f800f383fdc392c4858c3f2c53df4a0b7c322ff6918fe0ccf4eb2c602f387be370068c7a45c00082a45f6000051fb0a0000015552000000018100000000030000000347000001297a00002f181b0003e8c35a00300524a0016b387c9406e3dba1c616104233d12f50d8a894446977536242a81de6e52b75b14bf112b235f6e4052fa1c7be00e50b86cf0017364e4d000141ba24000007d17a0000000e9c00000000000000000000000000001d0000001ce4000008afa6000125593b001436c28b00cdd8df8405072a15b91412cb795a346c9f89255ad24288c968ff47ff1f50ea45a36329387b3fcc0da5cb16c002dac82e91005c5dfd3c0006959cf200003cafcb000000e8f900000000f50000000000000000000a00000009a2000002e4e2000063e9a8000711c55600495f7eb801cd60a9e5071f38e4fe121dc9a1351e1c7c057120f4c5313b17c7ce5eb10b4049ea320371abf89400aa889e5e00140e5a7f000159337d00000bfbad0000002dc800000000320000000000000000005f00000047fe00001209d40002110cdd00202979b5012157b8cf0634977efa158a10eaf930567b9673470748d80144a22082282b714671dc11c7a38bde04976e494300b7fa239e00105ea4660000bef625000003b386000000052b000000000000000000000000000017000000157b00000674f00000dd80df000f7e9fdb009ed1f80903dc828c000f2cb1c3d426a0465b0d40b185b53f47dbf1b5b434faa4bec719c2127cbf08229480aa01a0293e33003271cd9a00037886ed00001f2b550000007623000000007d0000000001000000019e000000c61e000027a70f0003f93a410038e948b401e89314800a4d6bdb88241ece249853fdba65fa83198d47fe89f7d0486261a3eb1bf82e032075d20e2d59c51202c63e4080005473c29f0005b379060000322d6a000000b9ad00000000bd00000000030000000443000001c8270000508b1000073021fa005c6d132d02cd34fa720dc03e88d62c11a252b55e23083bf887a215f6548464cfa3e4575567c56b268f05711a0b3115b57e021339a933003c361a330003e631c500002125a500000077740000000078000000000a0000000c24000004648c0000aee2cd000def640600a17f015b046fb9d56b13c585359d39713eba676eaeb90bc88e9f20dd647af3be4dad4664d1773e1a56dce0260644ef0b3700e8f34a3f00134f0a0a0000d27663000003d02700000004f200000000000000000000000000000900000008d0000002cd82000066cbe90007c90229005794287b025dbd67aa0a701326701e09e24ced392001557a482aceb8b43c7b1b18fb2158a266a80be55e343302abbe6c33005c80c57700070bce2800004555240000011ba4000000013b0000000003000000037e0000014bfc0000368adf0004a79740003a1db37d01b8b8575a08405ac2a919a513f3a7347d25b514474a7f98fd404d621994264756e4be0ed3a4b30803a53e13f7008bfd9f68000c085b0f000088f7820000029ff900000003b10000000000000000000000000000090000000a4000000351ea0000746f4900081c7df30051d67c3d01f3d01182078bd743eb130083ee791fb94a1a3b2367a0ca961a69b47d060d1091ec7e04363876cb00dc393c76001b4696bc0001ea103e00001178cd00000042b000000000450000000006000000071e0000026c3a000059545e0006870e5c0044ded14601b67386b706e137642c11f490500e1eff167c3523b2ce5c7d1b6f47c38c0df4bbd82f049e78f5ba00f775fcaf001f54441300023dc68c000014c96f000000505d000000005400000000000000000000000000000a00000007e70000022d6d00004786fd0004e98ee500324095c7013b91dcbe04eb728d3f0cbfd97c6515b30c649418537eb6a411de8ab81e087aeee8c00288ecf13c007549a5d9000c0550410000a131c6000003964f00000005be000000000000000000000000000001000000011100000060f200000fd34400015e57ed00117ed8a700886fcba502a0af323b08614cc9cb1184f943a318262ad01315ecef6fdd0d0188fc8f04f5293c53012e633401002b1fe35700037145d80000235a0a00000096c300000000af0000000000000000000a0000000a2c00000353e900007c208700096f54d100691edaed02c7e29b050be7499f0921079110163c4e6d17c248f2db72bc3a6f0905b41ec08099770a75675554023c6a72270049ad4e4a000556a4ba00003208b0000000c3c600000000d20000000001000000014e0000008a6100001941f000026356960021041931011586aaed05c53c739a13f6262c8b2d9035bf5d451793231d45928c970f2e2ae635cb13df9aeeac0567c044e300e431ea1f001565b26d00010737a7000005627d00000007ec00000000000000000000000000000300000003410000011f8400002c901e000399eb26002a648078012c9c48210535d7bf5f0ed5b649c01b88faf84f21981489b51af9fb5e2b0e2c9b595304cdcb206c0106275a930021c030cd000275fba80000176b3a0000005e2300000000690000000000000000000c0000000ae100000335e800006e79260007d083040050f90e2801fa8af5ff07bd365315135ab2f8791f5a710d242110a66fd416a2648d6609f08b8cb802bc9c23d00074673ffa000af8461b00008780bb000002c7ff000000041700000000000000000000000000000300000003370000011bf300002bef6e00039241d4002ac2a87601378af63b0596f34d8d108c3b57e11ffc6c7481289a4156b021d2db9048125a8cac60066338519d0163a1d042002e63a9c80003671cd3000020578100000080ba000000008c0000000002000000023f000000d03e000021bb4a0002dc55900023a2bc24010d9895010504441d860f648243f61ed2a604742882e8427322ea58979c13943fb6520707c4e44d0192fc41ec0035f9b5ef00040d6ef100002748350000009edc00000000af0000000000000000000100000001b0000000cf4e000028fe22000406a94c00383770f301d43de0f5098631e6861ff5bb7a5346647d008866ae67f240634b8918da3f3acb37ae1a1cfb138b06d0c151ed011446096f0018e7080e00012702cc000005d3e9000000085000000000000000000001000000014d00000088d5000018a46600024a166f001f0b067001003accd30541d18045121b76879229b6c42f56410902448744f875171831b07de7da181e836e3307c1a7a255019b4f362f003480087f0003dad8e300002554d7000000997800000000af000000000100000001560000008fab00001a70e1000281ca280022963d680120fc89f305f4f3915e146639e2962e1550e1f045371565784525c8fda92da219301b1397e95a6405556b573e00e235a807001565756900010ac4d1000005911c00000008730000000000000000000200000002b2000001103000002d74380003d9e63d002f42eebe01609e00f30690ae8b2514aecd97ec2c07a7e8f340198811274002fb93b82ba0e628641409a3d7f7061290ed39012d591a420023b5cbc600026aee5200001581a7000000513100000000550000000008000000095500000337fd00007a336400094cc48e00670e536802b4f6b85d0b83a24b141fce414a9539ea65c7bd45f3494eff37f4ee33321d6207b21409f41e65ab021d7afbb400452491e70004f706e700002e1e81000000b2e100000000bd000000000000000000020000000208000000ac4100001999e900020194e200176753c800a934029403169860e80993722c6d13ff88d7b11c495b89471b0c2cf51411549470190751e00ade01fc3833260054fd65f700083a342f00006a89dc000002589a00000003d4000000000000000000000000000001000000013200000068cb00000f306a00011f2241000c0b57bc004ecd7c9d014926854a0388a9fdcd0680ab97d7080fb9717b06b5f7de5a03b4bffa6f015457c66e004cd6c933000a6cfd510000cb2848000007c7d40000001faf00000000230000000001000000013200000068cb00000f306a00011f2241000c0b57bc004ecd7c9d014926854a0388a9fdcd0680ab97d7080fb9717b06b5f7de5a03b4bffa6f015457c66e004cd6c933000a6cfd510000cb2848000007c7d40000001faf00000000230000000000000000000000000000070000000672000001d40900003b20990003e579c0002573349900d8997d46030ca1882a06ffd4c3d70a5b42bf4f09ea490305061d80d9730265b036c300952963050015967c130001be870a0000121e690000004e1d000000005b00000000000000000000000000000000000000040000000378000000ebb200001bd8e60001ba100c000fc970500057fb5d5e013594fbfa02bde8edca040b3a6e3e03e1e9152a026895c7b000f3319600003b5c3582000898c46a0000b1205000000720270000001e5a0000000023000000000000000000040000000378000000ebb200001bd8e60001ba100c000fc970500057fb5d5e013594fbfa02bde8edca040b3a6e3e03e1e9152a026895c7b000f3319600003b5c3582000898c46a0000b1205000000720270000001e5a00000000230000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nw27 : advance nt27 v26 = v27 := by
  apply checkpointCorrect nt27 v26 _ _ _ _ _ 24 3 ng27 (by decide)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
theorem ne27 : entry ar27 = v27 := (nextEntry nt27 _ _ _ ne26 ng27 nr27).trans nw27
def nt28 : Slice := (.branch 28 (.leaf 17 b2800) (.leaf 11 b2801))
def ng28 : nt28.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr28 : nt28.rows = rowGraph layer28 := nt28.actual
def ar28 := levelValue (rowGraph layer28) ar27
def v28 := advance nt28 v27
theorem ne28 : entry ar28 = v28 := nextEntry nt28 _ _ _ ne27 ng28 nr28
def nt29 : Slice := (.leaf 13 b2900)
def ng29 : nt29.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr29 : nt29.rows = rowGraph layer29 := nt29.actual
def ar29 := levelValue (rowGraph layer29) ar28
def v29 := advance nt29 v28
theorem ne29 : entry ar29 = v29 := nextEntry nt29 _ _ _ ne28 ng29 nr29
def nt30 : Slice := (.leaf 6 b3000)
def ng30 : nt30.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr30 : nt30.rows = rowGraph layer30 := nt30.actual
def ar30 := levelValue (rowGraph layer30) ar29
def v30 := point 6 23 44 3 0x21688 0x16000000018ff00000091185000017cc51500021288536001afb4d2af00da5e0eb0e047a8b0a4b10fb731fb27b259c2c8df553e3023527e94788152a0c0394d34ac5691fd20b86d1b0c1d7a8e78d031a7757e2c0084f650280000de85fd1e0000d97f16c000006f689400000018b6c0000000018f00000000001000000001c00000000f22a0000038cbda00006e154380007a9252f40054239c6c202563649ec00b20c30559a245649f3b04529ca1b0ba883e572b1e0a9450fd627727531ab2c10e40935271618187a131647a063fbb57aab010aa6cfb32001bba40d1a0001ae3a6a200000da91560000003042c0000000031000000000004000000006290000002e5f70000097f9b5000102aa51c000fe4ae1a2009ae07261a03d52bea0331052d3c40052fd26e96ffa61ce45c100e8cce17c720a8f172ebd9c4666d8f46f503347d822ccf11ba61b3b4f0425f1fa7fe00a340d161f000fc7c59ad0000e5ed0fd000006f2e9500000017cf60000000018100000000000000000000040000000051500000021e1700000668b2c0000a4dc0540009a947ba80059c7071be021a293ae07085ba8b537f16755f2aa70294685de4543436beda5422d83e4c931f1b39b65b4d30b0f412d4a902ff13245bc0086b937986000eb09b2a10000ee483d3000007e4f230000001d0ca000000001ea000000000030000000047f00000020ccc00000683f600000ac615f9000a4e113e40061b823207025953aec8109ac9bc8f1c1b33569e77134cdd09e3bb4718c867be9424e46853122a8918c73ab128691383d2055dc92be620100adfab7f001d9051d6d0001f5e49b100001131bc7000000405d30000000043600000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nw30 : advance nt30 v29 = v30 := by
  apply checkpointCorrect nt30 v29 _ _ _ _ _ 6 1 ng30 (by decide)
  exact ⟨by decide +kernel, trivial⟩
theorem ne30 : entry ar30 = v30 := (nextEntry nt30 _ _ _ ne29 ng30 nr30).trans nw30
def nt31 : Slice := (.leaf 2 b3100)
def ng31 : nt31.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr31 : nt31.rows = rowGraph layer31 := nt31.actual
def ar31 := levelValue (rowGraph layer31) ar30
def v31 := advance nt31 v30
theorem ne31 : entry ar31 = v31 := nextEntry nt31 _ _ _ ne30 ng31 nr31
def nt32 : Slice := (.leaf 1 b3200)
def ng32 : nt32.valid = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nr32 : nt32.rows = rowGraph layer32 := nt32.actual
def ar32 := levelValue (rowGraph layer32) ar31
def v32 := point 1 24 45 0 0 0x80000000071c0000001f9e0000003de1c600003f76d8000025f33a5d800e3653844c03811cbc0e0096e975d86c11c125c02b917c21d4979196d0873f4608fc7a86502fb7da32cd364a2cbbdf17c974b48df4aebdc1fc9f19029d83d27919614c04dde846c64003eb57ac600001dd6bb9600000788fdb8000000d6278000000006e4
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nw32 : advance nt32 v31 = v32 := by
  apply checkpointCorrect nt32 v31 _ _ _ _ _ 1 1 ng32 (by decide)
  exact ⟨by decide +kernel, trivial⟩
theorem ne32 : entry ar32 = v32 := (nextEntry nt32 _ _ _ ne31 ng32 nr32).trans nw32
theorem certified_entry :
    entry ar32 0 = WalkCounts.radixValue base MO265373.coefficients := by
  exact (congrFun ne32 0).trans (by decide +kernel)

end
end OMA.S_mo_265373.MO265373.Hexagon.Certificate

namespace OMA.S_mo_265373.MO265373.Hexagon.Certificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
section
open WalkCounts LayerValues
private theorem nextHistory (n : Nat) (prev : Array State) (bs : List Block) (values : Array Nat)
    (h : bs.all (checkBlock prev) = true) (hv : prev.map (radHist n) = values) :
    (states bs).map (radHist (n+1)) = levelValue (rowGraph bs) values :=
  (level_correct n prev bs h).trans (congrArg (levelValue (rowGraph bs)) hv)

private theorem entryOfSingleton {S : Type} (f : S → Nat) (xs : Array S) (ys : Array Nat) (s : S)
    (hn : xs.map f = ys) (hs : xs = #[s]) : entry ys 0 = f s := by
  subst ys
  simp [hs, entry]

private theorem z00 : (states layer00).map (radHist 0) = ar00 := by decide +kernel
private theorem z01 : (states layer01).map (radHist 1) = ar01 :=
  nextHistory 0 (states layer00) layer01 ar00 ok01 z00
private theorem z02 : (states layer02).map (radHist 2) = ar02 :=
  nextHistory 1 (states layer01) layer02 ar01 ok02 z01
private theorem z03 : (states layer03).map (radHist 3) = ar03 :=
  nextHistory 2 (states layer02) layer03 ar02 ok03 z02
private theorem z04 : (states layer04).map (radHist 4) = ar04 :=
  nextHistory 3 (states layer03) layer04 ar03 ok04 z03
private theorem z05 : (states layer05).map (radHist 5) = ar05 :=
  nextHistory 4 (states layer04) layer05 ar04 ok05 z04
private theorem z06 : (states layer06).map (radHist 6) = ar06 :=
  nextHistory 5 (states layer05) layer06 ar05 ok06 z05
private theorem z07 : (states layer07).map (radHist 7) = ar07 :=
  nextHistory 6 (states layer06) layer07 ar06 ok07 z06
private theorem z08 : (states layer08).map (radHist 8) = ar08 :=
  nextHistory 7 (states layer07) layer08 ar07 ok08 z07
private theorem z09 : (states layer09).map (radHist 9) = ar09 :=
  nextHistory 8 (states layer08) layer09 ar08 ok09 z08
private theorem z10 : (states layer10).map (radHist 10) = ar10 :=
  nextHistory 9 (states layer09) layer10 ar09 ok10 z09
private theorem z11 : (states layer11).map (radHist 11) = ar11 :=
  nextHistory 10 (states layer10) layer11 ar10 ok11 z10
private theorem z12 : (states layer12).map (radHist 12) = ar12 :=
  nextHistory 11 (states layer11) layer12 ar11 ok12 z11
private theorem z13 : (states layer13).map (radHist 13) = ar13 :=
  nextHistory 12 (states layer12) layer13 ar12 ok13 z12
private theorem z14 : (states layer14).map (radHist 14) = ar14 :=
  nextHistory 13 (states layer13) layer14 ar13 ok14 z13
private theorem z15 : (states layer15).map (radHist 15) = ar15 :=
  nextHistory 14 (states layer14) layer15 ar14 ok15 z14
private theorem z16 : (states layer16).map (radHist 16) = ar16 :=
  nextHistory 15 (states layer15) layer16 ar15 ok16 z15
private theorem z17 : (states layer17).map (radHist 17) = ar17 :=
  nextHistory 16 (states layer16) layer17 ar16 ok17 z16
private theorem z18 : (states layer18).map (radHist 18) = ar18 :=
  nextHistory 17 (states layer17) layer18 ar17 ok18 z17
private theorem z19 : (states layer19).map (radHist 19) = ar19 :=
  nextHistory 18 (states layer18) layer19 ar18 ok19 z18
private theorem z20 : (states layer20).map (radHist 20) = ar20 :=
  nextHistory 19 (states layer19) layer20 ar19 ok20 z19
private theorem z21 : (states layer21).map (radHist 21) = ar21 :=
  nextHistory 20 (states layer20) layer21 ar20 ok21 z20
private theorem z22 : (states layer22).map (radHist 22) = ar22 :=
  nextHistory 21 (states layer21) layer22 ar21 ok22 z21
private theorem z23 : (states layer23).map (radHist 23) = ar23 :=
  nextHistory 22 (states layer22) layer23 ar22 ok23 z22
private theorem z24 : (states layer24).map (radHist 24) = ar24 :=
  nextHistory 23 (states layer23) layer24 ar23 ok24 z23
private theorem z25 : (states layer25).map (radHist 25) = ar25 :=
  nextHistory 24 (states layer24) layer25 ar24 ok25 z24
private theorem z26 : (states layer26).map (radHist 26) = ar26 :=
  nextHistory 25 (states layer25) layer26 ar25 ok26 z25
private theorem z27 : (states layer27).map (radHist 27) = ar27 :=
  nextHistory 26 (states layer26) layer27 ar26 ok27 z26
private theorem z28 : (states layer28).map (radHist 28) = ar28 :=
  nextHistory 27 (states layer27) layer28 ar27 ok28 z27
private theorem z29 : (states layer29).map (radHist 29) = ar29 :=
  nextHistory 28 (states layer28) layer29 ar28 ok29 z28
private theorem z30 : (states layer30).map (radHist 30) = ar30 :=
  nextHistory 29 (states layer29) layer30 ar29 ok30 z29
private theorem z31 : (states layer31).map (radHist 31) = ar31 :=
  nextHistory 30 (states layer30) layer31 ar30 ok31 z30
private theorem z32 : (states layer32).map (radHist 32) = ar32 :=
  nextHistory 31 (states layer31) layer32 ar31 ok32 z31
private theorem statesAtRoot : states layer32 = #[initial] := by decide +kernel
theorem geom_entry : entry ar32 0 = radHist 32 initial :=
  entryOfSingleton (radHist 32) (states layer32) ar32 initial z32 statesAtRoot

end
end OMA.S_mo_265373.MO265373.Hexagon.Certificate

namespace OMA.S_mo_265373.MO265373.Hexagon
theorem encoded_hist :
    WalkCounts.radixValue (2^256) (WalkCounts.histogram (WalkCounts.enumerate step 32 initial)) =
    WalkCounts.radixValue (2^256) MO265373.coefficients := by
  exact Certificate.geom_entry.symm.trans Certificate.certified_entry
end OMA.S_mo_265373.MO265373.Hexagon

namespace OMA.S_mo_265373.CoverWalks

/-- Transfer a full descent histogram to counts on the labeled objects that give the walks. -/
theorem countFromWalks {T S : Type} (catalog : List T) (play : S → T → S)
    (accept flag : S → T → Bool) (n : Nat) (s : S) (d : List T → Nat)
    (hd : ∀ ts, score play flag s ts = d ts) (j : Nat) :
    (tileLists catalog play accept n s).countP (fun ts => d ts == j) =
    WalkCounts.coefficient (WalkCounts.histogram (WalkCounts.enumerate (step catalog play accept flag) n s)) j := by
  rw [WalkCounts.coefficient_histogram, enumerate_eq_replay, List.countP_map]
  simp only [Function.comp_def, descents_replay, hd]

end OMA.S_mo_265373.CoverWalks

namespace OMA.S_mo_265373.MO265373.Hexagon

theorem counts_by_descents (j : Nat) :
    numberings.countP (fun ts => descentNumber ts == j) =
      WalkCounts.coefficient MO265373.coefficients j := by
  have hs : ∀ ts, CoverWalks.score play flag initial ts = descentNumber ts :=
    fun ts => score_eq_drops bottom none ts
  exact (CoverWalks.countFromWalks catalog play accept flag 32 initial descentNumber hs j).trans
    (coefficients_of_radix encoded_hist j)

end OMA.S_mo_265373.MO265373.Hexagon

open OMA.S_mo_265373.MO265373.Hexagon

theorem OMA.solution : type_of% @OMA.S_mo_265373.main := by
  exact ⟨numberings, numberings_nodup, mem_numberings, counts_by_descents⟩
