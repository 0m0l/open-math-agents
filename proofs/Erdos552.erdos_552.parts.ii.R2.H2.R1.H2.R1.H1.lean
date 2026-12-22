import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1
import Mathlib

/-!
# Spanning even-regular factors near the quadrilateral-free degree bound

Two-path counting bounds graph cuts and finite components. We check the Tutte inequalities for the prescribed deletion degrees, extract that factor with the half-edge matching gadget, and take its complement in the original graph.
-/

namespace Ramsey552.CutIncidence

/-- Sum over a finite prefix of the natural numbers. -/
def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem mono (n : Nat) (f g : Nat → Int)
    (h : ∀ i < n, f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    have h0 := ih (fun i hi => h i (by omega))
    have h1 := h n (by omega)
    omega

private theorem add (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih]; omega

private theorem const (n : Nat) (a : Int) : total n (fun _ => a) = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.add_mul]

private theorem scale (n : Nat) (a : Int) (g : Nat → Int) :
    total n (fun i => a*g i) = a*total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.mul_add]

private theorem swap (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp only [total]; rw [const]; simp
  | succ n ih =>
    simp only [total]
    rw [add, ← ih]

private theorem congr (n : Nat) (f g : Nat → Int) (h : ∀ i < n, f i = g i) :
    total n f = total n g :=
  Int.le_antisymm (mono n f g (by intro i hi; have := h i hi; omega))
                  (mono n g f (by intro i hi; have := h i hi; omega))

def bit (p : Bool) : Int := if p then 1 else 0

private theorem atMostOne (n : Nat) (p : Nat → Bool)
    (h : ∀ i j, i < j → j < n → p i = true → p j = true → False) :
    total n (fun i => bit (p i)) ≤ 1 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    cases hn : p n with
    | false =>
      simpa [total, hn, bit] using ih (fun i j hij hj => h i j hij (by omega))
    | true =>
      have he : total n (fun i => bit (p i)) = 0 := by
        rw [congr n _ (fun _ => 0) (by
          intro i hi
          cases hp : p i with
          | false => simp [bit]
          | true => exact False.elim (h i n hi (by omega) hp hn)), const]
        simp
      rw [total, he, hn]; decide

/-- Distinct rows and distinct columns cannot span four edges. -/
def RectangleFree (t s : Nat) (B : Nat → Nat → Bool) : Prop :=
  ∀ i j, i < j → j < t → ∀ u v, u < v → v < s →
    B i u = true → B i v = true → B j u = true → B j v = true → False

private theorem rowPairs (t s : Nat) (B : Nat → Nat → Bool) (h : RectangleFree t s B)
    {i j : Nat} (hij : i < j) (hj : j < t) :
    total s (fun u => bit (B i u) * bit (B j u)) ≤ 1 := by
  have same : (fun u => bit (B i u) * bit (B j u)) =
      (fun u => bit (B i u && B j u)) := by
    funext u
    cases B i u <;> cases B j u <;> decide
  rw [same]
  apply atMostOne
  intro u v huv hv hu hv'
  simp only [Bool.and_eq_true] at hu hv'
  exact h i j hij hj u v huv hv hu.1 hv'.1 hu.2 hv'.2

/-- Column degree into a chosen row set. -/
def col (t : Nat) (B : Nat → Nat → Bool) (v : Nat) :=
  total t (fun i => bit (B i v))

/-- Sum of the counts of ordered pairs of distinct row neighbors. -/
theorem secondMoment (t s : Nat) (B : Nat → Nat → Bool) (h : RectangleFree t s B) :
    total s (fun v => col t B v * (col t B v-1)) ≤ (t:Int)*(t-1) := by
  induction t with
  | zero => simp [col,total,const]
  | succ t ih =>
    have ht : RectangleFree t s B := by
      intro i j hij hj
      exact h i j hij (by omega)
    have old := ih ht
    have inc : total s (fun v => bit (B t v)*col t B v) ≤ t := by
      unfold col
      simp only [← scale]
      rw [swap]
      have upper := mono t (fun i => total s (fun v => bit (B t v)*bit (B i v)))
        (fun _ => 1) (by
          intro i hi
          simpa only [Int.mul_comm] using rowPairs (t+1) s B h hi (by omega : t < t+1))
      simpa only [const, Int.mul_one] using upper
    have step (v : Nat) : col (t+1) B v * (col (t+1) B v-1) =
        col t B v * (col t B v-1) + 2*(bit (B t v)*col t B v) := by
      change (col t B v + bit (B t v)) * (col t B v + bit (B t v) - 1) = _
      cases B t v <;> simp [bit] <;> grind
    rw [congr s _ _ (fun v _ => step v), add, scale]
    simp only [Int.natCast_succ]
    grind

private theorem nonnegSq (v : Int) : 0 ≤ v*v := by
  by_cases hv : 0 ≤ v
  · exact Int.mul_nonneg hv hv
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem cauchy (s : Nat) (f : Nat → Int) :
    total s f * total s f ≤ (s:Int)*total s (fun v => f v*f v) := by
  have pair (a : Int) :
      0 ≤ (s:Int)*(a*a) + total s (fun v => f v*f v) + (-2*a)*total s f := by
    have p := mono s (fun _ => 0)
      (fun v => a*a + f v*f v + (-2*a)*f v) (by
        intro v _
        have q := nonnegSq (a-f v)
        grind)
    simpa only [add, const, scale, Int.mul_zero] using p
  have allPairs := mono s (fun _ => 0)
    (fun i => (s:Int)*(f i*f i) + total s (fun v => f v*f v) + (-2*f i)*total s f)
    (fun i _ => pair (f i))
  have clean : (fun i => (-2*f i)*total s f) = (fun i => (-2*total s f)*f i) := by
    funext i; grind
  simp only [add, const, scale, clean, Int.mul_zero] at allPairs
  grind

/-- If a rectangular incidence matrix has no rectangle with four 1s, its
edge count e and its side sizes s,t satisfy e² ≤ s(e+t(t−1)). -/
theorem edgeQuadratic (t s : Nat) (B : Nat → Nat → Bool) (h : RectangleFree t s B) :
    let e := total s (col t B)
    e*e ≤ (s:Int)*(e+(t:Int)*(t-1)) := by
  dsimp only
  have moment := secondMoment t s B h
  have sq := cauchy s (col t B)
  have split : (fun v => col t B v * col t B v) =
      fun v => col t B v + col t B v * (col t B v-1) := by
    funext v; grind
  rw [split, add] at sq
  have compare := Int.mul_nonneg (show 0 ≤ (s:Int) by omega)
    (show 0 ≤ (t:Int)*(t-1) - total s (fun v => col t B v * (col t B v-1)) by omega)
  grind

/-- The neighborhood union of t vertices, each with at least d neighbors,
has size s with s(d+t−1) ≥ d²t. Rectangle-free incidence is the only
intersection hypothesis. The side s can be the union of all neighbors. -/
theorem neighborhoodExpansion (t s : Nat) (d : Int) (ht : 0 < t) (hd : 0 ≤ d)
    (B : Nat → Nat → Bool) (h : RectangleFree t s B)
    (rows : ∀ i < t, d ≤ total s (fun v => bit (B i v))) :
    d*d*(t:Int) ≤ (s:Int)*(d+(t:Int)-1) := by
  let e := total s (col t B)
  have low : d*(t:Int) ≤ e := by
    have lo := mono t (fun _ => d) (fun i => total s (fun v => bit (B i v))) rows
    rw [const, swap] at lo
    change d*(t:Int) ≤ total s (fun j => total t (fun i => bit (B i j)))
    rw [Int.mul_comm d (t:Int)]; exact lo
  have square : e*e ≤ (s:Int)*(e+(t:Int)*(t-1)) := edgeQuadratic t s B h
  have st : 0 ≤ (s:Int) := by omega
  have tt : 1 ≤ (t:Int) := by omega
  by_cases small : (s:Int) ≤ d*(t:Int)
  · have p := Int.mul_nonneg (show 0 ≤ e-d*(t:Int) by omega)
      (show 0 ≤ e+d*(t:Int)-(s:Int) by
        have := Int.mul_nonneg hd (show 0 ≤ (t:Int) by omega)
        omega)
    by_cases ok : d*d*(t:Int) ≤ (s:Int)*(d+(t:Int)-1)
    · exact ok
    · have bad := Int.mul_nonneg
        (show 0 ≤ d*d*(t:Int)-(s:Int)*(d+(t:Int)-1)-1 by omega)
        (show 0 ≤ (t:Int) by omega)
      grind
  · have p := Int.mul_nonneg hd (show 0 ≤ (s:Int)-d*(t:Int) by omega)
    have pp := Int.mul_nonneg st (show 0 ≤ (t:Int)-1 by omega)
    grind

/-- A simple undirected finite-vertex presentation with four-cycle subgraph
exclusion. The carrier may be any type; only the enumerated sides below
need to be finite. Extra edges between the four vertices are allowed. -/
structure QuadrilateralFreeGraph (V : Type) where
  adjacent : V → V → Bool
  loopless : ∀ v, adjacent v v = false
  symmetric : ∀ x y, adjacent x y = adjacent y x
  noFour : ∀ w x y z, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
    adjacent w x = true → adjacent x y = true →
    adjacent y z = true → adjacent z w = true → False

/-- Restrict the adjacency relation to any two indexed vertex sets. These
sets may overlap. Looplessness supplies all cross-side inequalities. -/
theorem graphRectangleFree {V : Type} (G : QuadrilateralFreeGraph V)
    (t s : Nat) (row column : Nat → V)
    (rowDistinct : ∀ i j, i < j → j < t → row i ≠ row j)
    (colDistinct : ∀ u v, u < v → v < s → column u ≠ column v) :
    RectangleFree t s (fun i u => G.adjacent (row i) (column u)) := by
  intro i j hij hj u v huv hv aiu aiv aju ajv
  have distinct {x y} (hxy : G.adjacent x y = true) : x ≠ y := by
    intro eq
    subst y
    rw [G.loopless] at hxy
    contradiction
  apply G.noFour (row i) (column u) (row j) (column v)
    (distinct aiu) (rowDistinct i j hij hj) (distinct aiv)
    (fun e => distinct aju e.symm) (colDistinct u v huv hv) (distinct ajv)
    aiu _ ajv _
  · rw [G.symmetric]; exact aju
  · rw [G.symmetric]; exact aiv

/-- The cut bound for the adjacency of an actual graph, requiring only the
four-distinct-vertices subgraph exclusion and an injective enumeration of
each side of the cut. -/
theorem graphCutBound {V : Type} (G : QuadrilateralFreeGraph V)
    (t s : Nat) (row column : Nat → V)
    (hr : ∀ i j, i < j → j < t → row i ≠ row j)
    (hc : ∀ u v, u < v → v < s → column u ≠ column v) :
    let e := total s (col t (fun i u => G.adjacent (row i) (column u)))
    e*e ≤ (s:Int)*(e+(t:Int)*(t-1)) :=
  edgeQuadratic t s _ (graphRectangleFree G t s row column hr hc)

/-- The expansion estimate for the same loopless graph: when each listed
row has at least d neighbors among the listed columns, s(d+t−1) ≥ d²t. -/
theorem graphExpansion {V : Type} (G : QuadrilateralFreeGraph V)
    (t s : Nat) (d : Int) (ht : 0 < t) (hd : 0 ≤ d)
    (row column : Nat → V)
    (hr : ∀ i j, i < j → j < t → row i ≠ row j)
    (hc : ∀ u v, u < v → v < s → column u ≠ column v)
    (degrees : ∀ i < t, d ≤ total s (fun u => bit (G.adjacent (row i) (column u)))) :
    d*d*(t:Int) ≤ (s:Int)*(d+(t:Int)-1) :=
  neighborhoodExpansion t s d ht hd _ (graphRectangleFree G t s row column hr hc) degrees


end Ramsey552.CutIncidence

namespace Erdos552.ExpansionThreshold

/-- A concrete minimum-degree threshold suffices throughout the cut argument. -/
theorem threshold {d c n : Nat} (hd : 45*c + 240 < d) (hn : n ≤ (d+c)^2) :
    15*n + 240*d < 16*(d*d) := by
  have hc : c ≤ d := by omega
  have hcc := Nat.mul_le_mul_left c hc
  have margin := Nat.mul_lt_mul_of_pos_right hd (show 0 < d by omega)
  grind

/-- A set occupying at least a sixteenth of the vertices sees more than
fifteen sixteenths of them. The incidence hypothesis allows overlapping sides. -/
theorem largeNeighborhood {n d x g : Nat} (hx : 0 < x) (large : n ≤ 16*x)
    (scale : 15*n + 240*d < 16*(d*d)) (inc : d*d*x ≤ g*(d+x)) :
    15*n < 16*g := by
  apply Classical.byContradiction
  intro h
  have bad : 16*g ≤ 15*n := by omega
  have u := Nat.mul_le_mul_right (d+x) bad
  have v := Nat.mul_le_mul_left (15*d) large
  have gap := Nat.mul_lt_mul_of_pos_right scale hx
  have count := Nat.mul_le_mul_left 16 inc
  grind

/-- A nonempty set occupying at most a sixteenth sees at least five times
as many vertices. -/
theorem smallNeighborhood {n d x g : Nat} (hx : 0 < x) (small : 16*x ≤ n)
    (scale : 15*n + 240*d < 16*(d*d)) (inc : d*d*x ≤ g*(d+x)) :
    5*x ≤ g := by
  have factor : 5*(d+x) ≤ d*d := by omega
  have count := Nat.mul_le_mul_right x factor
  have mul : (5*x)*(d+x) ≤ g*(d+x) := by grind
  exact Nat.le_of_mul_le_mul_right mul (by omega)

/-- When a deletion of fewer than N/8 vertices leaves a union of components
with at most 3N/4 vertices, that union has size below N/16. -/
theorem noMiddle {n d h x g : Nat} (cut : 8*h < n) (upper : 4*x ≤ 3*n)
    (within : g ≤ x+h) (scale : 15*n + 240*d < 16*(d*d))
    (inc : d*d*x ≤ g*(d+x)) : 16*x < n := by
  apply Classical.byContradiction
  intro bad
  have big := largeNeighborhood (n:=n) (d:=d) (x:=x) (g:=g) (by omega) (by omega) scale inc
  omega

/-- If a nonempty remainder contains representatives for all but the
largest component, the component count is at most half the cut size. -/
theorem smallRemainder {n d h x g q : Nat} (hx : 0 < x) (small : 16*x ≤ n)
    (within : g ≤ x+h) (reps : q ≤ 1+x) (scale : 15*n + 240*d < 16*(d*d))
    (inc : d*d*x ≤ g*(d+x)) : 2*q ≤ h := by
  have hb := smallNeighborhood hx small scale inc
  omega

/-- Component representatives form an independent set. If an independent
set has more than zero vertices, its neighbors lie in its complement. -/
theorem independentBound {n d x g : Nat} (hn : 0 < n) (disjoint : x+g ≤ n)
    (scale : 15*n + 240*d < 16*(d*d)) (inc : d*d*x ≤ g*(d+x)) : 16*x < n := by
  apply Classical.byContradiction
  intro bad
  have hb := largeNeighborhood (n:=n) (d:=d) (x:=x) (g:=g) (by omega) (by omega) scale inc
  omega

private theorem crossing {n : Nat} (pos : 0 < n) (parts : List Nat)
    (small : ∀ a ∈ parts, 16*a < n) (big : n ≤ 16*parts.sum) :
    ∃ L : List Nat, L.Sublist parts ∧ n ≤ 16*L.sum ∧ 16*L.sum < 2*n := by
  induction parts with
  | nil => simp at big; omega
  | cons a tail ih =>
    by_cases enough : n ≤ 16*tail.sum
    · obtain ⟨L, sub, lo, hi⟩ := ih (fun b hb => small b (by simp [hb])) enough
      exact ⟨L, sub.cons a, lo, hi⟩
    · have first := small a (by simp)
      refine ⟨a :: tail, .refl _, big, ?_⟩
      simp only [List.sum_cons]
      omega

private theorem len_le_sum {L : List Nat} (pos : ∀ a ∈ L, 0 < a) :
    L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := pos a (by simp)
    have hb := ih (fun b hb => pos b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem erase_sum {a : Nat} (L : List Nat) (mem : a ∈ L) :
    L.sum = a + (L.erase a).sum := by
  induction L with
  | nil => simp at mem
  | cons b T ih =>
    by_cases h : b = a
    · subst b; simp
    · have hm : a ∈ T := by simpa [h, Ne.symm h] using mem
      simp [h, ih hm, Nat.add_left_comm]

/-- Every union of components can use only its own vertices and the deleted
set as neighbors. Choosing one representative per component gives an
independent set. These two incidence counts already imply the cut inequality
on the number of surviving components, with an explicit threshold. -/
theorem componentBound {n d h : Nat} (parts : List Nat) (two : 2 ≤ parts.length)
    (pos : ∀ a ∈ parts, 0 < a) (total : h + parts.sum = n)
    (scale : 15*n + 240*d < 16*(d*d))
    (unions : ∀ L : List Nat, L.Sublist parts →
      ∃ g : Nat, g ≤ h + L.sum ∧ d*d*L.sum ≤ g*(d + L.sum))
    (representatives : ∃ g : Nat, parts.length + g ≤ n ∧
      d*d*parts.length ≤ g*(d + parts.length)) : 2*parts.length ≤ h := by
  obtain ⟨g, disjoint, count⟩ := representatives
  have ind := independentBound (by omega : 0<n) disjoint scale count
  by_cases cut : n ≤ 8*h
  · omega
  have noMid (L : List Nat) (sub : L.Sublist parts) (upper : 4*L.sum ≤ 3*n) :
      16*L.sum < n := by
    obtain ⟨a, ha, hi⟩ := unions L sub
    exact noMiddle (by omega) upper (by omega : a ≤ L.sum + h) scale hi
  have giant : ∃ a ∈ parts, 3*n < 4*a := by
    apply Classical.byContradiction
    intro missing
    have small (a : Nat) (ha : a ∈ parts) : 16*a < n := by
      have bound : 4*a ≤ 3*n := by
        by_cases b : 4*a ≤ 3*n
        · exact b
        · exact False.elim (missing ⟨a, ha, by omega⟩)
      simpa using noMid [a] (List.singleton_sublist.mpr ha) (by simpa using bound)
    obtain ⟨L, sub, lo, hi⟩ := crossing (by omega : 0<n) parts small (by omega)
    have contradiction := noMid L sub (by omega)
    omega
  obtain ⟨a, ha, big⟩ := giant
  let L := parts.erase a
  have sub : L.Sublist parts := List.erase_sublist
  have sum : parts.sum = a + L.sum := erase_sum parts ha
  have len : L.length = parts.length - 1 := List.length_erase_of_mem ha
  have nonempty := len_le_sum (L:=L) (fun b hb => pos b (sub.subset hb))
  have small := noMid L sub (by omega)
  obtain ⟨z, hz, hi⟩ := unions L sub
  exact smallRemainder (n:=n) (x:=L.sum) (by omega) (by omega)
    (by omega : z ≤ L.sum + h) (by omega) scale hi


end Erdos552.ExpansionThreshold

namespace Erdos552.DegreeThreshold

/-- A codegree-one graph of minimum degree at least d has
deg(v)(d-1) ≤ N-1. Near the square-root bound this forces every degree
into a constant-width interval. -/
theorem degreeUpper {n c d a : Nat} (near : n ≤ (d+c)^2)
    (paths : a*(d-1) < n) (large : (c+2)^2 ≤ d) : a ≤ d+2*c+2 := by
  have dpos : 0 < d := by
    have h := Nat.zero_le (c*c)
    grind
  have succ : (d-1).succ = d := by omega
  by_cases ok : a ≤ d+2*c+2
  · exact ok
  · have h := Nat.mul_le_mul_right (d-1) (show d+2*c+3 ≤ a by omega)
    have expand : (d+2*c+3)*(d-1)+(d+2*c+3) = (d+2*c+3)*d := by
      rw [← Nat.mul_succ, succ]
    grind

/-- A dense-side cut only needs a pointwise square-root bound on its size.
Choose p=d-D. This integral estimate gives such a p uniformly in all
cuts with s ≤ A t and s+t ≤ N, without rational or real square roots. -/
theorem cutSquare {a s t d c D n : Nat} (size : s+t ≤ n) (cut : s ≤ a*t)
    (near : n ≤ (d+c)^2) (large : D + (3*a+1)*(c+D) ≤ d) :
    ∃ p : Nat, s ≤ p*p ∧ p+D ≤ d := by
  let p := d-D
  let L := c+D
  have split : d = p+D := by dsimp [p]; omega
  have root : d+c = p+L := by dsimp [L]; omega
  have amt : (3*a+1)*L ≤ p := by dsimp [L]; omega
  have Lp : L ≤ p := by
    have h := Nat.mul_le_mul_right L (show 1 ≤ 3*a+1 by omega)
    omega
  have hsum := Nat.mul_le_mul_left a size
  have hcap := Nat.mul_le_mul_left a near
  have left := Nat.mul_le_mul_left (a*L) Lp
  have right := Nat.mul_le_mul_right p amt
  have hquad : a*((p+L)^2) ≤ (a+1)*(p*p) := by grind
  have hprod : (a+1)*s ≤ (a+1)*(p*p) := by
    rw [root] at hcap
    grind
  exact ⟨p, Nat.le_of_mul_le_mul_left hprod (by omega), by omega⟩

end Erdos552.DegreeThreshold

namespace Erdos552.FactorArithmetic

/-- Integral version of the incidence quadratic. With p² ≥ s the edge
count between the two sets is at most s + t*p. -/
theorem cutEdgeBound (e s t p : Int) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hsp : s ≤ p*p)
    (hcodegree : e*e ≤ s*(e+t*(t-1))) :
    e ≤ s + t*p := by
  by_cases ok : e ≤ s + t*p
  · exact ok
  · exfalso
    have high : s + t*p < e := by omega
    have htp := Int.mul_nonneg ht hp
    have ht2 := Int.mul_nonneg ht ht
    have h1 := Int.mul_nonneg (show 0 ≤ e-s-t*p-1 by omega)
      (show 0 ≤ e+t*p by omega)
    have h2 := Int.mul_nonneg ht2 (show 0 ≤ p*p-s by omega)
    have h3 := Int.mul_nonneg hs ht
    have h4 := Int.mul_nonneg hs htp
    grind

/-- The small-cut estimates bound the number of components by 4h/d.
x is the union size of every component except the largest. -/
theorem smallCut (h x q d : Int) (hd : 1 ≤ d) (hx : 1 ≤ x)
    (hq : q ≤ 1+x) (hbound : d*x ≤ 2*h) :
    d*q ≤ 4*h := by
  have h1 := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ x-1 by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ 1+x-q by omega)
  grind

/-- Sufficient numerical conditions for the deficiency in Tutte's f-factor
theorem. q is the odd-component count. The conditional hypothesis bounds
the square root of s only in the small-S case, where this bound is needed. -/
theorem tutteCut (s t e q d b p fS fT residualDegree : Int)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hcomponents : 2*q ≤ s+t)
    (hS : s ≤ fS) (hT : fT ≤ b*t)
    (hres : 0 ≤ residualDegree) (hdegree : d*t-e ≤ residualDegree)
    (hcodegree : e*e ≤ s*(e+t*(t-1)))
    (hsmall : s < (2*b+1)*t → 0 ≤ p ∧ s ≤ p*p ∧ p+4*b+2 ≤ d) :
    0 ≤ fS + residualDegree - fT - q := by
  by_cases big : (2*b+1)*t ≤ s
  · grind
  · have hlt : s < (2*b+1)*t := by omega
    obtain ⟨hp, hsp, hpd⟩ := hsmall hlt
    have he := cutEdgeBound e s t p hs ht hp hsp hcodegree
    have margin := Int.mul_nonneg (show 0 ≤ d-p-4*b-2 by omega) ht
    grind


end Erdos552.FactorArithmetic

namespace Erdos552.FactorCut

/-- For sets of total size at least two, turn the elementary cut incidence
bounds and component-size census into Tutte's prescribed-degree inequality. -/
theorem largeCut {n c d b s t : Nat} (large : 2 ≤ s+t) (size : s+t ≤ n)
    (near : n ≤ (d+c)^2) (scale : 45*c+240 < d)
    (mix : (4*b+2) + (3*(2*b+1)+1)*(c+(4*b+2)) ≤ d)
    (parts : List Nat) (pos : ∀ a ∈ parts, 0<a) (total : s+t+parts.sum=n)
    (unions : ∀ L : List Nat, L.Sublist parts →
      ∃ g : Nat, g ≤ s+t+L.sum ∧ d*d*L.sum ≤ g*(d+L.sum))
    (representatives : ∃ g : Nat, parts.length+g ≤ n ∧
      d*d*parts.length ≤ g*(d+parts.length))
    (q : Nat) (odd : q ≤ parts.length)
    (e fS fT r : Int) (lowerS : (s:Int) ≤ fS) (upperT : fT ≤ (b:Int)*t)
    (nonneg : 0 ≤ r) (sumDeg : (d:Int)*t-e ≤ r)
    (codeg : e*e ≤ (s:Int)*(e+(t:Int)*(t-1))) :
    0 ≤ fS+r-fT-q := by
  have components : 2*q ≤ s+t := by
    by_cases multiple : 2 ≤ parts.length
    · have h := ExpansionThreshold.componentBound parts multiple pos total
        (ExpansionThreshold.threshold scale near) unions representatives
      omega
    · omega
  have chooseP : ∃ p : Nat, s < (2*b+1)*t → s ≤ p*p ∧ p+(4*b+2) ≤ d := by
    by_cases h : s < (2*b+1)*t
    · obtain ⟨p, hp, hd⟩ := DegreeThreshold.cutSquare size (Nat.le_of_lt h) near mix
      exact ⟨p, fun _ => ⟨hp, hd⟩⟩
    · exact ⟨0, fun z => False.elim (h z)⟩
  obtain ⟨p, hp⟩ := chooseP
  apply FactorArithmetic.tutteCut s t e q d b p fS fT r (by omega) (by omega)
    (by omega) lowerS upperT nonneg sumDeg codeg
  intro h
  have castProd : (((2*b+1)*t : Nat) : Int) = (2*(b:Int)+1)*t := by simp
  have hs : s < (2*b+1)*t := by omega
  obtain ⟨sq, bound⟩ := hp hs
  have castSq : ((p*p : Nat) : Int) = (p:Int)*p := by simp
  exact ⟨by omega, by omega, by omega⟩

/-- The square-root schedule has a fixed loss. Past an explicit threshold
it is positive, even and has a bounded deletion demand at every vertex. -/
theorem scheduledDemands (c : Nat) : ∃ B : Nat, ∀ n ≥ B,
    let d := n.sqrt-c
    let k := 2*((n.sqrt-c-1)/2)
    let C := c+1
    let b := 2*C+4
    0 < k ∧ k%2=0 ∧ n ≤ (d+C)^2 ∧ 45*C+240 < d ∧
      (4*b+2)+(3*(2*b+1)+1)*(C+(4*b+2)) ≤ d ∧
      ∀ a : Nat, d ≤ a → a*(d-1)<n → 1 ≤ a-k ∧ a-k ≤ b := by
  let C := c+1
  let b := 2*C+4
  let m := (C+2)^2 + (45*C+241) + (4*b+2)+(3*(2*b+1)+1)*(C+(4*b+2))
  refine ⟨(m+c)^2, ?_⟩
  intro n hn
  have room : m+c ≤ n.sqrt := by
    by_cases yes : m+c ≤ n.sqrt
    · exact yes
    · have ht := Nat.mul_self_le_mul_self (show n.sqrt.succ ≤ m+c by omega)
      have low := Nat.lt_succ_sqrt n
      simp [Nat.pow_two] at hn
      omega
  let d := n.sqrt-c
  let k := 2*((n.sqrt-c-1)/2)
  have dm : m ≤ d := by dsimp [d]; omega
  have near : n ≤ (d+C)^2 := by
    have eq : d+C = n.sqrt.succ := by dsimp [d,C]; omega
    rw [eq, Nat.pow_two]
    exact Nat.le_of_lt (Nat.lt_succ_sqrt n)
  have thick : (C+2)^2 ≤ d := by dsimp [m] at dm; omega
  have limit : 45*C+240 < d := by dsimp [m] at dm; omega
  have enough : (4*b+2)+(3*(2*b+1)+1)*(C+(4*b+2)) ≤ d := by dsimp [m] at dm; omega
  change 0<k ∧ k%2=0 ∧ n ≤ (d+C)^2 ∧ 45*C+240 < d ∧ _ ∧ _
  have margin : k+1 ≤ d ∧ d ≤ k+2 := by change 2*((d-1)/2)+1 ≤ d ∧ d ≤ 2*((d-1)/2)+2; omega
  refine ⟨by omega, by dsimp [k]; omega, near, limit, enough, ?_⟩
  intro a low path
  have cap := DegreeThreshold.degreeUpper near path thick
  change 1 ≤ a-k ∧ a-k ≤ b
  dsimp [b]
  omega


end Erdos552.FactorCut

/-
# Cut incidences in a quadrilateral-free simple graph

The explicit cycle embedding and common-neighbor uniqueness proofs below
are from W18Counting at tharunekam/math-work commit
4e082ebdf451618f61372b3502da95a1234d7dc0. Its archived kernel run is
https://github.com/tharunekam/math-work/actions/runs/47293627676 .
They apply to a subgraph copy, permitting extra edges among the four vertices.
The filtered-codegree and finite cut results then use the actual Mathlib graph.
-/

namespace Ramsey552.GraphCut

open SimpleGraph
open Ramsey552.CutIncidence

variable {V : Type*} (G : SimpleGraph V)

/-- Four distinct vertices forming the four indicated edges give a non-induced
copy of the four-cycle. Extra edges between these vertices are permitted. -/
theorem cycle_four_of_two_common {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : (cycleGraph 4).IsContained G := by
  let f : Fin 4 → V := ![a, x, b, y]
  have hinj : Function.Injective f := by
    intro i j hij
    have hax' := G.ne_of_adj hax
    have hbx' := G.ne_of_adj hbx
    have hay' := G.ne_of_adj hay
    have hby' := G.ne_of_adj hby
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first
      | exact hax' hij | exact hax' hij.symm
      | exact hbx' hij | exact hbx' hij.symm
      | exact hay' hij | exact hay' hij.symm
      | exact hby' hij | exact hby' hij.symm
      | exact hab hij | exact hab hij.symm | exact hxy hij | exact hxy hij.symm
  have hmap : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | simpa [f] using hax
      | simpa [f] using hax.symm
      | simpa [f] using hbx
      | simpa [f] using hbx.symm
      | simpa [f] using hay
      | simpa [f] using hay.symm
      | simpa [f] using hby
      | simpa [f] using hby.symm
  exact ⟨⟨⟨f, fun {i j} hij => hmap i j hij⟩, hinj⟩⟩

/-- In a C₄-free graph a pair of distinct vertices has at most one common neighbor. -/
theorem common_neighbor_unique (hC4 : ¬ (cycleGraph 4).IsContained G)
    {a b x y : V} (hab : a ≠ b) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  by_contra hxy
  exact hC4 (cycle_four_of_two_common G hab hxy hax hbx hay hby)

/-- In any selected vertex set, two distinct vertices have at most one common neighbor. -/
theorem filtered_codegree_le_one [DecidableRel G.Adj] (S : Finset V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) {a b : V} (hab : a ≠ b) :
    (S.filter (fun x => G.Adj a x ∧ G.Adj b x)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  exact common_neighbor_unique G hC4 hab hx'.1 hx'.2 hy'.1 hy'.2

/-- Incidence between injectively enumerated vertex sets is rectangle-free.
The two sets can overlap. -/
theorem rectangle_free [DecidableRel G.Adj] (hC4 : ¬ (cycleGraph 4).IsContained G)
    (t s : Nat) (row column : Nat → V)
    (hr : ∀ i j, i < j → j < t → row i ≠ row j)
    (hc : ∀ u v, u < v → v < s → column u ≠ column v) :
    RectangleFree t s (fun i u => decide (G.Adj (row i) (column u))) := by
  intro i j hij hj u v huv hv hiu hiv hju hjv
  apply hc u v huv hv
  exact common_neighbor_unique G hC4 (hr i j hij hj)
    (of_decide_eq_true hiu) (of_decide_eq_true hju)
    (of_decide_eq_true hiv) (of_decide_eq_true hjv)

/-- Let e count the adjacency incidences from t distinct rows into s distinct
columns. Each pair of rows has at most one common neighbor among the columns. -/
theorem cut_square [DecidableRel G.Adj] (hC4 : ¬ (cycleGraph 4).IsContained G)
    (t s : Nat) (row column : Nat → V)
    (hr : ∀ i j, i < j → j < t → row i ≠ row j)
    (hc : ∀ u v, u < v → v < s → column u ≠ column v) :
    let e := total s (col t (fun i u => decide (G.Adj (row i) (column u))))
    e*e ≤ (s:Int)*(e + (t:Int)*(t-1)) :=
  edgeQuadratic t s _ (rectangle_free G hC4 t s row column hr hc)

/-- A lower bound on every row degree forces a lower bound on the size of
the column set. -/
theorem neighbor_expansion [DecidableRel G.Adj] (hC4 : ¬ (cycleGraph 4).IsContained G)
    (t s : Nat) (d : Int) (ht : 0 < t) (hd : 0 ≤ d) (row column : Nat → V)
    (hr : ∀ i j, i < j → j < t → row i ≠ row j)
    (hc : ∀ u v, u < v → v < s → column u ≠ column v)
    (hrow : ∀ i < t, d ≤ total s (fun u => bit (decide (G.Adj (row i) (column u))))) :
    d*d*(t:Int) ≤ (s:Int)*(d+(t:Int)-1) :=
  neighborhoodExpansion t s d ht hd _ (rectangle_free G hC4 t s row column hr hc) hrow

end Ramsey552.GraphCut

/- Two-path counting and the actual deletion-demand schedule. The two-path
count adapts W18Counting at 4e082ebdf451618f61372b3502da95a1234d7dc0. -/
namespace Ramsey552.GraphDegree
open Finset SimpleGraph
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

/-- The two-step neighborhoods based at distinct neighbors of a fixed vertex,
with the original vertex deleted, are pairwise disjoint. -/
theorem deleted_neighbor_sets_disjoint (hC4 : ¬ (cycleGraph 4).IsContained G)
    (v : V) :
    (G.neighborFinset v : Set V).PairwiseDisjoint
      (fun u => (G.neighborFinset u).erase v) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro x hax hbx
  have hax' := (Finset.mem_erase.mp hax).2
  have hbx' := (Finset.mem_erase.mp hbx).2
  have heq : v = x := GraphCut.common_neighbor_unique G hC4 hab
    ((G.mem_neighborFinset v a).mp ha).symm ((G.mem_neighborFinset v b).mp hb).symm
    ((G.mem_neighborFinset a x).mp hax') ((G.mem_neighborFinset b x).mp hbx')
  exact (Finset.mem_erase.mp hax).1 heq.symm

/-- At most `N-1` distinct nonreturning walks of length two start at a fixed
vertex in a C₄-free graph. This is the local degree-capacity inequality. -/
theorem neighbor_degree_capacity (hC4 : ¬ (cycleGraph 4).IsContained G) (v : V) :
    ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ Fintype.card V - 1 := by
  have hcard :
      ((G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v)).card =
        ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
    rw [Finset.card_biUnion (deleted_neighbor_sets_disjoint G hC4 v)]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr
      ((G.mem_neighborFinset v u).mp hu).symm), G.card_neighborFinset_eq_degree]
  rw [← hcard]
  calc
    _ ≤ (Finset.univ.erase v).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxu).1, Finset.mem_univ x⟩
    _ = Fintype.card V - 1 := by simp

/-- Every vertex in a nonempty graph has room for its distinct nonreturning
walks of length two in the complementary N−1 vertices. -/
theorem local_degree_bound (free : ¬ (cycleGraph 4).IsContained G) (d : Nat)
    (lower : ∀ v, d ≤ G.degree v) (v : V) : G.degree v * (d-1) < Fintype.card V := by
  have h : G.degree v * (d-1) ≤ ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
    calc
      _ = ∑ _u ∈ G.neighborFinset v, (d-1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun u _ => Nat.sub_le_sub_right (lower u) 1)
  have upper := h.trans (neighbor_degree_capacity G free v)
  letI : Nonempty V := ⟨v⟩
  have pos := Fintype.card_pos (α := V)
  omega

/-- At the scheduled even factor degree, every actual deletion demand lies
between one and a constant depending solely on the square-root loss. -/
theorem demands (c : Nat) : ∃ B : Nat, ∀ n ≥ B,
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ¬ (cycleGraph 4).IsContained G →
    (∀ v, n.sqrt ≤ G.degree v + c) →
    let k := 2*((n.sqrt-c-1)/2)
    0 < k ∧ k%2=0 ∧ ∀ v, 1 ≤ G.degree v-k ∧ G.degree v-k ≤ 2*(c+1)+4 := by
  obtain ⟨B, hb⟩ := Erdos552.FactorCut.scheduledDemands c
  refine ⟨B, ?_⟩
  intro n hn G _ free low
  obtain ⟨hk,even,_,_,_,demand⟩ := hb n hn
  have lower (v : Fin n) : n.sqrt-c ≤ G.degree v := by have := low v; omega
  refine ⟨hk,even, fun v => demand (G.degree v) (lower v) ?_⟩
  simpa using local_degree_bound G free (n.sqrt-c) lower v

end Ramsey552.GraphDegree

/- Finset neighborhood expansion in the original Mathlib simple graph. -/
namespace Ramsey552.GraphExpansion
open SimpleGraph Finset Ramsey552.CutIncidence

variable {V : Type*}

private noncomputable def enumeration (s : Finset V) : Fin s.card ≃ ↥s :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm

private noncomputable def elem (s : Finset V) (fallback : V) (i : Nat) : V :=
  if h : i < s.card then ((enumeration s ⟨i,h⟩ : s) : V) else fallback

private theorem elem_mem (s : Finset V) (fallback : V) {i : Nat} (h : i < s.card) :
    elem s fallback i ∈ s := by simp [elem,h]

private theorem elem_inj (s : Finset V) (fallback : V) (i j : Nat)
    (hij : i < j) (hj : j < s.card) : elem s fallback i ≠ elem s fallback j := by
  intro h
  have hi : i < s.card := by omega
  simp only [elem, dif_pos hi, dif_pos hj] at h
  have eq := (enumeration s).injective (Subtype.ext h)
  exact (Nat.ne_of_lt hij) (congrArg Fin.val eq)

private theorem total_eq_sum (n : Nat) (f : Nat → Int) :
    total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, Finset.sum_range_succ, ih]

private theorem total_enum (s : Finset V) (fallback : V) (f : V → Int) :
    total s.card (fun i => f (elem s fallback i)) = ∑ v ∈ s, f v := by
  rw [total_eq_sum, ← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin s.card, f (elem s fallback i)) =
        ∑ i : Fin s.card, f ((enumeration s i : s) : V) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [elem,i.isLt]
    _ = ∑ v : s, f v := (enumeration s).sum_comp (fun v : s => f v)
    _ = ∑ v ∈ s, f v := by rw [Finset.univ_eq_attach, Finset.sum_attach s f]

/-- Cut-incidence second moment for arbitrary finite subsets of the carrier:
the scalar e counts, for each y in Y, the neighbors of y in X. -/
theorem finset_cut_square (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (X Y : Finset V) :
    let e : Int := ∑ y ∈ Y, ((X.filter (fun x => G.Adj x y)).card : Int)
    e*e ≤ (Y.card:Int)*(e + (X.card:Int)*((X.card:Int)-1)) := by
  classical
  by_cases zero : X = ∅
  · simp [zero]
  obtain ⟨v₀,_⟩ := Finset.nonempty_iff_ne_empty.mpr zero
  let rows := elem X v₀
  let cols := elem Y v₀
  let B := fun i u => decide (G.Adj (rows i) (cols u))
  have one (y : V) : total X.card (fun i => bit (decide (G.Adj (rows i) y))) =
      ((X.filter (fun x => G.Adj x y)).card : Int) := by
    change total X.card (fun i => (fun x => bit (decide (G.Adj x y))) (elem X v₀ i)) = _
    calc
      _ = ∑ x ∈ X, bit (decide (G.Adj x y)) :=
        total_enum X v₀ (fun x => bit (decide (G.Adj x y)))
      _ = ∑ x ∈ X, (if G.Adj x y then (1:Int) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases ha : G.Adj x y <;> simp [bit,ha]
      _ = _ := Finset.sum_boole _ _
  have all : total Y.card (col X.card B) =
      ∑ y ∈ Y, ((X.filter (fun x => G.Adj x y)).card : Int) :=
    (congrArg (total Y.card) (funext fun u => one (cols u))).trans
      (total_enum Y v₀ (fun y => ((X.filter (fun x => G.Adj x y)).card : Int)))
  have result := GraphCut.cut_square G free X.card Y.card rows cols
    (elem_inj X v₀) (elem_inj Y v₀)
  change total Y.card (col X.card B) * total Y.card (col X.card B) ≤
    (Y.card:Int)*(total Y.card (col X.card B) + (X.card:Int)*((X.card:Int)-1)) at result
  rwa [all] at result

/-- If Y contains all neighbors of X and every vertex of X has degree at least
d, the two-path incidence bound holds for the cardinalities of X and Y.
No disjointness assumption is needed. -/
theorem cover_bound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (X Y : Finset V) (d : Nat)
    (lower : ∀ v ∈ X, d ≤ G.degree v)
    (cover : ∀ v ∈ X, ∀ y, G.Adj v y → y ∈ Y) :
    d*d*X.card ≤ Y.card*(d+X.card) := by
  classical
  by_cases zero : X = ∅
  · simp [zero]
  obtain ⟨v₀,h₀⟩ := Finset.nonempty_iff_ne_empty.mpr zero
  let rows := elem X v₀
  let cols := elem Y v₀
  have hrow : ∀ i < X.card,
      (d : Int) ≤ total Y.card (fun u => bit (decide (G.Adj (rows i) (cols u)))) := by
    intro i hi
    have hmem : rows i ∈ X := elem_mem X v₀ hi
    have heq : Y.filter (fun y => G.Adj (rows i) y) = G.neighborFinset (rows i) := by
      ext y
      rw [Finset.mem_filter, G.mem_neighborFinset]
      exact ⟨And.right, fun h => ⟨cover _ hmem _ h,h⟩⟩
    change (d : Int) ≤ total Y.card (fun u => (fun y => bit (decide (G.Adj (rows i) y))) (elem Y v₀ u))
    have count : (∑ y ∈ Y, bit (decide (G.Adj (rows i) y))) = (G.degree (rows i) : Int) := by
      calc
        _ = ∑ y ∈ Y, (if G.Adj (rows i) y then (1:Int) else 0) := by
              apply Finset.sum_congr rfl
              intro y _
              by_cases ha : G.Adj (rows i) y <;> simp [bit,ha]
        _ = _ := by rw [Finset.sum_boole, heq, G.card_neighborFinset_eq_degree]
    calc
      (d : Int) ≤ (G.degree (rows i) : Int) := by exact_mod_cast lower _ hmem
      _ = ∑ y ∈ Y, bit (decide (G.Adj (rows i) y)) := count.symm
      _ = _ := (total_enum Y v₀ (fun y => bit (decide (G.Adj (rows i) y)))).symm
  have result := GraphCut.neighbor_expansion G free X.card Y.card (d:Int)
    (Finset.card_pos.mpr ⟨v₀,h₀⟩) (by positivity) rows cols
    (elem_inj X v₀) (elem_inj Y v₀) hrow
  have y0 : 0 ≤ (Y.card:Int) := by positivity
  have bound : (d:Int)*d*X.card ≤ (Y.card:Int)*(d+X.card) := result.trans (Int.mul_le_mul_of_nonneg_left (by omega) y0)
  exact_mod_cast bound

end Ramsey552.GraphExpansion

/- The numerical component argument applied to the components of an induced graph. -/
namespace Ramsey552.GraphToughness

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A cut with at least two remaining components has at most half as many
components as deleted vertices, at the stated degree/order threshold. -/
theorem component_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (d : Nat) (lower : ∀ v, d ≤ G.degree v)
    (W : Finset V) (scale : 15*Fintype.card V + 240*d < 16*(d*d))
    (two : 2 ≤ Nat.card (G.induce (↑(Wᶜ : Finset V) : Set V)).ConnectedComponent) :
    2 * Nat.card (G.induce (↑(Wᶜ : Finset V) : Set V)).ConnectedComponent ≤ W.card := by
  classical
  let D : Finset V := Wᶜ
  let H : SimpleGraph D := G.induce (↑D : Set V)
  let K := H.ConnectedComponent
  letI : Finite K := inferInstanceAs (Finite H.ConnectedComponent)
  letI : Fintype K := Fintype.ofFinite K
  let owner : D → K := H.connectedComponentMk
  have owner_surj : Function.Surjective owner := fun c => Quot.exists_rep c
  let rep (c : K) : D := Classical.choose (owner_surj c)
  have rep_owner (c : K) : owner (rep c) = c := Classical.choose_spec (owner_surj c)
  have edge_owner {x y : D} (h : G.Adj x.val y.val) : owner x = owner y :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (G := H) h
  let counts (c : K) := ((Finset.univ : Finset D).filter (fun v => owner v = c)).card
  let chosen (A : Finset K) := (Finset.univ : Finset D).filter (fun v => owner v ∈ A)
  let chunk (A : Finset K) : Finset V := (chosen A).image (fun v : D => (v : V))
  have chunk_card (A : Finset K) : (chunk A).card = ∑ c ∈ A, counts c := by
    change ((chosen A).image Subtype.val).card = _
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset D) A owner).symm
  have chunk_cover (A : Finset K) : ∀ x ∈ chunk A, ∀ y, G.Adj x y → y ∈ W ∪ chunk A := by
    intro x hx y hxy
    by_cases hy : y ∈ W
    · exact Finset.mem_union_left _ hy
    · apply Finset.mem_union_right
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      let v : D := ⟨y, Finset.mem_compl.mpr hy⟩
      apply Finset.mem_image.mpr
      refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,rfl⟩
      have eq : owner u = owner v := edge_owner hxy
      rw [← eq]
      exact (Finset.mem_filter.mp hu).2
  let keys : List K := (Finset.univ : Finset K).toList
  let parts := keys.map counts
  have klen : parts.length = Fintype.card K := by simp [parts,keys]
  have tot : W.card + parts.sum = Fintype.card V := by
    change W.card + (keys.map counts).sum = _
    rw [← List.sum_toFinset counts (Finset.nodup_toList (Finset.univ : Finset K))]
    change W.card + (Finset.univ.toList.toFinset.sum counts) = _
    rw [Finset.toList_toFinset]
    have all : ∑ c : K, counts c = Fintype.card D := by
      simpa [counts] using
        Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset D) (Finset.univ : Finset K) owner
    rw [all, Fintype.card_coe]
    exact W.card_add_card_compl
  have pos : ∀ a ∈ parts, 0 < a := by
    intro a ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    exact Finset.card_pos.mpr ⟨rep c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rep_owner c⟩⟩
  have unions : ∀ L : List Nat, L.Sublist parts →
      ∃ g : Nat, g ≤ W.card + L.sum ∧ d*d*L.sum ≤ g*(d + L.sum) := by
    intro L hL
    obtain ⟨J,sub,rfl⟩ := List.sublist_map_iff.mp hL
    have distinct : J.Nodup := sub.nodup (Finset.nodup_toList _)
    let A := J.toFinset
    have size : (chunk A).card = (J.map counts).sum :=
      (chunk_card A).trans (List.sum_toFinset counts distinct)
    have inc := GraphExpansion.cover_bound G free (chunk A) (W ∪ chunk A) d
      (fun x _ => lower x) (chunk_cover A)
    refine ⟨(W ∪ chunk A).card, ?_, ?_⟩
    · simpa only [← size] using Finset.card_union_le W (chunk A)
    · simpa only [← size] using inc
  let R : Finset V := (Finset.univ : Finset K).image (fun c => (rep c : V))
  have rinj : Function.Injective (fun c => (rep c : V)) := by
    intro a b eq
    have eq' : rep a = rep b := Subtype.ext eq
    exact (rep_owner a).symm.trans ((congrArg owner eq').trans (rep_owner b))
  have rsize : R.card = parts.length := by
    rw [klen]
    simpa only [R,Finset.card_image_of_injective _ rinj, Finset.card_univ]
  have indep : ∀ x ∈ R, ∀ y, G.Adj x y → y ∈ Rᶜ := by
    intro x hx y hxy
    apply Finset.mem_compl.mpr
    intro hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    have eq : owner (rep a) = owner (rep b) := edge_owner hxy
    rw [rep_owner,rep_owner] at eq
    subst b
    exact G.irrefl hxy
  have representatives : ∃ g : Nat, parts.length + g ≤ Fintype.card V ∧
      d*d*parts.length ≤ g*(d + parts.length) := by
    have inc := GraphExpansion.cover_bound G free R Rᶜ d (fun x _ => lower x) indep
    exact ⟨Rᶜ.card, by rw [← rsize]; exact R.card_add_card_compl.le,
      by simpa only [← rsize] using inc⟩
  have two' : 2 ≤ parts.length := by
    rw [klen, ← Nat.card_eq_fintype_card]
    exact two
  have out := Erdos552.ExpansionThreshold.componentBound parts two' pos tot scale unions representatives
  rw [klen, ← Nat.card_eq_fintype_card] at out
  exact out

end Ramsey552.GraphToughness

/- Verify the Tutte inequality for actual cuts of the original simple graph. -/
namespace Ramsey552.GraphFactorCut

open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbors on the far side of a cut can be counted in either direction. -/
theorem cross_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    (∑ v ∈ T, ((S.filter (fun w => G.Adj w v)).card : Int)) =
      ∑ w ∈ S, ((T.filter (fun v => G.Adj v w)).card : Int) := by
  classical
  calc
    _ = ∑ v ∈ T, ∑ w ∈ S, (if G.Adj w v then (1 : Int) else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      exact (Finset.sum_boole (fun w => G.Adj w v) S).symm
    _ = ∑ w ∈ S, ∑ v ∈ T, (if G.Adj w v then (1 : Int) else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [G.adj_comm w, Finset.sum_boole]

/-- Delete S from each neighborhood of a vertex in T. The sum of the
remaining degrees is bounded below by d|T| minus the number of crossing edges. -/
theorem residual_lower (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V)
    (d : Nat) (lower : ∀ v, d ≤ G.degree v) :
    (d : Int)*T.card - (∑ w ∈ S, ((T.filter (fun v => G.Adj v w)).card : Int)) ≤
      ∑ v ∈ T, (((G.neighborFinset v) \ S).card : Int) := by
  classical
  rw [← cross_sum G S T]
  have per (v : V) : (d : Int) ≤ ((G.neighborFinset v \ S).card : Int) +
      ((S.filter (fun w => G.Adj w v)).card : Int) := by
    have sets : S.filter (fun w => G.Adj w v) = G.neighborFinset v ∩ S := by
      ext w
      simp only [mem_filter, mem_inter, G.mem_neighborFinset, G.adj_comm w v, and_comm]
    rw [sets, ← Nat.cast_add, Finset.card_sdiff_add_card_inter, G.card_neighborFinset_eq_degree]
    exact_mod_cast lower v
  have summ := Finset.sum_le_sum (s := T) (fun v _ => per v)
  rw [Finset.sum_add_distrib] at summ
  simpa [mul_comm, sub_le_iff_le_add] using summ

/-- For a deletion set of size at least two, every undercount of the actual
connected components satisfies the finite f-factor cut inequality. -/
theorem large_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (S T : Finset V) (disj : Disjoint S T)
    (d c b : Nat) (lower : ∀ v, d ≤ G.degree v) (near : Fintype.card V ≤ (d+c)^2)
    (scale : 45*c+240 < d) (mix : (4*b+2)+(3*(2*b+1)+1)*(c+(4*b+2)) ≤ d)
    (large : 2 ≤ S.card+T.card) (f : V → Nat) (fl : ∀ v, 1 ≤ f v) (fu : ∀ v, f v ≤ b)
    (q : Nat) (odd : q ≤ Nat.card (G.induce (↑((S ∪ T)ᶜ : Finset V) : Set V)).ConnectedComponent) :
    (q : Int) ≤ (∑ v ∈ S, (f v : Int)) +
      (∑ v ∈ T, (((G.neighborFinset v) \ S).card : Int)) - ∑ v ∈ T, (f v : Int) := by
  classical
  have union_card : (S ∪ T).card = S.card+T.card := Finset.card_union_of_disjoint disj
  have size : S.card+T.card ≤ Fintype.card V := by
    rw [← union_card]
    exact Finset.card_le_univ _
  have hq : 2*q ≤ S.card + T.card := by
    by_cases h : 2 ≤ Nat.card (G.induce (↑((S ∪ T)ᶜ : Finset V) : Set V)).ConnectedComponent
    · have hc := GraphToughness.component_bound G free d lower (S ∪ T)
          (Erdos552.ExpansionThreshold.threshold scale near) h
      rw [union_card] at hc
      omega
    · omega
  let e : Int := ∑ w ∈ S, ((T.filter (fun v => G.Adj v w)).card : Int)
  let r : Int := ∑ v ∈ T, (((G.neighborFinset v) \ S).card : Int)
  have hs : (S.card : Int) ≤ ∑ v ∈ S, (f v : Int) := by
    simpa using Finset.sum_le_sum (s := S) (fun v _ => (show (1:Int) ≤ f v by exact_mod_cast fl v))
  have ht : (∑ v ∈ T, (f v : Int)) ≤ (b:Int)*T.card := by
    simpa [mul_comm] using Finset.sum_le_sum (s := T) (fun v _ => (show (f v:Int) ≤ b by exact_mod_cast fu v))
  have rn : 0 ≤ r := by dsimp [r]; positivity
  have rl : (d:Int)*T.card-e ≤ r := residual_lower G S T d lower
  have sq : e*e ≤ (S.card:Int)*(e+(T.card:Int)*((T.card:Int)-1)) :=
    GraphExpansion.finset_cut_square G free T S
  have existsP : ∃ p : Nat, S.card < (2*b+1)*T.card → S.card ≤ p*p ∧ p+(4*b+2) ≤ d := by
    by_cases cut : S.card < (2*b+1)*T.card
    · obtain ⟨p, hp, hd⟩ := Erdos552.DegreeThreshold.cutSquare size (Nat.le_of_lt cut) near mix
      exact ⟨p, fun _ => ⟨hp, hd⟩⟩
    · exact ⟨0, fun h => False.elim (cut h)⟩
  obtain ⟨p,hp⟩ := existsP
  have ar := Erdos552.FactorArithmetic.tutteCut S.card T.card e q d b p _ _ r
    (by positivity) (by positivity) (by exact_mod_cast hq) hs ht rn rl sq
  have out := ar (by
    intro h
    have hn : S.card < (2*b+1)*T.card := by exact_mod_cast h
    obtain ⟨a,z⟩ := hp hn
    exact ⟨by positivity, by exact_mod_cast a, by exact_mod_cast z⟩)
  change (q:Int) ≤ _ + r - _
  omega

end Ramsey552.GraphFactorCut

namespace Ramsey552.GraphFactorLocal
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A deletion factor of degree deg(v)−k leaves a spanning k-regular graph. -/
theorem complement_factor (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (sub : F ≤ G) (k : Nat) (lower : ∀ v, k ≤ G.degree v)
    (deleted : ∀ v, F.degree v = G.degree v-k) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ [DecidableRel H.Adj] (v : V), H.degree v = k := by
  classical
  refine ⟨G \ F, sdiff_le, ?_⟩
  intro _ v
  have hsub : F.neighborFinset v ⊆ G.neighborFinset v := by
    intro w h
    exact (G.mem_neighborFinset v w).mpr (sub ((F.mem_neighborFinset v w).mp h))
  change ((G \ F).neighborFinset v).card = k
  rw [SimpleGraph.neighborFinset_sdiff, Finset.card_sdiff_of_subset hsub,
      G.card_neighborFinset_eq_degree, F.card_neighborFinset_eq_degree, deleted]
  have := lower v
  omega

/-- Cuts of size zero or one. At the empty cut the exceptional count is
zero whenever the connected graph has even total demand. -/
theorem small_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (S T : Finset V) (disj : Disjoint S T)
    (d b : Nat) (lower : ∀ v, d ≤ G.degree v) (scale : 15*Fintype.card V+240*d<16*(d*d))
    (large : b+1 ≤ d) (small : S.card+T.card ≤ 1) (f : V → Nat)
    (fl : ∀ v, 1 ≤ f v) (fu : ∀ v, f v ≤ b) (q : Nat)
    (empty : S = ∅ → T = ∅ → q = 0)
    (odd : q ≤ Nat.card (G.induce (↑((S ∪ T)ᶜ : Finset V) : Set V)).ConnectedComponent) :
    (q : Int) ≤ (∑ v ∈ S, (f v : Int)) +
      (∑ v ∈ T, (((G.neighborFinset v) \ S).card : Int)) - ∑ v ∈ T, (f v : Int) := by
  classical
  have qsmall : q ≤ 1 := by
    by_contra! h
    have two : 2 ≤ Nat.card (G.induce (↑((S ∪ T)ᶜ : Finset V) : Set V)).ConnectedComponent := by omega
    have hit := GraphToughness.component_bound G free d lower (S ∪ T) scale two
    rw [Finset.card_union_of_disjoint disj] at hit
    omega
  by_cases z : S = ∅
  · subst S
    by_cases w : T = ∅
    · simp [w,empty rfl w]
    · have card : T.card = 1 := by
        have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr w)
        simp only [Finset.card_empty,zero_add] at small
        omega
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp card
      simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sdiff_empty, zero_add, G.card_neighborFinset_eq_degree]
      have := fu v
      have := lower v
      omega
  · have spos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
    have t0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    have card : S.card = 1 := by omega
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp card
    simp only [t0, Finset.sum_singleton, Finset.sum_empty, add_zero, sub_zero]
    have := fl v
    omega

end Ramsey552.GraphFactorLocal

namespace Ramsey552.RestoreComponent

/-- Reachability by a finite edge path, with paths of length zero allowed. -/
inductive Walk {V : Type} (E : V → V → Prop) : V → V → Prop where
  | refl (v : V) : Walk E v v
  | tail {a b c : V} : Walk E a b → E b c → Walk E a c

private theorem append {V : Type} {E : V → V → Prop} {x y z : V}
    (h : Walk E x y) (k : Walk E y z) : Walk E x z := by
  induction k with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

private theorem reverse {V : Type} {E : V → V → Prop}
    (symm : ∀ u v, E u v → E v u) {x y : V} (h : Walk E x y) : Walk E y x := by
  induction h with
  | refl => exact .refl _
  | tail h e ih => exact append (.tail (.refl _) (symm _ _ e)) ih

/-- Restoring exactly one vertex. none is adjacent to its specified links;
all old adjacency is preserved on some vertices. -/
def Added {V : Type} (E : V → V → Prop) (links : V → Prop) : Option V → Option V → Prop
  | none, none => False
  | none, some x => links x
  | some x, none => links x
  | some x, some y => E x y

def Touched {V : Type} (E : V → V → Prop) (links : V → Prop) (x : V) : Prop :=
  ∃ u, links u ∧ Walk E u x

/-- Explicit description of the restored component partition. -/
def Merged {V : Type} (E : V → V → Prop) (links : V → Prop) : Option V → Option V → Prop
  | none, none => True
  | none, some y => Touched E links y
  | some x, none => Touched E links x
  | some x, some y => Walk E x y ∨ Touched E links x ∧ Touched E links y

private theorem extendTouched {V : Type} {E : V → V → Prop} {l : V → Prop} {x y : V}
    (hx : Touched E l x) (path : Walk E x y) : Touched E l y := by
  obtain ⟨u, hu, h⟩ := hx
  exact ⟨u,hu,append h path⟩

private theorem transMerged {V : Type} {E : V → V → Prop} {l : V → Prop}
    (symm : ∀ u v, E u v → E v u) {x y z : Option V}
    (h : Merged E l x y) (k : Merged E l y z) : Merged E l x z := by
  cases x <;> cases y <;> cases z
  · trivial
  · exact k
  · trivial
  · rcases k with ky | ⟨_,kz⟩
    · exact extendTouched h ky
    · exact kz
  · exact h
  · exact Or.inr ⟨h,k⟩
  · rcases h with hxy | ⟨hx,_⟩
    · exact extendTouched k (reverse symm hxy)
    · exact hx
  · rcases h with hxy | ⟨hx,hy⟩
    · rcases k with kyz | ⟨ky,kz⟩
      · exact Or.inl (append hxy kyz)
      · exact Or.inr ⟨extendTouched ky (reverse symm hxy),kz⟩
    · rcases k with kyz | ⟨_,kz⟩
      · exact Or.inr ⟨hx,extendTouched hy kyz⟩
      · exact Or.inr ⟨hx,kz⟩

private theorem edgeMerged {V : Type} {E : V → V → Prop} {l : V → Prop} {x y : Option V}
    (e : Added E l x y) : Merged E l x y := by
  cases x <;> cases y
  · trivial
  · exact ⟨_,e,.refl _⟩
  · exact ⟨_,e,.refl _⟩
  · exact Or.inl (.tail (.refl _) e)

private theorem liftWalk {V : Type} {E : V → V → Prop} {l : V → Prop} {x y : V}
    (w : Walk E x y) : Walk (Added E l) (some x) (some y) := by
  induction w with
  | refl => exact .refl _
  | tail _ e ih => exact .tail ih e

private theorem fromNew {V : Type} {E : V → V → Prop} {l : V → Prop} {x : V}
    (h : Touched E l x) : Walk (Added E l) none (some x) := by
  obtain ⟨v,hv,p⟩ := h
  exact append (show Walk (Added E l) none (some v) from .tail (.refl _) hv) (liftWalk p)

private theorem symmetricAdded {V : Type} {E : V → V → Prop} {l : V → Prop}
    (symm : ∀ u v, E u v → E v u) : ∀ x y, Added E l x y → Added E l y x := by
  intro x y e
  cases x <;> cases y
  · exact e
  · exact e
  · exact e
  · exact symm _ _ e

/-- The restored vertex joins exactly the old components containing one of
its neighbors. All other old components retain their vertex sets. -/
theorem restoredReachability {V : Type} {E : V → V → Prop} {l : V → Prop}
    (symm : ∀ u v, E u v → E v u) (x y : Option V) :
    Walk (Added E l) x y ↔ Merged E l x y := by
  constructor
  · intro w
    induction w with
    | refl => cases x <;> first | trivial | exact Or.inl (.refl _)
    | tail _ e ih => exact transMerged symm ih (edgeMerged e)
  · intro h
    cases x <;> cases y
    · exact .refl _
    · exact fromNew h
    · exact reverse (symmetricAdded symm) (fromNew h)
    · rcases h with w | ⟨hx,hy⟩
      · exact liftWalk w
      · exact append (reverse (symmetricAdded symm) (fromNew hx)) (fromNew hy)

/-- Odd-component count of a finite list of component sizes. -/
def oddCount : List Nat → Nat
  | [] => 0
  | n::ns => n%2 + oddCount ns

private theorem oddAppend (xs ys : List Nat) : oddCount (xs++ys) = oddCount xs + oddCount ys := by
  induction xs with
  | nil => simp [oddCount]
  | cons a xs ih => simp [oddCount, ih, Nat.add_assoc]

/-- With at most two old components joined, adding one vertex decreases
the number of deletions by one and never decreases the Tutte deficiency.
The component lists enumerate sizes; the untouched list is arbitrary. -/
theorem deficiencyMonotone (touched untouched : List Nat) (h : touched.length ≤ 2) (y : Nat) :
    (oddCount (touched ++ untouched):Int) - (y+1:Int) ≤
    (oddCount ((1+touched.sum)::untouched):Int) - (y:Int) := by
  rw [oddAppend]
  cases touched with
  | nil => simp [oddCount]; omega
  | cons a xs =>
    cases xs with
    | nil => simp [oddCount]; omega
    | cons b xs =>
      cases xs with
      | nil => simp [oddCount]; omega
      | cons c xs => simp at h


end Ramsey552.RestoreComponent

namespace Ramsey552.RestoreCases
open Ramsey552.RestoreComponent

/-- The full half-edge matching gadget. Ports have fixed external partners
and every dummy is joined to all ports at the same original vertex. -/
structure Gadget (V P Q : Type) where
  atPort : P → V
  atDummy : Q → V
  opposite : P → P
  involution : ∀ p, opposite (opposite p) = p
  external : ∀ p, atPort (opposite p) ≠ atPort p

variable {V P Q : Type}
abbrev Tok (P Q : Type) := Sum P Q

def Adj (G : Gadget V P Q) : Tok P Q → Tok P Q → Prop
  | .inl p, .inl t => G.opposite p = t
  | .inl p, .inr q => G.atPort p = G.atDummy q
  | .inr q, .inl p => G.atDummy q = G.atPort p
  | .inr _, .inr _ => False

theorem adjSymm (G : Gadget V P Q) (a b : Tok P Q) (h : Adj G a b) : Adj G b a := by
  cases a with
  | inl p =>
    cases b with
    | inl t => change G.opposite p = t at h; subst t; exact G.involution p
    | inr q => exact h.symm
  | inr q => cases b with
    | inl p => exact h.symm
    | inr _ => exact h

abbrev Live (s : Tok P Q → Prop) := {x // s x}

def Residual (G : Gadget V P Q) (s : Tok P Q → Prop) (x y : Live s) := Adj G x.val y.val

def Link (G : Gadget V P Q) (s : Tok P Q → Prop) (a : Tok P Q) (x : Live s) := Adj G a x.val

/-- A finite list of actual neighboring vertices meeting every connected
component that touches the restored token. -/
structure Anchors (G : Gadget V P Q) (s : Tok P Q → Prop) (a : Tok P Q)
    (n : Nat) where
  representatives : List (Live s)
  bound : representatives.length ≤ n
  incident : ∀ r ∈ representatives, Link G s a r
  covers : ∀ x, Link G s a x → ∃ r ∈ representatives, Walk (Residual G s) r x

private theorem append {X : Type} {E : X → X → Prop} {a b c : X} (h : Walk E a b) (j : Walk E b c) :
    Walk E a c := by
  induction j with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

/-- These representatives classify all touched vertices, including those
reachable only through other vertices of the same surviving component. -/
theorem anchorComponents (G : Gadget V P Q) (s : Tok P Q → Prop) (a : Tok P Q) (n : Nat)
    (A : Anchors G s a n) (x : Live s) :
    Touched (Residual G s) (Link G s a) x ↔
      ∃ r ∈ A.representatives, Walk (Residual G s) r x := by
  constructor
  · rintro ⟨u,hu,w⟩
    obtain ⟨r,hr,p⟩ := A.covers u hu
    exact ⟨r,hr,append p w⟩
  · rintro ⟨r,hr,w⟩
    exact ⟨r,A.incident _ hr,w⟩

/-- S restores a dummy after all local ports have been removed. -/
def sDummy (G : Gadget V P Q) (s : Tok P Q → Prop) (q : Q)
    (noPorts : ∀ p, G.atPort p = G.atDummy q → ¬s (.inl p)) :
    Anchors G s (.inr q) 0 where
  representatives := []
  bound := by simp
  incident := by simp
  covers := by
    intro ⟨x,hx⟩ link
    cases x with
    | inl p => exact False.elim (noPorts p link.symm hx)
    | inr _ => exact False.elim link

/-- Add a port's external partner, when live, to representatives covering
all of the adjacent local dummies. -/
private noncomputable def portAnchors (G : Gadget V P Q) (s : Tok P Q → Prop) (p : P)
    (ps : List (Live s)) (n : Nat) (size : ps.length ≤ n)
    (actual : ∀ r ∈ ps, Link G s (.inl p) r)
    (localCover : ∀ q (hq : s (.inr q)), G.atPort p = G.atDummy q →
      ∃ r ∈ ps, Walk (Residual G s) r ⟨.inr q,hq⟩) :
    Anchors G s (.inl p) (n+1) := by
  classical
  by_cases he : s (.inl (G.opposite p))
  · let e : Live s := ⟨.inl (G.opposite p),he⟩
    refine ⟨e::ps,by simp; omega,?_,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with eq | hr
      · subst r; exact rfl
      · exact actual r hr
    · intro ⟨x,hx⟩ link
      cases x with
      | inl t =>
        change G.opposite p=t at link
        subst t
        exact ⟨e,by simp,.refl _⟩
      | inr q =>
        obtain ⟨r,hr,path⟩ := localCover q hx link
        exact ⟨r,List.mem_cons_of_mem _ hr,path⟩
  · refine ⟨ps,by omega,actual,?_⟩
    intro ⟨x,hx⟩ link
    cases x with
    | inl t =>
      change G.opposite p=t at link
      subst t
      exact False.elim (he hx)
    | inr q => exact localCover q hx link

/-- T restores a port while all local dummies remain deleted. -/
noncomputable def tPort (G : Gadget V P Q) (s : Tok P Q → Prop) (p : P)
    (noDummies : ∀ q, G.atPort p = G.atDummy q → ¬s (.inr q)) :
    Anchors G s (.inl p) 1 :=
  portAnchors G s p [] 0 (by simp) (by simp)
    (fun q hq eq => False.elim (noDummies q eq hq))

/-- U restores a dummy with a previously surviving dummy and port. Every
neighbor is in the component containing the chosen local port. -/
def uDummy (G : Gadget V P Q) (s : Tok P Q → Prop) (q q₀ : Q) (p₀ : P)
    (hq₀ : s (.inr q₀)) (hp₀ : s (.inl p₀))
    (eqQ : G.atDummy q₀ = G.atDummy q) (eqP : G.atPort p₀ = G.atDummy q) :
    Anchors G s (.inr q) 1 where
  representatives := [⟨.inl p₀,hp₀⟩]
  bound := by simp
  incident := by
    intro r hr
    have eq : r=⟨.inl p₀,hp₀⟩ := List.mem_singleton.mp hr
    subst r; exact eqP.symm
  covers := by
    intro ⟨x,hx⟩ link
    cases x with
    | inr _ => exact False.elim link
    | inl t =>
      refine ⟨⟨.inl p₀,hp₀⟩,by simp,?_⟩
      have first : Residual G s ⟨.inl p₀,hp₀⟩ ⟨.inr q₀,hq₀⟩ := eqP.trans eqQ.symm
      have second : Residual G s ⟨.inr q₀,hq₀⟩ ⟨.inl t,hx⟩ := eqQ.trans link
      exact .tail (.tail (.refl _) first) second

/-- U restores a port. Its local dummies all reach the chosen surviving
dummy through a previously surviving port. Its only remaining potential
neighbor is its unique external counterpart. -/
noncomputable def uPort (G : Gadget V P Q) (s : Tok P Q → Prop) (p p₀ : P) (q₀ : Q)
    (hp₀ : s (.inl p₀)) (hq₀ : s (.inr q₀))
    (eqP : G.atPort p₀ = G.atPort p) (eqQ : G.atDummy q₀ = G.atPort p) :
    Anchors G s (.inl p) 2 := by
  apply portAnchors G s p [⟨.inr q₀,hq₀⟩] 1 (by simp)
  · intro r hr
    have eq : r=⟨.inr q₀,hq₀⟩ := List.mem_singleton.mp hr
    subst r; exact eqQ.symm
  · intro q hq eq
    refine ⟨⟨.inr q₀,hq₀⟩,by simp,?_⟩
    have first : Residual G s ⟨.inr q₀,hq₀⟩ ⟨.inl p₀,hp₀⟩ := eqQ.trans eqP.symm
    have second : Residual G s ⟨.inl p₀,hp₀⟩ ⟨.inr q,hq⟩ := eqP.trans eq
    exact .tail (.tail (.refl _) first) second

end Ramsey552.RestoreCases

namespace Ramsey552.NormalizeCuts
open Ramsey552.RestoreCases Ramsey552.RestoreComponent

inductive Class where
  | s | t | u
  deriving DecidableEq

/-- The normalized deletion is determined only by the original live set. -/
noncomputable def kind {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop)
    (v : V) : Class := by
  classical
  exact if ∃ p, G.atPort p = v ∧ start (.inl p) then
      if ∃ q, G.atDummy q = v ∧ start (.inr q) then .u else .t
    else .s

def target {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop) : Tok P Q → Prop
  | .inl p => kind G start (G.atPort p) ≠ .s
  | .inr q => kind G start (G.atDummy q) ≠ .t

/-- Directly verifies that normalization is by restoration only. -/
theorem extendsStart {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop)
    (x : Tok P Q) (hx : start x) : target G start x := by
  classical
  cases x with
  | inl p =>
    have hp : ∃ r, G.atPort r=G.atPort p ∧ start (.inl r) := ⟨p,rfl,hx⟩
    by_cases h : ∃ r, G.atDummy r=G.atPort p ∧ start (.inr r) <;>
      simp [target,kind,hp,h]
  | inr q =>
    have hq : ∃ r, G.atDummy r=G.atDummy q ∧ start (.inr r) := ⟨q,rfl,hx⟩
    by_cases h : ∃ r, G.atPort r=G.atDummy q ∧ start (.inl r) <;>
      simp [target,kind,hq,h]

private theorem witnesses {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop)
    (v : V) (hu : kind G start v = .u) :
    (∃ p, G.atPort p=v ∧ start (.inl p)) ∧ (∃ q, G.atDummy q=v ∧ start (.inr q)) := by
  classical
  unfold kind at hu
  split at hu
  · rename_i h
    split at hu
    · exact ⟨h,by assumption⟩
    · contradiction
  · contradiction

private def widen {V P Q : Type} {G : Gadget V P Q} {live : Tok P Q → Prop} {x n}
    (A : Anchors G live x n) (size : n≤2) : Anchors G live x 2 :=
  ⟨A.representatives,Nat.le_trans A.bound size,A.incident,A.covers⟩

/-- Any intermediate residual set between the initial and normalized sets
admits every remaining restoration, in any order. The concrete anchors
are actual surviving neighbors, and there are at most two. -/
noncomputable def next {V P Q : Type} (G : Gadget V P Q) (start live : Tok P Q → Prop)
    (contains : ∀ x, start x → live x)
    (within : ∀ x, live x → target G start x)
    (x : Tok P Q) (allowed : target G start x) : Anchors G live x 2 := by
  classical
  cases x with
  | inl p =>
    cases hk : kind G start (G.atPort p) with
    | s => exact False.elim (allowed hk)
    | t =>
      apply widen (tPort G live p ?_) (by decide)
      intro q e hq
      have no := within (.inr q) hq
      change kind G start (G.atDummy q) ≠ .t at no
      exact no (e ▸ hk)
    | u =>
      have both := witnesses G start _ hk
      let p₀ := Classical.choose both.1
      let q₀ := Classical.choose both.2
      have hp := (Classical.choose_spec both.1).1
      have lp := (Classical.choose_spec both.1).2
      have hq := (Classical.choose_spec both.2).1
      have lq := (Classical.choose_spec both.2).2
      exact uPort G live p p₀ q₀ (contains _ lp) (contains _ lq) hp hq
  | inr q =>
    cases hk : kind G start (G.atDummy q) with
    | s =>
      apply widen (sDummy G live q ?_) (by decide)
      intro p e hp
      have no := within (.inl p) hp
      change kind G start (G.atPort p) ≠ .s at no
      exact no (e.symm ▸ hk)
    | t => exact False.elim (allowed hk)
    | u =>
      have both := witnesses G start _ hk
      let p₀ := Classical.choose both.1
      let q₀ := Classical.choose both.2
      have hp := (Classical.choose_spec both.1).1
      have lp := (Classical.choose_spec both.1).2
      have hq := (Classical.choose_spec both.2).1
      have lq := (Classical.choose_spec both.2).2
      exact widen (uDummy G live q q₀ p₀ (contains _ lq) (contains _ lp) hq hp) (by decide)


def insertToken {P Q : Type} (live : Tok P Q → Prop) (a : Tok P Q) (z : Tok P Q) : Prop :=
  z=a ∨ live z

/-- The option-type one-vertex construction is the actual residual graph
of the full gadget after restoring the token. -/
def inserted {P Q : Type} (live : Tok P Q → Prop) (a : Tok P Q) :
    Option (Live live) → Live (insertToken live a)
  | none => ⟨a,.inl rfl⟩
  | some x => ⟨x.val,.inr x.property⟩

theorem insertedInjective {P Q : Type} (live : Tok P Q → Prop) (a : Tok P Q) (dead : ¬live a)
    (x y : Option (Live live)) (eq : inserted live a x = inserted live a y) : x=y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some z =>
      have e : a=z.val := congrArg (fun t : Live (insertToken live a) => t.val) eq
      exact False.elim (dead (by rw [e]; exact z.property))
  | some z =>
    cases y with
    | none =>
      have e : z.val=a := congrArg (fun t : Live (insertToken live a) => t.val) eq
      exact False.elim (dead (by rw [← e]; exact z.property))
    | some w =>
      have e : z.val=w.val := congrArg (fun t : Live (insertToken live a) => t.val) eq
      exact congrArg some (Subtype.ext e)

theorem insertedSurjective {P Q : Type} (live : Tok P Q → Prop) (a : Tok P Q)
    (y : Live (insertToken live a)) : ∃ x, inserted live a x=y := by
  rcases y with ⟨z,h⟩
  rcases h with eq | hz
  · subst z; exact ⟨none,rfl⟩
  · exact ⟨some ⟨z,hz⟩,rfl⟩

private theorem noLoop {V P Q : Type} (G : Gadget V P Q) (a : Tok P Q) : ¬Adj G a a := by
  cases a with
  | inl p => intro he; exact G.external p (congrArg G.atPort he)
  | inr _ => exact id

theorem insertedAdjacency {V P Q : Type} (G : Gadget V P Q) (live : Tok P Q → Prop)
    (a : Tok P Q) (x y : Option (Live live)) :
    Added (Residual G live) (Link G live a) x y ↔
      Residual G (insertToken live a) (inserted live a x) (inserted live a y) := by
  cases x with
  | none => cases y with
    | none => exact ⟨False.elim,fun h => False.elim (noLoop G a h)⟩
    | some _ => rfl
  | some z => cases y with
    | none => exact ⟨adjSymm G a z.val,adjSymm G z.val a⟩
    | some _ => rfl


end Ramsey552.NormalizeCuts

namespace Ramsey552.FiniteRestore
open Ramsey552.RestoreComponent

/-- Labels classify path components. Unused labels contribute zero. -/
structure Coding (V I : Type) (E : V → V → Prop) where
  owner : V → I
  correct : ∀ x y, Walk E x y ↔ owner x = owner y

/-- Two possibly empty slots for touched classes, plus untouched classes. -/
def mergeOwner {V J : Type} (o : V → Sum Bool J) : Option V → Option J
  | none => none
  | some x => match o x with
    | .inl _ => none
    | .inr j => some j

def IsTouched {J : Type} : Sum Bool J → Prop
  | .inl _ => True
  | .inr _ => False

/-- Classifies the actual path relation after restoring a vertex. -/
def restoreCode {V J : Type} {E : V → V → Prop} {l : V → Prop}
    (symm : ∀ u v, E u v → E v u) (P : Coding V (Sum Bool J) E)
    (touch : ∀ x, Touched E l x ↔ IsTouched (P.owner x)) :
    Coding (Option V) (Option J) (Added E l) where
  owner := mergeOwner P.owner
  correct := by
    intro x y
    rw [restoredReachability symm]
    cases x with
    | none =>
      cases y with
      | none => simp [Merged, mergeOwner]
      | some v => cases hv : P.owner v <;> simp [Merged, mergeOwner, touch, hv, IsTouched]
    | some u =>
      cases y with
      | none => cases hu : P.owner u <;> simp [Merged, mergeOwner, touch, hu, IsTouched]
      | some v =>
        cases hu : P.owner u <;> cases hv : P.owner v <;>
          simp [Merged, mergeOwner, touch, hu, hv, IsTouched, P.correct]

/-- Cardinality of a class in a vertex enumeration. -/
def pop {V I : Type} [DecidableEq I] (o : V → I) (i : I) : List V → Nat
  | [] => 0
  | v::vs => (if o v = i then 1 else 0) + pop o i vs

private theorem oldSlots {V J : Type} [DecidableEq J] (o : V → Sum Bool J) (vs : List V) :
    pop (mergeOwner o) none (vs.map some) =
      pop o (.inl false) vs + pop o (.inl true) vs := by
  induction vs with
  | nil => simp [pop]
  | cons v vs ih =>
    cases ho : o v with
    | inl b => cases b <;> simp [pop, mergeOwner, ho, ih] <;> omega
    | inr j => simp [pop, mergeOwner, ho, ih]

private theorem keepSlot {V J : Type} [DecidableEq J] (o : V → Sum Bool J)
    (j : J) (vs : List V) :
    pop (mergeOwner o) (some j) (vs.map some) = pop o (.inr j) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => cases ho : o v <;> simp [pop, mergeOwner, ho, ih]

/-- Number of odd classes of the path relation in a finite coding. -/
def codedOdd {V I : Type} [DecidableEq I] {E : V → V → Prop} (P : Coding V I E)
    (vs : List V) (labels : List I) : Nat :=
  oddCount (labels.map (fun i => pop P.owner i vs))

structure Enumeration (V : Type) where
  elems : List V
  nodup : elems.Nodup
  covers : ∀ v, v ∈ elems

/-- Adding a vertex adjacent to at most two occupied reachability classes
never lowers the deficiency. The finite vertex and label enumerations
count each vertex and each occupied component exactly once. -/
theorem oddDeficiencyRestore {V J : Type} [DecidableEq J]
    {E : V → V → Prop} {l : V → Prop} (symm : ∀ u v, E u v → E v u)
    (P : Coding V (Sum Bool J) E)
    (touch : ∀ x, Touched E l x ↔ IsTouched (P.owner x))
    (verts : Enumeration V) (classes : Enumeration J) (y : Nat) :
    (codedOdd P verts.elems ([.inl false, .inl true] ++ classes.elems.map Sum.inr):Int) -
      (y+1:Int) ≤
    (codedOdd (restoreCode symm P touch) (none :: verts.elems.map some)
      (none :: classes.elems.map some):Int) - (y:Int) := by
  let a := pop P.owner (.inl false) verts.elems
  let b := pop P.owner (.inl true) verts.elems
  let rem := classes.elems.map (fun j => pop P.owner (.inr j) verts.elems)
  have newSlots : pop (mergeOwner P.owner) none (none :: verts.elems.map some) = 1+a+b := by
    simp [pop, mergeOwner, oldSlots, a, b, Nat.add_assoc]
  have old (j : J) : pop (mergeOwner P.owner) (some j) (none::verts.elems.map some) =
      pop P.owner (.inr j) verts.elems := by simp [pop, mergeOwner, keepSlot]
  have oldList : codedOdd P verts.elems ([.inl false,.inl true]++classes.elems.map Sum.inr)
      = oddCount ([a,b]++rem) := by simp [codedOdd,a,b,rem,List.map_map,Function.comp_def]
  have newList : codedOdd (restoreCode symm P touch) (none::verts.elems.map some)
      (none::classes.elems.map some) = oddCount ((1+a+b)::rem) := by
    simp [codedOdd, restoreCode, rem, List.map_map, Function.comp_def, newSlots, old]
  rw [oldList, newList]
  simpa [Nat.add_assoc] using deficiencyMonotone [a,b] rem (by simp) y


end Ramsey552.FiniteRestore

namespace Ramsey552.AnchorRecode
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore

/-- The untouched component identifiers. Two optional old identifiers
represent the components incident to the restored vertex. -/
def Remaining {I : Type} (a b : Option I) := { i : I // some i ≠ a ∧ some i ≠ b }

def recode {I : Type} [DecidableEq I] (a b : Option I) (i : I) : Sum Bool (Remaining a b) :=
  if ha : some i = a then .inl false
  else if hb : some i = b then .inl true else .inr ⟨i,ha,hb⟩

private theorem recodeInj {I : Type} [DecidableEq I] (a b : Option I) (i j : I) :
    recode a b i = recode a b j ↔ i=j := by
  constructor
  · intro eq
    by_cases hi : some i=a <;> by_cases hj : some j=a <;>
      by_cases ki : some i=b <;> by_cases kj : some j=b <;>
      simp [recode,hi,hj,ki,kj] at eq <;> grind
  · intro eq; rw [eq]

private theorem classify {I : Type} [DecidableEq I] (a b : Option I) (i : I) :
    IsTouched (recode a b i) ↔ some i=a ∨ some i=b := by
  by_cases h : some i=a <;> by_cases g : some i=b <;>
    by_cases k : b=a <;> simp [recode,h,g,k,IsTouched] <;> grind

/-- The actual old component relation is preserved under the recoding. -/
def renamed {V I : Type} [DecidableEq I] {E : V → V → Prop} (P : Coding V I E)
    (a b : Option I) : Coding V (Sum Bool (Remaining a b)) E where
  owner := fun x => recode a b (P.owner x)
  correct := fun x y => (P.correct x y).trans (recodeInj a b _ _).symm

/-- From at most two genuine component representatives, produce valid
labels for the finite odd-count restoration theorem, including when the
representatives coincide or both slots are empty. -/
theorem labelsFromAnchors {V I : Type} [DecidableEq I] {E : V → V → Prop} {l : V → Prop}
    (P : Coding V I E) (rs : List V) (size : rs.length ≤ 2)
    (cover : ∀ x, Touched E l x ↔ ∃ r ∈ rs, Walk E r x) :
    ∃ a b : Option I, ∀ x, Touched E l x ↔ IsTouched ((renamed P a b).owner x) := by
  have step (a b : Option I) (h : ∀ x,
      (∃ r ∈ rs, Walk E r x) ↔ some (P.owner x)=a ∨ some (P.owner x)=b) :
      ∀ x, Touched E l x ↔ IsTouched ((renamed P a b).owner x) := by
    intro x
    exact (cover x).trans ((h x).trans (classify a b _).symm)
  cases rs with
  | nil => exact ⟨none,none, step none none (by simp)⟩
  | cons r rs =>
    cases rs with
    | nil =>
      refine ⟨some (P.owner r),none,step _ _ ?_⟩
      intro x
      simp [P.correct,eq_comm]
    | cons s rs =>
      cases rs with
      | nil =>
        refine ⟨some (P.owner r),some (P.owner s),step _ _ ?_⟩
        intro x
        simp [P.correct,eq_comm]
      | cons a as => simp at size

end Ramsey552.AnchorRecode

namespace Ramsey552.StepDeficiency
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore Ramsey552.RestoreCases
open Ramsey552.NormalizeCuts Ramsey552.AnchorRecode

/-- For every allowed restoration in an arbitrary intermediate residual
gadget, there is a finite component coding in which the odd-component
deficiency increases or stays equal. The new graph is expressed in the
one-vertex coordinates; NormalizeCuts.inserted is its explicit graph
isomorphism to the full gadget's induced residual after insertion. -/
theorem actualStep {V P Q I : Type} [DecidableEq I] (G : Gadget V P Q)
    (start live : Tok P Q → Prop) (contains : ∀ t, start t → live t)
    (within : ∀ t, live t → target G start t) (x : Tok P Q) (dead : ¬live x) (allowed : target G start x)
    (C : Coding (Live live) I (Residual G live)) :
    ∃ a b : Option I,
    ∃ touch : ∀ z, Touched (Residual G live) (Link G live x) z ↔
      IsTouched ((renamed C a b).owner z),
    (∀ u v, inserted live x u = inserted live x v → u = v) ∧
    (∀ v, ∃ u, inserted live x u = v) ∧
    (∀ u v, Added (Residual G live) (Link G live x) u v ↔
      Residual G (insertToken live x) (inserted live x u) (inserted live x v)) ∧
    ∀ [DecidableEq (Remaining a b)] (vertices : Enumeration (Live live))
      (classes : Enumeration (Remaining a b)) (y : Nat),
    (codedOdd (renamed C a b) vertices.elems
      ([.inl false,.inl true] ++ classes.elems.map Sum.inr):Int) - (y+1:Int) ≤
    (codedOdd (restoreCode (fun u v h => adjSymm G u.val v.val h) (renamed C a b) touch)
      (none::vertices.elems.map some) (none::classes.elems.map some):Int) - (y:Int) := by
  let A := NormalizeCuts.next G start live contains within x allowed
  obtain ⟨a,b,touch⟩ := labelsFromAnchors C A.representatives A.bound
    (fun z => anchorComponents G live x 2 A z)
  refine ⟨a,b,touch,insertedInjective live x dead, insertedSurjective live x,
    insertedAdjacency G live x,?_⟩
  intro inst vertices classes y
  exact oddDeficiencyRestore (fun u v h => adjSymm G u.val v.val h)
    (renamed C a b) touch vertices classes y

end Ramsey552.StepDeficiency

namespace Ramsey552.CountInvariance
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore

def sumOn {A : Type} : List A → (A → Nat) → Nat
  | [], _ => 0
  | a::xs, f => f a + sumOn xs f

private theorem countInvarianceSumCongr {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ a ∈ xs, f a=g a) : sumOn xs f=sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOn,sumOn,h x (by simp),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem countInvarianceSumZero {A : Type} (xs : List A) : sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sumOn,ih]

private theorem countInvarianceSumAdd {A : Type} (xs : List A) (f g : A → Nat) :
    sumOn xs (fun a => f a+g a) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,ih]; omega

private theorem swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    sumOn xs (fun x => sumOn ys (f x)) = sumOn ys (fun y => sumOn xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sumOn,countInvarianceSumZero]
  | cons x xs ih => simp only [sumOn,countInvarianceSumAdd,ih]

private theorem indicator {A : Type} [DecidableEq A] (xs : List A) (z : A) (n : Nat)
    (h : xs.Nodup) : sumOn xs (fun a => if a=z then n else 0) =
      if z ∈ xs then n else 0 := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih =>
    obtain ⟨na,uniq⟩ := List.nodup_cons.mp h
    by_cases eq : a=z
    · subst z; simp [sumOn,ih uniq,na]
    · simp [sumOn,ih uniq,eq,Ne.symm eq]

/-- Summation is independent of the chosen duplicate-free enumeration of
the same finite type. -/
theorem enumerationSum {A : Type} (xs ys : Enumeration A) (f : A → Nat) :
    sumOn xs.elems f = sumOn ys.elems f := by
  classical
  let pair := fun a b : A => if b=a then f a else 0
  have row (a : A) : sumOn ys.elems (pair a) = f a := by
    simpa [pair,ys.covers] using indicator ys.elems a (f a) ys.nodup
  have col (b : A) : sumOn xs.elems (fun a => pair a b)=f b := by
    have cmp (a : A) : pair a b = if a=b then f b else 0 := by
      by_cases e : a=b <;> simp [pair,e,Ne.symm]
    rw [countInvarianceSumCongr xs.elems _ _ (fun a _ => cmp a),indicator _ _ _ xs.nodup]
    simp [xs.covers]
  exact (countInvarianceSumCongr xs.elems _ _ (fun a _ => (row a).symm)).trans
    ((swap xs.elems ys.elems pair).trans (countInvarianceSumCongr ys.elems _ _ (fun b _ => col b)))

private theorem popAsSum {V I : Type} [DecidableEq I] (o : V → I) (i : I) (vs : List V) :
    pop o i vs = sumOn vs (fun x => if o x=i then 1 else 0) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [pop,sumOn,ih]

private theorem parities {V I : Type} [DecidableEq I] (o : V → I) (vs : List V) (is : List I) :
    oddCount (is.map (fun i => pop o i vs)) = sumOn is (fun i => pop o i vs%2) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [oddCount,sumOn,ih]

private theorem popEmpty {V I : Type} [DecidableEq I] (o : V → I) (i : I) (vs : List V)
    (h : ¬∃ x ∈ vs, o x=i) : pop o i vs=0 := by
  rw [popAsSum,countInvarianceSumCongr vs _ (fun _ => 0) (fun a ha => by
    have ne : o a ≠ i := fun eq => h ⟨a,ha,eq⟩
    simp [ne]),countInvarianceSumZero]

private theorem equalPop {V I J : Type} [DecidableEq I] [DecidableEq J]
    (o : V → I) (p : V → J) (vs : List V) (r : V)
    (agree : ∀ u v, o u=o v ↔ p u=p v) : pop o (o r) vs = pop p (p r) vs := by
  rw [popAsSum,popAsSum]
  apply countInvarianceSumCongr
  intro a _
  by_cases eq : o a=o r
  · simp [eq,(agree a r).mp eq]
  · have ne : p a ≠ p r := fun h => eq ((agree a r).mpr h)
    simp [eq,ne]

/-- Any two correct labelings of the same equivalence classes give the
same number of odd classes. The sum includes all labels, permits vacant
labels, and uses exact class populations from the supplied vertex list. -/
theorem labelInvariant {V I J : Type} [DecidableEq I] [DecidableEq J]
    (o : V → I) (p : V → J) (vs : List V) (is : Enumeration I) (js : Enumeration J)
    (agree : ∀ x y, o x=o y ↔ p x=p y) :
    oddCount (is.elems.map (fun i => pop o i vs)) =
      oddCount (js.elems.map (fun j => pop p j vs)) := by
  classical
  let common := fun i j => ∃ x ∈ vs, o x=i ∧ p x=j
  let pair := fun i j => if common i j then pop o i vs%2 else 0
  have row (i : I) : sumOn js.elems (pair i) = pop o i vs%2 := by
    by_cases nr : ∃ x ∈ vs, o x=i
    · obtain ⟨r,hr,ir⟩ := nr
      have eq (j : J) : common i j ↔ j=p r := by
        constructor
        · rintro ⟨x,_,hx,px⟩
          exact px.symm.trans ((agree x r).mp (hx.trans ir.symm))
        · rintro rfl; exact ⟨r,hr,ir,rfl⟩
      rw [countInvarianceSumCongr js.elems _ (fun j => if j=p r then pop o i vs%2 else 0)
        (fun j _ => by simp only [pair,eq]),indicator _ _ _ js.nodup]
      simp [js.covers]
    · have empty := popEmpty o i vs nr
      rw [countInvarianceSumCongr js.elems _ (fun _ => 0) (fun j _ => by simp [pair,empty]),countInvarianceSumZero,empty]
  have col (j : J) : sumOn is.elems (fun i => pair i j) = pop p j vs%2 := by
    by_cases nr : ∃ x ∈ vs, p x=j
    · obtain ⟨r,hr,jr⟩ := nr
      have eq (i : I) : common i j ↔ i=o r := by
        constructor
        · rintro ⟨x,_,ox,hx⟩
          exact ox.symm.trans ((agree x r).mpr (hx.trans jr.symm))
        · rintro rfl; exact ⟨r,hr,rfl,jr⟩
      have count : pop o (o r) vs = pop p j vs := jr ▸ equalPop o p vs r agree
      have entry (i : I) : pair i j = if i=o r then pop p j vs%2 else 0 := by
        by_cases e : i=o r
        · subst i; simp [pair,eq,count]
        · simp [pair,eq,e]
      rw [countInvarianceSumCongr is.elems _ _ (fun i _ => entry i),indicator _ _ _ is.nodup]
      simp [is.covers]
    · have no (i : I) : ¬common i j := by
        rintro ⟨x,hx,_,px⟩; exact nr ⟨x,hx,px⟩
      rw [countInvarianceSumCongr is.elems _ (fun _ => 0) (fun i _ => by simp [pair,no]),countInvarianceSumZero,popEmpty p j vs nr]
  rw [parities,parities]
  exact (countInvarianceSumCongr is.elems _ _ (fun i _ => (row i).symm)).trans
    ((swap is.elems js.elems pair).trans (countInvarianceSumCongr js.elems _ _ (fun j _ => col j)))

/-- Invariance for genuine finite graph components, including simultaneous
changes to the vertex order and component identifiers. -/
theorem countInvariant {V I J : Type} [DecidableEq I] [DecidableEq J] {E : V → V → Prop}
    (C : Coding V I E) (D : Coding V J E) (xs ys : Enumeration V)
    (is : Enumeration I) (js : Enumeration J) :
    codedOdd C xs.elems is.elems = codedOdd D ys.elems js.elems := by
  unfold codedOdd
  have ren := labelInvariant C.owner D.owner xs.elems is js
    (fun x y => (C.correct x y).symm.trans (D.correct x y))
  rw [ren,parities,parities]
  apply countInvarianceSumCongr
  intro j _
  rw [popAsSum,popAsSum,enumerationSum xs ys]

end Ramsey552.CountInvariance

namespace Ramsey552.CanonicalCount
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore Ramsey552.CountInvariance

private def uniqueList {A : Type} [DecidableEq A] : List A → List A
  | [] => []
  | a::xs => if a ∈ xs then uniqueList xs else a::uniqueList xs

private theorem memUnique {A : Type} [DecidableEq A] (a : A) (xs : List A) :
    a ∈ uniqueList xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [uniqueList]
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp [uniqueList,hx,ih]; grind
    · simp [uniqueList,hx,ih]

private theorem uniqueUnique {A : Type} [DecidableEq A] (xs : List A) :
    (uniqueList xs).Nodup := by
  induction xs with
  | nil => simp [uniqueList]
  | cons a xs ih =>
    by_cases ha : a ∈ xs <;> simp [uniqueList,ha,ih,memUnique]

def imageEnum {A B : Type} [DecidableEq B] (vs : Enumeration A) (f : A → B)
    (onto : ∀ b, ∃ a, f a=b) : Enumeration B where
  elems := uniqueList (vs.elems.map f)
  nodup := uniqueUnique _
  covers := by
    intro b
    obtain ⟨a,h⟩ := onto b
    exact (memUnique _ _).mpr (List.mem_map.mpr ⟨a,vs.covers a,h⟩)

def select {A : Type} (p : A → Prop) [DecidablePred p] : List A → List {a // p a}
  | [] => []
  | a::xs => if h : p a then ⟨a,h⟩::select p xs else select p xs

private theorem memSelect {A : Type} (p : A → Prop) [DecidablePred p] (a : {a // p a}) (xs : List A) :
    a ∈ select p xs ↔ a.val ∈ xs := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    by_cases h : p x
    · simp [select,h,ih,Subtype.ext_iff]
    · simp [select,h,ih]; intro e; subst_vars; exact False.elim (h a.property)

private theorem uniqueSelect {A : Type} (p : A → Prop) [DecidablePred p] (xs : List A)
    (h : xs.Nodup) : (select p xs).Nodup := by
  induction xs with
  | nil => simp [select]
  | cons a as ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp h
    by_cases e : p a <;> simp [select,e,memSelect,ha,ih hs]

def subtypeEnum {A : Type} (vs : Enumeration A) (p : A → Prop) [DecidablePred p] : Enumeration {a // p a} where
  elems := select p vs.elems
  nodup := uniqueSelect p _ vs.nodup
  covers := fun a => (memSelect p a _).mpr (vs.covers a.val)

def mapEnum {A B : Type} (vs : Enumeration A) (f : A → B)
    (inj : ∀ u v, f u=f v → u=v) (surj : ∀ b, ∃ a, f a=b) : Enumeration B where
  elems := vs.elems.map f
  nodup := List.pairwise_map.mpr (vs.nodup.imp (fun {a b} e h => e (inj a b h)))
  covers := by intro b; obtain ⟨a,h⟩ := surj b; exact List.mem_map.mpr ⟨a,vs.covers a,h⟩

def optionEnum {A : Type} (xs : Enumeration A) : Enumeration (Option A) where
  elems := none::xs.elems.map some
  nodup := by
    apply List.nodup_cons.mpr
    exact ⟨by simp,List.pairwise_map.mpr (xs.nodup.imp (fun {a b} ne eq => ne (Option.some.inj eq)))⟩
  covers := by intro x; cases x <;> simp [xs.covers]

def twoEnum {J : Type} (js : Enumeration J) : Enumeration (Sum Bool J) where
  elems := [.inl false,.inl true] ++ js.elems.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨by simp,List.pairwise_map.mpr (js.nodup.imp (fun {a b} ne eq => ne (Sum.inr.inj eq))),?_⟩
    intro a ha b hb eq
    rcases List.mem_map.mp hb with ⟨j,_,rfl⟩
    simp at ha
    rcases ha with rfl | rfl <;> cases eq
  covers := by
    intro x
    cases x with
    | inl b => cases b <;> simp
    | inr j => simp [js.covers]

private theorem append {V : Type} {E : V → V → Prop} {a b c : V} (h : Walk E a b) (j : Walk E b c) :
    Walk E a c := by
  induction j with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

private theorem reverse {V : Type} {E : V → V → Prop} (symm : ∀ x y, E x y → E y x)
    {a b : V} (w : Walk E a b) : Walk E b a := by
  induction w with
  | refl => exact .refl _
  | tail h e ih => exact append (.tail (.refl _) (symm _ _ e)) ih

def pathSetoid {V : Type} (E : V → V → Prop) (symm : ∀ x y, E x y → E y x) : Setoid V :=
  ⟨Walk E,⟨Walk.refl,reverse symm,append⟩⟩

def canonicalCode {V : Type} (E : V → V → Prop) (symm : ∀ x y, E x y → E y x) :
    Coding V (Quotient (pathSetoid E symm)) E where
  owner := Quotient.mk _
  correct := fun _ _ => ⟨fun h => Quotient.sound (s:=pathSetoid E symm) h,fun h => Quotient.exact h⟩

noncomputable def canonicalLabels {V : Type} (E : V → V → Prop) (symm : ∀ x y, E x y → E y x)
    (vs : Enumeration V) : Enumeration (Quotient (pathSetoid E symm)) := by
  classical
  exact imageEnum vs (Quotient.mk _) (Quotient.ind (fun v => ⟨v,rfl⟩))

/-- Number of odd connected components, using the quotient by actual
finite-path reachability. Includes the empty graph. -/
noncomputable def odd {V : Type} (E : V → V → Prop) (symm : ∀ x y, E x y → E y x)
    (vs : Enumeration V) : Nat := by
  classical
  exact codedOdd (canonicalCode E symm) vs.elems (canonicalLabels E symm vs).elems

theorem agrees {V I : Type} [DecidableEq I] {E : V → V → Prop} (symm : ∀ x y, E x y → E y x)
    (vs ws : Enumeration V) (P : Coding V I E) (is : Enumeration I) :
    odd E symm vs = codedOdd P ws.elems is.elems := by
  classical
  exact countInvariant (canonicalCode E symm) P vs ws (canonicalLabels E symm vs) is

end Ramsey552.CanonicalCount

namespace Ramsey552.CountIsomorphism
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.CanonicalCount

theorem lengthInvariant {A : Type} (xs ys : Enumeration A) : xs.elems.length=ys.elems.length := by
  have sums (l : List A) : sumOn l (fun _ => 1)=l.length := by
    induction l with
    | nil => rfl
    | cons v vs ih => simp [sumOn,ih,Nat.add_comm]
  rw [← sums,← sums, enumerationSum xs ys]

private theorem popMap {A B I : Type} [DecidableEq I] (f : A → B) (p : B → I)
    (is : List A) (i : I) : pop (fun a => p (f a)) i is = pop p i (is.map f) := by
  induction is with
  | nil => rfl
  | cons a as ih => simp [pop,ih]

theorem mappedWalk {A B : Type} {E : A → A → Prop} {H : B → B → Prop}
    (f : A → B) (inj : ∀ a b, f a=f b → a=b) (onto : ∀ b, ∃ a, f a=b)
    (edge : ∀ a b, E a b ↔ H (f a) (f b)) (x y : A) :
    Walk E x y ↔ Walk H (f x) (f y) := by
  constructor
  · intro w
    induction w with
    | refl => exact .refl _
    | tail w e ih => exact .tail ih ((edge _ _).mp e)
  · have lift {v : B} (w : Walk H (f x) v) : ∃ r, f r=v ∧ Walk E x r := by
      induction w with
      | refl => exact ⟨x,rfl,.refl _⟩
      | @tail b c w e ih =>
        obtain ⟨r,hr,p⟩ := ih
        obtain ⟨z,hz⟩ := onto c
        rw [← hr,← hz] at e
        exact ⟨z,hz,.tail p ((edge _ _).mpr e)⟩
    intro g
    obtain ⟨r,eq,w⟩ := lift g
    rw [inj r y eq] at w
    exact w

/-- The numerical count on quotient components is invariant under a
bijection that preserves and reflects edges. Both enumerations are
arbitrary verified duplicate-free complete finite lists. -/
theorem oddIsomorphism {A B : Type} {E : A → A → Prop} {H : B → B → Prop}
    (sE : ∀ a b, E a b → E b a) (sH : ∀ a b, H a b → H b a)
    (f : A → B) (inj : ∀ a b, f a=f b → a=b) (onto : ∀ b, ∃ a, f a=b)
    (edge : ∀ a b, E a b ↔ H (f a) (f b)) (xs : Enumeration A) (ys : Enumeration B) :
    odd E sE xs = odd H sH ys := by
  classical
  let C := canonicalCode H sH
  let code : Coding A _ E :=
    ⟨fun a => C.owner (f a), fun a b => (mappedWalk f inj onto edge a b).trans (C.correct _ _)⟩
  let is := canonicalLabels H sH ys
  rw [agrees sE xs xs code is, agrees sH ys (mapEnum xs f inj onto) C is]
  unfold codedOdd
  congr 1
  apply List.map_inj_left.mpr
  intro i _
  exact popMap f C.owner xs.elems i

end Ramsey552.CountIsomorphism

namespace Ramsey552.GlobalNormalize
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.FiniteRestore Ramsey552.NormalizeCuts
open Ramsey552.AnchorRecode Ramsey552.StepDeficiency Ramsey552.CanonicalCount Ramsey552.CountIsomorphism

variable {V P Q : Type} (G : Gadget V P Q)

theorem symm (live : Tok P Q → Prop) : ∀ u v, Residual G live u v → Residual G live v u :=
  fun u v h => adjSymm G u.val v.val h

noncomputable def liveEnum (all : Enumeration (Tok P Q)) (live : Tok P Q → Prop) :
    Enumeration (Live live) := by
  classical
  exact subtypeEnum all live

/-- Adding the fixed size of the full token set to Tutte deficiency gives
the number of odd residual components plus the number of live tokens. -/
noncomputable def score (all : Enumeration (Tok P Q)) (live : Tok P Q → Prop) : Nat :=
  odd (Residual G live) (symm G live) (liveEnum all live) + (liveEnum all live).elems.length

theorem scoreStep (all : Enumeration (Tok P Q)) (start live : Tok P Q → Prop)
    (contains : ∀ z, start z → live z) (within : ∀ z, live z → target G start z)
    (x : Tok P Q) (dead : ¬live x) (allowed : target G start x) :
    score G all live ≤ score G all (insertToken live x) := by
  classical
  let old := liveEnum all live
  let new := liveEnum all (insertToken live x)
  let E := Residual G live
  let l := Link G live x
  let C := canonicalCode E (symm G live)
  let labels := canonicalLabels E (symm G live) old
  obtain ⟨a,b,touch,inj,onto,edge,step⟩ := actualStep G start live contains within x dead allowed C
  let js : Enumeration (Remaining a b) := subtypeEnum labels (fun i => some i≠a ∧ some i≠b)
  have oldCount := agrees (symm G live) old old (renamed C a b) (twoEnum js)
  have optSym : ∀ u v, Added E l u v → Added E l v u := by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact symm G live _ _ h
  let R := restoreCode (symm G live) (renamed C a b) touch
  have optCount := agrees optSym (optionEnum old) (optionEnum old) R (optionEnum js)
  have afterCount := oddIsomorphism optSym (symm G (insertToken live x))
    (inserted live x) inj onto edge (optionEnum old) new
  have drop := step old js 0
  change (codedOdd (renamed C a b) old.elems (twoEnum js).elems:Int) - (0+1:Int) ≤
    (codedOdd R (optionEnum old).elems (optionEnum js).elems:Int) - (0:Int) at drop
  rw [← oldCount,← optCount,afterCount] at drop
  have hlen := lengthInvariant (mapEnum (optionEnum old) (inserted live x) inj onto) new
  change ((none::old.elems.map some).map (inserted live x)).length=new.elems.length at hlen
  simp only [List.length_map,List.length_cons] at hlen
  change odd E (symm G live) old + old.elems.length ≤
    odd (Residual G (insertToken live x)) (symm G (insertToken live x)) new + new.elems.length
  have before : odd E (symm G live) old = codedOdd (renamed C a b) old.elems (twoEnum js).elems := oldCount
  omega

def filled {A : Type} (start t : A → Prop) (xs : List A) (v : A) : Prop :=
  start v ∨ v ∈ xs ∧ t v

/-- Whole-cut normalization for the concrete finite half-edge gadget.
There is no assumption about the number or order of deleted tokens. -/
theorem globalNormalization (all : Enumeration (Tok P Q)) (start : Tok P Q → Prop) :
    score G all start ≤ score G all (target G start) := by
  classical
  let t := target G start
  have initial (z : Tok P Q) : start z → t z := extendsStart G start z
  have loop (xs : List (Tok P Q)) : score G all start ≤ score G all (filled start t xs) := by
    induction xs with
    | nil =>
      have eq : filled start t [] = start := by funext z; simp [filled]
      simpa only [eq] using (Nat.le_refl (score G all start))
    | cons x xs ih =>
      let live := filled start t xs
      have has (z) (hz : start z) : live z := Or.inl hz
      have within (z) (hz : live z) : t z := hz.elim (initial z) And.right
      by_cases add : t x ∧ ¬live x
      · have eq : filled start t (x::xs) = insertToken live x := by
          funext z; apply propext
          simp only [filled,insertToken,live,List.mem_cons]
          grind
        rw [eq]
        exact Nat.le_trans ih (scoreStep G all start live has within x add.2 add.1)
      · have eq : filled start t (x::xs) = live := by
          funext z; apply propext
          simp only [filled,live,List.mem_cons] at *
          grind
        rw [eq]; exact ih
  have eq : filled start t all.elems=t := by
    funext z; apply propext
    constructor
    · exact fun h => h.elim (initial z) And.right
    · exact fun h => Or.inr ⟨all.covers z,h⟩
  simpa only [eq] using loop all.elems

/-- Number of odd residual components minus the number of deleted
tokens, independently of all component labels and vertex orders. -/
noncomputable def deficiency (all : Enumeration (Tok P Q)) (live : Tok P Q → Prop) : Int :=
  (odd (Residual G live) (symm G live) (liveEnum all live):Int) -
    ((all.elems.length:Int) - ((liveEnum all live).elems.length:Int))

theorem maximalAtNormalized (all : Enumeration (Tok P Q)) (start : Tok P Q → Prop) :
    deficiency G all start ≤ deficiency G all (target G start) := by
  have h := globalNormalization G all start
  unfold deficiency score at *
  omega

end Ramsey552.GlobalNormalize

namespace Ramsey552.TerminalPairs
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts

variable {V P Q : Type}

private theorem lonely {A : Type} {E : A → A → Prop} (x : A)
    (none : ∀ z, ¬E x z) (y : A) : Walk E x y ↔ y=x := by
  constructor
  · intro w
    induction w with
    | refl => rfl
    | tail w e ih => subst_vars; exact False.elim (none _ e)
  · rintro rfl; exact .refl _

/-- A normalized S dummy is an actual isolated component of the full
induced residual graph. -/
theorem isolatedSDummy (G : Gadget V P Q) (start : Tok P Q → Prop) (q : Q)
    (hs : kind G start (G.atDummy q) = .s) :
    let live := target G start
    ∃ hq : live (.inr q), ∀ y : Live live,
      Walk (Residual G live) ⟨.inr q,hq⟩ y ↔ y.val=.inr q := by
  let live := target G start
  have hq : live (.inr q) := by simp [live,target,hs]
  refine ⟨hq,fun y => ?_⟩
  have no (z : Live live) : ¬Residual G live ⟨.inr q,hq⟩ z := by
    rcases z with ⟨v,hv⟩
    cases v with
    | inr _ => exact id
    | inl p =>
      intro e
      change G.atDummy q=G.atPort p at e
      change kind G start (G.atPort p) ≠ .s at hv
      exact hv (e ▸ hs)
  exact (lonely _ no y).trans ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- A normal T port has only its counterpart as a possible neighbor. -/
theorem tNeighbors (G : Gadget V P Q) (start : Tok P Q → Prop) (p : P)
    (ht : kind G start (G.atPort p) = .t) (y : Live (target G start)) :
    Link G (target G start) (.inl p) y ↔ y.val=.inl (G.opposite p) := by
  rcases y with ⟨v,hv⟩
  cases v with
  | inl r => simp [Link,Adj,eq_comm]
  | inr q =>
    constructor
    · intro e
      change G.atPort p=G.atDummy q at e
      change kind G start (G.atDummy q)≠.t at hv
      exact False.elim (hv (e ▸ ht))
    · intro eq; cases eq

/-- If the counterpart of a T port lies in S, that surviving T token is
an isolated component. -/
theorem isolatedST (G : Gadget V P Q) (start : Tok P Q → Prop) (p : P)
    (ht : kind G start (G.atPort p) = .t)
    (hs : kind G start (G.atPort (G.opposite p)) = .s) :
    let live := target G start
    ∃ hp : live (.inl p), ∀ y : Live live,
      Walk (Residual G live) ⟨.inl p,hp⟩ y ↔ y.val=.inl p := by
  let live := target G start
  have hp : live (.inl p) := by simp [live,target,ht]
  refine ⟨hp,fun y => ?_⟩
  have no (z : Live live) : ¬Residual G live ⟨.inl p,hp⟩ z := by
    intro e
    have hz := z.property
    rw [(tNeighbors G start p ht z).mp e] at hz
    exact hz hs
  exact (lonely _ no y).trans ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- The two opposite T ports of a T--T edge constitute a complete
two-token component of the full normalized residual graph. -/
theorem ttComponent (G : Gadget V P Q) (start : Tok P Q → Prop) (p : P)
    (ht : kind G start (G.atPort p) = .t)
    (ho : kind G start (G.atPort (G.opposite p)) = .t) :
    let live := target G start
    ∃ hp : live (.inl p), ∃ _hq : live (.inl (G.opposite p)),
      (.inl p : Tok P Q) ≠ .inl (G.opposite p) ∧
      ∀ y : Live live, Walk (Residual G live) ⟨.inl p,hp⟩ y ↔
        y.val=.inl p ∨ y.val=.inl (G.opposite p) := by
  let live := target G start
  have hp : live (.inl p) := by simp [live,target,ht]
  have hq : live (.inl (G.opposite p)) := by simp [live,target,ho]
  refine ⟨hp,hq,?_,?_⟩
  · intro eq
    have pp := Sum.inl.inj eq
    exact G.external p (congrArg G.atPort pp.symm)
  · intro y
    constructor
    · intro w
      induction w with
      | refl => exact .inl rfl
      | @tail b c w e ih =>
        rcases ih with hb | hb
        · apply Or.inr
          apply (tNeighbors G start p ht c).mp
          change Adj G b.val c.val at e
          rwa [hb] at e
        · apply Or.inl
          have hit : Link G live (.inl (G.opposite p)) c := by
            change Adj G b.val c.val at e
            rwa [hb] at e
          simpa only [G.involution] using (tNeighbors G start (G.opposite p) ho c).mp hit
    · intro h
      rcases h with eq | eq
      · have exactY : y=⟨.inl p,hp⟩ := Subtype.ext eq
        rw [exactY]; exact .refl _
      · have exactY : y=⟨.inl (G.opposite p),hq⟩ := Subtype.ext eq
        rw [exactY]; exact .tail (.refl _) rfl

end Ramsey552.TerminalPairs

namespace Ramsey552.CloudContraction
open Ramsey552.RestoreComponent

private theorem append {V : Type} {E : V → V → Prop} {a b c : V} (w : Walk E a b)
    (v : Walk E b c) : Walk E a c := by
  induction v with
  | refl => exact w
  | tail _ e ih => exact .tail ih e

/-- A concrete partition into reachable fibres. Each edge projects to an
equality or a base edge, and each base edge has an actual lift. Labels
outside the image may be isolated. -/
structure Contraction {V W : Type} (H : V → V → Prop) (G : W → W → Prop) where
  project : V → W
  connectedFibre : ∀ x y, project x = project y → Walk H x y
  projectEdge : ∀ x y, H x y → project x = project y ∨ G (project x) (project y)
  liftEdge : ∀ u v, G u v → ∃ x y, project x = u ∧ project y = v ∧ H x y

/-- Contraction of connected vertex clouds preserves the entire path
component relation on the surviving original vertices. -/
theorem reachability {V W : Type} {H : V → V → Prop} {G : W → W → Prop}
    (C : Contraction H G) (x y : V) : Walk H x y ↔ Walk G (C.project x) (C.project y) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail h e ih =>
      rcases C.projectEdge _ _ e with eq | next
      · rw [← eq]; exact ih
      · exact .tail ih next
  · have lift {u v : W} (h : Walk G u v) :
        ∀ a b, C.project a = u → C.project b = v → Walk H a b := by
      induction h with
      | refl =>
        intro a b ha hb
        exact C.connectedFibre _ _ (ha.trans hb.symm)
      | tail _ e ih =>
        intro a b ha hb
        obtain ⟨p,q,hp,hq,pq⟩ := C.liftEdge _ _ e
        exact append (.tail (ih a p ha hp) pq) (C.connectedFibre q b (hq.trans hb.symm))
    intro h
    exact lift h x y rfl rfl


/-- Surviving tokens at an undeleted base vertex. A leaf represents a
T-side port whose counterpart belongs to this base vertex. -/
inductive Token (P Q L : Type) where
  | port (p : P)
  | dummy (q : Q)
  | leaf (r : L)

abbrev Vertex {I : Type} (P Q L : I → Type) := (i : I) × Token (P i) (Q i) (L i)

/-- Complete local bipartite clouds, pendant T-side ports, and crossings
between U-side ports. This is the U-containing part of a normalized
half-edge gadget deletion. -/
inductive CoreEdge {I : Type} {P Q L : I → Type} (attach : ∀ i, L i → P i)
    (cross : ∀ i j, P i → P j → Prop) : Vertex P Q L → Vertex P Q L → Prop where
  | pd (i p q) : CoreEdge attach cross ⟨i,.port p⟩ ⟨i,.dummy q⟩
  | dp (i q p) : CoreEdge attach cross ⟨i,.dummy q⟩ ⟨i,.port p⟩
  | lp (i r) : CoreEdge attach cross ⟨i,.leaf r⟩ ⟨i,.port (attach i r)⟩
  | pl (i r) : CoreEdge attach cross ⟨i,.port (attach i r)⟩ ⟨i,.leaf r⟩
  | pp (i j p q) : cross i j p q → CoreEdge attach cross ⟨i,.port p⟩ ⟨j,.port q⟩

/-- Each surviving U cloud has a port and a dummy. Prove its actual
gadget component using the original crossings and the extra leaves. -/
theorem normalizedCoreReachability {I : Type} {P Q L : I → Type}
    (port : ∀ i, P i) (dummy : ∀ i, Q i) (attach : ∀ i, L i → P i)
    (cross : ∀ i j, P i → P j → Prop) (x y : Vertex P Q L) :
    Walk (CoreEdge (Q:=Q) attach cross) x y ↔
      Walk (fun i j => ∃ p q, cross i j p q) x.1 y.1 := by
  let H := CoreEdge (Q:=Q) attach cross
  have toPivot (i : I) (v : Token (P i) (Q i) (L i)) :
      Walk H ⟨i,v⟩ ⟨i,.dummy (dummy i)⟩ := by
    cases v with
    | port p => exact .tail (.refl _) (.pd _ _ _)
    | dummy q => exact .tail (.tail (.refl _) (.dp _ _ (port i))) (.pd _ _ _)
    | leaf r => exact .tail (.tail (.refl _) (.lp _ _)) (.pd _ _ _)
  have fromPivot (i : I) (v : Token (P i) (Q i) (L i)) :
      Walk H ⟨i,.dummy (dummy i)⟩ ⟨i,v⟩ := by
    cases v with
    | port p => exact .tail (.refl _) (.dp _ _ _)
    | dummy q => exact .tail (.tail (.refl _) (.dp _ _ (port i))) (.pd _ _ _)
    | leaf r => exact .tail (.tail (.refl _) (.dp _ _ _)) (.pl _ _)
  let C : Contraction H (fun i j => ∃ p q, cross i j p q) := {
    project := Sigma.fst
    connectedFibre := by
      intro ⟨i,v⟩ ⟨j,w⟩ eq
      change i=j at eq
      subst j
      exact append (toPivot i v) (fromPivot i w)
    projectEdge := by
      intro _ _ he
      cases he with
      | pd => exact Or.inl rfl
      | dp => exact Or.inl rfl
      | lp => exact Or.inl rfl
      | pl => exact Or.inl rfl
      | pp i j p q h => exact Or.inr ⟨p,q,h⟩
    liftEdge := by
      intro i j ⟨p,q,h⟩
      exact ⟨⟨i,.port p⟩,⟨j,.port q⟩,rfl,rfl,.pp i j p q h⟩
  }
  exact reachability C x y


end Ramsey552.CloudContraction

namespace Ramsey552.CoreEmbedding
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.TerminalPairs Ramsey552.CloudContraction

variable {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop)

abbrev U := {v : V // kind G start v = .u}
abbrev Ports (i : U G start) := {p : P // G.atPort p = i.val}
abbrev Dummies (i : U G start) := {q : Q // G.atDummy q = i.val}
abbrev Leaves (i : U G start) :=
  {p : P // kind G start (G.atPort p) = .t ∧ G.atPort (G.opposite p) = i.val}
abbrev Core := Vertex (Ports G start) (Dummies G start) (Leaves G start)

def attach (i : U G start) (r : Leaves G start i) : Ports G start i :=
  ⟨G.opposite r.val,r.property.2⟩
def crossing (i j : U G start) (p : Ports G start i) (q : Ports G start j) : Prop :=
  G.opposite p.val = q.val

abbrev Internal := CoreEdge (Q:=Dummies G start) (attach G start) (crossing G start)

def embed : Core G start → Live (target G start)
  | ⟨i,.port p⟩ => ⟨.inl p.val,by simp [target,p.property,i.property]⟩
  | ⟨i,.dummy q⟩ => ⟨.inr q.val,by simp [target,q.property,i.property]⟩
  | ⟨_,.leaf r⟩ => ⟨.inl r.val,by simp [target,r.property.1]⟩

private theorem inPort {i : U G start} (p : Ports G start i) :
    kind G start (G.atPort p.val) = .u := by rw [p.property]; exact i.property

private theorem inDummy {i : U G start} (q : Dummies G start i) :
    kind G start (G.atDummy q.val) = .u := by rw [q.property]; exact i.property

private theorem portTag {i j : U G start} (p : Ports G start i) (q : Dummies G start j)
    (e : G.atPort p.val=G.atDummy q.val) : i=j :=
  Subtype.ext (p.property.symm.trans (e.trans q.property))

private theorem leafTag {i j : U G start} (p : Ports G start i) (r : Leaves G start j)
    (e : p.val=G.opposite r.val) : i=j :=
  Subtype.ext (p.property.symm.trans ((congrArg G.atPort e).trans r.property.2))

/-- The full induced residual has exactly the explicitly prescribed local,
pendant, and crossing edges between embedded core tokens. -/
theorem embedAdj (x y : Core G start) :
    Residual G (target G start) (embed G start x) (embed G start y) ↔ Internal G start x y := by
  constructor
  · rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    intro e
    cases x with
    | port p =>
      cases y with
      | port q => exact .pp _ _ _ _ e
      | dummy q =>
        have ij := portTag G start p q e
        subst j
        exact .pd _ _ _
      | leaf r =>
        change G.opposite p.val=r.val at e
        have pr : p.val=G.opposite r.val := (G.involution p.val).symm.trans (congrArg G.opposite e)
        have ij := leafTag G start p r pr
        subst j
        have eq : p=attach G start i r := Subtype.ext pr
        rw [eq]; exact .pl _ _
    | dummy q =>
      cases y with
      | port p =>
        have ij := portTag G start p q e.symm
        subst j
        exact .dp _ _ _
      | dummy _ => exact False.elim e
      | leaf r =>
        change G.atDummy q.val=G.atPort r.val at e
        have eq := congrArg (kind G start) e
        rw [inDummy G start q,r.property.1] at eq
        contradiction
    | leaf r =>
      cases y with
      | port p =>
        change G.opposite r.val=p.val at e
        have ij := leafTag G start p r e.symm
        subst j
        have eq : p=attach G start i r := Subtype.ext e.symm
        rw [eq]; exact .lp _ _
      | dummy q =>
        change G.atPort r.val=G.atDummy q.val at e
        have eq := congrArg (kind G start) e
        rw [r.property.1,inDummy G start q] at eq
        contradiction
      | leaf s =>
        change G.opposite r.val=s.val at e
        have eq := congrArg (fun p => kind G start (G.atPort p)) e
        change kind G start (G.atPort (G.opposite r.val))=kind G start (G.atPort s.val) at eq
        rw [r.property.2,i.property,s.property.1] at eq
        contradiction
  · intro e
    cases e with
    | pd i p q => exact p.property.trans q.property.symm
    | dp i q p => exact q.property.trans p.property.symm
    | lp i r => exact rfl
    | pl i r => exact G.involution r.val
    | pp i j p q h => exact h

/-- Every neighbor in the full residual of a token in the U core is
represented by a U core token, including T-side leaves. -/
theorem closed (x : Core G start) (z : Live (target G start))
    (e : Residual G (target G start) (embed G start x) z) :
    ∃ y : Core G start, embed G start y=z := by
  rcases x with ⟨i,x⟩
  rcases z with ⟨z,hz⟩
  cases x with
  | port p =>
    cases z with
    | inr q =>
      change G.atPort p.val=G.atDummy q at e
      exact ⟨⟨i,.dummy ⟨q,e.symm.trans p.property⟩⟩,rfl⟩
    | inl q =>
      change G.opposite p.val=q at e
      cases tag : kind G start (G.atPort q) with
      | s => exact False.elim (hz tag)
      | t =>
        have back : G.opposite q=p.val := (congrArg G.opposite e).symm.trans (G.involution p.val)
        exact ⟨⟨i,.leaf ⟨q,tag,(congrArg G.atPort back).trans p.property⟩⟩,rfl⟩
      | u => exact ⟨⟨⟨G.atPort q,tag⟩,.port ⟨q,rfl⟩⟩,rfl⟩
  | dummy q =>
    cases z with
    | inr _ => exact False.elim e
    | inl p =>
      change G.atDummy q.val=G.atPort p at e
      exact ⟨⟨i,.port ⟨p,e.symm.trans q.property⟩⟩,rfl⟩
  | leaf r =>
    have hit := (tNeighbors G start r.val r.property.1 ⟨z,hz⟩).mp e
    refine ⟨⟨i,.port (attach G start i r)⟩,Subtype.ext ?_⟩
    exact hit.symm


/-- The embedding retains the original token, and its original owner or
the owner of its opposite recovers its unique U index. -/
theorem embedInjective (x y : Core G start) (he : embed G start x = embed G start y) : x=y := by
  have h := congrArg (fun z : Live (target G start) => z.val) he
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  cases x with
  | port p =>
    cases y with
    | port q =>
      have e : p.val=q.val := Sum.inl.inj h
      have ij : i=j := Subtype.ext (p.property.symm.trans ((congrArg G.atPort e).trans q.property))
      subst j
      have pq : p=q := Subtype.ext e
      cases pq; rfl
    | dummy _ => cases h
    | leaf r =>
      have e : p.val=r.val := Sum.inl.inj h
      have eq := congrArg (fun p => kind G start (G.atPort p)) e
      change kind G start (G.atPort p.val)=kind G start (G.atPort r.val) at eq
      rw [inPort G start p,r.property.1] at eq
      contradiction
  | dummy q =>
    cases y with
    | port _ => cases h
    | dummy z =>
      have e : q.val=z.val := Sum.inr.inj h
      have ij : i=j := Subtype.ext (q.property.symm.trans ((congrArg G.atDummy e).trans z.property))
      subst j
      have qz : q=z := Subtype.ext e
      cases qz; rfl
    | leaf _ => cases h
  | leaf r =>
    cases y with
    | port p =>
      have e : r.val=p.val := Sum.inl.inj h
      have eq := congrArg (fun p => kind G start (G.atPort p)) e
      change kind G start (G.atPort r.val)=kind G start (G.atPort p.val) at eq
      rw [r.property.1,inPort G start p] at eq
      contradiction
    | dummy _ => cases h
    | leaf z =>
      have e : r.val=z.val := Sum.inl.inj h
      have atEq := congrArg (fun p => G.atPort (G.opposite p)) e
      have ij : i=j := Subtype.ext (r.property.2.symm.trans (atEq.trans z.property.2))
      subst j
      have rz : r=z := Subtype.ext e
      cases rz; rfl

/-- A full residual walk starting at a core token stays inside the
represented core, with a path to the actual reached token. -/
theorem liftWalk (x : Core G start) {z : Live (target G start)}
    (h : Walk (Residual G (target G start)) (embed G start x) z) :
    ∃ y, embed G start y=z ∧ Walk (Internal G start) x y := by
  induction h with
  | refl => exact ⟨x,rfl,.refl _⟩
  | tail h e ih =>
    obtain ⟨y,hy,w⟩ := ih
    rw [← hy] at e
    obtain ⟨v,hv⟩ := closed G start y _ e
    rw [← hv] at e
    exact ⟨v,hv,.tail w ((embedAdj G start y v).mp e)⟩

/-- Full residual reachability is exactly the typed U-core reachability. -/
theorem fullReachability (x y : Core G start) :
    Walk (Residual G (target G start)) (embed G start x) (embed G start y) ↔
      Walk (Internal G start) x y := by
  constructor
  · intro h
    obtain ⟨w,eq,p⟩ := liftWalk G start x h
    rw [embedInjective G start w y eq] at p
    exact p
  · intro h
    induction h with
    | refl => exact .refl _
    | tail h e ih => exact .tail ih ((embedAdj G start _ _).mpr e)


end Ramsey552.CoreEmbedding

namespace Ramsey552.CoreParity
open Ramsey552.RestoreComponent Ramsey552.CloudContraction

/-- Ordered lists of tokens over a surviving original vertex. -/
structure Fibres {I : Type} (P Q L : I → Type) where
  ports : ∀ i, List (P i)
  dummies : ∀ i, List (Q i)
  leaves : ∀ i, List (L i)
  hasPort : ∀ i, ∀ p, p ∈ ports i
  hasDummy : ∀ i, ∀ q, q ∈ dummies i
  hasLeaf : ∀ i, ∀ r, r ∈ leaves i
  portsUnique : ∀ i, (ports i).Nodup
  dummiesUnique : ∀ i, (dummies i).Nodup
  leavesUnique : ∀ i, (leaves i).Nodup

variable {I : Type} {P Q L : I → Type}

def localTokens (F : Fibres P Q L) (i : I) : List (Token (P i) (Q i) (L i)) :=
  ((F.ports i).map Token.port ++ (F.dummies i).map Token.dummy) ++ (F.leaves i).map Token.leaf

def tokensOver (F : Fibres P Q L) (K : List I) : List (Vertex P Q L) :=
  K.flatMap (fun i => (localTokens F i).map (Sigma.mk i))

private theorem localComplete (F : Fibres P Q L) {i : I} (x : Token (P i) (Q i) (L i)) :
    x ∈ localTokens F i := by
  unfold localTokens
  cases x with
  | port p => exact List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨p,F.hasPort i p,rfl⟩))))
  | dummy q => exact List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨q,F.hasDummy i q,rfl⟩))))
  | leaf r => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r,F.hasLeaf i r,rfl⟩))


private theorem uniqueMap {A B : Type} (f : A → B) (inj : ∀ a b, f a = f b → a = b)
    (xs : List A) (h : xs.Nodup) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact h.imp (fun {a b} hab eq => hab (inj a b eq))

private theorem localUnique (F : Fibres P Q L) (i : I) : (localTokens F i).Nodup := by
  unfold localTokens
  apply List.nodup_append.mpr
  constructor
  · apply List.nodup_append.mpr
    refine ⟨uniqueMap _ (by intro a b h; cases h; rfl) _ (F.portsUnique i),
      uniqueMap _ (by intro a b h; cases h; rfl) _ (F.dummiesUnique i), ?_⟩
    intro a ha b hb eq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
    cases eq
  · constructor
    · exact uniqueMap _ (by intro a b h; cases h; rfl) _ (F.leavesUnique i)
    · intro a ha b hb eq
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with hp | hq
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hp
        cases eq
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hq
        cases eq

/-- No cloud token is counted twice when the base vertices are enumerated
without duplication. -/
theorem tokensUnique (F : Fibres P Q L) (K : List I) (h : K.Nodup) :
    (tokensOver F K).Nodup := by
  unfold tokensOver
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact uniqueMap _ (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2) _ (localUnique F i)
  · apply h.imp
    intro i j hij x hx y hy eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact hij (congrArg Sigma.fst eq)

theorem memTokensOver (F : Fibres P Q L) (x : Vertex P Q L) (K : List I) :
    x ∈ tokensOver F K ↔ x.1 ∈ K := by
  constructor
  · intro h
    obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp h
    obtain ⟨w,_,hw⟩ := List.mem_map.mp hq
    rw [← hw]; exact hi
  · intro h
    exact List.mem_flatMap.mpr ⟨x.1,h,List.mem_map.mpr ⟨x.2,localComplete F x.2,rfl⟩⟩

/-- Enumerating the original base component enumerates precisely the
vertices reachable from a designated surviving gadget token. -/
theorem actualComponent (F : Fibres P Q L) (port : ∀ i, P i) (dummy : ∀ i, Q i)
    (attach : ∀ i, L i → P i) (cross : ∀ i j, P i → P j → Prop)
    (x y : Vertex P Q L) (K : List I)
    (component : ∀ i, i ∈ K ↔ Walk (fun a b => ∃ p q, cross a b p q) x.1 i) :
    y ∈ tokensOver F K ↔ Walk (CoreEdge (Q:=Q) attach cross) x y := by
  exact (memTokensOver F y K).trans ((component y.1).trans
    (normalizedCoreReachability port dummy attach cross x y).symm)

private theorem localLength (F : Fibres P Q L) (i : I) :
    (localTokens F i).length = (F.ports i).length + (F.dummies i).length + (F.leaves i).length := by
  simp [localTokens, Nat.add_assoc]

/-- In a genuine U component the typed token enumeration has parity even
or odd according to f(K) plus the number of pendant T--U half-edges. -/
theorem componentParity (F : Fibres P Q L) (f : I → Nat)
    (dummies : ∀ i, (F.dummies i).length + f i = (F.ports i).length) (K : List I) :
    (tokensOver F K).length % 2 =
      (K.map (fun i => f i + (F.leaves i).length)).sum % 2 := by
  induction K with
  | nil => rfl
  | cons i ks ih =>
    have localSize := localLength F i
    have demand := dummies i
    change (((localTokens F i).map (Sigma.mk i)) ++ tokensOver F ks).length % 2 = _
    simp only [List.length_append,List.length_map,List.map_cons,List.sum_cons]
    omega

end Ramsey552.CoreParity

namespace Ramsey552.FullCoreCount
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.CloudContraction Ramsey552.CoreEmbedding Ramsey552.CoreParity

variable {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop)

private theorem inhabitedCloud (i : U G start) :
    Nonempty (Ports G start i) ∧ Nonempty (Dummies G start i) := by
  classical
  have hu := i.property
  unfold kind at hu
  split at hu
  · rename_i h
    split at hu
    · rename_i j
      obtain ⟨p,hp,_⟩ := h
      obtain ⟨q,hq,_⟩ := j
      exact ⟨⟨⟨p,hp⟩⟩,⟨⟨q,hq⟩⟩⟩
    · contradiction
  · contradiction

abbrev Lists := Fibres (Ports G start) (Dummies G start) (Leaves G start)

def residualList (F : Lists G start) (K : List (U G start)) : List (Live (target G start)) :=
  (tokensOver F K).map (embed G start)

/-- A duplicate-free list of base component vertices yields a
duplicate-free list of the corresponding full residual gadget tokens. -/
theorem residualUnique (F : Lists G start) (K : List (U G start)) (h : K.Nodup) :
    (residualList G start F K).Nodup := by
  apply List.pairwise_map.mpr
  exact (tokensUnique F K h).imp (fun {a b} ne eq => ne (embedInjective G start a b eq))

/-- Over an original U crossing component K, the token list enumerates
exactly the vertices of the same component in the entire induced residual
graph, including all and only its T pendants. -/
theorem residualMembership (F : Lists G start) (K : List (U G start)) (x : Core G start)
    (component : ∀ i, i ∈ K ↔ Walk (fun a b => ∃ p q, crossing G start a b p q) x.1 i)
    (z : Live (target G start)) :
    z ∈ residualList G start F K ↔
      Walk (Residual G (target G start)) (embed G start x) z := by
  classical
  let p₀ := fun i => Classical.choice (inhabitedCloud G start i).1
  let q₀ := fun i => Classical.choice (inhabitedCloud G start i).2
  have members (v : Core G start) :=
    actualComponent F p₀ q₀ (attach G start) (crossing G start) x v K component
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    rw [←eq]
    exact (fullReachability G start x v).mpr ((members v).mp hv)
  · intro h
    obtain ⟨v,eq,path⟩ := liftWalk G start x h
    exact List.mem_map.mpr ⟨v,(members v).mpr path,eq⟩

/-- Its full residual population is odd precisely with the parity of
the demand sum and the number of crossing T-side pendant tokens. -/
theorem residualParity (F : Lists G start) (f : U G start → Nat)
    (dummies : ∀ i, (F.dummies i).length + f i = (F.ports i).length) (K : List (U G start)) :
    (residualList G start F K).length % 2 =
      (K.map (fun i => f i + (F.leaves i).length)).sum % 2 := by
  simpa only [residualList,List.length_map] using componentParity F f dummies K

end Ramsey552.FullCoreCount

namespace Ramsey552.TerminalCounting
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.CanonicalCount

theorem sumCongr {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ a ∈ xs, f a=g a) : sumOn xs f=sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sumOn,sumOn,h a (by simp),ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem sumZero {A : Type} (xs : List A) : sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,ih]

private theorem terminalCountingSumAdd {A : Type} (xs : List A) (f g : A → Nat) :
    sumOn xs (fun a => f a+g a)=sumOn xs f+sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,ih];omega

private theorem swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    sumOn xs (fun a => sumOn ys (f a))=sumOn ys (fun b => sumOn xs (fun a=>f a b)) := by
  induction xs with
  | nil => simp [sumOn,sumZero]
  | cons x xs ih => simp only [sumOn,terminalCountingSumAdd,ih]

theorem marker {A : Type} [DecidableEq A] (xs : List A) (x : A) (c : Nat) (nd : xs.Nodup) :
    sumOn xs (fun a => if a=x then c else 0) = if x∈xs then c else 0 := by
  induction xs with
  | nil => simp [sumOn]
  | cons a as ih =>
    obtain ⟨no,ua⟩ := List.nodup_cons.mp nd
    by_cases eq : a=x
    · subst x; simp [sumOn,ih ua,no]
    · simp [sumOn,ih ua,eq,Ne.symm eq]

theorem ones {A : Type} (xs : List A) : sumOn xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sumOn,ih,Nat.add_comm]

private theorem popsum {V I : Type} [DecidableEq I] (o : V → I) (i : I) (xs : List V) :
    pop o i xs = sumOn xs (fun x => if o x=i then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp [pop,sumOn,ih]

/-- Recover the actual population of a class from an explicit, complete,
duplicate-free list of its members. -/
theorem fibreLength {V I : Type} [DecidableEq I] (o : V → I) (i : I) (xs : Enumeration V)
    (members : List V) (uniq : members.Nodup) (correct : ∀ v, v∈members ↔ o v=i) :
    pop o i xs.elems=members.length := by
  classical
  let pair := fun a b : V => if b=a then 1 else 0
  have row (a : V) : sumOn members (pair a) = if o a=i then 1 else 0 := by
    simpa only [pair,correct] using marker members a 1 uniq
  have column (b : V) : sumOn xs.elems (fun a => pair a b) = 1 := by
    have eq (a : V) : pair a b = if a=b then 1 else 0 := by simp [pair,eq_comm]
    rw [sumCongr xs.elems _ _ (fun a _ => eq a),marker _ _ _ xs.nodup]
    simp [xs.covers]
  rw [popsum,← ones members]
  exact (sumCongr xs.elems _ _ (fun a _ => (row a).symm)).trans
    ((swap xs.elems members pair).trans (sumCongr members _ _ (fun b _ => column b)))

/-- An injection may omit indices with weight zero. Weighted sums on the
source and target finite enumerations then agree exactly. -/
theorem sumImage {I J : Type} (is : Enumeration I) (js : Enumeration J) (f : I → J)
    (inj : ∀ a b, f a=f b → a=b) (w : J → Nat)
    (support : ∀ y, (¬∃ x, f x=y) → w y=0) :
    sumOn js.elems w = sumOn is.elems (fun x => w (f x)) := by
  classical
  let pair := fun x y => if y=f x then w y else 0
  have row (x : I) : sumOn js.elems (pair x)=w (f x) := by
    have eq (y : J) : pair x y = if y=f x then w (f x) else 0 := by
      by_cases e : y=f x <;> simp [pair,e]
    rw [sumCongr js.elems _ _ (fun y _ => eq y),marker _ _ _ js.nodup]
    simp [js.covers]
  have col (y : J) : sumOn is.elems (fun x=>pair x y)=w y := by
    by_cases hy : ∃a, f a=y
    · obtain ⟨a,eq⟩ := hy
      have cmp (x : I) : pair x y = if x=a then w y else 0 := by
        by_cases h : x=a
        · subst x;simp [pair,eq]
        · have ne : y≠f x := fun e => h (inj x a (e.symm.trans eq.symm))
          simp [pair,ne,h]
      rw [sumCongr is.elems _ _ (fun x _ => cmp x),marker _ _ _ is.nodup]
      simp [is.covers]
    · have z := support y hy
      rw [sumCongr is.elems _ (fun _=>0) (fun x _ => by simp [pair,z]),sumZero,z]
  exact (sumCongr js.elems _ _ (fun j _ => (col j).symm)).trans
    ((swap is.elems js.elems pair).symm.trans (sumCongr is.elems _ _ (fun i _ => row i)))

theorem codedSum {V I : Type} [DecidableEq I] {E : V → V → Prop}
    (C : Coding V I E) (xs : List V) (is : List I) :
    codedOdd C xs is = sumOn is (fun i => pop C.owner i xs%2) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change pop C.owner i xs%2 + codedOdd C xs is = _
    simp [sumOn,ih]

end Ramsey552.TerminalCounting

namespace Ramsey552.NormalizedClasses
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts Ramsey552.FiniteRestore
open Ramsey552.CloudContraction Ramsey552.CoreEmbedding Ramsey552.TerminalPairs Ramsey552.CanonicalCount

variable {V P Q : Type} (G : Gadget V P Q) (s : Tok P Q → Prop)
abbrev Ambient := Live (target G s)
abbrev AEdge := Residual G (target G s)
abbrev AC := Quotient (pathSetoid (AEdge G s) (GlobalNormalize.symm G (target G s)))

def isolated (x : Ambient G s) : Prop :=
  match x.val with
  | .inr q => kind G s (G.atDummy q)=.s
  | .inl p => kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.s

abbrev Iso := {z : Ambient G s // isolated G s z}

theorem lonely (z : Iso G s) (y : Ambient G s) : Walk (AEdge G s) z.val y ↔ y=z.val := by
  obtain ⟨⟨v,hv⟩,hz⟩ := z
  cases v with
  | inr q =>
    obtain ⟨hq,comp⟩ := isolatedSDummy G s q hz
    exact (comp y).trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  | inl p =>
    obtain ⟨hp,comp⟩ := isolatedST G s p hz.1 hz.2
    exact (comp y).trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

theorem notIsoCore (c : Core G s) : ¬isolated G s (embed G s c) := by
  rcases c with ⟨i,v⟩
  cases v with
  | port p => simp [isolated,embed,p.property,i.property]
  | dummy q => simp [isolated,embed,q.property,i.property]
  | leaf r => simp [isolated,embed,r.property.2,i.property]

/-- Complete classification of every surviving gadget token. -/
theorem alternatives (x : Ambient G s) : isolated G s x ∨
    (∃ p, kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.t ∧
      x.val=.inl p) ∨ ∃ c : Core G s, embed G s c=x := by
  obtain ⟨v,hv⟩ := x
  cases v with
  | inl p =>
    cases tag : kind G s (G.atPort p) with
    | s => exact False.elim (hv tag)
    | u => exact .inr (.inr ⟨⟨⟨G.atPort p,tag⟩,.port ⟨p,rfl⟩⟩,rfl⟩)
    | t =>
      cases oth : kind G s (G.atPort (G.opposite p)) with
      | s => exact .inl ⟨tag,oth⟩
      | t => exact .inr (.inl ⟨p,tag,oth,rfl⟩)
      | u => exact .inr (.inr ⟨⟨⟨G.atPort (G.opposite p),oth⟩,.leaf ⟨p,tag,rfl⟩⟩,rfl⟩)
  | inr q =>
    cases tag : kind G s (G.atDummy q) with
    | s => exact .inl tag
    | t => exact False.elim (hv tag)
    | u => exact .inr (.inr ⟨⟨⟨G.atDummy q,tag⟩,.dummy ⟨q,rfl⟩⟩,rfl⟩)

abbrev BEdge (i j : U G s) := ∃ p q, crossing G s i j p q
theorem baseSymm (i j : U G s) (h : BEdge G s i j) : BEdge G s j i := by
  obtain ⟨p,q,eq⟩ := h
  change G.opposite p.val=q.val at eq
  exact ⟨q,p,(congrArg G.opposite eq).symm.trans (G.involution p.val)⟩
abbrev BC := Quotient (pathSetoid (BEdge G s) (baseSymm G s))

private theorem occupied (i : U G s) : Nonempty (Ports G s i) ∧ Nonempty (Dummies G s i) := by
  classical
  have hu := i.property
  unfold kind at hu
  split at hu
  · rename_i ports
    split at hu
    · rename_i dummies
      obtain ⟨p,hp,_⟩ := ports
      obtain ⟨q,hq,_⟩ := dummies
      exact ⟨⟨⟨p,hp⟩⟩,⟨⟨q,hq⟩⟩⟩
    · contradiction
  · contradiction

noncomputable def root (i : U G s) : Core G s := ⟨i,.port (Classical.choice (occupied G s i).1)⟩

theorem ambientBase (x y : Core G s) :
    Walk (AEdge G s) (embed G s x) (embed G s y) ↔ Walk (BEdge G s) x.1 y.1 :=
  (fullReachability G s x y).trans (normalizedCoreReachability
    (fun i => Classical.choice (occupied G s i).1) (fun i => Classical.choice (occupied G s i).2)
    (attach G s) (crossing G s) x y)

noncomputable def baseClass (k : BC G s) : AC G s :=
  Quotient.liftOn k (fun i => Quotient.mk _ (embed G s (root G s i)))
    (fun _ _ eq => Quotient.sound (s:=pathSetoid (AEdge G s) _) ((ambientBase G s _ _).mpr eq))

theorem baseClassInj (k k' : BC G s) : baseClass G s k=baseClass G s k' → k=k' := by
  induction k using Quotient.ind with
  | _ a =>
    induction k' using Quotient.ind with
    | _ b =>
      intro eq
      have w : Walk (AEdge G s) (embed G s (root G s a)) (embed G s (root G s b)) :=
        Quotient.exact (s:=pathSetoid (AEdge G s) _) eq
      exact Quotient.sound (s:=pathSetoid (BEdge G s) _) ((ambientBase G s _ _).mp w)

theorem coreLabel (c : Core G s) :
    Quotient.mk (pathSetoid (AEdge G s) _) (embed G s c) = baseClass G s (Quotient.mk _ c.1) := by
  apply Quotient.sound (s:=pathSetoid (AEdge G s) _)
  exact (ambientBase G s c (root G s c.1)).mpr (.refl _)

noncomputable def label : Sum (Iso G s) (BC G s) → AC G s
  | .inl a => Quotient.mk _ a.val
  | .inr k => baseClass G s k

private theorem sep (a : Iso G s) (k : BC G s) : label G s (.inl a) ≠ label G s (.inr k) := by
  induction k using Quotient.ind with
  | _ b =>
    intro eq
    have w : Walk (AEdge G s) a.val (embed G s (root G s b)) :=
      Quotient.exact (s:=pathSetoid (AEdge G s) _) eq
    have no := notIsoCore G s (root G s b)
    rw [(lonely G s a _).mp w] at no
    exact no a.property

theorem labelInj (x y : Sum (Iso G s) (BC G s)) (eq : label G s x=label G s y) : x=y := by
  cases x with
  | inl a =>
    cases y with
    | inr k => exact False.elim (sep G s a k eq)
    | inl b =>
      apply congrArg Sum.inl
      have w : Walk (AEdge G s) a.val b.val := Quotient.exact (s:=pathSetoid (AEdge G s) _) eq
      exact Subtype.ext ((lonely G s a _).mp w).symm
  | inr k => cases y with
    | inl a => exact False.elim (sep G s a k eq.symm)
    | inr b => exact congrArg Sum.inr (baseClassInj G s _ _ eq)

end Ramsey552.NormalizedClasses

namespace Ramsey552.NormalizedOdd
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts Ramsey552.FiniteRestore
open Ramsey552.CoreEmbedding Ramsey552.TerminalPairs Ramsey552.CanonicalCount Ramsey552.CountInvariance
open Ramsey552.NormalizedClasses Ramsey552.TerminalCounting Ramsey552.GlobalNormalize Ramsey552.FullCoreCount

private def sumEnum {A B : Type} (xs : Enumeration A) (ys : Enumeration B) : Enumeration (Sum A B) where
  elems := xs.elems.map Sum.inl ++ ys.elems.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (xs.nodup.imp (fun {a b} ne eq => ne (Sum.inl.inj eq))),
      List.pairwise_map.mpr (ys.nodup.imp (fun {a b} ne eq => ne (Sum.inr.inj eq))),?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    cases eq
  covers := by intro i; cases i <;> simp [xs.covers,ys.covers]

private theorem sumAppend {A : Type} (xs ys : List A) (f : A → Nat) :
    sumOn (xs++ys) f=sumOn xs f+sumOn ys f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih => simp [sumOn,ih,Nat.add_assoc]

private theorem sumMap {A B : Type} (xs : List A) (f : A → B) (w : B → Nat) :
    sumOn (xs.map f) w=sumOn xs (fun x => w (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,ih]

variable {V P Q : Type} (G : Gadget V P Q) (s : Tok P Q → Prop)
abbrev CC := canonicalCode (AEdge G s) (GlobalNormalize.symm G (target G s))

noncomputable def weight (xs : Enumeration (Ambient G s)) (v : AC G s) : Nat := by
  classical
  exact pop (CC G s).owner v xs.elems % 2

theorem singletonWeight (xs : Enumeration (Ambient G s)) (z : Iso G s) :
    weight G s xs (label G s (.inl z))=1 := by
  classical
  let C := CC G s
  have ok (y : Ambient G s) : y∈[z.val] ↔ C.owner y = C.owner z.val := by
    simp only [List.mem_singleton]
    exact ⟨congrArg C.owner,fun eq => (lonely G s z y).mp ((C.correct z.val y).mpr eq.symm)⟩
  have n := fibreLength C.owner (C.owner z.val) xs [z.val] (by simp) ok
  change pop C.owner (C.owner z.val) xs.elems%2=1
  rw [n]; simp

theorem pairedWeight (xs : Enumeration (Ambient G s)) (p : P)
    (t : kind G s (G.atPort p)=.t) (o : kind G s (G.atPort (G.opposite p))=.t)
    (z : Ambient G s) (eq : z.val=.inl p) : weight G s xs ((CC G s).owner z)=0 := by
  classical
  obtain ⟨hp,hq,distinct,comp⟩ := ttComponent G s p t o
  let u : Ambient G s := ⟨.inl p,hp⟩
  let v : Ambient G s := ⟨.inl (G.opposite p),hq⟩
  let C := CC G s
  have uv : u≠v := fun h => distinct (congrArg (fun z : Ambient G s => z.val) h)
  have uz : z=u := Subtype.ext eq
  have ok (y : Ambient G s) : y∈[u,v] ↔ C.owner y=C.owner u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · intro m
      have w : Walk (AEdge G s) u y := (comp y).mpr (m.imp
        (fun h => congrArg (fun t : Ambient G s=>t.val) h)
        (fun h => congrArg (fun t : Ambient G s=>t.val) h))
      exact ((C.correct u y).mp w).symm
    · intro h
      exact ((comp y).mp ((C.correct u y).mpr h.symm)).imp
        (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  have n := fibreLength C.owner (C.owner u) xs [u,v] (by simp [uv]) ok
  change pop C.owner (C.owner z) xs.elems%2=0
  rw [uz,n]; simp

noncomputable def baseVertices (us : Enumeration (U G s)) (k : BC G s) : List (U G s) := by
  classical
  exact us.elems.filter (fun i => decide (Quotient.mk (pathSetoid (BEdge G s) (baseSymm G s)) i=k))

theorem baseWeight (xs : Enumeration (Ambient G s)) (us : Enumeration (U G s)) (F : Lists G s)
    (f : U G s → Nat) (demand : ∀ i, (F.dummies i).length+f i=(F.ports i).length) (k : BC G s) :
    weight G s xs (label G s (.inr k)) =
      ((baseVertices G s us k).map (fun i => f i+(F.leaves i).length)).sum%2 := by
  classical
  induction k using Quotient.ind with
  | _ i =>
    let k : BC G s := Quotient.mk _ i
    let K := baseVertices G s us k
    let r := root G s i
    let C := CC G s
    have member (j : U G s) : j∈K ↔ Walk (BEdge G s) i j := by
      change j∈(us.elems.filter _) ↔ _
      simp only [List.mem_filter,us.covers,true_and,decide_eq_true_eq]
      exact ⟨fun eq => Quotient.exact (s:=pathSetoid (BEdge G s) _) eq.symm,
        fun w => (Quotient.sound (s:=pathSetoid (BEdge G s) _) w).symm⟩
    have uniq : K.Nodup := List.Nodup.sublist List.filter_sublist us.nodup
    have ok (y : Ambient G s) : y∈residualList G s F K ↔ C.owner y = C.owner (embed G s r) := by
      refine (residualMembership G s F K r member y).trans ?_
      exact ⟨fun w => ((C.correct _ _).mp w).symm,fun eq => (C.correct _ _).mpr eq.symm⟩
    have n := fibreLength C.owner (C.owner (embed G s r)) xs (residualList G s F K)
      (residualUnique G s F K uniq) ok
    change pop C.owner (C.owner (embed G s r)) xs.elems%2 = _
    rw [n]
    exact residualParity G s F f demand K

noncomputable def isoEnum (xs : Enumeration (Ambient G s)) : Enumeration (Iso G s) := by
  classical
  exact subtypeEnum xs (isolated G s)

/-- Exact odd-component sum for the entire normalized half-edge gadget.
The first term counts all S dummies and all T-side ports of S--T edges.
The second counts the original U components whose demand sum plus number
of T--U pendants is odd. Opposite pairs on T--T edges contribute zero. -/
theorem normalizedOddCount (xs : Enumeration (Ambient G s)) (us : Enumeration (U G s))
    (F : Lists G s) (f : U G s → Nat)
    (demand : ∀ i, (F.dummies i).length+f i=(F.ports i).length) :
    odd (AEdge G s) (GlobalNormalize.symm G (target G s)) xs =
      (isoEnum G s xs).elems.length +
      sumOn (canonicalLabels (BEdge G s) (baseSymm G s) us).elems (fun k =>
        ((baseVertices G s us k).map (fun i => f i+(F.leaves i).length)).sum%2) := by
  classical
  let C := CC G s
  let a := isoEnum G s xs
  let b := canonicalLabels (BEdge G s) (baseSymm G s) us
  let all := canonicalLabels (AEdge G s) (GlobalNormalize.symm G (target G s)) xs
  have start : odd (AEdge G s) (GlobalNormalize.symm G (target G s)) xs =
      sumOn all.elems (weight G s xs) := codedSum C xs.elems all.elems
  have missing (j : AC G s) (h : ¬∃ i, label G s i=j) : weight G s xs j=0 := by
    induction j using Quotient.ind with
    | _ z =>
      rcases alternatives G s z with hz | ⟨p,t,o,eq⟩ | ⟨v,eq⟩
      · exact False.elim (h ⟨.inl ⟨z,hz⟩,rfl⟩)
      · exact pairedWeight G s xs p t o z eq
      · have hit := coreLabel G s v
        rw [eq] at hit
        exact False.elim (h ⟨.inr (Quotient.mk _ v.1),hit.symm⟩)
  rw [start,sumImage (sumEnum a b) all (label G s) (labelInj G s) (weight G s xs) missing]
  change sumOn (a.elems.map Sum.inl ++ b.elems.map Sum.inr) _ = _
  rw [sumAppend,sumMap,sumMap,sumCongr a.elems _ (fun _=>1) (fun z _=>singletonWeight G s xs z),ones]
  apply congrArg (a.elems.length + ·)
  apply sumCongr
  intro k _
  exact baseWeight G s xs us F f demand k

end Ramsey552.NormalizedOdd

namespace Ramsey552.GadgetCardinality
open Ramsey552.FiniteRestore Ramsey552.CanonicalCount Ramsey552.CountInvariance Ramsey552.TerminalCounting

noncomputable def num {A : Type} (xs : List A) (p : A → Prop) : Nat := by
  classical
  exact sumOn xs (fun x => if p x then 1 else 0)

noncomputable def weighted {A : Type} (xs : List A) (p : A → Prop) (f : A → Nat) : Nat := by
  classical
  exact sumOn xs (fun x => if p x then f x else 0)

theorem sumAdd {A : Type} (xs : List A) (f g : A → Nat) :
    sumOn xs (fun a => f a+g a)=sumOn xs f+sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,ih];omega

theorem selectLength {A : Type} (xs : List A) (p : A → Prop) [DecidablePred p] :
    (select p xs).length=num xs p := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x <;> simp [select,num,sumOn,h,ih,num] <;> omega

theorem sieve {A : Type} (xs : List A) (p q : A → Prop) [DecidablePred p] (sub : ∀ x, q x → p x) :
    num (select p xs) (fun y=>q y.val) = num xs q := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x
    · rw [show select p (x::xs) = ⟨x,h⟩::select p xs by simp [select,h]]
      change (if q x then 1 else 0)+num (select p xs) (fun y=>q y.val) =
        (if q x then 1 else 0)+num xs q
      rw [ih]
    · have nx : ¬q x := fun hq => h (sub x hq)
      rw [show select p (x::xs)=select p xs by simp [select,h],ih]
      simp [num,sumOn,nx]

theorem splitCount {A : Type} (xs : List A) (p : A → Prop) :
    num xs p + num xs (fun x => ¬p x)=xs.length := by
  classical
  unfold num
  rw [← sumAdd,← ones xs]
  apply sumCongr
  intro a _;by_cases h:p a <;> simp [h]

theorem numCongr {A : Type} (xs : List A) (p q : A → Prop) (eq : ∀x,p x ↔ q x) :
    num xs p=num xs q := by
  classical
  unfold num
  apply sumCongr
  intro x _; simp only [eq]

theorem popNum {A I : Type} [DecidableEq I] (xs : List A) (o : A → I) (i : I) :
    pop o i xs=num xs (fun x=>o x=i) := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [num,sumOn,pop,ih,num]

/-- Grouping incidence counts at their original vertex preserves every
selected total. The index enumeration may include vertices of degree zero. -/
theorem ownerSum {A I : Type} [DecidableEq I] (is : Enumeration I) (xs : List A) (o : A → I)
    (p : I → Prop) :
    weighted is.elems p (fun i=>pop o i xs)=num xs (fun x=>p (o x)) := by
  classical
  induction xs with
  | nil =>
    change sumOn is.elems (fun i=>if p i then 0 else 0)=0
    simpa using sumZero is.elems
  | cons a xs ih =>
    let d := if p (o a) then 1 else 0
    have entry (i : I) : (if p i then pop o i (a::xs) else 0) =
        (if i=o a then d else 0)+(if p i then pop o i xs else 0) := by
      by_cases e : i=o a
      · subst i; by_cases h:p (o a) <;> simp [pop,d,h]
      · by_cases h:p i <;> simp [pop,d,e,Ne.symm e,h]
    unfold weighted at *
    rw [sumCongr is.elems _ _ (fun i _=>entry i),sumAdd,marker _ _ _ is.nodup,ih]
    simp [num,sumOn,d,is.covers]

theorem weightedSum {A : Type} (xs : List A) (p : A → Prop) (f g h : A → Nat)
    (eq : ∀ x, f x+g x=h x) : weighted xs p f+weighted xs p g=weighted xs p h := by
  classical
  unfold weighted
  rw [← sumAdd]
  apply sumCongr
  intro x _
  by_cases z:p x <;> simp [z,eq]

def tokens {P Q : Type} (ps : Enumeration P) (qs : Enumeration Q) : Enumeration (Sum P Q) where
  elems := ps.elems.map Sum.inl ++ qs.elems.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (ps.nodup.imp (fun {a b} ne eq => ne (Sum.inl.inj eq))),
      List.pairwise_map.mpr (qs.nodup.imp (fun {a b} ne eq => ne (Sum.inr.inj eq))),?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    cases eq
  covers := by intro i; cases i <;> simp [ps.covers,qs.covers]

private theorem appendNum {A : Type} (xs ys : List A) (p : A → Prop) :
    num (xs++ys) p=num xs p+num ys p := by
  classical
  induction xs with
  | nil => simp [num,sumOn]
  | cons a xs ih =>
    change _ + num (xs++ys) p = (_ + num xs p) + num ys p
    rw [ih];omega

private theorem mapNum {A B : Type} (xs : List A) (f : A → B) (p : B → Prop) :
    num (xs.map f) p = num xs (fun a=>p (f a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    classical
    change _ + num (xs.map f) p = _ + num xs (fun a=>p (f a))
    rw [ih]

theorem tokenCount {P Q : Type} (ps : Enumeration P) (qs : Enumeration Q) (p : Sum P Q→Prop) :
    num (tokens ps qs).elems p=num ps.elems (fun a=>p (.inl a))+num qs.elems (fun b=>p (.inr b)) := by
  rw [tokens,appendNum,mapNum,mapNum]

end Ramsey552.GadgetCardinality

namespace Ramsey552.FactorCuts
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.CanonicalCount Ramsey552.CountInvariance Ramsey552.CoreEmbedding Ramsey552.FullCoreCount
open Ramsey552.GlobalNormalize Ramsey552.NormalizedClasses Ramsey552.NormalizedOdd Ramsey552.GadgetCardinality

variable {V P Q : Type} (G : Gadget V P Q) (s : Tok P Q → Prop)

noncomputable def cloudLists (ps : Enumeration P) (qs : Enumeration Q) : Lists G s := by
  classical
  let a := fun i : U G s => subtypeEnum ps (fun p => G.atPort p=i.val)
  let b := fun i : U G s => subtypeEnum qs (fun q => G.atDummy q=i.val)
  let c := fun i : U G s => subtypeEnum ps (fun r =>
    kind G s (G.atPort r)=.t ∧ G.atPort (G.opposite r)=i.val)
  exact ⟨fun i=>(a i).elems,fun i=>(b i).elems,fun i=>(c i).elems,
    fun i=>(a i).covers,fun i=>(b i).covers,fun i=>(c i).covers,
    fun i=>(a i).nodup,fun i=>(b i).nodup,fun i=>(c i).nodup⟩

noncomputable def uEnum (vs : Enumeration V) : Enumeration (U G s) := by
  classical
  exact subtypeEnum vs (fun v=>kind G s v=.u)

noncomputable def qOdd (vs : Enumeration V) (ps : Enumeration P) (qs : Enumeration Q)
    (f : V → Nat) : Nat :=
  let us := uEnum G s vs
  let F := cloudLists G s ps qs
  sumOn (canonicalLabels (BEdge G s) (baseSymm G s) us).elems (fun k =>
    ((baseVertices G s us k).map (fun i => f i.val + (F.leaves i).length)).sum%2)

def rawIso : Tok P Q → Prop
  | .inl p => kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.s
  | .inr q => kind G s (G.atDummy q)=.s

private theorem isoLives (z : Tok P Q) : rawIso G s z → target G s z := by
  cases z with
  | inl p =>
    intro h
    change kind G s (G.atPort p)≠.s
    rw [h.1];decide
  | inr q =>
    intro h
    change kind G s (G.atDummy q)≠.t
    rw [show kind G s (G.atDummy q)=.s from h];decide

/-- Number of surviving isolated tokens in a normalized cut, directly
expressed as S-side dummy slots plus original T-to-S half-edges. -/
theorem isolatedCount (ps : Enumeration P) (qs : Enumeration Q) :
    (isoEnum G s (liveEnum (tokens ps qs) (target G s))).elems.length =
    num ps.elems (fun p => kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.s) +
    num qs.elems (fun q => kind G s (G.atDummy q)=.s) := by
  classical
  simp only [isoEnum,liveEnum,subtypeEnum,selectLength]
  have same (x : Ambient G s) : isolated G s x ↔ rawIso G s x.val := by
    obtain ⟨v,hv⟩ := x
    cases v <;> rfl
  rw [numCongr _ _ (fun x=>rawIso G s x.val) same]
  rw [sieve _ _ _ (isoLives G s),tokenCount]
  rfl

theorem deletedCount (ps : Enumeration P) (qs : Enumeration Q) :
    (tokens ps qs).elems.length =
      (liveEnum (tokens ps qs) (target G s)).elems.length +
      num ps.elems (fun p=>kind G s (G.atPort p)=.s) +
      num qs.elems (fun q=>kind G s (G.atDummy q)=.t) := by
  classical
  let all := tokens ps qs
  let live := target G s
  have p := numCongr ps.elems (fun p => ¬live (.inl p)) (fun p=>kind G s (G.atPort p)=.s)
    (by intro p;change (¬¬_) ↔ _;exact Classical.not_not)
  have q := numCongr qs.elems (fun q => ¬live (.inr q)) (fun q=>kind G s (G.atDummy q)=.t)
    (by intro q;change (¬¬_) ↔ _;exact Classical.not_not)
  have d : num all.elems (fun x=>¬live x) =
      num ps.elems (fun p=>kind G s (G.atPort p)=.s)+num qs.elems (fun q=>kind G s (G.atDummy q)=.t) := by
    exact (tokenCount ps qs (fun x=>¬live x)).trans (congr (congrArg Nat.add p) q)
  change all.elems.length = (liveEnum all live).elems.length + _ + _
  simp only [liveEnum,subtypeEnum,selectLength]
  rw [← splitCount all.elems live,d]
  omega

private theorem localDemand [DecidableEq V] (ps : Enumeration P) (qs : Enumeration Q) (f : V → Nat)
    (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems) (i : U G s) :
    ((cloudLists G s ps qs).dummies i).length+f i.val = ((cloudLists G s ps qs).ports i).length := by
  classical
  simp only [cloudLists,subtypeEnum,selectLength]
  rw [←popNum,←popNum]
  exact law i.val

private theorem byClass (s : Tok P Q → Prop) [DecidableEq V] (vs : Enumeration V) (ps : Enumeration P)
    (qs : Enumeration Q) (f : V → Nat) (tag : NormalizeCuts.Class)
    (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems) :
    num qs.elems (fun q => kind G s (G.atDummy q)=tag) +
      weighted vs.elems (fun v=>kind G s v=tag) f =
    num ps.elems (fun p => kind G s (G.atPort p)=tag) := by
  classical
  rw [← ownerSum vs qs.elems G.atDummy (fun v=>kind G s v=tag),
    ← ownerSum vs ps.elems G.atPort (fun v=>kind G s v=tag)]
  exact weightedSum vs.elems _ _ _ _ law

/-- Exact original f-factor deficiency in a normalized half-edge gadget.
Here q counts odd U components weighted by demand and T boundary edges.
The T-to-S count is taken once per original edge, on its T-side port. -/
theorem normalizedIdentity [DecidableEq V] (vs : Enumeration V) (ps : Enumeration P)
    (qs : Enumeration Q) (f : V → Nat)
    (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems) :
    deficiency G (tokens ps qs) (target G s) =
    (qOdd G s vs ps qs f:Int) +
    (num ps.elems (fun p=>kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.s):Int) +
    (weighted vs.elems (fun v=>kind G s v=.t) f:Int) -
    (weighted vs.elems (fun v=>kind G s v=.s) f:Int) -
    (num ps.elems (fun p=>kind G s (G.atPort p)=.t):Int) := by
  classical
  let all := tokens ps qs
  let xs := liveEnum all (target G s)
  have oddN := normalizedOddCount G s xs (uEnum G s vs) (cloudLists G s ps qs)
    (fun i=>f i.val) (localDemand G s ps qs f law)
  change odd (AEdge G s) (GlobalNormalize.symm G (target G s)) xs =
    (isoEnum G s xs).elems.length+qOdd G s vs ps qs f at oddN
  rw [isolatedCount] at oddN
  have deleted := deletedCount G s ps qs
  have ss := byClass G s vs ps qs f .s law
  have tt := byClass G s vs ps qs f .t law
  change (odd (AEdge G s) (GlobalNormalize.symm G (target G s)) xs:Int) -
    ((all.elems.length:Int)-(xs.elems.length:Int)) = _
  change all.elems.length=xs.elems.length+_+_ at deleted
  omega

/-- If the original graph satisfies its prescribed-degree cut inequalities,
every deletion set of the matching gadget satisfies Tutte's necessary and
sufficient perfect-matching inequality. The finite ambient graph is
actual, with quotient connected components and canonical cardinality. -/
theorem tutteConditions [DecidableEq V] (vs : Enumeration V) (ps : Enumeration P)
    (qs : Enumeration Q) (f : V → Nat)
    (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems)
    (cuts : ∀ s : Tok P Q → Prop,
      qOdd G s vs ps qs f +
      num ps.elems (fun p=>kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.s) +
      weighted vs.elems (fun v=>kind G s v=.t) f ≤
      weighted vs.elems (fun v=>kind G s v=.s) f +
      num ps.elems (fun p=>kind G s (G.atPort p)=.t)) :
    ∀ live : Tok P Q → Prop,
      odd (Residual G live) (GlobalNormalize.symm G live) (liveEnum (tokens ps qs) live) ≤
        (tokens ps qs).elems.length - (liveEnum (tokens ps qs) live).elems.length := by
  classical
  intro live
  have norm := maximalAtNormalized G (tokens ps qs) live
  rw [normalizedIdentity G live vs ps qs f law] at norm
  have cut := cuts live
  unfold deficiency at norm
  omega

end Ramsey552.FactorCuts

namespace Ramsey552.MateProjection
open Ramsey552.RestoreCases Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.TerminalCounting
open Ramsey552.GadgetCardinality

variable {V P Q : Type} (G : Gadget V P Q)

/-- Involutive perfect-matching mate on the actual full half-edge gadget.
Validity of its matched edges is encoded by the exact gadget adjacency. -/
structure PerfectMate where
  mate : Tok P Q → Tok P Q
  involutive : ∀ x, mate (mate x)=x
  adjacent : ∀ x, Adj G x (mate x)

def chosen (M : PerfectMate G) (p : P) := M.mate (.inl p)=.inl (G.opposite p)

private theorem reverseChosen (M : PerfectMate G) (p : P) (h : chosen G M p) :
    chosen G M (G.opposite p) := by
  have back := M.involutive (.inl p)
  rw [show M.mate (.inl p)=.inl (G.opposite p) from h] at back
  simpa [chosen,G.involution] using back

theorem symmetricChoice (M : PerfectMate G) (p : P) : chosen G M p ↔ chosen G M (G.opposite p) := by
  constructor
  · exact reverseChosen G M p
  · intro h;simpa only [G.involution] using reverseChosen G M (G.opposite p) h

private theorem dummyMate (M : PerfectMate G) (q : Q) :
    ∃ p, M.mate (.inr q)=.inl p ∧ G.atPort p=G.atDummy q := by
  have e := M.adjacent (.inr q)
  cases eq : M.mate (.inr q) with
  | inr r => rw [eq] at e; exact False.elim e
  | inl p => rw [eq] at e; exact ⟨p,rfl,e.symm⟩

noncomputable def usedPort (M : PerfectMate G) (q : Q) : P := Classical.choose (dummyMate G M q)

private theorem forward (M : PerfectMate G) (q : Q) : M.mate (.inr q)=.inl (usedPort G M q) :=
  (Classical.choose_spec (dummyMate G M q)).1

private theorem ownerUsed (M : PerfectMate G) (q : Q) : G.atPort (usedPort G M q)=G.atDummy q :=
  (Classical.choose_spec (dummyMate G M q)).2

private theorem backward (M : PerfectMate G) (q : Q) : M.mate (.inl (usedPort G M q))=.inr q := by
  rw [← forward G M];exact M.involutive _

theorem differentPorts (M : PerfectMate G) (q r : Q) (eq : usedPort G M q=usedPort G M r) : q=r := by
  have h := backward G M q
  rw [eq,backward] at h
  exact (Sum.inr.inj h).symm

private theorem notChosen (M : PerfectMate G) (q : Q) : ¬chosen G M (usedPort G M q) := by
  intro eq
  change M.mate (.inl (usedPort G M q))=.inl _ at eq
  rw [backward] at eq
  contradiction

private theorem unused (M : PerfectMate G) (p : P) (h : ¬chosen G M p) : ∃ q, usedPort G M q=p := by
  have e := M.adjacent (.inl p)
  cases m : M.mate (.inl p) with
  | inl r =>
    rw [m] at e
    exact False.elim (h (m.trans (congrArg Sum.inl e.symm)))
  | inr q =>
    have rev := M.involutive (.inl p)
    rw [m,forward] at rev
    exact ⟨q,Sum.inl.inj rev⟩

/-- Counts original selected incidences at every vertex. The unselected
local ports are in bijection with the local dummies. -/
theorem localDegree (M : PerfectMate G) (ps : Enumeration P) (qs : Enumeration Q) (v : V) :
    num ps.elems (fun p => G.atPort p=v ∧ chosen G M p) +
      num qs.elems (fun q => G.atDummy q=v) =
    num ps.elems (fun p => G.atPort p=v) := by
  classical
  let w := fun p => if G.atPort p=v ∧ ¬chosen G M p then 1 else 0
  have supp (p : P) (h : ¬∃ q, usedPort G M q=p) : w p=0 := by
    have yes : chosen G M p := Classical.byContradiction (fun ne => h (unused G M p ne))
    simp [w,yes]
  have onDummy (q : Q) : w (usedPort G M q)=if G.atDummy q=v then 1 else 0 := by
    simp [w,ownerUsed,notChosen]
  have count : sumOn ps.elems w = num qs.elems (fun q => G.atDummy q=v) :=
    (sumImage qs ps (usedPort G M) (differentPorts G M) w supp).trans
      (sumCongr qs.elems _ _ (fun q _ => onDummy q))
  rw [← count]
  unfold num
  rw [← sumAdd]
  apply sumCongr
  intro p _
  by_cases eq : G.atPort p=v <;> by_cases sel : chosen G M p <;> simp [w,eq,sel]

/-- A selection of ordinary original edges, represented by symmetric
opposite incidences, with the prescribed degree at each original vertex. -/
structure OriginalFactor (ps : Enumeration P) (f : V → Nat) where
  selected : P → Prop
  symmetric : ∀ p, selected p ↔ selected (G.opposite p)
  degree : ∀ v, num ps.elems (fun p=>G.atPort p=v ∧ selected p)=f v

def fromPerfectMate [DecidableEq V] (M : PerfectMate G) (ps : Enumeration P) (qs : Enumeration Q)
    (f : V → Nat) (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems) :
    OriginalFactor G ps f where
  selected := chosen G M
  symmetric := symmetricChoice G M
  degree := by
    intro v
    have h := localDegree G M ps qs v
    have eq := law v
    rw [popNum,popNum] at eq
    omega

end Ramsey552.MateProjection

namespace Ramsey552.OriginalGraphFactor
open Ramsey552.RestoreCases Ramsey552.FiniteRestore Ramsey552.CanonicalCount Ramsey552.TerminalCounting
open Ramsey552.GadgetCardinality Ramsey552.MateProjection Ramsey552.CountInvariance

variable {V P Q : Type} (G : Gadget V P Q)

/-- Each port represents an actual ordered edge of the host graph;
simplicity means a source/target pair determines the port. -/
structure Represents (E : V → V → Prop) where
  actual : ∀ p, E (G.atPort p) (G.atPort (G.opposite p))
  unique : ∀ p q, G.atPort p=G.atPort q →
    G.atPort (G.opposite p)=G.atPort (G.opposite q) → p=q

def factorEdge {ps : Enumeration P} {f : V → Nat} (F : OriginalFactor G ps f) (x y : V) : Prop :=
  ∃ p, F.selected p ∧ G.atPort p=x ∧ G.atPort (G.opposite p)=y

theorem factorSymmetric {ps : Enumeration P} {f : V → Nat} (F : OriginalFactor G ps f)
    (x y : V) (h : factorEdge G F x y) : factorEdge G F y x := by
  obtain ⟨p,sel,s,t⟩ := h
  exact ⟨G.opposite p,(F.symmetric p).mp sel,t,by simpa only [G.involution] using s⟩

theorem factorLoopless {ps : Enumeration P} {f : V → Nat} (F : OriginalFactor G ps f) (x : V) :
    ¬factorEdge G F x x := by
  rintro ⟨p,_,s,t⟩
  exact G.external p (t.trans s.symm)

theorem factorSubgraph {E : V → V → Prop} (R : Represents G E) {ps : Enumeration P}
    {f : V → Nat} (F : OriginalFactor G ps f) (x y : V) (h : factorEdge G F x y) : E x y := by
  obtain ⟨p,_,rfl,rfl⟩ := h
  exact R.actual p

/-- The degree is counted directly on original graph vertices and counts
each neighbor once. -/
theorem graphDegree {E : V → V → Prop} (R : Represents G E) (vs : Enumeration V)
    (ps : Enumeration P) {f : V → Nat} (F : OriginalFactor G ps f) (v : V) :
    num vs.elems (factorEdge G F v)=f v := by
  classical
  let keep := fun p => G.atPort p=v ∧ F.selected p
  let chosen := subtypeEnum ps keep
  let endpoint := fun p : {p // keep p} => G.atPort (G.opposite p.val)
  let w := fun u => if factorEdge G F v u then 1 else 0
  have inj (p q : {p // keep p}) (h : endpoint p=endpoint q) : p=q := by
    exact Subtype.ext (R.unique p.val q.val (p.property.1.trans q.property.1.symm) h)
  have support (u : V) (no : ¬∃p, endpoint p=u) : w u=0 := by
    have ne : ¬factorEdge G F v u := by
      rintro ⟨p,hp,atv,hq⟩
      exact no ⟨⟨p,atv,hp⟩,hq⟩
    simp [w,ne]
  have imageOne (p : {p // keep p}) : w (endpoint p)=1 := by
    have adj : factorEdge G F v (endpoint p) := ⟨p.val,p.property.2,p.property.1,rfl⟩
    simp [w,adj]
  change sumOn vs.elems w = _
  rw [sumImage chosen vs endpoint inj w support,sumCongr chosen.elems _ _ (fun p _ => imageOne p),ones]
  change (select keep ps.elems).length = _
  rw [selectLength]
  exact F.degree v

/-- Output of a perfect matching is a spanning, symmetric loopless edge
subrelation of the original host with precisely the prescribed degrees. -/
theorem subgraphFromMate [DecidableEq V] {E : V → V → Prop} (R : Represents G E)
    (vs : Enumeration V) (ps : Enumeration P) (qs : Enumeration Q) (f : V → Nat)
    (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems)
    (mate : PerfectMate G) : ∃ H : V → V → Prop,
      (∀ x y, H x y → H y x) ∧ (∀ x, ¬H x x) ∧ (∀ x y, H x y → E x y) ∧
      ∀ x, num vs.elems (H x)=f x := by
  let F := fromPerfectMate G mate ps qs f law
  exact ⟨factorEdge G F,factorSymmetric G F,factorLoopless G F,factorSubgraph G R F,
    graphDegree G R vs ps F⟩

end Ramsey552.OriginalGraphFactor

namespace Ramsey552.OddCutBounds
open Ramsey552.FiniteRestore Ramsey552.CanonicalCount Ramsey552.CountInvariance Ramsey552.TerminalCounting
open Ramsey552.RestoreCases Ramsey552.NormalizeCuts Ramsey552.CoreEmbedding Ramsey552.NormalizedClasses
open Ramsey552.NormalizedOdd Ramsey552.FactorCuts Ramsey552.GadgetCardinality

private theorem sumBound {I : Type} (is : List I) (f : I → Nat) :
    sumOn is (fun i=>f i%2) ≤ is.length := by
  induction is with
  | nil => exact Nat.le_refl 0
  | cons i is ih => simp only [sumOn,List.length_cons];omega

private theorem modulo {I : Type} (is : List I) (f : I → Nat) :
    (sumOn is (fun i=>f i%2))%2=(sumOn is f)%2 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [sumOn];omega

private theorem nested {I J : Type} [DecidableEq J] (js : Enumeration J) (is : List I)
    (o : I → J) (f : I → Nat) :
    sumOn js.elems (fun j=>sumOn is (fun i=>if o i=j then f i else 0))=sumOn is f := by
  induction is with
  | nil => exact sumZero js.elems
  | cons i is ih =>
    simp only [sumOn,sumAdd,ih]
    have eq (j : J) : (if o i=j then f i else 0) = if j=o i then f i else 0 := by simp [eq_comm]
    rw [sumCongr js.elems _ _ (fun j _=>eq j),marker _ _ _ js.nodup]
    simp [js.covers]

private theorem filtered {I : Type} (xs : List I) (p : I → Prop) [DecidablePred p] (f : I → Nat) :
    ((xs.filter (fun i=> decide (p i))).map f).sum = sumOn xs (fun i=>if p i then f i else 0) := by
  induction xs with
  | nil => rfl
  | cons i is ih => by_cases t:p i <;> simp [t,sumOn,ih]

private theorem selectAll {I : Type} (xs : List I) (p : I → Prop) [DecidablePred p] (f : I → Nat)
    (all : ∀ i,p i) : sumOn (select p xs) (fun a=> f a.val)=sumOn xs f := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [select,all,sumOn,ih]

variable {V P Q : Type} (G : Gadget V P Q) (s : Tok P Q → Prop)

theorem qBound (vs : Enumeration V) (ps : Enumeration P) (qs : Enumeration Q) (f : V → Nat) :
    qOdd G s vs ps qs f ≤ (canonicalLabels (BEdge G s) (baseSymm G s) (uEnum G s vs)).elems.length :=
  sumBound _ _

theorem qParity (vs : Enumeration V) (ps : Enumeration P) (qs : Enumeration Q) (f : V → Nat) :
    qOdd G s vs ps qs f % 2 =
      (sumOn (uEnum G s vs).elems (fun i => f i.val + ((cloudLists G s ps qs).leaves i).length))%2 := by
  classical
  let us := uEnum G s vs
  let js := canonicalLabels (BEdge G s) (baseSymm G s) us
  let o := (canonicalCode (BEdge G s) (baseSymm G s)).owner
  let w := fun i : U G s => f i.val + ((cloudLists G s ps qs).leaves i).length
  change (sumOn js.elems (fun j => ((baseVertices G s us j).map w).sum%2))%2 = _
  rw [modulo]
  have fibre (j : BC G s) : ((baseVertices G s us j).map w).sum =
      sumOn us.elems (fun i=>if o i=j then w i else 0) := by
    unfold baseVertices
    exact filtered _ _ _
  rw [sumCongr js.elems _ _ (fun j _ => fibre j), nested js us.elems o w]

/-- When both original cut sides are empty there are no pendant tokens,
so the sum of odd-component weights has the parity of total demand. -/
theorem emptyParity (vs : Enumeration V) (ps : Enumeration P) (qs : Enumeration Q) (f : V → Nat)
    (all : ∀v, kind G s v=.u) : qOdd G s vs ps qs f % 2=(sumOn vs.elems f)%2 := by
  classical
  rw [qParity]
  have bare (i : U G s) : ((cloudLists G s ps qs).leaves i).length=0 := by
    simp only [cloudLists,subtypeEnum,selectLength]
    unfold num
    simpa only [all, reduceCtorEq, false_and, if_false] using sumZero ps.elems
  simp only [bare,Nat.add_zero]
  unfold uEnum subtypeEnum
  rw [selectAll _ _ f all]

end Ramsey552.OddCutBounds

/- Translate the finite path calculation into Mathlib's perfect-matching theorem. -/
namespace Ramsey552.GraphTutte
open SimpleGraph Finset Ramsey552.FiniteRestore Ramsey552.CountInvariance

noncomputable def enumeration (A : Type) [Finite A] : Enumeration A := by
  classical
  letI := Fintype.ofFinite A
  exact ⟨(Finset.univ : Finset A).toList, Finset.nodup_toList _, fun a => by simp⟩

theorem walk_iff {A : Type} (G : SimpleGraph A) (x y : A) :
    RestoreComponent.Walk G.Adj x y ↔ G.Reachable x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact .tail ih e
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ e ih => exact .tail ih e

private def componentCode {A : Type} (G : SimpleGraph A) : Coding A G.ConnectedComponent G.Adj where
  owner := G.connectedComponentMk
  correct := fun x y => (walk_iff G x y).trans SimpleGraph.ConnectedComponent.eq.symm

private theorem sumOn_finset {A : Type} (s : Finset A) (f : A → Nat) :
    sumOn s.toList f = ∑ x ∈ s, f x := by
  classical
  have fold (xs : List A) : sumOn xs f = (xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [sumOn,ih]
  rw [fold, ← List.sum_toFinset f (Finset.nodup_toList s), Finset.toList_toFinset]

/-- The intrinsic odd component count agrees with Mathlib on every finite simple graph,
including the empty graph and arbitrary duplicate-free complete vertex enumerations. -/
theorem odd_eq {A : Type} [Finite A] (G : SimpleGraph A) (xs : Enumeration A) :
    CanonicalCount.odd G.Adj (fun _ _ h => G.symm.symm _ _ h) xs = G.oddComponents.ncard := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite G.ConnectedComponent
  let L : Enumeration G.ConnectedComponent :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun c => by simp⟩
  have population (c : G.ConnectedComponent) :
      pop (componentCode G).owner c xs.elems = c.supp.ncard := by
    have h := TerminalCounting.fibreLength (componentCode G).owner c xs c.supp.toFinset.toList
      (Finset.nodup_toList _) (fun a => by
        change a ∈ c.supp.toFinset.toList ↔ G.connectedComponentMk a = c
        simpa only [Finset.mem_toList, Set.mem_toFinset] using c.mem_supp_iff a)
    simpa only [Finset.length_toList, Set.ncard_eq_toFinset_card'] using h
  have weight (c : G.ConnectedComponent) :
      pop (componentCode G).owner c xs.elems % 2 = if c ∈ G.oddComponents then 1 else 0 := by
    rw [population]
    change c.supp.ncard % 2 = if Odd c.supp.ncard then 1 else 0
    by_cases h : Odd c.supp.ncard
    · rw [if_pos h]
      exact Nat.odd_iff.mp h
    · rw [if_neg h]
      have hm : c.supp.ncard % 2 ≠ 1 := fun eq => h (Nat.odd_iff.mpr eq)
      omega
  rw [CanonicalCount.agrees _ xs xs (componentCode G) L, TerminalCounting.codedSum]
  change sumOn (Finset.univ : Finset G.ConnectedComponent).toList _ = _
  rw [sumOn_finset]
  calc
    _ = ∑ c : G.ConnectedComponent, (if c ∈ G.oddComponents then 1 else 0 : Nat) :=
      Finset.sum_congr rfl (fun c _ => weight c)
    _ = _ := by
      have sets : (Finset.univ.filter (fun c => c ∈ G.oddComponents)) = G.oddComponents.toFinset := by ext; simp
      simpa only [Finset.sum_boole, Nat.cast_id, sets, Set.ncard_eq_toFinset_card']

/-- Each verified deletion bound on surviving vertices is a Tutte condition.
The resulting perfect matching is an actual subgraph of the supplied graph. -/
theorem matching_of_bounds {A : Type} [Finite A] (G : SimpleGraph A)
    (bound : ∀ u : Set A,
      CanonicalCount.odd (fun x y : {a // a ∉ u} => G.Adj x.val y.val)
        (fun _ _ h => G.symm.symm _ _ h) (enumeration {a // a ∉ u}) ≤ u.ncard) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply SimpleGraph.tutte.mpr
  intro u viol
  let H := (⊤ : G.Subgraph).deleteVerts u
  let X := {a // a ∉ u}
  let j (x : X) : H.verts := ⟨x.val, ⟨Set.mem_univ _,x.property⟩⟩
  have inj : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun z : H.verts => z.val) h)
  have onto (y : H.verts) : ∃ x, j x = y := ⟨⟨y.val,y.property.2⟩,Subtype.ext rfl⟩
  have preserve (x y : X) : G.Adj x.val y.val ↔ H.coe.Adj (j x) (j y) := by
    change _ ↔ ((⊤ : G.Subgraph).deleteVerts u).Adj x.val y.val
    rw [Subgraph.deleteVerts_adj]
    simp [x.property,y.property]
  have eq := CountIsomorphism.oddIsomorphism
    (fun (x y : X) (h : G.Adj x.val y.val) => G.symm.symm _ _ h)
    (fun (x y : H.verts) (h : H.coe.Adj x y) => H.coe.symm.symm _ _ h)
    j (fun _ _ h => inj h) onto preserve (enumeration X) (enumeration H.verts)
  have enough : H.coe.oddComponents.ncard ≤ u.ncard := calc
    _ = CanonicalCount.odd H.coe.Adj (fun _ _ h => H.coe.symm.symm _ _ h) (enumeration H.verts) :=
      (odd_eq H.coe (enumeration H.verts)).symm
    _ = CanonicalCount.odd (fun x y : X => G.Adj x.val y.val) (fun _ _ h => G.symm.symm _ _ h) (enumeration X) :=
      eq.symm
    _ ≤ u.ncard := bound u
  change u.ncard < H.coe.oddComponents.ncard at viol
  exact Nat.not_lt_of_ge enough viol

end Ramsey552.GraphTutte

namespace Ramsey552.GraphGadgetMate
open SimpleGraph Finset Ramsey552.RestoreCases Ramsey552.FiniteRestore

variable {V P Q : Type} (G : Gadget V P Q)

/-- Realize the port-and-dummy adjacency as a loopless undirected Mathlib graph. -/
def graph : SimpleGraph (Tok P Q) where
  Adj := Adj G
  symm := ⟨adjSymm G⟩
  loopless := ⟨fun x hx => by
    cases x with
    | inl p => exact G.external p (congrArg G.atPort hx)
    | inr q => exact hx⟩

private theorem enum_length {A : Type} [Finite A] (xs : Enumeration A) :
    xs.elems.length = Nat.card A := by
  classical
  letI := Fintype.ofFinite A
  have all : xs.elems.toFinset = Finset.univ := by ext a; simp [xs.covers]
  rw [← List.toFinset_card_of_nodup xs.nodup, all, Finset.card_univ, Nat.card_eq_fintype_card]

/-- A bound on the number of residual odd components for every token deletion
produces an involutive mate on the very same ports and dummies. -/
theorem mate_of_bounds [Finite P] [Finite Q] (all : Enumeration (Tok P Q))
    (bound : ∀ live : Tok P Q → Prop,
      CanonicalCount.odd (Residual G live) (GlobalNormalize.symm G live)
          (GlobalNormalize.liveEnum all live) ≤
        all.elems.length-(GlobalNormalize.liveEnum all live).elems.length) :
    Nonempty (MateProjection.PerfectMate G) := by
  classical
  have enough (u : Set (Tok P Q)) :
      CanonicalCount.odd (fun x y : {a // a ∉ u} => (graph G).Adj x.val y.val)
        (fun _ _ h => h.symm) (GraphTutte.enumeration {a // a ∉ u}) ≤ u.ncard := by
    let live := fun x => x ∉ u
    let X := Live live
    let adj := Residual G live
    let enum := GlobalNormalize.liveEnum all live
    have same := CountIsomorphism.oddIsomorphism (GlobalNormalize.symm G live) (GlobalNormalize.symm G live)
      (id : X → X) (fun _ _ h => h) (fun x => ⟨x,rfl⟩) (fun _ _ => Iff.rfl)
      enum (GraphTutte.enumeration X)
    have h := bound live
    have left : enum.elems.length = uᶜ.ncard := by
      calc
        enum.elems.length = Nat.card X := enum_length enum
        _ = uᶜ.ncard := Nat.card_coe_set_eq uᶜ
    have size := u.ncard_add_ncard_compl
    have total := enum_length all
    change CanonicalCount.odd adj _ enum ≤ all.elems.length-enum.elems.length at h
    change CanonicalCount.odd adj _ (GraphTutte.enumeration X) ≤ u.ncard
    calc
      _ = CanonicalCount.odd adj (GlobalNormalize.symm G live) enum := same.symm
      _ ≤ all.elems.length-enum.elems.length := h
      _ ≤ u.ncard := by omega
  obtain ⟨M,hM⟩ := GraphTutte.matching_of_bounds (graph G) enough
  have existsOne := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let mate (a : Tok P Q) := Classical.choose (existsOne a).exists
  have ma (a : Tok P Q) : M.Adj a (mate a) := Classical.choose_spec (existsOne a).exists
  refine ⟨⟨mate, fun a => (existsOne (mate a)).unique (ma (mate a)) (ma a).symm,
    fun a => M.adj_sub (ma a)⟩⟩

end Ramsey552.GraphGadgetMate

/- Ordered original edges and local Fin slots realize the half-edge proof
on the actual Mathlib simple graph. -/
namespace Ramsey552.GraphIncidence
open Ramsey552.FiniteRestore Ramsey552.RestoreCases Ramsey552.MateProjection Ramsey552.OriginalGraphFactor
open Ramsey552.GadgetCardinality Ramsey552.CanonicalCount Ramsey552.CountIsomorphism
open SimpleGraph

variable {V : Type} (G : SimpleGraph V) (spare : V → Nat)

abbrev Port := {p : V × V // G.Adj p.1 p.2}
abbrev Dummy (spare : V → Nat) := (v : V) × Fin (spare v)

def incidence : Gadget V (Port G) (Dummy spare) where
  atPort := fun p => p.val.1
  atDummy := Sigma.fst
  opposite := fun p => ⟨(p.val.2,p.val.1),p.property.symm⟩
  involution := fun _ => Subtype.ext (Prod.ext rfl rfl)
  external := fun p => p.property.ne'

theorem represents : Represents (incidence G spare) G.Adj where
  actual := fun p => p.property
  unique := fun _ _ e₁ e₂ => Subtype.ext (Prod.ext e₁ e₂)

/-- Complete finite lists have their ordinary Mathlib cardinality. -/
theorem enumeration_card {A : Type} [Fintype A] (xs : Enumeration A) :
    xs.elems.length = Fintype.card A := by
  classical
  let known : Enumeration A :=
    ⟨(Finset.univ : Finset A).toList,Finset.nodup_toList _,fun a => by simp⟩
  exact (lengthInvariant xs known).trans (by simp [known])

/-- Relational counting in the finite proof agrees with Mathlib cardinality
for arbitrary complete enumerations. -/
theorem count_subtype {A : Type} [Finite A] (xs : Enumeration A) (p : A → Prop) :
    num xs.elems p = Nat.card {x // p x} := by
  classical
  let := Fintype.ofFinite {x // p x}
  let part := subtypeEnum xs p
  calc
    _ = part.elems.length := (selectLength xs.elems p).symm
    _ = Fintype.card {x // p x} := enumeration_card part
    _ = _ := Nat.card_eq_fintype_card.symm

theorem count_neighbors [Fintype V] [DecidableRel G.Adj] (xs : Enumeration V) (v : V) :
    num xs.elems (G.Adj v)=G.degree v := by
  classical
  rw [count_subtype]
  change Nat.card (G.neighborSet v)=G.degree v
  rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]

def portFibre (v : V) : {p : Port G // p.val.1=v} ≃ G.neighborSet v where
  toFun p := ⟨p.val.val.2,by
    change G.Adj v p.val.val.2
    exact Eq.mp (congrArg (fun w => G.Adj w p.val.val.2) p.property) p.val.property⟩
  invFun x := ⟨⟨⟨v,x.val⟩,x.property⟩,rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext p.property.symm rfl
  right_inv _ := rfl

def dummyFibre (v : V) : {q : Dummy spare // q.1=v} ≃ Fin (spare v) where
  toFun q := cast (congrArg (fun w=>Fin (spare w)) q.property) q.val.2
  invFun k := ⟨⟨v,k⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨v',k⟩,h⟩
    change v'=v at h
    cases h
    rfl
  right_inv _ := rfl

theorem port_population [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (ps : Enumeration (Port G)) (v : V) :
    pop (incidence G spare).atPort v ps.elems=G.degree v := by
  classical
  rw [popNum,count_subtype]
  exact (Nat.card_congr (portFibre G v)).trans
    (Nat.card_eq_fintype_card.trans (G.card_neighborSet_eq_degree v))

theorem dummy_population [Fintype V] [DecidableEq V]
    (qs : Enumeration (Dummy spare)) (v : V) :
    pop (incidence G spare).atDummy v qs.elems=spare v := by
  classical
  rw [popNum,count_subtype]
  exact (Nat.card_congr (dummyFibre spare v)).trans (Nat.card_fin _)

def originalFactorGraph {ps : Enumeration (Port G)} {f : V → Nat}
    (F : OriginalFactor (incidence G spare) ps f) : SimpleGraph V where
  Adj := factorEdge (incidence G spare) F
  symm := ⟨factorSymmetric (incidence G spare) F⟩
  loopless := ⟨factorLoopless (incidence G spare) F⟩

/-- The selected original incidences give a spanning Mathlib graph below
the original graph, with the specified Mathlib degree at every vertex. -/
theorem prescribedSubgraph [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (vs : Enumeration V) (ps : Enumeration (Port G)) (qs : Enumeration (Dummy spare))
    (f : V → Nat) (degreeLaw : ∀ v, spare v+f v=G.degree v)
    (mate : PerfectMate (incidence G spare)) :
    ∃ F : SimpleGraph V, F ≤ G ∧ ∀ [DecidableRel F.Adj] (v : V), F.degree v=f v := by
  classical
  let g := incidence G spare
  have law (v : V) : pop g.atDummy v qs.elems+f v=pop g.atPort v ps.elems := by
    rw [dummy_population G spare,port_population G spare]; exact degreeLaw v
  let selected := fromPerfectMate g mate ps qs f law
  let F := originalFactorGraph G spare selected
  refine ⟨F,?_,?_⟩
  · intro x y h
    exact factorSubgraph g (represents G spare) selected x y h
  · intro _ v
    have degree := graphDegree g (represents G spare) vs ps selected v
    exact (count_neighbors F vs v).symm.trans degree

end Ramsey552.GraphIncidence

namespace Ramsey552.GraphOddCuts
open SimpleGraph Finset
open Ramsey552.FiniteRestore Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.CanonicalCount Ramsey552.CountInvariance Ramsey552.CountIsomorphism Ramsey552.CoreEmbedding
open Ramsey552.NormalizedClasses Ramsey552.FactorCuts Ramsey552.GraphIncidence

variable {V : Type} (G : SimpleGraph V) (spare : V → Nat)
variable (live : Tok (Port G) (Dummy spare) → Prop)

/-- An edge of the U crossing graph is exactly an original edge between
its two U-class vertices. -/
theorem base_adj (i j : U (incidence G spare) live) :
    BEdge (incidence G spare) live i j ↔ G.Adj i.val j.val := by
  constructor
  · rintro ⟨p,q,eq⟩
    change (incidence G spare).opposite p.val=q.val at eq
    have out : p.val.val.2=q.val.val.1 := congrArg (fun t : Port G => t.val.1) eq
    have pi : p.val.val.1=i.val := p.property
    have qj : q.val.val.1=j.val := q.property
    rw [←pi,←qj,←out]
    exact p.val.property
  · intro edge
    let p : Port G := ⟨(i.val,j.val),edge⟩
    let q : Port G := ⟨(j.val,i.val),edge.symm⟩
    exact ⟨⟨p,rfl⟩,⟨q,rfl⟩,rfl⟩

/-- A graph isomorphism from the U crossing graph into a supplied actual
Mathlib graph gives the corresponding bound by its number of components. -/
private theorem capacity {W : Type} [Finite W] (H : SimpleGraph W)
    (vs : Enumeration V) (ps : Enumeration (Port G)) (qs : Enumeration (Dummy spare))
    (f : V → Nat) (mapVertex : U (incidence G spare) live → W) (inj : Function.Injective mapVertex)
    (onto : Function.Surjective mapVertex)
    (edge : ∀ i j, BEdge (incidence G spare) live i j ↔ H.Adj (mapVertex i) (mapVertex j)) :
    qOdd (incidence G spare) live vs ps qs f ≤ Nat.card H.ConnectedComponent := by
  classical
  let g := incidence G spare
  let K := BC g live
  let labels := canonicalLabels (BEdge g live) (baseSymm g live) (uEnum g live vs)
  letI : Fintype K := Fintype.ofList labels.elems labels.covers
  have walk (i j : U g live) : RestoreComponent.Walk (BEdge g live) i j ↔ H.Reachable (mapVertex i) (mapVertex j) :=
    (mappedWalk mapVertex (fun _ _ h => inj h) onto edge i j).trans (GraphTutte.walk_iff H _ _)
  let image : K → H.ConnectedComponent :=
    Quotient.lift (fun i => H.connectedComponentMk (mapVertex i))
      (fun _ _ w => SimpleGraph.ConnectedComponent.sound ((walk _ _).mp w))
  have unique : Function.Injective image := by
    intro x y
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        intro e
        have h : H.connectedComponentMk (mapVertex a)=H.connectedComponentMk (mapVertex b) := e
        exact Quotient.sound (s:=pathSetoid (BEdge g live) (baseSymm g live))
          ((walk a b).mpr (SimpleGraph.ConnectedComponent.exact h))
  have size : labels.elems.length=Nat.card K :=
    (GraphIncidence.enumeration_card labels).trans Nat.card_eq_fintype_card.symm
  calc
    _ ≤ labels.elems.length := OddCutBounds.qBound g live vs ps qs f
    _ = Nat.card K := size
    _ ≤ _ := Nat.card_le_card_of_injective image unique

/-- For any Finsets realizing the S and T classes, q is bounded by the
number of components of the actual graph induced outside their union. -/
theorem q_bound [Fintype V] [DecidableEq V] (vs : Enumeration V)
    (ps : Enumeration (Port G)) (qs : Enumeration (Dummy spare)) (f : V → Nat) (S T : Finset V)
    (hS : ∀ v, v∈S ↔ kind (incidence G spare) live v=.s)
    (hT : ∀ v, v∈T ↔ kind (incidence G spare) live v=.t) :
    qOdd (incidence G spare) live vs ps qs f ≤
      Nat.card (G.induce (↑((S ∪ T)ᶜ : Finset V) : Set V)).ConnectedComponent := by
  classical
  let g := incidence G spare
  let K : Set V := ↑((S ∪ T)ᶜ : Finset V)
  have keep (v : V) : v∈K ↔ kind g live v=.u := by
    change v∈((S ∪ T)ᶜ : Finset V) ↔ _
    simp only [Finset.mem_compl,Finset.mem_union,hS,hT]
    change ¬(kind g live v=.s ∨ kind g live v=.t) ↔ kind g live v=.u
    cases kind g live v <;> decide
  let move (i : U g live) : K := ⟨i.val,(keep i.val).mpr i.property⟩
  apply capacity G spare live (G.induce K) vs ps qs f move
  · intro x y eq
    exact Subtype.ext (congrArg (fun a : K => a.val) eq)
  · intro y
    exact ⟨⟨y.val,(keep y.val).mp y.property⟩,rfl⟩
  · intro i j
    exact base_adj G spare live i j

/-- Convert sums over an arbitrary verified vertex enumeration to the
ordinary finite-type Mathlib sum. -/
theorem enum_sum {A : Type} [Fintype A] (xs : Enumeration A) (f : A → Nat) :
    sumOn xs.elems f=∑ a, f a := by
  classical
  let known : Enumeration A :=
    ⟨(Finset.univ : Finset A).toList, Finset.nodup_toList _, fun a => by simp⟩
  rw [enumerationSum xs known f]
  have fold (as : List A) : sumOn as f=(as.map f).sum := by
    induction as with
    | nil => rfl
    | cons a as ih => simp [sumOn,ih]
  change sumOn (Finset.univ : Finset A).toList f=_
  rw [fold,← List.sum_toFinset f (Finset.nodup_toList _),Finset.toList_toFinset]

/-- At an empty cut there are no T pendants. At most one connected
component and even total demand force the odd-component count to vanish.
The statement covers the empty vertex type. -/
theorem q_empty [Fintype V] (vs : Enumeration V) (ps : Enumeration (Port G))
    (qs : Enumeration (Dummy spare)) (f : V → Nat)
    (all : ∀ v, kind (incidence G spare) live v=.u)
    (few : Nat.card G.ConnectedComponent ≤ 1) (even : (∑ v, f v)%2=0) :
    qOdd (incidence G spare) live vs ps qs f=0 := by
  classical
  let g := incidence G spare
  have cap := capacity G spare live G vs ps qs f (fun i => i.val)
    (fun _ _ eq => Subtype.ext eq) (fun v => ⟨⟨v,all v⟩,rfl⟩) (base_adj G spare live)
  have par := OddCutBounds.emptyParity g live vs ps qs f all
  rw [enum_sum,even] at par
  change qOdd g live vs ps qs f ≤ Nat.card G.ConnectedComponent at cap
  change qOdd g live vs ps qs f = 0
  omega

end Ramsey552.GraphOddCuts

/- Transfer the half-edge deficiency calculation to the original graph's degree sums. -/
namespace Ramsey552.GraphOriginalCuts
open SimpleGraph Finset Ramsey552.FiniteRestore Ramsey552.GraphIncidence
open Ramsey552.GadgetCardinality Ramsey552.NormalizeCuts Ramsey552.RestoreCases Ramsey552.FactorCuts

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def crossingEquiv (S T : Finset V) :
    {p : Port G // p.val.1 ∈ T ∧ p.val.2 ∈ S} ≃
      (v : T) × ↑(G.neighborFinset v.val ∩ S) where
  toFun p := ⟨⟨p.val.val.1,p.property.1⟩,⟨p.val.val.2,
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr p.val.property,p.property.2⟩⟩⟩
  invFun p := ⟨⟨(p.1.val,p.2.val),(G.mem_neighborFinset _ _).mp
    (Finset.mem_inter.mp p.2.property).1⟩,p.1.property,(Finset.mem_inter.mp p.2.property).2⟩
  left_inv := by rintro ⟨⟨⟨x,y⟩,hxy⟩,xt,ys⟩; rfl
  right_inv := by rintro ⟨⟨v,ht⟩,⟨w,hw⟩⟩; rfl

/-- Count the T-to-S ports by the intersections of actual neighborhoods with S. -/
theorem crossing_count (ps : Enumeration (Port G)) (S T : Finset V) :
    num ps.elems (fun p => p.val.1 ∈ T ∧ p.val.2 ∈ S) =
      ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
  classical
  rw [GraphIncidence.count_subtype, Nat.card_congr (crossingEquiv G S T),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [Finset.univ_eq_attach, Finset.sum_attach T (fun v => (G.neighborFinset v ∩ S).card)]

private theorem total_ports (ps : Enumeration (Port G)) (T : Finset V) :
    num ps.elems (fun p => p.val.1 ∈ T) = ∑ v ∈ T, G.degree v := by
  classical
  calc
    _ = num ps.elems (fun p => p.val.1 ∈ T ∧ p.val.2 ∈ (Finset.univ : Finset V)) :=
      numCongr _ _ _ (fun p => by simp)
    _ = _ := by simpa using crossing_count G ps (Finset.univ : Finset V) T

private theorem weighted_finset (vs : Enumeration V) (p : V → Prop) (f : V → Nat)
    (S : Finset V) (hS : ∀ v, v ∈ S ↔ p v) :
    weighted vs.elems p f = ∑ v ∈ S, f v := by
  classical
  change Ramsey552.CountInvariance.sumOn vs.elems (fun v => if p v then f v else 0) = _
  rw [GraphOddCuts.enum_sum, ← Finset.sum_filter]
  have eq : (Finset.univ.filter p) = S := by ext v; simpa using (hS v).symm
  rw [eq]

/-- Two distinct components cannot survive an empty deletion. -/
theorem few_components (free : ¬ (cycleGraph 4).IsContained G) (d : Nat)
    (lower : ∀ v, d ≤ G.degree v) (scale : 15*Fintype.card V+240*d<16*(d*d)) :
    Nat.card G.ConnectedComponent ≤ 1 := by
  classical
  have iso := Nat.card_congr (SimpleGraph.induceUnivIso G).connectedComponentEquiv
  by_contra! h
  have all_vertices : (↑((∅ : Finset V)ᶜ : Finset V) : Set V) = Set.univ := by
    ext v
    simp
  have two : 2 ≤ Nat.card (G.induce (↑((∅ : Finset V)ᶜ : Finset V) : Set V)).ConnectedComponent := by
    rw [all_vertices]
    omega
  have bad := GraphToughness.component_bound G free d lower ∅ scale two
  simp only [Finset.card_empty] at bad
  omega

/-- The handshake identity and an even k force even total deletion demand. -/
theorem even_demands (k : Nat) (hk : k%2=0) (lower : ∀ v, k ≤ G.degree v) :
    (∑ v, (G.degree v-k)) % 2 = 0 := by
  classical
  have add : (∑ v, (G.degree v-k)) + ∑ _v : V, k = ∑ v, G.degree v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (lower v))
  have even : (∑ _v : V, k)%2=0 := by simp [Nat.mul_mod,hk]
  rw [G.sum_degrees_eq_twice_card_edges] at add
  omega

/-- For arbitrary starting token deletions, all the standard f-factor cuts hold. -/
theorem cuts (spare f : V → Nat) (vs : Enumeration V) (ps : Enumeration (Port G))
    (qs : Enumeration (Dummy spare)) (live : Tok (Port G) (Dummy spare) → Prop)
    (free : ¬ (cycleGraph 4).IsContained G) (d c b : Nat) (lower : ∀ v, d ≤ G.degree v)
    (near : Fintype.card V ≤ (d+c)^2) (scale : 45*c+240 < d)
    (mix : (4*b+2)+(3*(2*b+1)+1)*(c+(4*b+2)) ≤ d)
    (margin : b+1 ≤ d) (fl : ∀ v, 1 ≤ f v) (fu : ∀ v, f v ≤ b) (even : (∑ v,f v)%2=0) :
    let g := incidence G spare
    qOdd g live vs ps qs f +
      num ps.elems (fun p => kind g live (g.atPort p)=.t ∧ kind g live (g.atPort (g.opposite p))=.s) +
      weighted vs.elems (fun v => kind g live v=.t) f ≤
      weighted vs.elems (fun v => kind g live v=.s) f + num ps.elems (fun p => kind g live (g.atPort p)=.t) := by
  classical
  let g := incidence G spare
  let S := Finset.univ.filter (fun v => kind g live v=.s)
  let T := Finset.univ.filter (fun v => kind g live v=.t)
  have hS (v : V) : v∈S ↔ kind g live v=.s := by simp [S]
  have hT (v : V) : v∈T ↔ kind g live v=.t := by simp [T]
  have st : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro v a b
    have eq := ((hS v).mp a).symm.trans ((hT v).mp b)
    cases eq
  let q := qOdd g live vs ps qs f
  have odd := GraphOddCuts.q_bound G spare live vs ps qs f S T hS hT
  let x := ∑ v ∈ T,(G.neighborFinset v ∩ S).card
  let r := ∑ v ∈ T,(G.neighborFinset v \ S).card
  have edges : num ps.elems (fun p => kind g live (g.atPort p)=.t ∧ kind g live (g.atPort (g.opposite p))=.s) = x :=
    (numCongr ps.elems _ _ (fun (p : Port G) => and_congr (hT p.val.1).symm (hS p.val.2).symm)).trans (crossing_count G ps S T)
  have degree : num ps.elems (fun p => kind g live (g.atPort p)=.t) = ∑ v ∈ T, G.degree v :=
    (numCongr ps.elems _ _ (fun (p : Port G) => (hT p.val.1).symm)).trans (total_ports G ps T)
  have split : r+x = ∑ v ∈ T, G.degree v := by
    dsimp [r,x]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => (Finset.card_sdiff_add_card_inter _ _).trans (G.card_neighborFinset_eq_degree v))
  have small (es : S=∅) (et : T=∅) : q=0 := by
    have all (v : V) : kind g live v=.u := by
      have ns : kind g live v ≠ .s := fun h => by have := (hS v).mpr h; simp [es] at this
      have nt : kind g live v ≠ .t := fun h => by have := (hT v).mpr h; simp [et] at this
      cases h : kind g live v <;> simp_all
    exact GraphOddCuts.q_empty G spare live vs ps qs f all (few_components G free d lower
      (Erdos552.ExpansionThreshold.threshold scale near)) even
  have ineq : (q:Int) ≤ (∑ v∈S,(f v:Int)) + (∑ v∈T,(((G.neighborFinset v) \ S).card:Int)) - ∑ v∈T,(f v:Int) := by
    by_cases big : 2 ≤ S.card+T.card
    · exact GraphFactorCut.large_cut G free S T st d c b lower near scale mix big f fl fu q odd
    · exact GraphFactorLocal.small_cut G free S T st d b lower (Erdos552.ExpansionThreshold.threshold scale near)
        margin (by omega) f fl fu q small odd
  change q + _ + _ ≤ _ + _
  rw [edges,degree,weighted_finset vs _ f S hS,weighted_finset vs _ f T hT,← split]
  have cast : (q:Int) ≤ ↑(∑ v∈S,f v)+(r:Int)-↑(∑ v∈T,f v) := by simpa [r] using ineq
  omega

end Ramsey552.GraphOriginalCuts

/- Spanning even-regular factors in quadrilateral-free graphs near the square-root degree bound. -/
namespace Ramsey552.GraphRegular
open SimpleGraph Ramsey552.GraphIncidence Ramsey552.GadgetCardinality

/-- For each fixed loss c, every sufficiently large quadrilateral-free graph
with degree at least floor(sqrt n)−c contains a spanning factor of the largest
even degree at most floor(sqrt n)−c−1. -/
theorem scheduled (c : Nat) : ∃ B : Nat, ∀ n ≥ B,
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ¬ (cycleGraph 4).IsContained G →
    (∀ v, n.sqrt ≤ G.degree v+c) →
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ ∀ [DecidableRel H.Adj] (v : Fin n),
        H.degree v=2*((n.sqrt-c-1)/2) := by
  classical
  obtain ⟨B,hB⟩ := Erdos552.FactorCut.scheduledDemands c
  refine ⟨B,?_⟩
  intro n hn G _ free low
  let d := n.sqrt-c
  let k := 2*((n.sqrt-c-1)/2)
  let C := c+1
  let b := 2*C+4
  let spare : Fin n → Nat := fun _ => k
  let f : Fin n → Nat := fun v => G.degree v-k
  let g := incidence G spare
  let vs := GraphTutte.enumeration (Fin n)
  let ps := GraphTutte.enumeration (Port G)
  let qs := GraphTutte.enumeration (Dummy spare)
  obtain ⟨kpos,even,near,scale,mix,dem⟩ := hB n hn
  have lower (v : Fin n) : d ≤ G.degree v := by have := low v; dsimp [d]; omega
  have demand (v : Fin n) : 1 ≤ f v ∧ f v ≤ b := by
    apply dem (G.degree v) (lower v)
    simpa using GraphDegree.local_degree_bound G free d lower v
  have kl (v : Fin n) : k ≤ G.degree v := by
    have h := (demand v).1
    change 1 ≤ G.degree v-k at h
    omega
  have law (v : Fin n) : spare v+f v=G.degree v := Nat.add_sub_of_le (kl v)
  have popLaw (v : Fin n) :
      FiniteRestore.pop g.atDummy v qs.elems+f v=FiniteRestore.pop g.atPort v ps.elems := by
    rw [GraphIncidence.dummy_population G spare,GraphIncidence.port_population G spare]
    exact law v
  have margin : b+1 ≤ d := by
    have hx : 4*b+2 ≤ d := (Nat.le_add_right _ _).trans mix
    omega
  have evenSum : (∑ v,f v)%2=0 := GraphOriginalCuts.even_demands G k even kl
  have cuts := FactorCuts.tutteConditions g vs ps qs f popLaw (fun live =>
    GraphOriginalCuts.cuts G spare f vs ps qs live free d C b lower (by simpa using near)
      scale mix margin (fun v => (demand v).1) (fun v => (demand v).2) evenSum)
  obtain ⟨mate⟩ := GraphGadgetMate.mate_of_bounds g (tokens ps qs) cuts
  obtain ⟨F,sub,deg⟩ := GraphIncidence.prescribedSubgraph G spare vs ps qs f law mate
  exact GraphFactorLocal.complement_factor G F sub k kl (fun v => deg v)

end Ramsey552.GraphRegular

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1.H1 := Ramsey552.GraphRegular.scheduled
