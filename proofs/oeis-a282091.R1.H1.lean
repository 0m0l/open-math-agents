import OMAReductions.R_oeis_a282091_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/292104 (proofs/oeis-a282091.lean, @s-d-h)

/-!
# The parity-constrained count in OEIS A282091

The parity restriction in the first assertion can conflict with the order
restriction. We work with several representations of a ternary norm to
resolve this conflict. All the finite computations below are checked by
kernel reduction.

## From three squares to four

For a cube t and a triple v=(x,y,z) of squared length m=3n−t², put
  3p=t+y−x, 3q=t+x−z, 3r=t+z−y, 3w=x+y+z.
When y ≡ x−t and z ≡ x+t modulo 3, these are integers. Then
p+q+r=t and p²+q²+r²+w²=n. Choosing x as the entry of unique parity
makes p and q agree in parity. If both are nonpositive, or both are
nonnegative with the larger at least t, sorting their absolute values
gives the required first two roots. The sign of the cube may reverse.

For n ≡ 2 modulo 4 or n ≡ 5 modulo 8 choose t among 1, 8, 125, 343
so that m ≡ ±1 modulo 5 and m ≡ 1 or 2 modulo 4. Legendre and an
elementary quaternion lifting argument give a primitive triple for m.
The main point is to move it to the required region.

## The two families of moves

The vertical move flips the coordinate divisible by 3 and then reflects
in the plane perpendicular to (1,1,1). Horizontally use the six matrices
rot i divided by 5. Exactly two have integral images. The moves preserve
the alignment, and a vertical move transports each horizontal edge to
another horizontal edge by a permutation of its labels.

In the absence of a usable triple there are three possible colors given
by p<0<q, q<0<p, or 0≤p,q<t. Follow k vertical moves, recording the two
horizontal labels in each column, the colors of that point and its two
neighbors, and the index of each flip. Adjacent columns include all
information needed to determine which horizontal label continues which.
These are the words of order k in Board.word.

## The finite certificate

At order zero enumerate the choices of two distinct labels and three
colors. At later orders join words whose overlapping parts agree. The
tables are sorted by the data needed for this join. The two endpoints
of each search interval are checked in scan_spec.

Geometric exclusions are positive linear combinations of at most four
of the color inequalities pulled back to the first column. The coefficients
are signed minors. Six such exclusions can instead show |x|,|y|,|z|≤6t,
which contradicts m>108t². For other exclusions use integer ratings on
the two vertical overlaps and the two horizontal projections. A missing
continuation at a smaller rating rules out a word by induction, since
all four continuations must exist. Board.spread and Board.extend prove
this step. The indexing functions in Rating need no injectivity property.

The successive tables have 118, 268, 480, 842, 1116, 764 and 210 entries.
At order six every allowed overlap preserves an assignment of small
nonzero integer reference vectors, transformed by the same vertical move.
For an actual triple the cross product with its reference vector must
then vanish. Indeed any integral vector field transported in this way and
orthogonal to the triples is everywhere divisible by 3. Dividing and
descending on the squared length proves it is zero. Primitivity now
bounds m by 3014, a contradiction.

## Completing the proof

When n ≡ 3 modulo 4 and 3n−1 is a three-square exception, t=125
works for large n by a direct estimate after a free sign choice. Small
ranges use bit sets of attainable values. Their interpretation is proved
before checking coverage. The remaining classes use descent by 64.
-/

/-! ## Integer matrices, linear inequalities and their certificates -/

namespace CubeWalk

structure V where
  x : Int
  y : Int
  z : Int

def dot (a b : V) := a.x*b.x + a.y*b.y + a.z*b.z
def norm (a : V) := dot a a
def mul (k : Int) (a : V) : V := ⟨k*a.x,k*a.y,k*a.z⟩
def cr (a b : V) : V := ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def det (a b c : V) := dot a (cr b c)

def flip (j : Nat) (a : V) : V :=
  match j with
  | 0 => ⟨-a.x,a.y,a.z⟩
  | 1 => ⟨a.x,-a.y,a.z⟩
  | _ => ⟨a.x,a.y,-a.z⟩
def refl3 (a : V) : V :=
  ⟨a.x-2*a.y-2*a.z,a.y-2*a.x-2*a.z,a.z-2*a.x-2*a.y⟩
def tr (j : Nat) (a : V) := refl3 (flip j a)

def rev (i : Nat) := if i % 2 = 0 then i+1 else i-1
def rot (i : Nat) (a : V) : V :=
  match i with
  | 0 => ⟨3*a.x-4*a.y,5*a.z,-4*a.x-3*a.y⟩
  | 1 => ⟨3*a.x-4*a.z,-4*a.x-3*a.z,5*a.y⟩
  | 2 => ⟨-3*a.x-4*a.z,-4*a.x+3*a.z,5*a.y⟩
  | 3 => ⟨-3*a.x-4*a.y,5*a.z,-4*a.x+3*a.y⟩
  | 4 => ⟨5*a.x,-4*a.y-3*a.z,3*a.y-4*a.z⟩
  | _ => ⟨5*a.x,-4*a.y+3*a.z,-3*a.y-4*a.z⟩
def turn (i j : Nat) : Nat :=
  match i with
  | 0 => if j = 2 then 1 else 4
  | 1 => if j = 1 then 0 else 5
  | 2 => if j = 1 then 5 else 0
  | 3 => if j = 2 then 4 else 1
  | 4 => if j = 0 then 3 else 2
  | _ => if j = 0 then 2 else 3
def side (i j : Nat) : Nat :=
  match i with
  | 0 | 3 => (j+2)%3
  | 1 | 2 => (j+1)%3
  | _ => j

def za (w : Nat) := w%1024%6
def zb (w : Nat) := w%1024/6%6
def zc (w : Nat) := w%1024/36%3
def zd (w : Nat) := w%1024/108%3
def ze (w : Nat) := w%1024/324%3
def zj (w : Nat) := w/1024%4
def tailW (w : Nat) := w/4096

/- A line stands for a·v + d t ≥ s. Its pullbacks retain the weaker
lower bound s, since s is 0 or 1 and each denominator is positive. -/
structure Line where
  a : V
  d : Int
  s : Int

def basic (c l : Nat) : Line :=
  match c with
  | 0 => if l = 0 then ⟨⟨1,-1,0⟩,-1,1⟩ else ⟨⟨1,0,-1⟩,1,1⟩
  | 1 => if l = 0 then ⟨⟨-1,1,0⟩,1,1⟩ else ⟨⟨-1,0,1⟩,-1,1⟩
  | _ =>
    match l with
    | 0 => ⟨⟨-1,1,0⟩,1,0⟩
    | 1 => ⟨⟨1,0,-1⟩,1,0⟩
    | 2 => ⟨⟨1,-1,0⟩,2,1⟩
    | _ => ⟨⟨-1,0,1⟩,2,1⟩

def pull5 (i : Nat) (l : Line) : Line := ⟨rot (rev i) l.a, 5*l.d, l.s⟩
def pull3 (j : Nat) (l : Line) : Line := ⟨flip j (refl3 l.a), 3*l.d, l.s⟩
def here (w l : Nat) : Line :=
  match l / 4 with
  | 0 => basic (zc w) (l%4)
  | 1 => pull5 (za w) (basic (zd w) (l%4))
  | _ => pull5 (zb w) (basic (ze w) (l%4))
def along (l : Nat) : Nat → Nat → Line
  | 0, w => here w l
  | k+1, w => pull3 (zj w) (along l k (tailW w))
def getL (k w i : Nat) := along (i%12) (min (i/12) k) w

def impossible (a b c e : Line) : Bool :=
  let i := -(det e.a b.a c.a)
  let j := -(det a.a e.a c.a)
  let l := -(det a.a b.a e.a)
  let h := det a.a b.a c.a
  decide (0 ≤ i) && decide (0 ≤ j) && decide (0 ≤ l) && decide (0 ≤ h) &&
    decide (i*a.d+j*b.d+l*c.d+h*e.d < i*a.s+j*b.s+l*c.s+h*e.s) &&
    decide (i*a.d+j*b.d+l*c.d+h*e.d ≤ 0)

def bits (width i data : Nat) := (data >>> (i*width)) % (2^width)
def run (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec true (fun i b => b && f i) n
def radius (l : Nat) : Line :=
  let x : Int := if l % 2 = 0 then -1 else 1
  match l/2 with
  | 0 => ⟨⟨x,0,0⟩,-6,1⟩
  | 1 => ⟨⟨0,x,0⟩,-6,1⟩
  | _ => ⟨⟨0,0,x⟩,-6,1⟩
def geo (k w z : Nat) : Bool :=
  let grab := fun i => getL k w (bits 7 i z)
  if z < 2^28 then impossible (grab 0) (grab 1) (grab 2) (grab 3)
  else run 6 (fun i => impossible (grab (3*i)) (grab (3*i+1)) (grab (3*i+2)) (radius i))

end CubeWalk

/-! ## Encoding words and checking continuations -/

namespace CubeWalk

/- A word of order k records k+1 columns with the k vertical steps
between them. The column is the two labels and three colors. -/
def lim (k : Nat) := 1024*4096^k
def wpre (k w : Nat) := w % lim k
def pstep (w j : Nat) :=
  let a := turn (za w) j
  let b := turn (zb w) j
  min a b + 6*max a b

def hpair : Nat → Nat → Nat → Nat × Nat
  | 0,w,i =>
    let c := zc w
    let f := if i = za w then zd w else ze w
    (i+6*(c+3*f), rev i+6*(f+3*c))
  | k+1,w,i =>
    let c := zc w
    let f := if i = za w then zd w else ze w
    let j := zj w
    let s := hpair k (tailW w) (turn i j)
    (i+6*(c+3*f)+54*(j+3*s.1), rev i+6*(f+3*c)+54*(side i j+3*s.2))

structure Table where
  n : Nat
  width : Nat
  data : Nat

def Table.get (s : Table) (i : Nat) := bits s.width i s.data

/- Arbitrary integer labels on projections of words. No assumption
about injectivity of the indexing or validity of any stored label. -/
structure Rating where
  p : Nat
  q : Nat
  shifts : Nat
  values : Nat

def Rating.get (r : Rating) (j x : Nat) : Nat :=
  let y := 3*x+j
  bits 5 ((y + bits 16 (y%r.p) r.shifts)%r.q) r.values

def marks (r : Rating) (k w : Nat) : Nat × Nat :=
  let p := wpre k w
  let s := tailW w
  let a := hpair (k+1) w (za w)
  let b := hpair (k+1) w (zb w)
  (min (min (r.get 0 p) (r.get 1 s)) (min (r.get 2 a.1) (r.get 2 b.1)),
   min (min (r.get 1 p) (r.get 0 s)) (min (r.get 2 a.2) (r.get 2 b.2)))

structure Batch where
  rating : Rating
  ranges : Nat
  entries : Nat
  brief : Nat
  full : Nat

def Batch.ticket (d : Batch) (i : Nat) := bits 14 i d.entries
def Batch.evidence (d : Batch) (m : Nat) :=
  if m < 8192 then bits 28 (m-2049) d.brief else bits 126 (m-8192) d.full

def lists (s : Table) (w i : Nat) : Bool :=
  decide (i < s.n) && decide (s.get i = w)
def baseCheck (s : Table) (d : Batch) (w : Nat) : Bool :=
  if za w < zb w then
    let m := d.ticket w
    if m > 2048 then geo 0 w (d.evidence m) else lists s w m
  else true

def entry (s : Table) (d : Batch) (k i w : Nat) : Bool :=
  let m := d.ticket i
  if m > 2048 then geo (k+1) w (d.evidence m)
  else
    let r := marks d.rating k w
    if m = 2048 then decide (r.2 < r.1) && decide (r.2 < 31)
    else decide (31 ≤ r.1) && lists s w m

def key (k w : Nat) : Nat := if k = 0 then w % 36 else wpre (k-1) w
def want (k w j : Nat) : Nat := if k = 0 then pstep w j else tailW w
def glue (k p j q : Nat) :=
  (if k = 0 then p+1024*j else p%4096) + 4096*q
def sortedAt (s : Table) (k i : Nat) : Bool :=
  decide (key k (s.get i) ≤ key k (s.get (i+1)))
def per (k : Nat) := if k = 0 then 3 else 1

/- For a fixed left word the interval must include all compatible right
words in the sorted table, as checked at its two boundaries. -/
def interval (s : Table) (k bounds i : Nat) (test : Nat → Nat → Nat → Nat → Bool) : Bool :=
  let v := bits 36 i bounds
  let l := v % 4096
  let n := v / 4096 % 256
  let start := v / 1048576
  let a := i / per k
  let j := i % per k
  let p := s.get a
  let u := want k p j
  decide (l ≤ s.n) && (decide (l = 0) || decide (key k (s.get (l-1)) < u)) &&
  (decide (s.n ≤ l+n) || decide (u < key k (s.get (l+n)))) &&
  run n (fun b => test a (l+b) (start+b) (glue k p j (s.get (l+b))))

def scan (s : Table) (k bounds : Nat) (test : Nat → Nat → Nat → Nat → Bool) (i : Nat) :=
  (if i+1 < s.n then sortedAt s k i else true) && interval s k bounds i test
def stage (s t : Table) (d : Batch) (k i : Nat) : Bool :=
  scan s k d.ranges (fun _ _ idx w => entry t d k idx w) i

def axis (data i : Nat) : V :=
  let w := bits 21 i data
  ⟨((w%128:Nat):Int)-64, ((w/128%128:Nat):Int)-64, ((w/16384%128:Nat):Int)-64⟩
def vsame (a b : V) : Bool :=
  decide (a.x=b.x) && decide (a.y=b.y) && decide (a.z=b.z)
def finish (s : Table) (bounds data i : Nat) : Bool :=
  let v := axis data i
  decide (0 < norm v) && decide (norm v ≤ 3014) &&
    scan s 6 bounds (fun a b _ _ =>
      vsame (tr (zj (s.get a)) (axis data a)) (mul 3 (axis data b))) i

end CubeWalk

/-! ## Soundness of the linear certificates -/

namespace CubeWalk

theorem run_spec {n : ℕ} {f : ℕ → Bool} (h : run n f = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (run n f && f n) = true at h
    simp only [Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | e
    · exact ih h.1 l
    · exact e.symm ▸ h.2

def Line.Holds (v : V) (t : ℤ) (a : Line) : Prop := a.s ≤ dot a.a v + a.d*t ∧ 0 ≤ a.s

theorem cofactor (a b c e v : V) :
    -(det e b c)*dot a v + -(det a e c)*dot b v + -(det a b e)*dot c v +
      det a b c*dot e v = 0 := by
  simp only [det, cr, dot]
  ring

theorem impossible_spec {v : V} {t : ℤ} (ht : 1 ≤ t)
    {a b c e : Line} (ha : Line.Holds v t a) (hb : Line.Holds v t b)
    (hc : Line.Holds v t c) (he : Line.Holds v t e)
    (h : impossible a b c e = true) : False := by
  simp only [impossible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨i,j⟩,l⟩,u⟩,hs⟩,hd⟩ := h
  have h0 := cofactor a.a b.a c.a e.a v
  have h1 := mul_le_mul_of_nonneg_left ha.1 i
  have h2 := mul_le_mul_of_nonneg_left hb.1 j
  have h3 := mul_le_mul_of_nonneg_left hc.1 l
  have h4 := mul_le_mul_of_nonneg_left he.1 u
  have h5 := mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr ht)
  linarith only [h0,h1,h2,h3,h4,h5,hs]

theorem pull3_spec {u v : V} {t : ℤ} {j : ℕ} {a : Line}
    (e : tr j v = mul 3 u) (h : Line.Holds u t a) :
    Line.Holds v t (pull3 j a) := by
  have hm : dot (flip j (refl3 a.a)) v = dot a.a (tr j v) := by
    unfold tr
    cases j with
    | zero => simp only [flip, refl3, dot]; ring
    | succ j => cases j <;> simp only [flip, refl3, dot] <;> ring
  refine ⟨?_, h.2⟩
  change a.s ≤ dot (flip j (refl3 a.a)) v + 3*a.d*t
  rw [hm,e]
  have h0 := h.1
  simp only [dot,mul] at h0 ⊢
  linarith only [h0,h.2]

theorem pull5_spec {u v : V} {t : ℤ} {i : ℕ} {a : Line} (hi : i < 6)
    (e : rot i v = mul 5 u) (h : Line.Holds u t a) :
    Line.Holds v t (pull5 i a) := by
  have hm : dot (rot (rev i) a.a) v = dot a.a (rot i v) := by
    interval_cases i <;> norm_num [rev, rot, dot] <;> ring
  refine ⟨?_,h.2⟩
  change a.s ≤ dot (rot (rev i) a.a) v + 5*a.d*t
  rw [hm,e]
  have h0 := h.1
  simp only [dot,mul] at h0 ⊢
  linarith only [h0,h.2]

theorem large {v : V} {t : ℤ} (h : 108*t*t < norm v) :
    ∃ l : ℕ, l < 6 ∧ Line.Holds v t (radius l) := by
  by_contra! hn
  have f (x : ℤ) (hx : -6*t ≤ x) (hy : x ≤ 6*t) : x*x ≤ 36*t*t := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have h0 := hn 0 (by decide)
  have h1 := hn 1 (by decide)
  have h2 := hn 2 (by decide)
  have h3 := hn 3 (by decide)
  have h4 := hn 4 (by decide)
  have h5 := hn 5 (by decide)
  norm_num [Line.Holds, radius, dot] at h0 h1 h2 h3 h4 h5
  unfold norm dot at h
  linarith only [h, f v.x (by omega) (by omega), f v.y (by omega) (by omega),
    f v.z (by omega) (by omega)]

theorem geo_spec {k w z : ℕ} {v : V} {t : ℤ} (ht : 1 ≤ t) (big : 108*t*t < norm v)
    (h : ∀ i, Line.Holds v t (getL k w i)) (g : geo k w z = true) : False := by
  unfold geo at g
  split at g
  · exact impossible_spec ht (h _) (h _) (h _) (h _) g
  · obtain ⟨l,hl,he⟩ := large big
    exact impossible_spec ht (h _) (h _) (h _) he (run_spec g l hl)

end CubeWalk

/-! ## Completeness of the search intervals -/

namespace CubeWalk

theorem scan_spec {s : Table} {k b : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool}
    (h : run (s.n * per k) (scan s k b f) = true)
    {a q j : ℕ} (ha : a < s.n) (hq : q < s.n) (hj : j < per k)
    (hk : key k (s.get q) = want k (s.get a) j) :
    ∃ e, f a q e (glue k (s.get a) j (s.get q)) = true := by
  have hper : 0 < per k := by unfold per; split <;> decide
  have hv (i) (hi : i < s.n*per k) := run_spec h i hi
  have up (i) (hi : i+1 < s.n) : key k (s.get i) ≤ key k (s.get (i+1)) := by
    have hh := hv i (by have := Nat.le_mul_of_pos_right s.n hper; omega)
    simp only [scan, if_pos hi, Bool.and_eq_true, sortedAt, decide_eq_true_eq] at hh
    exact hh.1
  have increase {x y} (hx : x ≤ y) (hy : y < s.n) :
      key k (s.get x) ≤ key k (s.get y) := by
    induction y, hx using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact le_trans (ih (by omega)) (up i hy)
  let i := j + per k * a
  have hi : i < s.n * per k := by
    have h1 := Nat.mul_le_mul_right (per k) (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul,Nat.mul_comm a] at h1
    dsimp [i]; omega
  have hi1 : i / per k = a := by
    dsimp [i]
    rw [Nat.add_mul_div_left _ _ hper,Nat.div_eq_of_lt hj,zero_add]
  have hi2 : i % per k = j := by
    dsimp [i]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  let m := bits 36 i b
  let l := m % 4096
  let n := m / 4096 % 256
  have h0 := hv i hi
  simp only [scan, Bool.and_eq_true] at h0
  have hz := h0.2
  simp only [interval,hi1,hi2,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hz
  obtain ⟨⟨⟨hl0,hl⟩,hr⟩,hh⟩ := hz
  have low : l ≤ q := by
    by_contra! e
    rcases hl with hl | hl
    · change l = 0 at hl
      omega
    · change l ≤ s.n at hl0
      have ht := increase (show q ≤ l-1 by omega) (by omega)
      rw [hk] at ht
      exact (not_le_of_gt hl) ht
  have high : q < l+n := by
    by_contra! e
    rcases hr with hr | hr
    · exact (not_lt_of_ge (le_trans hr e)) hq
    · have ht := increase e hq
      rw [hk] at ht
      exact (not_le_of_gt hr) ht
  have hh' := run_spec hh (q-l) (show q-l < n by omega)
  change f a (l+(q-l)) (m/1048576 + (q-l)) (glue k (s.get a) j (s.get (l+(q-l)))) = true at hh'
  rw [Nat.add_sub_of_le low] at hh'
  exact ⟨_,hh'⟩

end CubeWalk

/-! ## The abstract system of moves -/

namespace CubeWalk

def IsSide (a b i : ℕ) := i = a ∨ i = b

/- The vertical move is onto. Horizontal moves come in inverse pairs
and commute with a vertical move after relabeling. These are the only
global properties that the finite certificates use. -/
structure Board (X : Type) where
  t : ℤ
  pos : 1 ≤ t
  v : X → V
  big : ∀ x, 108*t*t < norm (v x)
  T : X → X
  onto : Function.Surjective T
  j : X → ℕ
  jl : ∀ x, j x < 3
  step : ∀ x, tr (j x) (v x) = mul 3 (v (T x))
  a : X → ℕ
  b : X → ℕ
  ab : ∀ x, a x < b x
  bl : ∀ x, b x < 6
  H : X → ℕ → X
  far : ∀ x i, IsSide (a x) (b x) i → rot i (v x) = mul 5 (v (H x i))
  back : ∀ x i, IsSide (a x) (b x) i →
    IsSide (a (H x i)) (b (H x i)) (rev i) ∧ H (H x i) (rev i) = x
  next : ∀ x i, IsSide (a x) (b x) i →
    IsSide (a (T x)) (b (T x)) (turn i (j x)) ∧ H (T x) (turn i (j x)) = T (H x i) ∧
    j (H x i) = side i (j x)
  order : ∀ x, a (T x) = min (turn (a x) (j x)) (turn (b x) (j x)) ∧
    b (T x) = max (turn (a x) (j x)) (turn (b x) (j x))
  c : X → ℕ
  cl : ∀ x, c x < 3
  sound : ∀ x l, Line.Holds (v x) t (basic (c x) l)

namespace Board
variable {X : Type} (D : Board X)

def atom (x : X) :=
  D.a x + 6*D.b x + 36*D.c x + 108*D.c (D.H x (D.a x)) + 324*D.c (D.H x (D.b x))
def word : ℕ → X → ℕ
  | 0,x => D.atom x
  | k+1,x => D.atom x + 1024*D.j x + 4096*word k (D.T x)

theorem small (x : X) : D.atom x < 972 := by
  have := D.ab x
  have := D.bl x
  have := D.cl x
  have := D.cl (D.H x (D.a x))
  have := D.cl (D.H x (D.b x))
  unfold atom
  omega

theorem digits (k : ℕ) (x : X) : D.word k x % 1024 = D.atom x := by
  have := D.small x
  cases k <;> rw [word] <;> omega

theorem cols (k : ℕ) (x : X) :
    za (D.word k x) = D.a x ∧ zb (D.word k x) = D.b x ∧ zc (D.word k x) = D.c x ∧
    zd (D.word k x) = D.c (D.H x (D.a x)) ∧ ze (D.word k x) = D.c (D.H x (D.b x)) := by
  unfold za zb zc zd ze
  rw [D.digits]
  have := D.ab x
  have := D.bl x
  have := D.cl x
  have := D.cl (D.H x (D.a x))
  have := D.cl (D.H x (D.b x))
  unfold atom
  omega

theorem idx (k : ℕ) (x : X) : zj (D.word (k+1) x) = D.j x := by
  have := D.small x
  have := D.jl x
  unfold zj
  rw [word]
  omega

theorem tl (k : ℕ) (x : X) : tailW (D.word (k+1) x) = D.word k (D.T x) := by
  have := D.small x
  have := D.jl x
  unfold tailW
  rw [word]
  omega

theorem lt_lim (k : ℕ) (x : X) : D.word k x < lim k := by
  have ha := D.small x
  induction k generalizing x with
  | zero => simpa [word,lim] using (show D.atom x < 1024 by omega)
  | succ k ih =>
    have hj := D.jl x
    have hi := ih (D.T x) (D.small _)
    rw [word, show lim (k+1) = lim k * 4096 by unfold lim; rw [pow_succ,mul_assoc]]
    omega

theorem trunc (k : ℕ) (x : X) : wpre k (D.word (k+1) x) = D.word k x := by
  have he : ∃ q, D.word (k+1) x = D.word k x + lim k * q := by
    induction k generalizing x with
    | zero =>
      exact ⟨D.j x + 4*D.word 0 (D.T x), by simp only [word,lim,pow_zero]; ring⟩
    | succ k ih =>
      obtain ⟨q,hq⟩ := ih (D.T x)
      refine ⟨q,?_⟩
      rw [word, hq, show D.word (k+1) x = D.atom x + 1024*D.j x +4096*D.word k (D.T x) by rw [word]]
      unfold lim
      rw [pow_succ]; ring
  obtain ⟨q,hq⟩ := he
  unfold wpre
  rw [hq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (D.lt_lim k x)]

theorem ev (k : ℕ) (x : X) (i : ℕ) (hi : IsSide (D.a x) (D.b x) i) :
    (if i = za (D.word k x) then zd (D.word k x) else ze (D.word k x)) = D.c (D.H x i) := by
  obtain ⟨ha,_,_,hd,he⟩ := D.cols k x
  rw [ha,hd,he]
  rcases hi with rfl | rfl
  · simp
  · simp [ne_of_gt (D.ab x)]

theorem ct (k) (x) : zc (D.word k x) = D.c x := (D.cols k x).2.2.1

theorem reversePair (k : ℕ) (x : X) (i : ℕ) (hi : IsSide (D.a x) (D.b x) i) :
    hpair k (D.word k (D.H x i)) (rev i) = (hpair k (D.word k x) i).swap := by
  induction k generalizing x i with
  | zero =>
    obtain ⟨hb,hh⟩ := D.back x i hi
    have hr : rev (rev i) = i := by unfold rev; split_ifs <;> omega
    rw [hpair, hpair]
    simp only [D.ev _ _ _ hb, D.ev _ _ _ hi, D.ct, hh, hr, Prod.swap]
  | succ k ih =>
    obtain ⟨hb,hh⟩ := D.back x i hi
    obtain ⟨ht,he,hj⟩ := D.next x i hi
    obtain ⟨_,_,hj'⟩ := D.next (D.H x i) (rev i) hb
    rw [hh] at hj'
    have hr : rev (rev i) = i := by unfold rev; split_ifs <;> omega
    have hr' : turn (rev i) (D.j (D.H x i)) = rev (turn i (D.j x)) := by
      rw [hj]
      have hil : i < 6 := by have := D.ab x; have := D.bl x; rcases hi with h|h <;> omega
      have hjl := D.jl x
      interval_cases i <;> interval_cases D.j x <;> decide
    have h := ih (D.T x) (turn i (D.j x)) ht
    rw [he] at h
    rw [hpair, hpair]
    simp only [D.ev _ _ _ hb, D.ev _ _ _ hi, D.ct, hh,hr, D.idx,D.tl,hr',h,
      Prod.swap, ← hj', ← hj]

theorem here_spec (k : ℕ) (x : X) (l : ℕ) : Line.Holds (D.v x) D.t (here (D.word k x) l) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := D.cols k x
  unfold here
  rw [ha,hb,hc,hd,he]
  have := D.bl x
  split
  · exact D.sound _ _
  · exact pull5_spec (lt_trans (D.ab x) this) (D.far _ _ (Or.inl rfl)) (D.sound _ _)
  · exact pull5_spec this (D.far _ _ (Or.inr rfl)) (D.sound _ _)

theorem lines (k : ℕ) (x : X) (l d : ℕ) (hd : d ≤ k) :
    Line.Holds (D.v x) D.t (along l d (D.word k x)) := by
  induction d generalizing k x with
  | zero => rw [along]; exact D.here_spec _ _ _
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [along,D.idx,D.tl]
      exact pull3_spec (D.step x) (ih _ _ (by omega))

theorem exclude (k : ℕ) (x : X) (z : ℕ) (g : geo k (D.word k x) z = true) : False :=
  geo_spec D.pos (D.big x) (fun _ => D.lines k x _ _ (min_le_right _ _)) g

end Board
end CubeWalk

/-! ## Propagation of the word constraints -/

namespace CubeWalk
namespace Board

variable {X : Type} (D : Board X)

def Has (s : Table) (k : ℕ) := ∀ x, ∃ a, a < s.n ∧ s.get a = D.word k x

theorem base {s : Table} {d : Batch} (h : run 972 (baseCheck s d) = true) : D.Has s 0 := by
  intro x
  have hw := run_spec h (D.word 0 x) (by rw [word]; exact D.small x)
  have hl : za (D.word 0 x) < zb (D.word 0 x) := by
    rw [(D.cols 0 x).1,(D.cols 0 x).2.1]
    exact D.ab x
  simp only [baseCheck, if_pos hl] at hw
  split at hw
  · exact (D.exclude _ _ _ hw).elim
  · simp only [lists,Bool.and_eq_true,decide_eq_true_eq] at hw
    exact ⟨_,hw⟩

def slot (k : ℕ) (x : X) := if k=0 then D.j x else 0

theorem join_key (k : ℕ) (x : X) :
    key k (D.word k (D.T x)) = want k (D.word k x) (D.slot k x) := by
  cases k with
  | zero =>
    simp only [key,want,slot,if_true,pstep,(D.cols 0 x).1,(D.cols 0 x).2.1]
    have hb := D.ab (D.T x)
    have hc := D.bl (D.T x)
    rw [← (D.order x).1, ← (D.order x).2,word]
    unfold atom
    omega
  | succ k =>
    simp only [key,want,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,D.tl,D.trunc]

theorem join_code (k : ℕ) (x : X) :
    glue k (D.word k x) (D.slot k x) (D.word k (D.T x)) = D.word (k+1) x := by
  cases k with
  | zero => simp [glue,slot,word]
  | succ k =>
    have := D.jl x
    have := D.small x
    simp only [glue,Nat.succ_ne_zero,if_false,word]
    omega

theorem attach {s : Table} {k b : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool}
    (h : run (s.n*per k) (scan s k b f) = true) {x : X} {a q : ℕ}
    (ha : a < s.n) (ea : s.get a = D.word k x)
    (hq : q < s.n) (eq : s.get q = D.word k (D.T x)) :
    ∃ e, f a q e (D.word (k+1) x) = true := by
  have hj : D.slot k x < per k := by
    unfold slot per
    split
    · exact D.jl _
    · decide
  obtain ⟨e,he⟩ := scan_spec h ha hq hj (by rw [ea,eq,D.join_key])
  rw [ea,eq,D.join_code] at he
  exact ⟨e,he⟩

/- Compare each of the four requested labels with the label on
the other end of that edge. -/
theorem spread (k : ℕ) (r : Rating) (l : ℕ)
    (h : ∀ x, l ≤ (marks r k (D.word (k+1) x)).1) (x : X) :
    l ≤ (marks r k (D.word (k+1) x)).2 := by
  have sides (y : X) (i : ℕ) (hi : IsSide (D.a y) (D.b y) i) :
      l ≤ r.get 2 (hpair (k+1) (D.word (k+1) y) i).1 := by
    have hy := h y
    simp only [marks,le_min_iff,(D.cols _ y).1,(D.cols _ y).2.1] at hy
    rcases hi with rfl|rfl
    · exact hy.2.1
    · exact hy.2.2
  have other (i : ℕ) (hi : IsSide (D.a x) (D.b x) i) :
      l ≤ r.get 2 (hpair (k+1) (D.word (k+1) x) i).2 := by
    have hh := sides _ _ (D.back x i hi).1
    rw [D.reversePair _ _ _ hi] at hh
    exact hh
  obtain ⟨y,hy⟩ := D.onto x
  have hp := h y
  have hq := h (D.T x)
  simp only [marks,le_min_iff,D.tl,D.trunc,hy] at hp hq
  simp only [marks,le_min_iff,D.tl,D.trunc,(D.cols _ x).1,(D.cols _ x).2.1]
  exact ⟨⟨hp.1.2,hq.1.1⟩,other _ (Or.inl rfl),other _ (Or.inr rfl)⟩

theorem extend {s t : Table} {d : Batch} {k : ℕ} (old : D.Has s k)
    (h : run (s.n * per k) (stage s t d k) = true) : D.Has t (k+1) := by
  let score x := marks d.rating k (D.word (k+1) x)
  have cases' (x : X) :
      ((score x).2 < (score x).1 ∧ (score x).2 < 31) ∨
      (31 ≤ (score x).1 ∧ ∃ a, a < t.n ∧ t.get a = D.word (k+1) x) := by
    obtain ⟨a,ha,ea⟩ := old x
    obtain ⟨q,hq,eq⟩ := old (D.T x)
    unfold stage at h
    obtain ⟨e,he⟩ := D.attach h ha ea hq eq
    change entry t d k e (D.word (k+1) x) = true at he
    simp only [entry] at he
    split at he
    · exact (D.exclude _ _ _ he).elim
    · split at he
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at he
        exact Or.inl he
      · simp only [lists,Bool.and_eq_true,decide_eq_true_eq] at he
        exact Or.inr ⟨he.1,_,he.2⟩
  have lower (n : ℕ) (hn : n ≤ 31) : ∀ x, n ≤ (score x).1 := by
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro x
      rcases cases' x with h1|h1
      · exact Nat.succ_le_of_lt (lt_of_le_of_lt (D.spread k d.rating n (ih (by omega)) x) h1.1)
      · exact le_trans hn h1.1
  intro x
  rcases cases' x with h1|h1
  · exact (not_lt_of_ge (D.spread k d.rating 31 (lower _ le_rfl) x) h1.2).elim
  · exact h1.2

theorem references {s : Table} {b d : ℕ} (old : D.Has s 6)
    (h : run s.n (finish s b d) = true) :
    ∃ u : X → V, (∀ x, 0 < norm (u x) ∧ norm (u x) ≤ 3014) ∧
      ∀ x, tr (D.j x) (u x) = mul 3 (u (D.T x)) := by
  classical
  unfold Has at old
  choose a ha ea using old
  have hv i hi := run_spec h i hi
  refine ⟨fun x => axis d (a x),?_,?_⟩
  · intro x
    have h1 := hv _ (ha x)
    simp only [finish,Bool.and_eq_true,decide_eq_true_eq] at h1
    exact h1.1
  · intro x
    let f := fun a q (_ _ : ℕ) => vsame (tr (zj (s.get a)) (axis d a)) (mul 3 (axis d q))
    have hh : run (s.n * per 6) (scan s 6 b f) = true := by
      rw [show per 6 = 1 from rfl,mul_one]
      clear hv
      generalize hn : s.n = n at h ⊢
      clear hn
      induction n with
      | zero => rfl
      | succ i ih =>
        change (run i (finish s b d) && finish s b d i) = true at h
        change (run i (scan s 6 b f) && scan s 6 b f i) = true
        simp only [Bool.and_eq_true] at h ⊢
        refine ⟨ih h.1,?_⟩
        have h2 := h.2
        simp only [finish,Bool.and_eq_true] at h2
        exact h2.2
    obtain ⟨_,h0⟩ := D.attach hh (ha x) (ea x) (ha (D.T x)) (ea (D.T x))
    dsimp only [f] at h0
    rw [ea, D.idx 5] at h0
    have veq (u v : V) (e : vsame u v = true) : u=v := by
      cases u; cases v
      simp only [vsame,Bool.and_eq_true,decide_eq_true_eq] at e
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
      rfl
    exact veq _ _ h0

end Board
end CubeWalk

/-! ## Vanishing of the cross product -/

namespace CubeWalk

def zeroV : V := ⟨0,0,0⟩
def divV (v : V) (d : ℤ) : V := ⟨v.x/d,v.y/d,v.z/d⟩
def coord (j : ℕ) (v : V) := match j with
  | 0 => v.x
  | 1 => v.y
  | _ => v.z
def distinct (v : V) :=
  v.x%3 ≠ v.y%3 ∧ v.x%3 ≠ v.z%3 ∧ v.y%3 ≠ v.z%3

theorem same {u v : V} (a : u.x=v.x) (b : u.y=v.y) (c : u.z=v.z) : u=v := by
  cases u; cases v
  simp only at a b c
  subst_vars
  rfl
theorem cancel3 {u v : V} (h : mul 3 u = mul 3 v) : u = v := by
  have a := congrArg V.x h
  have b := congrArg V.y h
  have c := congrArg V.z h
  simp only [mul] at a b c
  apply same <;> omega

theorem step_cr {j : ℕ} {a b a' b' : V}
    (ha : tr j a = mul 3 a') (hb : tr j b = mul 3 b') :
    tr j (cr a b) = mul 3 (cr a' b') := by
  have he : cr (tr j a) (tr j b) = mul 3 (tr j (cr a b)) := by
    cases j with
    | zero => apply same <;> simp only [tr,flip,cr,mul,refl3] <;> ring
    | succ j => cases j <;> apply same <;> simp only [tr,flip,cr,mul,refl3] <;> ring
  apply cancel3
  rw [← he,ha,hb]
  apply same <;> simp only [mul,cr] <;> ring

theorem norm_nonneg (v : V) : 0 ≤ norm v := by
  unfold norm dot
  nlinarith [sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z]

theorem reduce_dot {a b c u v w : ℤ} (ha : a%3=0) (hb : b%3 ≠ 0) (hc : (c+b)%3=0)
    (he : a*u+b*v+c*w=0) : v%3=w%3 := by
  have h1 : 3 ∣ a := by omega
  have h2 : 3 ∣ c+b := by omega
  have h3 : 3 ∣ b*(v-w) := by
    rw [show b*(v-w) = -(a*u+(c+b)*w) by linarith only [he]]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _))
  have h4 := (show Prime (3:ℤ) from by norm_num).dvd_or_dvd h3
  omega

theorem next_mod {j : ℕ} {a b c : V} (ha : distinct a) (hj : coord j a % 3 = 0)
    (ho : dot a b = 0) (he : tr j b = mul 3 c) :
    c.x%3=c.y%3 ∧ c.x%3=c.z%3 := by
  have hx := congrArg V.x he
  have hy := congrArg V.y he
  have hz := congrArg V.z he
  unfold distinct at ha
  unfold dot at ho
  cases j with
  | zero =>
    change a.x%3 = 0 at hj
    have := reduce_dot hj (show a.y%3 ≠ 0 by omega) (by omega) ho
    simp only [tr,flip,refl3,mul] at hx hy hz
    omega
  | succ j =>
    cases j with
    | zero =>
      change a.y%3 = 0 at hj
      have := reduce_dot (c:=a.z) (u:=b.y) (v:=b.x) (w:=b.z) hj (show a.x%3 ≠ 0 by omega)
        (by omega) (by linarith only [ho])
      simp only [tr,flip,refl3,mul] at hx hy hz
      omega
    | succ j =>
      change a.z%3 = 0 at hj
      have := reduce_dot (c:=a.y) (u:=b.z) (v:=b.x) (w:=b.y) hj (show a.x%3 ≠ 0 by omega)
        (by omega) (by linarith only [ho])
      simp only [tr,flip,refl3,mul] at hx hy hz
      omega

theorem next_zero {j : ℕ} {a b : V} (h : a.x%3=a.y%3 ∧ a.x%3=a.z%3)
    (he : tr j a = mul 3 b) : mul 3 (divV a 3) = a := by
  have hx := congrArg V.x he
  cases j with
  | zero =>
    simp only [tr,flip,refl3,mul] at hx
    apply same <;> simp only [mul,divV] <;> omega
  | succ j =>
    cases j <;> simp only [tr,flip,refl3,mul] at hx <;>
      apply same <;> simp only [mul,divV] <;> omega

theorem tr_mul (j : ℕ) (v : V) : tr j (mul 3 v) = mul 3 (tr j v) := by
  cases j with
  | zero => apply same <;> simp only [tr,flip,refl3,mul] <;> ring
  | succ j => cases j <;> apply same <;> simp only [tr,flip,refl3,mul] <;> ring

namespace Board
variable {X : Type} (D : Board X)

/- Any integral vector field transported by the same moves, orthogonal
to the original triples, is zero. First force a common factor 3 everywhere,
then divide and descend on the norm at a single point. -/
theorem vanish (dist : ∀ x, distinct (D.v x)) (hz : ∀ x, coord (D.j x) (D.v x) % 3 = 0)
    (b : X → V) (ortho : ∀ x, dot (D.v x) (b x) = 0)
    (move : ∀ x, tr (D.j x) (b x) = mul 3 (b (D.T x))) (x : X) : b x = zeroV := by
  suffices ∀ n : ℕ, norm (b x) ≤ (n:ℤ) → b x = zeroV by
    exact this (norm (b x)).toNat (by omega)
  intro n
  induction n generalizing b with
  | zero =>
    intro h
    norm_num [norm,dot] at h
    apply same <;> simp only [zeroV] <;>
      nlinarith [sq_nonneg (b x).x,sq_nonneg (b x).y,sq_nonneg (b x).z]
  | succ n ih =>
    intro h
    let f (y : X) := divV (b y) 3
    have suit (y : X) : mul 3 (f y) = b y := by
      obtain ⟨z,rfl⟩ := D.onto y
      exact next_zero (next_mod (dist z) (hz z) (ortho z) (move z)) (move (D.T z))
    have h1 (y : X) : dot (D.v y) (f y) = 0 := by
      have he := ortho y
      rw [← suit y] at he
      simp only [dot,mul] at he ⊢
      linarith only [he]
    have h2 (y : X) : tr (D.j y) (f y) = mul 3 (f (D.T y)) := by
      apply cancel3
      rw [← tr_mul,suit,suit,move]
    have h3 : norm (b x) = 9 * norm (f x) := by
      rw [← suit x]
      simp only [norm,dot,mul]
      ring
    have h4 := ih f h1 h2 (by omega)
    rw [← suit x,h4]
    rfl

theorem parallel (dist : ∀ x, distinct (D.v x)) (hz : ∀ x, coord (D.j x) (D.v x) % 3 = 0)
    (u : X → V) (he : ∀ x, tr (D.j x) (u x) = mul 3 (u (D.T x))) (x : X) :
    cr (D.v x) (u x) = zeroV := by
  apply D.vanish dist hz (fun y => cr (D.v y) (u y)) _ (fun y => step_cr (D.step y) (he y)) x
  intro y
  simp only [dot,cr]
  ring

end Board
end CubeWalk

/-! ## Primitive vectors and integral quaternion matrices -/

namespace CubeWalk

def Common (p : ℤ) (v : V) := p ∣ v.x ∧ p ∣ v.y ∧ p ∣ v.z
def Prim (v : V) := ∀ p : ℕ, p.Prime → ¬ Common p v

theorem iPrime {p : ℕ} (hp : p.Prime) : Prime (p:ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by simpa using hp)

theorem cancel_prim {v : V} (hv : Prim v) (n : ℕ) (hn : 0<n) (d : ℤ)
    (h : Common n (mul d v)) : (n:ℤ) ∣ d := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases ho : n=1
    · simp [ho]
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd ho
    have hpd : (p:ℤ) ∣ d := by
      by_contra he
      have h1 := Int.natCast_dvd_natCast.mpr hpn
      have f (x : ℤ) (hx : (n:ℤ) ∣ d*x) :=
        ((iPrime hp).dvd_or_dvd (dvd_trans h1 hx)).resolve_left he
      exact hv p hp ⟨f v.x h.1,f v.y h.2.1,f v.z h.2.2⟩
    obtain ⟨m,rfl⟩ := hpn
    obtain ⟨c,rfl⟩ := hpd
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hl : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    have np : (p:ℤ) ≠ 0 := by have := hp.pos; omega
    rw [Nat.cast_mul,Int.mul_dvd_mul_iff_left np]
    apply ih m hl hm
    simpa only [Common,mul,Nat.cast_mul,mul_assoc,Int.mul_dvd_mul_iff_left np] using h

theorem prim_bound {v u : V} (hv : Prim v) (hn : 0 < norm v) (hu : 0 < norm u)
    (h : cr v u = zeroV) : norm v ≤ norm u := by
  have hx := congrArg V.x h
  have hy := congrArg V.y h
  have hz := congrArg V.z h
  simp only [cr,zeroV] at hx hy hz
  have e : mul (dot v u) v = mul (norm v) u := by
    apply same <;> simp only [mul,norm,dot]
    · linear_combination v.y*hz - v.z*hy
    · linear_combination v.z*hx - v.x*hz
    · linear_combination v.x*hy - v.y*hx
  have hd : norm v ∣ dot v u := by
    have h1 : Common (norm v) (mul (dot v u) v) := by
      rw [e]
      simp [Common,mul]
    have he : ((norm v).toNat:ℤ)=norm v := Int.toNat_of_nonneg hn.le
    exact he ▸ cancel_prim hv (norm v).toNat (by omega) (dot v u) (by rwa [he])
  obtain ⟨d,hd⟩ := hd
  have hf : mul d v = u := by
    rw [hd] at e
    have h1 := congrArg V.x e
    have h2 := congrArg V.y e
    have h3 := congrArg V.z e
    simp only [mul,mul_assoc] at h1 h2 h3
    exact same (Int.eq_of_mul_eq_mul_left hn.ne' h1) (Int.eq_of_mul_eq_mul_left hn.ne' h2)
      (Int.eq_of_mul_eq_mul_left hn.ne' h3)
  have eg : norm u = d^2 * norm v := by rw [← hf]; simp only [norm,dot,mul]; ring
  have hd0 : d ≠ 0 := by intro e0; rw [e0] at eg; norm_num at eg; omega
  have hd1 : (1:ℤ) ≤ d^2 := by nlinarith [sq_nonneg d]
  rw [eg]
  exact le_mul_of_one_le_left hn.le hd1

/- The integer matrix for conjugation of a pure quaternion. -/
def diag (a b c d : ℤ) := a^2+b^2-c^2-d^2
def qm (a b c d : ℤ) (v : V) : V :=
  ⟨diag a b c d*v.x + 2*(b*c-a*d)*v.y + 2*(b*d+a*c)*v.z,
    2*(b*c+a*d)*v.x + diag a c b d*v.y + 2*(c*d-a*b)*v.z,
    2*(b*d-a*c)*v.x + 2*(c*d+a*b)*v.y + diag a d b c*v.z⟩

theorem qm_norm (a b c d : ℤ) (v : V) :
    norm (qm a b c d v) = (a^2+b^2+c^2+d^2)^2 * norm v := by
  simp only [norm,dot,qm,diag]; ring

theorem qm_inv (a b c d : ℤ) (v : V) :
    qm a (-b) (-c) (-d) (qm a b c d v) = mul ((a^2+b^2+c^2+d^2)^2) v := by
  apply same <;> simp only [mul,qm,diag] <;> ring

theorem Common.qm_dvd {p : ℤ} {v : V} (h : Common p v) (a b c d : ℤ) :
    Common p (qm a b c d v) := by
  have f (i j k : ℤ) : p ∣ i*v.x + j*v.y + k*v.z :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right h.1 _) (dvd_mul_of_dvd_right h.2.1 _))
      (dvd_mul_of_dvd_right h.2.2 _)
  exact ⟨f _ _ _,f _ _ _,f _ _ _⟩

theorem qpick {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = p ∧ ¬ (p:ℤ) ∣ diag a b c d := by
  obtain ⟨a,b,c,d,h1⟩ := Nat.sum_four_squares p
  have h0 : ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = p :=
    ⟨a,b,c,d,by exact_mod_cast h1⟩
  obtain ⟨w,x,y,z,h⟩ := h0
  by_contra! he
  have hi : (p:ℤ) ∣ w^2+x^2+y^2+z^2 := by rw [h]
  have e1 := he w x y z h
  have e2 := he w y x z (by linarith only [h])
  have e3 := he w z x y (by linarith only [h])
  unfold diag at e1 e2 e3
  have n2 : ¬ (p:ℤ) ∣ 2 := by
    intro e
    have ep : p ∣ 2 := by exact_mod_cast e
    have := Nat.le_of_dvd (by decide : 0 < 2) ep
    have := hp.two_le
    omega
  have div (r : ℤ) (hr : (p:ℤ) ∣ 2*(2*r^2)) : (p:ℤ)^2 ∣ r^2 := by
    have e := ((iPrime hp).dvd_or_dvd hr).resolve_left n2
    exact pow_dvd_pow_of_dvd ((iPrime hp).dvd_of_dvd_pow (((iPrime hp).dvd_or_dvd e).resolve_left n2)) 2
  have hw : (p:ℤ)^2 ∣ w^2 := by
    apply div
    rw [show 2*(2*w^2) = (w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
    exact dvd_add (dvd_add (dvd_add hi e1) e2) e3
  have hx : (p:ℤ)^2 ∣ x^2 := by
    apply div
    rw [show 2*(2*x^2) = (w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_sub (dvd_add hi e1) e2) e3
  have hy : (p:ℤ)^2 ∣ y^2 := by
    apply div
    rw [show 2*(2*y^2) = (w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_add (dvd_sub hi e1) e2) e3
  have hz : (p:ℤ)^2 ∣ z^2 := by
    apply div
    rw [show 2*(2*z^2) = (w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
    exact dvd_add (dvd_sub (dvd_sub hi e1) e2) e3
  have e := dvd_add (dvd_add (dvd_add hw hx) hy) hz
  rw [h] at e
  have ep : p^2 ∣ p := by exact_mod_cast e
  have := Nat.le_of_dvd hp.pos ep
  nlinarith [hp.two_le]

end CubeWalk

/-! ## Lifting over odd square factors -/

namespace CubeWalk

def cy (v : V) : V := ⟨v.y,v.z,v.x⟩
def sw (v : V) : V := ⟨v.x,v.z,v.y⟩
def fx (v : V) : V := ⟨-v.x,v.y,v.z⟩
theorem cy_norm (v : V) : norm (cy v) = norm v := by simp only [norm,dot,cy]; ring
theorem sw_norm (v : V) : norm (sw v) = norm v := by simp only [norm,dot,sw]; ring
theorem fx_norm (v : V) : norm (fx v) = norm v := by simp [norm,dot,fx]

theorem Prim.cycle {v : V} (h : Prim v) : Prim (cy v) :=
  fun p hp e => h p hp ⟨e.2.2,e.1,e.2.1⟩
theorem Prim.swap {v : V} (h : Prim v) : Prim (sw v) :=
  fun p hp e => h p hp ⟨e.1,e.2.2,e.2.1⟩
theorem Prim.negx {v : V} (h : Prim v) : Prim (fx v) :=
  fun p hp e => h p hp ⟨dvd_neg.mp e.1,e.2.1,e.2.2⟩

theorem select_first {v : V} (h : Prim v) {p : ℕ} (hp : p.Prime) :
    ∃ u : V, Prim u ∧ norm u = norm v ∧ ¬ (p:ℤ) ∣ u.x := by
  by_cases hx : (p:ℤ) ∣ v.x
  · by_cases hy : (p:ℤ) ∣ v.y
    · exact ⟨cy (cy v),h.cycle.cycle,(cy_norm _).trans (cy_norm _),fun hz => h p hp ⟨hx,hy,hz⟩⟩
    · exact ⟨cy v,h.cycle,cy_norm _,hy⟩
  · exact ⟨v,h,rfl,hx⟩

theorem lift_odd {v : V} (h : Prim v) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    ∃ u : V, Prim u ∧ norm u = (p:ℤ)^2 * norm v := by
  obtain ⟨a,b,c,d,hn,hd⟩ := qpick hp ho
  obtain ⟨w,hw,he,hx⟩ := select_first h hp
  have sel : ∃ y : V, Prim y ∧ norm y = norm v ∧ ¬ (p:ℤ) ∣ (qm a b c d y).x := by
    by_cases hf : (p:ℤ) ∣ (qm a b c d w).x
    · refine ⟨fx w,hw.negx,(fx_norm w).trans he,?_⟩
      intro hh
      have hl := dvd_sub hf hh
      rw [show (qm a b c d w).x - (qm a b c d (fx w)).x = 2*(diag a b c d*w.x)
        by simp only [qm,fx]; ring] at hl
      have h2 : ¬ (p:ℤ) ∣ 2 := by
        intro e
        have ep : p ∣ 2 := by exact_mod_cast e
        have := Nat.le_of_dvd (by decide : 0<2) ep
        have := hp.two_le
        omega
      exact hx (((iPrime hp).dvd_or_dvd (((iPrime hp).dvd_or_dvd hl).resolve_left h2)).resolve_left hd)
    · exact ⟨w,hw,he,hf⟩
  obtain ⟨y,hy,ey,hu⟩ := sel
  refine ⟨qm a b c d y,?_,by rw [qm_norm,hn,ey]⟩
  intro q hq e
  by_cases eq : q=p
  · subst q; exact hu e.1
  have e' := e.qm_dvd a (-b) (-c) (-d)
  rw [qm_inv,hn] at e'
  have hne : ¬ (q:ℤ) ∣ (p:ℤ)^2 := by
    intro h2
    have h1 := Int.natCast_dvd_natCast.mp ((iPrime hq).dvd_of_dvd_pow h2)
    exact eq (((Nat.dvd_prime hp).mp h1).resolve_left hq.ne_one)
  have f (x : ℤ) (hx : (q:ℤ) ∣ (p:ℤ)^2*x) := ((iPrime hq).dvd_or_dvd hx).resolve_left hne
  exact hy q hq ⟨f y.x e'.1, f y.y e'.2.1, f y.z e'.2.2⟩

theorem mul_norm (t : ℤ) (v : V) : norm (mul t v) = t^2 * norm v := by
  simp only [norm,dot,mul]
  ring

theorem prim_three (n : ℕ) (hn : ¬4 ∣ n) (v : V) (h : norm v = n) :
    ∃ u, Prim u ∧ norm u = n := by
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases e : Prim v
    · exact ⟨v,e,h⟩
    unfold Prim at e
    push Not at e
    obtain ⟨p,hp,hd⟩ := e
    obtain ⟨x,hx⟩ := hd.1
    obtain ⟨y,hy⟩ := hd.2.1
    obtain ⟨z,hz⟩ := hd.2.2
    let w : V := ⟨x,y,z⟩
    let m := (norm w).toNat
    have hm : norm w = (m:ℤ) := (Int.toNat_of_nonneg (norm_nonneg _)).symm
    have ev : v = mul p w := same hx hy hz
    rw [ev,mul_norm,hm] at h
    have he : p^2*m=n := by exact_mod_cast h
    have hm0 : 0 < m := by
      by_contra! hz0
      rw [show m = 0 by omega,mul_zero] at he
      omega
    have hp2 : p ≠ 2 := by intro eq; rw [eq] at he; exact hn ⟨m,he.symm⟩
    have h4 : ¬4 ∣ m := fun hf => hn (he ▸ dvd_mul_of_dvd_right hf (p^2))
    have hl : m < n := by
      have := hp.two_le
      rw [← he]; simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p^2 by nlinarith) hm0
    obtain ⟨r,hr,er⟩ := ih m hl h4 w hm
    obtain ⟨u,hu,eu⟩ := lift_odd hr hp hp2
    exact ⟨u,hu,by rw [eu,er,h]⟩

end CubeWalk

/-! ## Preserving alignment at 3 -/

namespace CubeWalk

structure Aligned (t m : ℤ) (v : V) : Prop where
  len : norm v = m
  xy : v.x%2 ≠ v.y%2
  xz : v.x%2 ≠ v.z%2
  left : (t+v.y-v.x)%3 = 0
  right : (t+v.x-v.z)%3 = 0

def mark (v : V) : ℕ := if v.x%3=0 then 0 else if v.y%3=0 then 1 else 2
theorem mark_lt (v : V) : mark v < 3 := by unfold mark; split_ifs <;> decide
theorem marked {v : V} (h : distinct v) : coord (mark v) v % 3 = 0 := by
  unfold distinct at h; unfold mark
  split_ifs <;> simp only [coord] <;> omega

theorem mark_eq {v : V} (h : distinct v) {j : ℕ} (hj : j < 3) (e : coord j v % 3 = 0) :
    mark v = j := by
  unfold distinct at h
  unfold mark
  interval_cases j <;> simp only [coord] at e <;> split_ifs <;> omega

variable {t m : ℤ} {v : V}

theorem Aligned.dist (h : Aligned t m v) (ht : t%3 ≠ 0) : distinct v := by
  have := h.left
  have := h.right
  unfold distinct
  omega

theorem Aligned.sum (h : Aligned t m v) : (v.x+v.y+v.z)%3 = 0 := by
  have := h.left
  have := h.right
  omega

theorem Aligned.sign (h : Aligned t m v) (ht : t%3 ≠ 0) :
    Aligned t m (flip (mark v) v) := by
  have hh := marked (h.dist ht)
  have he := mark_lt v
  generalize mark v = j at he hh ⊢
  obtain ⟨l,p,q,a,b⟩ := h
  have hl : norm (flip j v) = m := by
    rw [← l]
    interval_cases j <;> simp [norm,dot,flip]
  refine ⟨hl,?_,?_,?_,?_⟩ <;> interval_cases j <;>
    simp only [coord,flip] at hh ⊢ <;> omega

theorem flip_twice (v : V) : flip (mark (flip (mark v) v)) (flip (mark v) v) = v := by
  unfold mark
  by_cases h : v.x%3=0
  · simp only [if_pos h,flip]
    have h' : (-v.x)%3=0 := by omega
    simp [h']
  · by_cases h' : v.y%3=0
    · have h'' : (-v.y)%3=0 := by omega
      simp [h,h',h'',flip]
    · simp [h,h',flip]

def reflV (v : V) := divV (refl3 v) 3

theorem Aligned.scale (h : Aligned t m v) : refl3 v = mul 3 (reflV v) := by
  have := h.sum
  apply same <;> simp only [reflV,mul,refl3,divV] <;> omega

theorem Aligned.reflect (h : Aligned t m v) : Aligned t m (reflV v) := by
  have h0 : norm (refl3 v) = 9 * norm v := by simp only [norm,dot,refl3]; ring
  rw [h.scale,mul_norm,h.len] at h0
  have := h.sum
  obtain ⟨_,p,q,a,b⟩ := h
  refine ⟨by linarith only [h0],?_,?_,?_,?_⟩ <;> simp only [reflV,refl3,divV] <;> omega

theorem Aligned.twice (h : Aligned t m v) : reflV (reflV v) = v := by
  rw [reflV]
  have e := h.scale
  have a := congrArg V.x e
  have b := congrArg V.y e
  have c := congrArg V.z e
  simp only [refl3,mul] at a b c
  apply same <;> simp only [divV,refl3] <;> omega

abbrev Point (t m : ℤ) := {v : V // Aligned t m v}
def moveT (ht : t%3 ≠ 0) (x : Point t m) : Point t m :=
  ⟨_,(x.property.sign ht).reflect⟩

theorem moveT_step (ht : t%3 ≠ 0) (x : Point t m) :
    tr (mark x.val) x.val = mul 3 (moveT ht x).val :=
  (x.property.sign ht).scale

theorem moveT_onto (ht : t%3 ≠ 0) : Function.Surjective (moveT (m:=m) ht) := by
  intro x
  let y : Point t m := ⟨_,x.property.reflect.sign ht⟩
  refine ⟨y,Subtype.ext ?_⟩
  change reflV (flip (mark (flip (mark (reflV x.val)) (reflV x.val)))
    (flip (mark (reflV x.val)) (reflV x.val))) = x.val
  rw [flip_twice,x.property.twice]

end CubeWalk

/-! ## Two horizontal edges at 5 -/

namespace CubeWalk

def Split5 (m : ℤ) := m%5=1 ∨ m%5=4
instance (m : ℤ) : Decidable (Split5 m) := by unfold Split5; infer_instance
instance (p : ℤ) (v : V) : Decidable (Common p v) := by unfold Common; infer_instance

set_option maxHeartbeats 4000000 in
theorem twoFive :
    ∀ x y z : Fin 5, let v : V := ⟨x.val,y.val,z.val⟩
      Split5 (norm v) → ∃ a b : Fin 6, a.val < b.val ∧
        ∀ i : Fin 6, (i.val=a.val ∨ i.val=b.val) ↔ Common 5 (rot i.val v) := by
  decide +kernel

def res5 (v : V) : V := ⟨v.x%5,v.y%5,v.z%5⟩

theorem res5_norm (v : V) : norm (res5 v) % 5 = norm v % 5 := by
  simp only [norm,dot,res5]
  rw [Int.add_emod,Int.add_emod (v.x*v.x+v.y*v.y)]
  congr 1
  rw [Int.add_emod,Int.add_emod (v.x*v.x)]
  rw [Int.mul_emod v.x,Int.mul_emod v.y,Int.mul_emod v.z]

theorem two_labels {v : V} (h : Split5 (norm v)) :
    ∃ a b : ℕ, a < b ∧ b < 6 ∧ ∀ i, i < 6 → (IsSide a b i ↔ Common 5 (rot i v)) := by
  let r (x : ℤ) : Fin 5 := ⟨(x%5).toNat,by omega⟩
  have he (x : ℤ) : ((r x).val:ℤ) = x%5 := by simp only [r]; omega
  have h1 := twoFive (r v.x) (r v.y) (r v.z)
  simp only [he] at h1
  have h2 : Split5 (norm (res5 v)) := by unfold Split5; rw [res5_norm]; exact h
  obtain ⟨a,b,ha,hh⟩ := h1 h2
  refine ⟨a.val,b.val,ha,b.isLt,?_⟩
  intro i hi
  have hf : Common 5 (rot i (res5 v)) ↔ Common 5 (rot i v) := by
    interval_cases i <;> simp only [Common,rot,res5] <;> omega
  exact (hh ⟨i,hi⟩).trans hf

theorem scale5 {v : V} (h : Common 5 v) : v = mul 5 (divV v 5) := by
  unfold Common at h
  apply same <;> simp only [mul,divV] <;> omega

theorem rot_norm (v : V) (i : ℕ) (hi : i < 6) : norm (rot i v) = 25 * norm v := by
  interval_cases i <;> simp only [norm,dot,rot] <;> ring

set_option maxHeartbeats 1400000 in
theorem rot_align {m t : ℤ} {v : V} (h : Aligned t m v) {i : ℕ} (hi : i < 6)
    (e : Common 5 (rot i v)) : Aligned t m (divV (rot i v) 5) := by
  have he := rot_norm v i hi
  rw [scale5 e,mul_norm,h.len] at he
  obtain ⟨_,hx,hy,hl,hr⟩ := h
  unfold Common at e
  refine ⟨by linarith only [he],?_,?_,?_,?_⟩ <;> interval_cases i <;>
    simp only [rot,divV] at e ⊢ <;> omega

theorem rev_lt {i : ℕ} (hi : i < 6) : rev i < 6 := by interval_cases i <;> decide

theorem undo5 {v w : V} {i : ℕ} (hi : i < 6) (e : rot i v = mul 5 w) :
    rot (rev i) w = mul 5 v := by
  have hx := congrArg V.x e
  have hy := congrArg V.y e
  have hz := congrArg V.z e
  interval_cases i <;> apply same <;> norm_num [rot,rev,mul] at hx hy hz ⊢ <;> omega

theorem change_mark {t m : ℤ} (ht : t%3 ≠ 0) {v w : V} (hv : Aligned t m v)
    (hw : Aligned t m w) {i : ℕ} (hi : i < 6) (e : rot i v = mul 5 w) :
    mark w = side i (mark v) := by
  have hj := mark_lt v
  have he := marked (hv.dist ht)
  have hx := congrArg V.x e
  have hy := congrArg V.y e
  have hz := congrArg V.z e
  apply mark_eq (hw.dist ht)
  · interval_cases i <;> simp only [side] <;> omega
  · generalize mark v = j at hj he ⊢
    interval_cases i <;> interval_cases j <;>
      norm_num [coord,side,rot,mul] at hx hy hz he ⊢ <;> omega

theorem turn_lt {i j : ℕ} (hi : i < 6) (hj : j < 3) : turn i j < 6 := by
  interval_cases i <;> interval_cases j <;> decide

theorem turn_ne : ∀ a b : Fin 6, ∀ j : Fin 3, a.val < b.val →
    turn a.val j.val ≠ turn b.val j.val := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem turn_eq {v w u r : V} {i j : ℕ} (hi : i < 6) (hj : j < 3)
    (h : rot i v = mul 5 w) (hu : tr j v = mul 3 u) (hr : tr (side i j) w = mul 3 r) :
    rot (turn i j) u = mul 5 r := by
  have he : rot (turn i j) (tr j v) = tr (side i j) (rot i v) := by
    interval_cases i <;> interval_cases j <;> apply same <;>
      norm_num [tr,flip,refl3,side,rot,turn] <;> ring
  have mul5 (a : ℕ) : tr a (mul 5 w) = mul 5 (tr a w) := by
    cases a with
    | zero => apply same <;> simp only [tr,flip,refl3,mul] <;> ring
    | succ a => cases a <;> apply same <;> simp only [tr,flip,refl3,mul] <;> ring
  have mul3 (a : ℕ) (ha : a < 6) : rot a (mul 3 u) = mul 3 (rot a u) := by
    interval_cases a <;> apply same <;> simp only [rot,mul] <;> ring
  apply cancel3
  rw [hu,h,mul3 _ (turn_lt hi hj),mul5,hr] at he
  rw [he]
  apply same <;> simp only [mul] <;> ring

end CubeWalk

/-! ## Applying the abstract walk to ternary representations -/

namespace CubeWalk

/- The bridge between integral rotations and the checked finite tables. -/
def BoardBound : Prop :=
  ∀ {X : Type} (D : Board X), (∀ x, distinct (D.v x)) →
    (∀ x, coord (D.j x) (D.v x) % 3 = 0) → ∀ x, Prim (D.v x) → norm (D.v x) ≤ 3014

def usable (t : ℤ) (v : V) :=
  let p := t + v.y - v.x
  let q := t + v.x - v.z
  (p ≤ 0 ∧ q ≤ 0) ∨ (0 ≤ p ∧ 0 ≤ q ∧ (3*t ≤ p ∨ 3*t ≤ q))

theorem color {t : ℤ} {v : V} (h : ¬usable t v) :
    ∃ c, c<3 ∧ ∀ l, Line.Holds v t (basic c l) := by
  unfold usable at h
  dsimp only at h
  by_cases h1 : t+v.y-v.x < 0
  · refine ⟨0,by decide,?_⟩
    intro l
    simp only [basic]
    split <;> norm_num [Line.Holds,dot] <;> omega
  by_cases h2 : t+v.x-v.z < 0
  · refine ⟨1,by decide,?_⟩
    intro l
    simp only [basic]
    split <;> norm_num [Line.Holds,dot] <;> omega
  refine ⟨2,by decide,?_⟩
  intro l
  simp only [basic]
  split <;> norm_num [Line.Holds,dot] <;> omega

variable {t m : ℤ}

def nbr (x : Point t m) (i : ℕ) : Point t m :=
  if h : i < 6 ∧ Common 5 (rot i x.val) then
    ⟨_,rot_align x.property h.1 h.2⟩ else x

theorem nbr_scale {x : Point t m} {i : ℕ} (hi : i < 6) (e : Common 5 (rot i x.val)) :
    rot i x.val = mul 5 (nbr x i).val := by
  rw [nbr,dif_pos ⟨hi,e⟩]
  exact scale5 e

theorem nbr_eq {x y : Point t m} {i : ℕ} (hi : i < 6) (e : rot i x.val = mul 5 y.val) :
    Common 5 (rot i x.val) ∧ nbr x i = y := by
  have h : Common 5 (rot i x.val) := by rw [e]; simp [Common,mul]
  have he := (nbr_scale hi h).symm.trans e
  have hx := congrArg V.x he
  have hy := congrArg V.y he
  have hz := congrArg V.z he
  simp only [mul] at hx hy hz
  refine ⟨h,Subtype.ext (same ?_ ?_ ?_)⟩ <;> omega

theorem sorted_pair {u v x y : ℕ} (h : x < y) (hu : IsSide x y u) (hv : IsSide x y v)
    (hne : u ≠ v) : x = min u v ∧ y = max u v := by
  unfold IsSide at *
  omega

theorem find_usable (cb : BoardBound) (ht : 1 ≤ t) (ht3 : t%3 ≠ 0)
    (hm : Split5 m) (hl : 3014 < m) (hb : 108*t*t < m)
    {v : V} (hv : Prim v) (ha : Aligned t m v) :
    ∃ u, Aligned t m u ∧ usable t u := by
  classical
  by_contra! hn
  let X := Point t m
  have hx (x : X) := color (hn x.val x.property)
  choose c cl cs using hx
  have lab (x : X) := two_labels (v:=x.val) (by rw [x.property.len]; exact hm)
  choose a b lab0 using lab
  have ab (x : X) : a x < b x := (lab0 x).1
  have bl (x : X) : b x < 6 := (lab0 x).2.1
  have edges (x : X) (i : ℕ) : IsSide (a x) (b x) i ↔ i < 6 ∧ Common 5 (rot i x.val) := by
    have he := (lab0 x).2.2 i
    constructor
    · intro h
      have hi : i < 6 := by have := ab x; have := bl x; unfold IsSide at h; omega
      exact ⟨hi,(he hi).mp h⟩
    · exact fun h => (he h.1).mpr h.2
  let j (x : X) := mark x.val
  let T : X → X := moveT ht3
  have far (x : X) (i : ℕ) (h : IsSide (a x) (b x) i) :
      rot i x.val = mul 5 (nbr x i).val := by
    obtain ⟨hi,e⟩ := (edges x i).mp h
    exact nbr_scale hi e
  have back (x : X) (i : ℕ) (h : IsSide (a x) (b x) i) :
      IsSide (a (nbr x i)) (b (nbr x i)) (rev i) ∧ nbr (nbr x i) (rev i) = x := by
    have hi := ((edges x i).mp h).1
    have e := nbr_eq (x:=nbr x i) (y:=x) (rev_lt hi) (undo5 hi (far x i h))
    exact ⟨(edges _ _).mpr ⟨rev_lt hi,e.1⟩,e.2⟩
  have next (x : X) (i : ℕ) (h : IsSide (a x) (b x) i) :
      IsSide (a (T x)) (b (T x)) (turn i (j x)) ∧ nbr (T x) (turn i (j x)) = T (nbr x i) ∧
        j (nbr x i) = side i (j x) := by
    have hi := ((edges x i).mp h).1
    have hj := mark_lt x.val
    have es := change_mark ht3 x.property (nbr x i).property hi (far x i h)
    have er := moveT_step ht3 (nbr x i)
    rw [es] at er
    have ef := turn_eq hi hj (far x i h) (moveT_step ht3 x) er
    have e := nbr_eq (x:=T x) (y:=T (nbr x i)) (turn_lt hi hj) ef
    exact ⟨(edges _ _).mpr ⟨turn_lt hi hj,e.1⟩,e.2,es⟩
  have ord (x : X) : a (T x) = min (turn (a x) (j x)) (turn (b x) (j x)) ∧
      b (T x) = max (turn (a x) (j x)) (turn (b x) (j x)) :=
    sorted_pair (ab _) (next x _ (Or.inl rfl)).1 (next x _ (Or.inr rfl)).1
      (turn_ne ⟨a x,lt_trans (ab x) (bl x)⟩ ⟨b x,bl x⟩ ⟨j x,mark_lt _⟩ (ab x))
  let D : Board X :=
    ⟨t,ht,Subtype.val, fun x => by rw [x.property.len]; exact hb,
      T, moveT_onto ht3, j, fun x => mark_lt x.val, moveT_step ht3,
      a,b,ab,bl,nbr,far,back,next,ord,c,cl,cs⟩
  have hdist (x : X) : distinct (D.v x) := x.property.dist ht3
  have hlen : norm v ≤ 3014 :=
    cb D hdist (fun x => marked (hdist x)) (⟨v,ha⟩ : X) hv
  exact not_lt_of_ge (ha.len ▸ hlen) hl

end CubeWalk

/-! ## Choosing a primitive starting triple -/

namespace CubeWalk

open OMA.S_oeis_a282091
def Rep (n : ℕ) := ∃ x y z w, P n x y z w
def Legendre := ∀ m : ℕ, (¬∃ r k : ℕ, m = 4^r*(8*k+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2 = m

theorem ternary (leg : Legendre) {m : ℤ} (hm : 0 < m) (h4 : m%4=1 ∨ m%4=2) :
    ∃ v, Prim v ∧ norm v = m := by
  let k := m.toNat
  have he : (k:ℤ)=m := Int.toNat_of_nonneg hm.le
  have good : ¬∃ r l : ℕ, k=4^r*(8*l+7) := by
    rintro ⟨r,l,h⟩
    cases r with
    | zero => simp only [pow_zero,one_mul] at h; omega
    | succ r => rw [pow_succ,mul_right_comm] at h; omega
  obtain ⟨x,y,z,h⟩ := leg k good
  have h0 : norm ⟨x,y,z⟩ = k := by
    simp only [norm,dot]
    exact_mod_cast (by simpa only [sq] using h : x*x+y*y+z*z=k)
  obtain ⟨v,hv,hl⟩ := prim_three k (by omega) _ h0
  exact ⟨v,hv,hl.trans he⟩

theorem mod4sq (x : ℤ) : x*x%4 = x%2 := by
  rw [Int.mul_emod]
  have he : x%2=x%4%2 := by omega
  rw [he]
  have h : 0 ≤ x%4 := by omega
  have k : x%4 < 4 := by omega
  interval_cases x%4 <;> decide

theorem mod3sq (x : ℤ) : x*x%3 = if x%3=0 then 0 else 1 := by
  rw [Int.mul_emod]
  have h : 0 ≤ x%3 := by omega
  have k : x%3 < 3 := by omega
  interval_cases x%3 <;> decide

theorem par (v : V) : norm v % 4 = (v.x%2+v.y%2+v.z%2)%4 := by
  unfold norm dot
  rw [Int.add_emod,Int.add_emod (v.x*v.x),mod4sq,mod4sq,mod4sq]; omega

theorem single {v : V} (h : norm v % 3 = 2) :
    (v.x%3=0 ∧ v.y%3≠0 ∧ v.z%3≠0) ∨
    (v.y%3=0 ∧ v.x%3≠0 ∧ v.z%3≠0) ∨ (v.z%3=0 ∧ v.x%3≠0 ∧ v.y%3≠0) := by
  unfold norm dot at h
  rw [Int.add_emod, Int.add_emod (v.x*v.x),mod3sq,mod3sq,mod3sq] at h
  split_ifs at h <;> omega

theorem first_par {v : V} (hv : Prim v) (h4 : norm v % 4=1 ∨ norm v % 4=2) :
    ∃ u, Prim u ∧ norm u=norm v ∧ u.x%2≠u.y%2 ∧ u.x%2≠u.z%2 := by
  rw [par] at h4
  by_cases h : v.x%2=v.y%2
  · refine ⟨cy (cy v),hv.cycle.cycle,(cy_norm _).trans (cy_norm _),?_⟩
    simp only [cy]; omega
  by_cases e : v.x%2=v.z%2
  · refine ⟨cy v,hv.cycle,cy_norm _,?_⟩
    simp only [cy]; omega
  exact ⟨v,hv,rfl,h,e⟩

theorem pm (x a : ℤ) (hx : x%3=0 ↔ a%3=0) :
    ∃ y, (y=x ∨ y = -x) ∧ y%3=a%3 := by
  by_cases h : x%3=a%3
  · exact ⟨x,Or.inl rfl,h⟩
  exact ⟨-x,Or.inr rfl,by omega⟩

theorem signed {v : V} (hv : Prim v) (a b c : ℤ)
    (hx : v.x%3=0 ↔ a%3=0) (hy : v.y%3=0 ↔ b%3=0) (hz : v.z%3=0 ↔ c%3=0) :
    ∃ u, Prim u ∧ norm u = norm v ∧ u.x%2=v.x%2 ∧ u.y%2=v.y%2 ∧ u.z%2=v.z%2 ∧
      u.x%3=a%3 ∧ u.y%3=b%3 ∧ u.z%3=c%3 := by
  obtain ⟨x,ex,h1⟩ := pm _ _ hx
  obtain ⟨y,ey,h2⟩ := pm _ _ hy
  obtain ⟨z,ez,h3⟩ := pm _ _ hz
  refine ⟨⟨x,y,z⟩,?_,?_,by dsimp; omega,by dsimp; omega,by dsimp; omega,h1,h2,h3⟩
  · intro p hp h
    apply hv p hp
    simp only [Common] at h ⊢
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> rcases ez with rfl|rfl <;>
      simpa only [dvd_neg] using h
  · rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> rcases ez with rfl|rfl <;>
      simp [norm,dot]

theorem orient {v : V} {t : ℤ} (hv : Prim v) (ht : t%3 ≠ 0)
    (h3 : norm v % 3=2) (h4 : norm v % 4=1 ∨ norm v % 4=2) :
    ∃ u, Prim u ∧ Aligned t (norm v) u := by
  obtain ⟨u,hu,eu,px,py⟩ := first_par hv h4
  have yzero (w : V) (hw : Prim w) (ew : norm w = norm v)
      (p : w.x%2 ≠ w.y%2) (q : w.x%2 ≠ w.z%2)
      (hx : w.x%3 ≠ 0) (hy : w.y%3=0) (hz : w.z%3 ≠ 0) :
      ∃ r, Prim r ∧ Aligned t (norm v) r := by
    obtain ⟨r,hr,en,e1,e2,e3,b1,b2,b3⟩ := signed hw t 0 (-t) (by omega) (by omega) (by omega)
    exact ⟨r,hr,en.trans ew,by omega,by omega,by omega,by omega⟩
  rw [← eu] at h3
  rcases single h3 with ⟨x,y,z⟩|⟨y,x,z⟩|⟨z,x,y⟩
  · obtain ⟨r,hr,en,e1,e2,e3,b1,b2,b3⟩ := signed hu 0 (-t) t (by omega) (by omega) (by omega)
    exact ⟨r,hr,en.trans eu,by omega,by omega,by omega,by omega⟩
  · exact yzero u hu eu px py x y z
  · exact yzero (sw u) hu.swap ((sw_norm u).trans eu) py px x z y

end CubeWalk

/-! ## Recovering the four natural roots -/

namespace CubeWalk
open OMA.S_oeis_a282091

def Fit (t p q : ℤ) :=
  (p ≤ 0 ∧ q ≤ 0) ∨ (0 ≤ p ∧ 0 ≤ q ∧ (t ≤ p ∨ t ≤ q))

set_option maxHeartbeats 600000 in
theorem fit_sol {x y z w t k : ℤ} {n : ℕ} (ht : 0 ≤ t) (hc : t = k^3)
    (hn : x^2+y^2+z^2+w^2=n) (hs : x+y+z=t)
    (hp : x%2=y%2) (ho : Fit t x y) : Rep n := by
  let u := max x.natAbs y.natAbs
  let v := min x.natAbs y.natAbs
  have swap : (u=x.natAbs ∧ v=y.natAbs) ∨ (u=y.natAbs ∧ v=x.natAbs) := by
    unfold u v; omega
  unfold Fit at ho
  have h₁ : v≤u ∧ v≤z.natAbs ∧ u%2=v%2 := by
    rcases ho with h|h <;> rcases swap with h'|h' <;> omega
  have h₂ : (u:ℤ)+v-z.natAbs=t ∨ (u:ℤ)+v-z.natAbs= -t := by
    rcases ho with h|h <;> rcases swap with h'|h' <;> omega
  have h₃ : u^2+v^2+z.natAbs^2+w.natAbs^2=n := by
    have eq : (u:ℤ)^2+(v:ℤ)^2+(z.natAbs:ℤ)^2+(w.natAbs:ℤ)^2=n := by
      rcases swap with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> simp only [Int.natAbs_sq] <;> linarith only [hn]
    exact_mod_cast eq
  refine ⟨u,v,z.natAbs,w.natAbs,h₁.1,h₁.2.1,h₁.2.2,?_,h₃⟩
  rcases h₂ with h|h
  · exact ⟨k,h.trans hc⟩
  · exact ⟨-k,by rw [h,hc]; ring⟩

theorem convert3 {v : V} {n t : ℤ} (hn : norm v + t^2 = 3*n)
    (hl : (t+v.y-v.x)%3 = 0) (hr : (t+v.x-v.z)%3 = 0) :
    ∃ p q r w : ℤ, p+q+r=t ∧ p^2+q^2+r^2+w^2=n ∧
      3*p=t+v.y-v.x ∧ 3*q=t+v.x-v.z ∧ 3*r=t+v.z-v.y ∧ 3*w=v.x+v.y+v.z := by
  let p := (t+v.y-v.x)/3
  let q := (t+v.x-v.z)/3
  let r := (t+v.z-v.y)/3
  let w := (v.x+v.y+v.z)/3
  have ep : 3*p=t+v.y-v.x := by unfold p; omega
  have eq : 3*q=t+v.x-v.z := by unfold q; omega
  have er : 3*r=t+v.z-v.y := by unfold r; omega
  have ew : 3*w=v.x+v.y+v.z := by unfold w; omega
  refine ⟨p,q,r,w,by omega,?_,ep,eq,er,ew⟩
  have e : 9*(p^2+q^2+r^2+w^2)=9*n := by
    calc
      _ = (3*p)^2+(3*q)^2+(3*r)^2+(3*w)^2 := by ring
      _ = 3*(norm v+t^2) := by rw [ep,eq,er,ew]; simp only [norm,dot]; ring
      _ = 9*n := by rw [hn]; ring
  omega

theorem mixed_big (leg : Legendre) (cb : BoardBound) (n : ℕ) (t k : ℤ)
    (ht : 1 ≤ t) (hc : t=k^3) (ht3 : t%3 ≠ 0)
    (h4 : (3*(n:ℤ)-t^2)%4=1 ∨ (3*(n:ℤ)-t^2)%4=2)
    (hm : Split5 (3*(n:ℤ)-t^2)) (hl : 3014 < 3*(n:ℤ)-t^2)
    (hb : 108*t*t < 3*(n:ℤ)-t^2) : Rep n := by
  obtain ⟨v,hv,hv0⟩ := ternary leg (by omega) h4
  have h3 : norm v % 3 = 2 := by
    have he : t^2%3=1 := by rw [sq,mod3sq,if_neg ht3]
    omega
  obtain ⟨u,hu,e⟩ := orient hv ht3 h3 (by rwa [hv0])
  rw [hv0] at e
  obtain ⟨w,hw,g⟩ := find_usable cb ht ht3 hm hl hb hu e
  obtain ⟨p,q,r,s,hs,hn,hp,hq,_⟩ := convert3 (n:=n) (by rw [hw.len]; ring) hw.left hw.right
  have e1 := hw.xy
  have e2 := hw.xz
  apply fit_sol (by omega : 0 ≤ t) hc hn hs (by omega)
  unfold usable at g
  unfold Fit
  omega

set_option maxHeartbeats 1000000 in
theorem mixed_large (leg : Legendre) (cb : BoardBound) (n : ℕ)
    (hn : (n%4=2 ∧ 568000 ≤ n) ∨ (n%8=5 ∧ 4280000 ≤ n)) : Rep n := by
  by_cases h : (3*n)%5=0 ∨ (3*n)%5=2
  · apply mixed_big leg cb n 1 1 <;> norm_num [Split5] <;> omega
  by_cases g : (3*n)%5=1 ∨ (3*n)%5=4
  · apply mixed_big leg cb n 125 5 <;> norm_num [Split5] <;> omega
  rcases hn with hn|hn
  · apply mixed_big leg cb n 8 2 <;> norm_num [Split5] <;> omega
  · apply mixed_big leg cb n 343 7 <;> norm_num [Split5] <;> omega

end CubeWalk

/-! ## The obstructed class modulo four -/

namespace CubeWalk

theorem any_fit {x y z w t k : ℤ} {n : ℕ}
    (ht : 0 ≤ t) (hc : t = k^3) (hn : x^2+y^2+z^2+w^2=n) (hs : x+y+z=t)
    (hp : x%2=y%2) (hq : x%2=z%2) (hg : t ≤ x) : Rep n := by
  by_cases hy : 0≤y
  · exact fit_sol ht hc hn hs hp (Or.inr ⟨by omega,hy,Or.inl hg⟩)
  by_cases hz : 0≤z
  · exact fit_sol (x:=x) (y:=z) (z:=y) (w:=w) ht hc (by linarith only [hn])
      (by omega) hq (Or.inr ⟨by omega,hz,Or.inl hg⟩)
  exact fit_sol (x:=y) (y:=z) (z:=x) (w:=w) ht hc (by linarith only [hn])
    (by omega) (by omega) (Or.inl ⟨by omega,by omega⟩)

theorem fit_three {x y z w t k : ℤ} {n : ℕ}
    (ht : 0 ≤ t) (hc : t = k^3) (hn : x^2+y^2+z^2+w^2=n) (hs : x+y+z=t)
    (hp : x%2=y%2) (hq : x%2=z%2) (hg : 3*t^2 ≤ x^2+y^2+z^2) : Rep n := by
  by_cases hx : t≤x
  · exact any_fit ht hc hn hs hp hq hx
  by_cases hy : t≤y
  · exact any_fit (x:=y) (y:=x) (z:=z) (w:=w) ht hc (by linarith only [hn])
      (by omega) (by omega) (by omega) hy
  by_cases hz : t≤z
  · exact any_fit (x:=z) (y:=x) (z:=y) (w:=w) ht hc (by linarith only [hn])
      (by omega) (by omega) (by omega) hz
  have small (a : ℤ) (h1 : -t < a) (h2 : a < t) : a^2 < t^2 := by
    nlinarith only [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
  linarith only [hg,small x (by omega) (by omega),small y (by omega) (by omega),
    small z (by omega) (by omega)]

theorem rare_mod {n : ℕ} (h7 : ∃ r k : ℕ, 3*n-1 = 4^r*(8*k+7)) (hn : n%4=3) :
    (3*(n:ℤ)-125^2)%32 = 20 ∨ (3*(n:ℤ)-125^2)%16 = 8 := by
  obtain ⟨r,k,h⟩ := h7
  rcases r with _|_|r
  · simp only [pow_zero,one_mul] at h
    omega
  · norm_num at h
    omega
  · rw [pow_succ,pow_succ] at h
    have he : 3*n-1=16*(4^r*(8*k+7)) := by rw [h]; ring
    omega

theorem rare_ternary (leg : Legendre) {m : ℤ} (hm : 0 < m) (h3 : m%3=2)
    (hm8 : m%32 = 20 ∨ m%16 = 8) :
    ∃ v, norm v = m ∧ v.x%3=0 ∧ v.y%3≠0 ∧ v.z%3≠0 := by
  let u := m.toNat
  have he : (u:ℤ)=m := Int.toNat_of_nonneg hm.le
  have good : ¬∃ r k : ℕ, u = 4^r*(8*k+7) := by
    rintro ⟨r,k,h⟩
    rcases r with _|_|r
    · simp only [pow_zero,one_mul] at h
      omega
    · norm_num at h
      omega
    · rw [pow_succ,pow_succ] at h
      have h' : u=16*(4^r*(8*k+7)) := by rw [h]; ring
      omega
  obtain ⟨a,b,c,h⟩ := leg u good
  let v : V := ⟨a,b,c⟩
  have hv : norm v = m := by
    rw [← he]
    simp only [v,norm,dot]
    exact_mod_cast (by simpa only [sq] using h : a*a+b*b+c*c=u)
  rcases single (v:=v) (by rwa [hv]) with ⟨x,y,z⟩|⟨y,x,z⟩|⟨z,x,y⟩
  · exact ⟨v,hv,x,y,z⟩
  · exact ⟨cy v,(cy_norm _).trans hv,y,z,x⟩
  · exact ⟨cy (cy v),(cy_norm _).trans ((cy_norm _).trans hv),z,x,y⟩

theorem free_flip {v : V} (h0 : v.x%3=0) (h1 : v.y%3≠0) (h2 : v.z%3≠0) :
    ∃ u, norm u = norm v ∧ (125+u.y-u.x)%3=0 ∧ (125+u.x-u.z)%3=0 ∧
      (u.x+u.y+u.z)^2 ≤ 2*norm u := by
  obtain ⟨y,ey,hy⟩ := pm v.y (-125) (by omega)
  obtain ⟨z,ez,hz⟩ := pm v.z 125 (by omega)
  obtain ⟨x,ex,hx⟩ : ∃ x, (x=v.x ∨ x = -v.x) ∧ x*(y+z) ≤ 0 := by
    by_cases h : v.x*(y+z) ≤ 0
    · exact ⟨v.x,Or.inl rfl,h⟩
    · exact ⟨-v.x,Or.inr rfl,by rw [neg_mul]; omega⟩
  refine ⟨⟨x,y,z⟩,?_,by dsimp; omega,by dsimp; omega,?_⟩
  · rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> rcases ez with rfl|rfl <;>
      simp [norm,dot]
  · simp only [norm,dot]
    nlinarith only [hx,sq_nonneg x,sq_nonneg (y-z)]

theorem rare_large (leg : Legendre) (n : ℕ) (h7 : ∃ r k : ℕ, 3*n-1 = 4^r*(8*k+7))
    (hn : n%4=3) (hl : 140625 ≤ n) : Rep n := by
  have h := rare_mod h7 hn
  obtain ⟨v,hv,h0,h1,h2⟩ := rare_ternary leg (by omega) (by omega) h
  obtain ⟨u,hu,a,b,e⟩ := free_flip h0 h1 h2
  obtain ⟨p,q,r,w,hs,he,hp,hq,hr,hw⟩ :=
    convert3 (n:=n) (t:=125) (v:=u) (by rw [hu,hv]; ring) a b
  have h4 := par u
  apply fit_three (k:=5) (by decide : (0:ℤ) ≤ 125) (by decide) he hs (by omega) (by omega)
  rw [← hw,hu,hv] at e
  have hn' : 140625 ≤ (n:ℤ) := by omega
  nlinarith only [hn',he,e]

end CubeWalk

/-! ## Finite sums of squares as bit sets -/

namespace CubeWalk

/- A compact certificate for many consecutive integers. Bit i
records attainability of a value 4*i+r. -/
def band (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i b => b ||| f i) n

theorem hit {f : ℕ → ℕ} {n j : ℕ} (h : (band f n).testBit j = true) :
    ∃ i < n, (f i).testBit j = true := by
  induction n with
  | zero => simp [band] at h
  | succ n ih =>
    change (band f n ||| f n).testBit j = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨n,by omega,h⟩

theorem moved {s d i : ℕ} (h : (s <<< d).testBit i = true) :
    d ≤ i ∧ s.testBit (i-d) = true := by
  simpa only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] using h

def vBits (b : ℕ) := band (fun j => 1 <<< ((2*j+b)*(2*j+b)/2))

theorem v_hit {i a b j : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : (vBits b (if b ≤ a then i+1 else i)).testBit j = true) :
    ∃ v ≤ 2*i+a, v*v = 2*j+b := by
  obtain ⟨k,hk,he⟩ := hit h
  obtain ⟨hl,ht⟩ := moved he
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
  refine ⟨2*k+b,by split at hk <;> omega,?_⟩
  have h0 : (2*k+b)*(2*k+b) = 4*(k*k+k*b)+b := by
    interval_cases b <;> ring
  omega

def addZ (r s u b z : ℕ) :=
  let d := 2*u*u+z*z+2*b
  if d%4=r then s <<< (d/4) else 0

def Found (m : ℕ) : Prop :=
  ∃ x y z : ℕ, y ≤ x ∧ y ≤ z ∧ x%2=y%2 ∧
    (∃ c : ℤ, (x:ℤ)+y-z=c^3) ∧ x^2+y^2+z^2=m

theorem addZ_hit {i a b z r j : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hz : 2*i+a ≤ z) (hc : ∃ c : ℤ, 2*((2*i+a:ℕ):ℤ)-z=c^3)
    (h : (addZ r (vBits b (if b ≤ a then i+1 else i)) (2*i+a) b z).testBit j = true) :
    Found (4*j+r) := by
  simp only [addZ] at h
  split at h
  next e =>
    obtain ⟨hl,ht⟩ := moved h
    obtain ⟨v,hv,ev⟩ := v_hit ha hb ht
    let u := 2*i+a
    refine ⟨u+v,u-v,z,by omega,by omega,by omega,?_,?_⟩
    · obtain ⟨c,hc⟩ := hc
      exact ⟨c,by rw [← hc]; omega⟩
    · have eq : (u+v)^2 + (u-v)^2 = 2*u*u+2*(v*v) := by
        have he : u-v+v=u := Nat.sub_add_cancel hv
        have he' := congrArg (fun m : ℕ => m*m) he
        have hf := congrArg (fun m : ℕ => m*v) he
        nlinarith only [he',hf]
      rw [eq,sq z]
      dsimp [u]
      omega
  next => simp at h

def piece (r a b k : ℕ) := band (fun i =>
  let u := 2*i+a
  let s := vBits b (if b≤a then i+1 else i)
  let t := k^3
  addZ r s u b (2*u+t) ||| (if t≤u then addZ r s u b (2*u-t) else 0))

theorem piece_hit {r a b k n j : ℕ} (ha : a≤1) (hb : b≤1)
    (h : (piece r a b k n).testBit j = true) : Found (4*j+r) := by
  obtain ⟨i,_,e⟩ := hit h
  simp only [Nat.testBit_or,Bool.or_eq_true] at e
  rcases e with e|e
  · apply addZ_hit ha hb (by omega) _ e
    exact ⟨-(k:ℤ),by push_cast; ring⟩
  · split at e
    · apply addZ_hit ha hb (by omega) _ e
      exact ⟨k,by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩
    · simp at e

def withW (s e : ℕ) := band (fun i => s <<< (i*(i+e)))

theorem withW_hit {r s e n j : ℕ} (hs : ∀ i, s.testBit i = true → Found (4*i+r))
    (h : (withW s e n).testBit j = true) : Rep (4*j+r+e^2) := by
  obtain ⟨i,_,he⟩ := hit h
  obtain ⟨hl,ht⟩ := moved he
  obtain ⟨x,y,z,h1,h2,h3,h4,h5⟩ := hs _ ht
  refine ⟨x,y,z,2*i+e,h1,h2,h3,h4,?_⟩
  rw [h5,show (2*i+e)^2 = 4*(i*(i+e))+e^2 by ring]
  omega

end CubeWalk

/-! ## Coverage masks -/

namespace CubeWalk

def stripe (r b k n : ℕ) := piece r 0 b k n ||| piece r 1 (1-b) k n

theorem stripe_spec {r b k n : ℕ} (hb : b ≤ 1) (i : ℕ) (hi : (stripe r b k n).testBit i = true) :
    Found (4*i+r) := by
  rw [stripe,Nat.testBit_or,Bool.or_eq_true] at hi
  rcases hi with h|h
  · exact piece_hit (by decide) hb h
  · exact piece_hit (by decide) (by omega) h

theorem combine {r e b k n m : ℕ} (hb : b ≤ 1) {i : ℕ}
    (h : (withW (stripe r b k n) e m).testBit i = true) : Rep (4*i+r+e^2) :=
  withW_hit (stripe_spec hb) h

def set2 := withW (stripe 1 0 1 156) 1 378 ||| withW (stripe 2 1 0 10) 0 10
def set3 := withW (stripe 2 1 0 80) 1 190 ||| withW (stripe 2 1 2 80) 1 190 |||
  withW (stripe 3 1 1 10) 0 10 ||| withW (1 <<< 21) 1 7
def set5 := withW (stripe 1 0 1 426) 0 1036

def block (n : ℕ) := (1 <<< n) - 1
def odds (n : ℕ) := (block (2*n)/3)*2

theorem block_spec {n i : ℕ} (hi : i < n) : (block n).testBit i = true := by
  simp [block,Nat.shiftLeft_eq,hi]

theorem odds_succ (n : ℕ) : odds (n+1) = 2^2*odds n + 2 := by
  unfold odds block
  simp only [Nat.shiftLeft_eq,one_mul,mul_add,mul_one,pow_add]
  have hd : 3 ∣ 2^(2*n)-1 := by
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [mul_add,mul_one,pow_add]
      norm_num
      have := Nat.two_pow_pos (2*m)
      omega
  have := Nat.two_pow_pos (2*n)
  norm_num
  omega

theorem odds_spec (n i : ℕ) (hi : i < n) : (odds n).testBit (2*i+1) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [odds_succ,Nat.testBit_two_pow_mul_add _ (by decide : 2 < 2^2)]
    cases i with
    | zero => rfl
    | succ i =>
      rw [if_neg (by omega), show 2*(i+1)+1-2 = 2*i+1 by omega]
      exact ih i (by omega)

theorem cover {s m i : ℕ} (he : s &&& m = m) (hi : m.testBit i = true) : s.testBit i = true := by
  have h := congrArg (fun b => Nat.testBit b i) he
  simpa only [Nat.testBit_and,hi,Bool.and_true] using h

theorem small2 (e : set2 &&& block 142000 = block 142000)
    (n : ℕ) (hn : n%4=2) (hs : n < 568000) : Rep n := by
  have h := cover e (block_spec (i:=n/4) (by omega))
  rw [set2,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · have hh := combine (by decide) h
    rwa [show 4*(n/4)+1+1^2 = n by norm_num; omega] at hh
  · have hh := combine (by decide) h
    rwa [show 4*(n/4)+2+0^2 = n by norm_num; omega] at hh

theorem small3 (e : set3 &&& block 35157 = block 35157)
    (n : ℕ) (hn : n%4=3) (hs : n < 140625) : Rep n := by
  have h := cover e (block_spec (i:=n/4) (by omega))
  simp only [set3,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with ((h|h)|h)|h
  · have hh := combine (by decide) h
    rwa [show 4*(n/4)+2+1^2 = n by norm_num; omega] at hh
  · have hh := combine (by decide) h
    rwa [show 4*(n/4)+2+1^2 = n by norm_num; omega] at hh
  · have hh := combine (by decide) h
    rwa [show 4*(n/4)+3+0^2 = n by norm_num; omega] at hh
  · have f (i : ℕ) (he : (1 <<< 21 : ℕ).testBit i = true) : Found (4*i+2) := by
      obtain ⟨hi,hi'⟩ := moved he
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hi'
      have : i=21 := by omega
      subst i
      exact ⟨9,1,2,by decide,by decide,by decide,⟨2,by decide⟩,by decide⟩
    have hh := withW_hit f h
    rwa [show 4*(n/4)+2+1^2 = n by norm_num; omega] at hh

theorem small5 (e : set5 &&& odds 535000 = odds 535000)
    (n : ℕ) (hn : n%8=5) (hs : n < 4280000) : Rep n := by
  have h := cover e (odds_spec _ (n/8) (by omega))
  have hh := combine (by decide) h
  rwa [show 4*(2*(n/8)+1)+1+0^2 = n by norm_num; omega] at hh

end CubeWalk

/-! ## Kernel checks for the bounded ranges -/

namespace CubeWalk

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem check2 : set2 &&& block 142000 = block 142000 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem check3 : set3 &&& block 35157 = block 35157 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem check5 : set5 &&& odds 535000 = odds 535000 := by decide +kernel

end CubeWalk

/-! ## Three squares and the remaining residue classes -/

-- Dirichlet's proof of Legendre's theorem. Helpers and proof from the project.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a003679.R2.H1.lean#L36-L252 (via LTS Wiki)
namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a003679.R2.H1.lean#L253-L278 (via LTS Wiki)
theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, 0, 0, by rw [h0]; rfl⟩
    by_cases h4 : m % 4 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
      obtain ⟨u, v, w, h⟩ := ih k (by omega) (by
        rintro ⟨s, t, hst⟩
        exact hm ⟨s + 1, t, by rw [hk, hst]; ring⟩)
      exact ⟨2 * u, 2 * v, 2 * w, by rw [hk, ← h]; ring⟩
    · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
      have key : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
        by_cases he : m % 4 = 2
        · exact caseE m he
        · by_cases h3 : m % 8 = 3
          · exact caseO m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
          · exact caseO m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)
      obtain ⟨u, v, w, h⟩ := key
      refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
      apply Int.natCast_inj.mp
      push_cast [Int.natCast_natAbs, sq_abs]
      exact h

end ThreeSquares

/-!
The ordered clause of A282091. Use the Legendre three-square criterion on 3n,
3n-1 or 3(n/16)-4. The inverse modulo 3 gives a signed sum 0, 1 or 2.
The key extra point for ordering is that in the last case all three entries
are even, so the signed sum is a unit after dividing them by two.
For the related unordered theorem see Sun, arXiv:1701.05868, Theorem 1.3(ii).
-/
namespace OrderedCube282091

private theorem pick_sign (a : ℤ) :
    ∃ b : ℤ, b^2 = a^2 ∧ (b%3=0 ∨ b%3=1) ∧ b^2%3 = b%3 := by
  have h : ∃ b : ℤ, b^2 = a^2 ∧ (b%3=0 ∨ b%3=1) := by
    by_cases ha : a%3=2
    · exact ⟨-a, by ring, by omega⟩
    · exact ⟨a,rfl,by omega⟩
  obtain ⟨b,hb,hr⟩ := h
  refine ⟨b,hb,hr,?_⟩
  rw [sq, Int.mul_emod]
  rcases hr with h|h <;> rw [h] <;> decide

private theorem orient {a b c t n : ℤ} (ht : t=1 ∨ t=2)
    (ha : a%3=0) (hb : b%3=1) (hc : c%3=1) (hn : a^2+b^2+c^2+t^2=3*n) :
    ∃ u v r : ℤ, u^2+v^2+r^2+t^2=3*n ∧
      (t+u-r)%3=0 ∧ (t+v-u)%3=0 ∧ (t+r-v)%3=0 ∧ (u+v+r)%3=0 := by
  rcases ht with h|h
  · exact ⟨a,-b,c, by rw [neg_sq]; exact hn, by omega, by omega, by omega, by omega⟩
  · exact ⟨a,b,-c, by rw [neg_sq]; exact hn, by omega, by omega, by omega, by omega⟩

private theorem aligned {n t : ℤ} (ht : t=0 ∨ t=1 ∨ t=2)
    (h : ∃ a b c : ℤ, a^2+b^2+c^2+t^2=3*n) :
    ∃ u v r : ℤ, u^2+v^2+r^2+t^2=3*n ∧
      (t+u-r)%3=0 ∧ (t+v-u)%3=0 ∧ (t+r-v)%3=0 ∧ (u+v+r)%3=0 := by
  obtain ⟨x,y,z,hn⟩ := h
  obtain ⟨a,ha,ra,sa⟩ := pick_sign x
  obtain ⟨b,hb,rb,sb⟩ := pick_sign y
  obtain ⟨c,hc,rc,sc⟩ := pick_sign z
  rw [← ha, ← hb, ← hc] at hn
  rcases ht with ht|ht
  · subst t
    norm_num at hn
    have he : a%3=b%3 ∧ b%3=c%3 := by omega
    exact ⟨a,b,c,by simpa using hn, by omega, by omega, by omega, by omega⟩
  · have ht' : t^2=1 ∨ t^2=4 := by rcases ht with h|h <;> rw [h] <;> decide
    rcases ra with ha|ha
    · exact orient ht ha (by omega) (by omega) hn
    rcases rb with hb|hb
    · exact orient (c := c) ht hb ha (by omega) (by rw [add_comm (b^2)]; exact hn)
    exact orient ht (show c%3=0 by omega) ha hb (by linarith)

/-- Invert the three differences, including the common offset w. -/
theorem inverse {n t : ℤ} (ht : t=0 ∨ t=1 ∨ t=2)
    (h : ∃ a b c : ℤ, a^2+b^2+c^2+t^2=3*n) :
    ∃ x y z w : ℤ, x+y+z=t ∧ x^2+y^2+z^2+w^2=n := by
  obtain ⟨a,b,c,hn,hx,hy,hz,hw⟩ := aligned ht h
  let x := (t+a-c)/3
  let y := (t+b-a)/3
  let z := (t+c-b)/3
  let w := (a+b+c)/3
  have ex : 3*x=t+a-c := by unfold x; omega
  have ey : 3*y=t+b-a := by unfold y; omega
  have ez : 3*z=t+c-b := by unfold z; omega
  have ew : 3*w=a+b+c := by unfold w; omega
  refine ⟨x,y,z,w,by omega,?_⟩
  have e : 9*(x^2+y^2+z^2+w^2)=9*n := by
    calc
      _ = (3*x)^2+(3*y)^2+(3*z)^2+(3*w)^2 := by ring
      _ = 3*(a^2+b^2+c^2+t^2) := by rw [ex,ey,ez,ew]; ring
      _ = 9*n := by rw [hn]; ring
  omega

theorem parity_sq (u : ℤ) : u^2%4=u%2 := by
  have h : u%2=u%4%2 := by omega
  rw [h, sq, Int.mul_emod]
  have h₀ : 0 ≤ u%4 := by omega
  have h₁ : u%4 < 4 := by omega
  generalize u%4 = r at *
  interval_cases r <;> decide

end OrderedCube282091

/-! A three-square inverse for A282091.
If x+y+z=t, the squares of w+x-y, w+y-z, w+z-x sum to 3n-t².
Choose signs and an order for the three roots modulo 3 to invert this.
The parity and order conditions then follow in specific residue classes.
-/
namespace CountCube282091

open OMA.S_oeis_a282091

/-- The existence direction of Legendre's three-square theorem. -/
def H1 : Prop := ∀ m : ℕ, (¬ ∃ r k : ℕ, m = 4^r * (8*k+7)) →
    ∃ a b c : ℤ, a^2+b^2+c^2 = m

/-- Classes in which the three signed roots need not all have the same parity. -/
def H2 : Prop := ∀ n : ℕ, (n % 4 = 2 ∨ n % 8 = 5) → ∃ x y z w, P n x y z w

/-- The thin set on which the unit signed sum is arithmetically obstructed. -/
def H3 : Prop := ∀ n : ℕ, n % 4 = 3 → (∃ r k : ℕ, 3*n-1 = 4^r * (8*k+7)) →
    ∃ x y z w, P n x y z w

private theorem parities {x y z w t n : ℤ}
    (ht : (t=0 ∧ (n%4=0 ∨ n%4=1)) ∨ (t=1 ∧ (n%4=0 ∨ n%4=3)) ∨ (t=2 ∧ n%4=1))
    (hs : x+y+z=t) (hn : x^2+y^2+z^2+w^2=n) :
    x%2=y%2 ∧ y%2=z%2 ∧ (t=2 → x%2=0) := by
  have a := OrderedCube282091.parity_sq x
  have b := OrderedCube282091.parity_sq y
  have c := OrderedCube282091.parity_sq z
  have d := OrderedCube282091.parity_sq w
  rcases ht with ⟨r,h|h⟩|⟨r,h|h⟩|⟨r,h⟩ <;> omega

set_option maxHeartbeats 600000 in
/-- The exceptional signed sum 2 will be scaled by 4, so it also gives a cube. -/
private theorem ordered {x y z w t : ℤ} {n e : ℕ} (hn : x^2+y^2+z^2+w^2=n)
    (hs : x+y+z=t) (ht : t=0 ∨ t=1 ∨ t=2)
    (hp : x%2=y%2) (he : t=2 → x%2=0)
    (ho : (0≤x ∧ 0≤y ∧ z≤0) ∨ (x≤0 ∧ y≤0 ∧ 0≤z))
    (hc : ∃ c : ℤ, (e:ℤ)*t=c^3) : ∃ a b c d, P (e^2*n) a b c d := by
  let u := max x.natAbs y.natAbs
  let v := min x.natAbs y.natAbs
  have swap : (u=x.natAbs ∧ v=y.natAbs) ∨ (u=y.natAbs ∧ v=x.natAbs) := by
    unfold u v
    omega
  have h₁ : v≤u ∧ v≤z.natAbs ∧ u%2=v%2 := by
    rcases ho with h|h <;> rcases swap with h'|h' <;> omega
  have h₂ : (u:ℤ)+v-z.natAbs=t ∨ (u:ℤ)+v-z.natAbs= -t := by
    rcases ho with h|h <;> rcases swap with h'|h' <;> omega
  have h₃ : u^2+v^2+z.natAbs^2+w.natAbs^2=n := by
    have eq : (u:ℤ)^2+(v:ℤ)^2+(z.natAbs:ℤ)^2+(w.natAbs:ℤ)^2=n := by
      rcases swap with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> simp only [Int.natAbs_sq] <;> linarith only [hn]
    exact_mod_cast eq
  refine ⟨e*u,e*v,e*z.natAbs,e*w.natAbs,Nat.mul_le_mul_left e h₁.1,
    Nat.mul_le_mul_left e h₁.2.1,?_,?_,?_⟩
  · rw [Nat.mul_mod, Nat.mul_mod e v, h₁.2.2]
  · obtain ⟨c,hc⟩ := hc
    simp only [Nat.cast_mul]
    rw [← mul_add, ← mul_sub]
    rcases h₂ with h|h
    · exact ⟨c,by rw [h,hc]⟩
    · exact ⟨-c,by rw [h,mul_neg,hc]; ring⟩
  · calc
      _ = e^2*(u^2+v^2+z.natAbs^2+w.natAbs^2) := by ring
      _ = e^2*n := by rw [h₃]

private theorem recover (leg : H1) (n m e : ℕ) (t : ℤ)
    (sum : (m:ℤ)+t^2=3*n)
    (ht : (t=0 ∧ ((n:ℤ)%4=0 ∨ (n:ℤ)%4=1)) ∨ (t=1 ∧ ((n:ℤ)%4=0 ∨ (n:ℤ)%4=3)) ∨
      (t=2 ∧ (n:ℤ)%4=1)) (hc : ∃ c : ℤ, (e:ℤ)*t=c^3)
    (ok : ¬ ∃ r k : ℕ, m = 4^r * (8*k+7)) : ∃ a b c d, P (e^2*n) a b c d := by
  obtain ⟨a,b,c,h⟩ := leg m ok
  have ht' : t=0 ∨ t=1 ∨ t=2 := by omega
  obtain ⟨x,y,z,w,hs,hn⟩ := OrderedCube282091.inverse (n:=(n:ℤ)) ht' ⟨a,b,c,by rw [h,sum]⟩
  obtain ⟨p,q,r⟩ := parities ht hs hn
  have signs : ((0≤x ∧ 0≤y ∧ z≤0) ∨ (x≤0 ∧ y≤0 ∧ 0≤z)) ∨
      ((0≤x ∧ 0≤z ∧ y≤0) ∨ (x≤0 ∧ z≤0 ∧ 0≤y)) ∨
      ((0≤y ∧ 0≤z ∧ x≤0) ∨ (y≤0 ∧ z≤0 ∧ 0≤x)) := by omega
  rcases signs with h₁|h₂|h₃
  · exact ordered hn hs ht' p r h₁ hc
  · exact ordered (w:=w) (by linarith) (by omega) ht' (p.trans q) r h₂ hc
  · exact ordered (w:=w) (by linarith) (by omega) ht' q (by omega) h₃ hc

private theorem good_three {m : ℕ} (hm : m%8=3) : ¬ ∃ r k : ℕ, m = 4^r * (8*k+7) := by
  rintro ⟨_|r,k,h⟩
  · simp only [pow_zero,one_mul] at h
    omega
  · rw [pow_succ', mul_assoc] at h
    omega

private theorem scale {n : ℕ} (h : ∃ a b c d, P n a b c d) : ∃ a b c d, P (64*n) a b c d := by
  obtain ⟨x,y,z,w,hx,hz,_,⟨t,ht⟩,hn⟩ := h
  refine ⟨8*x,8*y,8*z,8*w,by omega,by omega,by omega,⟨2*t,?_⟩,?_⟩
  · push_cast
    calc
      _ = 8*((x:ℤ)+y-z) := by ring
      _ = _ := by rw [ht]; ring
  · rw [← hn]
    ring

private theorem unit_sum (leg : H1) {n : ℕ} (hn : 0<n)
    (h : n%4=0 ∨ n%4=3) (ok : ¬ ∃ r k : ℕ, 3*n-1 = 4^r * (8*k+7)) :
    ∃ a b c d, P n a b c d := by
  simpa only [one_pow, one_mul] using
    recover leg n (3*n-1) 1 1 (by norm_num; omega) (by omega) ⟨1,by norm_num⟩ ok

/-- A failure of the three-square test for 3n forces the exact 2-adic order.
Before the next descent by 64 the only troublesome orders are 2 and 4.
Use a unit signed sum for order 2 and a doubled signed sum on n/16 for order 4. -/
private theorem descend (leg : H1) (mixed : H2) (obstructed : H3) (n : ℕ) :
    ∃ a b c d, P n a b c d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      exact ⟨0,0,0,0,le_rfl,le_rfl,rfl,⟨0,by norm_num⟩,rfl⟩
    by_cases hd : n%64=0
    · have eq : 64*(n/64)=n := by omega
      rw [← eq]
      exact scale (ih (n/64) (by omega))
    by_cases hm : n%4=2 ∨ n%8=5
    · exact mixed n hm
    by_cases h₃ : n%4=3
    · by_cases bad : ∃ r k : ℕ, 3*n-1 = 4^r * (8*k+7)
      · exact obstructed n h₃ bad
      exact unit_sum leg (by omega) (Or.inr h₃) bad
    by_cases bad : ∃ r k : ℕ, 3*n = 4^r * (8*k+7)
    · obtain ⟨r,k,eq⟩ := bad
      match r with
      | 0 =>
        norm_num at eq
        omega
      | 1 =>
        norm_num at eq
        exact unit_sum leg (by omega) (by omega) (good_three (by omega))
      | 2 =>
        norm_num at eq
        let u := n/16
        have hu : n=16*u ∧ u%8=5 := by unfold u; omega
        have h := recover leg u (3*u-4) 4 2 (by norm_num; omega) (by omega)
          ⟨2,by norm_num⟩ (good_three (by omega))
        rw [hu.1]
        exact h
      | r+3 =>
        rw [pow_add, mul_comm (4^r), mul_assoc] at eq
        norm_num at eq
        omega
    simpa only [one_pow, one_mul] using
      recover leg n (3*n) 1 0 (by simp) (by omega) ⟨0,by simp⟩ bad

private theorem bounded (n : ℕ) :
    Set.Finite {t : ℕ×ℕ×ℕ×ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  let B := {j : ℕ | j<n+1}
  have finite : B.Finite := Set.finite_lt_nat _
  apply (finite.prod (finite.prod (finite.prod finite))).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,_,_,eq⟩
  change x<n+1 ∧ y<n+1 ∧ z<n+1 ∧ w<n+1
  have hx : x≤x^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) x
  have hy : y≤y^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) y
  have hz : z≤z^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) z
  have hw : w≤w^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) w
  change x^2+y^2+z^2+w^2=n at eq
  omega

theorem main : H1 → H2 → H3 → ∀ n : ℕ, 0 < a n := by
  intro leg mixed obstructed n
  obtain ⟨x,y,z,w,h⟩ := descend leg mixed obstructed n
  exact (Set.ncard_pos (bounded n)).mpr ⟨(x,y,z,w),h⟩

end CountCube282091

/-! ## Integer certificate data in little-endian bit fields -/

namespace CubeWalk
def t0 : Table := ⟨118,10,0x7d9d2ce8fa2c88e1a84608a1a7d5ad62565ce4f9354b1aa48d984217d1ac62164ce0f8350b0aa08c980207cd63cdcafa9c1f7c962cd8aea981e7bda760d5fcccf333caba8c8796c1b7b9a66095ecc8f2338aaa88869681a7b55dcc4a9a84197b15ccc0a8a80187a1c45f158a705c950380520c79d57caca3a6c1379956ca8a2a681278551c949da540d78150c909ca500c76806⟩
def d0 : Batch := ⟨⟨1,1,0,0⟩,
  0,
  0x20b582d20b382ca0b1000000082c20af82ba0ad000000000020ac82ae0aa0000000000000082a60a80000000000000000020a700000000000000000000000020a682960a4828e0a2000000082860a0827e09e0000000000209d827209b00000000000000826a0990000000000000000020980000000000000000000000002097825a09582520930000000824a091824208f0000000000208e823608c00000000000000822e08a0000000000000000020890000000000000000000000002088821e08682160840000000820e08282060800000000000207f81fa07d0000000000000081f207b00000000000000000207a0000000000000000000000000073019c05b014404b0000000010c03700b402700000000002079005c01100000000000000002c005000000000000000002078000000000000000000000000086921a2077219c86600000002194864218c86200000000002076218486000000000000000217c85e00000000000000000085d000000000000000000000000207581d207381ca071000000081c206f81ba06d0000000000206c81ae06a0000000000000081a60680000000000000000020670000000000000000000000002066217085b216885900000008194858215c8560000000000085521508530000000000000021488510000000000000000008500000000000000000000000002064018c057013c049000000000fc03300ac0250000000000001f005400f00000000000000002400300000000000000000206300000000000000000000000020628186060817e05e0000000817605c816e05a00000000002059816205700000000000000815a05500000000000000000205400000000000000000000000020530184055814a051000000000f4031814084f0000000000001d213a04f00000000000000813a04d00000000000000000204c000000000000000000000000204b213604a81260480000000213084b212884900000000000848211c84600000000000000811e046000000000000000002045000000000000000000000000006c8110845810e0420000000810604080fe03e0000000000001a80f603c0000000000000080ee03a000000000000000002039000000000000000000000000007501ac05f014c04d0000000011c03b00bc0290000000000002300640130000000000000000340070000000000000000000010000000000000000000000000074211084321088410000000210083f20f883d0000000000002220f083b0000000000000020e8839000000000000000000838000000000000000000000000083701a805e20da0380000000011803a80de0360000000000203580d20330000000000000080c8835000000000000000000834000000000000000000000000083301a405d20c88310000000011403920c082f0000000000002120b882d0000000000000020b082b00000000000000000082a000000000000000000000000082901a005c014804c0000000011003800b8028000000000000200060012000000000000000030006000000000000000000828000000000000000000000000203180c202f80ba02d000000080b202b80aa02900000000002028809e0260000000000000080960240000000000000000020230000000000000000000000000827209882520908230000000808882280860200000000000201f807a01d00000000000000208482000000000000000000201c0000000000000000000000000072019805a207e01b00000000108036806a01900000000002018805e01600000000000000805481e00000000000000000201400000000000000000000000020130194059804a01100000000104035804081d0000000000081c206e00f00000000000000803a00d00000000000000000200c00000000000000000000000000710190058014004a0000000010003400b00260000000000081a0058010000000000000000028004000000000000000000819000000000000000000000000007001880562060817000000000f8032205881500000000000814204c81200000000000000204481000000000000000000080f000000000000000000000000006f802e00a80260080000000203a007801a0050000000000001e801200300000000000000800a001000000000000000002000000000000000000000000000006e203480c202c80a00000002024808201c8060000000000001c201480400000000000000200c802000000000000000000801000000000000000000000000006d01800540138048000000000f003000a80240000000000001b005000e000000000000000020002000000000000000000000000000000000000000000,
  0x120028810002810a000840a00201100020510002810a000840a002010a000840a002010a000840a002010a00201120008412042840a002010a0008412000840a002010a0008412042080a002010a000840a002010a000840a0008412042861204305120020112002841200201120038112002011200284120008412000871204105120020112002810a000840a00201100020512002010a000840a002010a000840a002010a000840a002010a00201120818412002031200184120820312002050a002010a000840a002010a000840a002010a000840a002010a000840a00084120040412000881004284100008510042051000085100008610000851000301100028110002071000384100428210081851004105120040512004010a000840a002010a000840a0020110002050a000840a002010a000840a002010a002011000184120008412042840a002010a00084100008412000840a002010a000840a002010a000840a002010a000840a00084,
  0x100800a0c1040600085000c20002140050208184001408002100050204104001408002101050600084000c2800210004020030302101000c0c0040200303001808206101060600084000c30104100050208184001408002100050204104001408002101050600084000c2800210004020030302101000c0c0040200303001808206101060600084000c30104100050200084041418002100030a0008400100800c0c084040030300100800c0c0060208184041818002100030c0410400100800c0c084040030300100800c0c0060208184041818002100030c04104001808206101060600084000c3010410004140028108145000e18001081028a001850008140010a1848700042800c240010c0448502242800c1c0010a1448600143000c040860a0030100042800c040060a0028102143000a040010c002810c2838008140010a18487000428514180010c0048100242800c1c0010a0030900143000c040860a0030100042800c040060a0028102143000a040010c002810004301101400112003070004286121c0050c0030102182800c040010a0030100182800a040850c0028100043000a040050c0030102182800c040010a0030100182800a040850c0028100043000a040060a0028102143000a040010c00281000438010180040a184070c203800c040070c0040400044000e0408710002010c1c4000804005081838b082c3800804001080020700042010e10001080038100043800e100010e04207000438008040070c0040400202000e042080e002010c1c4000804005080038b021c4000804001080020700042010e10001080038100043800e100010e042070004380080430714002010014200160420516002010004200081c001080438400042000e040010e003840004381081c0010e002010004200081c001080438400042000e040010e003840004381081c0010e0020100043800e100010e04207000438008040040208189041018002240030804109002008206100880400084002008104100080200084022010002100080200084001008206140840400085001008104140850408184021410002100850404104002008206101080600084000c401041000802000840420180021000310000840010082061408404000850010081041408504081840214100021008504041040024080021000902000840024080021000402081850210100021400402041050214102061008504000840214101041000402081850210100021400402041050214102061008504000840214101041008504081840214100021008504041040a284800a24001120050500044851424009140050102104801404001120050102145800804001100428b082c280080400514002010028204141420a1600201002008206100880400084002008104100040208189041018002240030804109000c20206241040600089000c201042400502002030414180080c0030a0020300100800a0c1040600085000c20002140040200483041018002240030800089000c200120c1040600089000c200022400502002030414180080c0030a0020300100800a0c1040600085000c200021400308081880410180022000308041080014080080c1050600203000c280080c00402002830410180021400308000850014080080c1050600203000c280080c004020028304101800214003080008500100800a0c1040600085000c200021428a1600281001458014040011610585001050012040010a0020a00042040a2800416004040004404102c20816002010004400102c0011000584000440016040040200283041018002140030800085001408206100050200084001408104100050200084041418002100030a0008400100800c0c084040030300100800c0c0060208184041818002100030c04104001408206100050200084001408104100050200084041418002100030a0008400100800c0c084040030300100800c0c0060208184041818002100030c04104001408002101050600084000c2800210004020030302101000c0c0040200303001808206101060600084000c3010410004020030302101000c0c0040200303001808206101060600084000c30104100060208184041818002100030c041040a184800a04005120038600042050c240050c0030102182800c040010a0030100182800a040850c0028100043000a040050c0030102182800c040010a0030100182800a040850c0028100043000a040050c0030102182800c040010a0030100182800a040850c0028100043000a040060a0028102143000a040010c00281000438010180040a184070c203800c04307100020100142010e242090e002010004200081c001080438400042000e040010e003840004381081c0010e002010004200081c001080438400042000e040010e003840004381081c0010e0020100043800e100010e04207000438008040080208184022010002100080204104001008206140840400085001008104140850408184021410002100850404104002008206101080600084000c401041000802000840420180021000310000840010082061408404000850010081041408504081840214100021008504041040010082061408404000850010081041408504081840214100021008504041040010082061408404000850010081041408504081840214100021008504041040214102061008504000840214101041000402002830410180021400308000850014080080c1050600203000c280080c0040200283041018002140030800085000c20206201040600088000c201042000502002030414180080c0030a0020300100800a0c1040600085000c200021400502002030414180080c0030a0020300100800a0c1040600085000c20002140050208184001408002100050204104001408002101050600084000c2800210004020030302101000c0c0040200303001808206101060600084000c30104100050208184001408002100050204104001408002101050600084000c2800210004020030302101000c0c0040200303001808206101060600084000c30104100050200084041418002100030a0008400100800c0c084040030300100800c0c0060208184041818002100030c0410400100800c0c084040030300100800c0c0060208184041818002100030c04104001808206101060600084000c3010410006100020500042800c200010a1440600143000c040860a0030100042800c040060a0028102143000a040010c0028100043000e2400112003070004286121c0050c0030102182800c040010a0030100182800a040850c0028100043000a040060a0028102143000a040010c0028100043800e100010e0420700043800804001080020700042010e10001080038100043800e100010e042070004380080400710002010014204101c2080e002010004200081c001080438400042000e040010e003840004381081c0010e002010004200081c001080438400042000e040010e003840004381081c0010e00201001008206201040600403000c20206200040208185021010002140040204105021410206100850400084021410104100040208185021010002140040204105021410206100850400084021410104100040208185021010002140040204105021410206100850400084021410104100850408184021410002100850404104001008206201040600403000c202062000308081880410180100c00308081880014080080c1050600203000c280080c0040200283041018002140030800085000c20206201040600088000c201042000502002030414180080c0030a0020300100800a0c1040600085000c200021400502002030414180080c0030a0020300100800a0c1040600085000c200021400502002030414180080c0030a0020300100800a0c1040600085000c20002140040200283041018002140030800085⟩
def t1 : Table := ⟨268,22,0x7a2cea54b3a7bece5e6b382c6cddac3377d6cdda633679ecd9653317b5ca8a9b2acdac95f2b25588c95dab24570c90aa2a6035a8c206a2031a84d52a1069a815e6a033ca801f69c019a6caf29b065a6aa169a2a4a696269507aa55e6a60030981e0a5a048969eca547a17d9e89f60507da549f67be7d5e75f579a7d1f55f4ce67cd641f32c67cdf59f33567cde65f32ad7c9e79f2a887c95e1f27bd7ca5a9ef7857bdee9efc927b9f45ee7827b9f49edce27b6609ed6b47b5651ed7817b4b09eda8c7b0aa5ec69c7b3259ec7867b15f1ec7b97b1f35e87b27a1da1e876979df31e7cea79df69e77b479b315e62a5799ed9e67b5799f25e1cda785f29e12ba785f21e176a781ec1e07d9781ec5da748769f61dacde769f39da2be768a85da710749635c4572711da1c40346b40c1aca6c69caa9a778269a9a1a679d624cf9892ae62695189034624b158879a6200c18804c60caa98378560cb058278260b24982048609511655405908c1632185895715f5585788d15d21c57006557cdc55caf15774a55c1955657655aa65515895441e951cd8545d255001a540a8150a713e8144fa04d3e5e10f90353cde70f304d357250d5595353240d479c33de60ce2742c49c0b06202bd820ae28c2aca20aa6242a5830a811a28d630a376928ded4a2a8428b318a22a6288ae49d7ca2744649ca802715c09c76a2701348da6d2355f88d7842356548c04a231e008c03521d5e88779c21dac4865912180c886ca8219e60860e0118af4382a20e00603805108a9c4227a00881482204d0869b42106e084214203e50801282004907e9a41f2c007c2181fce007d6581f35007cf341ea8d0781b41e2a80795f41e04e078ce01e03506c1a81b0810680c81a031067390192c406564819082065a64185790600d818a890601a4182ac060188140180501f41401904c1f01308a04d5d412a850481941206604819012a9a0341e40d58a0341e80d0780342240c3e90300680c0600315c406a810181840607e0196380611801822006⟩
def d1 : Batch := ⟨⟨101,401,0x20001000200000000000000000006000a0000000000000000000100000000000000000000000100000000000000000001000500010000000000010000000000000000000000010000000200000001000000000002000000000000000000000001000000010001000200030000000000000000000200020005000000020003000000000005000000000000000000000001000100040001000000070001000000000003000100020001000100000000000100010001000000000000000000000001000000000000,0x1f07ffffffff0000007fe0003ff0ffe2ffc0008000ffc00003e1fffff003e007fff00020f83ff00400f801f07fe00002007c200000007c1ff83e00001f07fff07c00ffc1f00000ffc00ffc3ff83ffffc1f003e0ffc1ff83ff07c1ffffffffc3fffc00fffffffc3ff801f07c1fffc01ffffffffe0ffc1f0fffff83e0ffc00003e0f80000001f003ff000000000007c00003fff801f00000f83e007fe10000000000ffc1ff801f0041ffffe0fffff07c1f07c1fffc1f07fff0fc1ffffffffc1f07fff07c1f07fe0fffe0ffc1f07fffffc1ff843ff83ffffc00fffe1ffc2017c3f0fc01f802107c00ffc22f87ffffffff83e0fffe00fc3fffffffffe0⟩,
  0xada0a01a0ad00a01a0ac60a01a0abc0a01a0ab20a01a0aa80a01a0a9e0a01a0a940a01a0a8a0a01a0a800a01a0a760a01a0a6c0a01a0a620a01a0a580a01a0a4e0a01a0a440a01a0a3a0a01a0a300a01a0a260a01a0a1c0a01a0a120a01a0a080a01a09fe0a01a09f40a01a09ea0a01a09e00a01a09d60a01a09cc0a01a09c20a01a09b80a01a09ac0c03c09a60601409a00600809940c03c098e06014098806008097c0c03c09760601409700600809640c03c095e06014095806008094c0c03c09460601409400600809340c03c092e06014092806008091c0c03c09160601409100600809040c03c08fe0601408f80600808ec0c03c08e60601408e00600808d40c03c08ce0601408c80600808bc0c03c08b60601408b00600808a40c03c089e0601408980600808920600e08860c060088006002087a0600e086e0c06008680600208620600e08560c060085006002084a0600e083e0c06008380600208320600e08260c060082006002081a0600e080e0c06008080600208020600e07f60c06007f00600207ea0600e07de0c06007d80600207d20600e07c60c06007c00600207ba0600e07ae0c06007a80600207a20600e07960c060079006002078a0600e077e0c060077806002076c0c06007660600e075a0c054074e0c06007480600e073c0c05407300c060072a0600e071e0c05407120c060070c0600e07000c05406f40c06006ee0600e06e20c05406d60c06006d00600e06c40c05406be0601406b20c03c06a60c03006a00601406940c03c06880c03006820601406760c03c066a0c03006640601406580c03c064c0c030064606014063a0c03c062e0c030062806014061c0c03c06100c03006040c03005fe0600805f80601405ec0c03005e60600805e00601405d40c03005ce0600805c80601405bc0c03005b60600805b00601405a40c030059e06008059806014058c0c03005860600805800601405740c030056e06008056806014055c0c03005560600805500601405440c030053e06008053806014052c0c03005260600805200601405140c030050e0600805080601404fc0c03004f60600804f00601404ea0600204de0c05404d80600e04d20600204c60c05404c00600e04ba0600204ae0c05404a80600e04a20600204960c05404900600e048a06002047e0c05404780600e04720600204660c05404600600e045a06002044e0c05404480600e04420600204360c05404300600e042a06002041e0c05404180600e04120600204060c05404000600e03fa0600203ee0c05403e80600e03e20600203d60c05403d00600e03c40c05403be0600203b20c06003a60c05403a00600203940c06003880c05403820600203760c060036a0c05403640600203580c060034c0c054034606002033a0c060032e0c054032806002031c0c060031606008030a0c03002fe0c03c02f80600802ec0c03002e00c03c02da0600802ce0c03002c20c03c02bc0600802b00c03002a40c03c029e0600802920c03002860c03c02800600802740c03002680c03c026206024025c0604e025a02000025406024024e0604e024c0200002460602402400604e023e0200002380602402320604e023002000022a0602402240604e022202000021c0602402160604e021402000020e0602402080604e02060200002000602401fa0604e01f80200001f20602401ec0604e01ea0200001e40602401de0604e01dc0200001d20a06c01d00200001ca0604e01c00a06c01be0200001b80604e01ae0a06c01ac0200001a60604e019c0a06c019a0200001940604e018a0a06c01880200001820604e01780a06c01760200001700604e016a0602a01640602a015e0602a01580602a01520602a014c0602a01460602a01400602a013a0602a01340602a012e0602a01280602a01220602a011c0602a01160602a01100602a010a0602a01040602a00fe0604800f80604800f20604800ec0604800e60604800e00604800da0604800d40604800ce0604800c80604800c20604800bc0604800b60604800b00604800aa0604800a406048009e06048009806048009602000008c0a06c008606024008402000007a0a06c00740602400720200000680a06c00620602400600200000560a06c005006024004e0200000440a06c003e06024003c0200000320a06c002c0602400260604e00200602400160a06c00100604e000a0602400000a06c,
  0x3910af42b90ad42b10ab03890aa42a60fc03950a8429d0a642950a4428d0a242850a0427d09e427509c83ee0fa426d09a038d0994261097425909542510934249091424108f423908d423108b42290894221087421908542100a3420d082420508041fd07e41f60f9042d07c41ed07a41e5078042907741da0f841d507441cd07241c507041bd06e41b506c41ad06a41a5068419e0f7419906583d9064418d0624185060417d05e417505c416d05a4165058415d05601d60f5415505401d105383d10524145050413d04e413504c412e0f341290494121047411904541110434109041410103f40f903d40f103b40e903940e103740d903540d103340ca0f240c503040bd02e40b502c40ad02a40a5028409d0264095024408d0224085020407d01e407501c406d01a4065018405d0164055014404d01240460f1404100f403900d40320f0402d00a4025008401d006401500483bd003400900183b900083b4fff83b0ffe3ff60eb83aa0e93ff20e83fecffa3fe4ff83fdcff63fd4ff43fccff23fc4ff03fbcfee3fb4fec3facfea3fa4fe83f9cfe63f94fe43f8e0e73f880453f84fe03f7cfde3f74fdc3f6cfda3f64fd800f8fd73f58fd53f50fd301020e63f48fd10104fd000fcfcf3f38fcd3f30fcb8394fca3f260e4838cfc83f1cfc63f14fc48388fc33f08fc13f00fbf3ef8fbd3ef0fbb3ee8fb93ee20e13ede0e03eda0df837a0dd3ed4fb483720db0384fb33ec8fb13ec0faf3eb8fad3eb0fab3ea8fa90380fa83e9cfa63e94fa43e8cfa23e84fa03e7cf9e8368f9d3e70f9b8364f9a8360f993e60f973e58f953e50f933e48f913e40f8f3e3a0d73e34f8c835809f3e2cf8a3e24f882000f8702600973e18f853e10f830264f823e04f803dfcf7e3df4f7c3decf7a02580953de4f783ddcf763dd60d53dd0f733dc8f713dc0f6f3db8f6d3db0f6b3da8f693da008a3d9cf668350f650424f643d8cf623d84f603d7cf5e3d74f5c3d6cf5a3d64f58834cf573d58f553d50f533d48f513d40f4f3d38f4d3d30f4b3d28f493d20f478348f463d14f443d0cf423d04f40834407301c8f3f8340f3e3cf4f3c3cee0cf8338f3a3ce4f383cdcf363cd4f343cccf323cc60cd3cc0f2f833006f832cf2e01ba0ca3cb4f2c3cacf2a3ca4f283c9cf263c94f243c8cf223c84f203c7cf1e3c74f1c3c6cf1a3c64f1883240693c5cf163c54f143c4cf123c460c83c40f0f3c38f0d3c30f0b3c28f093c20f073c18f053c120c73c0cf028318f013c00eff3bf80523bf4efc3becefa3be4ef83bdcef63bd4ef43bccef2014c0540144ef18314ef03bbceee3bb4eec3baceea8310ee9830c8003ba0ee73b98ee52000ee420020c23b8cee23b84ee03b7cede3b74edc3b6ceda3b64ed83b5ced63b54ed48304ed33b4803b3b44ed03b3cece00f003d3b34ecc3b2ceca3b24ec8037cec73b18ec53b10ec30378ec23b04ec03afcebe3af4ebc3aeceba3ae4eb83adceb63ad4eb43acceb28300eb182fceb03abceae3ab4eac3aaceaa3aa4ea882f8ea73a98ea53a90ea33a8a0bd3a84ea082f009e024ce9f82ece9e3a74e9c3a6ce9a3a64e983a5ce963a540943a50e933a48e913a40e8f3a38e8d82e80923a30e8b3a28e893a20e873a18e853a10e833a08e8182e4e8039fce7e39f4e7c39ec08939e8e7982e0e780420e7739d8e7539d0e7339c8e7182dce7039bce6e39b4e6c39ace6a82d8e6939a0e6782d60b43998e653990e633988e613980800397e0b339788003974e5c396ce5a82c8e593960e573958e553950e533948e513940e4f3938e4d3930e4b3928e49392006d391ce463914e4482c4e433908e4182c0e4001b20af38fce3e2000e3d38f0e3b38e8e3938e0e3738d8e3538d0e3338c8e3138c0e2f38b8e2d38b0e2b82b806838a8e2938a0e273898e2582b4e24388ce223884e20387ce1e3874e1c386ce1a3864e18385ce163854e14384ce123844e10383ce0e383404f3830e0b38280503824e08381ce062000e053810e030138e0282b0e013800dff03a8dfe82acdfd37f0dfb82a8dfa37e4df882a4df737d8df537d0df337c8df137c0def37b8ded82a00e937b0deb37a8de937a0038379cde63794de4378c0393788de13780ddf377803a3774ddc376cdda3764dd80368dd73758dd50374dd403640db374cdd23744dd00360dcf3738dcd3730dcb372a0a737240dc3720dc73718dc53710dc33708dc13700dbf36f8dbd36f0dbb36e8db936e0db736d8db536d0db336c8db136c0daf36b8dad36b0dab36a8da98298da8369c0883698da50414da4368cda28294da182901073680d9f3678d9d3670d9b828e0a23668d99366010682860a0365cd963654d94364cd92827cd913640d8f3638d8d3630d8b3628d893620d873618d853610d833608d813600d7f35fa09e019cd7d35f0d7b35e8d7935e0d778274d7635d4d7435ccd7235c609c35c0d6f35b8d6d35b0d6b35a8d6935a0d67359a09b3594d64358cd62826a099826209735860963580d5f3578d5d3570032356cd5a3564d582000d5735580343554d54354cd5200d80373544d50353cd4e00ccd4d00c40353530d4b3528d490358d488254d473518d45034cd44350cd422000d4135000d734fcd3e34f4d3c34ee09434e80d434e4d3834dcd360354d3534d0d3334c8d3134c0d2f824cd2e34b4d2c34acd2a34a4d288248d273498d253490d233488d213480d1f347a0918240d1d3470087346cd1a040cd193460d173458d153450d133448d113440d0f3438d0d3430d0b823cd0a3424104823a08d3420d073418d058230d04340cd023404d0033fccfe33f4cfc33eccfa33e4cf833dccf633d4cf433cccf233c4cf033be08b0198cee33b4cec33accea33a4ce8339cce63394ce4338cce28228ce13382089337e0883378cdd3370cdb821ccda3364cd8335ccd63354cd4334e08682140fa334a0843344cd0333ccce3334ccc332c02b332a083332402c3320030331ccc600bccc5331002e330ccc23304cc032fccbe00a802d32f4cbc32eccba0340cb932e0cb732d8cb532d0cb332c8cb10348cb00344caf32b8cad32b0cab32a8ca932a0ca73298ca53290ca33288ca18208ca0327c09c3278c9d8204c9c326cc9a3264c98325cc9632560803250c93027607f3248c913240c8f2000c8e32340903230c8b3228c89023cc88321cc863214c84320cc823204c8081f809131fcc7e31f4c7c31ecc7a31e4c7831dcc7631d4c7431ccc7231c4c7031bc80031b808631b4c6c81f4c6b31a8c6931a0c673198c653190c633188c613180c5f3178c5d81f0c5c316cc5a3164c58315cc563154c54314cc523144c50313cc4e3134c4c81ecc4b312a07a3124c48311cc4681e407101c0c4581e0c44310cc4231060773100c3f30f8c3d30f0c3b30e8c3930e0c3730d8c3530d0c3381da07501acc3281d207330c4c3030be07230b8c2d30b0c2b30a8c2930a0c273098c253090c233088c213080c1f3078c1d81c40653070c1b3068c193060c17305a0703054c14304e06f3048c113040c0f3038c0d30300f9302e06e3028c0981b4c08301cc06301404c3010c033008c013000bff2ff8bfd2ff0bfb2fe8bf981b004d012cbf881acbf72fd8bf52fd0bf32fc8bf181a8bf081a48002fbcbee2fb4bec2000beb2fa8be92fa0be72f98be52f90be32f88be12f80bdf2f78bdd2f70bdb2f68bd92f60bd72f580282f54bd42f4cbd22f440292f40bcf2f38bcd2f30bcb0334bca033cbc92f20bc70338bc62f14bc481a0bc32f08bc12f00bbf2ef8bbd2ef0bbb2ee8bb92ee0bb7026cbb6819e0662ed4bb42eccbb22ec4bb02ebe0658190bae2eb60632eb0bab2eaa0622ea4ba8026a0610234ba70230ba62e94ba42e8cba22e84ba02e7cb9e2e7408e2e70b9b2e68b992e60b972e58b95818008b2e50b932e48b912e40b8f2e38b8d2e30b8b2e28b892e20b872e18b852e10b832e080852e04b80817cb7f2df8b7d2df0b7b2de8b792de0b772dd8b752dd0b732dc8b712dc0b6f8178b6e2db4b6c817605c2dacb6a2da605b2da0b6720008002d9a05a2d948002d90b632d88b618164b602d7cb5e2d74b5c2d6cb5a2d64b582d5cb562d54b542d4cb522d460582d40b4f2d38b4d2d30b4b815cb4a2d24b4801a8b47815a0552d18b452d10b432d08b412d00b3f2cf8b3d2cf0b3b2ce8b392ce0b372cd8b358150b342cccb32814c0642cc4b302cbcb2e2cb4b2c8148b2b2ca8b292ca0b272c98b252c90b232c88b212c800f82c7cb1e2c74b1c2c6cb1a2c64b182c5cb162c540482c5004a2c4c0492c48b112c40b0f2000b0e2c34b0c0118b0b011cb0a2c24b0803a0b078144b062c14b042c0cb022c04b008140aff2bf8afd2bf0afb2be8af92be0af72bd8af5813c0e72bd0af32bc8af12bc00262bbcaee2bb4aec2bacaea2ba4ae82b9cae62b940272b90ae32b88ae12b80adf0330ade2b74adc032cadb81380c62b68ad90328ad8031cad72b58ad52b50ad32b480c92b440c82b40acf2b38acd2b30acb2b28ac92b20ac72b18ac52b10ac32b08ac12b00abf2af8abd2af0abb2ae8ab92ae0ab72ad8ab52ad0ab32ac8ab18134ab02abc0842ab8aad2ab0aab2aa8aa98130aa8812e04a2a9caa62a94aa42a8caa28124aa12a80a9f2a7a048811c1022a74a9c2a6ca9a2a64a988118a972a5a0452a54a942a4ca922a44a902a3ca8e2a34a8c2a2ca8a8110a892a20a872a1a043018ca852a10a832a08a812a00a7f8108a7e29f4a7c29eca7a29e604129e0a7729d8a7529d0a7329c8a7129c0a6f29b80f729b4a6c29aca6a8100a6903da03f29a203e299ca662994a64298c0222988a612980a5f2000a5e29740212970a5b2968a5980f40252960a572958a550090a5480f0023294ca5280eca510304a500308a4f2938a4d02fca4c292ca4a2000a4929200c4291ca462914a44290c0c329080c02904a4028fca3e0314a3d28f0a3b28e8a3928e0a3728d8a3528d0a3328c8a3128c0a2f28b8a2d28b0a2b28a8a2928a0a272898a25289203a80e4a2328880832884a2080e0a1f2878a1d2870a1b2868a192860a172000a1628560372850a1380d8a12284603580d20332840a0f2838a0d80c8a0c80c4a0b2828a092820a072818a052810a032808a0180c0a0027fe02f27f89fd27f09fb27ea02e01889f927e09f727d89f527d09f327c89f127c202d27bc9ee80b09ed27b202b27ac0f427a89e927a09e780a89e627940f527909e327889e1278202903ce028277e02727789dd27709db27689d9276001e275c020275801f27549d4274c9d200749d1274001c273c9ce27349cc272c9ca809801b27249c8271c9c602f49c527109c327089c102f89c080949bf26f89bd02f09bc26ec0a126e89b926e09b726d80a226d49b420009b302809b220009b126c09af26b89ad26b09ab26a89a926a09a726989a526909a326889a1268099f267899d267099b26688002664998265c996265499480909932648991264098f26380f2263498c262c98a808c8002624988261c9862614984260c9822604800039898025fc97e25f497c25ec97a808897925e097725d897525d0973200004325c897125c096f25b804425b496c25ac04225a896925a0967808401a2598965259096325880182584019258095f257895d257095b256880025649588080957200095602e095502e495420009532548951254201f02ec94f02e894e253494c252c94a252407f2520947251894525109432508941250008224fc93e020408024f493c24ec93a807893924e0937807480024d8935200093424cc93224c493024bc92e24b492c807092b24a8929200006124a0927017c926249406024909232488921248091f247a01b247491c246c91a806891924600f1245c91680640f02454914244c9122444910243c90e243490c005490b24280172424908241c906241401602d0904240c902240490002cc8ff02d80b523f88fd02dc8fc23ec8fa23e48f823dc07d23d88f523d08f323c88f123c08ef806007e23b88ed23b08eb23a88e923a08e7805c10023988e504048e4805a015238c8e223848e0237c8de23748dc236c8da017005b23648d801788d7805201323588d523508d323488d101748d0233c8ce23348cc804a011232e01023288c903b80ef23208c723180ed23148c4230c8c223048c0803c01122fc01422f88bd004c01222f08bb22e88b922e001002c08b702c40af22d88b502c88b480388b322c88b102b88b022bc8ae22b48ac22ae00d22a88a9803007a22a007b229c8a601f08a520008a401e48a322888a103f88a003fe00b227c89e802889d802489c226c89a22640fd22608972258895016489480208932248891224088f223805a223488c222c88a2224888221c8862216007221088380180eb22080ec2204880801487f21f887d21f087b21e887921e000d21dc876003c00c21d487421cc87221c400e21c086f21b886d21b000b02b486b02ac86a21a4868219c8662194864218c86202b0861218085f217885d2170077216c0782168859216085721588552150800214c8522144076214084f03f084e801084d800c84c212c84a2124848211c84621140fb211084380088420154841210083f20f883d20f083b20e805820e483820dc05620d8835015c83420cc80020c880020c483020bc82e20b482c20ae00120a882920a0800209c82620940082090823208800920848008000820002881f207881d2070800206c007029881a029c0a5206481802a881720000a4205881502a00a920508132048811204080f20388002034002203080b2000003202800620248080014004201c8062014804200c80220000010000801,
  0x18000842000084180008418000842000084200008418000841a0008422000851a000841a000841a00084220008522000851a000841a0008422006012200801280428c2a00094200428c1a10605220060118000842a00084180008420000842000084180008418000841800084200008418000841a0008420000851a000842200085220008522000851a000841a00084220008520000851a002841a002842200090220009028000841a002842800084280008418000842000084180008418000842000084200008418000842a004811a0008422000851a000841a000841a00084220008522000851a000841a000842200481220048128042892804289280428920042891a10505220048118000842a00084180008420000842000084180008418000841800084200008418000841a0008422002811a000842a004811a000841a000842200281181c409200020520002052000205280008422004042800084280008428004011800084200008418000841800084200008428004012000084180008428004012a004811a0008422000851a000841a000841a00084220008522000851a000841a00084220040122004011a00208280420828042081a002081a002081800409220040118000842a00084180008420000842000084180008418000841800084200008418000841a0008420000851a000842200085220008522000851a000841a00084220008520000851a0028418004851a002842200404220040428000841a0028428000842800084200008418000841a002051800084180008420000841a00205180008420000841a000842a081841a000842a0818418004041a000841a000842a081841800084180008418000841800084200020118002011a00205180020118002012a0040120002011a002051800201200020122002811a0020120002011a002011a002011a002012a0020520002011a002011a00201220020122002012804804180040418004042804908180040422002011800201200020118002012800401280040118002011800201180020118002011a0020122002811a002012a004811a002011a0020122002811a0060422000901a006041a00604280008d2200090280008c18002012000201180020118002012000201200020118002011a042891a0020118044881a002012200281220028122002811a002011a0020122002811a082831a082831a082831a082832200281220028118002012a0028118002012a002812a0028118002011800201220028118002011a002012a000892a000891a002011a002012a00201200020122000892200089200020120002012a002812a00281180020118002012800091180020118002012a0028118002011a00201180c2841a002011a00201180c28428002011a002011a002011a002012a000852000085200008518000841800084180008418000842a0008518000841a000842a000842a000841a000841a0008420000842a00a01200008420000841800084180008418000842a0008518000841800084180008420000882200084180008420000881a0008418002081a000841a00084180020818002082000084200008420000842a000942200281220028118002012a0028118002012a002812a0028118002011800201220028118002012a004811a0020128005851a002011a002012a002012000201220008b220008b200020120002011800201180020118002012a0008518002012000401180020118002012200085180020128184071a002012a002011a002011a002012000201280028420002012000201200008818000842a0008518000842800085280008518000841800084200008818000841a000841a000841a0008420000842000084200008420004012200281220028118002012a0028118002012a002812a0028118002011800201220028118002012a004811a00201180440918044091a002011a002012a002012000201200020120002011800084180008418000842a0008518000841800084180008420000882200084180008420000881a0008418002081a000841a0008418002081800208200008420000842000084280040918002011800201180020118002012000281180020118002012a00281200028118002012a002811a002012a002011a002011a0020120002012a00094200020120002012a000852000085200008518002011800201180020118002012a0008518002011a002011a002011a002012a00201200020122000862200086200020120002011800084180008418000842a000851800084200040118000841800084220008418000841a000842a004811a000841a0008420000841a20609200008420000842a004042a0040418002012a044852800088180020118002011a0020122000891a002012e144961a002011a0020128002011a002011a0020122000891a002012a002012a00201200448520044852200281220028118002012800401180020118002011a0020128002011a0020128002011a0020118042081a00201280020118042081a0020120001841a001841a001841a00184180008428000881800084180008428000841a0008420000841a0008428000841a000841a000841a000841a0008428000841a000841a000842a00a011a000841a0008418000842a00084180008418000842e0449028000881a0008428000841a0008428000841a0008418002081a00084280008418002081a0008418002082200085220008522000852a0009418002012a0468528000881800201180020122004811a002011a0020122004811a002011a0020128002011a002011a002011a002012a002012a002012200281220028118002012a000851800201180020128004011a002011a002011a00201280020128002011a0020128002011a0020128002012200085200038122000852800201200038128002011a0820518000841a082051a08205180008418000841a0008418042881a000841a00084280008428000841a0008428000841a000842800084180008518000851800085180020128004012a004011800201180020118044041a0020118044041a0020118044041a002011a0020128002011a002011a0020118044041a002012a002012a002012200281220028118000842a000841800084180008428000881a0008428000841a0008428000841a00084180020822004811a00084280008418002081a000841800208220008520004812200085220008520004812000481180020128004011800201180020128004011a0020118002881a002011a00201280020128002011a0020128002011a002012800201200028128002012000281280020118002012804205180020118002011a0020122000891a002011a002011a0020128002011a002011a0020122000891a002012a002012a002012200085220008518000842a000841800084180008428004011a0008428000841a0008428000841a0008422004811a00084280008422004811a0008422000852000481220008522000852a004042a00404200008820000881800084180008418000841800084220448518000841a000842a000892a000891a000841a0008422002811a0048c22002812a00281220028122002812a0028122002811a0048c2a002811800201180020118002012000088180020126002091800201180020120000882200085180020120000881a0020118004881a002011a002012a000892a000892a000852a000852a000852a000852e0020922002091a2048c22002092a000852200209200008820000881800084180008418000841800084220468518000842a004811a000841a000841a00084220028122002812a00281220028122002812a0028122002812a002812000401220040122004011800084200040118000842000401200040118000841800084200040118000842a004811a00084180440918044091a000841a000842200281180040922002812a00281220028122002812a0028122002812a00281180020118002011800201200008818002011800201180020120000882200085180020120000881a002012a004811a002011a00201280040c2a000852a000852a000852a0008520004092a0008520004091800201180020118002011800201200040118002011800201220008518002011a002012a004811a002011a002012a000852a000852a000852a00085220040c220040c1a206092a00085220040c18002012800088180020118002011a0020122000891a002011a002011a002011a002011a0020122000891a0020122002011a0048c220020128002012200201220020122002011a0048c280020118000842a000841800084180008428000881a0008422000891a0008422000891a0008422000891a00084220008918004881a000842200089280008428000842800084280008428000841a2048c28000842800084220009018002012a0468928000881800201180020122004811a00201201458a1a0020122004811a002011a0020122004811a002011a002011a00201220020122002012800201220020122002012200201261450d28002012800401180020128004012a00401180020118002012a004011a002012a004011a002012e042881a002011a0020122004811a002011a002012a004011a002012200201180040922002012800201220020122002012a0040122002012604288280020118000842a000841800084180008428000881a000841a000841a00084280040922004811a0008422004811a0008428004092800084280008428000842800084280008428000842800084200040918000842a000841800084180008428004011a000841a000841a0008422004811a0008422004811a0008428000842800084280008428000842800084220040428000841a20609280008422004042000088200008818002012a0028118002012a002812a002811800201180020118002011a002012a0008928002011a002011a002012200088200020122000882200088200020120002012a0028120001842000184180020118002011a002091800201180020118002011a00201180c2841a002011a00201180c284180c2841a002011a002011a002012a0008520000842000084180008418000841a00209180008418000842a0008518000841a000842a000892a000891a000841a0008420000842a00085200008420000841800084180008418000842a0008518000841a004851800084180008420000881a00485180008420000881a0008428000891a000841a00084280008920000842000084200008428000841a002892000088200008818002012a0028118002012a002812a00281180020118002011a0028918002012a004811a0020128002011a002011a002012200088200020122000882200088200020120002011800201180020118002012a000851800201200040118002011800201200040118002011a002012a002841a002011a00201200020128000852000201200020122041051a0028918000842a0008518000842800085280008518000841800084200008818000841a000842a000891a000841a0008420000842000084200008420004011a0028918002012a0028118002012a002812a0028118002011800201200040118002012a004811a002012c0041128002011a002011a002012a000942000201200020120002011800084180008418000842a000851800084180008418000842000088180008420000881a000842a004811a000841a000842800604200008420000842000084280008418002011800201180020118002012a00281180020118002012a00281220028118002012a002811a002012a004811a002011a0020120002012a00a01200020120002012a000852a000852a0008518002011800201180020118002012a0008518002011a002012a0008928002011a002011a002012a00085200020122000862200086200020120002011800084180008418000842a0008518000842000401180008418000842e10b08200040118000841a0008428004041a000841a00084280040420000842200404200008420000842200404280008418002012800088180020118002011a0020120002011a002011a002011a0020128002011a002011a0020122000891a002012804485220028128044851a20609220028122002811800201180020118002011a0020128002011a0020128002011a002011a0020128002011a0020122004811a001841a001841a00184180008428000851800084180008428000841a0008422000841a0008428000841a000841a000841a000841a0008422000841a000841a000842a000941a000841a0008418000841a00488180008418000841a0048828000881a0008428000841a0008428000841a00084200008420000841a00084280008420000841a00084220008922000852200085280008428000841a0028918002011a0028928000881800201180020122004811a0020120002011a0020122004811a002011a0020128002011a002011a002011a002012a044882200281220028122002811800201180020118002011a002011a002011a00201280020122002011a0020122002011a0020128002012200085200038122000852200085200038128000852a0008518000841a082051a08205180008418000841a000841a000842a008011a00084280008428000841a0008428000841a0008428000841800085180008518000852800401180020128004011a002891800201180020122004811a0020120002011a0020122004811a002011a0020128002011a002011a002011a002012a0009422002812200281220028118000842a005041800084180008428000881a0008428000841a0008428000841a00084200008420000841a00084280008420000841a00084220008520005012200085280008420005012800084180020128002811800201180020128002811a002011a002011a00201280020122002011a0020122002011a00201280020120002812a00a012000281200028118002012800085180020118002012a183891a0020120002011a002011a002011a0020128002011a002011a0020122000891a0020122000852a0420522000852200085180008428004011800084180008428004011a0008428000841a0008428000841a00084200008420000841a00084280008420000841a0008422000852000401220008528000842000401280008420000882000088180008418000841800084180008418000841a000842a0008928002811a000841a0008420044851a206092a002812a002812a002812a002812a002812a0028120044852a002811800201180020118002012000088180020128000891800201180020120000882800089180020120000881a0020128000891a002011a0020128000892a000892a00085200008520000852000085280008924002091a0048820000852a0008520000852a044882000088200008818000841800084180008418000842a0448818000842a004811a0008428002811a000841a0008422044882a002812a002812a002812a002812a002812a002812a0028120004011a004091800084200040118000842000401200040118000841800084200040118000842a004811a0008428002811a000841a0008422000901a2048c2a002812a002812a002812a002812a002812a002812a0028118002011800201180020120000881800201180020118002012000088221050b180020120000881a002012a004811a002011a0020128006082a00085200008520000852000085241058c20000852a0008520000851800201180020118002011800201200040118002011800201200040118002011a002012a004811a002011a002012a000852000085200008520000851a0060820000851a00608200008518002012800088180020118002011a0020120002011a002011a002011a002011a002011a0020122000891a00201200448c1a20609200448c2800201280020128002012800201200448c280020118000841a00488180008418000841a0048828000881a0008422000891a0008422000891a00084200008920000891a00084220008920000891a000842200089280008420000842000084200008428000841a0048820000842800084200008418002012a0448d28000881800201180020122004811a0020120002011a002011a002011a002011a002011a002011a0020122044882204488280020128002012800201280020128002012800401180020128004011a004091800201180020122004811a0020120002011a002011a002011a002011a002011a0020124042881a0020120042881a2048c20042882800201280020128002012c0428828002012004288280020118000841800084180008428000881a000841a000841a00084200060422004811a0008422004811a0008428000842000084200008420000842800084200008428000842000084180008428004011800084180008428004011a000841a000841a00084200040420004041a0008420004041a00084280008420000842000084200008428000841a0060820000841a006082800084200008418002012a004812a00481180020118002011a0020128002011a002011a0020122002811800201180020118002012a004812a004811a002011a002011a002012800201200028118000842a0420828002081800084180008428000841a00084280008420042081a000841a000841a00084280040118000842200485180008418000842a004812a004811a0008428000841a000841a0008428000842200085200040118000842a000891800084180008428005841a0008428000841a000841a000842800084220008520004012a004811800201180020118002011a0020128002011a002011a002012800201180c4881a0018418002012a004812a00481180020118002012a043091a0020128002011a002011a00201220008528004012a0008918000841800084180008428000841a0008428000841a000841a000841a0008418000842a00089180008418000841a0008428000841a000841a00084280008422000851a0820518000841a082051a08205180008418000841a000841a000841a00084280008418000851800084180008418000842200481220048118000841a0008420004012a002812a002812a002812a0028118002011800201220048118002012a0048518002011800201220048118002011a002012a000852a000852000401200040122000891800084180008422000891800084180008422000891a00084220008a20004012a002812a002812a002812a0028122000891800084180008422000891800084180008422000891a0008420000882a002812a002812a002812a00281180020122000891800201180020122000891800201180020118002011a002012a000852a00085200040120004011800201220008918002012800988180020122000891800201180020118002011a002012a000852a00085200008820000882e1040c18002012a004812a00481180020118002011a002011a002011a0020120004012c1448d2800201200040128002011800084180008418000842a004812a004811a000842a004811a000841a000842800084280008428000842a00481280008420004012a000891800201180020118002011a002011a002011a002012204485200040122044852800201200040128002012a000891800201180020118002011a002011a002011a0020120000882a0448520000882800201280020118000842a00089180008418000841a000841a000841a000842800084280008428000842800084200040118000842a00089180008418000841a000841a000841a00084280008428000842800084200008828000841800084180008418000841a0008428004011a000841a0008422004812a002812a002812a002812a002811800201180020118002011a002011a002011a0020128004012a000852800404200040420004041800084180008418000841a0008428004011a000841a0008422000892a002812a002812a002812a00281180008428000881800084180008428000881a0008428000881a000841a000841a0008828000882a002812a002812a002812a002811800201180020118002011a002011a002011a0020128004012a000852a0008522000892800404200040420004041800201180020118002011a0020128000881a002011a0020128000882a000852a00085220008922000892e1040c18002011a002012c004911a0020128004011a002011a0020128004011a002011a0020122004812c1448d28002012200481280020118000841a000841a0008428004011a00084280040128004011a0008428004012800084280008428000842800084200048118002011a002011a0020128004011a002011a0020128004011a002011a002012200089220008928002012800201180020128000881a0020128000881a0020120044041a002011a002011a002011a002011a000881a000882800201280020118000841a000841a0008428004011a00084280040128004011a0008428004012800084280008428000842800084200058118000841a0008428000881a000841a000841a00084280008828000842800084280008428000841800201180020118002011a002011a002011a002012a004812a004812a004812a004812000201200020120002011800084180008418000841a000841a000841a000842000084200008420000842000084200008420000842000084,
  0x28e1a0068102382051c34001081470d0004a012e500012800b8100042012e5020f1800781123c6001804001082478c0004280103000110146080a304001804004140448408345000a24001081068a0010501121020f140028900042041e28004140448412286000a24001082450c000438712300040a004870c303800c040010e1038d0010280121c2071a00301000438712380040a004870c383800c040041004484083c400100400108207090004285123800412004850a24700120400f0208184043c18002100031e04104000c80206100032000084000c80104100032008184000c80002100032004104000c88206100032200084000c881041009004081840440180021011006041040034082061010d0600084000c681041009204081840650900021011206041040240102061011006000840440181041000d0208184043418002100031a0410408342800a040051a0040100046841a1440f180078400046081e3040f1800201000490022040122200881004888008040011a1070d00047041c3420e1a00201001008104541040604115000c201045400402081920410180220c003080819100100820638104060008e000c20104380040200803041018002400030800090001008206541040604111000c2020654004020889704101810444003080819700100820630104060008c000c2010430004020411404101810444003080411400100820630104060008c000c20104300040204111041018104440030804111001008104441040604111000c2010444004020068304101800234003080008d0010080280c1040600094000c20002500040200a03041018002500030800094004848026040011004693024c2001a040011a00a8100044002a040950800a81003050012200161600501000458014580070c00b040018b000e043072c00201001c3040a5020528003810814a0008040070c00a8102542800e040950c00201003c082061010f0600084000c781041000d0208184043418002100031a04104025010206101150600084045018104100940408184045c18002101140604104000ca8206100032a00084000ca81041009404081840450180021011406041040004b801a040012e004010004b80105000a16009810004401124c093080048100285881a2400110206891034480120400a162068900044081a2440d12004810004b002a040162a002810058a8008040052800205000428028100010a10a050c3838008140010a1868700042810e3838928002050004286281c0010a18a0700502002c5c0042c00b81085cb0012040030804115041018104540030804115000c20206581040600b03000c2020658003080818e04101800238003080410e000c200280c1040600094000c20002500030800a0304101800250003080009400042012c540012a00b0100042012c540010800a0102502000850001080021408384001038001101070f10247001c040011a00a8100044002a040042a00a810030500122001016005010004580144000c1400488004858014040011600512142c680122050b1a00501000458a163450b1a00488142c6801404001162858d0c1c6000804005081838f001878008040150a00201001420008542052a00201000cb0002101160600084000cb0002100032a00084000ca8002100032a00084025010002101140600084045018002100012e006810004b8010040012e0041400285802e0400110044970010b8012040012c0020100582002a04016080020100043002a100012a0030700042810e540010c0039500542800c1c0010a18a8700043000e5c0170a0030700042862e1c0010c00a0100502800c1c0010a18a07123c6001e0448f180060100044891e3000c120040c0004408123040918006011024a0012204942a00501000458a165450b1a0048808385001404001162858d0030500122050b2200501000458a164400c1400488142c88014040011628591142c680122050b1a00501000458a163400c140048812286001404001162450c142c680122050b1a00501000458a163400e100048e103878010040011a2070900049801a0400126004010004980104000a16009810004401084c00b260048100285801030001102058c102c600120400a160040c00044012e2000b2e0048100285881a2400110206891034480120400a160040c00044081a2440d1200481002858010300011020a0c1050600120400a162068900044081a2440d12004810004a8108540012a00a840004481085448f1800781123c6001804001122478c00584802e040011004297025c2001a0400e120040e00044091c3c4091c007010004680220400110008810244200220400c120040c0004408123040918006010030500122001216005010004580144850b1a00488142c6801404001162858d0030500122048a18005010004589143000c140048812286001404001162450c0038400123840e1e0040100046881c2400a1600b8100044010a5c097080048100285801038001102878b143c580120400a160040c0004408163040b180048100285801030001102058c102c600120400a162068900044081a2440d12004810028580103000110206891034480120400a162068900044081a2440d1200481103c6001e20001182078c103c600120400402081970410181045c0030804117001008206481040600883000c2020644004020819504101802a0c0030808195001008104501040604114000c20104500012804b8500042802e040010804b8500044802c040011800b010024a802c040082c004810004b0016280011000b04001c3002c100062c003810c1cb0008040070c00a040018a000e043072800201001c30028040940a003810018a0008040070c00a840004a800e043072a00201003c082061010f0600084000c78104100970408184045c18002101170604104000ca0206100032800084000ca01041000328081840254100021001502041040054082061009504000840054081041028f1c0048102247810a380011e0428e0004a00120400128006010004a002810001160098a00204811a2c00b260050100045802228008120468b002c8801404001162860b002048a182c50c1600501000458a182c008122860b143058014040012e00a01005ca000a0401728002010214a802a100012a002810214a8008040052800205000428028100010a10a050c3838008140010a1868700042810e380012c00297025cb002a140011014b17000c20206581040600a83000c20206540030808194041018002500030804114000c2020630104060008c000c2010430003080818e04101800238003080410e000c2020630104060008c000c2010430003080819504101802a0c0030808195000c20104501040604114000c20104500010804b940004a002e040010804b9400044802c040011800b010024a802c04008240048100049001628001100090510246001204409180058a00044081230409180048110246001628001102048c0c1ca0008040050818415021ca000804307180020100142060e3c0061e002010054280080400508002150814a80080400c02000840230100021000c0200084000c80002100032000084000c800021000328000840254100021001502000840054080021009504000840054080021000c24004810004900241400118009050004a00120400128006010004a0028140011600b8a00204811a2c00b2e0050100043042a142150a0030700042842a140010c00397005c2800c1c0010a18b870004300281000128003070004280281c48e1a0068102384091c34001102470d00044891e380011c007891024780180448a1a0048100246801628001102450d142c700120408e100058a000440a163848a1a0048100246801628001102450d0010b0012040012c0058a00044002c14409180048110246001628001102048c10246001204409180058a00044081230409180048110246001628001102048c103c70012040891e0078800047881e240042c004810004b002c140011800b05103448012040091a0060100046881a24001200048100048001804001200080500045802628008120468b002c9801404001162058d00204801a2c40b1a0050100045881634008120068b102c6801404001162860b002048a182c50c1600501025028028040052800a010014a0010040011a2070d00047081c3440e1a0040102482802220001220090100149001004001120090100046002404009220090100044891e380011c007891024780180448a1a0048100246801628001102450d1024a001204409280058a00044081250005240048100049001628001100090a10246001204409180058a00044081230409180048110246001628001102048c125468012040091a0058a00044092a34016120048100246801628001100451610246001204409180058a000440812304112e004811044b8022200011824b0c1250600120449418008880004609283040d1200481002468018040011a20689000458a202c008120468b14405801404001162880b00204811a2c510160050100045801e28008122860b143058014040011620a94002048a282c5141600501000458a182c008122860b14305801404001162058d00204801a2c40b1a00501000458a182c008122860b143058014040011a2070d00047081c3440e1a004010004b0010400972c00a8500046052c5c00b0a00b080014400160420b2c00401000c202065c1040604117000c201045c0010c04405005c2800c1c0010a18b8700504002c5c0052200b81085cb001a040032c00084045818002100032c00084123c7001a0408e1e0448e00047811238009200040900044802020001122080914385801024001122868b000448116380082014809000448520240011024b10002c500242000a2400581142c900100400b14008080028800160450b2000401002c50a165000a28005810028b8010040160820b890004b8012040892e004010024a001024001120080800044882824495140040900044802a040011204a89105048010240011200a08000448828244092a0021400044802a040011004a891024a812a240011200a8100044012a2400b1400b080028800160450b2c00401002c500282000a2000581082ca00100400b1420a8b0028a00160408b2a0040100504082e400082000b81105c8001a040012c0049112588802a240011824b110004a0010040141020a0900504001004001280040100504082824014100040100045002804494140050b0004480145000114005910054480142c001121451500045001644017120050b000448a2e2c0011000b011024b00105800110004160004a0010040091020a0b0050400100400128004010024408282c01410004010044480100400910004151024a80100400114002100240500142c001122880b00045000840090140050b000448a202c00114005951454580142c0011204596142c6001004009102858f002878010040081e0078e00046081c3c0081e00701⟩
def t2 : Table := ⟨480,34,0x7bece4065e6b3801f7d6cdc55da6336b2579ecd8545623259eccdac943555c3249ee035a8c7b0206a21f2354a85a680c6a10a2069a80270af29b4212a4a6907ea169a1a60309827b41225a9ef7a27da79de85f69e70507da79c141f65e07a27d9781e85f65e07a27d8769e85f61da0507d8769ef9f5b377be7d67cde75f59f379d7d57d1f55f49ed79a7d27b5f55f45ee79a7d17b8b19f39da7d67ce769e65f39da5907ce769e65f35e85907cd7a0d59f35e82c67cd7a1f59f31e77997cc79d641f31e72c67cc79cab5f29e179e7ca7855e1f29e17bd7ca275e79f289d2ad7ca2755e1f289d7bd7c9785e79f25e15787c9784ab5f21e1a887c8785ef5f21e179e7c87855e1f21e196a7bece5ee9efb3996a7be7d5ee9ef9f57857be7d5e15ef5f27ba7bd7cb249ee9ef7827ba7bdf45ee5ec7827b97b2609ed9e67d27b6799e05ed9e65947b6798b09ed9e62c27b5799e05ed5e65947b5799f49ed4a27817b5289651ed4a22c27b5288b09ed1e65947b4799e05ed1e67d27b4799e19ec9e857c7b27a3259ec9e82a97b27a1ee5ec5da7867b17695f1ec5da2a97b176aa31ec1e07b97b0781e19ec1e057c7b0780aa5ec1e07cd7a27d9ec9e89f67687a27d9f35e85f67b27a17d9da1e85f67cd7a0089ec9e80227687a0089f69e7b367da79e7c9f31e79f276979e7c9da5e75f57cc79d7d5f69e75897cc79d625da5e75897cc79c3cdf69e70877cc79c21dda5e70877b679ace1ed9e69f47b479a7d0a95e69f42a579a621ed9e69887b579a621ed1e69882a57997cded9e65f37b57997cded1e65f37b6798219ed5e60867b4798218a95e60862ba7867b1f29e19ec7c97867b1f21e19ec7c97857bdf21e15ef2ba7857bdf29e15837c878560cae9e15837c87843e5f29e108d7c9784235f21e108d2ba784235ec1e09ee76a7827b9f65e09a67d9782609ec1e098276a782609f65e05ed7b07817b5da9e05ed7d9780231ec1e008c76a780231f61da9e07ce76a781d21da9e02be76a270a85da89c7d876a271d21da89c7d876979dec5da5e774876979caf9da4a32a176928df61da4a374876928ca85da1e87ce7687a0af9da1e87b17687a1d21da1e87d8768711f39da1c47b1768711d21da1c42be768710a85da1c471074a55dc41d2550710748769da1c41d258d7107495c9c41d27826990629a1a633679d6242a4ab9890a90346242a5e69880af2c56202bc0c1880af78560c2a0aa9830a804c60c2a0b05820ae0486082b9e09820ae54459607d5116548c5445947b550164819540591219501641f323058e0188c1635c423058c28c8616280d2185895448616232555c57e2355715f41e55c57c7b15615e8875585790615615e1f22345765588d15d41221c5727108715c40621c570c908715c09c01955c57caf15715fcdc55c57dd295715f5765585781955615ecd85445956255116507a544595d25501642a0540590069501647843e5081e70f341e04d3567cf250d52a12742c67cc9d0b15882742c40649c0b09ed2702c16089c0b001f6202be769880af4386202bca6d880af1576082ba785820ae49d28c2ae624a30ab5f228c2ac060a20aa9832882a97b0a20aa01e6242a6289890a95e66242a4a69830a883860c2a1769830a815076928c2ad630a30ab11a28c2aea10a20aa7b52882a8a98a20aa7ca2742c4ae49d0b1a802702c1da89c0b05702702c04649c0b07842345755f88d15d04d234575e008c16359523058c1288c16303521c571e708715c57a21c571e60861625912185880c8861620e011a28c3804649c0e0118018af4380462a20e0118060380467a008a04c1482281305108a04de802240c0520890301442240c7a0088018144220060520880181342181f06e08607e9b42142004d0850802142081904a082064f94206a2085081a88f942041a0850810681282041a59607e018b001f80604907e0182181f806a6907d0516581f4142c007d0501241f414ce007c04d6581f0132c007c04c2181f01304907c04d5f41e9512a807a5441b41e95104e07a5455f41e80d2a807a0341381e80d06d0790341381e40d57d079034f341e40d2a80790355f41e00d2a80780341b41e00d04e0780341a81b82103506e0840d41b41e06a06d0780c81a81b081069a802041a418032069060b10198120820660480c419812592065558b10195560820655580c419556031065049648194122c406504b39019012592064048b10190120820640480c4190126990620515e4188142ac0620500d8188140690610180d818406579061018ab018406579060030ab01800c0690600300d81800c07d052088188148220180520881f4144220620510880601442207d0507d8188141f60180507d82281381e07c04e0780641381e08a04d3542281348d07c04d2340641348d07c04d0840641342108a04c60c1f01318301904c60d5d41288c06504a2301901288c57504a0801981282006404a0815d41241f06604907c1941241f06404907c1901225a0640486095d4121820660486081941218258a0360601e80d8180790360601e00d818079035a8d6280d48707a03521c1e40d48707803521c1e00d41b58a03506c1e40d41b58a0346241e80d1890790346241e00d1890890322181800c88601a0322181800c81a01a0320682240c6a10890310641800c41901a0310641800c2600890306201800c18801a0306215c40695058e01a5404600695008801a5404600680c08801a0301f80680c58e01955d5c40655711801955c2200655711801904c2200641306101904d638060385710180e0460060380880180e01f8060380610180e1638060145710180504600601407e01805018406014⟩
def d2 : Batch := ⟨⟨233,947,0x30000000100010000000000020000000000000001000000020000000100000005000000010004000900010008000f000200000004000200000001000100010003000a00000001000000060000000100000002000000000001000b00040003000000000000000000010000000200000001000200000006000300010000000100000001000000000001000000000000000000000000000100010000000300030000000000000000000100000000000000010000000400040001000200000000000100000000000000030014000d0001001000020003000000020000000500050000000000000000000000000001000200020001000000000006000000020000000100000000000100020000001500050002000100000001000300130005000000000000000e000300190003000400020000000000030003000000000000000200010000000000010000000000000001000100000000000000010000000600000000000400000000000000080003000200000002000000010001000000000000000400010000000000010000000000000000000000000002000c000300030000000100000001000000000000000100020000000100150002000a000100080009000000010000000000000000000000000000,0xffc60f87ff07c00f8000f901f28fff00444ffc6209061fffe1203e41fc5f1ffff07ffff8bfffffe017fff27ffff800007fff07fe0f83e5f87fff83fff83ffffc000001ff8423f83ff07fff0ffff00002f84220005ff8043083e000bff00040f98640ffff07fe0193fff83fff83fffffe0fffff0808007fe0ffffffffff00000ffc02ffc1ffffff01400fffe5f8c22f93ff0001ff8824283e0003e0ffc00ffc5f00000003e0003e2f90230943f0000007c5f1ffff0009ffffffffc00fffff07c1ffffff07fe007c002000007c0017c1ff801f0ffe001060f83e0003e10001f37c7f290a42ffff003ff0801f283ff07c00ffc3ffffe0013ff1ffff07fe000000f8bfff8fe0013ff003fff8000000000000000004fffe52003f0001f0000000000003e0ffc1fffc1f0002200000003ff07fe00080007ffffffe00800017fff00000ffc02003e0f8000f87ff003e407ca0f83e307c1f07fe0ffc1fffc000000000000f8c00ffc2000000fffffffc00003e03000007fe0fffe0003ff0001f00000003e20000007c20007ff100000801f00be007fe0ffffff83ff003fff801f07c3f0005ff841f00c3ff883ff883fffc1ff800000c1fffc00203ff080000003f07fe0f9800f87ff00000f886007fff010a21ffe0003e000000f801ff8c40f801ff844000fe3f87ff2ffe0fffe0f8bff0001ff803f07fe00002007c2000006f83e5fffe007ffff800007c0007fff0fc1ffffe0ffc1f17c0100405fffff1007f1fffff8c5fffffff8be5083e02fc3fffc9f07fe0fffff27fff1ffff1fc02003e107fff193e607fe0f83ff0001ff9060⟩,
  0x347030bc0346010e60343030d0033e050b3033d01069033c0109e033a020e003380209a0334040b803330108a032c070c6032b010630329021030324050d3032301087031c070a4031b01083031a0106403150500b031203038030e04007030c0206e030a0202603090108503080106b03010703102fa0700002f90106702f40502102f2020f602f10106302f00108702e90702a02e4050b302e00400702dd030ab02d80501002d1070bf02ce030bc02cb030bc02c80301802c7010e602c4030d002c0040b802bb050b302b9020e002b80110902b70108902b60106902b4020e002b20206e02ad050b302ac0106502a8040b802a7010f802a60108502a3030d002a1020e7029c050ae0299030cd0297020fb0295020de0292030ab0290020de028f01108028d020e9028c0109f028b0108a0288030ab0287010680286010f902850106402830209c0280030fd027b050ae027a010860277030cd0271060d8026a070bf0263070a4025c070a40256060d802540210a0250040e20249070c60248011020247010630240070c60239070c60234050d3023202103022d050d3022c010660227050d30220070a40219070bf0215040e2020e070bf020d010a30209040e20206031050200060d801ff0106701fe0106201fb030a001fa0108801f90108301f2070a401ed0500b01e90400701e7020f001e60106401e3030ab01e0030ed01dc040b801db0106b01da0106501d8020eb01d30500b01d20106901cd050b301c90400701c60301501c50106401c0050ae01bf0106801bc030ab01ba020fb01b50501001b10407901ae0307601ab0304e01a60504601a20407f01a00207d019c0405101990304b019207000018f03105018e01067018d010a30188050210187010840186010fa018501087017e0702a017c02103017b010a30174070000173010620172010f2016f03018016c030150167050ae01620500b015e040b8015b030150158030fd01570108a0155020fb0151040b8014c050b3014a02059014604055014303092013f0408b013c0305f01380405b01330509501300308f012f01045012e010880127070a40120070c6011e020f6011d01102011c01063011b010660116050d30115010450112030f3011101083010a070a40107030150105020f001040108600ff050ae00fe0108a00f90501000f6030ab00f10500b00f00108500ec040b800eb0109e00ea0108900e60400700e40210000df050b300dc0304200db0106700da0106200d30700000d00301800cf010f200cc030bc00c90301800c60301500c4020f000c20202800bf0303b00bd0207200b80501000b30501000b0030ed00af0106800ac0303b00ab0110800aa0108a00a80206c00a60207000a5010f900a30202800a20106400a101086009e03015009d0106a00980500b009602026009303038008f04007008b04007008a0110900890106900880108900850303800830209a008201085007d0500b007c010f8007a0202600790106500730601b006c07000006507031005e0700000570703100530403e0052010840050020f6004b050210046050210041050210040010fa00390702a00380108700310702a002a0702a00260403e002402074001d0700000170601b0016010830013030f3000d0601b00060703100050108800040104500000403e,
  0x2240800223c8000686043068088e2236042058c88c222e04107120402000118222888980fc170200088880f888780f4800200080020001dc2000800200088620008850400884200203c2000800200080003d4800220c03180ec882220409d027a03a0082039220087f20000e401de03821fa0372002036200087d21f080080d4800200080021ec8002002034036c80021e8800200087920001d5033c80021e203321dc800200080080c887680c4800200087521d087380c001c200202f21c887121c086f80b803a21b880080b602c200080021b417605d417405e417805dc0520144053200019f067419e05b016b21b086b058486a058016221a4868070480004180e3070c1c203948000560800056c15a05640d605b416e200016f07580fa80ac19c066c800073814f219c866053414e0668865066480007601bd06f8143051086406fc1c02000800073e02a042413c04f413e03801d7034e029200080020001da0544800054815305400fd80a0198065c86306dc1b521881b606e0861060e02706101860614860049c126217e02604a412804a813004bc131217885d217085b80941b206c41b421681b3200080007301cd072c800061c859216085706241880628800034019520001968090193065019221588552152023063c190064485306a2022069c1a9808480006c01af21481ae21440d906981a306941a2069085004d81382000137213c84e05f817a213484c05f017b05f41c807241ca212e02005fc8002128181060018204741c6071c1c52124800200080020001b906f01bb21201ba03740cd046c11a047010403dc123048812520001240484120807e01e2000847211a01d80708002114800200201b2110843050a01a074201905a0169200016a20000d72000800200002700a402800980e20570800057c15e057401b2000019006804501180470350842200014c052814b037c13f0500141200080000e080000d803700e480003b00eb03b40ea03a00e902ec0ba02f080002d40b420000b603cc0f103c80f003b80ef02f484102f80bf02e40b702e0010200084020fc011003c00e200080007740da047c06e20f807001c406f03e48000406018200008a022c08c022480020001db0478018200083d20f00170058015033080020ec83a2000800805c839805883820dc8360526015200080020d4834805016720cc83220c483001341d9804e0128044800200080020be010803c82e8038800803600c03100c503000c303040c2044c114044810e043082d04340c903280cb031c0c820000c6045c8000458800045410f044011102cc10320b012b04b080020ac12e04b418e200200b200018c063418b075080020000d103601ab06b082a06a81ad02c81d3200080003d082904c8133200082804d4134012804b013080020000ff051c8000520145051810a0110800010c827010813904e813b200002e00c002f00b40fc0590165200016620001070094800008c02420008000554800055015705580b002bc0ae03700ce002480000140060028008001c0550150056200017305c817101600570164048012482620001d201ec07c02840a22094800039c0412090823010003f00f880000f003d00ec80020001d103780a480280a3077810b200200920000e6200007a01e40d203f804e013c050802082200a802b208402c2080078026c09c026881f2078021008801f200001d00781df03841080282007027c11920000fb200003300d403400c880001d807503540650190062207481c018c00380180000004004000881b0248095024c81a20640948014818200000b205c816003400c0234815023c08e024409020500ab204c0ad02b00f8200200401b481201ac06c2044072800c0742040073019806a01a0069019c80002088000214081020c0848008102203c80e20340870220086203080b202807e01fc08001f480902a080002a80a92000800202080720180122014014004c804017405a800405b01700f620008002000803017c060200006101780972008098025a000026480004140b10298801029c0a5,
  0x420428942105053a0068a400068542002013a0068a3a004813a0068a420440942044094204a884200401420040142006044000084380060b4000088380060b380060b40000854000c8540000894000a094000089400048840004883a183914200201300438430043843a002013004384300438430043844204c044200201400448542042084000685420020140042844004405400440542002843a00201400460942002844200281420020132004844004609420440c3820c894000488320448846148a23c1448d300068140042894004289400428942004a042004814200401420040142210093a004883000681441448d3a004914224a153c1460d34042954000a01300020130082033204a8242042024200284460008942204a0420100546004814201004420100940004043010407400008532003053200305320030540000853818807320030532003053000a034000283320818532000854400401420042042042a04400088420422042204a0400020538000844000205420040442004044200604400008442002053a004043a0040442006844000289300020540000854000088422100940000883800409461040c320008c400041040000884000088420100842002084200208420020832204943e1040c4611110320008c3a20498420068842006884200409300040936004144010a94462068c,
  0x1024c00122040938005010004588127040930004881024e001404001161049c142c700122058e4200501000458a163c40928004881024e001404001162049c008448012204094200501000458812842a016004090004481168000112045a0106048010240011200c08000448830240011428c0b1464580142c0011228c8b00045883a240081220c890a20e8014040011620e890020488322441d1200501000458838240081204e08107048014040011620e8900204882a2441d1200501000458a1e80008122870b1438580140400b0a2100b001440016044201600401002c285166800510005810a54d00100400b14285980028c00160450b300040100290801004009101108a00290801004019120040100244081264409320040100043010e8000440003070004286401c0010c043990004c800c1c0010a18c870004306301c3190e003070004286321c0010c043990004c800c1c0010a18c870004301101431b0e003070004288286c0010c044050a843000c1c0010a150860004e8008500943a10e9400044843a5040f1800781028440018040011021089103c6001e0440f44006010004401442000142002140064e8442500011011094006ca000a6c21436008850004685286c0a24600681028918018040a24600e2202891801a040a246006010289188468801b280041b1050d8020200011a20a1b1060a0010400943000c080004608305002344004910288600440400118011010054d00125449436008890004689346c2954400214028860044040011801101001008002841040604115000c20002840040208aa10410181045400308081a1000c20206701040604115000c20206700030808a9e04101810454003080819e001008002601040600098000c200026000308081a004101802e0c0030808197000c202425c1040600b83000c202065c29c2a004010014a80380429c2a00401001c3060e6000630003810c1cc0008040070c00c010018c000e043073000201001c3000a8400642003810c1d08008040070c00c010018c000e0430730002010258102061012106000840458181041009604081840680b00021011606041040064080021001902000840064080021000328081840650e00021011c0604104000ca0206101943800084047018104100032800084008008002100200200084000ca00021019440000840480180021000328000840080080021002002000840004e8008500011210e9400044043a502a02a00c1c0014a8040042a02a0048100046891c880011c2470d123910012040011a0100900047091c3440940004810a70a802a700052a00e010a70a8010040011a011a20004600468801d46011a200404052a680053400d150a54d0018040101020a9a0020a082a6841b340060100051803088008200512300051801a040111224a9a0024d00345449534006010004680468800118011a2108918046880014600c220010a88288c0014600681⟩
def t3 : Table := ⟨842,46,0x7bece4064049e6b3801f0137d6cdc55c57da6336b250d579ecd854459736b250d52a1570c927ba7bc0d6a31ec1e0081a887c8784d52a169a1a6031a842882a81a6a009c0b02bca6d085082a169a1a63360309827b67981225a9efb3904896a7be7d5e89f69e7b367a17da79ecd8141f69e7b367a27da79e7c8141f69e79f27a17da79e7c9e89f69e75897a17da79d624141f69e75897a27da79c21de85f69e70870507da79c21de89f65e09a67a17d9782698141f65e09a60507d9782609e89f65e09827a17d9782608141f65e05ed7a27d97817b5e85f65e05ed7a27d9780231e85f65e008c0507d9780231e89f61da9e07a17d876a780141f61da9e00507d876a271e89f61da89c7a17d876a270141f61da5e77a27d876979de85f61da5e70507d876928de85f61da4a37a27d876928def9f5b371577be7d67ce769e75f59f39da79d7d67cc79de75f55f49ed79d7d57d17b9e69f49ed9e679a7d27b5289f55f49ed1e679a7d27b4799f55f45ee5ec79a7d17b97b1e65f39da9e05907ce76a780b19f39da9e07d67ce76a781641f39da1e82c67ce7687a1e65f39da1e87997cd7a27d9641f35e89f63567cd7a27d8b19f35e89f67997cd7a17d9641f35e85f63567cd7a17d8b19f35e85f67997cd7a0089641f35e80223567cd7a0088b19f35e80227d67cc79e7c9e65f31e79f27997cc79d7d5f59f31e70f37997cc79c3cde79f29e19ec5787ca7867b0ab5f29e19ec79e7ca78560d5e1f29e15832ad7ca78560de79f29e108d5787ca784234ab5f29e108d7bd7ca2742c5e79f289d0b15787ca2742c4ab5f289d0b17bd7c97867b1ef5f25e15ef79e7c97857bea21f21e19ec7bd7c87867b1e79f21e19ec2ad7c87867b1ef5f21e15ef79e7c87857bea21f21e158379e7c878560cab5f21e1583a887c87843e5e79f21e10f92ad7c87843e65a9efb390197ba7bece4065ee9ef9f5b377857be7d6cde5a9ef9f59f37ba7be7d67cde15ef9f59f37857bd7ca275ee9ef5f25e17857bd7c9785ee9ef5f21e17857bd7c8785e09ee9efb397827ba7be7d7249ee9ef9f5c927ba7bd7c9e09ee9ef5f27827b97b1769f45ee5ec5da7827b97b0781f49ed9e6b387817b679ace2609ed9e69f47d27b679a7d2609ed9e65f39827b6798219f49ed9e60867817b579a621651ed5e69882c27b579a620b09ed5e65f37817b57997cd651ed5e65f37817b5798219651ed5e60862c27b5798219e05ed4a20aa5947b52882a8b09ed4a20aa7d27b52882a9f49ed1e69f47817b479a7d1f49ed1e65f37817b47997cde19ec9e89f657c7b27a27d8aa5ec9e89f67867b27a17d95f1ec9e85f62a97b27a17d9e19ec9e802257c7b27a0088aa5ec9e80227b97b176979de19ec5da5e757c7b176979caa5ec5da5e757c7b17687a0aa5ec5da1e87867b17687a2a31ec1e09ee7867b07827b9e19ec1e05ed7b97b07817b6a31ec1e05ed7b27a27da79dda1e89f65e07cd7a27d8769da1e89f61da7687a17da79df35e85f65e07b27a17d8769da1e85f61da7cd7a008a04dda1e80228137b27a0089031da1e802240c7cd7a0088019ec9e80220067da79ecd8545f69e79f29e176979e7ca785f31e79f289d7da79e7ca275f31e79f25e17cc79e7c8785da5e79f21e17cc79d7d67cdda5e75f59f376979d7d57d1f69e75890a976979d6242a5f31e70f341e76979c21c571f69e708715c7b679ace007ded9e69f49ed7b479a7d27b4a95e69f49ed7b479a7d17b9ed5e69880af2a579a6202bded5e65f39da7b47997ce768a95e65f35e87b57997cd7a1ed9e65f31e77b47997cc79ca95e65f31e77b6798218589ed5e60861622a5798218588ae9e19ec9e87ca7867b27a1f29e19ec5da7c87867b1769f25e19ec1e07c87867b0780ae9e19ec1e07c97857be7d5f21e15ef9f52ba7857bd7c9f25e15ef5f27c87857bd7c9f29e15830a87c878560c2a0ae9e15830a87c87843e5080ae9e108d15d7ca784234575da9e09ee9ef7b07827b97b1da9e09ee5ec7d9782699061f65e09820ae76a7826082b9ec1e05ed9e67d97817b5799da9e05ed5e67b07817b5289f65e05ed4a27b07817b4799da9e05ed1e67d978023058dda9e008c1637ce76a7827b9f61da9e09827ce76a782609f61da9e05ed7ce76a7817b5f61da9e008c7ce76a780231f61da89c0b074876a2702c0af9da89c0b02a176a2702c1f61da5e79f27b176979e7c9ec5da5e75f57d876979d625ec5da5e75897d876979c21dec5da5e708774876928c2acaf9da4a30ab2a176928c2adf61da4a30ab2a17687a27d9f39da1e89f67b17687a27d8af9da1e89f67b17687a17d8af9da1e85f62a17687a17d9f39da1e85f67ce7687a0089ec5da1e80222be7687a0088a85da1e8022748768710748af9da1c41d22a1768710749c41d295715f710749540591c41d21da89c71074876928dc41d21da1c458d71074a55d5c9c41d295776871074a55dda1c41d255058d7107495415c9c41d2550768710748769635c41d21da572710748769e09a6418814a68698cdac95e75890a98a22ae6242a62880d1890a98a22ae6242a57980d1890a95e679d6242a57980c1880af9da79a6202be768b15880af9da79a6202bd0e0b15880af4380306202bd0e0b15880af29b0306202bca6de69880af29b79a6202bc55cb15880af1570306202bc55de15830a88382aa60c2a20e0131830a883878560c2a1768aa9830a85da04c60c2a1769e15830a81502aa60c2a0540131830a81500486082ba785e09820ae9e12c16082ba785e09820ae49d2c16082b9274121820ae49d54459607e0195116581f41454459523058d511651ed5e65445947b52895016481955654059206504950164819012540591218589501641f39da5405907cd7a08c16380695023058e01955c8c16380603823058e0180508c1635c41d223058c28c2ac8616280d81821858a03521c8616280d41b21858a0346248616255116555c57e2345755715f41e95155c57d07a0355715f1ec9e855c57c7b17695615e88715c5585790620515615e4184065585787ca7855615e1f289d2345765585788d15d41288c23457504a0808d15d41241f2345750486088715c9c41d221c57101a5408715c40655721c5710180e08715c40601421c570c927b88715c09c0b0cdc55c57e235d295715f88d2bc55c57e2340655715f88d74a55c57d078af15715f41e01955c57d07b3715715f41e01955c57c7b33715715f1ec74a55c57c7b0af15715f1ec57655857a21c1955615e8875765585790601955615e4180655585787c95d95615e1f2cd854459607d6255116581f07a54459607d6255116548c07a5445952333615116548c5895445947b7361511651ed07a5445947b5d25501648192a05405920640695016481901a540591219d25501644862a0540591219d25501641f32a05405907cc069501641f37843e5081a89e10f942041a79c3cd079034134d59f35e8c94354a85a689d0b19f39da2742c67cd7a09d0b15880af2742c40655589d0b10194122702c27b57989c0b09ed4a22702c16082b89c0b001f8062702c007d051880af9da89c6202be76928d880af9da1e86202be768711880af4380466202bca6d085880af15715f6082ba7867b1820ae9e15ef6082ba78560d820ae9e108d6082b92742c4a30ab9890a928c2ad7ca784a30ab5f289d28c2ad7c8784a30ab01881428c2ac061018a20aa9830a82882a97b27a0a20aa5ec5da2882a807a544a20aa01e80d6242a62882a9890a95e69f46242a579a621890a95e65f36242a5798219830a883804660c2a176a271830a85da4a360c2a17687a1830a85da1c460c2a0540591630a30ab98911a28c2ae625da4a30ab98976928c2ad7c9630a30ab5f211a28c2ad7c9da4a30ab01858c28c2ac060468a30ab0182a62882aa60ded4a20aa983a842882aa60ded4a20aa5ec2a62882a97b2a10a20aa5eca842882a8079ed4a20aa01e2a62882a8079f289d0b19f32b92742c67cdf289d0b15882b92742c5621f289d0b10192b92742c4066a009c0b09ed76a2702c27b55c09c0b09ed1192702c27b6a009c0b058276a2702c16095c09c0b05821192702c1609da89c0b001f5702702c007ea009c0b001f1192702c007de108d15d95657e2345765581348d15d95657e2345750481348d15d412784234575049e008c16380659523058e0181288c16380678023058d7116548c1635c404a23058d711e008c1630a359523058c28c1288c1630a379c21c5727115e88715c9c403521c572711e708715c40657a21c5710180d48715c40679c21c570c915e88715c32403521c570c91e708715c09c57a21c5702700d48715c09c79821858a0356448616280d03221858a035e60861625515912185895440c8861625510e011a28c2ac3804649c0b00e011801a540380460065570e01180180e0af4380468a32a20e011a28c060380468a32bd0e0119270a883804649c0180e0119270af4380460062a20e01180180603804600605208a04e0781442281381e7a008a04e079e80228134d505208a04d354144228134d505208a04d2341442281348d7a008a04d235e802281318305108a04c60c148228131830520890322181442240c8867a0089032219e802240c6a1052089031a841442240c6a10510890310641482240c4197a0089031065e802240c1880520890306201442240c18805208801a540144220069507a008801a541e802200680c05208801a0301442200680c7a008801955c1482200655705108801955c1482200641305108801904de802200641306e08607e0181342181f80604d08607c04e9b42142081904d085082064134214206a2a6d0850810681342142041a04a0820660482142081981204a0820655582142081901204a082064048f94206a21f2085081a887c81282041a6a0085081069a80f942041a41804a0810690602142041a41859607e01a030b001f80680c08607e01a0301241f80680c2c007e0180516581f80601404907e0180501241f41482259607d052088b001f41482259607d051088b001f41442204907d0510896581f4141f62c007d0507d81241f4141f604907c04e0782181f01381ece007c04e07b3801f01342104907c04d0855f41e9511652a807a5445941b41e95116504e07a544594aa01e80d81804e07a0360615f41e80d81857d07a03521caa01e80d48704e07a03521d5f41e80d1892a807a0346241381e80d1893cd0790360601b41e40d6a304e079035a8cf341e40d41b06d07903506cf341e40d18906d0790346241b41e00d81804e0780360601b41e00d41b04e07803506c1a81b82181f03506e08607c0d41b41e95103506d0790341a81b41e00d03506d0780340c81a81b82103206a06d0782041a6a009c0810690610180c81a4184060320690600302081981282003106604a0802081981241f592065558578b101955615e0310655585782081955615e2c406504a2300c41941288c59206504a230b101941241f59206504907c0c41941241f5920650486080c4194121822c40650486080c41901288cce406404a2316481901288c08206404a0800c41901282008206404907f3901901241f59206404907c0c41901241f5920640489680c41901225ace4064048969a64188148220360620520895e4188148222ac062052089a6418814422579062051088ab018814422036062051089a64188141f65790620507d8ab0188141f60360620507d81a41840641303606101904d5e4184064132ac06101904d5e4184060142ac0610180500d8184060140360600320680d81800c4190690600310641a41800c260036060030980188148228130180520890301f4148220060180520880180601442281307d05108903018814422006018051088018060141f69e707d0507da79c188141f65e00180507d9780188141f61da07d0507d87682281381e95107c04e07a5440641381e80d08a04e07a0341f01381e40d07c04e0780340641381e00d08a04d3567cc2281348d15d01904d2345741f01342181f01904d08607c0641342142008a04c60c2a0064131830a857504a23058c1941288c16306404a23058d5d41282081906604a0820641901282081906604a0810681901282041a06504907e0181901241f80657504907d0501941241f41406404907c04c1981241f01357504907c04c1901225a9ef5750486082b8194121820ae58a0360620501e80d81881407a0360610181e00d81840658a0360600301e40d81800c0780360600301e40d6a31ec58a03521c5701e80d48715c07803506e0856280d41b41e07903506d0781e00d41b41e58a0346242a41e80d1890a90790346242a42240c88616201a0322185880680c81a81b0600320690600680c81a418089031a842881800c4198120890310655581800c4195560890310650480680c4194120600310640480680c4190120600309827b42240c1880af01a0306202bd6380695016457101a5405904600695016408801a5405902200680c88607e01a0322181f80680c81a08801a0310641f80680c41908801a0306201f80680c18858e01955c57d5c40655715f11801955c57c2200655715f06101904e0782200641381e06101904d2342200641348d06101904d0841840641318308801904c60d638060380465710180e01184600603804658e0180520895c40601482207e0180520881840601482258e0180510895c40601442207e0180510881840601442258e0180507d95c4060141f607e0180507d8184060141f6⟩
def d3 : Batch := ⟨⟨419,1697,0x100010000000000000001000000030000000700010000000100000000000000000001000000000000000000010008000100010004000300010003000000000000000000000000000000000006000c0002000000000000000000000000000000000000000000020000000000000000000600020002000200000000000000000000000000000000000000000002000300000001000000000000000000000000000000000000000000030000000000010000000000000001000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000200000000000000010002000400000000000000000000000000030001000100000001000000000001000000000002000000010002000000000003000000000000000000000000000000000000000000000000000000000001000000000000000100010000000200000000000200040000000000000000000100010000000000000001000000010000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000001000200000000000000000000000400000000000000000000000000000002000000010000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000030001000000010002000000000000000200000001000000000000000000030000000000000000000000000000000000000000000000010000000200000000000100000000000000000001000300010003000000000000000000000000000000000000000000030000000000050000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000200030000000000000000000000000000000000000000000100000000000000010000000100000000000200000000000000010001000000000001000000000000000000010002000000000000000000000000,0xfffe00001fffc1ffffffffc1ff83e0007e0fffff003e0f83ff00000ffc1f003e0f83e00001f003fff83ff003e00841f07fe0f801ffffe007fe007fe007fe0007e0ffc1ff83ff003ff0041ffffff07c1f0001f07fe0ffffffffe0f801f07c00ffc000041ffffe0f87fffffff003e0ffc1f003ff07c1f00400f83e0fffff00000f83ff07fe0fffffffc000000007c1f0fc1fffc1ffffffffc000000007c1fffc0000000003fff83fffffe0fffe0fffe0fffff07fe0ffc0208000f801ff800007fe0f83e0ffc1ff841fffc01000000001ff83fff83ff003ffffc00f83ff07c1ff83e0f87fff83e0ffffff83e007fe0fffe007fe0ffc000001ffffff07fff00000000000001f0001fffc00003ff083fff83fff8000fffe0ffc00f83fff83ff0001f07c20fffe0ffc00f83e0f801f083e0f83ff003ff003e0fffe0003ff0003ffffe0003fff83ff003ff07c1ffffff07fe007ffffffe0ffc0007c00f801ff841f0005ffffe1f801f07fffffffff8000fffffffffff8400003fff801f07fffffc00f801fffc3f003fff83e00000007ffff83e0087e0f800007c1ff83e007ffff83fffffe0f8000f87e007fff07c00ffc1ff8000fffff003ffffffffffff00000f800107c20ffc2007fe0ffc00ffc0007fffffc00fffff003fff841f0001f0fc1ffffe007fe0003e0f83fffffe0ffc1ffffff00000003e007fff003ff07c1f000000001f07c00f801f07c1fffffffffff0001f07c1f07c1ffffff08000ffc1f003fff83fff801ff8000ffffffffe0f83fff87e0fffe00001ff83e007c000041fffc00003e0ffffff83ffffc00fffe107c1ff801fffc0000000003fff83ffffc000001fffc1f003fffffff07fff07ffffffff007ff07c1ff83e00ffffffffffffe0003ffffffff83fff83e0ffc00f83e0fffff0001fffc000001ff83e0fffe0f800007c0007fffffffff83fff8000fffe00fc1f083e1fffff00000ffffff83fffffffffc1f003fffffff07c1fffffffffff07fff0000007fffffc00fffff07fe0ffc3f003fff841ffffffffc1fffc00f83e0f83ff07fe0f83ff07ffffffe0f83ffffffffffe100000fffffffc00ffffff8000003e0fffe1f83ff00000003ff003ff00000ffc1ffffe0f83e0f83ff07fe0f801fffc1f0000007fff07fe007fffffc0007fe1f83e107fff07fe007fff00000ffc20ffc1ffffe007fe007fffffffffffe00001fffc010041f00400000000ffe007c1fffc00fffffffc00003ff080010001ffffff003fffffff07ffff83e0f83ff07fe007fff07c00ffc1f07fffffc00ffc1f07ffffffe0003ff003ff07fe00001f07fff0001f003fff8000f800007c1ff800000000fffe0f8000003ff083fff8000f8001003ff000000000007fff07fffffc1f0041ff83e0ffc3ff83fff83e1fffe0f83e0ffffff83e007c1ffffe0fffe0f83fffffe000000ffc0007fffffc0007c00f801f003fffffff07c0000000003fffffe0fffe0⟩,
  0x4b6021a004b50116304b4011c404b30111804b20117004b10110004b0011dc04af010f504ae0103104ac0209d04ab010e404aa0102004a90107704a8010db04a7010cf04a6011d504a50101c04a40103a04a103177049e03174049b03051049803051049503177049203174048f03177048c0317404890305104860319d04830319d04810216b047f0216b047e011c1047b03160047a011c10477031600476010e30474021c2047004158046f01106046b04158046a011060469010e50468010e30466021c20462041580461011060460010e3045f010d6045c0316d045b010fa04590219b04560316d0455010d60454010fa04520219b044f0316d044e010fa044d010d6044c011d6044a0219b04470316d0446010fa0445011ce0443021990442011ce044002199043d0314d043a0314d0438021990437011d80435021430433021bd0431021430430011cf042e021bf042b0313c042a011090429010e00428010e004250313c0424011090422021bf041f0313c041e01109041d010e0041c010e0041b0110904180313c0416021bf0412041500411010fd0410011da040f010d3040d021970409041500408010fd0407010d30406011d704040219704000415003ff010fd03fe010d303fa041b503f60418303f10512603ed041b503e90418303e40512603e0041b503dc0418303d70512603d4031cb03d1031cb03cd041b103ca0312f03c70312f03c3041b103c0031cb03bc041b103b90312f03b5041b103b2031cb03ae041b103ab0312f03a60519203a105192039d04187039c010d0039b010d003960519203930318f038f04187038e010d003890519203860318f038204187037d05192037a0318f0376041870375010d00374010d90371031ae036e031a70369051a20366031a70361051a20360010d9035d031ae0358051a20357010d90352051a2034f031ae034c031a70347051a20346010d903410517a033e03136033b031c80338031c803330517a033003136032d031c803280517a0325031360322031c8031d0517a031a031360317031c50313041b903120111d0311010dd0310010cd030d031c5030c0111d0309031c503050417f03040111d0303010dd0302010cd02ff031c502fe0111d02fd010cd02f9041b902f8010dd02f40417f02f30111d02f0031c502ec041b902e80417f02e70111d02e6010dd02e5010cd02e20311a02df0311a02dc0311a02d60612002d50110402d4010f702d30114202d2011d002cf0316802ce010d702ca0402602c60415c02c5010e202c20301902bf0314a02be010d402bb0304502ba010df02b60403602b30313f02b0030eb02ad030eb02aa030eb02a7030e802a4030e802a1030e8029e030ba029b030ba0298030ba0295030b40292030b4028f030b4028b040f00287040f00283040f00281020ee027f020ee027d020ee027a030bd0277030bd0274030b70271030b7026e030b7026b030b702670400e0266010da0265011dd02640111f0263010f9025f0406e025e011db025d0110102590408902580111e0257010cc02530401502520114902510116702500104d024f011d9024d020c4024b020c40249020c40245040c00241040c0023d040c0023a03112023703112023403112023103112022e0310c022b0310c0228030c90225030c90222030c9021f030c6021c030c60219030c6021603115021303115021003115020d0310f020a0310f02070310f02030412b0202011030201010b30200011d401fc0418b01fb010d101f7041aa01f6010d801f5011d301f10413201f0010f401ef010b201eb0414501ea010ff01e70304a01e40313901e30110a01e00304201dc0402d01d90316401d8010fc01d40415401d30110701d00302301cd030ae01ca030ae01c7030ae01c6010dc01c5010ce01bf0600501bc0317101b90305701b60305401b30317101b00305701ad0305401aa0317101a70305401a40305701a20204801a00207b019f011d2019d02048019b020a101980303f0197010e70195020a10194010e70192020a1018f0303f018e0110b018d010de01890403b0187020a30186011d101850110b0184010de01800403b017f011de017e0110b017d010de017b020a301770403b0176010fe0175010d201730207901700304e016f010fe016e010d2016b0304e01690207901660304e0165010fe0164010e60163010d20162010fe0161010d2015f02079015c0304e015b0107801580302a01550302a015401078015202021014f0309a014c0309a014a020210149010e101470209f01440301d0143011080142010e101400209f013d0301d013a0301d0139011080138010e10137011df0136011080135010e101330209f01300301d012f01119012e010fb012d010d50129040320127020750123040320122010fb0121010d50120010fb011f010d5011d02075011904032011504092011104062010c0500001080409201040406200ff0500000fb0409200f70406200f20500000ef030ab00ea0508d00e70300b00e4030ab00e1030ab00dc0508d00d90300b00d40508d00d10300b00ce030ab00c90508d00c60300b00c5010f800c20306b00bd0506600bc010f800b90307200b40506600b3010f800b00307200ad0306b00a80506600a305066009e05066009d010f8009a0307200970306b009601102009303086008e05081008a0407d008505081008401102008103086007c0508100780407d00740407d007301102006e05081006d01102006a0308600650508100610407d005e030a8005a0405a00570301200530405a005003012004d030a8004a030a800460405a004303012003f0405a003c030a800380405a0035030120034010f60033011050032010b1002f030a5002e010b1002b030a50027040960026011050025010f60024010b10021030a50020010b1001d030a500190405e0018011050017010f60016010b10013030a5000f04096000b0405e000a011050009010f60008010b100040409600000405e,
  0xb502d309d4314083c285808c346070c03e03a00e7066402f02b01898088340009c048238829323848e0237c28f01ac8de01b08dd01a806923708db0a4828e23688d90a448d80a408d70a3428c019c068235a0210b482d10b402cf0b3827c09f427b235431009d027309c830f2350271234c1980c4c31223488d109b826d079026c234026b233c1e30668197233831109a026a233426923308cb06042842328283073c2cd23242810a088c806001ce0b2c2cc231c28023188c505fc3410b242ca231027f09f88c30cea0200b203390b182c7097425c230825a096425b0b142c40d0c8c1094830a0c24251094033b230030e22fc24c22fa01f22f4193092c8bc09281ea22ec30d092024922e81e906488b922e08b7091c2460c3030b099026322d88b5075080005ec2c20b0c8b409888b309841d305e834222c82c109788b1098025f22c201e0c043000bfc2fe0aa02a720002a608b422c08a822b22bc2fd0bf02fb0be82a50a908000a8c227089822808a48ae0be42f80bdc2f60a882a120002a00888225088c22422b43380cdc3360cd43330cd02f50bd0800200023808dc8ac22ac23620008aa0bcc80020003320cc4330200080022a48a808d4234229c2f20bc601d229832f0cb832d200080022948a408cc232200201c0b002bf200201b0af82bd228c80020008a222842ab0ab017605d601a20008a0227e0190adc2b90ae0800200080022781740af089d227089b22682b60ad42b420008000aa42aa0aec2ba2264898225c2b10acc2b22000800200089605cc1870bb82f00bbc2e322548940b742e00b7c2de20002e20b8480080620170b702db224c1860bac2ed0bb02d80b6a0160b6480006142d50b5e0150b588000ba02ea0ba480022488912000800224080020001840a6088f0a5c800200088e090c8000ca832c0cac3290ca03272234800200088c222c242090488a0c983250c902940a542962000800090023f22243210c8c32280508002000888221c23e08f48860c8031f0c783060c143080c1e01306381710c7031b0c7421c0c643180c6829f0a7829d0a7088506341700c543160c5c21b05bc30322103020c1018c220c2990a6c29a2000882220488021fc80021f887d200087c200087b086818b05b82170864218085821508502130848211200201221e8221088021f07781c8093c33c09ea01109e418200dc03600d487909bc87809c0877065802621d80250960257095817c0164875016019121d004721cc046093887209341af06b81ad06a81ac06ac1a806a41a706981a506901a206841a3068019f0678142050414004fc13e04f413c04ec13a04b412c04ac12a04a4128200080020001be06fc1c107001bb06f01ba06f41b906d81b806dc1b506d01b306c81b006c4148051c146050c145051013704e413804d013604d413104cc13204b813004bc019006001700581880d1c21e07340a502900a2028c34507600cc032c0ca032421d05b40230090022008425509e005f0d1015a0564158055c1560554154054c1520544150053c14e053414a053014b052420708182080814204080c200080820107fc1fe07f41f107cc1f207bc1ee07c016a05b016b05a4168059c16605941640584162058c15e058015f057415c056c20e083420c082420b0828800200080007f01fb07e81f907e01f707d81f507d023008bc22e08c41dd049c33f0ab42b00abc2ae05dc2e70b982e40b941830cf823a08e423c08ec1c2049825321c487009501d7017886f017424521b824407ac057015805500f403c21b486c09d886b09dc1d2099c26621a8265079403480400330488121048011f047811d047011b046818a05c800e003400c2000869803c28b21a028a219c07421988652190070218c2890a20862218407301bc860217c2870a1885e217406e01b40722170071017005b02d00b30cf485b01680f203c4054014c052067600e03c019c03bc0ee216805101401ed0640859216004f01380f403d480007b018f013485701308560d2200d21540f321500490128853012c1d605e40b2214806601948510754178018c85001900b1213c84e018884d213019b803084b21280af02c0849018406002b803b212084700e003a00e40ad2118032802c0e503980e403880e300c403021140ec03b484400b884307a019521080eb00b402c210402b210002a079c1940d241e620fc0ea03a483e00a402808401d105f8045011083d20f00ab02a883b010c83a01081d005f483920e083702a404120d804000fc80003640d8036808c0228089022c00b0028835002400820000d703580d502200870218085001c00620d0005001080003500d30348084020c082020400300088330004000045c11904600cf200080003400d120c8014005411604541140444113044883120c082f200080020b8012004c0ce200080020b40cd200082c0044110043810f802882b20a88002000829003c01007300a0027c0a1025c096200200902601cb20000a8029e008801c828025409407288270298826027009d02780920244800024c090023408f200200602388002000800209480007248242000823026809b02641dc03180c8031c822208482002fc81f200080002e00b702f80bd801600420001db03140c4030c800207a003800881d20008002070800206c81a02d80b507680bb206480002f080007640c203040c002e4818205c0ba20588002000815200010b043410c205081320008002048020007c800200081101e4800204001e042810904201050418107200080001dc078203c01d007080e800407601d4104040c102203480c2000800200001b00681c7078812503fc100040480b03f80fc03f40e103800de037c1e1071812403ec0f903ea00003d80f703e008001fc07e01f41e0071412320288092020807200080620008002014804200c1df071080003700dd036c802200407a01f007b,
  0x5a000844a0040152004014a002814a04685480008552004814a0049058042895a0048158042915a00085500008552002814a00295520028158000854a002015800291520028158050855a00405500008458010044a002884a0028152000894a0049552000845a01089580048150000844a002014a002015a0008552204944a002014a0040148044845a000884a00488580100552042895a000855a0008d4a042845a0528952000855a000855800481520428958042a95804429580022952000a548042845a00201580429d58042844a04284581039558002815800281520040958002815804485520008548042845a00c045201005520008448002815201005520020148002015a002815a00c844a002015a000a15a002014a002814a00295580029958002814a042845e04a845a002845a04284480428448002815a002055a1029948002015a0048158002815a002815a00209501049958002095a00281520020148002014a0048158002815a00085500008458048055200808500008452042885204288580028850008085a002095000209520088950002095a0088450008895200281520028158004014a002015a00208500008848004105000088480060448000845000089580028148000895a002815a0041458002814800085480008558012044a0008458006014800085500020858002015a00088580048148004094a0040558002015820a89520020148000895a0108450002085000201500008448002145000084580100848004144a00084480008458004015000088520028152000885a0080450000855a0028148000845a0108552002815a0100458000885801485580148858014894a000845c00a05580020558002054a002055a0008448002055810c0558042844a000855800085580100152002015a002184804214480008450010844a0008450010844a0008450002014a002055800c055a000845a004045000488500008458000844a000855800c055a002055a0021c480020558000854a0020558012015a143145a000845a000845000088520048450004845a10c095a000844800084500008558042844a0008958000845a00088,
  0x20a812c80b284000a8100044165080001285d4a1005d0801250ba942004811024a00122048a5200501000458914a402d140048808296801404001162452d0080c08588042c4000808000468858802ad42006810ab508018042ad42010ad001c304581c0015800381021d600080402914004880a2948014040011624529002160012204095800501000458812b0001080100508a5000320400108114a0000420040142a05800c81000420540b00015a0021002116803010001100422d0005780084022f1800c0400044045e300053801604000428030b00010815618001c300581000658003810c1d60008040015e0020100702045e1402f08002010080c0050200885000889000468450200010a0042c0004404582022c100042c12a488012044a92200601004548052240011a214100004408504002810008280ab0a800a042ac2a004010055600581400116145ac0020481582c40b58005010004684588000118116200081604588001112256a112b508042644ad4200601000458816a00081220a89102d40014042055c00e8500042805c04001080570508b4c00080402d080021d08b4c8008040190a1570d00148805c042ae1a0048100642800ab00052201601001560012040010c1960700b42800c1c0010a1968700045885a2400812004ad10b4480140400116105a80020481502c40b50005010004c0412b0021080028108256000804001301542100842000a042a8420020100043005a042ad0c0030700042800cb401110004ad02b44803a642ad1200601⟩
def t4 : Table := ⟨1116,58,0x7bece406404907defb3901901225a79ace007c04d085f5b3715715f1ec698cdac94354a8736b250d52a169a570c927ba7be7d40d6a31ec1e09ee081a887c87867b0206a21f21e10f9354a85a68698cd81a6a009c0b001f2bca6d08508106aa169a1a6336b250309827b679a7d00c2609ed9e608604896a7bece40641225a9ef9f59f37a27da79e7ca785e85f69e79f29e10507da79e7ca785e89f69e79f289d7a17da79e7ca274141f69e79f289d0507da79d6242a5e85f69e75890a97a27da79c21c571e85f69e708715c0507da79c21c571e89f65e09a64180507d9782699061e89f65e09820ae0507d97826082b9e89f65e05ed5e67a17d97817b5798141f65e05ed5e60507d97817b5289e89f65e05ed4a27a17d97817b5289e89f65e008c1637a17d978023058c141f65e008c1637a17d876a782609e85f61da9e05ed0507d876a7817b5e89f61da9e05ed7a27d876a780231e85f61da9e008c0507d876a780231e89f61da89c0b07a17d876a2702c0141f61da89c0b00507d876979e7c9e89f61da5e79f27a17d876979e7c9e89f61da5e75890507d876979d624141f61da5e70877a27d876979c21de85f61da5e70870507d876928c2ade89f61da4a30ab7a17d876928c2adef9f5b3715715f79d7d67ce76a781ef9f59f39da9e079d7d67cc79c3cde75f55f49ed1e679d7d57d17b97b1e69f49ed9e6b3879a7d27b679a7d1e69f49ed4a20aa7d57d27b479a7d1e69f49ed1e69f479a7d27b47997cdf55f49ed1e65f37d57d17b97b1769e69f45ee5ec5da7d67ce76a7827b9e65f39da9e09ee5907ce76a7827b8b19f39da9e09ee7d67ce76a782609e65f39da9e05ed7d67ce76a7817b5f59f39da9e008c7997ce7687a27d9641f39da1e89f65907ce7687a17d8b19f39da1e85f67997ce7687a17d9e65f39da1e80225907ce7687a0089e65f35e89f61da5907cd7a27d8768d59f35e89f61da2c67cd7a27d8769641f35e85f65e07997cd7a17d9780d59f35e80228132c67cd7a008a04de65f35e80228135907cd7a008a04de65f35e80220065907cd7a0088018b19f35e80220067997cc79e7ca275e65f31e79f25e17997cc79e7c8785f59f31e70f341e79e7ca7867b27a15e1f29e19ec9e85787ca7867b1768ab5f29e19ec5da79e7ca7867b1769e79f29e15830a85787ca78560c2a0ab5f29e15830a85787ca784234575e79f29e108d15d2ad7ca784234575e79f289d0b19f379e7ca2742c5621e79f289d0b10197bd7c97867b0781ef5f25e15ef5f279e7c97857bd7caa21f21e19ec5da2ad7c87867b1769e79f21e19ec5da7bd7c87867b0781e79f21e19ec1e079e7c87857be7d5ef5f21e15ef9f57bd7c87857bd7c9e79f21e15ef5f279e7c878560c2a2a21f21e10f942079e7c87843e50825a9efb390190127ba7bece4064049ee9ef9f5b3715796a7be7d67ce769ee9ef9f59f39da7857be7d67ce769e15ef5f25e19ec7857bd7c97857bde15ef5f21e19ec7ba7bd7c87867b1ee9ef5f21e15ef7857bd7c87857bde09ee9efb390197827ba7be7d6cdf249ee9ef9f5b377827ba7be7d67cf249ee9ef9f59f37827ba7bd7c8785f45ee5ec5da5e77827b97b176979df49ed9e6b3801f9827b679a7d27b5f49ed9e69f49ed9827b6798218589e05ed5e69880af5947b579a6202bcb09ed5e69880af7817b57997ce769651ed5e65f39da2c27b57997ce769651ed5e65f35e87817b57997cd7a1651ed5e60861622c27b5798218589e05ed5e60861625947b52882aa60de05ed4a20aa9837d27b52882aa60df49ed4a20aa5ec7817b52882a97b1f49ed4a20aa01e7817b52882a8079f49ed1e69f49ed7817b479a7d27b5f49ed1e69f45ee7817b479a7d17b9e05ed1e65f39da7d27b47997cc79de05ed1e65f31e77867b27a27da79d5f1ec9e89f69e77867b27a17d87695f1ec9e85f61da2a97b27a17d8769e19ec9e802240c2a97b27a00890315f1ec9e802240c7867b27a00880195f1ec9e80220062a97b27a0088018aa5ec5da5e79f27b97b176979e7c9e19ec5da5e79f27867b176979d7d55f1ec5da5e75f52a97b176979d7d5ee5ec5da5e75f57b97b176979d625e19ec5da5e75897b97b176979c21caa5ec5da1e89f67867b17687a27d95f1ec5da1e89f657c7b17687a17d9e19ec5da1e85f67867b17687a00895f1ec5da1e8022a8c7b07827b97b1e19ec1e05ed4a27867b07817b4799ec9e89f69e79f27b27a27da79c21dda1e89f65e09a67687a27d9782609da1e89f65e05ed7687a27d9780231f35e89f61da9e07687a27d876a271f35e89f61da89c7687a27d876979df35e89f61da4a37687a17da79e7c9da1e85f69e75897687a17da79c21df35e85f65e05ed7cd7a17d9780231da1e85f61da9e07b27a17d876a271ec9e85f61da5e77b27a17d876928dda1e85f61da4a37687a008a04e079f35e802281381e7cd7a008a04d355da1e802281348d7cd7a008a04d235f35e80228131837687a008a04c60dec9e802240c8867687a0089032219ec9e802240c4197687a0089031065ec9e802240c1887687a0089030621ec9e80220069507cd7a008801a031f35e80220065577b27a008801904dda5e79f29e19ec7da79e7ca7867b1da5e79f29e15837da79e7ca784235da5e79f29e108d7da79e7ca2742c5f31e79f289d0b17cc79e7c97857bdda5e79f21e19ec7cc79e7c87867b1f31e79f21e15ef76979e7c878560dda5e79f21e10f976979d7d67ce769da5e75f59f31e776979d7d57d27b5da5e75f55f45ee7da79d6242a6289da5e75890a98a276979d6242a5799f69e75890a95e67cc79c3cd079035f69e708715c9c476979c21c572711f69e708715c40676979c21c571019f69e708715c3247da79c21c570271da5e708715c09c7b679ace007c04ded9e69f49ed9e67b479a7d27b6798a95e69f49ed4a27b679a7d27b4799ed1e69f49ed1e67b479a7d17b97b1ed5e69880af9da7b579a6202bd0e1ed5e69880af1577b47997ce76a781ed5e65f39da1e82a57997cd7a27d9ed5e65f35e89f62a57997cd7a17d9ed5e65f35e85f67b57997cd7a0088a95e65f35e80222a57997cc79e7c9ed1e65f31e79f27b579821858a035ed9e60861625517b5798218589544a95e60861625512ba7867b27a27d9f29e19ec9e89f67ca7867b27a17d8ae9e19ec9e85f67ca7867b27a0088ae9e19ec9e80227c87867b176979df29e19ec5da1e82ba7867b07817b5f25e19ec1e05ed7c87867b07817b5f21e15ef9f59f37c97857bd7c9785f21e15ef5f25e17c97857bd7c8785f21e15ef5f21e17ca78560c2a20e1f29e15830a85da7c878560c2a1769f29e15830a81507c87843e5081a89f21e10f942041a7ca784234576559f29e108d15d41276a7827ba7bece5da9e09ee9ef9f576a7827ba7bd7c9da9e09ee5ec5da7b07827b97b1769f65e09a641881476a7826082ba785f65e09820ae9e17d97826082b9275da9e09820ae49d76a7817b579a621f65e05ed5e65f376a7817b57997cdf65e05ed5e608676a7817b5798219f65e05ed4a20aa7b07817b52882a9ec1e05ed1e69f47b07817b47997cdda9e05ed1e65f376a78023058e019f65e008c1638067d978023058d711da9e008c1635c476a78023058c28df65e008c1630a37ce76a7827ba7bdf39da9e09ee5ec7d876a7826082b9f39da9e09820ae7d876a7817b5799f39da9e05ed1e67ce76a78023058df61da9e008c1637d876a2702c27b5f61da89c0b05822be76a2702c1609f61da89c0b001f7d876979e7ca785ec5da5e79f21e17b176979d7d67cdec5da5e75f55f47d876979d6242a5ec5da5e75890a97b176979c21c571f61da5e708715c7d876928c2ae624a85da4a30ab9897d876928c2ad7c9f61da4a30ab0182be7687a27d9780a85da1e89f65e07ce7687a27d9780af9da1e89f61da7b17687a27d8768a85da1e85f69e77b17687a17da79caf9da1e85f69e77ce7687a17d8768a85da1e85f61da2be7687a008a04dec5da1e80228137ce7687a0089030a85da1e802240c71074a55c57e235c41d295715f41e71074a55c57c7b1c41d2550164819710749540591219c41d25501641f358d71074a55c57d5c9c41d295715f58d7107495405915c9c41d2550164782699062051089e09a64188141f6a68698cdac94355e75890a98a20aa2ae6242a62882a80d1890a98a20aa79d6242a579a7d0ab9890a95e69f40346242a579a7d1e75890a95e65f30346242a57997ccab9890a95e65f32ae6242a5798218b15880af9da89c79a6202be7687a0b15880af9da1e80306202be7687a1e69880af4380462c56202bd0e01180c1880af4380460306202bca6d085e69880af15715f2c56202bc55c57c0c1880af15715f78560c2a20e0118aa9830a883804604c60c2a20e0118aa9830a85da4a304c60c2a176928de15830a85da1e82aa60c2a17687a0131830a85da1e878560c2a0540590aa9830a815016404c60c2a0540591e09820ae9e19ec2c16082ba7867b0121820ae9e19ec7826082b92742c4b05820ae49d0b10486082b92742c55116581f80680c54459607e0180515116581f41482254459607d0507d95116548c16380654459523058d7115116548c1630a35445947b579a621511651ed5e65f35445947b5798219511651ed4a20aa54059206504a2315016481941241f5405920650486095016481901241f54059121858a035501644861625515405907ce76a781501641f39da1e85405907cd7a27d9501641f35e85f65405907cd7a00888c16380695016423058e0180520888c16380601442223058e0180507d88c1635c41d295723058d7107495408c1630a30ab98923058c28c2ad7c88c1630a30ab01821858a0360620508616280d81800c21858a03506d0788616280d1890a921858954459607c8616255116548c2185895445947b55715f88d15d95655c57e2345750495715f41e80d81855c57d07a03521d5715f41e80d18955c57c7b27a27d95715f1ec9e85f655c57c7b27a00895715f1ec5da5e755c57c7b17687a15615e88715c9c455857a21c5710195615e88715c09c5585790620510895615e4188141f655857906101904d5615e4184060145585787ca7867b15615e1f29e15835585787ca7842348d15d95615e8872345765585790608d15d95615e1f223457504907d0508d15d41241f01321c57271074a55c8715c9c41d255021c57101955c57c8715c40601482221c5710180510888715c4060141f621c570c927ba7bc8715c09c0b09ed21c5702702c16088715c09c0b001f74a55c57e234574af15715f88d15d01955c57e234574af15715f41e80d01955c57d07a035d295715f41e80d2bc55c57c7b27a1d295715f1ec9e8cdc55c57c7b27a00655715f1ec9e874a55c57c7b1768af15715f1ec5da01955c57c7b17695d95615e88715c06555857a21c5701955615e4188145765585790620515d95615e4184060655585790610195d95615e1f29e10655585787ca7856255116581f80607a54459607e0181e95116581f41458954459607d0516255116548c16307a54459523058d625511651ed5e607a5445947b5799625511651ed4a201a540592065049d25501648194122a054059206504806950164819012749540591218588a815016448616201a540591218589d25501641f39da2a05405907ce768069501641f39da01a5405907cd7a1d25501641f35e82a05405907cd7a1e10f94206a21f27843e5081069061e70f341e40d41b79c3cd079034624134d59f35e89f604d3567cd7a008b250d52a169a1a62742c67ce76a7809d0b19f39da1e82742c67cd7a27d89d0b19f35e80222742c56202be7689d0b15880af4382742c56202bc55c9d0b101941288c2742c406504907c9d0b10194121822702c27b579a6209c0b09ed5e65f32702c27b57982189c0b05820ae9e12702c16082b92749c0b001f80680c2702c007e0180509c0b001f4148222702c007d0510889c0b001f4141f66202be76a2702c1880af9da1e89f66202be7687a17d9880af9da1e80226202bd0e011a28d880af43804649c6202bca6d085081880af15715f88d6202bc55c57d079880af15715f1ec6082ba7867b27a1820ae9e19ec1e06082b92742c67cd820ae49d0b15886082b92742c4064a30ab9890a98a228c2ae6242a5798a30ab5f29e19ec28c2ad7ca78560ca30ab5f29e108d28c2ad7c87867b0a30ab01881482228c2ac062051088a30ab0188141f628c2ac06101904ca30ab0184060142882aa60c2a20e0a20aa9830a85da2882aa60c2a0540a20aa5ec9e85f62882a97b27a0088a20aa5ec5da5e72882a97b17687a0a20aa01e9511652882a807a036060a20aa01e80d4872882a807a034625890a98a20aa9836242a62882a97b1890a98a20aa01e6242a579a7d27b5890a95e65f35e86242a57997cc79d890a95e608616260c2a20e011a28d830a883804649c60c2a176928c2ad830a85da1e89f660c2a17687a17d9830a85da1e802260c2a0540592065830a815016448660c2a05405907cdda4a30ab9890a958c28c2ae6242a4468a30ab9890a976928c2ad7ca785630a30ab5f29e111a28c2ad7ca785da4a30ab5f21e111a28c2ac062051da4a30ab01881458c28c2ac062051630a30ab01840611a28c2ac061019da4a30ab0184062a62882aa60c2a1ed4a20aa9830a87b52882a97b27a0a98a20aa5ec9e87b52882a97b1768a98a20aa5ec5da2a62882a807a545ed4a20aa01e80d2a62882a807a035f289d0b19f39da2b92742c67ce769f289d0b19f35e82b92742c67cd7a1f289d0b15880af2b92742c56202bdf289d0b10194122b92742c4065049da89c0b09ed5e65702702c27b57984649c0b09ed5e676a2702c16082b95c09c0b05820ae1192702c16082b9da89c0b001f8065702702c007e0184649c0b001f806a802702c007d051da89c0b001f4145702702c007d0504649c0b001f4147842345765585795f88d15d95615e04d234576558579e108d15d41241f04d23457504907d5f88d15d41241f78023058e01a5416548c16380695004a23058e018051e008c16380601459523058e018051e008c1635c41d259523058d7107481288c1635c41d204a23058c28c2ad6548c1630a30ab78023058c28c2ade708715c9c41d257a21c5727107480d48715c9c41d257a21c57101955de708715c40601403521c5710180515e88715c40601479c21c570c927b9e708715c09c0b057a21c5702702c00d48715c09c0b003221858a0360616448616280d81879821858a0360600c88616280d41b79821858a03506d6448616280d41b59121858a034625e60861625511655912185895445940c8861625511650e011a28c2ae624380468a30ab5f20e011a28c2ac0603804649c0b09ed0e01192702c16083804649c0b001f2bd0e011a28c2aca88380468a30ab2bd0e01192702c0a883804649c0b07a008a04e07a5441482281381e95105108a04e07a5441482281381e80d05108a04e07a035e802281381e80d05108a04d3567cde80228134d59f305108a04d234575e802281348d15d05208a04c60c2a0144228131830a87a008a04c60c2a1e802240c8861620520890322185881482240c419556051089031065559e802240c4195567a00890310650481482240c419412051089031065049e802240c1880af0520890306202bc1442240c1880af7a008801a5405901442200695016405208801a540591e802200680c88605108801a0322181482200680c4197a008801a0310641442200680c4197a008801a0306201482200680c18805108801a0306201482200655715f05108801955c57de802200655715f7a008801904e0781482200641381e05108801904e0781482200641348d7a008801904c60c1482200641318305108801904c60c1b82181f80680c04d08607e01a0301342142081901204d085081a887ca9b42142041a6a004d085081069a829b42142041a41804d0850810690601282081981282004a08206604907c1282081901282008508206404a0801282081901241f08508206404907cf94206a21f21e1085081a887c87842142041a6a009c3e50810690610182142041a41840604a0810690610182181f80680c88604907e01a0322196581f80680c81a2c007e01a0320682181f80680c81a04907e01a0320682181f80680c41959607e01a0310641241f80680c41908607e01a030620b001f80601482204907e0180520881241f80601442259607e018051088b001f8060144222c007e0180507d81241f8060141f659607d052088018b001f41482200604907d0520880181241f41442240c2c007d0510890316581f4141f69e704907d0507da79cb001f4141f69e72c007d0507d87696581f4141f61da04907d0507d87681241f01381e95104907c04e0780373801f01342181f06d07a54459607c1381e95116581f04e07a544595230aa01e95116548c06d07a5445952301b41e9511651ed04e07a5445947b41381e80d8188142a807a0360620515f41e80d8184062a807a0360610181381e80d81840657d07a03521c570aa01e80d48715c04e07a03521c570aa01e80d1890a957d07a0346242a41381e80d1890a906d079035a8c7b0f341e40d41b41e06d07903506d078f341e40d1890a904e0780360610181b41e00d81800c04e0780360600301b41e00d41b82104e07803506e0841b41e00d41b41e04e07803506d0781a81b82181f80603506e08607e0180d41b41e95116503506d079035a8c0d41b41e40d41b03506d0780360601a81b41e00d81806a06d07803506c0d41b41e00d41b03206a06e08607c0c81a81b41e00d081069a802702c02041a41840641303206906101904c0c81a41800c26008206604a0820640c41981282081908206604907c04c0c41955615e8870310655585790600c41955615e1f259206504a23058cb101941288c16303106504a23058cb101941241f80659206504907e0180c41941241f8062c406504907d0500c41941241f4145920650486082b8b10194121820ae0310650486082b80c41901288c16308206404a0820640c41901282081908206404a0810680c41901282041ace406404907e0196481901241f80603106404907e0182081901241f01303106404907c04f3901901225a9ef03106404896a7bcab01881482281303606205208a04d5e418814422006699062051088018ab0188144220060360620510880180d8188141f65e06990620507d97815e4188141f65e02ac0620507d97815e4188141f61da2ac0620507d87680d8188141f61da03606101904e0781a41840641381e06906101904d2340d81840641342157906101904d084ab01840641342106906101904d0841a418406413183579061018052088ab0184060148220360610180520880d8184060144222ac061018051088ab0184060141f60360610180507d80d81800c4198120360600310655580d81800c4190120690600309827b41881482281381e06205208a04c60c0601482240c8860180520890310640601482240c18807d05208801a5400601482200695007d05208801a0301f41482200655701805208801904c0601442281381e01805108a04d3540601442281348d01805108a04c60c1f41442240c41907d0510890306201881442200695001805108801a0301881442200655701805108801955c188144220064130180507da79e7c81f4141f69e79f207d0507da79d624060141f69e758907d0507da79c21c060141f69e70870620507d9782698188141f65e09820180507d9782608060141f65e05ed0620507d97817b4188141f65e008c0180507d97802301f4141f61da9e00620507d876a270188141f61da5e707d0507d876928c2281381e95116507c04e07a5445940641381e80d81808a04e07a0360600641381e80d48708a04e07a0346240641381e80d18901904e0780360601f01381e00d81807c04e07803506c228134d59f35e808a04d2345765580641348d15d95608a04d2345750480641348d15d41207c04d08607e0180641342181f80601904d085082064064134214206a201904d085081068228131830a883801904c60c2a20e0228131830a85da01904c60c2a1768228131830a815001904c60c2a05401941288c16380606404a23058e0181941288c1635c406504a23058c28c1981282081981206404a0820660481981282081901206404a0820640481901282041a41806404907e01a0301941241f80601457504907d0520881941241f41482257504907d0510881941241f41442206504907d0507d95d41241f4141f657504907c04e0781981241f01381e06404907c04e0781901225a9efb3906404896a7be7d4194121820ae9e10650486082b92741e80d81881482258a0360620520881e80d81881442258a0360620510881e80d8188141f658a0360620507d81e00d81840641307a0360610180501e00d81800c41958a0360600310641e40d6a31ec1e007a03521c5727101e80d48715c40607a03521c5702701e00d41b82181f58a03506d07a5441e40d41b41e40d07803506d0790341e40d41b41e00d07803506d0780356280d1890a98a207a0346242a62881e40d1890a98a207a0346242a57980680c88616280d08903221858a0342240c88616255101a0322185895440680c81a81b82101a03206a06d0780680c81a41840601a0320690600301800c4198128200890310655585781800c41955615e01a03106504a2302240c41941241f01a03106504907c2240c41941218201a0310650486080680c41901288c06003106404a0800680c41901241f06003106404907c0680c41901225a0600309827b67980680c1880af9da0890306202be7682240c1880af43801a0306202bd0e02240c1880af29b0890306202bc55c0680c1880af15708801a5405920642200695016448658e01a540591218220069501641f308801a0322185881f80680c88616207e01a03206a06c1f80680c81a41808801a0310650481f80680c41901208801a0306202bc1f80680c1880af57101955c57e2342200655715f88d08801955c57d0782200655715f1ec08801904e07a0341840641381e00d06101904d2345742200641348d15d06101904d08607c1840641342142008801904c60c2a0184064131830a807e0180520890315c40601482240c58e018052089031638060148220060610180520880196380601442281357101805108a04c184060144228135710180510880181f8060144220060610180507da79d638060141f69e75710180507d97801f8060141f65e0⟩
def d4 : Batch := ⟨⟨787,3251,0x10000000000010000000000010002000000000000000000010000000100000000000000000000000000000000000000000001000100080000000000000000000800040000000000020000000000010001000000000000000200000000000000000003000000020002000000000000000100030000000000000001000000010001000000010007000500020001000200030000000000020000000000000000000200000000000200000000000000000000000000000001000000000001000300010000000000040004000800010000000300000009000000040002000400020000000100020000000000010000000000010001000000020009000100000000000000000000000000000001000000010000000000000000000100020002000000010001000000000006000000000000000000040001000000000000000100000000000300000000000000000001000000000000000300000001000000000000000000000004000000000003000000020000000200010001000000000000000000000000000000020001000000000001000000000000000d0002000000010002000900020002000000040005000000000002000100000000000000000001000000020000000000000000000300000019000000000000000000000000000000000000000000010000000a0006000300000000000000020000000000000000000000000001000200000003000000010000000000040000000000000000000200000000000000010000000000010000000000000002000000000003000100000002000200000000000000010004000000000000000000050002000000050005000000000001000000000000000200020000000000000000000000000001000100000002000000000000000000030000000000020000000000000000000000000000000000000000000000010001000300000001000100000000000100000000000000000002000d00030001000000000004000100000000000000020007000000030000000800060001000000000000000000000000000000000000000100030002000100020000000000010005000000000000000000040000000000010004000000020000000000050000000000000001000000000000000000000000000400010000000000000000000000000000000400000000000100010000000000000000000000030003000300000000000100000000000000000006000000000000000100000000000a00000000000000000002000000040000000000020000000a000300000004000300000000000000000000000000000000000100010003000200010000000000030000000000000002000300000000000000000000000000000001000000000002000000060006000000000006000000010000000200000000000100000000000000000003000000000000000300000000000100000000000000010002000100000000000000010000000000020006000000000000000000000002000000000000000100090000000100010000000200000001000000020000000000010000000000000000000200010002000000000000000000010000000000000000000000000000000000060001000000020000000000000000000000010000000000000000000000010000000000000001000100010001000000000006000100010006000000010001000400010001000100000000000000000000000400020001000000000000000000000005000000010005000000000000000000000000000100000000000200000000000400020001000100000000000000000002000300010000000000000000000000000001000000000000000000000001000000010000000000000000000300000002000000000000000100000009000000030001000100000000000100000000000000000000000000000003000000000000000100000000000000000000000000010002000000000000000000060002000000000000000200010000000100000001000000000000000200000000000000000000000100010003000000040000000300000000000000000000000000000000000000040000000000000000000000070000000000000000000100000000000000000000000100000001000200000001000000000000000300050001000200000000000000010000,0x7c1fffffff841fffc3ff83fffffe107c1f08041003e007c1ff801ffffe0ffc1ffffe20ffe0f8002f87e0f83ffffc1ffffff003ff07c00ffc01ffffff87ff00000f801f07c00f83fffffe0f845fffffffffffffffff803ffffff0fc20f801ffffffffc1fffc00003ff0ffff0001ff8000f8000f801ff801fffc01ffc5fffc000001ff83e1f801ff87e007c010000000000f8000ffffff801fffc0117c1fffc00f83ff0000007fe0003ff003e00041ffffe0ffc21f841f00000000000001fffc1fffc00ffffff83e0003e2183e00fc1fffffff83e007c00103fffffe00001f003e0ffc00007e0f801f0ffe0f83e2007e0fffe2ffffff801ffffffffc000000000000f83e107fe1fffff0ffff07fe00001f07c1f0fc0107fff07fe00000000000ffc00ffc2000bfffffe0f83e0003ffffc1fffffffffe1ffc0008000fffe200000f83e00ffff0041ff801fffffff83e00000007fe007c00ffc1f07fe00001ff83e000c40ffc0007fe000000003ff0003f07c00ffc1f0ffff1001fffffff83e0f83ff083fff83e0000000003f007ffffc1ff80000001fffc0000000f83e0f8441fffff07fe0003e0f83e007fffffc0007ffffffffffffff83ff08be10005f0fc1ff8000f80000001ff83e2ffc00ffc00003ff0001f07fe0fffe0ffc1ff8040fffe10fc01f801fffffff83e0003ff08000fffe0ffc00f841ffffff0001f003ff003ff07fe00801fffc0007fe007fe0ffc2007fff00000f883ff8041003e000000003ff07c00083e100000fffe007fffffc3f07fe1f83e0003fff87fff83fffffffffffffffe0ffc0007c0007c3ffffe1f801f07fe0f83fffffe0f87ff07c0007fff07fe00001ffffe0f801fffc2007c00003e0f87fff8020f83e0ffc3f17fe0000000003f0001ff801f000000ffffffc5f07fff0001f17c1ff8420fffe0ffc1ff800007ffffffe0f8002ffffff801f07fe00ffe0f801f003e107fe0fffff07fe0ffc01f801f003e0f801f0003ff841fffc0017c20fffff0fc1f07c0000000f84400001f07fe0003ff0fffff83e000000003ff0001f0001ff80000001ff80001fc3fffc00f93ff07ffffffffffc02003fffffff07c0007fe0003e317fe1ffc20003e0f8400f83e000000003e007c01003ffffc00ffc1f0001ff801ff83fff83fff83ff18be0007ff0000007fe0f83e00000000000003ff0805f07c20fffe007fe007fe0fffff0002000000fffe000000ffc0000000f83fff801fffffff80000801ff801f07c1f07c20fffe007fff07c3ffffff07c3f0001f00000003e0f83e0ffc1ffffe007c21003ff07c1ff83e00003ff801f003e0003ff07fffffc1f07c00fffff17fff0003ff883fffc1ffffe0003fffffe0003ff0ffffffc1ff83e0fffe3ffc5f07c22f803ffffe1003ff0001ff83e1ffc00f87fffffe3f901f0001f0803ff801f007ff0fffff801f00000003ff003e007fe0ffc1f107ff0001ff801fffc0007c1f07c20fffe4f8c5fffc03003e20fffffffe00000007fe1fffe0f803ffffff07fff07fff003ffffc1f003ff07c0007fe007c000041f107ff07c00003e0ffc00f8041fffe0f8000fffe000000ffffffffe0f80000000418060ffc9ffffff0801f08000fffffffc0000000ffffff801f00000ffc6207fff07c1ff8000003ff17c3ffffe0fffff07fff07ffffffe0f8000fffe2f83fff8000ffc0007fff0fffffffe007c1ff87e2f83ff0001ff87fff83ff003e10000107fff07fe007c1f0001ff83e0f803ff8000fffe007ffff83fffffe0007e007fe0f805ff845ffffe0f8400103e0f83e0ffc7ff83ff0ffe00001fffc1fffc3ff83ff003fffffff0001fffc00003e000001ffc1f07fe1f83ffffc010ffff07c220841f0ffffffffffffff07fff0841ff87e01ffffffc1ff83ff0045ff87fffffe0f83ff17fe0f80000ffe2f841ff801fffc1f07fffffc0007fe007c03103fff8001f800007fff083fffffff08803ffc3f207e0f802007fffffc00f83e0003ff0880007fff08021ffc01fffe207fff07c00f800007c1f07c2117fe1f83fff841ffffe1fffe0f83ff07c5ff801f07ffff83ff003e0ffc1ff83ff000010001ffffe0ffc1fffc1f08000ffffffffe00ffff0001f003e1007ffffc00f803fffc00ffc1fffffffffe0003e0f801ffffe007c00007ff08be2fffe000020ffc02f87e0ffffffffe1ffffff83e0007e0fffe0ffffffffff07c3ff803ff800007fff0fc00f83e0ffc1f0001f0fffff83fffffffffc0007fff07fe0ffc1f103ff0fc1ff8020ffffffffffffc000fffff87e007ffff801ff8000f800107fe007fff0001ff83e0ffc0007c2107c0007fe0ffc2200801f801fffc200001fffc00003e0fffff08be1f8c9f0ffe01081f0001ffffe0ffc1f083e0f8000fffff07c00f87ff00000fffe0f83ff00000003ff00040fffe0000000fc00f844007c1fffc01ffc3fffc40ffc00f801ff803f0081ff84410fc1ff83fffffffffc1f003fffffe0fffffffc0207c1ff801f003e000000003ff0000007fe007fffffc3f07c0007c011000007c1f07fe007fff007ffffc2007fe00040007c1fffffffffffffc0107c40f97e1207e007fff083fffffe0007e1ffc02f83fff801f0001f000000001f00000f83e007ffff83fff801fffc1ff801f07fff00000f80000001f007e1f800000001003ff0801ffffff003ff07c1fffffff8000003e000000fffe007fe10ffff07c4007c1fffc00ffc20f8000fffff007e2f8000ffc1fffc0007fe000000fffe00001ff8000003e0ffc00f87e207c1ff87fffffe42fc1ff8c01f83e1fffe00001ff801f003fff8000fffe00001f07fe1f8800003e0ffc00f83e007c0007c0000001⟩,
  0x694022d306930127506920131406910120f069001285068f01346068e011c3068d0103e068b020e7068a0119906890102f0688010ac06870118906860134006850102706840104806830104806820129306810128f067f0206b067e01293067c0206b067b0128f067a0129306790128f06770206b06760129306750128f06730206b06720129206710128e066f02069066d02069066c01292066b0128e06690206906680129206670128e06660129206650128e066302069066102290065f0228c065d02067065b0206706590229006570228c06550206706530229006510228c064f02067064d0228c064b022900649022d10646032ce06440227c06420227c06410127b06400127b063d03272063a0327206390131006360327206350130f06340127106320226d0631011e4063001198062e02312062d011e4062c01198062a0226d06280226b0627011e306260119a06250119706230226b0622011e306210119a062001197061e0226b061d011e3061c0119a061b01197061a01311061703268061403268061301311061003268060e02283060d011cf060c01181060a022830609011cf0608011810606022830605011cf0604011810603012cd0601022810600011ce05ff0118005fd022cb05fb022cb05fa0128005f90134105f7022c905f50227e05f40117f05f2022c905f00227e05ef0134105ed0227e05ec0117f05eb0134105e90227e05e80117f05e70133a05e6012c805e4022c605e20225c05e10133905df022c605dd0225c05da0325905d8022c405d50325905d3022c405d00325905cf0125205ce0125205cd0134305cc0134305cb0125205c90225005c70230905c50225005c40130e05c30124c05c20133b05c10130e05c00133b05bf0133b05be0130e05bc0224a05bb011ea05ba0119305b90119305b70224a05b6011ea05b40224a05b3011ea05b20119305b00224805af011e905ae0119205ad0130d05ab0230b05a90224605a70230b05a50224605a30226305a2011d405a10117b059f02263059e011d4059d0117b059b02263059a011d405990117b0597022c20595022610594011d305930117a0592011d305910117a058f02261058e01342058b0325e05880325e0587012c10586013420583032a6057f0422a057b042fe05770422a057304226056f042fa056c032a30568042260564042f6056004222055d032a00559042220555042f60552032a0054f03336054c03333054a022370548022f40545033330543022f40541022f4053f02237053e012f3053d01236053c012360539033300537022340535022f105330223205300332d052e022bf052c022bd052a022ab0529011760527022ab0524032b70523011750520032b4051e022a9051d01174051a032b40519012bc0517022a90516011740514022ba0511032b1051001173050f01187050c032ee0509032ee0505042dd0504012e30500042dd04ff0118704fd022e104fb022db04fa0118604f8022e104f6022db04f3032eb04f0032d804ef0118504ec032d504eb0118404e8032e804e70124304e50229704e40124304e10332a04de0332704dc0224104d90329404d60332404d40223f04d10329404ce0332404cb0329404c90223f04c60332104c40223d04c00430504bd0331e04b90430504b60331e04b20430504af0331e04ab0430504a80331b04a70121c04a60118e04a50117104a203318049e0429c049a0429c04970331804930429c049003318048c0429c048b0121b048a0118d04890117004860331504850116f048203302047f03299047e0118c047b03299047a0118c04790116f047603302047303302047003299046f0118c046e0116f046d0121a046c0118b046b0116e046803217046503214046203211045f03211045c03211045b011de045a011c804570321f04540321f0453011de0452011c8044f0321f044e011de044d011c8044c0124f044b0133c044902279044801182044503035044401182044103035043f02279043d02025043b0226f043a0119604380226f04370119604350202504340119604320202504300226f042e0226f042d01196042b0202504280325604270117c04250205804220325604210117c041f02058041c03256041b0117c04190205804170204604150224d04140119104120224d041101191040f02046040c031ad0409031ad0406031aa0403031a70400031a703fd031a403fa031a403f7031a403f4031a103f10319e03ee0319e03eb0314003e80314003e50314003e20314003df0313d03dc0313a03d90312b03d60312b03d30312b03d00312b03cd0312803c9041be03c5041ba03c1041ba03bd041b603b9041b603b7021b403b5021b203b3021b203b1021b003af021b003ac0314603a90314303a60314303a30314303a003143039d03137039a03134039703134039403134039103134038e03131038b0312e038a0134703890121e03880118803840401603830121e038201188037e04016037d0134703790401603780134703770121e0376011880375011cd0371040a20370011cd036c040a20368040a20367011cd0366013450365011d80361040c90360011d8035c040c9035b01345035a011d80359013450355040c903540121d03530116d034f04021034b04021034a0121d03490116d03480121d03470116d034304021034201255034101255034001278033f0105f033e01344033c02159033a02159033802157033602155033402155033004151032c0415103280414d032404149032004149031d03206031a03206031703206031403206031103203030e03200030b031fd0308031f10305031f10302031f102ff031f102fc031ee02f90316a02f60316702f30316702f00316702ed0316402ea0316402e70316102e40315e02e10315e02de0315b02db0315b02d80320c02d50320902d20320902cf0320902cc0320902c9031fa02c6031f702c3031f702c0031f702bd031f702ba031f402b9011dd02b80112702b40422e02b00422e02af011dd02ae0112702aa0422e02a9011dd02a80112702a70117702a3042ad02a20133f029e042ad029d01177029c0133f029b0133f0297042ad0296011770292042e4029101183028d042e4028c011830288042e402870118302860133e0282042390281011c2028001126027f0133e027b04239027a011c20279011260275042390274011c202730133e027201126027002253026f011d7026d0205d026c011d7026a0205d0268022530266022440265011eb026203055026002244025f011eb025c03055025a022440259011eb0256030550254022760253011d202510203c024f02276024e011d2024c0203c024a022760249011d202470203c0245022760244011d202420203c023f03265023e011e5023c020330239032650238011e502360203302330312002300311d022d0311a022a0311a02270311a02260118a02250117202220300c02210118a022001172021d0300c021c0118a021b0117202180300c02170107402160107002140228a02120228a021101074021001070020f01074020e01070020c0228a020a0228a02090107002080107402070107302060106f02040228802020228802010107302000106f01ff0106f01fe0107301fc0228801fa0228801f90107301f80106f01f60207101f40206d01f20228601f00228601ee0207101ec0206d01ea0228601e80207101e60206d01e40207101e20206d01e00228601de020b301dc0205b01da0205b01d90133d01d80105a01d70105a01d60133d01d50105a01d20305201d0020f101cd0305201cb020f101c80305201c70119d01c6010f001c40205001c2020ee01c10119c01bf0205001bd020ee01bc011ed01bb0119001b9020f401b70204e01b60119001b5011ed01b30204e01b10204c01b0011ec01af0118f01ae011ec01ad0118f01ab0204c01aa011ec01a90118f01a70204c01a40304901a3010f301a20134801a101348019e03049019d011d6019c01179019b010b20199020650198011780196020630195011d50194011d50193011780191020630190011d5018f01178018d02063018c0119b018b010b1018a0106201890119b0188010b101870119b0186010b10184020af0182020600180020af017e02060017d010ae017c0103b0179030380176030380175010ad017203038017101032017001032016e020e5016b030e20169020300167020300165020ec01640102e0162020ec0161011e8016001195015e0202c015d010eb015c01194015a0202a0159011e70158011940157011e701550202a0154011e701520202a015101194014f02028014e01349014d011e6014b020e90149020280147020e90146013490145011e60143020280142011e6014002028013f01349013e01210013c02044013b011d1013a0117e0139012100138011d101370117e0135020440134012100133011d101320117e013002044012e020aa012c02042012b011d0012a0117d0129011d001280117d01260204201230303f01200303f011f010a9011e010a9011b0303f0117040890113040080110030d8010c040080108040040105030d501010408500fd0400400f90400000f6030d200f20408100ee0400000ea0408100e7030d200e40311700e1030cf00df0201400dc0311700d9030cf00d6030cf00d40201400d10311400ce0311100cc0201200ca020cd00c90101100c80101100c50310e00c30200f00c2011cc00bf0309f00bc0309600bb011cb00b9020a700b70209400b5020a700b30209400b00309c00ac0409000ab011ca00a80309c00a40409000a3010a600a2011ca009f0308d009e011c9009b03099009a011dc0097030c60094030c60092020b70091011dc0090010bf008e020b7008c020bd008b011db0088030c30086020b50085011da0083020bb0081020b50080011d9007d030c0007b020b900780310b00760201f00750101e00740107900730101e007003108006e02077006b0310500690207700660310500640201c00620207700600201c005e02075005b0310200590201a0058011e20057011c70056011250053030ff0050030fc004c040de0048040de0045030fc0041040de003e030fc003a040de0039011e10038011c60037011240034030f900300407d002d030f600290407d0026030f600220407d001e0407d001b030f6001a011e00019011c50018011230017011df0016011c40013030db00100307a000f011df000e011c4000b030db00080307a0007011df0006011c40003030db00000307a,
  0xf403cf0cf441c0b04800115c255014014004fc22020000f3081445100b405e017480020008002300380027409c0dd48000dd009a026c37f0dcc098026437e22fc09722f8096025437d2000093025037c0dc837b0dc4092024437a22f48bc0dc08bb024008f22e83780de436f22e408e22e08b70ddc36e22d88b5023436d0db037622d03ce20003cd0f303cb200034d22cc34c0d2c34a0cf033b200080022c833a10603390ce08b1105c33722c03330a2421f106841b0a2021e0cc88af0cc43300a1c222087432f0cb828620008000cb032d0a142210870800200032a0cac80022b880010648ad200201d0d6435a098c1fa200035809881f90d5c35609841f820003540d548ac22ae01c0f2a01b0f24353114c3c70f203510d481f70f183c50d408aa20008a90d3e01a11488a80d38800112c3c40f0c3c2806480011283c10f020180c688a720008a6805c80020003190c608000efc8a50c5c3160c3430c11548000c2c3090c2840f10388a42000416200044d1054800113080020003030a4c21508503020c042920c002ff0a442130bf42fe0a408a3105041310482fc228841010442fb0be83250c9026f20003220c8c26e07b83200c8426d07b43bd0ef88a10c7c26c07b026b07ac31e2280454227c89e200031c0c6c31d20008000e7c39e20002da0b6489d0b6c3fe0ff43fc0fec89c226c2d70b602d50b502d622683f90fe8899200039d0e7039b22608970b482d30fd83f50fe03f722582d00b448950e683980e642cf22508930b383f40fcc8920fc83970e5839520008002000449111c4480b9c89120003f1111844411148900fc088f0fbc88e0b988000b942e42000442110c2e30b883ee20002e00b84441110043f0ef08000eec3ba0e983a5078c3a40e8c3b80edc3b622343b30ed43b422303a207888000ec43b220003a10e801e10ee488b0eb83b00ebc1e008043ed0fb08000fa43eb0fa83dc22283da0f6c3df22243d90f60888080080080583d60f5c8000f783dd0f543d40fa03e70f988000f4e015221c3d20f4480022183e40f943e30bcc38320002f210f880010f443b10f08000bc42f02000800221443810e84390bbc8840e08800220c43710d84350e0488220008810bb843410cc4320bb02ed103040b102840d2000431200088021fc87e102442e10c042f102087d21f040710b442c10ac87b805087a101842810a842921e420b21e042710984250e4c39221dc3940e383910e4038f108c424200038d0e3087621d442210844200e2c87421cc87221c4870077441f107441e077040420004050e2038a0e2420a0e1c8000e18209076c40310084010ffc8001000384200038508201da21bc86e21b42c70b1880020002c50b1080020008002000800200080020008000a0025b20008002000800200080009fc25a20008002000800200030811383490d201fc011804501101fb804c04321b03460d1c02b00b0336200021b0cd4800086802a00a480000a080021ac8000cd08000864027009831521a880007c407801dc3140c4c80007c007601d431221a480007bc07401cc86801703060c1c2120c143040844800016c86708f023b804823908e823808de01108d886608d4234804200f2000800200023208c4233219486408c022d08bc22e08b022b08a8228089c22906941a420008002000800200080020001a206841a3068019f067819b067019d063418e063c8002000800062c18a06308000624800062018706188000944250093c8002000800200024c093824d218c248092424a092c24580382470918244090c241090824008fc23d08f886220001ab06a81a920008002000800200080006981a706a08002000800066819906608002000800200019720008002000800065819406541932000800064819106408000b34204200001920000180b30203200080020000172000800200080000584580b2c202098080020000ec200025f200080003ac800200080003a8800097880009dc800200011b04682762000118045c11920002752000800200011604542ca076480020008000094023200080000902c907602c8075c800200080000883110c40345020845607001bf06f81bd06f01bb218480006e81b921801b806dc1b62000800200080020001b506d01b306c81b180341b006b81ad06bc1ac20008000ad880020008000acc2b50ad080020008000ac82b10ac08000abc8000ab82ad0ab029e0a8029f2000800200080020008002000800200029d0a7029b07541d407581d307481d1200080020001d0217c85e07381cd073c1ca07301cb07241c880301c7071a00b07141c4217600a21701c3216c1c207042c00afc2be0af02bb0af480020008000ae02b90ae82b720008000aac2aa0aa4800200080020002a80a9c2a60a942a4200080020002a30a882a109f818520008000b782df200080020002dd09f4184200080020002dc09f018307983ac0eb48000eac8000ea480020003aa079480020003a720008000ea01e420003e2200080007fc8000f8480020001fe20003e0200080007f48000bac8002000800095018220002ea20002e9200025306042e8200080020002521140180200030f09d0081020027301fc07e216830e0be02f90a5880001c80710bdc2f60a5480001c08590bd02f50a5080001bc8580d0c34409a8800013c3410d08269200004e20003402000800215c33e0cfc268200004d2158329215428b01040420ca03270c9828a010003f05fc17e200017d05f080020008002000800200080020008002000207077c800200080008181de200080020008002000800200080002c80a80da836b0da4854214c0a720000a60d9c3680d9836502940b102c08000d903632148800200080002900af0d883610d8035f02b80a302b40ac0288851214035e0d7484f02ac84e21340a10d7084c02a884b028009f21280a90278849212035b03f80fd01f407c211c800200007b01e844f01e480001b806d802480021188002114800053084401b006b089814b80208000528149089600701a8148051c29a084014e053484301a420f0a64068210806701982980838800083406501902970830062018c05f018006120008001164841210080020fc1ea03f008c022c1e9022808909c827107a00882000270079c086021c80003ec80008900fa088c80003e00f9021008503dc0f6020c83e03d404c012c80020f4800012804903d083c012004700f803d200013e04f413b04f080000f083b00ec146801803a051600520e883900e4038200021820000370a3c2170a3803600d428d00d0033085883800c88008010143051003120dc141050845b0a3002f00c080020d802e1168800016405a20001f60b0c26707d405701602c209981f4015405603c80f120d405409941f309901f2014c834200080020cc051200005220000f0800c83220008310344800034800b003000d20c012704a4128002882f20b8009002000720b4006200012504980cf03400ce033482c001400420ac00220a8829000c1240488123032c0ca03240cc20a0001000082720980c8031c0c60480121047c17a05e417b04788002094824005417805dc1762000800208c11d2088800005082105d080005d480005cc172004c0120470800004401005bc17005c400e003c82003a00e703a40de200200220000ef03b80dd037080080040db03680e603940e4207c0d903600d709740e320000e2035881e20740d503b425c20000d3035081c03840df038027b044c11420001110440112206c10509e880004101030424800206810f043810d040810109e4108041c10003fc278042c10c0428106206416d200016e0084020007c8000078800200080002d881805ac16c05a80b5200016705a0169007481702d0816205401c02cc8000598165059001b006828420508130584162058c160200015f204881104e813904e013704d8135057415e0570133204013404c815b0568159203c80e04c480d2030259202c156056015703100c52028809055015305540c320208072018152200080002fc0c203040c002f88052012000054014f054480320088010a0c25804c080004bc0bd02f00bb0a0825704b012d04b880002e40ba0a0425604ac80004a880002e00b7,
  0x602468a7204a826804a826800481680048170004817204c08620048872208896a004017204488700048872204986a0008462000856004484720048860044856a04284620039d7200481600428472002016a102986a1d6886a00a856004405620028162004816200281680028170208896200281720029c6800281700460572042917200201720008d6405689701460970006817200088720041070008097000809642062d7200488720049c72002816004289600040172000856a0048870046057614ab47204295620040162000897604e8870044947600e88700428962004016a0021970042847000284700029970002996a00219700020572002016000401721109872042847010c056814e987200281720028172042b4620020168002846200085720028872218097224a0a62002846200401700049474042217624aba6a0008972004097620498700048872004097420c897004488700040176004a070204947621d147200415600020960000897020a8b70204b17020a097200a037000a03622060b680041872004097020494680040968000897000c0960004096a000886800088720008860000886800a0462004846000084722049460000846a00084700021d6000084720008460002016200405680028162002057000088680021868000856819609700040962002056800205600031c66016087000601720008c721040d72006847000414700008472148087204a8870004917000481661462c7404e0972204947400e0872002086000088600008972006887410a3570002146000401700040162002086804409700041d70004097000084620020860000847201a04721029970002057014e19700008470000846a11019620008968000857200218720021868002987200205720020568002987204284700040560004016804205,
  0x1c300601c30752003810c1d800080401d3001c01001108050100011000c380031c0008404187001c01000440830e00053805c85000428072040010805c851024a0012204096000501000458812c0008602103010818002a14001122103000e560012440ac08016010004600580401c0800224085120028100011210a341295c8012044a5720060100454005024001700020100e0200320403808002011055c8010404157200a0800046082ae40101015d8900e960c58e862c7400601000468074040011011d140035d00740442c7400214000448074b000110b1d3b1025c8008500011200439000440812e403a7600214006508974ec0011825d3b08edd0030800042a05dba08edd001a042bb2a004810005d801804001760463b00e82840ae8205740088500046840ae80bb5a004010014a885aed6bb740040100056805a140082005c2d00056801a04001162188900204882a244311200501005020942c44a16200431128588010040017224cb900148801ae4499720048100a42800a800017200e190265c801204001700020100e0200087403808002010004306501c0b10c003070004286621c0011a21238000440848e0029100082900542852a940054a00e850a55a8010040013005c85000428072040010805c85⟩
def t5 : Table := ⟨764,70,0x7bece406404896a7bda6336b250d52a169acdac94354a85a68698206a21f21e10f9420354a85a68698cdac96a169a1a6336b250d504896a7bece4064049e85f69e79f29e19ec0507da79e7ca7867b1e85f69e79f29e108d7a17da79e7ca2742c4141f69e79f289d0b17a17da79d6242a6288141f69e75890a98a20507da79d6242a5799e89f69e708715c09c7a17da79c21c570270141f65e09a64188140507d97826082ba785e89f65e05ed5e65f37a17d97817b57997cc141f65e05ed5e65f37a27d97817b5798219e85f65e05ed5e60860507d97817b5798219e89f65e05ed4a20aa0507d97817b52882a9e89f65e008c1630a37a17d978023058c28de85f61da9e05ed5e67a27d876a78023058c141f61da9e008c1637a27d876a2702c27b5e85f61da89c0b09ed7a27d876a2702c1609e89f61da89c0b001f7a17d876a2702c007de89f61da5e79f29e17a17d876979c21c570141f61da5e708715c7a17d876928c2ae625e89f61da4a30ab5f27a17d876928c2ad7c9e89f61da4a30ab0187a17d876928c2ac061e75f59f39da9e09ee79d7d67ce76a7817b5e75f55f45ee5ec5da79a7d27b52882aa60de69f49ed1e69f49ed7d57d17b97b176979df59f39da9e09ee5ec7997ce76a7827b97b1f59f39da9e05ed1e67997ce76a7817b4799641f39da1e89f65e07997ce7687a17d8769641f39da1e802240c7997cd7a27d876a781641f35e89f61da9e07997cd7a27d876a271641f35e89f61da89c7997cd7a27d876928d641f35e89f61da4a37997cd7a17d97817b5641f35e85f65e05ed7997cd7a17d9780231641f35e85f65e008c7997cd7a008a04e078b19f35e802281381e3567cd7a008a04d355e65f35e802281348d2c67cd7a008a04d235e65f35e802200680c2c67cd7a008801a031e79f29e19ec9e85f65787ca7867b27a17d9e79f29e19ec9e802279e7ca7867b17687a0ab5f29e19ec5da1e879e7ca78560c2a17695e1f29e15830a85da2ad7ca78560c2a1769e79f29e15830a81505787ca78560c2a0540ab5f29e15830a815079e7ca784234576559e79f29e108d15d4122ad7ca784234575049e79f289d0b19f35e879e7ca2742c4065049ef5f25e15ef5f25e179e7c87867b176979def5f21e15ef5f21e1a887c87843e5081a8a5a9efb3901901225a7857bd7c97857bd7c9e15ef5f21e15ef5f27827b97b176979e7c9f45ee5ec5da5e75f57827b97b176979d7d5651ed5e69880af9da2c27b579a6202bc55de05ed5e65f39da1e87817b57997cd7a27d9651ed5e65f35e89f67817b57997cd7a17d9651ed5e65f35e85f67817b57997cd7a0089651ed5e65f35e80227817b579821858a034b09ed5e608616280d7817b5798218589545f49ed4a20aa9830a87817b52882a97b27a1e05ed4a20aa01e80d7d27b479a7d27b4799e05ed1e65f39da9e057c7b27a27da79c21de19ec9e85f61da89c57c7b27a17d876a270aa5ec9e85f61da89c7867b27a17d876979d5f1ec9e85f61da5e77867b27a17d876928d5f1ec9e85f61da4a32a97b27a17d876928de19ec9e802240c8862a97b27a0089032219e19ec9e802240c4192a97b27a0089031065e19ec9e80220064132a97b27a008801904dee5ec5da5e79f21e17867b176979e7c8785ee5ec5da5e75f59f37867b176979d7d67cdee5ec5da5e75f55f47867b17687a27d87695f1ec5da1e85f69e757c7b17687a008a04dec9e89f69e708715c7687a27d97817b5799da1e89f65e05ed4a27687a27d978023058df35e89f61da9e008c7cd7a27d876a2702c1da1e89f61da5e79f27cd7a27d876928c2adda1e85f69e79f29e17687a17da79e7ca275da1e85f69e75890a97687a17da79c21c571f35e85f65e05ed5e67cd7a17d978023058dda1e85f61da9e05ed7b27a17d876a2702c1ec9e85f61da5e70877b27a17d876928c2adf35e802281381e9517687a008a04e07a035f35e80228134d59f37cd7a008a04d234575da1e802281348d15d7b27a0089032218589da1e802240c8861627b27a0089031065559da1e802240c4194127cd7a008801a030621ec9e80220064131837da79e7ca7867b27a1da5e79f29e19ec5da76979e7ca78560c2a1f69e79f29e108d15d7da79e7ca2742c67cdf69e79f289d0b101976979e7c87867b1769da5e75f59f39da9e076979d7d57d17b97b1f69e75890a98a20aa7da79d6242a57997cdda5e708715c4060147da79c21c5702702c1da5e708715c09c0b02a579a7d27b52882a9ed1e69f49ed1e69f47b579a6202be7687a1ed5e69880af15715f7b47997ce76a7827b9ed1e65f39da9e05ed7b57997ce7687a17d9ed5e65f35e89f61da2a57997cd7a27d8769ed5e65f35e85f65e02a57997cd7a008a04ded5e65f35e80220067b579821858a036061ed5e60861625511657ca7867b27a17d8768ae9e19ec9e85f61da2ba7867b27a0089031f29e19ec9e80220067c87867b176979e7c9f21e19ec5da5e75f57ca7867b17687a27d9f25e15ef5f25e15ef7c87857bd7c87857bdf29e15830a85da1e87ca78560c2a0540591f21e10f94206a21f27ca784234576558579f29e108d15d41241f76a7827b97b176979df65e09a64188141f67d97826082ba7867b1da9e05ed5e65f39da7d97817b57997cd7a1f65e05ed5e60861627d97817b52882a97b1f65e05ed4a20aa01e76a7817b47997ce769da9e008c1638060147d978023058c28c2adda9e008c1630a30ab7ce76a7827b97b1769f61da9e05ed5e65f37ce76a7817b47997cdf61da9e008c1638067d876a78023058c28df61da89c0b09ed5e67d876a2702c16082b9f61da89c0b001f8067d876979e7ca7867b1f61da5e79f29e15837b176979e7c87867b1ec5da5e75f59f39da7b176979d7d57d17b9f61da5e708715c4067d876979c21c570271f61da4a30ab9890a97d876928c2ad7ca785f61da4a30ab0184067ce7687a27d97817b4af9da1e89f65e05ed2a17687a27d97817b5f39da1e89f65e008c2be7687a27d9780230a85da1e89f65e008c7b17687a27d876979dec5da1e85f69e79f22be7687a17da79e7c8a85da1e85f69e79f22be7687a17da79d624a85da1e85f69e75897b17687a17da79c21caf9da1e85f69e70872a17687a17da79c21df39da1e85f61da9e07b17687a008a04e079ec5da1e802281348d7ce7687a0089032219f39da1e802240c4197826990620507d97829a1a6336b250d52a179d6242a62882aa60cab9890a98a20aa9830346242a62882aa60de75890a98a20aa5ec2ae6242a62882a97b00d1890a98a20aa5ec79d6242a62882a8078ab9890a98a20aa01e0346242a62882a8078ab9890a95e69f49ed79d6242a57997cd7a00d1890a95e65f35e879a6202be7687a27d8b15880af9da1e89f60306202be7687a27d9e69880af9da1e85f60306202be7687a17d9e69880af15715f41e0306202bc55c57c7b1e15830a85da1e89f604c60c2a17687a27d9e15830a85da1e85f62aa60c2a17687a17d8131830a85da1e85f604c60c2a0540592065e15830a81501648192aa60c2a0540592065e15830a81501644862aa60c2a0540591218131830a815016448678560c2a05405907ccaa9830a81501641f304c60c2a05405907cde09820ae9e19ec9e80486082ba7867b27a0b05820ae49d0b15880486082b92742c5620b05820ae49d0b101954459607d0520880195116581f4141f69e754459607d0507d87695116548c16380601454459523058c28c2ad511651ed5e69880af5445947b57997cd7a15016481941288c16354059206504907e019501648194121820ae54059121858a03506d501644861625511655405907ce7687a27d9501641f39da1e80225405907cd7a27d8769501641f35e85f65e023058e0180520890308c16380601442281323058c28c2ae6242a48c1630a30ab5f29e123058c28c2ac0620508c1630a30ab01840621858a0360620510888616280d8188141f621858a03506d07a5448616255116581f41421858954459523058c861625511651ed5e655c57e2345765585795715f41e80d48715c55c57d07a0346242a55715f1ec9e89f69e755c57c7b27a17d87695715f1ec5da1e85f655c57c7b17687a00895615e88715c4060145585790620507d97815615e4188141f61da5585787ca7867b27a15615e1f29e15830a823457655857a21c5708d15d95615e1f29e123457504907d0520888d15d41241f4141f621c5710180520890308715c40601442281321c5702702c27b57988715c09c0b001f80621c5702702c007d0500655715f88d15d9562bc55c57d07a03521c0655715f41e80d1892bc55c57c7b27a27d8af15715f1ec9e85f62bc55c57c7b17687a00655715f1ec5da1e857655857a21c5710181955615e4188141f65765585787ca7867b01955615e1f29e19ec0655585787ca78560d6255116581f41482258954459607d0507d81e95116581f4141f658954459523058e0181e95116548c16380607a54459523058c28c1e9511651ed5e69885895445947b57997cc1e9511651ed5e65f32a054059206504a2300695016481941288c01a54059206504907ca815016481941241f2a0540592065048608069501648194121822a054059121858a0340695016448616280d01a540591218589544a81501641f39da1e801a5405907ce7687a0a81501641f35e89f62a05405907cd7a17d9e10f94206a21f21e104d3567cd7a008a04f250d52a169a1a63362742c67cd7a008a04c9d0b19f35e80220062742c56202be7687a09d0b101941288c1632742c406504907d0509c0b09ed5e69880af2702c27b57982185889c0b05820ae49d0b12702c007e0180520889c0b001f8060141f62702c007d0520880189c0b001f41442240c6202be7687a27d9781880af9da1e85f69e76202bc55c57d07a035880af15715f1ec9e86202bc55c57c7b1769820ae9e19ec9e85f66082ba7867b27a0089820ae49d0b15880af6082b92742c4065048a30ab9890a98a20aa28c2ae6242a579a7d0a30ab5f29e19ec5da28c2ad7ca78560c2a0a30ab5f29e108d15d28c2ac06205208a04ca30ab01881442200628c2ac061018051088a30ab0184060141f62882aa60c2a17687a0a20aa9830a81501642882a97b27a17d8768a20aa5ec9e802240c2882a97b27a0088018a20aa01e80d8188142882a807a03521c571890a98a20aa9830a86242a62882a97b27a1890a98a20aa01e80d6242a579a7d27b5289890a95e65f35e89f66242a57997cd7a0089830a85da1e89f65e060c2a17687a17da79d830a815016481941260c2a0540591218589830a81501641f39da60c2a05405907cd7a1da4a30ab9890a98a276928c2ae6242a5799630a30ab9890a95e676928c2ad7ca7867b1630a30ab5f29e19ec76928c2ad7ca78560d630a30ab5f29e158376928c2ad7ca784235630a30ab5f29e108d58c28c2ac062052089630a30ab01881442276928c2ac061018051630a30ab0184060147b52882aa60c2a1768a98a20aa9830a85da7b52882aa60c2a0540a98a20aa5ec9e85f67b52882a97b27a0088a98a20aa5ec9e80227b52882a807a036060a98a20aa01e80d8187b52882a807a03521df289d0b19f35e80222b92742c56202be769f289d0b101941288c7ca2742c406504907cae49d0b101941241f5702702c27b579a621da89c0b09ed5e608676a2702c16082b9275da89c0b001f8060145702702c007e0180515c09c0b001f4148225702702c007d051089e108d15d95615e88757e23457655857a21d5f88d15d95615e1f278423457504907d0501348d15d41241f41478023058e0180520896548c16380601482204a23058e018052089e008c16380601442204a23058e018051089e008c1630a30ab98959523058c28c2ae6241288c1630a30ab98978023058c28c2ad7c96548c1630a30ab5f204a23058c28c2ad7c9e008c1630a30ab01859523058c28c2ac0601288c1630a30ab01879c21c5710180520880d48715c40601482203521c571018051089e708715c40601442257a21c5710180510880d48715c09c0b09ed79c21c5702702c007de608616280d81881403221858a0360620516448616280d41b41e03221858954459607de608616255116581f59121858954459607de608616255116548c5912185895445952300c88616255116548c7982185895445947b5644861625511651ed0322185895445947b41442281381e9511657a008a04e07a5445941482281381e80d81805108a04e07a036061e802281381e80d8187a008a04e07a0346241482281381e80d18905108a04e07a034625e80228134d59f35e87a008a04d234575048148228131830a815005108a04c60c2a0541e802240c88616280d7a00890322185895441482240c8861625517a00890310655585781482240c41955615e05208903106504907de802240c41941241f0520890310650486081482240c1880af1570510890306202bc55c1482200695016481905108801a5405920641482200695016448605208801a5405907cc144220069501641f305108801a031065049e802200680c1880af05208801a0306202bc1442200655715f88d05208801955c57d0781442200655715f41e05108801955c57c7b01482200655715f1ec05208801904e07a034144220064131830a87a008801904c60c2a01b82181f80680c81a04d08607e01a0320681342181f80680c41904a08206604a082064128208190128208193e5081a887c87843e42181f80680c81a81b08607e01a0320690601241f80680c81a41808607e01a0310640481241f80680c4190122c007e0180520890301241f8060144220062c007e0180507d97816581f4148220069502c007d05208801a5401241f4148220069502c007d05208801a0301241f41482200680c59607d05208801955cb001f41482200655704907d05208801955cb001f41442240c18859607d0507da79e7c81241f4141f69e79f259607d0507da79d6241241f4141f69e758959607d0507d876a7801241f4141f61da9e004e07a54459607d0501b41e95116548c16304e07a5445947b5798aa01e80d81881482204e07a036062052088aa01e80d81881442204e07a036062051088aa01e80d8188141f604e07a0360620507d81381e80d8184060142a807a03521c5710195f41e80d48715c09c04e07a0346242a62895f41e80d1890a95e604e07a0346242a57981381e00d81840641306d07803506d0780341a81b82181f80680c03506d07a5445952300d41b41e00d41b41e03206a06e08607e0180c81a41840641381e03206906101904d084208198128208198120310655585790620500c41955615e1f29e159206504a23058e018b101941288c16380603106504a23058e018b101941288c1630a359206504a23058c28c0c41941288c1630a359206504907e0180500c41941241f8060142c406504907d0520880c41941241f41482203106504907d0507d9648194121820ae9e10310650486082ba7840c4194121820ae49d08206404a0820640480c41901241f80680cce406404896a7bece4ab01881482281381e03606205208a04e078ab01881482281318303606205208a04c60cab01881442200695003606205108801a540ab01881442200655703606205108801955cab01881442200641303606205108801904da64188141f65e09a65790620507d97826080d8188141f65e09825790620507d97817b40d8188141f65e05ed5790620507d876979c0d8188141f61da5e706906101904e0780340d81840641381e00d06906101904d08607c0d81840641342181f036061018052088018ab0184060144228132ac0610180507da79c1881482281381e80d06205208a04c60c2a00601482240c8861620180520890310655580601482240c4194120180520890306202bc1f41482200695016407d05208801a0306201f41482200655715f01805208801904e0780601442281381e95101805108a04e07a034060144228131830a807d0510890306202bc1881442200695016401805108801a0310641881442200655715f06205108801904c60c060141f69e79f29e107d0507da79e7ca2741f4141f69e75890a90180507da79d6242a4188141f65e09a64180620507d97826082b8060141f65e09820ae0180507d97817b5798188141f65e05ed4a207d0507d876a780230188141f61da5e708708a04e07a54459607c2281381e9511651ed08a04e07a0360620500641381e80d81840608a04e07a0346242a40641381e00d81840608a04d3567cd7a00882281348d15d41241f01904d08607e01a030064131830a85da1e808a04c60c2a0540590064131830a815016406504a23058e0180501941288c1630a30ab06604a08206604a0801901282081901282006404907e01a0320681901241f80680c41906504907e0180510895d41241f41482200606504907d0520880195d41241f4141f69e706504907d0507d87681901225a9efb390190650486082ba7867b0194121820ae49d0b107a03606205208a04d6280d81881442200607a0360620510880196280d8188141f65e007a0360620507d87681e00d81840641381e07803606101904d0841e80d81840601482207a03521c5710180501e80d48715c09c0b058a03506d07a5445941e00d41b41e00d41b07a0346242a62882a81e80d1890a95e65f308903221858a0360602240c88616255116501a03206a06e08607c0680c81a4184064130890310655585790602240c41955615e1f201a03106504a23058c0680c41941241f80608903106504907d0502240c4194121820ae01a03106404907e0180680c1880af9da1e80890306202bc55c57c0680c1880af15715f08801a5405920650482200695016448616208801a5405907ce7681f80680c81a81b82107e01a0320690610182200680c41941288c08801a03106504907c1f80680c41901241f08801a0306202be7682200680c1880af15708801955c57e2345742200655715f41e80d08801955c57c7b17682200641381e80d81806101904e0780360601840641342181f80608801904c60c2a1768220064131830a815058e0180520890322195c40601482240c88658e0180520890310655c40601482240c41907e0180520890310656380601482240c1885710180520890306201f80601482240c18806101805208801904d6380601442281381e57101805108a04e0781840601442281381e58e01805108a04c60d5c40601442281318306101805108a04c60c1f80601442200680c0610180507da79e7c8184060141f69e758907e0180507d97826081f8060141f65e05ed⟩
def d5 : Batch := ⟨⟨1181,4787,0x1000000010003000200000005000300000005001300020007000500000005000100000002000000000001000100050006000200030005005e0002000100000001000300010007000000020001000400000002000000120014000400070001000a000200000000000700010000000f0000000200050001000a0000000800050001000200040002000000020007001e000d000a0009000900120015000000000012000300010005000000000000000100000002000b0000000b00020000000100030004000b000f0000000400080007000d0001000200020000000e001d000a00030001000000000001000c000700030000000600000004000000150000000000030001000200010006000500050000000a000d00140000000300000004000000000000000800060000000200020002000300010001000700120000000300000007000000040004000900010002000100050000000e0000000d0000000100040005000600000001000100050000000000000000000100010001000b0004000c000500030003000300010003000300000001000f0000000000030006000c000d0006000200060000000200050004000200000006000000000021001d0002000000020002002300000005000000180001000f000200090002000400010005000200010002000800000002000400030009000200050001000000030000000000000001002d000b0015000000030000000600000002000d000c00060001000100010004000c0003000000050007000200020002000d00080005002a0002000900000002000d00040004000e00060012002500010000000a00020005000100020001000200010006000000010008000400000008000200000005000200000010000300000008000800010000000700000000000800000000000100400000000b00050000000400190002000300000000000000040001000200000004000000360001000000050002000000010003000900050000000600050000000000000001000100000031001f00020009000300030003000600030000000900050001000000000002000600010005000200020002000200050000000000020000000100000000000200020002000100020003000200060000000000000001000800000008000000130011000300010000000700010000000d00030000000100080002000000020002000300010000000000050001000300090004000100000018000000010005002d000000000010000200020005001d00070009000a000d000200030000000100000004000a0000006f00000006000100010024000100020004000f000400090003000000030001000300000004000900010001000400010000000f0002000e000600040001000200050002000e00000000000c00000006000c000000010000000000000011000400030001000300210002000000070004000d000a00030001000000010001000100020001000200040000000d00000001000b000000050000000000000006000000010005000400000002000100080007000900010003000100000001000100000000000000020001000100010002000100020007000000010000000100010008000200020010000300000004000500000000000200040000000000000001000100000008000000030000002e001e000d00040001002100010006000700000000000d00010003000d0000000000000001000c000b0001000b0003000100010002000000000000000200020000000000030003000600030000000e00050003000300000001000300000000000100070003000000060001000000000000000000020005000300000003000000060000000500000006000300050008000400060006000000020001000000000004000600000003000000000001000100020000000200060000000100130004000000100001000100010001000000010001000000060010000600030001000d0001000000040000000000050000000100000001000500000001000000000000000500020002000b000e000400080004000b0000000400010001000700110004000300010004000000050007000000130007000100000017000000000002000200010004000100010003001500000000000b0000000000020004000600000000000900040007000100010000000000060001000000000014000400100001000300000002000300000018000000000001000000000003000000000015000000000000000200040000000000000002000200110002000300040002000100000018000100120007000000030006000a000100060004000100000005000d000600060000000400000000000000030000000000030000000600050001000000000000000500030001000100020001000c000100120000000d001500040008000b00000009000000030011000c0002000000000011000500110022000b0000000100000009000c000000030001000100000000000c0001000100000000000c0000000500000006000500090003000000020000000000080001000c000200070002000600030008000000020009000700000005001200040000001a0002000100290000000100060000000200000002000d00050001000e0001001700080000001100030001000200000000000300040002000600030007001500010006000500000005000000030000000c000400000000000f00040007000200000003000100000006001000050009000700050001000e0003000300040000000400080000000400000004000100000001000e000400030001000c00000001000300010001000000110000000700010000000000000003000400010005000000000001000000030004000700000003000700010005000c0000000000000007000800000000000300020001000200020001000100000001000300070002000300030000000200040001000300030001000100030003000000010003000300080000000000020004000e0004000000050009000100010008000000030000000500000013000000000000000000000001000500040000000100040002000000010001000100010016000000020003000200010000000000010001000500020003000000070001000000000004000400000000000600000000000b0000000a000d00000004000200070003000700060000000000010000000000010002000000020002000100050000000000000006000400030001000100000001001a000700040000000100000004000b0000000200050001,0xc0217fe00800000000fffe20045ff886107c9f18001ffca1f83e2f83ff07d003200020402ffc4307c3ffffe300000fa029297e000000003fff93e00fffff885f0088afaffffafff0109f00001f8060003e0f800129be007c6009cc0f8401f80000004007c0012be747c201fc21ffc840ffe8f8cff003e007feafac87ffd05ffcdf17c1f200a000060fa3ffffc22f80004fc7f280800003ff90bf0045ff8be2307ff07fe2f8c4017ffff888001420304000081ffafff000005fc0b00c1ffffff07c61183fff807f18800f807ff806008d4427c3ffffe70880007fe0f93e2003fff97ff0ffe0ffc85fffeb008c7ffffff840007c210a3e737fe9ffd7fffc40ffce3f87e2f900307fe208fe4ffc231082008c5ff8fe8f80001001f183e3f83ff07d60fac0040100390ff0081f11c6418001f801ff83ff00041ffc60f8045ffc9ff809f107e0f8002fa3ff0fd1f20fe4287e7f8c5f224dff8fe0fffff07ffff880350480f8080f80002001ff887fffd7ff9800f8c1ffffff003e200405197fff84bffffff10c60003e100840f8c0110000ffc9f303ff10bfffffe1f80a50a500f801ff8fe007fe007ffff8020f801f203e0ffc5fffc051846007c220005f003ff003e007c60ffc0008c5fffc5f10bfff83e0f87ebf8801f83e0008000001f283ff0108027cbf100a6223ff000a9003e01881ffffe0f844008400f87e3003ff07c42f881f083ff1043ff83ff6005fffc40583e1ffc0000fe0f801f17c3ff88600fd9f17d6347c5f5fc3f2817f51400f83e11801ff83e0f801f083e0f800007fe0f803ff845fffc0017fe0f8fe2127e317c1ffa80007fe00101f403e527fe0f8fe00008007c00f900400000f80800001f0040020004008010004207c0001bff180dff80021809f1ffe307fe2003fff83e400043583e8003e31140407c5f0001ff90401801fffc0007fe00048000062ffc2007c6bffc83ffc2200802fafe0003ff07c0000001f83ff08400f8be0f800047cc317c07007e001803ffc1f07cc007fe6203e0fffff07c5f20480ffd4001000003e007c623fc62f890410ca5193e5f80a332fe10fd7f2881ffa3e50fc61fa7e11fd62fffe0f8027f8000ffc0647fe300c3f210c00000027c832006127c0019020fffe0fffe01801fffca0004bf17c03f806000000f8000003e0fffe8000004817f62d7fffc20f800000060100e740d00f8823104c10240607d5ff807f18fff110434fc81fffe2017ff10ce12ffe4193ff17c05f83e2fa01f0fc8100c60300050141f113ff183e211004f81460fd5f07feb47fe8103e010029f8c2717c40000400ffff003e028422f9fffffc5f07cffffc9ff9be3f801f0ffe2fffe207c00003e002be018000fa3ffffc1f10c7ff8be7ffc0230000ffc5f103e3588010003f007ff57c424808420fff08bff284041fc1fffc62f83e3f87e1218a317c00fffe01802c07c3f17ffff87e3f80400001f00060ffc6000c0107c6008000008601801ff880007ffff841f103ff00be0f9bff0fca00006107c1f3803f587eaf9be2ffd1f10c5fffca0ffc02fa7e2f8c22ffc3fffc1fffc1f4a006f8c5f0000018002003e00903ff8000003ff07c1f00bff007ff07fe007ca1f8864ffc9fffc01083ff07c2717d02003ff07c00fffff07c20ffc0000400003e0f8000f83fff801ff84dff83e00001ffffe047c86f80042fc201ffff084490fc40183fff83ff07c41f809f07fe0013e549be2ffc8000c0207d1ff87fff83ff0ffff30000283ff07c5f0fffffa13f1fc3ff881f0ffff0007f17c0028c2bf8be3ffc0100001010bf003e000001f8ffff83e007c5f0fc82003e4f941f18be307cbf52d811081f5fffff80424fce7108220043f57c26f9be3fffe10fce2483ff0041ff83e000c004fc00f8883f811f0800001fe21808107fe21881f17c0000005f80c0f8809003ff1ffe6ffc2710fe20805fffc6047d80f900b0001f00040f87e0f8c80f87ff501603fc1f07c8b07c00f8000000040101f103e5f8bfff808007fff08004f80ab0145f0ffff40c1f113ff1fc061fc9f20be40fd6a30bff18c3f10000383e0f8003f8fe000be0f8c4258c0007c201005f0000007c02f83e017c7ffffe128403f87e5fffe2f8c0000800023fff9c3ff9c1ff880a003e127c9f31401fb3e41884017fe408be000082fffe8000c237c3f3040017c5ff9001308bf17c1ff83e1f83ff0a7ff00000f800107d3fffc04000000006007c03f80610244cffc3f20fe20a3e117ffff884407c0439be017c64fffff10823ffd02f8be108069007ff0206339c3ff801f003e311008483e208400007ff17fff103ff0853ffffe6ffce6407e312ca43ffe7f983ff9c1ff84fff83ff2ffe407c0007cbffffe327fe307c800010100bfff90853800200463fffe41ffffffc02f813f02be201083f910007fe2f83e008fe2103e000000007e0f8404097e2fffe310401ffc4bf93e01fc7f188dfffc1f00003194050ffe84fc1ffffe2f801f3fd2017d6110bfff84000281f288df0fc1f017ff0ffe0088000307f58000f859f00440f9104ffffff83e72ffe707c022947f000264885f080e9f841f17c1f1883fffc7ffa3e217d6007c00f8be3103e1ffc0007ca4f8848f803f17c3ff8ca0000201fc7fffc4000400f87ff001021fc01f893f37d1f08bff2940011fff0005fffc00003ff003e2ffd9fffc1f1fc83f801f17fe41801ff802338808ffc6007fe9f800001c2137fe0fffff3080617c2907fe8f83fff80000000007c00f83e1f8c400fc00f8822fffe0003e0023e248003f83ff07c06003e00001ff80600041fffc0000402f8080ffc00f83e0f801f0001f10fe3207e248801f842200002f8cdf0000707c402143ff8c8957d1ff800017ffffad60003ff2801ff8040083e127c83f881fffc3f1804120c2301c9ffffe0003e307c1ff98a3f87ff01be0f801f203e0ffc0007fe027c1ffffff07fe0f80005fc0b0085f000070040010000003e007c1f008c039bff183e0f83e00001f4811f1fc1f01060ffc04ffce0400df4fc1ff8000f83e007c00f9be257fff1800007c0327ffffffea0841f0000007cdff80e4007ea17fe1527fff842902c6317fe40006010be1f8be10004207fe7003e00083f28824023e01880207c0000120f800007fff00c1f07fe7f9fe007c02004613fd45f93ff20000003ff18fe2f93fff9082ffc3f1ffe000000f881f3a3e0fffe8013ff0001f07c1fffc1f57fff07c2207c0407c0007c1f003fff83e00081ff880000000003ff07c000ffeb020a0483e217c00f8060f801f1800b0000b014c020ffff881ff81261fc22003e0f840007fff0001f07ce00002207ca4503ff02ffff84620fc1fffc40f8440f8fe6003e0013ff198a0f8000003e8ffca001001f8c1f00000f800007fe0003e0f8001f83fff8128f801f003e0f83e0f8047003e00ffe00101ff847ff80df07d1f39be210861193ff081800000900008f8fff38002190431045f0001f19cc0f80000001f003e0103e04fc1f18880f8bff1140607fe018801f8c4007c0002fe21fc5f017fff90e317fe131c1ff840327c3fffc3f0000007c1ff83e207fff28000ffc0007cdf003fff9463ffc60010030008017fe3ffc1ff8800013e0ffd4001483087ff07fff20000203e000c82000000886322d4358461000071fc40f9801287e010002204052fc7f01043f83e21fc47ffc40ffd5f27fe53ffe3fffe3fb07ff83e107fe027ffff80e0fffe60fc82f84031909f10cff0ffe21ffe8f881ff887f00007020a1fffe1000004293f1fc84f8020000c2fffe30801ff83fffffff02401f802400000184bf27c1f0003f07c9f07c60f83e1fffe001d00000bf3ffe3003eb0fffff8fe007ca4f888150be200bff000010001ff8c1fffca417c7fffc1ff8fff00fe00881ff87e000000000005fc07280a8ffc3f21fff1fc7ff97e30940258ffff8ce4fa001fffff087e23082428be4ffc60f807ffffe0f9000f8fe007fe0ffca32000217c1f00003387fffa01ff8441100400882cffc00ffc02ffc1ff8001f844001840fffff003ec07c1f08800003ff00000003e002fe3103e000d0729900000000fc000002218bff17fff2a820fffff18000003e2103ff0100007c070045ff80031fc1f18802000200001f0ffff00bff07c20fa40003048018a127fe4f80070fc21f83e20fc5ff8061ffc1ff8bff17c01⟩,
  0x79e023cf079c023cf079b0133d079a0141c0799012c107980145707970125507960105007940213f07920213f0791012200790010f3078f01205078e01451078d0102d078c0102d078b0105e078a0105d07890138007880137507860209c07850138007840137507820209c07800209a077f01374077e0137f077d01373077b02098077a0137e07790109707780137d07760209507750137c077401372077202093077002093076f0137c076e01372076d0137b076c01371076a0209107690137007680137007670109007660137a07650137a07640137007630109007610237807600136f075f0108f075e0108e075d01377075c0136e075b01377075a0108e07590108e07580137707570136e07560108d07550137607530236c0752013ce07510134d074e033cb074d0134c074c0134b074b0134a07490233b07470233b07460133a074501418074302338074102338074001418073f01417073e01337073c0241a073b01333073a0128907390121f07370241a07360133307340241a07320241a073101332073001288072f01288072e0121e072d01332072c01332072b0128807290233007280128707270122207260121d07250128607230232e07220122107210121c071f0232c071e01285071c0232c071b01285071a0121c07180232a07160232a07140232a071301419071102359071001263070f01263070e011fa070c02359070b01358070a012620709011f90708012610706023560705011f807030235407010235406ff0235406fe013ca06fd013c906fc0135306fb0145306fa011f706f80235106f6023c706f40235106f30135006f1023c506ef023c506ee0135006ed0134f06ec0145206eb0134e06ea0144b06e9013c406e7023c206e60144a06e4023c006e30131a06e10231806df0231806dd0231606dc013bf06db013bf06d90231606d80130d06d70130c06d60145506d50130c06d40145506d30130b06d10240e06cf0230906ce0141606cd0144d06cc0141506cb0144c06ca0130306c90129306c80121506c60230106c50129206c40121406c30129206c10230106c00129106bf0121306bd022ff06bc0129006ba022fd06b90141406b80141406b6022fd06b50141406b3022fd06b10241206b0012fc06ae0241206ad012fc06ab022fa06a90241006a7022fa06a50232406a40126f06a20232206a10126e06a0011ee069e02320069d011ed069c0126d069a0232006990126d0698011ed0697011ec0695023bd06940131f06930131f06920126c0691011ec068f023bd068d023bd068c0131f068a023bd0689011eb06880131e06870126b06860126b06850131e06840131e06830126b068201454067f0331b067c0331b067a0239e06780239e0675032d90672032d9066f032d9066c032d90668043fb0666022d70662043fb0660022d7065c043fb0659032d40656032d40653032d40651023f9064f023f9064d022d2064a0339b06470339b06440339b0642022d20640022d0063c043f50638043f50636022d00632043f5062e043f5062c022d00629033980627022ce0624033980622022ce061f03398061d022ce061a033950617033f20614033f20611033950610012e7060d03447060c012e70609034470608012e70605034440604013f10603013f00602012e60601013ef0600013ef05ff012e605fe012e605fd012e505fc012e505fb012e405fa012e405f80244205f6022e205f4022e205f20244205f1013ee05ee0343f05ec022e005e90343f05e7022e005e40343f05e10343f05df022e005de013bc05dc023ba05da023a505d9011e305d7023ba05d5023a505d3023a305d0033b605cd033b605ca033b605c9013a205c6033b305c5011e205c3023b105c2011e205c0023b105be023b105bd011e205bc011e105ba023a005b7033ae05b6013b905b3033ae05b2011e005b10120105af023ec05ad023ec05ac0120105aa023ec05a90120105a6033da05a3033e905a20120005a1013df059f023d8059d023d6059b023dd0599023d40597023dd0595023d40592033e6058f033e6058e013d3058b033e60589023d10587023d10584033e30581033e30580012f3057f012f3057e012f3057d012f2057c01383057a0243d0578022f005760243b05740243b0572022f00571012ef056e03438056d012ef056a034380569012ef0566034350565013820564013810563013810562012ee0560022ec055d03432055a034320558022ec0556022ec055303432054f0440a054b0440a054a0143105490140905460342e05440240705430140605400342b053d03428053a0342805390120b053603428053303425053003392052c0438e05280438e05260242305240238c05230138b052003420051d0341d051c011dd05190341d05160341d05150120a0514011dc05120240405110120a050e03388050d011db050b02386050a012090507034010506011db0505012080503023840501023ff0500011da04fe022c604fc022c604fa022c604f8022c404f6022c404f4022c404f30128004f20125b04f10127f04f00125a04ef0130804ee0130804ed0144e04eb0234804ea011fc04e70304404e50234604e4011fb04e30104304e10234604e00104304df011fb04de011fb04dd0121b04dc0133604db0121b04d90202b04d80133504d70121a04d50202904d40102804d30133404d20121904d00202604cf0131504ce011f104cc0207704cb011f004c90207504c70231304c6011f004c40207504c30131204c2011ef04c00207304be0230604bd0121204bc0105c04ba0230404b90121104b80105b04b60223b04b40223b04b20223904b00223904ae0223704ac0223704aa0223704a80223504a60223504a40223504a30123404a003231049d03231049a0323104990123004960322d04930322d04900322a048d0322a048a032270487032270484032270482021a4047f031a1047c031a10479031a104760319e04730319e04700319b046d0319b046a0319b04670318d04640318d04610318a046001189045d03186045a0318604570318604540324f04510324f044e0324c044b0324c04480324c044404248044004248043c04248043903245043603245043402243043202243043002243042e02241042c02241042a0223f04280223f04260223d04240223d04220223d041f031a9041c031a90419031a90416031a60413031a6041003198040d03198040c0119704090319404060319404030319404020119303ff0319003fc0319003f90319003f8012cd03f70120403f50201803f40120303f30101703f2012cc03f10120203f0012cb03ef0145803ee0101603ed012cb03ec0120203eb0101603ea0126003e9010ec03e8010eb03e70125f03e60125f03e5010eb03e40125e03e3010ea03e20127703e00211a03de0211a03dd0127703dc0127603d90311703d80127503d60211503d50127503d40102503d3012ca03d2011d903d10102503d0012c903cf011d803cd0202303cc012c803cb011d703ca0102203c90102203c8012c803c7011d703c60131103c50131003c40134503c30134503c20108203c10108203c00145603be021bf03bc021bf03ba021bd03b8021bd03b6021bb03b4021bb03b2021bb03b0021b903ae021b903ac021b903a9031b603a6031b603a3031b603a0031b3039d031b3039a031b00397031b00393041ac038f041ac038b041ac038a012b60387032b30384032b30381032b3037e032b0037b032b0037a012af0377032ac0374032ac0371032ac036e0329e036b0329e03680329b03650329b03620329b035f031d4035c031d40359031d10356031d10353031d10352011d0034f031cd034c031cd0349031cd0346031ca0343031ca0341021c8033f021c8033d021c8033b021c60339021c60337021c40335021c40334011c30332021c10330021c1032e021c1032b032be0328032be0325032be0322032bb031f032b8031c032b8031b012b70318032a90315032a90313022a70310032a4030d032a4030a032a40307032a10304032a10301032a102ff022de02fe0127e02fd0118502fc012dd02fb0127d02fa0118402f9012dd02f80118302f7012dc02f60127c02f50127c02f40118302f3012dc02f2011e602ef033ab02ed023a902ec011e502ea023a902e9011e502e8011e402e6023a702e5011e402e4013e202e3011ff02e2013e202e1011ff02e0013e102df011fe02de013e002dd011fd02dc012eb02db0125402da0118202d8022e902d70125302d60118102d5012e802d40125202d30118002d20145002d1012e802d00125202cf0118002ce0130f02cd0127402cb0208002ca0130e02c80207e02c70127302c5022f802c40129602c20207102c0022f802bf0129602bd022f602bc0129502bb0107002ba0106f02b90129402b7022f402b50234302b40126a02b30104f02b20126902b00234102af0104e02ae0126902ad0134002ab0233e02aa0126802a90104d02a70204102a60128b02a50132902a30204102a20132902a10128b02a00128b029d03326029c0128a029a0203f02980217e02960217e02940217e02920217c02900217c028e0217c028d01207028c011df028b01206028a011de02880236a0287010b20286010a80285010b20284010a802820236a0281010a7028001369027f010a6027d02367027c010b1027b010a50279023650277023630276010b00275010af0274010a4027202361027002361026f010af026e010a4026c0235f026b010ae026a010a302690135e0268010a20266020ac02650135d0264010a10263010ab02620135d0261010a102600135d025f010ab025e010a1025d010aa025b0209f025a0135c02590135b0258010a902570109e0256010a902550135b0254010a902530109e0251020fd024f0207c024e0107b024d0107a024c0144f024b01079024a0144f02490107902470206d02450206d02430206b02420114c02400206b023f0114c023e01226023d0114b023b02149023a0122502380214702370106a02350214d02340106902330129a02320121002300214d022f01069022d0214d022c0129a022b0106902290214d02280120f02270106802260106802250129902240120f02230120f02220106802210129802200120e021e02066021c02064021b0120d021a0129702180206202170120c02160120c02150129702130206202100305f020d0305f020c01459020b010fc02090208b02070208b0206011ea0205010fc0204010fc02020208b02000208901ff011e901fe0127201fd011e901fb0208901fa0127101f9011e801f80108801f7011e701f60127001f40208601f3010fb01f20122401f1010fa01f00122301ee0208401ec020f801ea0208401e8020f601e70108301e5020f601e40108301e3010f501e20104c01e10104b01df0204901dd0204901db0204701da010f401d9010f401d70204701d60103e01d50103d01d40113e01d10313b01d00103c01cf0103b01ce0114601cd0103a01cc0114501ca0203801c80203801c60203801c50128f01c40121801c30103701c20121701c10128e01bf0203501be0121701bc0203501bb0128d01ba0121601b80203301b70103201b50214301b40103101b20214301b10103101b00145b01af0128c01ad0202f01ab0214101a90202f01a80145a01a70102e01a6011f601a40205901a30126701a2012c301a1011f5019f02057019d02055019c012c2019b01266019a011f40199012660198011f40196020550195010540193020f10191020f1019001054018f01265018e011f3018c020f1018a020f10189012640188011f20187010530186010530185011f20184011f2018301053018102051017f02051017d02051017c010f0017a020d10178020d101750300b01720300b016f0300b016c03127016a02009016703127016403127016202009015f03006015c03006015903006015603006015402125015202125014e040cd014c020040148040cd0146020040142040cd014002002013d03122013a03122013802002013503122013302002012f040c9012b040c90129020000127020000123040c9011f040c9011d02000011a0311f0117030c60114030c601110311f010e03179010d0111e010c0101501090317601080101501050317601040101501030101401020111d01010111d00ff0217400fd0217200fb0201200f90217200f70201200f60111c00f50101100f40101000f30101000f20101000ef0316f00ed0200e00ea0316f00e80200e00e50316f00e30200e00e0030e700df010de00dc030e700d9030e700d7020ee00d5020dc00d3020ee00d1020dc00cf020da00cc030d700c9030e400c80125d00c6020e200c50125d00c3020e200c1020e200c00125d00bf0125c00be010ed00bc020d500ba020d300b8020d300b5030df00b2030df00b00211300af0127b00ad0211300ac0127b00aa0211300a90127b00a80110500a50311000a30210300a20127a00a101109009e0310d009b0310d00980310d0096021010095012790093021070091020ff008f02107008d020ff008c0127800890310a00880110600850310a00830202000810216d007f0216d007d02020007c0101f007b0101f007a0101e00790101e0078010b600750316a0074010b500730101d007003167006f0101d006c03167006b0101d006a0101c0069010b400680101c0067010b400660101c0065010b300630201a006003164005d03164005b0201a00580316400550316400530201a005003161004d03161004c0128400490316100470215f004502139004104135003d04135003a0315c003703132003403159003301131003201259002f03156002c031560029031560026031530024020c40023010c3002201152001e040bf001a040bf00170314f0016010be00140212f001301258001201283001101283000e030bb000d01282000c01257000a020b900090125700060312c0004020b700030128100020125600000212a,
  0x20008000a70800200080007d02fa20008002000800034c80005e080020002f72000800011080020002660198896200026520000650190063099026e098c89520008000188800018406009b4262017c894200005e09b089309ac26122488002000260200080009a8800017480009a425f200080009a0800200080001708000978800099c25d20008000928800200080020008000924800224480022402432000800090888f20008000b308000b3880008fc8002000800200023e0b3488e200080020001c1200080008f4800070023b08f01bf200080006f888d08e817905dc88c08e488b08e08002000176222880020008002000889200088809441a720001600940887093c1a6057c8000938800057824d2000800200024c20008000a6c8002000800092c88620008002214800200080020008000a6880020002f820002f52000800803480020008002000884803022e20008002000800200080008b4800200200b200080020002c920002272000800200080020008000720172220c2242000800071c223220880005c4222200080020008000b2c8000884800200022020008000b2880022048002000880087c800200080021fc80020001ae08d423406b415721f8233055887d08c8800200015521f087b0a6423108c080020002980a5c87a20008002000800200022f20001ac200080006ac80021e600a200080020008782000800200028521de00921d880020008000820207082420508102060b042c021d480020008000afc2be21d080020002030af42bc2000800080020208041fe20001ff07ec1fd07f02ba0aec2b80ae41fa20002840a0c2820a04280200027f09f827d200080020001f920002b60adc8000ad4800200087321c81f820002b30ad080021c48002000800200080009f027b20001f721c027a09e480007d88002000800200080021bc80021b886d0ac88000ac4800200086c09e080009dc21320002f40bcc21220002f2200080020002f10bc08002000211200080020008000840800200020f0bb82ef200080020008000bb48002000800200080021ac800200080020008000838800200086a0bb02eb2000869083480020008002000868053c8672198287200080020008000a588002000800200080020002950a18294200080005382920a4c8000a402910a3828f05348002000800200028c0a3480020008650a2c800200080020002b00abc1660ab88000594800200029f20002ac0ab48002000800200080020002a021908002000800802029e200080020008000aac2aa0aa48000aa02a70a9829d200080020008630a9486220002a40a8c8002000800086c80020002ea200086120002e92000800200080020002e80b9c2e608682e50b902e320002e10b888002000800200021920002182000800200080020008002180800217c2170b802df2000800217880020002c80b1c800200080020002de20008000b142c620002dd20002dc0b6c2da20002d9200080020002d80b5c80020002d6200080009d827509cc8002000274217480021702722000800200085b20002d420002d520008000b4c80020002d20b448000b402cf05ac14c20002c4200080009c4800052c270200016a20008000b0c800200080009bc8000b088002000800200080020008002000800200080020008002000800200080020002260bd824820001622000035801c80021681612000800091c0342000800200024105d40282164800200080020008000900800009c026200080020008002000800200022c2000159216005208ac158014405020002252000043200080005c0042200080020008002000190063818f063418c2000800200018b215c18a062418820008002000186200018706148000610182200018320008000604180200080005fc8562154800200017e05f4800200017c200080005ec80020008002000800047411f047811b047080020008002000800200080020008002000118046411a0454116045c112044c114042480004288002000800200080004208000418105041c104040c102040410003fc800200019c200080020008002000800066c80020008000668800066480020008000660800200080020008002150800214c8522000800065c1962000800065480020008002000800065080020008512000800064c1922140191213c800049012320008002000800200012220001210480800200080020008002000800200080020008000444110200010e043c10d20008002000800200080004308002000800042c80020008002000800006c169006880005a0800200084e200016700641a520000a3200080020001a40288800200080021340bb06d01b3200080002e81b220000b92000025200014a20008000524024200080005200232130800051c22a2000800200080001542f9212c8002000800200080004c0800200012f2000800200080004b884a04b412c2000849200012b2000800200080004a88002000800200080004a48002000800212084704a01272000800200012620008002000125200084620008002000800079c1e607941e420001e320008002000800200080020008002000800200080020001e22000800200080007841d220001d120008002000800200080020001d0073c8000738800051880020001450510800050c1422000141050080004fc13e2000800200080004f4800200013c20008002000845211080004e880004ec800200013804e480004dc80004d813504d08002000800200080004cc13204c4843200080007cc1f207c41f007bc1ee07b41ec07ac80007a880007a41e820008002000800200080020008002000800200080020001e020001df07781dd0770800200080007681d9076c1d8075c1d607541d4074c20c20001bb200020b06e8800200080021081b906e0800082815220008000a288410a24151200080020008002000288054080020002a2200080005902a1058c216067c80008548002000800085019e2000800210019d200022906c48002000228015080020008002000800013c800087883f07288002000800200004e072421c08748002000800200080020f824600e41aa2000245091080000e080000cc80008dc80020f4800070c800801823620001c200c880020008002000800200080020008002000800200080020008002000800200025c20f006e01e006d096c83b200025a2000258096407701b083a2000257095807601d4800095480020e425401d080020e080001cc06b200006a01c88002000800200080001a425301c480001c00682000800200006f20008000948800019c0aa2000800014c80020020052000800200004d2000837801080001308002000800200017a20020032000800200080020008362000800200080003600d7012c83503588340128800200016f2000049200080005b8800073416d0120047200080005b01cc20cc04620c8800072c04520008318008800200080020c0800200005b2000800200080002a4800016880020bc0590550800200005820b81b0054c80020001af015c80020008002000800015882d200080020b080020ac800200080002a0800029c80000dc80020a880020a48282000800200080000d803120008002000800200003020000d52000800200080000bc80000b8800071817400b4800071482700b017300ac826071080000a880020000d420008002000800200080020000292094800200082420002fb200015d01048232000800057003f010082200f81f506a482106a080000f480000f08200298800200003b200080020000a52000800200080000e8800056c15a20008002000800207c81e2000800024008f023808d2000012004c00f0040011003000d00380ca03240c8200080020000c703180c503100c3200000b00280090022001207481c200080020000070018005200080020000c22000800023008b2000004200081b02280892000800200081a0220087000c80003040c020000bf02f880000088192000800200080020608000218800205c08420000852000816000480000000822000083200080020548002000800200080002f40bc205080020000812000080204c81220000fd20000fe200001803f00fb03e880003e00f703e4800005c800200080003d88002000800200080003d48112000800005880020008002000800200080020408002000800005480003d00f32000014203c0a1028009f20008002000800027409e02700a4203880020008008000093200080020008002000092200009b02681a3026409820008002000800025c1a220008002000800024480020008000258800025480d203009402dc0b820000b502d81b702cc0b406d80ac200080002c880020008002000800200080020000b120000b02000800200080006d48002000800202c80a20240ab2000800200080802bc80020000ae02b480020000f220000f103c080020000222000021200080003b880003bc80000800ec03b4800007c80003ac8002000800200001e2000800200001d2000800200080020008002000800201c806200080020000ea03a401c2014800039c0e82000800039880020000e403948002000800201080320000d2200880020000d1034080020000e3033c80003380e20384800200080020000e020000df037880003700dd2000800036c80001f807f200080001f0800200007d2004800200080003648000368800033480006841bd2000800200007b06f01a0200007a20000cc200080001e48002000800032c800,
  0x780048878002818020a098a000887a00209820068a82004a97a002ad88044858800488880568480000857800088820008482002848004289820029c7815ca88a002018a0020188042958a00485800009d7a002298a0028182000888010aa18a002018a000847a00088800428988048828a04a827c046897a2182d80000908000a057a258358200a818200a817800c047800c047a002998a01804782048c8a00488820009d840068582002a17a0029980004917800484780048488008897a002097a04a098200284800429588002848011ca98a0020180002018000201820442182004018a044888800830882488c88004818801a098000089800009578002848a002087a044858a01a8882004018200a018a0008882008088a04ab18800409880008980004a078002088a002017a002898a000848a0008480000858800481822049578042887a004097a000848800085880028188000858214a1c8800084800048178004048200208820041480000898200e0178002a88800404800060b8000428780022c8a004048800205800441d7a11c298a004098a0160582002018a00404800040180002818a008038800a0378258a87e006088000094800009482008818204a8478218b478042187a00c857a04c858a0080878004847800a8882004107a004057a004058000e0186046048000220780421888058897a2068988004098215c2c8a0020582002148000205,
  0x4b052ce004528004810114a00100401d301143c001108050100011010c401024a0012204097800501000458812e40287800214000448050f0001100143c000c20207141040604145000c20105140208000681008200018040208001820000628012040018a0060100062808a140011a02201000440088040c4080220100045887a240081220a8910e048014040290a002a00aa5e8038642998200481000440188542177200b81000440188540a97a004010014a8152f40a97a00401000e20206101440600084000e20104100011a010c10004601430403142050c1⟩
def t6 : Table := ⟨210,82,0x7bece406404896a7bece5a6336b250d52a169a1a6cdac94354a85a68698cd8206a21f21e10f94206a2354a85a68698cdac94356a169a1a6336b250d52a104896a7bece4064048968141f69e79f289d0b19f30507da79d6242a57997cc141f65e09a64188141f60507d97826082ba7867b0141f65e05ed4a20aa5ec7a17d876a7817b57997cc141f61da9e008c1630a37a27d876979e7ca7867b0141f61da5e708715c09c79a7d27b479a7d27b4799e65f39da9e05ed1e65f37997ce7687a17d876a781641f39da1e802240c8867997cd7a008a04e07a544d59f35e80228134d59f32c67cd7a008801a030621e79f29e19ec5da1e89f62ad7ca78560c2a0540591e79f289d0b19f35e802279e7c87867b176979e7c9ef5f21e15ef5f21e15efa887c87843e5081a887ca5a9efb3901901225a9ef7857bd7c87857bd7c8784b09ed5e69880af15715f7817b57997ce7687a17d9e05ed4a20aa5ec9e80227d27b479a7d27b479a7d1e05ed1e65f39da9e05ed7867b27a0089031065558aa5ec9e80220064131837867b176979e7c87867b1e19ec5da1e89f61da5e757c7b17687a008a04d235da1e89f61da5e79f29e17687a17d876a7817b5799f35e802281381e9511657cd7a008a04d3567cd7a1da1e802281348d15d4127687a008903221858a035ec9e802240c41955615e7cd7a008801a0306202bdec9e80220064131830a876979e7ca7867b17687a1f69e79f289d0b19f35e876979e7c87867b176979df69e75890a95e65f35e876979c21c5702702c007ded1e69f49ed1e69f49ed7b579a6202bc55c57d079ed1e65f39da9e05ed1e67b57997ce7687a17d8768a95e65f35e802281381e2ba7867b27a0089031065f21e19ec5da5e79f21e17ca7867b17687a27d8769f21e15ef5f21e15ef5f27ca78560c2a0540592065f21e10f94206a21f21e17d97826990620507d9781f65e09820ae9e19ec9e876a7817b57997ce7687a1f65e05ed4a20aa5ec9e876a7817b47997ce76a781da9e008c1630a30ab0187d876a7817b57997ce769f39da9e05ed1e65f39da7d876a78023058c28c2adf61da5e79f29e19ec5da7b176979e7c87867b1769f61da5e708715c09c0b07b17687a27d876979e7c9f39da1e85f61da9e05ed7b17687a008a04d234575f39da1e802240c8861627826990620507d978269a9a1a6336b250d52a169a79d6242a57997cd7a0089e69880af15715f41e80d0306202bc55c57c7b1769e15830a815016481941204c60c2a05405907ce769e09820ae9e19ec9e802254459607d0507d876a7815016481941288c1630a35405907ce7687a00890308c1630a30ab5f29e158323058c28c2ac0610180508616280d8188141f65e055c57d07a03521c5702715715f1ec5da1e80228135585790620507d876979c8d15d41241f4141f69e721c5702702c27b579a6208715c09c0b001f8060142bc55c57d07a03521c570af15715f1ec5da1e80220655585790620507d87681e95116581f4141f61da2a054059206504a23058ca81501641f39da1e80227843e5081a887c87843e4134d59f35e80228134d5c94354a85a68698cdac949d0b19f35e802200680c2702c27b579a6202bc55c9c0b001f8060141f65e06202bc55c57d07a03521d880af15715f1ec5da1e86082ba7867b27a0089030a30ab5f29e15830a815028c2ac0610180507da79ca20aa5ec9e80220064136242a57997cd7a008a04d830a815016481941288c60c2a05405907ce7687a1630a30ab5f29e15830a858c28c2ac0610180507d9ed4a20aa5ec9e80220067ca2742c67cd7a00880195c09c0b09ed5e69880af5702702c007e0180507d81348d15d41241f4141f604a23058c28c2ad7ca785e008c1630a30ab01840603521c5702702c27b5799e708715c09c0b001f80603221858a0360620507d9e802281381e95116581f7a008a04d3567cd7a0089e802281348d15d41241f7a008903221858a036061e802240c41955615e41805108801a03106504907de802200680c1880af15705208801904e07a036061e80220064131830a815004a08206404a082064048f94206a21f21e10f942004907e01a03106404907c1241f80601442200680c2c007e0180507d97826081241f4141f69e79f289d59607d0507d876a7802301381e95116581f4141f604e07a0360610180520895f41e80d48715c09c0b004e07803606101904e0781b41e00d41b41e00d41b03506d07803506d0780340c41955615e4188141f659206504a23058c28c2ac0c41941241f80601442208206404a08206404a0800c41901241f80680c419ce406404896a7bece4065a64188141f65e09a64180360620507d97817b52895e4188141f61da5e708703606101904e0780360600d8184060148220064132ac0610180507da79d6240601482200641381e80d01805108801a0310650481f4141f69e79f289d0b10180507da79d6242a5798188141f65e09a64188140180507d97826082ba784188141f65e05ed4a20aa07d0507d876a78023058c188141f61da5e708715c08a04e07a54459607d0500641381e80d81840601401904e07803606101904c228134d59f35e802281308a04d23457504907d050064131830a81501641f306504a23058c28c2ad7c81901282081901282081906404907e01a0310640481941241f80601442200657504907d0507da79e7c81901225a9efb3901901258a0360620507d97817b41e00d81840641381e00d07a0360610180520880181e80d48715c09c0b09ed07803506d07803506d0782240c88616280d8188140890310655585790620500680c41941241f80601401a03106404907e01a0300680c1880af15715f1ec08801a03106504907e0181f80680c41901241f80608801a0306202bc55c57c2200641381e80d81840606101904e078036061018220064131830a815016406101805208801904e0781f80601442200680c4190610180507da79d6242a41f8060141f65e09820ae⟩
def d6 : Batch := ⟨⟨877,3581,0x10006003a0006000d00190000000400030010000000050005000c00080000000400090008002400000000000f00040001000000100000000600000006000d00130000002f000900000001000a000d0000000b00040008000b0006000e0000000100150000000500000012000200060000000f00340002000100080009000000050001000000070004000400030000000200010001000800010002000c000700000009000100030000000d000600010001003000010000000f0010000c00040000000000020000000a000800040005000300000021000a0008000200010000000000020001001000000025000200000000000b00110000000000020002000500000013000000030004000900070002000200070000000200190001000a0002000000000010000000060003000300000011000c0004000900010002000700000015000c0000002700000000000a00020001001d000100020014000000000001001d0003000d000d000000000007000000090019000700090006000c000600020002001400000003000200090000001700000003000c00020003000800000000000c00010000001700000001000a000f00030000000c000100020007000d001300000008000000000000000700040004001d0009000000060012000000070009000000000000000400000000000000000001000600000009000c00070003000500090000001a000d00200003006b000400080006000000250000000600030020000b0015000200060000001700180008000a001500050014000f0004000000090018001800000003001d000900020001000d00030001001f000500010009000100040001000600010003000500090002001300010003001100050005000a000000010004000d0002000200010004000000010012001400040002000a00030000000b0004000500000008000d0002000a00060003000300060007000b00120001000500050000000400010017000b00040004000d00000001000600040003000b0001002600090005000300000004000900020007000100010005000200040006000000000005000000000022000800000008000a0008000100020001000300060007001d0002001e0001000200020006000100000016000500030006001e00000001000000030004000000060002000a000f00060009000600050003000500010001000c00030001000400050000000000000005000900070000000200000003000400040001000200050007000100050005001c000200000000000000020000001d0006000f001c000e0001000000000000000100030001001500080000000000000001000c0012000f000300000013000000010006000000060001000700030000000000000000000400030001001300010000000000000000000000040000001e0014001300000002000100080004000a00010003000500030008000000020001000500000000000200020000002a000c00080001001600040014000000030010000b00040002000000010002000f0002000e000100000000000600020005000000000007000000060003000700000001000300060028000b000300030006000200030006000500000001000100030000000000040000000000020001002100000004000700000019000200000014000800020004000100030000000000100004000000080005000000020005000200010000000200000002001b00010000000c0000000200020005001200040005000400000001000000000001000000080003001e000d0008000e00010000000b0000000300070000000300000001000100030003001800050000000000000006000300000000000800030001000400020000000a000600030002000200050001000000000002000200160004000400000005000a00000000000300050001000100010007000200090002000300010002000500000002000000040000000100010008000c00010007001600030000000000000018000a00190008000200030000000c0001000800000000000700190003000900000004001000030006000200010001000100000001000d000000280001000600010002000300090002000500010001000a00000005000b0006000900130000000000040000000500020004000000000003000b00000001000200000002000100050001000000000009000400040000000100000004001800000006000700040007000100040002000000020007000a0000000000000000000400000002001c00090002000100000000000200000011000300050009000a00020000000200000000000500010000000800000000000a001700000000000a0001000f0001000300010002000f000c00020004000200020002000c000400050001000100030000001f00050004000200000000000200090004000800030000,0x20fc6308003100000001ff800018062107e1f90020803f00be110423100002002308be4113e0007ff00000ffc02187e42fc611805ff8861f886020084180442fc8208c00200600800010c0320be30041ff8061f8be40887f1805f1002011460007e1f800000442190001880017c01f83e000c02f93ff00c9f10864f8461f8c401044310c0008402ffc20f8000f800318001013e00803ffffe210024008601fc3fffc03003e2000030ffe31042017c9f1808000820000011fc7f088610fc210fc3f0906007fff18442f881f18be010041f800027c0000000100610fc6000c2000000f8060010020802108840f83e1007e200be51ffe0200231fc63203e218be41fc8310c7f27c21f801f0001f0004400442000011806207c040fc4210fff1846308be41808120be3f8fe21fc2308042110000000100bff08c02f905ff8c620847f19002103e107c1f07c00288001fc5f0fc4000fe008fe007c1f18be20805f0885f00841093e21000310400f9060f8c1ff8002183e00801f08c012086000fe0fffff07fe0180401041f2083f18c8008062210021fc4107c22007e3f83e00083ff8021104222000117fe2003fff8c4218c01f8082f87e000c00f83e2f8be40841fffc3fffc6107c00104021883f0000420fe01006000804107e2f8840f80640883ff8000000200082200060007e1003e0f88200000118020180020088020421000630006011002f90230880100c200883f08fe00844007c4200c04007e107c60000a10803f08c3f180440fc020040008be0193e0f802320040008410080000083f8080180200006100060100001041f1806020004083fff8c60108001043f17fe40842107c0108c4018be0f8be127fe2000410087f08881104612106200c9ff88421888318062087e2ffc7f0fc62083e1f883f1ffe2f8463103e207c0318400ffc00180830041f0fc5f0101f000030000208401f804310401004621800010c40f8fe00882017fe507c2211083108a017c61188610045ff80a0ffc43f8c40183e018fe400c3f0041f0041f000401fc00f87e2f886208c6000be0f8c1ff8bff00003090401842000442f88bf10021f903f00462100000100200804000401fc1f000010087f17c4110be010c8120423fffe200c21ffc041884400803f87e1f8c7f187e020c02090420fc0007c20f8fe1188030003f00c5f07c1f00420087ff000641004207c600105f08fe0188620fc01008420fc9f004030ffe00041f07c001800110004f8be31fc5f18001000000886007c0100040080020000018443010420088308c9f07c210848218020180020082008824087e4184211806110840f881f0fc4208c21ffc412000000000103e10004000c0400c7f17fe007c00f8483004a10882110800f90621ffe3004001885ff8822003e1f80000803f1002109003280220801f18423ffc4100c43f8801f84630008200863097ff18061f8444f90200846508fe420864083e320c7f0047f087ff1008100c5f080630044000020088031904000041f8c5f200411882221063f8bfff93e4100200007ff9080f847ff844110020083e310820f882110863f8fe11084000c01083e010442f90020848018460f9001ffc5f103e410082f83e02884110bfff87e120fe227c432082317c610fc2011022fffe20045f18c62f8c1f10c5f00440ffc3ff83e1f806200063003e000001080bf10803f8442080241ffe417fe2ffc25088030809f01021f87e3100000084010460f906417fe01885f008030883f1fc5f0886110c21f8c6418bff0082018fe2088a0ffc011fc4008401f8860f80000fc01180000800000002000631803f1002000800f840000002f80410902110820104010044508c5ff87e010c620040007c0008004f8c4200060f8c0218c6410c2310424084602045ff8bff0ffe3f8462110232147f17fe318be3f800317fe31003f090621044107c611086420c6008c4408be020c632fc1f08844f8443ffc611888017cbff9424f887ff8be31088110bff17c01008611802400c8000000f8c02f80040040318c22088040fc011082018420000000000010040ffc7f007e1003fff8401f8c231801f103e211020f802218fe4010630009f0088000bff20c00104000800220440f83e00806100002ffca2183e32080208844f84601807f10463ffc441882400001180000000407c8000460003fff885f20085083ff00861084620044018000f9003188812000018423007e100421f840500022110401842110fe010c23003e0f80020801f07c1f0004010c5f17fff08c032804100881f90010041f1800108823f8c00f840218880080010804218c00004410002208c6311000087ff2006200023113ff10461f8403008400000000c610002200fe017c41f8c0010c02ffc9ff803f07fe100000088410081f184621085fffc220080200403f805f07c0300022f8021203e00081f0080208fe00fc0100c5f18c8427c60f80201840410483f8be007c400fc9f18465107e327c2208020ffc420045f0fc1f0902118fe4f8fe209044183e10041f0081f207e110860f83e0103ff0044000860083e307c7f10c8018fe007c012001f0ffe0083ff083e11884018c7f1fc61f87ff17c2208840f902008be3180031048300004f800209064f845ff8444ffc3f007e227fe217fff003ff004620084200883f84600000000c3f20480183e20006000be00802200fff20fe0f801f00c4207c9f00062187e0188210fc0009044f900228864008811fc9f180821081f0fc1f1001f00c2318000f83e0183e0fffe12080000863080000000000800200000006107c00000620047ff84a00081ff801f003e20001f18c0200000000000801f07fe30083f00021f8c831fc401808007fe310000f8001003e0103e0f803f0041f1886100c611087f080411fc6117c610040017c8021400f807f0800000800193e008c5f20c3f10fff104a1f8820f8822f8820f844118be2f83e007c64003e2213e018062ffc02084010080400863087e017c00180030000000020003e010400f840207c00000000fc041fc43f84020082110c231901ff83ff0044018800ffc001fc0100000ffc0120c0020c3ff84420000000002f8002f80002006301061000000040017c43⟩,
  0x3e50129c03e4011f403e3012fa03e2010d303e10117803e0012f703df0104403de0126603dd0106603dc0126603db0126503da0106503d90126403d70206303d50206303d40126e03d30126303d20106203d00206003cf0126d03ce0126203cd0105f03cc0126d03cb0126203ca0105f03c90126c03c80105e03c70126b03c60126103c50126003c40126a03c30105d03c20126903c10125f03c00126903bf0126903be0125f03bd0126803bc0125e03bb0105c03ba0125d03b90126703b80125d03b70126703b60125d03b50124a03b40124a03b30124903b20124303b10124203b0012cc03af012ce03ae0123f03ad012cd03ac0123e03ab011c103aa0123d03a9011c003a70223b03a6011bf03a40223b03a3011bf03a10223b03a0011bf039f0123a039e011be039d0123a039c011be039b01239039a011770399011790398012390397011770396012380395011760394012510393011a7039201251039101250039001160038f0124f038e011a6038d0115f038c0124f038b011a6038a0115f03890124e03880124e03870115e03860124d03850124c03840129b03830124b03820129a0381012f80380012f5037f0122e037e0122d037d01227037c012c9037b01227037a011c80379011720378012240377012230376011c70375012230374011c70373012230372011c7037101222037001171036f01222036e012cb036d01221036c01220036b012ca036a0121f0369011ae0367022340366011ad0365011570363022340362011ad036002234035f011ad035e01157035d01233035c01156035b01233035a0115603590123203580115503570129903560123103540229703530123003510229703500122f034f011ac034e011ab034d01285034a032070347032070344032040342022c00340022be033f01203033d022bc033a032000337032000335021fe0332031fb0330022ba032e022b8032d011fa032a0328203280228003250327d0323022b60322011f90321012b5031f022b3031e011f8031c0227b031b011f70319022790318011f60316022b10314022770312022f3031101213031001212030f012f2030d022f0030b022f0030a0121103090121003080120f0306022ee0305012ed03040120e0302022eb03010120d03000114f02ff0128702fe0129602fd0129502fc0128602fb0128602fa0129402f80229202f70114e02f50229002f40114d02f20228e02f00228c02ef0128b02ed022af02ec0116602eb0116502ea012ae02e90129f02e80129f02e6022ac02e5012a002e40129e02e1032a902de032a602dd0129d02dc012a502da022a302d90121b02d8012ea02d7012e902d60121a02d3032e602d0032e302ce022e102cc022e102cb0121902ca0121802c8022df02c70121702c5022c702c4012de02c2022c502c0022dc02be022dc02bc022da02bb012d902b9022d702b8012d602b7012d602b50227502b30227302b20127202b0022d402ae022d402ad012d302ab022d102a9022cf02a8012c402a70116b02a60114c02a5012c402a40116b02a30114c02a20127102a10127002a00116a029f0114b029e0116a029d0114b029c01270029b0116a029a0114b0299012c302980126f02970126f0296012c20295012c20294012260293012f6029201248029101162029001035028f01248028e01162028d01035028c01248028b01162028a01035028901161028801247028701034028601241028501175028401028028301241028201028028101240027f02026027e0122c027d01052027c0122c027b01159027a0105202780205002770122b02760115802750122b02740115802720205002710122b027001158026e02050026d01225026c01043026b01170026a0104202690117002680119002660218e02640218e02620218c02610118b02600118a025e02188025c02186025a0218402580218202560218002550117f02530217d02510217d02500117c024f0117b024c0311d024a0211b024703118024403115024103112023e03112023c02109023a021090239011080236031050233031020230030ff022f0119c022e0119b022d0119a022c01199022b01198022902196022702196022601195022501194022401194022202192022101191021f02123021e01122021c02120021a0212002180211002150310d02140110c02130110b02120110b02110101b021001169020f0101a020e01168020d01168020c01167020b01019020a011a50209010a30208011a40207010a20206010a20205011b40204011b40203010bb0202011b30201010ba0200010ba01ff010b901fe011b201fd010b901fc0114a01fb0102501fa0102501f90114a01f80114a01f70102501f60114901f50102401f40102401f30114801f20102301f10114701f00114701ef0122a01ee0105501ed012f901ec0113001eb0113001ea0112f01e90112e01e70212c01e60112b01e50112a01e40112901e20212701e00212701df0112601de0112501db031e501d9021e301d8011e201d7011e101d6011e101d4021d101d2021d101d0021cf01cf011ce01ce0114601cc0214401ca0214201c80214001c60213e01c50113d01c40113c01c20213a01c00213a01be0213801bd0113701bc0113601ba0213401b80213401b60213201b50113101b2031f101af031ee01ac031eb01ab011ea01a9021e801a7021e801a5021df01a2031dc019f031d9019c031d60199031d30196031d301950120c01940120c0193011bb01920120b0191011ba01900120b018f011ba018e0120b018d011ba018c011b9018b011b9018a0120a0189011b801880128a01870115201860128a018501151018401289018301151018201288018101150018001288017f012a2017e01164017d012a1017c012a1017b01163017a0119f01790121601780121501770121401760119e01750119d01740119d0173012290172011b10171011b1017001228016f01054016e0121e016d011ca016c0104f016b0121e016a0104f01680221c0167011c901660104e01640221c0163011c901620104e01600221c015f011c9015e0104e015d01246015c01039015b01039015a012460159011aa0158010380156022440155012370154010330153011c30152010320151012360150011c2014f01236014e011c2014d01032014c01236014b011c2014a0103201490106e01480125c01470107801460106d01450125b01440125b01430107801420106d01410125a013f02258013e01077013d0106c013b0225601390225601380107601370125501360107501350107401340125401330107401320107301310106b013001072012f0106a012e01072012d01072012c0106a012b01069012a0125301290107101280106801270107001260106801250106801240107001230106f0122010670121012520120010aa011f01053011e01053011d0104d011c0104c011b0117a0119020d70117020d701160104b0115010d601140104a01130116f01120104901110116e0110011cd010f0116d010d02047010c0116d010a020470109011cd01080116d01060204701050116c0104011cc0103010460102011cc0101010460100011cb00ff0104500fe0105b00fd010a900fc0105a00fb0115400fa0105900f90115400f80105900f70115400f60105900f50105800f40115300f3011b000f20105700f1011af00f00105700ef0105600ee010a800ed010a700ec0103700eb0103600ea0103100e90103000e80103000e7010d500e60102f00e50102e00e4011c600e30117400e20102d00e10117400e0011c600df0102d00de011c500dd0102c00dc0117300db0102b00da0102b00d9011c400d80102a00d70102a00d6010d400d50102900d4012fb00d30115d00d20104100d10115d00d00104100cf0115c00cd0203f00cc0115c00ca0203f00c90115c00c70203f00c6011f500c5011a900c40103e00c3011a900c20103e00c1011a800c00103d00bf010a600be0103c00bd010a500bc0103b00bb0103a00ba0115b00b90115a00b70208f00b50208d00b30201200b00300f00ad0300f00aa0300c00a7030c800a5020c600a2030c300a10100b009e03008009b030080098030050097010c200950208b009401004009202089009002087008f01003008d020c0008b020be008a010020089010860087020840086010010085010000083020820081020bc007f02080007d020fd007b020fd0078030fa0077010180074030f70073010170072010f60071010f5007001016006f01015006d020f3006c0101400690309f00660309c0065010a400640109300630109200620109200600209a005f011a3005d02098005c011a2005b01097005a010910058020950057010940055020b70054011b70052020b50051011b6004f020b3004e010ac004d010ac004c010b2004b010b1004a010b00049011b50048010ab0047010af0045020ad0044010f20042020f0004101022004001021003e020ee003c020ee003b01020003a0101f0038020ec0037010eb00360101e00350101d0033020e900320101c0030020e7002f010e6002d020e4002c010d2002a020d00029010e30028010e30026020ce0024020e10022020e10021010e0001f020de001d020dc001c010db001a0207e00180207c0016020d90014020d90013011bd0012011a10011011bd0010011a1000f010cd000e011bd000d011a1000c010cd000b0107b000a011bc0009011a000080107a0007011bc0006011a000050107a0004010cc0003010790002010790001010cb0000010cb,
  0x2d007e0340040018c0cd0050800200080020000262000800200084e00948002000024213402320008002000800200080020000222000800029c84c00848002000800200080002a0800008080020008002000800212c8002000800026880020008002000098212809701d480021248002120800211c80020008002000800200080002588460190800200080001888002000800027c80020008002000800200005c2000800200009e200080002740b303380cb200009220008002114800018408d200080020008002000800200080020008000230800030408b20008002000800200080020008002110800210c80020008000254842200005a200009420008412000800200009320000702000800210080020fc800200080020f880020008002000800020c8002000800200083d200080020008002000800200083c20008002000800020880020008002000800200080020000bd200080002f083b200008120e880002000ad200080020000bb20000ac200080002188002000800032880020000852000800200080003248002000839021080002bc80002c880002b80b12000800200080020000592000800200080020008002000800017480002dc80002e880020000b62000800200080020000b902d4800200080020000c8031c08920008002000800200080020000c62000800022080020e0800021c83720000c520000c0200080020000c420d883520d080020000c3200080002ac8332000800200080020000c22000800200080020008002000800200080020000aa200080020008002000800200080002fc80002a40be200008f03308002000800200080020008002000800200009c200083220c480020c0800026480000288002000800200080020008000244800200080020008002000800200001a023880020008002000800200082f2000068200080020008002000800019c8002000800200080020b880020008002000066200080020008002000800200080020008002000800200004f2000800200004e20008002000800200004b20008002000800200080020008002000800200006b20008002000800200006a200082d20b00692000800200080020008002000800200005020008002000800200004d013080020ac05f200080020a805e200080000d08002000800200080000e88002000829200080020000582000800200080020008002000800015c80020a0800024001c033c827014c82620008002000052200080020008002000051200080020008002000800200007c200007b200080001e080020008002000800200082520008002000056200080020008002000800200005520008002000800209080001508002000800200080020008002000800200080020008002000800200007d200080020008002000800200007a20008002000800200080001e4800200080020008002000800200080001d08002000800208c80001cc800200082220000b02000800200080002e08002000800200006d2000821200006c208080020008002000800006c800200080020008002000800200080020008002000019200008a2000800200081f20788002074010200009b200000e2000800200080020008002000800200080020000a6200080020008002000800029481c0290800200081b028c8002000800028880020008002000800200080020008002000800009c0a120008002000800200080000a081a028080020648002000018019480020008002060800200001720000160180800205c8002058800200080020008002000800200081500548002000077200001f2000800200080020008002000800007880001c4800200080000740352000800003c8002000814200000d20008002000800200007620008000030800200080020008002000041002c0d1200080020008002000800200081320008122000811200007f2000800204001301bc80020000122000800004480f016c80020008002000800200080020008002038800200080d20008002000800200080020008002000800000c800200080c200080b200080020288002000800200000220008002000800200080000f0800202400100b88002020000200080000b403b200002c200080001288002000800200080000188002000800001404901208002000800201c0042000800200080000cc8002000031200003020000322000800200006e200002f200080020008002000800200080001c880020000372000039200003820000362000800200004720008002000800011880020008002000009200080020000082000806200000720008002000800200080020148002000045200003f20008000110800201080320088002000043200002b200480020008002000042200080020008002000800200080000a880020008002000800200003e200002900f4800,
  0x90004019204289a2004319001c85a000495a000499a004c089800488a001009920023da2004889020498a220e989200281a004488a200429a000804a200481a2002a5a001609a2214b1900120192012b9a204605a2016099801609a200085a00008da2016059a01605a201608a204485a21041998000c0a000201920021092000a4a024c1490052a1a2000859a02081a014498a0004049201220a220c9590002919001281a001685a001688980168890002089200089a0004b090002bc90000849220c89a000409a0250199201c049a00409a200c09a000418a200e88a200410a000088a004224a0004a8a200409a200885a025630a201488900523892000a5a2006019800201a2016889801688a000688,
  0⟩
def lastRanges : Nat := 0xd1010b400d00107e00cf010d000ce0104000cd0106300cc010cd00cb0101400ca0102600c90102500c80102400c70102300c60102200c5010a700c40102100c3010a800c20102000c10109a00c00109800bf0109700be0107500bd0109600bc0106400bb0106200ba0109f00b90105c00b80109e00b70109d00b6010b300b5010ce00b4010cb00b30109200b20106100b10108d00b00108c00af010c100ae0108b00ad0109500ac0105a00ab0109400aa0109300a90107000a80108300a70108200a6010bd00a5010bc00a40108100a30108000a2010ad00a1010bb00a0010ac009f01086009e010ca009d01085009c010c9009b01084009a010af0099010b20098010ae0097010b100960105900950105d0094010b70093010ba0092010b60091010b90090010b5008f010c8008e010c7008d01089008c010c6008b01088008a010870089010c50088010c00087010c40086010c30085010ab0084010c20083010aa0082010bf0081010a90080010be007f0108f007e010cc007d0109c007c01099007b0100a007a0109100790101a00780108e00770106800760106700750106600740104f00730104e00720104b00710106b00700106a006f01069006e01050006d0104d006c0104c006b0105f006a0105e00690103400680103a00670105800660105700650109000640101c0063010cf006201053006101052006001051005f0107c005e0107b005d01078005c01056005b01055005a0105400590107d00580107a0057010790056010740055010730054010b00053010b800520106d00510106c00500101b004f01019004e0108a004d01010004c0109b004b0100e004a010a60049010a50048010a40047010a30046010a20045010270044010a10043010280042010a0004101018004001065003f01017003e01016003d01060003c01015003b01077003a0101f00390101e00380107100370101d00360103500350100f00340100d00330107600320100c00310104100300100b002f010d1002e0107f002d01013002c0106f002b01012002a0101100290105b00280100300270100200260103c00250100100240102e00230100000220102d00210103b00200102c001f0104a001e01006001d01005001c01049001b01048001a0100400190103300180103100170103000160103200150106e00140102f001301072001201037001101039001001038000f01036000e01047000d01046000c01009000b01008000a0100700090104500080103f00070104400060104300050102b00040104200030102a00020103e00010102900000103d
def axesData : Nat := 0x1eb591121437cf21cb86e1f3c7b1213d82e66198f9aea534ee2cc4b74d47339a4466b1dc8a74e25b98e29fbb8105ec88d11999726a7afe525cb8bf47540952e24886762967afdc4186f23bf990dac88b0603878f5b406b14e967afe24187217cfe546fea86fdc3c7535c9935019459d01daf1eba6c3794678e9f4470f5eb9195a4551d264f1e957b8a3c379d61b242bf5437f1213a8ee5dc08939ea547991a5cd163c064f21c17af233e72ed9c0670e243eaca24e86f4ae27ae622f43a9d44670dcc4d77693c8d363bd79775d28ce25c874d78d15d478ae931e44280eeca7d501c45676f74880eedb3dc9eceab73493e85275bd3d0a34716cdd0b8739f426ef759e9b6c9431739d3e72cc5ba70f21bbc65bacd7537aba8921ee3765a3bf691e4c880fa2db9a49f4293ade9e851a38b66e85c39cfa1377bacf4db64a18b9ce9f39662dd38790dde32dd66ba9bd5d4490f71bb2d653ea80e22b3b7ba440776d9ee4f675198f9a2bb997529a4b74d47339a4466b1dc8a74e25b98e29fbb812deb882f644688cccb9353d7f2bf4751d8a5a04a97124437afdc4186f22c18114e9670f1eb680d5ebf89061c882e5a3992e17cfe546fea86fdc3c7535c9935019459d01daf1eba8cf1d0e6bc9f4470f5eb9195a4551d22af713278f63c3790d9c4eb0d9215faa13a8f0dfc472ee0449cf52a3cd362c046973458f0193c8719f3982f5e43eac9e95c5127437ae622f43a9d44670dcc4d77693c8d363bd79775d28ce25c874d78d15d478ae
end CubeWalk

/-! ## Checking the seven tables and the reference vectors -/

namespace CubeWalk
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verification0 : run 972 (baseCheck t0 d0) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verification1 : run 354 (stage t0 t1 d1 0) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verification2 : run 268 (stage t1 t2 d2 1) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verification3 : run 480 (stage t2 t3 d3 2) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verification4 : run 842 (stage t3 t4 d4 3) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verification5 : run 1116 (stage t4 t5 d5 4) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verification6 : run 764 (stage t5 t6 d6 5) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verification7 : run 210 (finish t6 lastRanges axesData) = true := by decide +kernel
end CubeWalk

/-! ## The bound on primitive triples -/

namespace CubeWalk

theorem cap : BoardBound := by
  intro X D dist hz x hv
  have h0 := D.base (s:=t0) (d:=d0) verification0
  have h1 := D.extend (t:=t1) (d:=d1) h0 verification1
  have h2 := D.extend (t:=t2) (d:=d2) h1 verification2
  have h3 := D.extend (t:=t3) (d:=d3) h2 verification3
  have h4 := D.extend (t:=t4) (d:=d4) h3 verification4
  have h5 := D.extend (t:=t5) (d:=d5) h4 verification5
  have h6 := D.extend (t:=t6) (d:=d6) h5 verification6
  obtain ⟨u,hu,he⟩ := D.references (b:=lastRanges) (d:=axesData) h6 verification7
  have hpar := D.parallel dist hz u he x
  have hp : 0 < norm (D.v x) :=
    lt_of_le_of_lt (by nlinarith [sq_nonneg D.t]) (D.big x)
  exact le_trans (prim_bound hv hp (hu x).1 hpar) (hu x).2

end CubeWalk

/-! ## The conjunction -/

namespace CubeWalk

theorem mixed (leg : Legendre) (cb : BoardBound) : CountCube282091.H2 := by
  intro n hn
  rcases hn with h|h
  · by_cases hl : 568000 ≤ n
    · exact mixed_large leg cb n (Or.inl ⟨h,hl⟩)
    exact small2 check2 n h (by omega)
  · by_cases hl : 4280000 ≤ n
    · exact mixed_large leg cb n (Or.inr ⟨h,hl⟩)
    exact small5 check5 n h (by omega)

theorem exceptional (leg : Legendre) : CountCube282091.H3 := by
  intro n h he
  by_cases hl : 140625 ≤ n
  · exact rare_large leg n he h hl
  exact small3 check3 n h (by omega)

theorem count_all (cb : BoardBound) : ∀ n, 0 < OMA.S_oeis_a282091.a n := by
  have leg : Legendre := ThreeSquares.three_squares
  apply CountCube282091.main _ (mixed leg cb) (exceptional leg)
  intro n hn
  obtain ⟨x,y,z,h⟩ := leg n hn
  exact ⟨x,y,z,by exact_mod_cast h⟩

end CubeWalk

theorem OMA.solution : OMA.R_oeis_a282091_R1.H1 := by
  exact CubeWalk.count_all CubeWalk.cap
