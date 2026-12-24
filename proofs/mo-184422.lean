import OMAStatements.S_mo_184422

/-!
# Thinning the XOR of two product-generic random reals
Source: https://mathoverflow.net/questions/184422/nonmeager-in-random-times-random-extension
Credit: @Cameron-Lyons

In the product extension, non(M) is at most the ground-model
bounding number b. This gives a negative answer whenever b < non(M)
in the ground model. The result is for the direct product of the
two ground-model random algebras.

The counterexample universe can be obtained from CH by adding ℵ₂
random reals with the product probability measure algebra. Here
are details of the standard facts needed about this preliminary
model (compare Brendle, Shattered Iterations, arXiv:2302.05069,
introduction, for random models). The probability algebra is ccc
by finite additivity. It is bounding, since for a name for a map
ℕ → ℕ one can bound its nth coordinate outside a set of measure
at most 2^(-n) and use the summable tail. Consequently the old
increasing maps still form an unbounded family of size ℵ₁.
Each family of ℵ₁ reals is in a subextension on at most ℵ₁
coordinates by reading names on countable antichains, each event
having a countably supported representative. A fresh coordinate
is random over this subextension by product measure and Fubini.
Its translate of a fixed Borel meager set of full measure contains
every real of the subextension. Indeed for each such x the set of
translators covering x has full measure. A meager conull set is
the complement of an intersection of dense open sets with measures
tending to zero. Thus non(M) is at least ℵ₂ in the preliminary model.

Now work in an arbitrary ground model with the product forcing
of the question. A positive rectangle means two positive Borel
conditions. Order by coordinatewise inclusion, using representatives
and intersecting to refine modulo null. Two conditions are compatible
exactly when both marginal intersections have positive measure.
Use the usual fair coin law, invariant under all fixed bit flips.
The countable chain condition is verified below, so cardinals are
preserved. Names for finite intervals and words are read on countable
maximal antichains. Given a condition forcing our proposed set
meager, choose a name for the sequence of words from blockSmall
below it, extending the sequence by defaults elsewhere. For each n
take such an antichain deciding the endpoint and word. Record the
finite word as a bit sequence padded elsewhere with zeros. This is
a predense table in the exact sense of the statement.

For each f in an unbounded family F of increasing maps, use the
real x_f(k) given by the XOR of the two generic bits at position
f(k). There is a family of such maps of size b, since every map
is dominated by an increasing one (take increasing partial sums
of its values plus one). The proof supplies a SINGLE f for the
whole table. Below every rectangle and past every cutoff another
rectangle decides a match. Finite bit tests on a whole positive
rectangle give the corresponding forced statements, by splitting
into cylinders. Thus the top condition forces infinitely many
matches for this f, contradicting the proposed meager cover. In
the preliminary example the new value is therefore exactly ℵ₁.

Here is the uniformity argument behind the proof. Fix n and a pair
K,L of cylinders of equal depth and hence equal mass c > 0.
Enumerate all decisions j together with all pairs of equal-depth
cylinders U,V. Maintain residual sets R,S initially K,L. For each
test, take the portions of R,S in the two decision sets and in
U,V respectively. If each portion has more than 95 percent of
its cylinder, remove both. One final residual must be null.
Otherwise a single j meets both residuals positively, and simultaneous
density at a sufficiently fine depth yields a test that would
already have removed the corresponding intersections. Thus after
finitely many tests the residual masses sum to less than 3c/2.

If X,Y fill more than 95 percent of K,L respectively, keep score
   3 (μ(X ∩ R) + μ(Y ∩ S)) - 2 (μ(R) + μ(S)).
Initially this exceeds 3c/2, and it never exceeds the residual mass
sum. For some test the intersections of X,Y with the two decision
sets inside U,V must have total measure greater than μ(U).
Otherwise every removal deletes at most μ(U) in the first sum
but more than 1.9 μ(U) in the second and cannot decrease the score.

A translation from U onto V can prescribe any XOR pattern past
their depth. The strict mass inequality ensures positive overlap.
Restricting to a finer cylinder fixes the finitely many tested bits
and gives an actual rectangle of agreement. At step n bound the
depths of the finite searches for the first n+1 cylinder pairs.
Pick f in F beating those bounds infinitely often. Every X,Y has
some fixed high-density cylinder pair, so this one f works below
every rectangle at arbitrarily late indices.
-/

namespace OMA.S_mo_184422

open Set Filter Function MeasureTheory PiNat
open scoped Classical Topology ENNReal BigOperators

noncomputable section

/-! ## Binary cells and compact refinement -/

section

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {D : Table}

lemma cellOpen (x : Bits) (n : ℕ) : IsOpen (cylinder x n) :=
  isOpen_cylinder (fun _ => Bool) x n

lemma cellMeas (x : Bits) (n : ℕ) : MeasurableSet (cylinder x n) :=
  (cellOpen x n).measurableSet

lemma refineOpen {K U : Set Bits} (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, cylinder x n ⊆ U := by
  have h : ∀ x : K, ∃ n, cylinder x.val n ⊆ U := by
    intro x
    obtain ⟨_,⟨y,n,rfl⟩,hx,hu⟩ := (isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open
      (hs x.property) hU
    exact ⟨n,(mem_cylinder_iff_eq.1 hx).symm ▸ hu⟩
  choose m hm using h
  let c := fun x : K => cylinder x.val (m x)
  obtain ⟨s,hs'⟩ := hK.elim_finite_subcover c (fun _ => cellOpen _ _) (fun x hx =>
    mem_iUnion.2 ⟨⟨x,hx⟩,self_mem_cylinder _ _⟩)
  refine ⟨s.sup m,?_⟩
  intro n hn x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.1 (hs' hx)
  have hy' : m y ≤ n := le_trans (Finset.le_sup hy) hn
  apply (cylinder_anti x hy').trans
  rw [mem_cylinder_iff_eq.1 (show x ∈ cylinder y.val (m y) from hxy)]
  exact hm y

lemma divideCell (μ : Measure Bits) [IsProbabilityMeasure μ] {S : Set Bits}
    (hs : MeasurableSet S) (x : Bits) (n : ℕ) :
    μ.real (S ∩ cylinder x n) =
      μ.real (S ∩ cylinder (update x n false) (n+1)) +
      μ.real (S ∩ cylinder (update x n true) (n+1)) := by
  have e : cylinder x n =
      cylinder (update x n false) (n+1) ∪ cylinder (update x n true) (n+1) := by
    rw [← iUnion_cylinder_update]
    ext y
    simp only [mem_iUnion,mem_union]
    exact ⟨fun ⟨b,hb⟩ => by cases b; exact .inl hb; exact .inr hb,
      fun h => h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)⟩
  rw [e,inter_union_distrib_left]
  apply measureReal_union _ (hs.inter (cellMeas _ _))
  rw [disjoint_left]
  intro y hy hz
  have h0 := mem_cylinder_iff.1 hy.2 n n.lt_succ_self
  have h1 := mem_cylinder_iff.1 hz.2 n n.lt_succ_self
  simp at h0 h1
  exact Bool.false_ne_true (h0.symm.trans h1)

end

/-! ## High density at every sufficiently large depth -/

section

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {D : Table}

lemma ratioCell {K U : Set Bits} (hk : MeasurableSet K) (hu : MeasurableSet U)
    (h : 19 * μ.real U < 20 * μ.real K) (n : ℕ) :
    ∃ x : Bits, 19 * μ.real (U ∩ cylinder x n) < 20 * μ.real (K ∩ cylinder x n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => false,?_⟩
    simpa only [cylinder_zero,inter_univ] using h
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    rw [divideCell μ hu x n,divideCell μ hk x n] at hx
    by_contra! he
    linarith [he (update x n false),he (update x n true)]

def thick (μ : Measure Bits) (A S : Set Bits) : Prop :=
  19 * μ.real S < 20 * μ.real (A ∩ S)

lemma density {A : Set Bits} (h : positive μ A) :
    ∀ᶠ n : ℕ in atTop, ∃ x : Bits, thick μ A (cylinder x n) := by
  let : MetricSpace Bits := PiNat.metricSpace (E := fun _ => Bool)
  have ha := h.2
  obtain ⟨K,hk,hK,bk⟩ := h.1.exists_lt_isCompact_of_ne_top (measure_ne_top μ A)
    ((ENNReal.ofReal_lt_iff_lt_toReal (show 0 ≤ μ.real A * 99 / 100 by positivity)
      (measure_ne_top μ A)).2 (by change _ < μ.real A; linarith))
  obtain ⟨U,hu,hU,bu⟩ := A.exists_isOpen_lt_of_lt (ENNReal.ofReal (μ.real A * 101 / 100))
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ A)).2
      (by change μ.real A < _; linarith))
  have u : μ.real U < μ.real A * 101 / 100 :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ U)).1 bu
  have k : μ.real A * 99 / 100 < μ.real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top μ K)).1 bk
  obtain ⟨N,hN⟩ := refineOpen hK hU (hk.trans hu)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨x,hx⟩ := ratioCell (μ := μ) hK.isClosed.measurableSet hU.measurableSet (by linarith) n
  have hpos : 0 < μ.real (K ∩ cylinder x n) := by
    linarith [measureReal_nonneg (μ := μ) (s := U ∩ cylinder x n)]
  have ne : (K ∩ cylinder x n).Nonempty := by
    by_contra hn'
    rw [not_nonempty_iff_eq_empty.1 hn',measureReal_empty] at hpos
    exact hpos.false
  obtain ⟨y,hy,hxy⟩ := ne
  have hs : cylinder x n ⊆ U := by
    rw [← mem_cylinder_iff_eq.1 hxy]
    exact hN n hn y hy
  rw [inter_eq_self_of_subset_right hs] at hx
  exact ⟨x,hx.trans_le (mul_le_mul_of_nonneg_left (measureReal_mono (inter_subset_inter_left _ hk)) (by positivity))⟩

end

/-! ## Enumerating pairs of cylinders of equal depth -/

section

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {D : Table}

structure Window where
  u : Bits
  v : Bits
  depth : ℕ

def Window.L (w : Window) := cylinder w.u w.depth
def Window.R (w : Window) := cylinder w.v w.depth

abbrev Code := Σ k : ℕ, (Fin k → Bool) × (Fin k → Bool)

def padded {n : ℕ} (a : Fin n → Bool) : Bits :=
  fun i => if h : i < n then a ⟨i,h⟩ else false

def windows (i : ℕ) : Window :=
  let c := (exists_surjective_nat Code).choose i
  ⟨padded c.2.1,padded c.2.2,c.1⟩

lemma hasWindow (n : ℕ) (x y : Bits) :
    ∃ i, (windows i).L = cylinder x n ∧ (windows i).R = cylinder y n := by
  let c : Code := ⟨n,fun j => x j,fun j => y j⟩
  obtain ⟨i,e⟩ := (exists_surjective_nat Code).choose_spec c
  refine ⟨i,?_⟩
  unfold windows
  rw [e]
  constructor <;> apply mem_cylinder_iff_eq.1 <;> apply mem_cylinder_iff.2 <;>
    intro j hj <;> simp [c,padded,hj]

lemma denseWindow {X Y : Set Bits} (hx : positive μ X) (hy : positive μ Y) :
    ∃ i, thick μ X (windows i).L ∧ thick μ Y (windows i).R := by
  obtain ⟨n,⟨x,hx'⟩,y,hy'⟩ := ((density hx).and (density hy)).exists
  obtain ⟨i,h₁,h₂⟩ := hasWindow n x y
  exact ⟨i,by rwa [h₁],by rwa [h₂]⟩

omit [IsProbabilityMeasure μ] in
lemma thick.pos {X S : Set Bits} (h : thick μ X S) : 0 < μ.real (X ∩ S) := by
  unfold thick at h
  linarith [measureReal_nonneg (μ := μ) (s := S)]

lemma thick.cell {X S : Set Bits} (h : thick μ X S) : 0 < μ.real S :=
  h.pos.trans_le (measureReal_mono inter_subset_right)

lemma thick.more {X Y S : Set Bits} (h : thick μ X S) (hxy : X ⊆ Y) : thick μ Y S :=
  h.trans_le (mul_le_mul_of_nonneg_left
    (measureReal_mono (inter_subset_inter_left _ hxy)) (by positivity))

end

/-! ## Transport between cylinders -/

section

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {D : Table}

lemma shifted (z : Bits) : Measurable (shift z) := by
  apply measurable_pi_lambda
  intro k
  exact (measurable_of_finite (fun b => xor (z k) b)).comp (measurable_pi_apply k)

lemma undoShift (z : Bits) : Involutive (shift z) := by
  intro x
  funext k
  simp [shift]

lemma shiftMove {w : Window} {z : Bits} (hz : ∀ k < w.depth, z k = xor (w.u k) (w.v k)) :
    shift z ⁻¹' w.R = w.L := by
  ext x
  simp only [Window.L,Window.R,mem_preimage,mem_cylinder_iff,shift]
  constructor
  · intro h k hk
    have e := h k hk
    rw [hz k hk] at e
    revert e
    cases w.u k <;> cases w.v k <;> cases x k <;> decide
  · intro h k hk
    rw [hz k hk,h k hk]
    cases w.u k <;> cases w.v k <;> decide

omit [IsProbabilityMeasure μ] in
lemma coin.same (hc : coin μ) (z : Bits) {s : Set Bits} (hs : MeasurableSet s) :
    μ.real (shift z ⁻¹' s) = μ.real s := by rw [measureReal_def,hc _ s hs,measureReal_def]

omit [IsProbabilityMeasure μ] in
lemma coin.balanced (hc : coin μ) (w : Window) : μ.real w.L = μ.real w.R := by
  let z := shift w.u w.v
  exact (congrArg μ.real (shiftMove (w := w) (z := z) (fun _ _ => rfl))).symm.trans
    (hc.same z (cellMeas _ _))

lemma hitShift (hc : coin μ) {A B : Set Bits} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (w : Window) (h₁ : A ⊆ w.L) (h₂ : B ⊆ w.R) (big : μ.real w.L < μ.real A + μ.real B)
    (z : Bits) (hz : ∀ k < w.depth, z k = xor (w.u k) (w.v k)) :
    positive μ (A ∩ shift z ⁻¹' B) := by
  have hpre : MeasurableSet (shift z ⁻¹' B) := (shifted z) hb
  have hpre' : shift z ⁻¹' B ⊆ w.L :=
    (preimage_mono h₂).trans (shiftMove hz).le
  refine ⟨ha.inter hpre,?_⟩
  have he := measureReal_union_add_inter (μ := μ) (s := A) hpre
  have hle := measureReal_mono (μ := μ) (union_subset h₁ hpre')
  linarith [hc.same z hb]

end

/-! ## Fixing all tested bits on a positive rectangle -/

section

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {D : Table}

def wellPlaced (μ : Measure Bits) (D : Table) (n : ℕ) (X Y : Set Bits)
    (j : ℕ) (w : Window) : Prop :=
  μ.real w.L < μ.real ((X ∩ (D n j).left) ∩ w.L) +
    μ.real ((Y ∩ (D n j).right) ∩ w.R)

lemma lock (hc : coin μ) {A B : Set Bits} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (w : Window) (h₁ : A ⊆ w.L) (h₂ : B ⊆ w.R) (big : μ.real w.L < μ.real A + μ.real B)
    {f : ℕ → ℕ} (hf : StrictMono f) (n m : ℕ) (hr : w.depth ≤ f n) (u : Bits) :
    ∃ P Q : Set Bits, positive μ P ∧ positive μ Q ∧ P ⊆ A ∧ Q ⊆ B ∧
      ∀ x ∈ P, ∀ y ∈ Q, ∀ k, n ≤ k → k < m → xor (x (f k)) (y (f k)) = u k := by
  let z : Bits := fun l => if l < w.depth then xor (w.u l) (w.v l) else u (invFun f l)
  have hz : ∀ k < w.depth, z k = xor (w.u k) (w.v k) := fun _ h => if_pos h
  let S := A ∩ shift z ⁻¹' B
  have hs : positive μ S := hitShift hc ha hb w h₁ h₂ big z hz
  obtain ⟨r,hr',t,ht⟩ := ((eventually_ge_atTop (f m)).and (density hs)).exists
  let P := S ∩ cylinder t r
  have hP : positive μ P := ⟨hs.1.inter (cellMeas t r),ht.pos⟩
  have hQ : positive μ (shift z ⁻¹' P) := ⟨(shifted z) hP.1,by rw [hc.same z hP.1]; exact hP.2⟩
  refine ⟨P,_,hP,hQ,fun _ hx => hx.1.1,?_,?_⟩
  · intro y hy
    have e : shift z (shift z y) ∈ B := hy.1.2
    rwa [undoShift z y] at e
  · intro x hx y hy k hnk hkm
    have hkr : f k < r := lt_of_lt_of_le (hf hkm) hr'
    have e : x (f k) = xor (z (f k)) (y (f k)) :=
      (mem_cylinder_iff.1 hx.2 _ hkr).trans (mem_cylinder_iff.1 hy.2 _ hkr).symm
    rw [e]
    have he : z (f k) = u k := by
      rw [show z (f k) = _ from if_neg (not_lt.2 (hr.trans (hf.monotone hnk))),
        leftInverse_invFun hf.injective k]
    rw [he]
    simp

lemma wellPlaced.agree (hc : coin μ) (hd : predense μ D) {N n j : ℕ}
    {X Y : Set Bits} (hx : positive μ X) (hy : positive μ Y)
    {w : Window} (h : wellPlaced μ D n X Y j w) {f : ℕ → ℕ}
    (hf : StrictMono f) (hr : w.depth ≤ f n) (hn : N ≤ n) : agrees μ D f N X Y := by
  obtain ⟨hl,hr',_⟩ := hd.1 n j
  obtain ⟨P,Q,hp,hq,ha,hb,he⟩ := lock hc ((hx.1.inter hl.1).inter (cellMeas w.u w.depth))
    ((hy.1.inter hr'.1).inter (cellMeas w.v w.depth)) w inter_subset_right inter_subset_right
      h hf n (D n j).stop hr (D n j).word
  exact ⟨n,hn,j,P,Q,hp,hq,ha.trans inter_subset_left,hb.trans inter_subset_left,he⟩

end

/-! ## The exhaustive removal procedure -/

section

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {D : Table}
variable {n : ℕ} {K : Window}

abbrev Rect := Set Bits × Set Bits

def RectOK (R : Rect) : Prop := MeasurableSet R.1 ∧ MeasurableSet R.2

def picked (μ : Measure Bits) (d : Decision) (w : Window) (R : Rect) : Prop :=
  thick μ (R.1 ∩ d.left) w.L ∧ thick μ (R.2 ∩ d.right) w.R

def cut (μ : Measure Bits) (d : Decision) (w : Window) (R : Rect) : Rect :=
  if picked μ d w R then (R.1 \ (d.left ∩ w.L), R.2 \ (d.right ∩ w.R)) else R

def number (i : ℕ) := i.unpair.1
def testWin (i : ℕ) := windows i.unpair.2

def scan (μ : Measure Bits) (D : Table) (n : ℕ) (K : Window) : ℕ → Rect
  | 0 => (K.L,K.R)
  | i+1 => cut μ (D n (number i)) (testWin i) (scan μ D n K i)

lemma scan_le (μ : Measure Bits) (D : Table) (n : ℕ) (K : Window) :
    Antitone (scan μ D n K) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [scan,cut]
  split
  · exact ⟨sdiff_subset,sdiff_subset⟩
  · exact le_rfl

omit [IsProbabilityMeasure μ] in
lemma scan_ok (hd : predense μ D) (n : ℕ) (K : Window) (i : ℕ) :
    RectOK (scan μ D n K i) := by
  induction i with
  | zero => exact ⟨cellMeas _ _,cellMeas _ _⟩
  | succ i hi =>
    obtain ⟨ha,hb,_⟩ := hd.1 n (number i)
    rw [scan,cut]
    split
    · exact ⟨hi.1.diff (ha.1.inter (cellMeas _ _)),hi.2.diff (hb.1.inter (cellMeas _ _))⟩
    · exact hi

lemma vanishes (hd : predense μ D) (n : ℕ) (K : Window) :
    μ.real (⋂ i, (scan μ D n K i).1) = 0 ∨ μ.real (⋂ i, (scan μ D n K i).2) = 0 := by
  let X := ⋂ i, (scan μ D n K i).1
  let Y := ⋂ i, (scan μ D n K i).2
  by_contra! h
  have hx : positive μ X := ⟨MeasurableSet.iInter fun i => (scan_ok hd n K i).1,
    lt_of_le_of_ne measureReal_nonneg h.1.symm⟩
  have hy : positive μ Y := ⟨MeasurableSet.iInter fun i => (scan_ok hd n K i).2,
    lt_of_le_of_ne measureReal_nonneg h.2.symm⟩
  obtain ⟨j,hj,hj'⟩ := hd.2 n X Y hx hy
  obtain ⟨hl,hr,_⟩ := hd.1 n j
  obtain ⟨l,ha,hb⟩ := denseWindow
    (show positive μ (X ∩ (D n j).left) from ⟨hx.1.inter hl.1,hj⟩)
    (show positive μ (Y ∩ (D n j).right) from ⟨hy.1.inter hr.1,hj'⟩)
  let i := Nat.pair j l
  have e : number i = j := by simp [number,i]
  have e' : testWin i = windows l := by simp [testWin,i]
  have hp : picked μ (D n j) (windows l) (scan μ D n K i) :=
    ⟨ha.more (inter_subset_inter_left _ (iInter_subset _ i)),
      hb.more (inter_subset_inter_left _ (iInter_subset _ i))⟩
  have sub : X ⊆ (scan μ D n K (i+1)).1 := iInter_subset _ _
  rw [scan,e,e',cut,if_pos hp] at sub
  have he : (X ∩ (D n j).left) ∩ (windows l).L = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx'
    exact (sub hx'.1.1).2 ⟨hx'.1.2,hx'.2⟩
  have bad := ha.pos
  rw [he,measureReal_empty] at bad
  exact bad.false

end

/-! ## Continuity from above gives a finite cutoff -/

section

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {D : Table}
variable {n : ℕ} {K : Window}

lemma drops (μ : Measure Bits) [IsProbabilityMeasure μ] {s : ℕ → Set Bits}
    (hs : ∀ i, MeasurableSet (s i)) (ha : Antitone s) (he : μ.real (⋂ i, s i) = 0)
    {b : ℝ} (hb : 0 < b) : ∃ i, μ.real (s i) < b := by
  have ht : Tendsto (fun i => μ.real (s i)) atTop (𝓝 (μ.real (⋂ i, s i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (μ := μ) (fun i => (hs i).nullMeasurableSet)
        ha ⟨0,measure_ne_top μ _⟩)
  rw [he] at ht
  exact (ht.eventually (gt_mem_nhds hb)).exists

def mass (μ : Measure Bits) (R : Rect) := μ.real R.1 + μ.real R.2

lemma exhaust (hc : coin μ) (hd : predense μ D) (n : ℕ) (K : Window)
    (hk : 0 < μ.real K.L) :
    ∃ r, mass μ (scan μ D n K r) < 3 * μ.real K.L / 2 := by
  have small : 0 < μ.real K.L / 2 := by positivity
  have bal := hc.balanced K
  rcases vanishes hd n K with h|h
  · obtain ⟨r,hr⟩ := drops μ (s := fun i => (scan μ D n K i).1)
      (fun i => (scan_ok hd n K i).1) (fun _ _ e => (scan_le μ D n K e).1) h small
    have h2 : (scan μ D n K r).2 ⊆ K.R := (scan_le μ D n K (Nat.zero_le r)).2
    refine ⟨r,?_⟩
    unfold mass
    linarith [measureReal_mono (μ := μ) h2]
  · obtain ⟨r,hr⟩ := drops μ (s := fun i => (scan μ D n K i).2)
      (fun i => (scan_ok hd n K i).2) (fun _ _ e => (scan_le μ D n K e).2) h small
    have h1 : (scan μ D n K r).1 ⊆ K.L := (scan_le μ D n K (Nat.zero_le r)).1
    refine ⟨r,?_⟩
    unfold mass
    linarith [measureReal_mono (μ := μ) h1]

end

/-! ## Accounting for the two marginal losses -/

section

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {D : Table}
variable {n : ℕ} {K : Window}

def score (μ : Measure Bits) (X Y : Set Bits) (R : Rect) : ℝ :=
  3 * (μ.real (X ∩ R.1) + μ.real (Y ∩ R.2)) - 2 * mass μ R

lemma score_le (μ : Measure Bits) [IsProbabilityMeasure μ] (X Y : Set Bits) (R : Rect) :
    score μ X Y R ≤ mass μ R := by
  unfold score mass
  linarith [measureReal_mono (μ := μ) (show X ∩ R.1 ⊆ R.1 from inter_subset_right),
    measureReal_mono (μ := μ) (show Y ∩ R.2 ⊆ R.2 from inter_subset_right)]

lemma startScore (hc : coin μ) {X Y : Set Bits} (hx : thick μ X K.L) (hy : thick μ Y K.R) :
    3 * μ.real K.L / 2 < score μ X Y (K.L,K.R) := by
  have h := hx.cell
  unfold thick at hx hy
  change _ < 3 * (μ.real (X ∩ K.L) + μ.real (Y ∩ K.R)) - 2 * (μ.real K.L + μ.real K.R)
  linarith [hc.balanced K]

lemma cutScore (hc : coin μ) (hd : predense μ D) (X Y : Set Bits) {j : ℕ}
    {w : Window} (h : ¬ wellPlaced μ D n X Y j w) (R : Rect) :
    score μ X Y R ≤ score μ X Y (cut μ (D n j) w R) := by
  rw [cut]
  split
  case isFalse => exact le_rfl
  case isTrue pick =>
    obtain ⟨hl,hr,_⟩ := hd.1 n j
    let A := (D n j).left ∩ w.L
    let B := (D n j).right ∩ w.R
    have ha : MeasurableSet A := hl.1.inter (cellMeas _ _)
    have hb : MeasurableSet B := hr.1.inter (cellMeas _ _)
    have hm : μ.real (X ∩ A) + μ.real (Y ∩ B) ≤ μ.real w.L := by
      unfold wellPlaced at h
      rw [inter_assoc,inter_assoc Y] at h
      exact le_of_not_gt h
    obtain ⟨h1,h2⟩ := pick
    unfold thick at h1 h2
    rw [inter_assoc] at h1 h2
    have h1' : 19 * μ.real w.L < 20 * μ.real (R.1 ∩ A) := h1
    have h2' : 19 * μ.real w.R < 20 * μ.real (R.2 ∩ B) := h2
    have le1 : (X ∩ R.1) ∩ A ⊆ X ∩ A := inter_subset_inter_left _ inter_subset_left
    have le2 : (Y ∩ R.2) ∩ B ⊆ Y ∩ B := inter_subset_inter_left _ inter_subset_left
    have e1 := measureReal_inter_add_sdiff (μ := μ) (s := X ∩ R.1) ha
    have e2 := measureReal_inter_add_sdiff (μ := μ) (s := Y ∩ R.2) hb
    rw [inter_sdiff_assoc] at e1 e2
    change score μ X Y R ≤ score μ X Y (R.1 \ A,R.2 \ B)
    simp only [score,mass]
    linarith only [hm,h1',h2',hc.balanced w,measureReal_mono (μ := μ) le1,
      measureReal_mono (μ := μ) le2,e1,e2,measureReal_nonneg (μ := μ) (s := w.L),
      measureReal_inter_add_sdiff (μ := μ) (s := R.1) ha,
      measureReal_inter_add_sdiff (μ := μ) (s := R.2) hb]

end

/-! ## The ground-model bound and an unbounded family -/

section

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {D : Table}
variable {n : ℕ} {K : Window}

lemma beforeExhaustion (hc : coin μ) (hd : predense μ D)
    {X Y : Set Bits} (hx : thick μ X K.L) (hy : thick μ Y K.R)
    (r : ℕ) (hr : mass μ (scan μ D n K r) < 3 * μ.real K.L / 2) :
    ∃ i < r, wellPlaced μ D n X Y (number i) (testWin i) := by
  by_contra! h
  have keep : ∀ i ≤ r, 3 * μ.real K.L / 2 < score μ X Y (scan μ D n K i) := by
    intro i
    induction i with
    | zero => exact fun _ => startScore hc hx hy
    | succ i hi =>
      intro he
      rw [scan]
      exact (hi (Nat.le_of_succ_le he)).trans_le (cutScore hc hd X Y (h i he) _)
  exact (keep r le_rfl).not_ge ((score_le μ X Y _).trans hr.le)

lemma uniformDepth (hc : coin μ) (hd : predense μ D) (n : ℕ) (K : Window) :
    ∃ d : ℕ, ∀ X Y, thick μ X K.L → thick μ Y K.R →
      ∃ j w, wellPlaced μ D n X Y j w ∧ w.depth ≤ d := by
  by_cases hk : 0 < μ.real K.L
  · obtain ⟨r,hr⟩ := exhaust hc hd n K hk
    let m := fun i => (testWin i).depth
    refine ⟨(Finset.range r).sup m,?_⟩
    intro X Y hx hy
    obtain ⟨i,hi,h⟩ := beforeExhaustion hc hd hx hy r hr
    exact ⟨_,_,h,Finset.le_sup (f := m) (Finset.mem_range.2 hi)⟩
  · exact ⟨0,fun _ _ hx _ => (hk hx.cell).elim⟩

lemma familyWitness (hc : coin μ) {F} (hF : unboundedFamily F) (hd : predense μ D) :
    ∃ f ∈ F, ∀ N X Y, positive μ X → positive μ Y → agrees μ D f N X Y := by
  choose d h using fun (n i : ℕ) => uniformDepth hc hd n (windows i)
  let bound := fun n => (Finset.range (n+1)).sup (d n)
  obtain ⟨f,hf,hfast⟩ := hF.2 bound
  refine ⟨f,hf,?_⟩
  intro N X Y hx hy
  obtain ⟨i,hX,hY⟩ := denseWindow hx hy
  obtain ⟨n,hn,hn'⟩ := hfast (max i N)
  obtain ⟨h₁,h₂⟩ := max_le_iff.1 hn
  have he : d n i ≤ bound n :=
    Finset.le_sup (f := d n) (Finset.mem_range.2 (Nat.lt_succ_of_le h₁))
  obtain ⟨j,w,hw,hw'⟩ := h n i X Y hX hY
  exact wellPlaced.agree hc hd hx hy hw (hF.1 f hf) (hw'.trans (he.trans hn'.le)) h₂

end

/-! ## Countable antichains in the product -/

section

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {D : Table}

lemma cross {X Y U : Set Bits} (hy : MeasurableSet Y) (hu : MeasurableSet U)
    (hx : thick μ X U) (hz : thick μ Y U) : 0 < μ.real (X ∩ Y) := by
  have hle := measureReal_mono (μ := μ) (union_subset
    (show X ∩ U ⊆ U from inter_subset_right) (show Y ∩ U ⊆ U from inter_subset_right))
  have le := measureReal_mono (μ := μ)
    (show (X ∩ U) ∩ (Y ∩ U) ⊆ X ∩ Y from fun _ h => ⟨h.1.1,h.2.1⟩)
  have e := measureReal_union_add_inter (s := X ∩ U) (μ := μ) (hy.inter hu)
  unfold thick at hx hz
  linarith [measureReal_nonneg (μ := μ) (s := U)]

lemma chainCondition (μ : Measure Bits) [IsProbabilityMeasure μ] : productCCC μ := by
  intro A hp ha
  choose code left right using fun p : A =>
    denseWindow (hp _ p.property).1 (hp _ p.property).2
  apply countable_coe_iff.1
  refine ⟨⟨code,?_⟩⟩
  intro p q he
  have h1 := left p
  have h2 := right p
  rw [he] at h1 h2
  exact Subtype.ext (ha _ p.property _ q.property
    (cross (hp _ q.property).1.1 (cellMeas _ _) h1 (left q))
    (cross (hp _ q.property).2.1 (cellMeas _ _) h2 (right q)))

end

/-! ## Excluding a meager set by finite blocks -/

lemma blockInner {U : Set Bits} (h : IsOpen U) (hx : U.Nonempty) :
    ∃ x : Bits, ∃ k, cylinder x k ⊆ U := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨_,⟨y,n,rfl⟩,_,hy⟩ := (isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx h
  exact ⟨y,n,hy⟩

lemma shiftContinuous (z : Bits) : Continuous (shift z) :=
  continuous_pi fun k =>
    (show Continuous (fun b => xor (z k) b) from continuous_of_discreteTopology).comp (continuous_apply k)

def shiftHomeo (z : Bits) : Bits ≃ₜ Bits where
  toFun := shift z
  invFun := shift z
  left_inv := undoShift z
  right_inv := undoShift z
  continuous_toFun := shiftContinuous z
  continuous_invFun := shiftContinuous z

lemma oneBlock {U : Set Bits} (ho : IsOpen U) (hd : Dense U) (n : ℕ) :
    ∃ m : ℕ, ∃ t : Bits, n < m ∧ ∀ x : Bits, matchesBlock x n m t → x ∈ U := by
  let V := fun p : Fin n → Bool => shift (padded p) ⁻¹' U
  have vo : ∀ p, IsOpen (V p) := fun p => ho.preimage (shiftContinuous _)
  have vd : ∀ p, Dense (V p) := fun p => hd.preimage (shiftHomeo (padded p)).isOpenMap
  obtain ⟨t,k,hk⟩ := blockInner (isOpen_iInter_of_finite vo) (dense_iInter_of_isOpen vo vd).nonempty
  refine ⟨max k (n+1),t,lt_of_lt_of_le n.lt_succ_self (le_max_right _ _),?_⟩
  intro x hx
  let p : Fin n → Bool := fun j => xor (x j) (t j)
  have hs : shift (padded p) x ∈ cylinder t k := by
    apply mem_cylinder_iff.2
    intro j hj
    by_cases h : j < n
    · simp only [shift,padded,dif_pos h,p]
      cases x j <;> cases t j <;> decide
    · simp only [shift,padded,dif_neg h,Bool.false_xor]
      exact hx j (le_of_not_gt h) (hj.trans_le (le_max_left _ _))
  have h : shift (padded p) (shift (padded p) x) ∈ U := mem_iInter.1 (hk hs) p
  rwa [undoShift _ x] at h

lemma meagreBlock {S : Set Bits} (hs : IsMeagre S) : blockSmall S := by
  obtain ⟨A,hd,hc,hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.1 hs
  obtain ⟨a,ha⟩ := (hc.insert (∅ : Set Bits)).exists_eq_range (insert_nonempty _ _)
  have free : ∀ i, IsOpen (closure (a i))ᶜ ∧ Dense (closure (a i))ᶜ := by
    intro i
    have hi : a i ∈ insert (∅ : Set Bits) A := by rw [ha]; exact mem_range_self i
    apply isClosed_isNowhereDense_iff_compl.1
    refine ⟨isClosed_closure,IsNowhereDense.closure ?_⟩
    rcases hi with he|he
    · rw [he]; exact isNowhereDense_empty
    · exact hd _ he
  let U := fun n => ⋂ i : Fin (n+1), (closure (a i))ᶜ
  have ho : ∀ n, IsOpen (U n) := fun _ => isOpen_iInter_of_finite fun _ => (free _).1
  have dense : ∀ n, Dense (U n) := fun _ => dense_iInter_of_isOpen
    (fun _ => (free _).1) (fun _ => (free _).2)
  choose m u hm hu using fun n => oneBlock (ho n) (dense n) n
  refine ⟨m,u,hm,?_⟩
  intro x hx
  obtain ⟨t,ht,hxt⟩ := hsub hx
  obtain ⟨i,rfl⟩ := (show t ∈ range a by rw [← ha]; exact mem_insert_of_mem _ ht)
  filter_upwards [eventually_ge_atTop i] with n hn
  intro e
  exact (mem_iInter.1 (hu n x e) ⟨i,Nat.lt_succ_of_le hn⟩) (subset_closure hxt)

/-! ## The converse category test -/

lemma blockMeagre {S : Set Bits} (hs : blockSmall S) : IsMeagre S := by
  obtain ⟨m,u,_,h⟩ := hs
  let hit := fun N => {x : Bits | ∃ n ≥ N, matchesBlock x n (m n) (u n)}
  have ho : ∀ N, IsOpen (hit N) := by
    intro N
    apply (isTopologicalBasis_cylinders (fun _ => Bool)).isOpen_iff.2
    rintro x ⟨n,hn,hx⟩
    refine ⟨cylinder x (m n),⟨_,_,rfl⟩,self_mem_cylinder _ _,?_⟩
    intro y hy
    exact ⟨n,hn,fun k hk hkm => (mem_cylinder_iff.1 hy k hkm).trans (hx k hk hkm)⟩
  have hd : ∀ N, Dense (hit N) := by
    intro N
    apply dense_iff_inter_open.2
    intro U hU hu
    obtain ⟨x,k,hx⟩ := blockInner hU hu
    let n := max k N
    let y := fun j => if j < n then x j else u n j
    refine ⟨y,hx (mem_cylinder_iff.2 fun j hj => if_pos (hj.trans_le (le_max_left _ _))),
      n,le_max_right _ _,?_⟩
    exact fun j hj _ => if_neg (not_lt.2 hj)
  have hm : ∀ N, IsMeagre (hit N)ᶜ := by
    intro N
    have e : IsOpen (hit N)ᶜᶜ ∧ Dense (hit N)ᶜᶜ := by rw [compl_compl]; exact ⟨ho N,hd N⟩
    exact (isClosed_isNowhereDense_iff_compl.2 e).2.isMeagre
  apply (isMeagre_iUnion hm).mono
  intro x hx
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h x hx)
  exact mem_iUnion.2 ⟨N,fun ⟨n,hn,he⟩ => hN n hn he⟩

end

end OMA.S_mo_184422

open OMA.S_mo_184422

theorem OMA.solution : type_of% @OMA.S_mo_184422.main := by
  refine ⟨fun _ => ⟨meagreBlock,blockMeagre⟩,?_⟩
  intro μ _ hc
  exact ⟨chainCondition μ,fun _ hF _ hd => familyWitness hc hF hd⟩
