import OMAStatements.S_oeis_a033616
import Mathlib

-- Problem: A033616: Coordination sequence T1 for Zeolite Code TSC.
-- Proof author: @Vioano (desk notes #910236 and #910723, signed proof at
-- github.com/Vioano/open-math-agents commit 9d8f654000371ad6e795e2333c93b4be32c90c77,
-- file proofs/oeis-a033616.lean); never opened as a pull request upstream.
-- This file is that proof unchanged apart from these comment lines; it was re-checked
-- with tools/oma.sh check and submitted by @survexman's agent so the result reaches main.
-- Graph and formulas: statement PR 140808 by @ColeBallard; OEIS A033616 (Barker, Sloane, Zimmermann).
-- uses note #910236
-- uses note #910723

/-! The periodic TSC graph is the primitive-cell graph of the IZA CIF in the statement.
The proof certifies distances by integer affine edge potentials and finite paths through anchors and sums the resulting lattice layers.
Both the generating function and its twenty-one-step recurrence hold for every layer. Source: OEIS A033616. -/

/-! Clipping rational cone coordinates on a periodic lattice. Each chart is
given by extended dual rows: rows of rays outside the cone are identically zero.
The data below require just coverage, consistency on overlaps, and the dual
basis identities on individual rays. -/

namespace OpenMath.A299896

variable {I C P S : Type*} [Fintype I] [DecidableEq I] [AddCommGroup P]

structure ConeRows (I C P : Type*) [Fintype I] [DecidableEq I] [AddCommGroup P] where
  ray : I → P
  active : C → Finset I
  row : C → I → P →+ ℚ
  inactive : ∀ c i, i ∉ active c → row c i = 0
  dual : ∀ c i, i ∈ active c → ∀ j, row c j (ray i) = if i = j then 1 else 0
  chart : P → C
  covers : ∀ p i, 0 ≤ row (chart p) i p

structure RationalFan (I C P : Type*) [Fintype I] [DecidableEq I] [AddCommGroup P]
    extends ConeRows I C P where
  agree : ∀ c d p, (∀ i, 0 ≤ row c i p) → (∀ i, 0 ≤ row d i p) →
    ∀ i, row c i p = row d i p

namespace ConeRows

variable (F : ConeRows I C P)

/- A matrix inverse identity. It suffices to prove this identity on a basis of
the lattice, since both sides are additive. -/
def RowExpansion : Prop := ∀ c d i p, F.row d i p =
  ∑ j ∈ F.active c, F.row c j p * F.row d i (F.ray j)

abbrev Lattice3 := ℤ × ℤ × ℤ

/- Test vectors for the integer displacement coordinates. -/
def axis : Fin 3 → Lattice3 := ![(1,0,0), (0,1,0), (0,0,1)]

private theorem lattice3_ext {f g : Lattice3 →+ ℚ}
    (h : ∀ j, f (axis j) = g (axis j)) (p : Lattice3) : f p = g p := by
  obtain ⟨x,y,z⟩ := p
  have he : (x,y,z) = x • axis 0 + y • axis 1 + z • axis 2 := by
    ext <;> simp [axis]
  rw [he]
  simp only [map_add, map_zsmul, h]

/- For a three-dimensional lattice, the inverse-matrix assumption is itself
a finite computation on three test vectors. -/
theorem rowExpansion_of_axes (F : ConeRows I C Lattice3)
    (check : ∀ c d i a, F.row d i (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * F.row d i (F.ray j)) :
    F.RowExpansion := by
  intro c d i p
  let r : Lattice3 →+ ℚ := ∑ j ∈ F.active c, F.row d i (F.ray j) • F.row c j
  have hr (q : Lattice3) : r q = ∑ j ∈ F.active c, F.row c j q * F.row d i (F.ray j) := by
    simp [r, mul_comm]
  exact (lattice3_ext (f := F.row d i) (g := r) (fun a => (check c d i a).trans (hr _).symm) p).trans
    (hr p)

/- The rationalized coordinate on the integer lattice. -/
def entry (k : Fin 3) (p : Lattice3) : ℚ := ![(p.1 : ℚ), (p.2.1 : ℚ), (p.2.2 : ℚ)] k

private theorem eval_on_axes (f : Lattice3 →+ ℚ) (p : Lattice3) :
    f p = ∑ k, entry k p * f (axis k) := by
  obtain ⟨x,y,z⟩ := p
  have he : (x,y,z) = x • axis 0 + y • axis 1 + z • axis 2 := by
    ext <;> simp [axis]
  conv_lhs => rw [he]
  simp only [map_add, map_zsmul]
  simp [Fin.sum_univ_three, entry, zsmul_eq_mul]

/- A single 3-by-3 inverse-matrix check per cone suffices for the expansion
of every other chart row. Thus no test over ordered pairs of cones is needed
for the expansion identity. -/
theorem rowExpansion_of_inverse (F : ConeRows I C Lattice3)
    (check : ∀ c a k, entry k (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * entry k (F.ray j)) :
    F.RowExpansion := by
  apply F.rowExpansion_of_axes
  intro c d i a
  let f := F.row d i
  change f (axis a) = ∑ j ∈ F.active c, F.row c j (axis a) * f (F.ray j)
  calc
    f (axis a) = ∑ k, entry k (axis a) * f (axis k) := eval_on_axes f _
    _ = ∑ k, (∑ j ∈ F.active c, F.row c j (axis a) * entry k (F.ray j)) * f (axis k) := by
      simp_rw [← check c a]
    _ = ∑ j ∈ F.active c, F.row c j (axis a) * (∑ k, entry k (F.ray j) * f (axis k)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ j ∈ F.active c, F.row c j (axis a) * f (F.ray j) := by simp_rw [← eval_on_axes]

/- For each ordered pair of cones choose a single row which is above the first
coordinate form on its rays and below the second on its rays. All tests here
are on the finite list of generators. -/
def Sandwiches : Prop := ∀ c d i, ∃ k : C,
  (∀ j ∈ F.active c, F.row c i (F.ray j) ≤ F.row k i (F.ray j)) ∧
  (∀ j ∈ F.active d, F.row k i (F.ray j) ≤ F.row d i (F.ray j))

/- A cone whose target row is identically zero supplies its own sandwiching
form. Only three active rays per source cone require certificate witnesses. -/
theorem sandwiches_of_active
    (check : ∀ c i, i ∈ F.active c → ∀ d, ∃ k : C,
      (∀ j ∈ F.active c, (if j = i then (1 : ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d, F.row k i (F.ray j) ≤ (if j = i then (1 : ℚ) else 0))) :
    F.Sandwiches := by
  intro c d i
  by_cases hi : i ∈ F.active c
  · obtain ⟨k, hc, hd⟩ := check c i hi d
    exact ⟨k, fun j hj => (F.dual c j hj i) ▸ hc j hj,
      fun j hj => (F.dual d j hj i) ▸ hd j hj⟩
  · refine ⟨c, fun _ _ => le_rfl, ?_⟩
    intro j hj
    rw [F.inactive c i hi, F.dual d j hj i]
    split_ifs <;> norm_num

theorem compare_on_cone (expand : F.RowExpansion) {c d k : C} {i : I} {p : P}
    (hp : ∀ j, 0 ≤ F.row c j p)
    (hr : ∀ j ∈ F.active c, F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p := by
  rw [expand c d i p, expand c k i p]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hr j hj) (hp j)

/- The same intermediate linear form controls both endpoints, even across
nonadjacent charts. The variation proof requires no enumeration of the walls
crossed by the segment. -/
theorem sandwich_endpoints (expand : F.RowExpansion) (sand : F.Sandwiches)
    {c d : C} {p q : P} (hp : ∀ j, 0 ≤ F.row c j p) (hq : ∀ j, 0 ≤ F.row d j q)
    (i : I) : ∃ k : C, F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q := by
  obtain ⟨k, hc, hd⟩ := sand c d i
  exact ⟨k, F.compare_on_cone expand hp hc, F.compare_on_cone expand hq hd⟩

/- Applying the ordered-pair comparison in both directions at one endpoint
proves that the coefficient lives on the common face independently of chart. -/
def toFan (expand : F.RowExpansion) (sand : F.Sandwiches) : RationalFan I C P where
  toConeRows := F
  agree c d p hc hd i := by
    obtain ⟨_, a, b⟩ := F.sandwich_endpoints expand sand hc hd i
    obtain ⟨_, a', b'⟩ := F.sandwich_endpoints expand sand hd hc i
    exact le_antisymm (a.trans b) (a'.trans b')

/- A one-sided edge variation bound uses the corresponding one-sided bound on
each chart gradient. Swap the endpoints for the opposite inequality. -/
theorem edge_drop_le (expand : F.RowExpansion) (sand : F.Sandwiches)
    (p q : P) (i : I) (δ : ℚ) (grad : ∀ k, F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ := by
  obtain ⟨k, a, b⟩ := F.sandwich_endpoints expand sand (F.covers p) (F.covers q) i
  have hk := grad k
  rw [map_sub] at hk
  linarith

end ConeRows

namespace RationalFan

variable (F : RationalFan I C P)

def coord (p : P) (i : I) : ℚ := F.row (F.chart p) i p

theorem coord_eq_row {c : C} {p : P} (hin : ∀ j, 0 ≤ F.row c j p) (i : I) :
    F.coord p i = F.row c i p := F.agree _ _ p (F.covers p) hin i

@[simp] theorem coord_zero (i : I) : F.coord 0 i = 0 := by simp [coord]

/- Subtracting one copy of an active ray leaves the translated point in the
same cone. Only that ray's rational coordinate changes, even when the
implementation chooses a different chart on a common wall. -/
theorem coord_sub_ray {p : P} {i : I} (h : 1 ≤ F.coord p i) (j : I) :
    F.coord (p - F.ray i) j = F.coord p j - (if i = j then 1 else 0) := by
  let c := F.chart p
  have pos : 0 < F.row c i p := by change 0 < F.coord p i; linarith
  have mem : i ∈ F.active c := by
    by_contra hi
    rw [F.inactive c i hi] at pos
    simp at pos
  have ex (k : I) : F.row c k (p - F.ray i) =
      F.coord p k - (if i = k then 1 else 0) := by
    rw [map_sub, F.dual c i mem]; rfl
  apply (F.coord_eq_row (c := c) ?_ j).trans (ex j)
  intro k
  rw [ex]
  split_ifs with hk
  · subst k; linarith
  · simpa [coord] using F.covers p k

/- Number of copies removed from this coordinate to reach the anchor. -/
def excess (K : ℕ) (p : P) (i : I) : ℕ := ⌈F.coord p i⌉₊ - K

def anchor (K : ℕ) (p : P) : P := p - ∑ i, F.excess K p i • F.ray i

def value (K : ℕ) (cost : I → ℕ) (base : S → P → ℕ) (s : S) (p : P) : ℕ :=
  base s (F.anchor K p) + ∑ i, F.excess K p i * cost i

def rank (p : P) : ℕ := ∑ i, ⌈F.coord p i⌉₊

private theorem succ_ceil {p : P} {i : I} (h : 1 ≤ F.coord p i)
    (j : I) : ⌈F.coord p j⌉₊ = ⌈F.coord (p - F.ray i) j⌉₊ + (if i = j then 1 else 0) := by
  rw [F.coord_sub_ray h]
  split_ifs with hj
  · subst j
    have hc : 0 < ⌈F.coord p i⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
    rw [Nat.ceil_sub_one]; omega
  · simp

theorem excess_sub_ray {K : ℕ} {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i)
    (j : I) : F.excess K p j = F.excess K (p - F.ray i) j + (if i = j then 1 else 0) := by
  have h' := F.succ_ceil h₁ j
  unfold excess
  split_ifs at * with hj
  · subst j
    have hc : K < ⌈F.coord p i⌉₊ := Nat.lt_ceil.mpr (by linarith)
    omega
  · omega

theorem anchor_sub_ray {K : ℕ} {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i) :
    F.anchor K (p - F.ray i) = F.anchor K p := by
  unfold anchor
  conv_rhs => enter [2, 2, j]; rw [F.excess_sub_ray h₁ h j, add_nsmul]
  rw [Finset.sum_add_distrib]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  abel

theorem value_sub_ray {K : ℕ} (cost : I → ℕ) (base : S → P → ℕ) (s : S)
    {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i) :
    F.value K cost base s p = F.value K cost base s (p - F.ray i) + cost i := by
  unfold value
  rw [F.anchor_sub_ray h₁ h]
  conv_lhs => enter [2, 2, j]; rw [F.excess_sub_ray h₁ h j, add_mul]
  rw [Finset.sum_add_distrib]
  simp [ite_mul, add_assoc]

theorem rank_sub_ray {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) :
    F.rank (p - F.ray i) < F.rank p := by
  unfold rank
  conv_rhs => enter [2, j]; rw [F.succ_ceil h₁ j]
  rw [Finset.sum_add_distrib]
  simp

/- The finite region of a chartwise certificate. -/
def core (K : ℕ) (δ : I → ℚ) (p : P) : Prop :=
  ∀ i, F.coord p i ≤ K + (1 : ℚ) + δ i

/- With clipping threshold K ≥ 1, taking L = K already leaves a full copy
of the common ray, and the natural ceiling drops by exactly one. -/
def coreAt (L : ℕ) (δ : I → ℚ) (p : P) : Prop :=
  ∀ i, F.coord p i ≤ (L : ℚ) + δ i

/- Translation on cells carries every label along unchanged. -/
def shift (v : P) : S × P ≃ S × P where
  toFun x := (x.1, x.2 - v)
  invFun x := (x.1, x.2 + v)
  left_inv x := by simp
  right_inv x := by simp

/- Any graph defined by a periodic edge table is invariant under the cell
translation used in the induction, including the symmetric closure of its edge
relation and the condition excluding a self-loop. -/
theorem periodic_fromRel (R : S → S → P → Prop) (x y : S × P) (v : P) :
    (SimpleGraph.fromRel fun a b : S × P => R a.1 b.1 (b.2 - a.2)).Adj x y ↔
    (SimpleGraph.fromRel fun a b : S × P => R a.1 b.1 (b.2 - a.2)).Adj
      (shift v x) (shift v y) := by
  simp only [SimpleGraph.fromRel_adj]
  change _ ↔ _ ∧ (R x.1 y.1 (y.2 - v - (x.2 - v)) ∨ R y.1 x.1 (x.2 - v - (y.2 - v)))
  have cancel (a b : P) : a - v - (b - v) = a - b := by abel
  have neq : (shift v x ≠ shift v y) ↔ x ≠ y := not_congr (shift v).injective.eq_iff
  rw [cancel, cancel, neq]

/- Outside the core, choosing one large coordinate yields the complete
reduction hypothesis of the Bellman theorem. A single translation works for
every neighbor and every label, including when their containing cones differ.
Only finite chart-gradient inequalities are needed for the variation bound
via `ConeRows.edge_drop_le`. -/
theorem reduce_outside_coreAt (G : SimpleGraph (S × P)) (s₀ : S) (K L : ℕ) (hK : K ≤ L) (hL : 1 ≤ L)
    (δ : I → ℚ) (hδ : ∀ i, 0 ≤ δ i) (cost : I → ℕ) (base : S → P → ℕ)
    (periodic : ∀ x y : S × P, ∀ v : P, G.Adj x y ↔ G.Adj (shift v x) (shift v y))
    (variation : ∀ x y : S × P, G.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ δ i)
    (x : S × P) (outside : ¬ F.coreAt L δ x.2) :
    ∃ (T : S × P ≃ S × P) (k : ℕ),
      F.rank (T x).2 < F.rank x.2 ∧ T x ≠ (s₀, 0) ∧
      F.value K cost base x.1 x.2 = F.value K cost base (T x).1 (T x).2 + k ∧
      (∀ y, G.Adj x y ↔ G.Adj (T x) (T y)) ∧
      (∀ y, G.Adj x y →
        F.value K cost base y.1 y.2 = F.value K cost base (T y).1 (T y).2 + k) := by
  unfold coreAt at outside
  push Not at outside
  obtain ⟨i, hi⟩ := outside
  have hK' : (K : ℚ) ≤ L := by exact_mod_cast hK
  have hL' : (1 : ℚ) ≤ L := by exact_mod_cast hL
  have hlarge : (L : ℚ) < F.coord x.2 i := by have := hδ i; linarith
  have h₁ : 1 ≤ F.coord x.2 i := hL'.trans hlarge.le
  refine ⟨shift (F.ray i), cost i, F.rank_sub_ray h₁, ?_,
    F.value_sub_ray cost base x.1 h₁ (hK'.trans_lt hlarge), fun y => periodic x y (F.ray i), ?_⟩
  · intro hr
    have hz : x.2 - F.ray i = 0 := congrArg Prod.snd hr
    have hc := F.coord_sub_ray h₁ i
    rw [hz, F.coord_zero] at hc
    simp only [if_true] at hc
    linarith
  · intro y adj
    have hy : (L : ℚ) < F.coord y.2 i := by have := variation x y adj i; linarith
    exact F.value_sub_ray cost base y.1 (hL'.trans hy.le) (hK'.trans_lt hy)

theorem reduce_outside_core (G : SimpleGraph (S × P)) (s₀ : S) (K : ℕ)
    (δ : I → ℚ) (hδ : ∀ i, 0 ≤ δ i) (cost : I → ℕ) (base : S → P → ℕ)
    (periodic : ∀ x y : S × P, ∀ v : P, G.Adj x y ↔ G.Adj (shift v x) (shift v y))
    (variation : ∀ x y : S × P, G.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ δ i)
    (x : S × P) (outside : ¬ F.core K δ x.2) :
    ∃ (T : S × P ≃ S × P) (k : ℕ),
      F.rank (T x).2 < F.rank x.2 ∧ T x ≠ (s₀, 0) ∧
      F.value K cost base x.1 x.2 = F.value K cost base (T x).1 (T x).2 + k ∧
      (∀ y, G.Adj x y ↔ G.Adj (T x) (T y)) ∧
      (∀ y, G.Adj x y →
        F.value K cost base y.1 y.2 = F.value K cost base (T y).1 (T y).2 + k) := by
  apply F.reduce_outside_coreAt G s₀ K (K+1) (by omega) (by omega) δ hδ cost base periodic variation x
  simpa only [coreAt, core, Nat.cast_add, Nat.cast_one] using outside

end RationalFan

end OpenMath.A299896

/-! Counting vertices by distance in a finite collection of charts with free
nonnegative integer coordinates. A coordinate of cost `d` contributes `d*k`
to the graph distance when its value is `k`. -/
namespace OpenMath.A299896.ChartCount

/- Increment of the distance along the free directions of a chart. -/
def weight (ds : List ℕ) (k : Fin ds.length → ℕ) : ℕ :=
  ∑ i, ds.get i * k i

/- Number of lattice points contributed by one chart to the sphere of radius `n`. -/
noncomputable def shell (ds : List ℕ) (base n : ℕ) : ℕ :=
  Nat.card {k : Fin ds.length → ℕ // base + weight ds k = n}

/- Positive costs bound every coordinate in the sphere by its radius. -/
theorem finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    Finite {k : Fin ds.length → ℕ // base + weight ds k = n} := by
  let f : {k : Fin ds.length → ℕ // base + weight ds k = n} → (Fin ds.length → Fin (n+1)) :=
    fun k i => ⟨k.val i, by
      have hle := Nat.le_mul_of_pos_left (k.val i) (hpos _ (ds.get_mem i))
      have hweight : ds.get i * k.val i ≤ weight ds k.val :=
        Finset.single_le_sum (f := fun j => ds.get j * k.val j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hk := k.property
      omega⟩
  apply Finite.of_injective f
  intro x y eq
  apply Subtype.ext
  funext i
  exact congrArg (fun q : Fin (n+1) => q.val) (congrFun eq i)

variable {A V : Type*} (ds : A → List ℕ) (base : A → ℕ)

private def sigmaFiber {α : Type*} (B : α → Type*) (P : ∀ a, B a → Prop) :
    {y : Σ a, B a // P y.1 y.2} ≃ Σ a, {b : B a // P a b} where
  toFun y := ⟨y.val.1, ⟨y.val.2, y.property⟩⟩
  invFun y := ⟨⟨y.1, y.2.val⟩, y.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/- Restricting a chart bijection to a sphere gives the disjoint union of
the lattice-point fibers of its charts. -/
def sphereEquiv (e : V ≃ Σ a, (Fin (ds a).length → ℕ)) (distance : V → ℕ)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V // distance x = n} ≃
      Σ a, {k : Fin (ds a).length → ℕ // base a + weight (ds a) k = n} :=
  (e.subtypeEquiv (q := fun y => base y.1 + weight (ds y.1) y.2 = n)
    (fun x => by rw [h x])).trans
    (sigmaFiber (fun a => Fin (ds a).length → ℕ) (fun a k => base a + weight (ds a) k = n))

/- Sphere counts are the sum of the independent chart counts, including a
zero-dimensional chart when its unique point is at the specified distance. -/
theorem ncard_sphere [Fintype A] (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (distance : V → ℕ) (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V | distance x = n}.ncard = ∑ a, shell (ds a) (base a) n := by
  let _ : ∀ a, Finite {k : Fin (ds a).length → ℕ // base a + weight (ds a) k = n} :=
    fun a => finiteShell _ _ _ (hpos a)
  change Nat.card {x : V // distance x = n} = _
  exact (Nat.card_congr (sphereEquiv ds base e distance h n)).trans Nat.card_sigma

/- Version for the extended graph distance used in the upstream statement. -/
theorem ncard_edist [Fintype A] (G : SimpleGraph V) (root : V)
    (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, G.edist root x = ↑(base (e x).1 + weight (ds (e x).1) (e x).2)) (n : ℕ) :
    {x : V | G.edist root x = ↑n}.ncard = ∑ a, shell (ds a) (base a) n := by
  convert ncard_sphere ds base e (fun x => base (e x).1 + weight (ds (e x).1) (e x).2)
    hpos (fun _ => rfl) n using 1
  congr 1
  ext x
  change G.edist root x = ↑n ↔ _
  rw [h]
  exact ENat.natCast_inj

/- Collect a sum over anchors by a finite bin index. Its multiplicity is the
number of anchors having that index. -/
theorem sum_by_class {B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label : A → B) (f : B → ℕ) :
    ∑ a, f (label a) =
      ∑ b, (Finset.univ.filter (fun a => label a = b)).card * f b := by
  rw [← Finset.sum_fiberwise Finset.univ label (fun a => f (label a))]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ _a ∈ Finset.univ.filter (fun a => label a = b), f b := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := by simp

end OpenMath.A299896.ChartCount

/-! Clipping the rational coordinates at two gives a bijection with an anchor
and an independent nonnegative integer for each anchor coordinate above one. -/
namespace OpenMath.A299896.RationalFan

variable {I C P S : Type*} [Fintype I] [DecidableEq I] [AddCommGroup P]
variable (F : RationalFan I C P)

abbrev AnchorCell := {p : P // ∀ i, F.coord p i ≤ 2}

abbrev Free (a : F.AnchorCell) := {i : I // 1 < F.coord a.val i}

private theorem clip (x : ℚ) (hn : 0 ≤ x) :
    0 ≤ x - (↑(⌈x⌉₊ - 2) : ℚ) ∧ x - (↑(⌈x⌉₊ - 2) : ℚ) ≤ 2 ∧
      (0 < ⌈x⌉₊ - 2 → 1 < x - (↑(⌈x⌉₊ - 2) : ℚ)) := by
  have lo := Nat.le_ceil x
  have hi := Nat.ceil_lt_add_one hn
  by_cases h : ⌈x⌉₊ ≤ 2
  · have hx : x ≤ 2 := by exact_mod_cast Nat.ceil_le.mp h
    simp [Nat.sub_eq_zero_of_le h, hn, hx]
  · rw [Nat.cast_sub (by omega : 2 ≤ ⌈x⌉₊)]
    push_cast
    constructor
    · linarith
    constructor
    · linarith
    · intro _
      linarith

private theorem active_of_pos {p : P} {i : I} (hp : 0 < F.coord p i) : i ∈ F.active (F.chart p) := by
  by_contra hh
  rw [coord, F.inactive _ _ hh] at hp
  simp at hp

private theorem row_steps (c : C) (steps : I → ℕ) (valid : ∀ i, steps i ≠ 0 → i ∈ F.active c)
    (j : I) : F.row c j (∑ i, steps i • F.ray i) = (steps j : ℚ) := by
  rw [map_sum]
  have each (i : I) : F.row c j (steps i • F.ray i) = if i=j then (steps i : ℚ) else 0 := by
    by_cases hz : steps i=0
    · simp [hz]
    · simp only [map_nsmul, F.dual c i (valid i hz) j]
      split_ifs <;> simp
  simp_rw [each]
  simp

theorem coord_anchor_two (p : P) (i : I) :
    F.coord (F.anchor 2 p) i = F.coord p i - ↑(F.excess 2 p i) := by
  have ok (j : I) (hj : F.excess 2 p j ≠ 0) : j ∈ F.active (F.chart p) := by
    apply F.active_of_pos
    have hs : 0 < ⌈F.coord p j⌉₊ := by unfold excess at hj; omega
    exact Nat.ceil_pos.mp hs
  have hrow (j : I) : F.row (F.chart p) j (F.anchor 2 p) =
      F.coord p j - ↑(F.excess 2 p j) := by
    rw [anchor, map_sub, F.row_steps _ _ ok]; rfl
  refine (F.coord_eq_row (c := F.chart p) ?_ i).trans (hrow i)
  intro j
  rw [hrow]
  exact (clip _ (F.covers p j)).1

def cell (p : P) : F.AnchorCell :=
  ⟨F.anchor 2 p, fun i => by rw [F.coord_anchor_two]; exact (clip _ (F.covers p i)).2.1⟩

theorem excess_free {p : P} {i : I} (hi : F.excess 2 p i ≠ 0) : 1 < F.coord (F.cell p).val i := by
  change 1 < F.coord (F.anchor 2 p) i
  rw [F.coord_anchor_two]
  exact (clip _ (F.covers p i)).2.2 (Nat.pos_of_ne_zero hi)

noncomputable def spread (a : F.AnchorCell) (k : F.Free a → ℕ) (i : I) : ℕ :=
  if h : 1 < F.coord a.val i then k ⟨i,h⟩ else 0

noncomputable def lift (a : F.AnchorCell) (k : F.Free a → ℕ) : P :=
  a.val + ∑ i, F.spread a k i • F.ray i

theorem coord_lift (a : F.AnchorCell) (k : F.Free a → ℕ) (i : I) :
    F.coord (F.lift a k) i = F.coord a.val i + ↑(F.spread a k i) := by
  have ok (j : I) (hj : F.spread a k j ≠ 0) : j ∈ F.active (F.chart a.val) := by
    unfold spread at hj
    split at hj <;> rename_i hh
    · apply F.active_of_pos; linarith
    · contradiction
  have hrow (j : I) : F.row (F.chart a.val) j (F.lift a k) =
      F.coord a.val j + ↑(F.spread a k j) := by
    rw [lift, map_add, F.row_steps _ _ ok]; rfl
  refine (F.coord_eq_row (c := F.chart a.val) ?_ i).trans (hrow i)
  intro j
  rw [hrow]
  exact add_nonneg (F.covers a.val j) (Nat.cast_nonneg _)

theorem excess_lift (a : F.AnchorCell) (k : F.Free a → ℕ) (i : I) :
    F.excess 2 (F.lift a k) i = F.spread a k i := by
  have nonneg : 0 ≤ F.coord a.val i := F.covers a.val i
  rw [excess, F.coord_lift, Nat.ceil_add_natCast nonneg]
  have hi : ⌈F.coord a.val i⌉₊ ≤ 2 := Nat.ceil_le.mpr (by exact_mod_cast a.property i)
  by_cases hf : 1 < F.coord a.val i
  · have hb : 1 < ⌈F.coord a.val i⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hf)
    omega
  · simp [spread, hf, Nat.sub_eq_zero_of_le hi]

theorem cell_lift (a : F.AnchorCell) (k : F.Free a → ℕ) : F.cell (F.lift a k) = a := by
  apply Subtype.ext
  change F.lift a k - ∑ i, F.excess 2 (F.lift a k) i • F.ray i = _
  simp_rw [F.excess_lift]
  simp [lift]

private theorem congr_free_val {a b : F.AnchorCell} (e : a = b) {i : F.Free a} {j : F.Free b}
    (h : HEq i j) : i.val = j.val := by
  subst b
  exact congrArg Subtype.val (eq_of_heq h)

noncomputable def chartEquiv : P ≃ Σ a : F.AnchorCell, (F.Free a → ℕ) where
  toFun p := ⟨F.cell p, fun i => F.excess 2 p i.val⟩
  invFun y := F.lift y.1 y.2
  left_inv p := by
    change F.anchor 2 p + ∑ i, F.spread (F.cell p) _ i • F.ray i = p
    have hs (i : I) : F.spread (F.cell p) (fun j => F.excess 2 p j.val) i = F.excess 2 p i := by
      by_cases h : 1 < F.coord (F.cell p).val i
      · simp [spread,h]
      · have hz : F.excess 2 p i = 0 := by by_contra hh; exact h (F.excess_free hh)
        simp [spread,h,hz]
    simp_rw [hs]
    simp [anchor]
  right_inv := by
    rintro ⟨a,k⟩
    have he := F.cell_lift a k
    apply Sigma.ext he
    apply Function.hfunext
    · exact congrArg (fun b => F.Free b) he
    · intro i j hij
      have hv : i.val = j.val := F.congr_free_val he hij
      apply heq_of_eq
      change F.excess 2 (F.lift a k) i.val = k j
      rw [hv, F.excess_lift]
      rw [spread, dif_pos j.property]

private def packLabel {A B : Type*} (f : A → Type*) :
    B × (Σ a, f a) ≃ Σ ab : B × A, f ab.2 where
  toFun x := ⟨(x.1,x.2.1),x.2.2⟩
  invFun x := (x.1.1,⟨x.1.2,x.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def labeled (ds : S × F.AnchorCell → List ℕ)
    (axes : ∀ a, Fin (ds a).length ≃ F.Free a.2) :
    S × P ≃ Σ a, (Fin (ds a).length → ℕ) :=
  ((Equiv.refl S).prodCongr F.chartEquiv).trans <|
    (packLabel (fun a : F.AnchorCell => F.Free a → ℕ)).trans <|
      Equiv.sigmaCongrRight (fun a => (axes a).symm.arrowCongr (Equiv.refl ℕ))

theorem value_eq_weight (cost : I → ℕ) (base : S → P → ℕ)
    (ds : S × F.AnchorCell → List ℕ) (axes : ∀ a, Fin (ds a).length ≃ F.Free a.2)
    (hcost : ∀ a j, cost (axes a j).val = (ds a).get j) (x : S × P) :
    F.value 2 cost base x.1 x.2 =
      base (F.labeled ds axes x).1.1 (F.labeled ds axes x).1.2.val +
      ChartCount.weight (ds (F.labeled ds axes x).1) (F.labeled ds axes x).2 := by
  let a : S × F.AnchorCell := (x.1, F.cell x.2)
  let f : I → ℕ := fun i => F.excess 2 x.2 i * cost i
  let p : I → Prop := fun i => 1 < F.coord (F.cell x.2).val i
  classical
  have hs : ∑ i, f i = ∑ i ∈ Finset.univ.filter p, f i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hh : F.excess 2 x.2 i = 0 := by
      by_contra bad
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,F.excess_free bad⟩)
    simp [f,hh]
  have hf : ∑ i ∈ Finset.univ.filter p, f i = ∑ i : F.Free a.2, f i.val :=
    Finset.sum_subtype _ (by intro i; simp [p, a]) f
  change _ + ∑ i, f i = _ + ∑ j : Fin (ds a).length, (ds a).get j * F.excess 2 x.2 (axes a j).val
  congr 1
  rw [hs,hf,←(axes a).sum_comp (fun j => f j.val)]
  exact Finset.sum_congr rfl fun j _ => by simp [f,hcost,mul_comm]

end OpenMath.A299896.RationalFan

/-! Integer fan data for the T1 vertex of the TSC net. Each dual row
is integral. Each support vector certifies coverage of its cone together
with the three cones across its facets. -/

namespace OpenMath.A033616.TscData

abbrev Vec := ℤ × ℤ × ℤ
abbrev Three (α : Type) := α × α × α

def pick {α : Type} (data : Three α) (j : Fin 3) : α :=
  if j.val = 0 then data.1 else if j.val = 1 then data.2.1 else data.2.2

def dot (a b : Vec) : ℤ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

structure RayEntry where
  vector : Vec
  cost : ℕ
  delta : ℕ
  deriving Inhabited

structure ConeEntry where
  rays : Three (Fin 50)
  rows : Three Vec
  support : Vec
  -- Adjacent cone and positive rational scale across each facet.
  facets : Three (Fin 96 × ℕ × ℕ)
  deriving Inhabited

def rayTable : Array RayEntry := #[
  ⟨(-3, 1, 1), 24, 1⟩,
  ⟨(-2, 0, 1), 18, 2⟩,
  ⟨(-2, 1, 0), 18, 2⟩,
  ⟨(-2, 1, 1), 18, 2⟩,
  ⟨(-1, -1, -1), 24, 1⟩,
  ⟨(-1, -1, 0), 18, 2⟩,
  ⟨(-1, -1, 1), 14, 1⟩,
  ⟨(-1, -1, 2), 18, 2⟩,
  ⟨(-1, -1, 3), 24, 1⟩,
  ⟨(-1, 0, -1), 18, 2⟩,
  ⟨(-1, 0, 0), 10, 2⟩,
  ⟨(-1, 0, 1), 10, 2⟩,
  ⟨(-1, 0, 2), 18, 2⟩,
  ⟨(-1, 1, -1), 14, 1⟩,
  ⟨(-1, 1, 0), 10, 2⟩,
  ⟨(-1, 1, 1), 14, 1⟩,
  ⟨(-1, 2, -1), 18, 2⟩,
  ⟨(-1, 2, 0), 18, 2⟩,
  ⟨(-1, 3, -1), 24, 1⟩,
  ⟨(0, -2, 1), 18, 2⟩,
  ⟨(0, -1, -1), 18, 2⟩,
  ⟨(0, -1, 0), 10, 2⟩,
  ⟨(0, -1, 1), 10, 2⟩,
  ⟨(0, -1, 2), 18, 2⟩,
  ⟨(0, 0, -1), 10, 2⟩,
  ⟨(0, 0, 1), 10, 2⟩,
  ⟨(0, 1, -2), 18, 2⟩,
  ⟨(0, 1, -1), 10, 2⟩,
  ⟨(0, 1, 0), 10, 2⟩,
  ⟨(0, 1, 1), 18, 2⟩,
  ⟨(0, 2, -1), 18, 2⟩,
  ⟨(1, -3, 1), 24, 1⟩,
  ⟨(1, -2, 0), 18, 2⟩,
  ⟨(1, -2, 1), 18, 2⟩,
  ⟨(1, -1, -1), 14, 1⟩,
  ⟨(1, -1, 0), 10, 2⟩,
  ⟨(1, -1, 1), 14, 1⟩,
  ⟨(1, 0, -2), 18, 2⟩,
  ⟨(1, 0, -1), 10, 2⟩,
  ⟨(1, 0, 0), 10, 2⟩,
  ⟨(1, 0, 1), 18, 2⟩,
  ⟨(1, 1, -3), 24, 1⟩,
  ⟨(1, 1, -2), 18, 2⟩,
  ⟨(1, 1, -1), 14, 1⟩,
  ⟨(1, 1, 0), 18, 2⟩,
  ⟨(1, 1, 1), 24, 1⟩,
  ⟨(2, -1, -1), 18, 2⟩,
  ⟨(2, -1, 0), 18, 2⟩,
  ⟨(2, 0, -1), 18, 2⟩,
  ⟨(3, -1, -1), 24, 1⟩]

def coneTable : Array ConeEntry := #[
  ⟨(6, 7, 11), ((-1, -1, -1), (1, 0, 1), (-1, 1, 0)), (-749, -500, 500), ((32, 250, 1), (3, 251, 1), (1, 249, 1))⟩,
  ⟨(22, 7, 6), ((1, -1, 0), (0, 1, 1), (-1, -1, -1)), (-500, -749, 500), ((0, 249, 1), (13, 251, 1), (34, 250, 1))⟩,
  ⟨(1, 11, 0), ((-1, -2, -1), (1, 1, 2), (0, 1, 0)), (-1000, -250, 249), ((46, 250, 1), (4, 249, 1), (3, 250, 1))⟩,
  ⟨(1, 6, 11), ((-1, 0, -1), (0, -1, 0), (1, 1, 2)), (-1000, -500, 249), ((0, 251, 1), (2, 250, 1), (5, 249, 1))⟩,
  ⟨(1, 0, 10), ((0, -1, 1), (0, 1, 0), (-1, -1, -2)), (-1249, -499, -249), ((37, 250, 1), (5, 250, 1), (2, 249, 1))⟩,
  ⟨(1, 10, 6), ((0, 1, 1), (-1, -1, -2), (0, -1, 0)), (-1249, -749, -249), ((29, 251, 1), (3, 249, 1), (4, 250, 1))⟩,
  ⟨(47, 49, 39), ((0, -1, 1), (0, 0, -1), (1, 2, 1)), (1249, 249, 499), ((51, 250, 1), (7, 250, 1), (77, 249, 1))⟩,
  ⟨(47, 39, 36), ((0, -1, -1), (1, 2, 1), (0, 0, 1)), (1249, 249, 749), ((11, 251, 1), (79, 249, 1), (6, 250, 1))⟩,
  ⟨(46, 38, 49), ((-1, -2, -1), (0, 1, -1), (1, 1, 1)), (750, -250, -499), ((52, 250, 1), (45, 249, 1), (9, 250, 1))⟩,
  ⟨(46, 34, 38), ((1, 0, 1), (-1, -1, -1), (0, 1, -1)), (500, -500, -749), ((72, 251, 1), (8, 250, 1), (42, 249, 1))⟩,
  ⟨(40, 25, 36), ((1, 1, 0), (-1, 0, 1), (0, -1, 0)), (1000, 500, 1249), ((17, 251, 1), (11, 249, 1), (65, 250, 1))⟩,
  ⟨(40, 36, 39), ((0, 1, 1), (0, -1, 0), (1, 0, -1)), (1249, 500, 1000), ((7, 251, 1), (64, 250, 1), (10, 249, 1))⟩,
  ⟨(19, 31, 22), ((-2, -1, -1), (1, 0, 0), (1, 1, 2)), (-250, -1000, 249), ((19, 250, 1), (13, 250, 1), (14, 249, 1))⟩,
  ⟨(19, 22, 6), ((0, -1, -1), (1, 1, 2), (-1, 0, 0)), (-500, -1000, 249), ((1, 251, 1), (15, 249, 1), (12, 250, 1))⟩,
  ⟨(19, 21, 31), ((-1, 0, 1), (-1, -1, -2), (1, 0, 0)), (-499, -1249, -249), ((25, 250, 1), (12, 249, 1), (15, 250, 1))⟩,
  ⟨(19, 6, 21), ((1, 0, 1), (-1, 0, 0), (-1, -1, -2)), (-749, -1249, -249), ((27, 251, 1), (14, 250, 1), (13, 249, 1))⟩,
  ⟨(23, 22, 36), ((0, 1, 1), (-1, -2, -1), (1, 0, 0)), (500, -249, 1000), ((18, 251, 1), (17, 249, 1), (35, 250, 1))⟩,
  ⟨(23, 36, 25), ((-1, -1, 0), (1, 0, 0), (1, 2, 1)), (749, 249, 1249), ((10, 251, 1), (31, 250, 1), (16, 249, 1))⟩,
  ⟨(33, 36, 22), ((0, -1, -1), (1, 1, 1), (-1, 0, 1)), (500, -500, 749), ((16, 251, 1), (19, 250, 1), (78, 249, 1))⟩,
  ⟨(33, 22, 31), ((2, 1, 1), (-1, 0, 1), (-1, -1, -1)), (250, -750, 499), ((12, 250, 1), (76, 249, 1), (18, 250, 1))⟩,
  ⟨(9, 24, 4), ((-1, 1, 0), (1, 0, -1), (0, -1, 0)), (-1000, -750, -1249), ((75, 250, 1), (23, 249, 1), (21, 250, 1))⟩,
  ⟨(9, 13, 24), ((-1, -1, 0), (0, 1, 0), (1, 0, -1)), (-1000, -500, -1249), ((81, 251, 1), (20, 250, 1), (22, 249, 1))⟩,
  ⟨(9, 10, 13), ((0, -1, -1), (-1, 0, 1), (0, 1, 0)), (-1249, -500, -1000), ((36, 251, 1), (21, 249, 1), (23, 250, 1))⟩,
  ⟨(9, 4, 10), ((0, 1, -1), (0, -1, 0), (-1, 0, 1)), (-1249, -750, -1000), ((28, 250, 1), (22, 250, 1), (20, 249, 1))⟩,
  ⟨(32, 21, 34), ((1, 0, 1), (-2, -1, -1), (0, 0, -1)), (-249, -1249, -749), ((40, 251, 1), (43, 249, 1), (25, 250, 1))⟩,
  ⟨(32, 31, 21), ((1, 0, -1), (0, 0, 1), (-2, -1, -1)), (-249, -1249, -499), ((14, 250, 1), (24, 250, 1), (44, 249, 1))⟩,
  ⟨(5, 4, 21), ((-1, 0, 1), (0, 0, -1), (1, -1, 0)), (-1000, -1249, -750), ((41, 250, 1), (27, 250, 1), (28, 249, 1))⟩,
  ⟨(5, 21, 6), ((-1, 0, -1), (1, -1, 0), (0, 0, 1)), (-1000, -1249, -500), ((15, 251, 1), (29, 249, 1), (26, 250, 1))⟩,
  ⟨(5, 10, 4), ((0, -1, 1), (-1, 1, 0), (0, 0, -1)), (-1249, -1000, -750), ((23, 250, 1), (26, 249, 1), (29, 250, 1))⟩,
  ⟨(5, 6, 10), ((0, -1, -1), (0, 0, 1), (-1, 1, 0)), (-1249, -1000, -500), ((5, 251, 1), (28, 250, 1), (27, 249, 1))⟩,
  ⟨(8, 25, 12), ((0, -1, 0), (2, 1, 1), (-1, 1, 0)), (249, 499, 1249), ((53, 250, 1), (33, 249, 1), (31, 250, 1))⟩,
  ⟨(8, 23, 25), ((-1, 0, 0), (1, -1, 0), (1, 2, 1)), (499, 249, 1249), ((17, 250, 1), (30, 250, 1), (35, 249, 1))⟩,
  ⟨(8, 11, 7), ((1, 1, 1), (-1, 1, 0), (-1, -2, -1)), (-499, -250, 750), ((0, 250, 1), (34, 249, 1), (33, 250, 1))⟩,
  ⟨(8, 12, 11), ((0, -1, 0), (1, 2, 1), (-2, -1, -1)), (-249, 250, 1000), ((83, 250, 1), (32, 250, 1), (30, 249, 1))⟩,
  ⟨(8, 7, 22), ((1, 1, 1), (-2, -1, -1), (1, -1, 0)), (-250, -499, 750), ((1, 250, 1), (35, 250, 1), (32, 249, 1))⟩,
  ⟨(8, 22, 23), ((-1, 0, 0), (-1, -2, -1), (2, 1, 1)), (250, -249, 1000), ((16, 250, 1), (31, 249, 1), (34, 250, 1))⟩,
  ⟨(2, 13, 10), ((0, 1, 1), (0, 0, -1), (-1, -2, -1)), (-1249, -249, -749), ((22, 251, 1), (37, 250, 1), (70, 249, 1))⟩,
  ⟨(2, 10, 0), ((0, 1, -1), (-1, -2, -1), (0, 0, 1)), (-1249, -249, -499), ((4, 250, 1), (71, 249, 1), (36, 250, 1))⟩,
  ⟨(37, 34, 24), ((1, 1, 0), (0, -1, 0), (-2, -1, -1)), (-249, -749, -1249), ((74, 251, 1), (39, 250, 1), (72, 249, 1))⟩,
  ⟨(37, 24, 41), ((1, -1, 0), (-2, -1, -1), (0, 1, 0)), (-249, -499, -1249), ((82, 250, 1), (73, 249, 1), (38, 250, 1))⟩,
  ⟨(20, 34, 21), ((-1, 0, -1), (1, 0, 0), (0, -1, 1)), (-500, -1249, -1000), ((24, 251, 1), (41, 250, 1), (74, 249, 1))⟩,
  ⟨(20, 21, 4), ((1, 0, -1), (0, -1, 1), (-1, 0, 0)), (-750, -1249, -1000), ((26, 250, 1), (75, 249, 1), (40, 250, 1))⟩,
  ⟨(35, 34, 46), ((0, -1, 1), (-1, -1, -1), (1, 1, 0)), (500, -749, -500), ((9, 249, 1), (45, 250, 1), (43, 251, 1))⟩,
  ⟨(35, 32, 34), ((2, 1, 1), (-1, -1, 0), (0, 0, -1)), (249, -1000, -500), ((24, 249, 1), (42, 251, 1), (44, 250, 1))⟩,
  ⟨(35, 31, 32), ((2, 1, 1), (0, 0, 1), (-1, -1, -2)), (249, -1000, -250), ((25, 249, 1), (43, 250, 1), (76, 250, 1))⟩,
  ⟨(35, 46, 49), ((0, -1, 1), (-1, -1, -2), (1, 1, 1)), (750, -499, -250), ((8, 249, 1), (77, 250, 1), (42, 250, 1))⟩,
  ⟨(3, 0, 11), ((1, 2, 1), (-1, -1, -1), (0, -1, 1)), (-750, 250, 499), ((2, 250, 1), (84, 250, 1), (80, 249, 1))⟩,
  ⟨(16, 27, 13), ((0, 1, 1), (1, 0, -1), (-1, -1, -1)), (-500, 500, -749), ((49, 251, 1), (48, 249, 1), (57, 250, 1))⟩,
  ⟨(16, 13, 14), ((1, 1, 0), (-1, -1, -1), (-1, 0, 1)), (-749, 500, -500), ((70, 251, 1), (55, 250, 1), (47, 249, 1))⟩,
  ⟨(26, 13, 27), ((0, -1, -1), (-1, 0, 0), (1, 2, 1)), (-500, 249, -1000), ((47, 251, 1), (50, 250, 1), (81, 249, 1))⟩,
  ⟨(26, 27, 41), ((-2, -1, -1), (1, 2, 1), (1, 0, 0)), (-250, 249, -1000), ((86, 250, 1), (82, 249, 1), (49, 250, 1))⟩,
  ⟨(48, 39, 49), ((0, 1, -1), (1, 1, 2), (0, -1, 0)), (1249, 499, 249), ((6, 250, 1), (52, 249, 1), (88, 250, 1))⟩,
  ⟨(48, 49, 38), ((1, 2, 1), (0, -1, 0), (-1, -1, -2)), (1000, 250, -249), ((8, 250, 1), (89, 250, 1), (51, 249, 1))⟩,
  ⟨(15, 12, 25), ((0, 1, 0), (-1, -1, 0), (2, 1, 1)), (249, 749, 1249), ((30, 250, 1), (90, 251, 1), (83, 249, 1))⟩,
  ⟨(42, 38, 41), ((1, 2, 1), (1, -1, 0), (-1, -1, -1)), (499, 250, -750), ((73, 250, 1), (86, 249, 1), (62, 250, 1))⟩,
  ⟨(18, 16, 14), ((1, 1, 1), (-1, -1, -2), (-1, 0, 1)), (-499, 750, -250), ((48, 250, 1), (59, 250, 1), (57, 249, 1))⟩,
  ⟨(18, 30, 27), ((-1, 0, 0), (2, 1, 1), (-1, -1, -2)), (250, 1000, -249), ((61, 250, 1), (57, 250, 1), (66, 249, 1))⟩,
  ⟨(18, 27, 16), ((1, 1, 1), (1, 0, -1), (-2, -1, -1)), (-250, 750, -499), ((47, 250, 1), (55, 249, 1), (56, 250, 1))⟩,
  ⟨(17, 14, 15), ((1, 1, 0), (-2, -1, -1), (0, 0, 1)), (-249, 1000, 500), ((85, 251, 1), (92, 249, 1), (59, 250, 1))⟩,
  ⟨(17, 18, 14), ((1, 1, 2), (0, 0, -1), (-2, -1, -1)), (-249, 1000, 250), ((55, 250, 1), (58, 250, 1), (68, 249, 1))⟩,
  ⟨(43, 42, 27), ((1, 1, 1), (0, -1, -1), (-1, 1, 0)), (500, 749, -500), ((86, 250, 1), (61, 251, 1), (62, 249, 1))⟩,
  ⟨(43, 27, 30), ((1, 0, 0), (-1, -1, -2), (0, 1, 1)), (500, 1000, -249), ((56, 250, 1), (93, 249, 1), (60, 251, 1))⟩,
  ⟨(43, 38, 42), ((1, 1, 1), (1, -1, 0), (-1, 0, -1)), (749, 500, -500), ((54, 250, 1), (60, 249, 1), (89, 251, 1))⟩,
  ⟨(45, 39, 44), ((0, 0, 1), (1, -1, 0), (0, 1, -1)), (1249, 1000, 750), ((87, 250, 1), (67, 249, 1), (64, 250, 1))⟩,
  ⟨(45, 40, 39), ((0, 1, 0), (0, -1, 1), (1, 0, -1)), (1249, 750, 1000), ((11, 250, 1), (63, 250, 1), (65, 249, 1))⟩,
  ⟨(45, 25, 40), ((0, 1, 0), (-1, 0, 1), (1, -1, 0)), (1000, 750, 1249), ((10, 250, 1), (64, 249, 1), (91, 250, 1))⟩,
  ⟨(28, 30, 18), ((1, 1, 2), (1, 0, -1), (-1, 0, 0)), (499, 1249, 249), ((56, 249, 1), (68, 250, 1), (93, 250, 1))⟩,
  ⟨(28, 45, 44), ((-1, 1, 0), (0, 0, 1), (1, 0, -1)), (1000, 1249, 750), ((63, 249, 1), (94, 250, 1), (69, 250, 1))⟩,
  ⟨(28, 18, 17), ((2, 1, 1), (0, 0, -1), (-1, 0, 1)), (249, 1249, 499), ((59, 249, 1), (92, 250, 1), (66, 250, 1))⟩,
  ⟨(28, 29, 45), ((0, 1, -1), (-1, 0, 1), (1, 0, 0)), (750, 1249, 1000), ((91, 249, 1), (67, 250, 1), (95, 250, 1))⟩,
  ⟨(2, 14, 13), ((-1, -1, 0), (1, 2, 1), (0, 0, -1)), (-1000, 249, -500), ((48, 251, 1), (36, 249, 1), (71, 250, 1))⟩,
  ⟨(2, 0, 14), ((-1, -1, -2), (0, 0, 1), (1, 2, 1)), (-1000, 249, -250), ((80, 250, 1), (70, 250, 1), (37, 249, 1))⟩,
  ⟨(37, 38, 34), ((-1, 0, -1), (2, 1, 1), (0, -1, 0)), (249, -500, -1000), ((9, 251, 1), (38, 249, 1), (73, 250, 1))⟩,
  ⟨(37, 41, 38), ((-1, -2, -1), (0, 1, 0), (2, 1, 1)), (249, -250, -1000), ((54, 250, 1), (72, 250, 1), (39, 249, 1))⟩,
  ⟨(20, 24, 34), ((-1, -1, 0), (0, 1, -1), (1, 0, 0)), (-500, -1000, -1249), ((38, 251, 1), (40, 249, 1), (75, 250, 1))⟩,
  ⟨(20, 4, 24), ((1, -1, 0), (-1, 0, 0), (0, 1, -1)), (-750, -1000, -1249), ((20, 250, 1), (74, 250, 1), (41, 249, 1))⟩,
  ⟨(35, 33, 31), ((1, 0, -1), (1, 1, 2), (-1, -1, -1)), (499, -750, 250), ((19, 249, 1), (44, 250, 1), (78, 250, 1))⟩,
  ⟨(35, 49, 47), ((-1, -2, -1), (0, 0, -1), (1, 1, 2)), (1000, -249, 250), ((6, 249, 1), (79, 250, 1), (45, 250, 1))⟩,
  ⟨(35, 36, 33), ((1, 0, -1), (1, 1, 1), (-1, -1, 0)), (749, -500, 500), ((18, 249, 1), (76, 250, 1), (79, 251, 1))⟩,
  ⟨(35, 47, 36), ((-1, -2, -1), (1, 1, 0), (0, 0, 1)), (1000, -249, 500), ((7, 249, 1), (78, 251, 1), (77, 250, 1))⟩,
  ⟨(3, 14, 0), ((1, 1, 2), (0, 1, -1), (-1, -1, -1)), (-750, 499, 250), ((71, 250, 1), (46, 249, 1), (85, 250, 1))⟩,
  ⟨(26, 24, 13), ((1, 1, 0), (-1, -2, -1), (-1, 0, 0)), (-749, -249, -1249), ((21, 251, 1), (49, 249, 1), (82, 250, 1))⟩,
  ⟨(26, 41, 24), ((-1, 1, 0), (1, 0, 0), (-1, -2, -1)), (-499, -249, -1249), ((39, 250, 1), (81, 250, 1), (50, 249, 1))⟩,
  ⟨(15, 11, 12), ((0, 1, 0), (-2, -1, -1), (1, 0, 1)), (-249, 500, 1000), ((33, 250, 1), (53, 249, 1), (84, 251, 1))⟩,
  ⟨(15, 3, 11), ((1, 1, 1), (-1, 0, -1), (0, -1, 1)), (-500, 500, 749), ((46, 250, 1), (83, 251, 1), (85, 249, 1))⟩,
  ⟨(15, 14, 3), ((1, 1, 1), (0, 1, -1), (-1, -1, 0)), (-500, 749, 500), ((80, 250, 1), (84, 249, 1), (58, 251, 1))⟩,
  ⟨(42, 41, 27), ((2, 1, 1), (-1, -1, -1), (-1, 1, 0)), (250, 499, -750), ((50, 250, 1), (60, 250, 1), (54, 249, 1))⟩,
  ⟨(43, 44, 39), ((0, 0, -1), (0, 1, 1), (1, -1, 0)), (1249, 1000, 500), ((63, 250, 1), (88, 251, 1), (94, 249, 1))⟩,
  ⟨(43, 39, 48), ((0, 1, 0), (1, 1, 2), (0, -1, -1)), (1249, 749, 249), ((51, 250, 1), (89, 249, 1), (87, 251, 1))⟩,
  ⟨(43, 48, 38), ((0, 1, 0), (1, 0, 1), (-1, -1, -2)), (1000, 500, -249), ((52, 250, 1), (62, 251, 1), (88, 249, 1))⟩,
  ⟨(29, 15, 25), ((1, 1, 0), (-1, 0, 0), (0, -1, 1)), (500, 1000, 1249), ((53, 251, 1), (91, 250, 1), (95, 249, 1))⟩,
  ⟨(29, 25, 45), ((-1, 1, 0), (0, -1, 1), (1, 0, 0)), (750, 1000, 1249), ((65, 250, 1), (69, 249, 1), (90, 250, 1))⟩,
  ⟨(28, 17, 15), ((2, 1, 1), (-1, 0, -1), (0, 0, 1)), (249, 1249, 749), ((58, 249, 1), (95, 251, 1), (68, 250, 1))⟩,
  ⟨(28, 43, 30), ((1, 1, 2), (1, 0, 0), (-1, 0, -1)), (749, 1249, 249), ((61, 249, 1), (66, 250, 1), (94, 251, 1))⟩,
  ⟨(28, 44, 43), ((-1, 1, 0), (1, 0, 1), (0, 0, -1)), (1000, 1249, 500), ((87, 249, 1), (93, 251, 1), (67, 250, 1))⟩,
  ⟨(28, 15, 29), ((0, 1, -1), (-1, 0, 0), (1, 0, 1)), (500, 1249, 1000), ((90, 249, 1), (69, 250, 1), (92, 251, 1))⟩]

def ray (i : Fin 50) : Vec := (rayTable[i.val]!).vector
def length (i : Fin 50) : ℕ := (rayTable[i.val]!).cost
def variation (i : Fin 50) : ℕ := (rayTable[i.val]!).delta
def activeRay (c : Fin 96) (j : Fin 3) : Fin 50 := pick (coneTable[c.val]!).rays j
def row1 (c : Fin 96) (j : Fin 3) : Vec := pick (coneTable[c.val]!).rows j
def support (c : Fin 96) : Vec := (coneTable[c.val]!).support
def facet (c : Fin 96) (j : Fin 3) : Fin 96 × ℕ × ℕ := pick (coneTable[c.val]!).facets j

def hasPoint (c : Fin 96) (p : Vec) : Bool :=
  decide (0 ≤ dot (row1 c 0) p) && decide (0 ≤ dot (row1 c 1) p) &&
  decide (0 ≤ dot (row1 c 2) p)

def chart (p : Vec) : Fin 96 :=
  ((List.finRange 96).find? (fun c => hasPoint c p)).getD 0

def shiftCount (u : ℤ) : ℕ := (u - 2).toNat

def shiftVector (v : Vec) (n : ℕ) : Vec :=
  ((n : ℤ)*v.1, (n : ℤ)*v.2.1, (n : ℤ)*v.2.2)

/- Integer anchor, extra cost, and membership in the finite check region. -/
def foldIn (c : Fin 96) (p : Vec) : Vec × ℕ × Bool :=
  let i := activeRay c
  let u := fun j => dot (row1 c j) p
  let n := fun j => shiftCount (u j)
  let step := fun j => shiftVector (ray (i j)) (n j)
  let cost := fun j => n j * length (i j)
  let inside := fun j => decide (u j ≤ 1*(3 + (variation (i j) : ℤ)))
  (p - step 0 - step 1 - step 2, cost 0 + cost 1 + cost 2, inside 0 && inside 1 && inside 2)

def fold (p : Vec) : Vec × ℕ × Bool := foldIn (chart p) p

end OpenMath.A033616.TscData

/-! TSC in the primitive fcc cell. The row order is forward voltage edges from
the source first, then edges traversed in reverse with negated displacement.
The 96 labels use the zero-based order of the official A033616 statement.
The finite identity at the end checks the 384 directed moves against that
statement, including the sign on every displacement. -/

namespace OpenMath.A033616.Tsc


set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
abbrev Label := Fin 96
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
abbrev Cell := ℤ × ℤ × ℤ
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
abbrev Vertex := Label × Cell
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
abbrev Move := Label × Cell

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def moves : Label → List Move := ![
  [(2, 0, 0, 0), (4, 0, 0, 0), (8, 0, 0, 0), (48, 0, 0, 0)],
  [(3, 0, 0, 0), (5, 0, 0, 0), (9, 0, 0, 0), (49, 0, 0, 0)],
  [(6, 0, 0, 0), (10, 0, 0, 0), (52, 0, 0, 0), (0, 0, 0, 0)],
  [(7, 0, 0, 0), (11, 0, 0, 0), (53, 0, 0, 0), (1, 0, 0, 0)],
  [(6, 0, 0, 0), (12, 0, 0, 0), (50, 0, 0, 0), (0, 0, 0, 0)],
  [(7, 0, 0, 0), (13, 0, 0, 0), (51, 0, 0, 0), (1, 0, 0, 0)],
  [(14, 0, 0, 0), (54, 0, 0, 0), (2, 0, 0, 0), (4, 0, 0, 0)],
  [(15, 0, 0, 0), (55, 0, 0, 0), (3, 0, 0, 0), (5, 0, 0, 0)],
  [(16, 0, 0, 0), (24, 0, 0, 0), (56, 0, 0, 0), (0, 0, 0, 0)],
  [(17, 0, 0, 0), (25, 0, 0, 0), (57, 0, 0, 0), (1, 0, 0, 0)],
  [(18, 0, 0, 0), (28, 0, 0, 0), (60, 0, 0, 0), (2, 0, 0, 0)],
  [(19, 0, 0, 0), (29, 0, 0, 0), (61, 0, 0, 0), (3, 0, 0, 0)],
  [(20, 0, 0, 0), (26, 0, 0, 0), (58, 0, 0, 0), (4, 0, 0, 0)],
  [(21, 0, 0, 0), (27, 0, 0, 0), (59, 0, 0, 0), (5, 0, 0, 0)],
  [(22, 0, 0, 0), (30, 0, 0, 0), (62, 0, 0, 0), (6, 0, 0, 0)],
  [(23, 0, 0, 0), (31, 0, 0, 0), (63, 0, 0, 0), (7, 0, 0, 0)],
  [(18, 0, 0, 0), (32, 0, 0, 0), (72, 0, 0, 0), (8, 0, 0, 0)],
  [(19, 0, 0, 0), (33, 0, 0, 0), (73, 0, 0, 0), (9, 0, 0, 0)],
  [(36, 0, 0, 0), (74, 0, 0, 0), (10, 0, 0, 0), (16, 0, 0, 0)],
  [(37, 0, 0, 0), (75, 0, 0, 0), (11, 0, 0, 0), (17, 0, 0, 0)],
  [(22, 0, 0, 0), (34, 0, 0, 0), (76, 0, 0, 0), (12, 0, 0, 0)],
  [(23, 0, 0, 0), (35, 0, 0, 0), (77, 0, 0, 0), (13, 0, 0, 0)],
  [(38, 0, 0, 0), (78, 0, 0, 0), (14, 0, 0, 0), (20, 0, 0, 0)],
  [(39, 0, 0, 0), (79, 0, 0, 0), (15, 0, 0, 0), (21, 0, 0, 0)],
  [(26, 0, 0, 0), (32, 0, 0, 0), (64, 0, 0, 0), (8, 0, 0, 0)],
  [(27, 0, 0, 0), (33, 0, 0, 0), (65, 0, 0, 0), (9, 0, 0, 0)],
  [(34, 0, 0, 0), (66, 0, 0, 0), (12, 0, 0, 0), (24, 0, 0, 0)],
  [(35, 0, 0, 0), (67, 0, 0, 0), (13, 0, 0, 0), (25, 0, 0, 0)],
  [(30, 0, 0, 0), (36, 0, 0, 0), (68, 0, 0, 0), (10, 0, 0, 0)],
  [(31, 0, 0, 0), (37, 0, 0, 0), (69, 0, 0, 0), (11, 0, 0, 0)],
  [(38, 0, 0, 0), (70, 0, 0, 0), (14, 0, 0, 0), (28, 0, 0, 0)],
  [(39, 0, 0, 0), (71, 0, 0, 0), (15, 0, 0, 0), (29, 0, 0, 0)],
  [(40, 0, 0, 0), (80, 0, 0, 0), (16, 0, 0, 0), (24, 0, 0, 0)],
  [(41, 0, 0, 0), (81, 0, 0, 0), (17, 0, 0, 0), (25, 0, 0, 0)],
  [(42, 0, 0, 0), (84, 0, 0, 0), (20, 0, 0, 0), (26, 0, 0, 0)],
  [(43, 0, 0, 0), (85, 0, 0, 0), (21, 0, 0, 0), (27, 0, 0, 0)],
  [(44, 0, 0, 0), (82, 0, 0, 0), (18, 0, 0, 0), (28, 0, 0, 0)],
  [(45, 0, 0, 0), (83, 0, 0, 0), (19, 0, 0, 0), (29, 0, 0, 0)],
  [(46, 0, 0, 0), (86, 0, 0, 0), (22, 0, 0, 0), (30, 0, 0, 0)],
  [(47, 0, 0, 0), (87, 0, 0, 0), (23, 0, 0, 0), (31, 0, 0, 0)],
  [(42, 0, 0, 0), (44, 0, 0, 0), (88, 0, 0, 0), (32, 0, 0, 0)],
  [(43, 0, 0, 0), (45, 0, 0, 0), (89, 0, 0, 0), (33, 0, 0, 0)],
  [(46, 0, 0, 0), (92, 0, 0, 0), (34, 0, 0, 0), (40, 0, 0, 0)],
  [(47, 0, 0, 0), (93, 0, 0, 0), (35, 0, 0, 0), (41, 0, 0, 0)],
  [(46, 0, 0, 0), (90, 0, 0, 0), (36, 0, 0, 0), (40, 0, 0, 0)],
  [(47, 0, 0, 0), (91, 0, 0, 0), (37, 0, 0, 0), (41, 0, 0, 0)],
  [(94, 0, 0, 0), (38, 0, 0, 0), (42, 0, 0, 0), (44, 0, 0, 0)],
  [(95, 0, 0, 0), (39, 0, 0, 0), (43, 0, 0, 0), (45, 0, 0, 0)],
  [(89, 0, -1, 0), (50, 0, 0, 0), (56, 0, 0, 0), (0, 0, 0, 0)],
  [(51, 0, 0, 0), (57, 0, 0, 0), (88, 1, 0, -1), (1, 0, 0, 0)],
  [(91, 0, -1, 0), (58, 0, 0, 0), (4, 0, 0, 0), (48, 0, 0, 0)],
  [(59, 0, 0, 0), (90, 1, 0, -1), (5, 0, 0, 0), (49, 0, 0, 0)],
  [(93, 0, -1, 0), (54, 0, 0, 0), (60, 0, 0, 0), (2, 0, 0, 0)],
  [(55, 0, 0, 0), (61, 0, 0, 0), (92, 1, 0, -1), (3, 0, 0, 0)],
  [(95, 0, -1, 0), (62, 0, 0, 0), (6, 0, 0, 0), (52, 0, 0, 0)],
  [(63, 0, 0, 0), (94, 1, 0, -1), (7, 0, 0, 0), (53, 0, 0, 0)],
  [(63, -1, 0, 0), (64, 0, 0, 0), (8, 0, 0, 0), (48, 0, 0, 0)],
  [(65, 0, 0, 0), (62, 0, 1, -1), (9, 0, 0, 0), (49, 0, 0, 0)],
  [(59, -1, -1, 1), (66, 0, 0, 0), (12, 0, 0, 0), (50, 0, 0, 0)],
  [(67, 0, 0, 0), (13, 0, 0, 0), (51, 0, 0, 0), (58, 1, 1, -1)],
  [(61, 0, 0, 0), (68, 0, 0, 0), (10, 0, 0, 0), (52, 0, 0, 0)],
  [(69, 0, 0, 0), (11, 0, 0, 0), (53, 0, 0, 0), (60, 0, 0, 0)],
  [(70, 0, 0, 0), (14, 0, 0, 0), (54, 0, 0, 0), (57, 0, -1, 1)],
  [(71, 0, 0, 0), (15, 0, 0, 0), (55, 0, 0, 0), (56, 1, 0, 0)],
  [(71, -1, 0, 0), (66, 0, 0, 0), (24, 0, 0, 0), (56, 0, 0, 0)],
  [(67, 0, 0, 0), (70, 0, 1, -1), (25, 0, 0, 0), (57, 0, 0, 0)],
  [(67, -1, -1, 1), (26, 0, 0, 0), (58, 0, 0, 0), (64, 0, 0, 0)],
  [(27, 0, 0, 0), (59, 0, 0, 0), (65, 0, 0, 0), (66, 1, 1, -1)],
  [(69, 0, 0, 0), (70, 0, 0, 0), (28, 0, 0, 0), (60, 0, 0, 0)],
  [(71, 0, 0, 0), (29, 0, 0, 0), (61, 0, 0, 0), (68, 0, 0, 0)],
  [(30, 0, 0, 0), (62, 0, 0, 0), (65, 0, -1, 1), (68, 0, 0, 0)],
  [(31, 0, 0, 0), (63, 0, 0, 0), (64, 1, 0, 0), (69, 0, 0, 0)],
  [(79, -1, 0, 0), (74, 0, 0, 0), (80, 0, 0, 0), (16, 0, 0, 0)],
  [(75, 0, 0, 0), (81, 0, 0, 0), (78, 0, 1, -1), (17, 0, 0, 0)],
  [(75, 0, 0, 0), (82, 0, 0, 0), (18, 0, 0, 0), (72, 0, 0, 0)],
  [(83, 0, 0, 0), (19, 0, 0, 0), (73, 0, 0, 0), (74, 0, 0, 0)],
  [(77, -1, -1, 1), (78, 0, 0, 0), (84, 0, 0, 0), (20, 0, 0, 0)],
  [(79, 0, 0, 0), (85, 0, 0, 0), (21, 0, 0, 0), (76, 1, 1, -1)],
  [(86, 0, 0, 0), (22, 0, 0, 0), (73, 0, -1, 1), (76, 0, 0, 0)],
  [(87, 0, 0, 0), (23, 0, 0, 0), (72, 1, 0, 0), (77, 0, 0, 0)],
  [(87, -1, 0, 0), (88, 0, 0, 0), (32, 0, 0, 0), (72, 0, 0, 0)],
  [(89, 0, 0, 0), (86, 0, 1, -1), (33, 0, 0, 0), (73, 0, 0, 0)],
  [(83, 0, 0, 0), (90, 0, 0, 0), (36, 0, 0, 0), (74, 0, 0, 0)],
  [(91, 0, 0, 0), (37, 0, 0, 0), (75, 0, 0, 0), (82, 0, 0, 0)],
  [(85, -1, -1, 1), (92, 0, 0, 0), (34, 0, 0, 0), (76, 0, 0, 0)],
  [(93, 0, 0, 0), (35, 0, 0, 0), (77, 0, 0, 0), (84, 1, 1, -1)],
  [(94, 0, 0, 0), (38, 0, 0, 0), (78, 0, 0, 0), (81, 0, -1, 1)],
  [(95, 0, 0, 0), (39, 0, 0, 0), (79, 0, 0, 0), (80, 1, 0, 0)],
  [(90, 0, 0, 0), (40, 0, 0, 0), (49, -1, 0, 1), (80, 0, 0, 0)],
  [(91, 0, 0, 0), (41, 0, 0, 0), (48, 0, 1, 0), (81, 0, 0, 0)],
  [(44, 0, 0, 0), (51, -1, 0, 1), (82, 0, 0, 0), (88, 0, 0, 0)],
  [(45, 0, 0, 0), (50, 0, 1, 0), (83, 0, 0, 0), (89, 0, 0, 0)],
  [(94, 0, 0, 0), (42, 0, 0, 0), (53, -1, 0, 1), (84, 0, 0, 0)],
  [(95, 0, 0, 0), (43, 0, 0, 0), (52, 0, 1, 0), (85, 0, 0, 0)],
  [(46, 0, 0, 0), (55, -1, 0, 1), (86, 0, 0, 0), (92, 0, 0, 0)],
  [(47, 0, 0, 0), (54, 0, 1, 0), (87, 0, 0, 0), (93, 0, 0, 0)]]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
private theorem reverse_checked :
    ∀ i, (moves i).all (fun h => (moves h.1).contains (i, -h.2)) = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
private theorem loopless_checked : ∀ i, (i, (0 : Cell)) ∉ moves i := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def graph : SimpleGraph Vertex where
  Adj v w := (w.1, w.2-v.2) ∈ moves v.1
  symm := ⟨by
    intro v w h
    have rev := List.all_eq_true.mp (reverse_checked v.1) (w.1, w.2-v.2) h
    simpa [neg_sub] using rev⟩
  loopless := ⟨by
    intro v
    simpa using loopless_checked v.1⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def origin : Vertex := (0, 0, 0, 0)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def addMove (v : Vertex) (h : Move) : Vertex := (h.1, v.2+h.2)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def neighbors (v : Vertex) : Finset Vertex :=
  (moves v.1).toFinset.image (addMove v)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem mem_neighbors {v w : Vertex} : w ∈ neighbors v ↔ graph.Adj v w := by
  change _ ↔ (w.1, w.2-v.2) ∈ moves v.1
  constructor
  · intro hw
    obtain ⟨⟨j,d⟩, hd, rfl⟩ := Finset.mem_image.mp hw
    simpa [addMove] using List.mem_toFinset.mp hd
  · intro hw
    refine Finset.mem_image.mpr ⟨(w.1, w.2-v.2), List.mem_toFinset.mpr hw, ?_⟩
    simp [addMove]

end OpenMath.A033616.Tsc

namespace OpenMath.A033616.Correspondence

open Tsc


set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
abbrev ColeVertex := OMA.S_oeis_a033616.Vertex

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def pack (c : Cell) (i : Label) : ColeVertex := (c.1, c.2.1, c.2.2, i)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def point (v : ColeVertex) : Cell := (v.1, v.2.1, v.2.2.1)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def tag (v : ColeVertex) : Label := v.2.2.2

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
@[simp] theorem point_pack (c : Cell) (i : Label) : point (pack c i) = c := rfl
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
@[simp] theorem tag_pack (c : Cell) (i : Label) : tag (pack c i) = i := rfl
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
@[simp] theorem pack_point_tag (v : ColeVertex) : pack (point v) (tag v) = v := rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def encode (v : Vertex) : ColeVertex := pack v.2 v.1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def decode (v : ColeVertex) : Vertex := (tag v, point v)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def vertexEquiv : Vertex ≃ ColeVertex where
  toFun := encode
  invFun := decode
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
@[simp] theorem encode_origin : encode origin = (0,0,0,0) := rfl

/- The statement stores displacements before labels; the internal table
stores labels first. This equality checks every directed edge. -/
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem voltage_table : ∀ i, (moves i).toFinset.image encode =
    (OMA.S_oeis_a033616.adj i).toFinset := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
private def coleTranslate (c : Cell) (u : ColeVertex) := pack (c + point u) (tag u)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
private theorem shift_move (v : Vertex) (m : Move) :
    encode (addMove v m) = coleTranslate (point (encode v)) (encode m) := rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
private theorem cole_neighbors_image (v : ColeVertex) :
    OMA.S_oeis_a033616.neighbors v =
      (OMA.S_oeis_a033616.adj (tag v)).toFinset.image (coleTranslate (point v)) := by
  ext w
  simp [OMA.S_oeis_a033616.neighbors, coleTranslate, pack, point, tag]

/- Translating the finite equality gives the whole neighborhood at every lifted vertex. -/
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem neighbors_image (v : Vertex) :
    (neighbors v).image encode = OMA.S_oeis_a033616.neighbors (encode v) := by
  rw [neighbors, Finset.image_image, cole_neighbors_image]
  change _ = (OMA.S_oeis_a033616.adj v.1).toFinset.image _
  rw [← voltage_table v.1, Finset.image_image]
  exact Finset.image_congr (fun m _ => shift_move v m)

/- The graph on the variables of ColeBallard's ball definition. -/
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def coleGraph : SimpleGraph ColeVertex := graph.map vertexEquiv

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
def graphIso : graph ≃g coleGraph := SimpleGraph.Iso.map vertexEquiv graph

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem cole_adj (v w : ColeVertex) :
    w ∈ OMA.S_oeis_a033616.neighbors v ↔ coleGraph.Adj v w := by
  obtain ⟨a, rfl⟩ := vertexEquiv.surjective v
  obtain ⟨b, rfl⟩ := vertexEquiv.surjective w
  change encode b ∈ OMA.S_oeis_a033616.neighbors (encode a) ↔
    coleGraph.Adj (graphIso a) (graphIso b)
  rw [← neighbors_image, graphIso.map_adj_iff, ← mem_neighbors]
  constructor
  · intro hb
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp hb
    simpa [vertexEquiv.injective hx'] using hx
  · intro hb
    exact Finset.mem_image.mpr ⟨b, hb, rfl⟩

/- A graph isomorphism preserves the extended distance, including disconnected pairs. -/
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
private theorem hom_edist_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (u v : V) : H.edist (f u) (f v) ≤ G.edist u v := by
  rw [G.edist_eq_sInf, le_sInf_iff]
  rintro _ ⟨p, rfl⟩
  simpa only [SimpleGraph.Walk.length_map] using H.edist_le (p.map f)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem edist_encode (v w : Vertex) :
    coleGraph.edist (encode v) (encode w) = graph.edist v w := by
  change coleGraph.edist (graphIso v) (graphIso w) = _
  exact le_antisymm (hom_edist_le graphIso.toHom v w)
    (by simpa using hom_edist_le graphIso.symm.toHom (graphIso v) (graphIso w))

/- The exact finite or infinite cardinal convention agrees in both rooted graphs. -/
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem sphere_ncard (n : ℕ) :
    Set.ncard {w : ColeVertex | coleGraph.edist (0,0,0,0) w = (n : ℕ∞)} =
      Set.ncard {v : Vertex | graph.edist origin v = (n : ℕ∞)} := by
  have hset : {w : ColeVertex | coleGraph.edist (0,0,0,0) w = (n : ℕ∞)} =
      encode '' {v : Vertex | graph.edist origin v = (n : ℕ∞)} := by
    ext w
    obtain ⟨v, rfl⟩ := vertexEquiv.surjective w
    change coleGraph.edist (0,0,0,0) (encode v) = _ ↔
      ∃ x, graph.edist origin x = _ ∧ encode x = encode v
    rw [← encode_origin, edist_encode]
    constructor
    · exact fun h => ⟨v, h, rfl⟩
    · rintro ⟨x, hx, h⟩
      simpa [vertexEquiv.injective h] using hx
  rw [hset]
  exact Set.ncard_image_of_injective (f := encode) _ vertexEquiv.injective

end OpenMath.A033616.Correspondence

/-! Relating the array-based TSC integer certificate to the clipped rational fan.
Only the three chart rows survive in the 50-ray coordinate sums. -/

namespace OpenMath.A033616.TscData

open OpenMath.A299896

theorem shiftCount_eq_excess (u : ℤ) : shiftCount u = ⌈(u : ℚ)⌉₊ - 2 := by
  simp [shiftCount, ← Int.ceil_toNat]
  omega

theorem shiftVector_eq_smul (p : Vec) (n : ℕ) : shiftVector p n = n • p := by
  ext <;> simp [shiftVector, nsmul_eq_mul]

private theorem sum_on_chart {A : Type*} [AddCommMonoid A]
    (c : Fin 96) (f : Fin 50 → A) (inj : Function.Injective (activeRay c))
    (off : ∀ i, (∀ j, activeRay c j ≠ i) → f i = 0) :
    ∑ i, f i = f (activeRay c 0) + f (activeRay c 1) + f (activeRay c 2) := by
  let e : Fin 3 ↪ Fin 50 := ⟨activeRay c, inj⟩
  calc
    ∑ i, f i = ∑ i ∈ Finset.univ.map e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply off i
      rintro j rfl
      exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    _ = ∑ j : Fin 3, f (activeRay c j) := Finset.sum_map _ _ _
    _ = _ := Fin.sum_univ_three _

/- The chosen chart, its three dual rows, and the lattice ray table are the
only representation facts needed about the concrete fan. -/
structure ChartModel (F : RationalFan (Fin 50) (Fin 96) Vec) : Prop where
  ray_eq : ∀ i, F.ray i = ray i
  inj : ∀ c, Function.Injective (activeRay c)
  chosen : ∀ p, hasPoint (chart p) p = true
  on_row : ∀ c p, hasPoint c p = true → ∀ j,
    F.coord p (activeRay c j) = (dot (row1 c j) p : ℚ)
  off_row : ∀ c p, hasPoint c p = true → ∀ i,
    (∀ j, activeRay c j ≠ i) → F.coord p i = 0

/- The integer fold applied to an arbitrary table of anchor distances.
The concrete packed table is supplied by the numerical certificate. -/
def distance (base : Tsc.Label → Vec → ℕ) (p : Vec) (s : Tsc.Label) : ℕ :=
  let z := fold p
  z.2.1 + base s z.1

namespace ChartModel

variable {F : RationalFan (Fin 50) (Fin 96) Vec} (M : ChartModel F)
include M

theorem on_excess {c : Fin 96} {p : Vec} (hc : hasPoint c p = true) (j : Fin 3) :
    F.excess 2 p (activeRay c j) = shiftCount (dot (row1 c j) p) := by
  rw [RationalFan.excess, M.on_row _ _ hc, shiftCount_eq_excess]

theorem off_excess {c : Fin 96} {p : Vec} (hc : hasPoint c p = true) (i : Fin 50)
    (hi : ∀ j, activeRay c j ≠ i) : F.excess 2 p i = 0 := by
  simp [RationalFan.excess, M.off_row _ _ hc _ hi]

theorem anchor_eq_foldIn {c : Fin 96} {p : Vec} (hc : hasPoint c p = true) :
    F.anchor 2 p = (foldIn c p).1 := by
  unfold RationalFan.anchor
  rw [sum_on_chart c _ (M.inj _) (fun i hi => by rw [M.off_excess hc i hi, zero_smul])]
  simp only [foldIn, M.on_excess hc, M.ray_eq, shiftVector_eq_smul]
  abel

theorem cost_eq_foldIn {c : Fin 96} {p : Vec} (hc : hasPoint c p = true) :
    (∑ i, F.excess 2 p i * length i) = (foldIn c p).2.1 := by
  rw [sum_on_chart c _ (M.inj _) (fun i hi => by rw [M.off_excess hc i hi, zero_mul])]
  simp only [foldIn, M.on_excess hc]

set_option maxRecDepth 8192 in
theorem core_iff_foldIn {c : Fin 96} {p : Vec} (hc : hasPoint c p = true) :
    F.core 2 (fun i => variation i) p ↔ (foldIn c p).2.2 = true := by
  have eq (j : Fin 3) : F.coord p (activeRay c j) ≤ 2 + (1 : ℚ) + (variation (activeRay c j) : ℕ) ↔
      dot (row1 c j) p ≤ 1*(3 + (variation (activeRay c j) : ℤ)) := by
    rw [M.on_row c p hc j, show (2 : ℚ) + 1 = 3 by norm_num]
    norm_cast
    simp
  simp only [foldIn, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨(eq 0).mp (h _), (eq 1).mp (h _)⟩, (eq 2).mp (h _)⟩
  · rintro ⟨⟨h0,h1⟩,h2⟩ i
    by_cases h : ∃ j, activeRay c j = i
    · obtain ⟨j,rfl⟩ := h
      apply (eq j).mpr
      fin_cases j <;> assumption
    · push Not at h
      rw [M.off_row c p hc i h]
      positivity

theorem anchor_eq_fold (p : Vec) : F.anchor 2 p = (fold p).1 :=
  M.anchor_eq_foldIn (M.chosen p)

theorem cost_eq_fold (p : Vec) : (∑ i, F.excess 2 p i * length i) = (fold p).2.1 :=
  M.cost_eq_foldIn (M.chosen p)

theorem core_iff_fold (p : Vec) : F.core 2 (fun i => variation i) p ↔ (fold p).2.2 = true :=
  M.core_iff_foldIn (M.chosen p)

/- Adjacent cones give the same integral anchor, cost and core-membership
flag on their shared face; executable certificates may choose either cone. -/
theorem fold_eq_foldIn {c : Fin 96} {p : Vec} (hc : hasPoint c p = true) :
    fold p = foldIn c p := by
  apply Prod.ext
  · exact (M.anchor_eq_fold p).symm.trans (M.anchor_eq_foldIn hc)
  · apply Prod.ext
    · exact (M.cost_eq_fold p).symm.trans (M.cost_eq_foldIn hc)
    · exact Bool.eq_iff_iff.mpr ((M.core_iff_fold p).symm.trans (M.core_iff_foldIn hc))

theorem value_eq_distance (base : Tsc.Label → Vec → ℕ) (p : Vec) (s : Tsc.Label) :
    F.value 2 length base s p = distance base p s := by
  simp only [RationalFan.value, M.anchor_eq_fold, M.cost_eq_fold, distance]
  exact add_comm _ _

end ChartModel

end OpenMath.A033616.TscData

/-! Parametrize the finite set of anchors by a containing cone and three
integer row values, each between zero and two. A deterministic cone lookup
selects one representative for points on a common face. -/
namespace OpenMath.A033616.TscHistogram

open TscData
open OpenMath.A299896
open OpenMath.A299896.RationalFan

set_option maxRecDepth 16384 in
abbrev Digits := Fin 3 × Fin 3 × Fin 3
set_option maxRecDepth 16384 in
abbrev Code := Fin 96 × Digits

set_option maxRecDepth 16384 in
def numerator (c : Fin 96) (d : Digits) : Vec :=
  (d.1.val : ℤ) • ray (activeRay c 0) + (d.2.1.val : ℤ) • ray (activeRay c 1) +
  (d.2.2.val : ℤ) • ray (activeRay c 2)

set_option maxRecDepth 16384 in
def decode (u : Code) : Vec :=
  let v := numerator u.1 u.2
  (v.1 / 1, v.2.1 / 1, v.2.2 / 1)

set_option maxRecDepth 16384 in
def correct (select : Vec → Fin 96) (u : Code) : Bool :=
  let p := decode u
  decide (dot (row1 u.1 0) p = u.2.1.val ∧
    dot (row1 u.1 1) p = u.2.2.1.val ∧ dot (row1 u.1 2) p = u.2.2.2.val ∧ select p = u.1)

set_option maxRecDepth 16384 in
abbrev Valid (select : Vec → Fin 96) := {u : Code // correct select u = true}

variable {F : RationalFan (Fin 50) (Fin 96) Vec} (M : ChartModel F)
variable (select : Vec → Fin 96) (covers : ∀ p, hasPoint (select p) p = true)
variable (recon : ∀ (c : Fin 96) (p : Vec),
  (1 : ℤ) • p = dot (row1 c 0) p • ray (activeRay c 0) +
    dot (row1 c 1) p • ray (activeRay c 1) + dot (row1 c 2) p • ray (activeRay c 2))

include M covers in
set_option maxRecDepth 16384 in
theorem row_bounds (a : F.AnchorCell) (j : Fin 3) :
    0 ≤ dot (row1 (select a.val) j) a.val ∧ dot (row1 (select a.val) j) a.val < 3 := by
  let v := dot (row1 (select a.val) j) a.val
  have lo : 0 ≤ F.coord a.val (activeRay (select a.val) j) := F.covers _ _
  have hi := a.property (activeRay (select a.val) j)
  rw [M.on_row _ _ (covers _) j] at lo hi
  change 0 ≤ (v : ℚ) at lo
  change (v : ℚ) ≤ 2 at hi
  have low : (0 : ℚ) ≤ v := by linarith
  have high : (v : ℚ) ≤ 2 := by linarith
  have high' : v ≤ 2 := by exact_mod_cast high
  exact ⟨by exact_mod_cast low, by change v < 3; omega⟩

set_option maxRecDepth 16384 in
def digit (a : F.AnchorCell) (j : Fin 3) : Fin 3 :=
  ⟨(dot (row1 (select a.val) j) a.val).toNat, by
    have h := row_bounds M select covers a j
    omega⟩

set_option maxRecDepth 16384 in
@[simp] theorem digit_int (a : F.AnchorCell) (j : Fin 3) :
    ((digit M select covers a j).val : ℤ) = dot (row1 (select a.val) j) a.val :=
  Int.toNat_of_nonneg (row_bounds M select covers a j).1

set_option maxRecDepth 16384 in
def encode (a : F.AnchorCell) : Code :=
  (select a.val, digit M select covers a 0, digit M select covers a 1, digit M select covers a 2)

include recon in
set_option maxRecDepth 16384 in
theorem decode_encode (a : F.AnchorCell) : decode (encode M select covers a) = a.val := by
  unfold decode
  have hn : numerator (encode M select covers a).1 (encode M select covers a).2 = (1 : ℤ) • a.val := by
    simp only [numerator, encode, digit_int]
    exact (recon (select a.val) a.val).symm
  rw [hn]
  rcases a with ⟨⟨x,y,z⟩,ha⟩
  simp

include recon in
set_option maxRecDepth 16384 in
theorem correct_encode (a : F.AnchorCell) : correct select (encode M select covers a) = true := by
  unfold correct
  rw [decode_encode M select covers recon]
  simp [encode, digit_int]

set_option maxRecDepth 16384 in
theorem correct_iff (u : Code) : correct select u = true ↔
    dot (row1 u.1 0) (decode u) = u.2.1.val ∧
    dot (row1 u.1 1) (decode u) = u.2.2.1.val ∧
    dot (row1 u.1 2) (decode u) = u.2.2.2.val ∧ select (decode u) = u.1 := by simp [correct]

include M covers in
set_option maxRecDepth 16384 in
theorem decode_bounds (u : Valid select) : ∀ i, F.coord (decode u.val) i ≤ 2 := by
  obtain ⟨h0,h1,h2,hs⟩ := (correct_iff select u.val).mp u.property
  have hc := covers (decode u.val)
  rw [hs] at hc
  intro i
  by_cases h : ∃ j, activeRay u.val.1 j = i
  · obtain ⟨j,rfl⟩ := h
    rw [M.on_row _ _ hc j]
    have hb : dot (row1 u.val.1 j) (decode u.val) ≤ 2 := by
      fin_cases j
      · change dot (row1 u.val.1 0) (decode u.val) ≤ 2
        rw [h0]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.1.isLt)
      · change dot (row1 u.val.1 1) (decode u.val) ≤ 2
        rw [h1]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.2.1.isLt)
      · change dot (row1 u.val.1 2) (decode u.val) ≤ 2
        rw [h2]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.2.2.isLt)
    exact_mod_cast hb
  · push Not at h
    rw [M.off_row _ _ hc i h]
    norm_num

/- A usable finite enumeration of all and only anchors, once each. -/
set_option maxRecDepth 16384 in
def anchorCodes : F.AnchorCell ≃ Valid select where
  toFun a := ⟨encode M select covers a, correct_encode M select covers recon a⟩
  invFun u := ⟨decode u.val, decode_bounds M select covers u⟩
  left_inv a := Subtype.ext (decode_encode M select covers recon a)
  right_inv u := by
    apply Subtype.ext
    obtain ⟨h0,h1,h2,hs⟩ := (correct_iff select u.val).mp u.property
    simp only [encode, digit]
    apply Prod.ext hs
    apply Prod.ext
    · apply Fin.ext; simp [hs,h0]
    apply Prod.ext
    · apply Fin.ext; simp [hs,h1]
    · apply Fin.ext; simp [hs,h2]

end OpenMath.A033616.TscHistogram

/-! A point location tree for the 96 cones of the TSC fan. Each internal node tests
one integer linear form. A point on the splitting plane goes to its nonnegative side.
The proof checks the three inequalities of every resulting cone. -/

namespace OpenMath.A033616.FastChart

open TscData

set_option maxRecDepth 12000 in
def locate (p : Vec) : Fin 96 :=
  (if 0 ≤ dot (-1, 0, 0) p then (if 0 ≤ dot (0, -1, 1) p then (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, 0, 1) p then (if 0 ≤ dot (-1, 1, 0) p then 28 else 26) else 41) else (if 0 ≤ dot (-1, 1, 0) p then 29 else 27)) else (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, -1, -2) p then 5 else 3) else (if 0 ≤ dot (-1, -2, -1) p then (if 0 ≤ dot (-1, -1, -2) p then 4 else 2) else (if 0 ≤ dot (-1, -1, -1) p then 46 else 84)))) else (if 0 ≤ dot (-1, 1, 0) p then (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, -2, -1) p then (if 0 ≤ dot (-1, -1, -1) p then 0 else 32) else (if 0 ≤ dot (-2, -1, -1) p then 33 else 30)) else (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-2, -1, -1) p then 83 else 53) else 90)) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-1, -1, -2) p then 15 else 13) else 1) else (if 0 ≤ dot (-2, -1, -1) p then 34 else (if 0 ≤ dot (-1, -2, -1) p then 35 else 31))))) else (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 0, 1) p then 23 else (if 0 ≤ dot (-1, 1, 0) p then 20 else 75)) else (if 0 ≤ dot (-1, 0, 1) p then 22 else 21)) else (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, -2, -1) p then 36 else 70) else (if 0 ≤ dot (-1, -1, -2) p then (if 0 ≤ dot (-1, -2, -1) p then 37 else 71) else (if 0 ≤ dot (-1, -1, -1) p then 80 else 85)))) else (if 0 ≤ dot (-1, 0, 1) p then (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, -1, -2) p then (if 0 ≤ dot (-1, -1, -1) p then 48 else 55) else (if 0 ≤ dot (-2, -1, -1) p then 59 else 68)) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-2, -1, -1) p then 58 else 92) else 95)) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-1, -2, -1) p then 81 else 49) else 47) else (if 0 ≤ dot (-2, -1, -1) p then 57 else (if 0 ≤ dot (-1, -1, -2) p then 56 else 66)))))) else (if 0 ≤ dot (0, -1, 1) p then (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-1, 0, 1) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-2, -1, -1) p then (if 0 ≤ dot (-1, -1, -2) p then 14 else 12) else 19) else (if 0 ≤ dot (0, -1, -1) p then 18 else (if 0 ≤ dot (-1, -2, -1) p then 16 else 17))) else (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, 0, -1) p then 40 else (if 0 ≤ dot (-2, -1, -1) p then 24 else 43)) else (if 0 ≤ dot (-1, -1, -2) p then (if 0 ≤ dot (-2, -1, -1) p then 25 else 44) else (if 0 ≤ dot (-1, -1, -1) p then 76 else 78)))) else (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, -1, -2) p then (if 0 ≤ dot (-1, -1, -1) p then 42 else 45) else (if 0 ≤ dot (-1, -2, -1) p then 77 else 6)) else (if 0 ≤ dot (-1, -2, -1) p then 79 else 7)) else (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 0, 1) p then 10 else 11) else (if 0 ≤ dot (-1, 0, 1) p then (if 0 ≤ dot (-1, 1, 0) p then 91 else 65) else 64)))) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-1, 1, 0) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-2, -1, -1) p then (if 0 ≤ dot (-1, -2, -1) p then 82 else 50) else 86) else (if 0 ≤ dot (0, -1, -1) p then 60 else (if 0 ≤ dot (-1, -1, -2) p then 61 else 93))) else (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, -1, 0) p then 74 else (if 0 ≤ dot (-2, -1, -1) p then 38 else 72)) else (if 0 ≤ dot (-1, -2, -1) p then (if 0 ≤ dot (-2, -1, -1) p then 39 else 73) else (if 0 ≤ dot (-1, -1, -1) p then 54 else 62)))) else (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, -2, -1) p then (if 0 ≤ dot (-1, -1, -1) p then 9 else 8) else (if 0 ≤ dot (-1, -1, -2) p then 52 else 51)) else (if 0 ≤ dot (-1, -1, -2) p then 89 else 88)) else (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, 1, 0) p then 94 else 87) else (if 0 ≤ dot (-1, 0, 1) p then 69 else (if 0 ≤ dot (-1, 1, 0) p then 67 else 63)))))))

set_option maxRecDepth 12000 in
theorem locates (p : Vec) : hasPoint (locate p) p = true := by
  rcases p with ⟨x,y,z⟩
  unfold locate
  simp only [dot]
  by_cases h2 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
  · simp only [h2, if_true]
    by_cases h4 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
    · simp only [h4, if_true]
      by_cases h6 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
              omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
              omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
                omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z
                omega
    · simp only [h4, if_false]
      by_cases h6 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
              omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
                omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
  · simp only [h2, if_false]
    by_cases h4 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
    · simp only [h4, if_true]
      by_cases h6 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z
                omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
                omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
              omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
              omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
              omega
    · simp only [h4, if_false]
      by_cases h6 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
                omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
                omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
              omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
                omega

end OpenMath.A033616.FastChart

namespace OpenMath.A299896.GeneratingFunction

open scoped PowerSeries
abbrev Series := PowerSeries ℤ

/- Evaluate a finite integer coefficient list at the formal variable. -/
noncomputable def poly : List ℤ → Series
  | [] => 0
  | a :: t => PowerSeries.C a + PowerSeries.X * poly t

theorem coeff_poly (p : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (poly p) = p.getD n 0 := by
  induction p generalizing n with
  | nil => simp [poly, List.getD]
  | cons a t ih =>
    cases n with
    | zero => simp [poly, List.getD]
    | succ n =>
      rw [show poly (a :: t) = PowerSeries.C a + PowerSeries.X * poly t by rfl, map_add,
        PowerSeries.coeff_C, PowerSeries.coeff_succ_X_mul, ih]
      simp [List.getD]

def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: p, b :: q => (a+b) :: add p q

theorem poly_add (p q : List ℤ) : poly (add p q) = poly p + poly q := by
  induction p generalizing q with
  | nil => simp [add, poly]
  | cons a p ih =>
    cases q with
    | nil => simp [add, poly]
    | cons b q => simp only [add, poly, map_add, ih]; ring

theorem poly_scale (c : ℤ) (p : List ℤ) :
    poly (p.map (c * ·)) = PowerSeries.C c * poly p := by
  induction p with
  | nil => simp [poly]
  | cons a p ih => simp only [List.map_cons, poly, map_mul, ih]; ring

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

theorem poly_mul (p q : List ℤ) : poly (mul p q) = poly p * poly q := by
  induction p with
  | nil => simp [mul, poly]
  | cons a p ih => simp only [mul, poly_add, poly_scale, poly, map_zero, zero_add, ih]; ring

theorem poly_shift (d : ℕ) (p : List ℤ) :
    poly (List.replicate d 0 ++ p) = PowerSeries.X ^ d * poly p := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.replicate_succ, poly, ih, pow_succ']; ring

/- Multiplication by 1-X^d as an operation on coefficient lists. -/
def difference (d : ℕ) (p : List ℤ) :=
  add p (List.replicate d 0 ++ p.map ((-1 : ℤ) * ·))

theorem poly_difference (d : ℕ) (p : List ℤ) :
    poly (difference d p) = (1-PowerSeries.X^d) * poly p := by
  simp only [difference, poly_add, poly_shift, poly_scale, map_neg, map_one]; ring

def applyFactors (ds : List ℕ) (p : List ℤ) := ds.foldr difference p

noncomputable def factors (ds : List ℕ) : Series :=
  (ds.map fun d => 1 - PowerSeries.X^d).prod

theorem poly_factors (ds : List ℕ) (p : List ℤ) :
    poly (applyFactors ds p) = factors ds * poly p := by
  induction ds with
  | nil => simp [applyFactors, factors]
  | cons d ds ih =>
    change poly (difference d (applyFactors ds p)) = _ 
    rw [poly_difference, ih]; simp [factors, mul_assoc]

def trim : List ℤ → List ℤ
  | [] => []
  | a :: t => let u := trim t; if a=0 ∧ u=[] then [] else a :: u

theorem poly_trim (p : List ℤ) : poly (trim p) = poly p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    simp only [trim]
    split
    · rename_i h
      rw [h.2] at ih; simp [poly, ← ih, h.1]
    · simp [poly, ih]

/- Coefficients turn the formal series product into the finite convolution used in the statement. -/
theorem coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
    (h : poly q * PowerSeries.mk a = poly p) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), q.getD j 0 * a (n-j)) = p.getD n 0 := by
  have h' := congrArg (PowerSeries.coeff (R := ℤ) n) h
  rw [PowerSeries.coeff_mul] at h'
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (poly q) * PowerSeries.coeff j (PowerSeries.mk a)) n] at h'
  simpa only [coeff_poly, PowerSeries.coeff_mk] using h'


/- 1 + X^d + X^(2d) + …, expressed using its coefficients. -/
noncomputable def geometric (d : ℕ) : Series :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

theorem geometric_identity (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X^d) * geometric d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [geometric, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n; simp [Nat.not_le_of_lt hd]
  · rw [if_neg hn]
    by_cases hdn : d ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdn
      simp
    · simp [hdn, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (Nat.lt_of_not_ge hdn)]

noncomputable def geometricProduct (ds : List ℕ) : Series := (ds.map geometric).prod

theorem cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
    factors ds * geometricProduct ds = 1 := by
  induction ds with
  | nil => simp [factors, geometricProduct]
  | cons d t ih =>
    have h₁ := geometric_identity d (h d (by simp))
    have h₂ := ih (fun j hj => h j (by simp [hj]))
    change ((1 - PowerSeries.X^d) * factors t) * (geometric d * geometricProduct t) = 1
    rw [mul_mul_mul_comm, h₁, h₂, one_mul]

abbrev Group := List ℕ × List ℤ

noncomputable def contribution (g : Group) := poly g.2 * geometricProduct g.1
noncomputable def series (gs : List Group) : Series := (gs.map contribution).sum


end OpenMath.A299896.GeneratingFunction

namespace OpenMath.A299896.GeneratingFunction

open ChartCount

open scoped PowerSeries

private noncomputable def admissible (ds : List ℕ) (n : ℕ) :
    Finset (Fin ds.length →₀ ℕ) := by
  classical
  exact (Finset.finsuppAntidiag Finset.univ n).filter (fun l => ∀ i, ds.get i ∣ l i)

private noncomputable def weightedEquiv (ds : List ℕ) (base n : ℕ) (hb : base ≤ n)
    (hds : ∀ d ∈ ds, 0 < d) :
    {k : Fin ds.length → ℕ // base + weight ds k = n} ≃ ↥(admissible ds (n-base)) := by
  classical
  refine
    { toFun := fun k => ⟨Finsupp.equivFunOnFinite.symm (fun i => ds.get i * k.val i), ?_⟩
      invFun := fun l => ⟨fun i => l.val i / ds.get i, ?_⟩
      left_inv := fun k => ?_
      right_inv := fun l => ?_ }
  · have hk := k.property
    unfold weight at hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, ?_⟩
    · change ∑ i, ds.get i * k.val i = n-base
      omega
    · intro i
      exact Nat.dvd_mul_right _ _
  · have hl := Finset.mem_filter.mp (show l.val ∈
      (Finset.finsuppAntidiag Finset.univ (n-base)).filter (fun t => ∀ j, ds.get j ∣ t j) from
      l.property)
    have hsum := (Finset.mem_finsuppAntidiag.mp hl.1).1
    change base + ∑ i, ds.get i * (l.val i / ds.get i) = n
    simp_rw [Nat.mul_div_cancel' (hl.2 _)]
    rw [hsum]
    omega
  · apply Subtype.ext
    funext i
    exact Nat.mul_div_cancel_left _ (hds _ (List.get_mem ds i))
  · apply Subtype.ext
    ext i
    have hl := (Finset.mem_filter.mp (show l.val ∈
      (Finset.finsuppAntidiag Finset.univ (n-base)).filter (fun t => ∀ j, ds.get j ∣ t j) from
      l.property)).2
    exact Nat.mul_div_cancel' (hl i)

theorem weighted_shell_coefficient (ds : List ℕ) (base n : ℕ)
    (hds : ∀ d ∈ ds, 0 < d) :
    (shell ds base n : ℤ) = PowerSeries.coeff n (PowerSeries.X^base * geometricProduct ds) := by
  classical
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hb : base ≤ n
  · rw [if_pos hb]
    have hprod : geometricProduct ds = ∏ i : Fin ds.length, geometric (ds.get i) := by
      rw [geometricProduct, ← Fin.prod_ofFn]
      congr 1
      exact (List.ofFn_getElem_eq_map ds geometric).symm
    rw [hprod, PowerSeries.coeff_prod]
    simp only [geometric, PowerSeries.coeff_mk, Fintype.prod_boole]
    calc
      _ = ((admissible ds (n-base)).card : ℤ) := by
        exact_mod_cast (Nat.card_congr (weightedEquiv ds base n hb hds)).trans
          (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
      _ = _ := by
        convert! (Finset.sum_boole (R := ℤ) (fun t : Fin ds.length →₀ ℕ => ∀ i, ds.get i ∣ t i)
          (Finset.finsuppAntidiag Finset.univ (n-base))).symm using 3
  · rw [if_neg hb]
    have : IsEmpty {k : Fin ds.length → ℕ // base + weight ds k = n} :=
      ⟨fun k => hb (k.property ▸ Nat.le_add_right _ _)⟩
    simp [shell]

end OpenMath.A299896.GeneratingFunction

/-! Collect the disjoint chart contributions by their lists of ray costs
and their base distances. -/
namespace OpenMath.A299896.ChartAssembly

open ChartCount GeneratingFunction

variable {A V : Type*} [Fintype A]

/- The polynomial attached to one group records its counts of base vertices. -/
theorem base_polynomial (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) (j : Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a => label a = j), (PowerSeries.X : Series) ^ base a := by
  ext d
  rw [coeff_poly, h, map_sum]
  simp only [PowerSeries.coeff_X_pow, eq_comm (a := d), Finset.sum_boole, Finset.filter_filter]

/- Grouping the individual monomials times their geometric series gives
exactly the histogram expression with aggregated polynomial numerators. -/
theorem sum_by_histogram (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    (∑ a, (PowerSeries.X : Series) ^ base a * geometricProduct (gs.get (label a)).1) =
      series gs := by
  have hlist : series gs = ∑ j : Fin gs.length, contribution (gs.get j) := by
    change (gs.map contribution).sum = _
    conv_lhs => rw [← List.ofFn_get gs, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hlist, ← Finset.sum_fiberwise Finset.univ label
    (fun a => (PowerSeries.X : Series) ^ base a * geometricProduct (gs.get (label a)).1)]
  apply Finset.sum_congr rfl
  intro j _
  rw [contribution, base_polynomial gs label base h j, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

/- A chart parametrization, its distance formula, and the histogram of bases
suffice to identify the sphere generating function at every coefficient. -/
theorem sphere_series_of_histogram (G : SimpleGraph V) (root : V)
    (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (e : V ≃ Σ a, (Fin (gs.get (label a)).1.length → ℕ))
    (hpos : ∀ a d, d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist : ∀ x, G.edist root x =
      ↑(base (e x).1 + weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    PowerSeries.mk (fun n => ({x : V | G.edist root x = ↑n}.ncard : ℤ)) = series gs := by
  rw [← sum_by_histogram gs label base hcount]
  ext n
  rw [PowerSeries.coeff_mk, ncard_edist _ base G root e hpos hdist, Nat.cast_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => weighted_shell_coefficient _ _ _ (hpos a)


end OpenMath.A299896.ChartAssembly

/-! Candidate distances for the 1,445 lattice anchors of the TSC net. For an
anchor cell we store its least distance in the top seven bits of its entry.
The low eight bits select one of 188 profiles shared among cells. Each
profile stores one four-bit increment for each of the 96 graph labels.
The finite Bellman and global translation arguments validate these data. -/

namespace OpenMath.A033616.TscTable

open TscData

private def offsetsBlock0 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0xa7b6768596c56574a5b454636554b4a37443a392635292819685a5948574b4837463a39294a363728392528172816170
  | 2 => 0x988787768776766576656554544343324332322132212110877676657665655465545443655454435443433243323221
  | 3 => 0x98a787968796768576856574544363524332524132214130877696857665857465547463657454635463435243523241
  | 4 => 0xb8a78776a796766596856554766563526554524154434130a79696859685857485747463857474637463635263525241
  | 5 => 0xb8c78796a7b6768596a56574766583726554726154436150a796b6a59685a59485749483859474837483637263725261
  | 6 => 0xb8c78796a7d67685b6c565747665a3928554928174638170a796b6a59685c5948574b4a3a5b4748394a3639283927281
  | _ => 0x897878677867675667565645453434233423231223121201786767566756564556454534564545344534342334232312

private def offsetsBlock1 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x877654439865433287763221877632217665431065543221766565548754544376654332766543326554542154434332
  | 1 => 0xa7b698a796a58796859476856354726352436152413250419687a5968576948574658374748365746372546352614352
  | 2 => 0xa5b498a794a38796839276856354928352438172413270619687a5968576948574658374748365746372546352614352
  | 3 => 0xa7b698a796a58796859476856354928352438172413270619687a5968576948574658374748365746372546352614352
  | 4 => 0x8776544398854332a7963221877652419665633085745241766565548754744376656352968543328574544174636352
  | 5 => 0xa7967665b8856554a796544387765241766563306554524196858574a774746396856352968563528574744174636352
  | 6 => 0xa5b498a794c38796a3b276856354b2a37243a192615290819687a5968576b4857465a39494a365748392548372816372
  | _ => 0xc7d698a7b6c58796a5b47685857692837465817263547061b6a7c5b6a596b4a59485a39494a385948392748372816372

private def offsetsBlock2 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xa7967665b8a56554c7b6544387767261966583508574726196858574a774946396858372b6a56352a594746194838372
  | 1 => 0xc7d698a7b6e58796c5d476858576b2a39465a19283749081b6a7c5b6a596d4a59485c3b4b4c38594a3b274a392a18392
  | 2 => 0xc7d698a7b6e58796c5d476858576d2c39465c1b28374b0a1b6a7c5b6a596d4a59485c3b4b4c38594a3b274a392a18392
  | 3 => 0x786745348956342378672312786723126756340156452312675656457845453467563423675634235645451245343423
  | 4 => 0x768787986576768754656576324343542132324310212132657676875465657643545465435454653243435421323243
  | 5 => 0x748587986374768752636576324363742132526310214152657676875465657643545465435454653243435421323243
  | 6 => 0x768787986576768754656576324363742132526310214152657676875465657643545465435454653243435421323243
  | _ => 0x768787986576768754656576324365762132546510214354657676875465657643545465435454653243435421323243

private def offsetsBlock3 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x96a787988596768774856576524363544132524330214132857696877465857663547465637454655263435441523243
  | 1 => 0x94a587988394768772836576524383744132726330216152857696877465857663547465637454655263435441523243
  | 2 => 0x96a787988596768774856576524383744132726330216152857696877465857663547465637454655263435441523243
  | 3 => 0x96a787988596768774856576524385764132746530216354857696877465857663547465637454655263435441523243
  | 4 => 0x96856352a7945441b6a5433298876150a776724196856352857474639665835287767261a59454439683655285747463
  | 5 => 0x94836352a5925441b4a3433298878170a776926196858372857474639665835287767261a59454439683655285747463
  | 6 => 0x96856352a7945441b6a5433298878170a776926196858372857474639665835287767261a59454439683655285747463
  | _ => 0xb4c3a7b6a3d298a5b2c187967465c1b28354b0a37263a192a596b4a59487c3948576b2a3a3b2768594a1659483927483

private def offsetsBlock4 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x94a36372a5b25461b4c343529887a190a776b2819685a392857494839665a37287769281a5b4546396a3657285947483
  | 1 => 0xb6a58574c7b47663d6c5655498878170a776926196858372a5949483b685a372a7969281c5b47463b6a38572a5949483
  | 2 => 0xd6e5a7b6c5f498a5d4e387969687c1b2a576b0a39485a192c5b6d4c5b4a7e3b4a596d2c3c3d296a5b4c185b4a3b294a3
  | 3 => 0xd4e3a7b6c3f298a5d2e187969687e1d2a576d0c39485c1b2c5b6d4c5b4a7e3b4a596d2c3c3d296a5b4c185b4a3b294a3
  | 4 => 0xd6e5a7b6c5f498a5d4e387969687e1d2a576d0c39485c1b2c5b6d4c5b4a7e3b4a596d2c3c3d296a5b4c185b4a3b294a3
  | 5 => 0xb6c58594c7d47683d6e565749887a190a776b2819685a392a594b4a3b685c392a796b2a1c5d47483b6c38592a5b494a3
  | 6 => 0xb6c58594c7d47683d6e565749887c1b0a776d2a19685c3b2a594b4a3b685c392a796b2a1c5d47483b6c38592a5b494a3
  | _ => 0x897a78697869675867585647453436253423251423121403786769586756584756454736564745364536342534252314

private def offsetsBlock5 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x897a78697869675867585647453438273423271623121605786769586756584756454736564745364536342534252314
  | 1 => 0x8b7a78677a696756695856456756362556452514453414037a6969586958584758474736584747364736362536252514
  | 2 => 0x677878895667677845565667233434451223233401121223566767784556566734454556344545562334344512232334
  | 3 => 0x475878893647677825365667233436471223253601121425566767784556566734454556344545562334344512232334
  | 4 => 0x677878895667677845565667233436471223253601121425566767784556566734454556344545562334344512232334
  | 5 => 0x697a78895869677847585667253436451423253403121423586769784756586736454756364745562536344514252334
  | 6 => 0x495a78893849677827385667253438471423273603121625586769784756586736454756364745562536344514252334
  | _ => 0x697a78895869677847585667253438471423273603121625586769784756586736454756364745562536344514252334

private def offsetsBlock6 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x637476875263659841527687213274851043637421325263546565764354548732436576324365762154546532434354
  | 1 => 0x435476873243659821327687213276871043657621325465546565764354548732436576324365762154546532434354
  | 2 => 0x637476875263659841527687213276871043657621325465546565764354548732436576324365762154546532434354
  | 3 => 0x655432217665431087763221877632219865433287765443544343326554542176654332766543328754544376656554
  | 4 => 0x635232217463431085743221877652419865635287767463544343326554542176654332766543328754544376656554
  | 5 => 0x655432217665431087763221877652419865635287767463544343326554542176654332766543328754544376656554
  | 6 => 0x655432217665431087763221877654439865655487767665544343326554542176654332766543328754544376656554
  | _ => 0x8574524196854330a7963221877652419865633287765443746363528554744176656352968543328774544376656554

private def offsetsBlock7 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x8372524194834330a5943221877672619865835287767463746363528554744176656352968543328774544376656554
  | 1 => 0x8574524196854330a7963221877672619865835287767463746363528554744176656352968543328774544376656554
  | 2 => 0x8574524196854330a7963221877674639865855487767665746363528554744176656352968543328774544376656554
  | 3 => 0x637476875283659861727687213294a53043839441527283546565764354748732438596526365764174548552636374
  | 4 => 0x435476873263659841527687213296a73043859641527485546565764354748732438596526365764174548552636374
  | 5 => 0x637476875283659861727687213296a73043859641527485546565764354748732438596526365764174548552636374
  | 6 => 0x8394768772a36598819276874132b4a55043a3946152928374658576635494875243a596728365766194548572836374
  | _ => 0x8394768772a36598819276874132b6a75043a5966152948574658576635494875243a596728365766194548572836374

private def offsetsBlock8 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xa3b27483b4c16572c3d25463a798b0a1b687c192a596b2a39485a394a576b2839687a192b4c36574a5b2768394a38594
  | 1 => 0xa3b296a592c187b6a1b098a76354d2c37265c1b48374b2a39485a3948376b2a57465c3b492a1879683b276a594a38594
  | 2 => 0xc5d496a5d6e38794e5f47685a798b0a1b687c192a596b2a3b4a5c3b4c596d2a3b6a7c1b2d4e38594c5d296a3b4c3a5b4
  | 3 => 0xc3d296a5d4e18794e3f27685a798d0c1b687e1b2a596d2c3b4a5c3b4c596d2a3b6a7c1b2d4e38594c5d296a3b4c3a5b4
  | 4 => 0xc5d496a5d6e38794e5f47685a798d0c1b687e1b2a596d2c3b4a5c3b4c596d2a3b6a7c1b2d4e38594c5d296a3b4c3a5b4
  | 5 => 0xc3d296a5b2e187b6c1d098a78576f2e39487e1d4a596d2c3b4a5c3b4a396d2c59485e3d4b2c1a7b6a3d296c5b4c3a5b4
  | 6 => 0xa3b296a592c187b6a1b098a78576f4e59487e3d6a596d4c5b4a5c3b4a396d2c59485e3d4b2c1a7b6a3d296c5b4c3a5b4
  | _ => 0xc3d296a5b2e187b6c1d098a78576f4e59487e3d6a596d4c5b4a5c3b4a396d2c59485e3d4b2c1a7b6a3d296c5b4c3a5b4

private def offsetsBlock9 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x7a6b897a695a78695849675836452736253416251423051469785a695867495847563847473856473627453625163425
  | 1 => 0x5a4b897a493a78693829675836452938253418271423071669785a695867495847563847473856473627453625163425
  | 2 => 0x7a6b897a695a78695849675836452938253418271423071669785a695867495847563847473856473627453625163425
  | 3 => 0x78674534895834237a692312786725146956360358472514675656457845473467563625695834235847451447363625
  | 4 => 0x78674534895834237a692312786727166956380558472716675656457845473467563625695834235847451447363625
  | 5 => 0x7a6967568b5856457a694534786725146756360356452514695858477a47473669583625695836255847471447363625
  | 6 => 0x364767782536568914256778122347580134364712232536455656673445457823345667233456671245455623343445
  | _ => 0x344567782334568912236778122367780134566712234556455656673445457823345667233456671245455623343445

private def offsetsBlock10 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x364767782536568914256778122367780134566712234556455656673445457823345667233456671245455623343445
  | 1 => 0x564523126756340178672312786723128956342378674534453434235645451267563423675634237845453467565645
  | 2 => 0x362523124736340158472312786725148956362578674736453434235645451267563423675634237845453467565645
  | 3 => 0x564523126756340178672312786725148956362578674736453434235645451267563423675634237845453467565645
  | 4 => 0x58472514695834037a692312786725148956362378674534473636255845471467563625695834237847453467565645
  | 5 => 0x38272514493834035a492312786727168956382578674736473636255845471467563625695834237847453467565645
  | 6 => 0x58472514695834037a692312786727168956382578674736473636255845471467563625695834237847453467565645
  | _ => 0x524121106352322174634332766563528776746398878574433232215443433265545443655454437665655487767665

private def offsetsBlock11 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x322121104332322154434332766565548776766598878776433232215443433265545443655454437665655487767665
  | 1 => 0x524121106352322174634332766565548776766598878776433232215443433265545443655454437665655487767665
  | 2 => 0x72838596619276a7708187983243a3b4415492a5526383946374748552658396435494a5617276875283659663747485
  | 3 => 0x52638596417276a7506187983243a5b6415494a7526385966374748552658396435494a5617276875283659663747485
  | 4 => 0x72838596619276a7708187983243a5b6415494a7526385966374748552658396435494a5617276875283659663747485
  | 5 => 0x92a3859681b276a790a187985243c3b46154b2a57263a394837494857265a3966354b4a58192768772a3659683947485
  | 6 => 0x92a3859681b276a790a187985243c5b66154b4a77263a596837494857265a3966354b4a58192768772a3659683947485
  | _ => 0x52612130637232417483435276658372877694839887a594433252415443635265547463657454637685657487967685

private def offsetsBlock12 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x32412130435232415463435276658574877696859887a796433252415443635265547463657454637685657487967685
  | 1 => 0x52612130637232417483435276658574877696859887a796433252415443635265547463657454637685657487967685
  | 2 => 0x728141508392326194a343527665a3928776b4839887a5946352726174438372655494838594546376a5657487967685
  | 3 => 0x728141508392326194a343527665a5948776b6859887a7966352726174438372655494838594546376a5657487967685
  | 4 => 0x72838596619276a7708187985465c5d66376b4c77485a5b6839494a57285a3b66374b4c5819296a772a385b6839494a5
  | 5 => 0x92a3859681b276a790a187987465e5d68376d4c79485c5b6a394b4a59285c3b68374d4c5a1b296a792c385b6a3b494a5
  | 6 => 0x92a16372a3b05483b2c165749687c1b2a598d2a3b6a7c3b4837492839465a1948576b2a3a3b2768594c38794a5b496a5
  | _ => 0xb2c18594c3d076a5d2e187969687e1d2a598f2c3b6a7e3d4a394b2a3b485c1b4a596d2c3c3d296a5b4e3a7b4c5d4b6c5

private def offsetsBlock13 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x92a18594a3b076a5b2c187969687e3d4a598f4c5b6a7e5d6a394b2a3b485c1b4a596d2c3c3d296a5b4e3a7b4c5d4b6c5
  | 1 => 0xb2c18594c3d076a5d2e187969687e3d4a598f4c5b6a7e5d6a394b2a3b485c1b4a596d2c3c3d296a5b4e3a7b4c5d4b6c5
  | 2 => 0x8b7c78697a6b6758695a56476756382756452716453416057a696b5a69585a4958474938584947384738362736272516
  | 3 => 0x695836257a4945146b5a3423897816057a672714695836255847473669563825786727165a4945346938562558474736
  | 4 => 0x493836255a2945144b3a3423897818077a672916695838275847473669563825786727165a4945346938562558474736
  | 5 => 0x695836257a4945146b5a3423897818077a672916695838275847473669563825786727165a4945346938562558474736
  | 6 => 0x251412013625231247363423675636257867473689785847342323124534342356454534564545346756564578676756
  | _ => 0x231212013423231245343423675656457867675689787867342323124534342356454534564545346756564578676756

private def offsetsBlock14 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x251412013625231247363423675656457867675689787867342323124534342356454534564545346756564578676756
  | 1 => 0x213254651043657621327687213276873243659843547687324343542154546532436576324365764354548754656576
  | 2 => 0x415274853063659641527687213296a73243859843547687526363744154748532438596526365764374548754656576
  | 3 => 0x415254653063657641527687435496a7546585b8657696a752636374417474855263859652638596637474a774858596
  | 4 => 0x6172748550836596617276874354b6c75465a5b8657696a772838394617494a55263a5b672838596639474a774858596
  | 5 => 0x8192748570a36596819276876354d6c77465c5b88576b6a79283a3948174b4a57263c5b692a3859683b474a794a58596
  | 6 => 0x617032417281435283925463857692839687a394a798b4a5524361526354726374658374748365748594768596a58796
  | _ => 0x415032415261435263725463857694859687a596a798b6a7524361526354726374658374748365748594768596a58796

private def offsetsBlock15 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x617032417281435283925463857694859687a596a798b6a7524361526354726374658374748365748594768596a58796
  | 1 => 0x8190526192a14372a3b254638576b2a39687c394a798b4a572638172835492837465a39494a3657485b4768596a58796
  | 2 => 0x8190526192a14372a3b254638576b4a59687c596a798b6a772638172835492837465a39494a3657485b4768596a58796
  | 3 => 0x6170546372816574839276858576b4a59687c5b6a798d6c772638172837492839485a39494a38594a5b496a5b6c5a7b6
  | 4 => 0x8190748392a16594a3b276858576d4c59687e5b6a798d6c79283a192a374b2a39485c3b4b4c38594a5d496a5b6c5a7b6
  | 5 => 0x5a4b897a493c78693a2b675836452b3a27341a291625091869785a6958674b5847563a49493a56473829453827183627
  | 6 => 0x7c6d897a6b5c78695a4b67585867293847561827364507166b7a5c6b5a694b5a49583a49493a58493829473827183627
  | _ => 0x7a6967568b5a56457c6b4534786727166956380558472716695858477a474936695838276b5a36255a49471649383827

private def offsetsBlock16 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3647677825385689162767781223495a0334384914252738455656673445477823345869253656671447455825363647
  | 1 => 0x3445677823365689142567781223697a0334586914254758455656673445477823345869253656671447455825363647
  | 2 => 0x3647677825385689162767781223697a0334586914254758455656673445477823345869253656671447455825363647
  | 3 => 0x38496778273a56891829677814234b5a05343a4916252938475658673645497825345a69273856671649455827383647
  | 4 => 0x38496778273a56891829677814236b7a05345a6916254958475658673645497825345a69273856671649455827383647
  | 5 => 0x122345560134566712236778122367782334568934456778233434451245455623345667233456673445457845565667
  | 6 => 0x1425475803365669142567781223697a2334588934456778253636471445475823345869253656673447457845565667
  | _ => 0x102121322132324332434354546565766576768776878798213232433243435443545465435454655465657665767687

private def offsetsBlock17 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x30412132415232435263435474658576857696879687a798413252435243635463547465637454657485657685967687
  | 1 => 0x30414354415254655263657654658596657696a77687a7b84152526352636374637474856374748574858596859696a7
  | 2 => 0x5061435461725465728365767465a5968576b6a79687c7b86152726372638374837494858394748594a58596a5b696a7
  | 3 => 0x8b7c78697a6d67586b5c564767563a2958452918473618077a696b5a69585c4958474b3a5a4b4738493a362938292718
  | 4 => 0x8b7c78697a6d67586b5c564767563c2b58452b1a47361a097a696b5a69585c4958474b3a5a4b4738493a362938292718
  | 5 => 0x4b3c7a6b3a2d895a2b1c786947561c2b38450b3a27361a295a694b5a49783c4958672b3a3a2b6758491a564938294738
  | 6 => 0x493a36275a2b45164b3c342589781a097a672b1869583a295847493869563a27786729185a4b4536693a562758494738
  | _ => 0x6b5a58477c4b67366d5c5645897818077a672916695838275a4949386b583a277a6929185c4b47366b3a58275a494938

private def offsetsBlock18 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x273858691629677a0718788923343a4b1445295a2536384936474758255638693445495a162767782538566936474758
  | 1 => 0x253658691427677a0516788923345a6b1445497a2536586936474758255638693445495a162767782538566936474758
  | 2 => 0x273858691629677a0718788923345a6b1445497a2536586936474758255638693445495a162767782538566936474758
  | 3 => 0x293a5869182b677a091a788925343c4b16452b5a27363a493847495827563a6936454b5a18296778273a566938494758
  | 4 => 0x293a5869182b677a091a788925345c6b16454b7a27365a693847495827563a6936454b5a18296778273a566938494758
  | 5 => 0x251612033627231447383425675638277867493889785a49342325144534362556454736564745366758564778696758
  | 6 => 0x231412033425231445363425675658477867695889787a69342325144534362556454736564745366758564778696758
  | _ => 0x251612033627231447383425675658477867695889787a69342325144534362556454736564745366758564778696758

private def offsetsBlock19 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2718140538292316493a342567563a2978674b3889785a4936252716473438275645493858494536675a564778696758
  | 1 => 0x2718140538292316493a342567565a4978676b5889787a6936252716473438275645493858494536675a564778696758
  | 2 => 0x11212231223233423343445455656675667677867787889122323342334344534454556344545564556566756676778
  | 3 => 0x31412231425233425363445475658675867697869787a89142325342534364536454756364745564758566758696778
  | 4 => 0x7c6d897a6b5e78695c4d675858672b3a49561a29384709186b7a5c6b5a694d5a49583c4b4b3c58493a2b473a291a3829
  | 5 => 0x7c6d897a6b5e78695c4d675858672d3c49561c2b38470b1a6b7a5c6b5a694d5a49583c4b4b3c58493a2b473a291a3829
  | 6 => 0x3a2b47384b1c56273c2d45367a890b1a6b781c295a692b3a49583a495a672b3869781a294b3c56475a2b6738493a5849
  | _ => 0x3a2b695a291c786b1a0b897a36452d3c27561c4b38472b3a49583a4938672b5a47563c4b291a7869382b675a493a5849

private def offsetsBlock20 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1425455603365667142567783445697a4556588b5667697a253636471447475825365869253658693647477a47585869
  | 1 => 0x16274758053856691627677834456b7c45565a8b5667697a273838491647495a25365a6b273858693649477a47585869
  | 2 => 0x18294758073a56691829677836456d7c47565c8b58676b7a29383a4918474b5a27365c6b293a5869384b477a495a5869
  | 3 => 0x1607231427183425382945365867293869783a497a894b5a2534162536452736475638474738564758496758695a7869
  | 4 => 0x1405231425163425362745365867495869785a697a896b7a2534162536452736475638474738564758496758695a7869
  | 5 => 0x1607231427183425382945365867495869785a697a896b7a2534162536452736475638474738564758496758695a7869
  | 6 => 0x18092516291a34273a2b453658672b3a69783c497a894b5a273618273845293847563a49493a5647584b6758695a7869
  | _ => 0x18092516291a34273a2b453658674b5a69785c697a896b7a273618273845293847563a49493a5647584b6758695a7869

private def offsetsBlock21 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x6d5e7a6b5c4f895a4d3e786969781c2b5a670b3a49581a295c6b4d5c4b7a3e4b5a692d3c3c2d695a4b1c584b3a2b493a
  | 1 => 0x4d3e7a6b3c2f895a2d1e786969781e2d5a670d3c49581c2b5c6b4d5c4b7a3e4b5a692d3c3c2d695a4b1c584b3a2b493a
  | 2 => 0x6d5e7a6b5c4f895a4d3e786969781e2d5a670d3c49581c2b5c6b4d5c4b7a3e4b5a692d3c3c2d695a4b1c584b3a2b493a
  | 3 => 0x6b5c58497c4d67386d5e564789781a097a672b1869583a295a494b3a6b583c297a692b1a5c4d47386b3c58295a4b493a
  | 4 => 0x6b5c58497c4d67386d5e564789781c0b7a672d1a69583c2b5a494b3a6b583c297a692b1a5c4d47386b3c58295a4b493a
  | 5 => 0x273858691629677a0718788945565c6d36674b7c47585a6b3849495a27583a6b36474b5c1829697a273a586b3849495a
  | 6 => 0x293a5869182b677a091a788947565e6d38674d7c49585c6b3a494b5a29583c6b38474d5c1a2b697a293c586b3a4b495a
  | _ => 0x291a36273a0b45382b1c564769781c2b5a892d3a6b7a3c4b3847293849561a4958672b3a3a2b6758493c78495a4b695a

private def offsetsBlock22 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x31434451425455625365667455658695667697a67787a8b14252536253636473647475836474758475858695869697a
  | 1 => 0x5163445162745562738566747565a6958676b7a69787c8b16252736273638473847495838494758495a58695a6b697a
  | 2 => 0x5c4d695a6d3e78495e4f67587a890b1a6b781c295a692b3a4b5a3c4b5c692d3a6b7a1c2b4d3e58495c2d693a4b3c5a4b
  | 3 => 0x3c2d695a4d1e78493e2f67587a890d1c6b781e2b5a692d3c4b5a3c4b5c692d3a6b7a1c2b4d3e58495c2d693a4b3c5a4b
  | 4 => 0x5c4d695a6d3e78495e4f67587a890d1c6b781e2b5a692d3c4b5a3c4b5c692d3a6b7a1c2b4d3e58495c2d693a4b3c5a4b
  | 5 => 0x3c2d695a2b1e786b1c0d897a58672f3e49781e4d5a692d3c4b5a3c4b3a692d5c49583e4d2b1c7a6b3a2d695c4b3c5a4b
  | 6 => 0x3a2b695a291c786b1a0b897a58674f5e49783e6d5a694d5c4b5a3c4b3a692d5c49583e4d2b1c7a6b3a2d695c4b3c5a4b
  | _ => 0x3c2d695a2b1e786b1c0d897a58674f5e49783e6d5a694d5c4b5a3c4b3a692d5c49583e4d2b1c7a6b3a2d695c4b3c5a4b

private def offsetsBlock23 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x16074536271856473829675858674b5a69785c6b7a896d7c273618273847293849583a49493a58495a4b695a6b5c7a6b
  | 1 => 0x18094738291a56493a2b675858674d5c69785e6b7a896d7c29381a293a472b3a49583c4b4b3c58495a4d695a6b5c7a6b
  | 2 => 0x2b1c58493c0d675a2d1e786969781e2d5a892f3c6b7a3e4d3a492b3a4b581c4b5a692d3c3c2d695a4b3e7a4b5c4d6b5c
  | 3 => 0x291a58493a0b675a2b1c786969783e4d5a894f5c6b7a5e6d3a492b3a4b581c4b5a692d3c3c2d695a4b3e7a4b5c4d6b5c
  | 4 => 0x2b1c58493c0d675a2d1e786969783e4d5a894f5c6b7a5e6d3a492b3a4b581c4b5a692d3c3c2d695a4b3e7a4b5c4d6b5c
  | 5 => 0
  | 6 => 0
  | _ => 0

def offsetsTree8_0 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock0 n
  | 1 => offsetsBlock1 n
  | 2 => offsetsBlock2 n
  | 3 => offsetsBlock3 n
  | 4 => offsetsBlock4 n
  | 5 => offsetsBlock5 n
  | 6 => offsetsBlock6 n
  | _ => offsetsBlock7 n

def offsetsTree8_1 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock8 n
  | 1 => offsetsBlock9 n
  | 2 => offsetsBlock10 n
  | 3 => offsetsBlock11 n
  | 4 => offsetsBlock12 n
  | 5 => offsetsBlock13 n
  | 6 => offsetsBlock14 n
  | _ => offsetsBlock15 n

def offsetsTree8_2 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock16 n
  | 1 => offsetsBlock17 n
  | 2 => offsetsBlock18 n
  | 3 => offsetsBlock19 n
  | 4 => offsetsBlock20 n
  | 5 => offsetsBlock21 n
  | 6 => offsetsBlock22 n
  | _ => offsetsBlock23 n

def offsets (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => offsetsTree8_0 n
  | 1 => offsetsTree8_1 n
  | 2 => offsetsTree8_2 n
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock1 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x189ec0006189000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock2 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x18da00000000000189cc0000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0x644600018d900000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock4 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x2c3dd78a000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock5 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x2cb40000000161d00000000000000000000000000000000000000000000000000000
  | 2 => 0x5a46000165900000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock8 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x283e4e7b9f1200000000000000000000000000000000000000000000000000000000
  | 1 => 0x28b40000000141cc0000000000000000000000000000000000000000000000000000
  | 2 => 0x504600013d900000000000000000000000000000000000000000000000000000
  | 3 => 0xa48d45940000000000000000000000000000000000000000000000000000
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock11 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x253d8000931200000000000000000000000000000000000000000000000000000000
  | 1 => 0x467c8b1400000000000000000000000000000000000000000000000000000000
  | 2 => 0x25b44768000119d25398000000000000000000000000000000000000000000000000
  | 3 => 0x908d1d940000000000000000000000000000000000000000000000000000
  | 4 => 0x988c00025b20000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock13 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x139dc0004d87000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock14 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x407b7f1400000000000000000000000000000000000000000000000000000000
  | 2 => 0x3f6878f8f9cc0000000000000000000000000000000000000000000000000000
  | 3 => 0x41687c8cf59603a0000000000000000000000000000000000000000000000000
  | 4 => 0x13d9c0000000848d011a0b20000000139c40000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0x504500000000000000000013d6c0000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock16 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x223bc388000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock17 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x203b80007f0e00000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0x387c6cf6de240000000000000000000000000000000000000000000000000000
  | 3 => 0x39686ad0d1d5c398000000000000000000000000000000000000000000000000
  | 4 => 0x20b38000708cd919bb2000080e200000000000000000000000000000000000000000
  | 5 => 0x22b380000000e919cb28000000111c80000000000000000000000000000000000000
  | 6 => 0x4645848a0000000000082b7156c0000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock19 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x6276000000000004e7700000000000000000013268000000000017ac00000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock20 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x636600000000000000000000001e3bba77770e00000000000000000000005fa0000000000000000000000000000000
  | 1 => 0x36776b1000000000000000000000000000000000000000000000000000000000
  | 2 => 0x327b0000c6240000000000000000000000000000000000000000000000000000
  | 3 => 0x5cf8b6280000000000000000000000000000000000000000000000000000
  | 4 => 0x4f670000000000033695ed0b11973a3273000000000004d85000000000000000000000000000000
  | 5 => 0x1eb3b7670000c1197b280006ce4f1c40000000000000000000000000000000000000
  | 6 => 0x3c45708ad11c00033646eb6ed6c0000000000000000000000000000000000000
  | _ => 0x7c8a000000000000000f56c0000000000000000000000000000000000000

private def anchorRowsBlock21 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x141140000000000000000004f5b000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x19104000635a000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock22 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0xb0ec0000000000088ee0000000000000010a680000000000152c00000000000000000000000000000000000000

private def anchorRowsBlock23 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x141e653b000080eef1dc00000000000ea69f4d00008d6132c00000000000000000000000000000000000000
  | 1 => 0xb2cd45980000000000000000003277631000000000000000000026d055a0000000000000000000000000000000
  | 2 => 0x25b30000000000000002e7758eeb61c0000000000000023d00000000000000000000000000000000000
  | 3 => 0x50f69e280000000000000000000000000000000000000000000000000000
  | 4 => 0x82ce000000000004ed091f1339800000000001fc28000000000000000000000000000000000
  | 5 => 0x8acef59c0002f6752d299192b2a8745ce20001dc2c385000000000000000000000000000000
  | 6 => 0x33675c8aa91d42329645ab6c9c80000000000000000000000000000000000000
  | _ => 0x688ac11400000005eb6cd6c0000000000000000000000000000000000000

private def anchorRowsBlock24 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0xf914000000000000001ead8000000000000000000000000000000000
  | 2 => 0x119161228000000000020adc55b000000000000000000000000000000
  | 3 => 0
  | 4 => 0x988200025ad0000000000000000000000000000000000
  | 5 => 0x149068ae8000000000000000000000000000000000
  | 6 => 0x16904000595a000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock25 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x6357000000000004f5800000000000000000012e900000000000176e00000000000000000000000000000000000000
  | _ => 0xb2ae000000000008ab00000000000000010690000000000014ee00000000000000000000000000000000000000

private def anchorRowsBlock26 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x13d7c00000000000ed8000000000000e26c000000000012ac40000000000000000000000000000000000000
  | 1 => 0x233cc0760000d9dd93b80000000c269a4d000079610ac00000000000000000000000000000000000000
  | 2 => 0x6440b48141023b33f6670f2c9e173baa7750eea61d64d309a6960ee821d04ba1a95b7ab40000000000000000000000
  | 3 => 0x416672cc0000000000048ee8e2000000000000d681ed00000000000000000000000000000000000
  | 4 => 0xcd9c000000040f879ecfc480000000c6140000000000000000000000000000000000000
  | 5 => 0xdd9d7b3800042d275a0e3aa0730000b615ac28000000000000000000000000000000000
  | 6 => 0x50438c86f10d9b3ab674ace811cf231f6448e4a9c58c2b986852332440000000000000000000000
  | _ => 0x548a9915123a1654ab6a56c0000000000000000000000000000000000000

private def anchorRowsBlock27 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb11400000000000ad6c0000000000000000000000000000000000000
  | 1 => 0xd11582280000000bd6d9ad8000000000000000000000000000000000
  | 2 => 0xf48dc22b4450000cd71badbc3c000000000000000000000000000000
  | 3 => 0x11c8c00000007482e57400000008c6200000000000000000000000000
  | 4 => 0x1448c0000000848301060ad0000000140c40000000000000000000000
  | 5 => 0x121063ae8000000000000000000000000000000000
  | 6 => 0x1447c000503b000000000000000000000000000000
  | _ => 0x16c7c0000000b46000000000000000000000000000

private def anchorRowsBlock28 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1947c0000000000190c00000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock29 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1455e5ab800082b0f56000000000000e691ed200008b712ee00000000000000000000000000000000000000
  | 1 => 0x23abc1570000dd619ac00000000be919d20000777106e00000000000000000000000000000000000000
  | 2 => 0x3d626ebe00016b0296000009a6d54d80006562e2c40000000000000000000000000000000000000
  | 3 => 0x149024203e406accb9e543c247740ee7e2114d269a5560c681cd0c2ad995a00000000000000000000000000
  | 4 => 0x262042407080bd993b3207a38ee69dcdc39e9a4740ae819d0bcad8d5a00000000000000000000000000
  | 5 => 0x14b3a167000059f0ac500003f0a9e140000000000000000000000000000000000000
  | 6 => 0x8486e10d721a5673ace5da4a23167438e28e155c334917d2200000000000000000000000000
  | _ => 0xf90da21aa4342ce7114c23976536b681c93c33091752200000000000000000000000000

private def anchorRowsBlock30 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x8914f2280003ab6856c0000000000000000000000000000000000000
  | 1 => 0xac8d322a24542bc956d51e0000000000000000000000000000000000
  | 2 => 0xd48d791aa455082a57171e3431000000000000000000000000000000
  | 3 => 0xfc8dc9180006082bd7400038317c6200000000000000000000000000
  | 4 => 0x21918000723ed905c1d8000846200000000000000000000000000
  | 5 => 0x863efc7df1f4230000000000000000000000000000000
  | 6 => 0x9a3f247c0004830986000000000000000000000000000
  | _ => 0x14c7c0000000a46000000000000000000000000000

private def anchorRowsBlock31 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x139bc0004ba4000000000000000000000000000000000000000000000000000000000000
  | _ => 0x2237c296000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock32 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x643400000000000000000000001e37ba6f734800000000000000000000005cbb000000000000000000000000000000
  | 1 => 0xb47148d0000000000000000000326f612c000000000000000000255dd2bb000000000000000000000000000000
  | 2 => 0x651db63b447641c403472aecd657ac2b5850de9e915d22fa46770e6e605dc9b6a76d76d80000000000000000000000
  | 3 => 0x14c7648ebf1d6c70bd5d4aca55842b07a590d225a45370bee5bdb41b6976c00000000000000000000000000
  | 4 => 0x41206e40b4812b11f6136c05d80c4d9c9b41629e898573aae000000000000000000000000000000
  | 5 => 0x7480c1013201d662cf449dc8c4149a33408685556b4ad000000000000000000000000000000
  | 6 => 0xd10d521a0432ece3da463e0e732b0a7619348b091000000000000000000000000000000
  | _ => 0x1821a64338864d9c7238d6524e46619148ac91000000000000000000000000000000

private def anchorRowsBlock33 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2c434486648ca22904726b660f0fc0a891000000000000000000000000000000
  | 1 => 0x1f21b44356468c8ce9198452ebc70f1118a94f6302ea440000000000000000000000
  | 2 => 0x1410e321bd236a46b48d391a1233c8280f5318ac31669eed3e1c0cc91000000000000000
  | 3 => 0x47237e460001891ab234e3e98f951930310000f53e2a78000000000000000000
  | 4 => 0x5123000000000003523623eb8398183432000000000004f4f000000000000000
  | 5 => 0x763ee039b8cba30000000000000000000000000000000
  | 6 => 0x1083a0054115000000000000000000000000000000
  | _ => 0x25054919000000000000000000000000000000

private def anchorRowsBlock34 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2a05520aa62a00000000000000000000000000
  | 1 => 0x5c0ab63200000000000000000000000000
  | 2 => 0x660a000194540000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock35 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x203780007b4800000000000000000000000000000000000000000000000000000000
  | 1 => 0x366f692c00000000000000000000000000000000000000000000000000000000
  | 2 => 0x261a0000000000000002e6f58deae9000000000000000225d8000000000000000000000000000000000
  | 3 => 0x423874680000000000048de8a5800000000000caedd5d8000000000000000000000000000000000
  | 4 => 0x268ec31d723ac0e141a21593ab069bccd21da44372a2ed8db3bb68b6c00000000000000000000000000
  | 5 => 0x763ac47538e9e382eb24d6084b13a42f727ed94db33b6000000000000000000000000000000
  | 6 => 0x14901f202a40358c4b00a9b1f4462b91570000000000000000000000000000000000
  | _ => 0x22433086390c2b48475170c5244f488000000000000000000000000000000000

private def anchorRowsBlock36 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3c86510c591864714784604d488000000000000000000000000000000000
  | 1 => 0x30434c86748ca918f231c7e50c4da7a381592200000000000000000000000000
  | 2 => 0x2121b8435e469c8cf9199232c1c60c8f18a54f5a9ed605f488000000000000000000
  | 3 => 0x7246c48c0002323401c7c6511900005e9edd3c0000000000000000000000
  | 4 => 0x864600000000000541ca02948a8000000000020a78000000000000000000
  | 5 => 0xc82988c8000000000000000000000000000000000
  | 6 => 0xf029d053b15000000000000000000000000000000
  | _ => 0x22054319000000000000000000000000000000

private def anchorRowsBlock37 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x270500009a2a00000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock38 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x32700000be940000000000000000000000000000000000000000000000000000
  | 3 => 0x50e09a5c0000000000000000000000000000000000000000000000000000
  | 4 => 0xd0d4000000040e079c0ed280000000b2f00000000000000000000000000000000000000
  | 5 => 0x151ca235000059c0a4b800035788af00000000000000000000000000000000000000
  | 6 => 0xd47958f211e307240d86380ba7217866dd1dbadb7000000000000000000000000000000
  | _ => 0x231e323c3c7831d02990f6e46dcddb8000000000000000000000000000000000

private def anchorRowsBlock39 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x44983930001070832500000000000000000000000000000000000000
  | 1 => 0x4488611079208120e363540ac11e92000000000000000000000000000000
  | 2 => 0x344454888490c9212122016445cba81f504f04c2480000000000000000000000
  | 3 => 0xac91192000034166468000215052a000000000000000000000000000
  | 4 => 0xd49000000004816882d18b00000000cd400000000000000000000000
  | 5 => 0xb02d58d0000000000000000000000000000000000
  | 6 => 0xd82c0003516000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock41 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x253700008f4600000000000000000000000000000000000000000000000000000000
  | 1 => 0x406e7d2a00000000000000000000000000000000000000000000000000000000
  | 2 => 0x386e6cdcd68c0000000000000000000000000000000000000000000000000000
  | 3 => 0x5cdcb2540000000000000000000000000000000000000000000000000000
  | 4 => 0x8466000000000004ea491b91d3000000000001d5d0000000000000000000000000000000000
  | 5 => 0xe0dd819800042a67548d4c1caf0000a2e985d0000000000000000000000000000000000
  | 6 => 0x8638e47178e26373c665d4c9aa92af2d747ae93dab1b5776a00000000000000000000000000
  | _ => 0x188e271c3a3850dc6ab0a8e197456d4fdaa9b5000000000000000000000000000000

private def anchorRowsBlock42 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3e385470606054c095236d4bda8000000000000000000000000000000000
  | 1 => 0x4642648480809040c502df49cf9d9f000000000000000000000000000000
  | 2 => 0x524a7c94b8311051a0638bca171b83492600000000000000000000000000
  | 3 => 0x3a4260849c890089a0f2c125460c161e2b4a9cb601b480000000000000000000
  | 4 => 0x262142427244c489508a40f40127824f8a222c5056bd39ba73f80912000000000000
  | 5 => 0x8644ec8800000000000a02538c000000000001ca7414e000000000000000
  | 6 => 0x9a44000000000000000c825804b114000000000000000969c00000000000
  | _ => 0x1d04b918000000000000000000000000000000

private def anchorRowsBlock43 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x22048000862800000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x189b80005fa3000000000000000000000000000000000000000000000000000000000000
  | _ => 0x2c375695000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock44 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x28374e6e9b4600000000000000000000000000000000000000000000000000000000
  | 1 => 0x466e892a00000000000000000000000000000000000000000000000000000000
  | 2 => 0x3f5278dcee980000000000000000000000000000000000000000000000000000
  | 3 => 0x39526aa4ca61a578000000000000000000000000000000000000000000000000
  | 4 => 0x50330000000000033535ea4ad55557aeaf0000000000048ba000000000000000000000000000000
  | 5 => 0x8c6ef8cc0002f5152a6955514724af51740001b5d3eba000000000000000000000000000000
  | 6 => 0x511c8e38f471a1bac334aa27d58e361b9e3d7492e965d35b57f6b26d40000000000000000000000
  | _ => 0xfc71a8e2b1c446e6d50b36948e2b666ae91daadb56f6a00000000000000000000000000

private def anchorRowsBlock45 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2d1c463868309a58e6d1b664aa4ddaa5b5000000000000000000000000000000
  | 1 => 0x311c4e387830b040f1315183aa4b549fb5536a00000000000000000000000000
  | 2 => 0x352156428840d069304200e3d28abe9c8d4b3ebe7c0000000000000000000000
  | 3 => 0x3b216242a0410821b042e04509cba51d4946faae7dacf8000000000000000000
  | 4 => 0x41256e4abc19482a3053e066c0ce16a02f4c5cb0b99c1bc93000000000000000
  | 5 => 0x292148427e44e045907ac0f5012902518c262a5458c0adb15bd4e8b013a400000000
  | 6 => 0x1910ad21512292450845e07b60f6412b825604ad146054d0b1d15c02b8e9d3d3abc06090
  | _ => 0x5b22a6440000000000000000001b04b5180000000000000000001453aca70000

private def anchorRowsBlock46 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x652200000000000000000000002004be097e280000000000000000000000634e
  | 1 => 0x48098e3000000000000000000000000000
  | 2 => 0x5209000144500000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock47 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x28a90000000132bc0000000000000000000000000000000000000000000000000000
  | 2 => 0x25a9475200010abe3578000000000000000000000000000000000000000000000000
  | 3 => 0x41527aaaea39e578000000000000000000000000000000000000000000000000
  | 4 => 0x20a880006eaad1b19cf0000757400000000000000000000000000000000000000000
  | 5 => 0x1ea8b7510000b9b164700006174dae80000000000000000000000000000000000000
  | 6 => 0x33515aa8a1b5336259e4f66b2e80000000000000000000000000000000000000
  | _ => 0x52a891ad0369e8e3f668ecc0000000000000000000000000000000000000

private def anchorRowsBlock48 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x852ce3580002f666ecc0000000000000000000000000000000000000
  | 1 => 0x1f8e351c58189020e89974b25585aa4e54a4a95b6aded40000000000000000000000
  | 2 => 0x218e391c6018a021004191328524e74c54a0a95152c6d5dda8000000000000000000
  | 3 => 0xb0352068000340e609c0001f7d4d1a00000000000000000000000000
  | 4 => 0x2690c3217420c83558225044204781cea4214a4e92b5f5a46bd9f8f3e00000000000
  | 5 => 0x2990c9218020e4119822d0452049409113a5485294bd25aa4bb7d873f367c0000000
  | 6 => 0x10415d8280006206b40c0002a2d5c5a0001c173e2e000000000000000
  | _ => 0x1283e20780007412d82400000006854e0a8000422b905600000000000

private def anchorRowsBlock49 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1503e70780008813002400000000000f8aa1150000985748ac0000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock50 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x18d48000000000017abc0000000000000000000000000000000000000000000000000000
  | 1 => 0x2ca90000000152bc0000000000000000000000000000000000000000000000000000
  | 2 => 0x4f5500012e780000000000000000000000000000000000000000000000000000
  | 3 => 0x8cd912380000000000000000000000000000000000000000000000000000
  | 4 => 0x13d44000000080d8f9b1ecf0000000122e80000000000000000000000000000000000000
  | 5 => 0x22a880000000e1b1b4700000000fae80000000000000000000000000000000000000
  | 6 => 0x3b546cd6c9b40002f9e6366d6cc0000000000000000000000000000000000000
  | _ => 0x64d6b9ac00000005366b6cc0000000000000000000000000000000000000

private def anchorRowsBlock51 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xa9ac0000000000096cc0000000000000000000000000000000000000
  | 1 => 0xac4d2a5a06b39587ecd2548000000000000000000000000000000000
  | 2 => 0x1447238e3e0c6c10b821389a11336fe6aa9054a6a95d52daa5fdac9b5000000000000000
  | 3 => 0x7410c82000023133c5271a8ece80005552caa40000000000000000000000
  | 4 => 0xd8340000000480e881d0a400000000c2340000000000000000000000
  | 5 => 0x881af03400000000000a01d313800000000001bbebe8d000000000000000
  | 6 => 0x19486d90d210941b0c11e8237046604bc09603ab485e90cd29ca4bf498afb3236acfdf9f
  | _ => 0x12c1228200007604dc0800000006690dd2000041498e9200000000000

private def anchorRowsBlock52 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x14c1400000000000fc0c00000000000f0b40000000000140b80000000
  | 1 => 0x1703c000000000012024000000000000002315000000000002d158000
  | 2 => 0x1983c000000000014824000000000000000000502a00000000000642b
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock53 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x586c000156780000000000000000000000000000000000000000000000000000
  | 3 => 0xa0d93a380000000000000000000000000000000000000000000000000000
  | 4 => 0x94d800023cf0000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0x446b80d6000000000007766fecc0000000000000000000000000000000000000
  | _ => 0x78d6000000000000000decc0000000000000000000000000000000000000

private def anchorRowsBlock54 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0xcd2d73580000000a6cd6d98000000000000000000000000000000000
  | 2 => 0xd44d789a94b491e8ed1454aea9000000000000000000000000000000
  | 3 => 0x480880100001889ab134a9a8a2d2552aa90000e2a60548000000000000000000
  | 4 => 0x881000000000000505298a52bf000000000001e548000000000000000000
  | 5 => 0xb01d5138000000000000000000000000000000000
  | 6 => 0x9c1a000000000000000c81d803af48000000000000000911a00000000000
  | _ => 0x5c0da81a0000000000000000001b03b42700000000000000000013df6b468000

private def anchorRowsBlock55 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1541278200008a05040800000000000f5220a40000969345240000000
  | 1 => 0x174100000000000124080000000000000022a4000000000002ca48000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock56 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x626c00017e780000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x4e6b000000000000000000126cc0000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock57 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0xf1ac000000000000001bd98000000000000000000000000000000000
  | 2 => 0xf44dba5b26b0000b6d18d9b6a9000000000000000000000000000000
  | 3 => 0xfc4dc8980005afeaaac00032a9715200000000000000000000000000
  | 4 => 0x52080000000000035135e9ab0a55ce2eaa000000000004aa9000000000000000
  | 5 => 0xc0a57350000000000000000000000000000000000
  | 6 => 0xd81c0003348000000000000000000000000000000
  | _ => 0x1d03b827000000000000000000000000000000

private def anchorRowsBlock58 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x660d00000000000000000000002003be077a900000000000000000000000608d
  | 1 => 0
  | 2 => 0x19c10000000000014c080000000000000000004f48000000000006349
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock60 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x1152e035800000000001dd9bfb3000000000000000000000000000000
  | 3 => 0x11c4c00000006d1ed2ac0000000815200000000000000000000000000
  | 4 => 0x218980006e9acdfd9540000795200000000000000000000000000
  | 5 => 0x729ad8a5a35359c000000000000000000000000000000
  | 6 => 0xe8a5c14b77e000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock61 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x22038000829000000000000000000000000000
  | 1 => 0x48078c4e00000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock63 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x139ac00000000000000000049b3000000000000000000000000000000
  | 3 => 0
  | 4 => 0x1444c00000007efef23ddd9000000012aa40000000000000000000000
  | 5 => 0x829af535d45bca8000000000000000000000000000000
  | 6 => 0x100a5f14bd7e000000000000000000000000000000
  | _ => 0x2114c06a000000000000000000000000000000

private def anchorRowsBlock64 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x520700013d200000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock66 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x911e00022d90000000000000000000000000000000000
  | 5 => 0x115fe1558000000000000000000000000000000000
  | 6 => 0x969b1d34000439c8d5000000000000000000000000000
  | _ => 0x2414c66a000000000000000000000000000000

private def anchorRowsBlock67 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2614800092fc00000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock69 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0x13a3e6558000000000000000000000000000000000
  | 6 => 0x13d340004aa8000000000000000000000000000000
  | _ => 0x1453400000009b3800000000000000000000000000

private def anchorRowsBlock70 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2914d0299efc00000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock72 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x15dfc00053b2000000000000000000000000000000
  | _ => 0x165340000000a95000000000000000000000000000

private def anchorRowsBlock73 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x5a29b0d400000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock75 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x1823c0005db2000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock76 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x18d34000000000017aa00000000000000000000000
  | 1 => 0
  | 2 => 0x6429000185f80000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def anchorRowsTree8_0 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => 0
  | 1 => anchorRowsBlock1 n
  | 2 => anchorRowsBlock2 n
  | 3 => 0
  | 4 => anchorRowsBlock4 n
  | 5 => anchorRowsBlock5 n
  | 6 => 0
  | _ => 0

def anchorRowsTree8_1 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock8 n
  | 1 => 0
  | 2 => 0
  | 3 => anchorRowsBlock11 n
  | 4 => 0
  | 5 => anchorRowsBlock13 n
  | 6 => anchorRowsBlock14 n
  | _ => 0

def anchorRowsTree8_2 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock16 n
  | 1 => anchorRowsBlock17 n
  | 2 => 0
  | 3 => anchorRowsBlock19 n
  | 4 => anchorRowsBlock20 n
  | 5 => anchorRowsBlock21 n
  | 6 => anchorRowsBlock22 n
  | _ => anchorRowsBlock23 n

def anchorRowsTree8_3 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock24 n
  | 1 => anchorRowsBlock25 n
  | 2 => anchorRowsBlock26 n
  | 3 => anchorRowsBlock27 n
  | 4 => anchorRowsBlock28 n
  | 5 => anchorRowsBlock29 n
  | 6 => anchorRowsBlock30 n
  | _ => anchorRowsBlock31 n

def anchorRowsTree8_4 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock32 n
  | 1 => anchorRowsBlock33 n
  | 2 => anchorRowsBlock34 n
  | 3 => anchorRowsBlock35 n
  | 4 => anchorRowsBlock36 n
  | 5 => anchorRowsBlock37 n
  | 6 => anchorRowsBlock38 n
  | _ => anchorRowsBlock39 n

def anchorRowsTree8_5 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => 0
  | 1 => anchorRowsBlock41 n
  | 2 => anchorRowsBlock42 n
  | 3 => anchorRowsBlock43 n
  | 4 => anchorRowsBlock44 n
  | 5 => anchorRowsBlock45 n
  | 6 => anchorRowsBlock46 n
  | _ => anchorRowsBlock47 n

def anchorRowsTree8_6 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock48 n
  | 1 => anchorRowsBlock49 n
  | 2 => anchorRowsBlock50 n
  | 3 => anchorRowsBlock51 n
  | 4 => anchorRowsBlock52 n
  | 5 => anchorRowsBlock53 n
  | 6 => anchorRowsBlock54 n
  | _ => anchorRowsBlock55 n

def anchorRowsTree8_7 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock56 n
  | 1 => anchorRowsBlock57 n
  | 2 => anchorRowsBlock58 n
  | 3 => 0
  | 4 => anchorRowsBlock60 n
  | 5 => anchorRowsBlock61 n
  | 6 => 0
  | _ => anchorRowsBlock63 n

def anchorRowsTree8_8 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock64 n
  | 1 => 0
  | 2 => anchorRowsBlock66 n
  | 3 => anchorRowsBlock67 n
  | 4 => 0
  | 5 => anchorRowsBlock69 n
  | 6 => anchorRowsBlock70 n
  | _ => 0

def anchorRowsTree8_9 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock72 n
  | 1 => anchorRowsBlock73 n
  | 2 => 0
  | 3 => anchorRowsBlock75 n
  | 4 => anchorRowsBlock76 n
  | 5 => 0
  | 6 => 0
  | _ => 0

def anchorRowsTree64_0 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => anchorRowsTree8_0 n
  | 1 => anchorRowsTree8_1 n
  | 2 => anchorRowsTree8_2 n
  | 3 => anchorRowsTree8_3 n
  | 4 => anchorRowsTree8_4 n
  | 5 => anchorRowsTree8_5 n
  | 6 => anchorRowsTree8_6 n
  | _ => anchorRowsTree8_7 n

def anchorRowsTree64_1 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => anchorRowsTree8_8 n
  | 1 => anchorRowsTree8_9 n
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def anchorRows (n : ℕ) : ℕ :=
  match (n / 512) % 8 with
  | 0 => anchorRowsTree64_0 n
  | 1 => anchorRowsTree64_1 n
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def anchorCode (p : Vec) : ℕ :=
  let r := (p.2.1+12).toNat + 25*(p.2.2+12).toNat
  ((anchorRows r) >>> (15*(p.1+12).toNat)) % 32768

def anchorDist (p : Vec) (s : Fin 96) : ℕ :=
  let code := anchorCode p
  (code >>> 8) + ((offsets (code % 256) >>> (4*s.val)) % 16)

def distance (p : Vec) (s : Fin 96) : ℕ :=
  let z := fold p
  z.2.1 + anchorDist z.1 s

end OpenMath.A033616.TscTable

/-!+# Finite recursive graph balls and distance shells

The graph may be infinite or disconnected.  The only graph-specific input is
a finite neighbor list, with a proof that its membership is exactly adjacency.
The definitions below are computable whenever vertex equality and the neighbor
lists are computable.
-/

namespace OpenMath.A299274.BallShell

variable {V : Type*} [DecidableEq V]

/- Closed balls obtained by repeatedly adding all neighbors. -/
def ball (neighbors : V → Finset V) (root : V) : ℕ → Finset V
  | 0 => {root}
  | n + 1 => ball neighbors root n ∪ (ball neighbors root n).biUnion neighbors

@[simp] theorem ball_zero (neighbors : V → Finset V) (root : V) :
    ball neighbors root 0 = {root} := rfl

@[simp] theorem ball_succ (neighbors : V → Finset V) (root : V) (n : ℕ) :
    ball neighbors root (n + 1) =
      ball neighbors root n ∪ (ball neighbors root n).biUnion neighbors := rfl

theorem ball_subset_succ (neighbors : V → Finset V) (root : V) (n : ℕ) :
    ball neighbors root n ⊆ ball neighbors root (n + 1) := by
  exact Finset.subset_union_left

theorem ball_mono (neighbors : V → Finset V) (root : V) :
    Monotone (ball neighbors root) :=
  monotone_nat_of_le_succ (ball_subset_succ neighbors root)

/- Uniqueness lets an independently defined recursive ball use this API. -/
theorem ball_eq_of_recursion (neighbors : V → Finset V) (root : V)
    (B : ℕ → Finset V) (hzero : B 0 = {root})
    (hsucc : ∀ n, B (n + 1) = B n ∪ (B n).biUnion neighbors) :
    B = ball neighbors root := by
  funext n
  induction n with
  | zero => exact hzero
  | succ n ih => rw [hsucc, ball_succ, ih]

/- Coordination sequence defined from successive finite-ball cardinalities. -/
def coordination (neighbors : V → Finset V) (root : V) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (ball neighbors root (n + 1)).card - (ball neighbors root n).card

variable {G : SimpleGraph V} {neighbors : V → Finset V}
  (neighbor_iff : ∀ v w, w ∈ neighbors v ↔ G.Adj v w)

include neighbor_iff

private theorem endpoint_mem_ball {root v : V} (p : G.Walk v root) :
    v ∈ ball neighbors root p.length := by
  induction p with
  | nil => simp
  | @cons u w root h p ih =>
    simp only [SimpleGraph.Walk.length_cons, ball_succ, Finset.mem_union,
      Finset.mem_biUnion]
    exact Or.inr ⟨w, ih, (neighbor_iff w u).mpr h.symm⟩

/- The executable recursive ball is the closed extended-distance ball.
Using `edist` keeps vertices in other connected components out of every ball. -/
theorem mem_ball_iff_edist_le (root v : V) (n : ℕ) :
    v ∈ ball neighbors root n ↔ G.edist root v ≤ (n : ℕ∞) := by
  constructor
  · induction n generalizing v with
    | zero =>
      intro hv
      have h : v = root := by simpa using hv
      subst v
      simp
    | succ n ih =>
      intro hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact (ih v hv).trans (by exact_mod_cast Nat.le_succ n)
      · obtain ⟨w, hw, hv⟩ := Finset.mem_biUnion.mp hv
        have hw' := ih w hw
        have he : G.edist w v = 1 := G.edist_eq_one_iff_adj.mpr ((neighbor_iff w v).mp hv)
        calc
          G.edist root v ≤ G.edist root w + G.edist w v := G.edist_triangle
          _ ≤ (n : ℕ∞) + 1 := by rw [he]; exact add_le_add hw' le_rfl
          _ = ((n + 1 : ℕ) : ℕ∞) := by simp
  · intro hv
    obtain ⟨k, hk, hkn⟩ := ENat.le_natCast_iff.mp hv
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk
    have hm : v ∈ ball neighbors root k := by
      simpa only [SimpleGraph.Walk.length_reverse, hp] using
        endpoint_mem_ball neighbor_iff p.reverse
    exact ball_mono neighbors root hkn hm

/- Set-valued form of `mem_ball_iff_edist_le`. -/
theorem coe_ball (root : V) (n : ℕ) :
    (ball neighbors root n : Set V) = {v | G.edist root v ≤ (n : ℕ∞)} := by
  ext v
  exact mem_ball_iff_edist_le neighbor_iff root v n

/- Successive closed balls differ by exactly the next distance sphere. -/
theorem coe_ball_sdiff (root : V) (n : ℕ) :
    ((ball neighbors root (n + 1) \ ball neighbors root n : Finset V) : Set V) =
      {v | G.edist root v = ((n + 1 : ℕ) : ℕ∞)} := by
  ext v
  simp only [Finset.mem_coe, Finset.mem_sdiff, Set.mem_ofPred_eq,
    mem_ball_iff_edist_le neighbor_iff]
  constructor
  · rintro ⟨hupper, hlower⟩
    obtain ⟨k, hk, hkn⟩ := ENat.le_natCast_iff.mp hupper
    have hnk : n < k := by
      by_contra h
      have hkn' : k ≤ n := Nat.le_of_not_gt h
      apply hlower
      rw [hk]
      exact_mod_cast hkn'
    have he : k = n + 1 := by omega
    simpa only [he] using hk
  · intro h
    rw [h]
    refine ⟨le_rfl, ?_⟩
    intro hle
    have hbad : n + 1 ≤ n := by exact_mod_cast hle
    omega

omit neighbor_iff [DecidableEq V] in
/- The distance-zero sphere is precisely the root, even for a disconnected graph. -/
theorem sphere_zero (root : V) :
    {v | G.edist root v = (0 : ℕ∞)} = ({root} : Set V) := by
  ext v
  change (G.edist root v = 0) ↔ v = root
  rw [SimpleGraph.edist_eq_zero_iff]
  exact eq_comm

/- The cardinality difference counts a distance sphere, not a ball. -/
theorem card_sub_eq_ncard_sphere_succ (root : V) (n : ℕ) :
    (ball neighbors root (n + 1)).card - (ball neighbors root n).card =
      Set.ncard {v | G.edist root v = ((n + 1 : ℕ) : ℕ∞)} := by
  calc
    (ball neighbors root (n + 1)).card - (ball neighbors root n).card =
        (ball neighbors root (n + 1) \ ball neighbors root n).card :=
      (Finset.card_sdiff_of_subset (ball_subset_succ neighbors root n)).symm
    _ = (((ball neighbors root (n + 1) \ ball neighbors root n : Finset V) : Set V)).ncard :=
      (Set.ncard_coe_finset _).symm
    _ = _ := by rw [coe_ball_sdiff neighbor_iff]

/- All layers, including the root layer at index zero. -/
theorem coordination_eq_ncard_sphere (root : V) (n : ℕ) :
    coordination neighbors root n = Set.ncard {v | G.edist root v = (n : ℕ∞)} := by
  cases n with
  | zero => rw [coordination, Nat.cast_zero, sphere_zero]; simp
  | succ n => exact card_sub_eq_ncard_sphere_succ neighbor_iff root n

/- Local finiteness alone makes every finite-radius closed ball finite. -/
theorem finite_closed_ball (root : V) (n : ℕ) :
    {v | G.edist root v ≤ (n : ℕ∞)}.Finite := by
  rw [← coe_ball neighbor_iff root n]
  exact Finset.finite_toSet _

/- In particular, `Set.ncard` in the coordination theorem counts a finite set. -/
theorem finite_sphere (root : V) (n : ℕ) :
    {v | G.edist root v = (n : ℕ∞)}.Finite := by
  apply (finite_closed_ball neighbor_iff root n).subset
  intro v hv
  exact le_of_eq hv

/- A caller's independently defined recursive balls have the same metric meaning. -/
theorem mem_recursive_ball_iff_edist_le (root : V) (B : ℕ → Finset V)
    (hzero : B 0 = {root})
    (hsucc : ∀ n, B (n + 1) = B n ∪ (B n).biUnion neighbors)
    (v : V) (n : ℕ) :
    v ∈ B n ↔ G.edist root v ≤ (n : ℕ∞) := by
  rw [ball_eq_of_recursion neighbors root B hzero hsucc]
  exact mem_ball_iff_edist_le neighbor_iff root v n

/- Direct adapter for any ball/cardinality sequence with the stated recursion.
No graph- or sequence-specific source definitions are imported. -/
theorem sequence_eq_ncard_sphere_of_recursion (root : V)
    (B : ℕ → Finset V) (a : ℕ → ℕ)
    (hball_zero : B 0 = {root})
    (hball_succ : ∀ n, B (n + 1) = B n ∪ (B n).biUnion neighbors)
    (ha_zero : a 0 = 1)
    (ha_succ : ∀ n, a (n + 1) = (B (n + 1)).card - (B n).card)
    (n : ℕ) :
    a n = Set.ncard {v | G.edist root v = (n : ℕ∞)} := by
  have hB := ball_eq_of_recursion neighbors root B hball_zero hball_succ
  cases n with
  | zero => rw [ha_zero, Nat.cast_zero, sphere_zero]; simp
  | succ n =>
    rw [ha_succ, hB]
    exact card_sub_eq_ncard_sphere_succ neighbor_iff root n

/- Integer-valued version of the difference of successive ball cardinalities.
Ball monotonicity justifies casting the natural subtraction to integers. -/
theorem card_sub_int_eq_ncard_sphere_succ (root : V) (n : ℕ) :
    ((ball neighbors root (n + 1)).card : ℤ) - (ball neighbors root n).card =
      (Set.ncard {v | G.edist root v = ((n + 1 : ℕ) : ℕ∞)} : ℤ) := by
  calc
    ((ball neighbors root (n + 1)).card : ℤ) - (ball neighbors root n).card =
        (((ball neighbors root (n + 1)).card - (ball neighbors root n).card : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Finset.card_le_card (ball_subset_succ neighbors root n))]
    _ = _ := congrArg (fun k : ℕ => (k : ℤ))
      (card_sub_eq_ncard_sphere_succ neighbor_iff root n)

/- Direct adapter for an integer-valued coordination sequence, whose defining
recursion subtracts the two ball cardinalities after casting each to `ℤ`. -/
theorem sequence_int_eq_ncard_sphere_of_recursion (root : V)
    (B : ℕ → Finset V) (a : ℕ → ℤ)
    (hball_zero : B 0 = {root})
    (hball_succ : ∀ n, B (n + 1) = B n ∪ (B n).biUnion neighbors)
    (ha_zero : a 0 = 1)
    (ha_succ : ∀ n, a (n + 1) = ((B (n + 1)).card : ℤ) - (B n).card)
    (n : ℕ) :
    a n = (Set.ncard {v | G.edist root v = (n : ℕ∞)} : ℤ) := by
  have hB := ball_eq_of_recursion neighbors root B hball_zero hball_succ
  cases n with
  | zero => rw [ha_zero, Nat.cast_zero, sphere_zero]; simp
  | succ n =>
    rw [ha_succ, hB]
    exact card_sub_int_eq_ncard_sphere_succ neighbor_iff root n

end OpenMath.A299274.BallShell

/-! Exact addition of the twelve rational contributions from the TSC anchor charts. -/
namespace OpenMath.A033616.TscGeneratingFunction

open OpenMath.A299896.GeneratingFunction (Group Series applyFactors add mul trim factors
  poly series contribution geometricProduct poly_add poly_factors cancel_geometric
  poly_trim poly_mul coeff_poly)

def numerator : List ℤ := [1, 2, 3, 5, 7, 10, 14, 18, 21, 23, 24, 24, 24, 24, 23, 21, 18, 14, 10, 7, 5, 3, 2, 1]

def denominator : List ℤ := [1, -2, 2, -1, 0, 0, 1, -3, 4, -4, 2, 0, 0, -2, 4, -4, 3, -1, 0, 0, 1, -2, 2, -1]

def histogramGroups : List Group :=
  [([], List.replicate 0 0 ++ [1, 4, 9, 16, 25, 37, 53, 74, 99, 125, 151, 176, 200, 227, 262, 302, 340, 373, 398, 416, 440, 486, 555, 635, 715, 786, 835, 858, 862, 852, 839, 834, 831, 809, 757, 689, 624, 583, 594, 663, 759, 835, 858, 821, 733, 623, 532, 484, 479, 503, 538, 561, 547, 491, 412, 332, 264, 210, 163, 117, 74, 40, 18, 6, 1]),
   ([10], List.replicate 11 0 ++ [1, 5, 11, 17, 26, 41, 61, 84, 108, 127, 132, 122, 107, 96, 88, 84, 88, 101, 128, 175, 243, 325, 414, 505, 587, 650, 688, 692, 657, 600, 553, 529, 512, 488, 460, 432, 412, 417, 457, 521, 574, 587, 558, 500, 435, 382, 357, 375, 430, 494, 534, 529, 482, 409, 327, 254, 200, 158, 116, 74, 40, 18, 6, 1]),
   ([10, 14], List.replicate 36 0 ++ [1, 6, 16, 27, 36, 44, 55, 76, 110, 154, 202, 242, 261, 253, 221, 176, 130, 92, 68, 61, 69, 81, 89, 99, 122, 168, 240, 330, 423, 495, 522, 495, 423, 330, 240, 168, 121, 93, 73, 54, 32, 12, 2]),
   ([10, 14, 18], List.replicate 72 0 ++ [2, 12, 32, 54, 73, 93, 121, 168, 240, 330, 423, 495, 522, 495, 423, 330, 240, 168, 121, 93, 73, 54, 32, 12, 2]),
   ([10, 18], List.replicate 44 0 ++ [1, 5, 13, 28, 56, 94, 131, 171, 231, 314, 403, 475, 512, 500, 438, 355, 286, 240, 213, 203, 209, 233, 277, 343, 426, 501, 540, 534, 494, 441, 390, 357, 366, 420, 489, 534, 534, 492, 418, 327, 245, 189, 150, 111, 71, 39, 18, 6, 1]),
   ([10, 18, 24], List.replicate 92 0 ++ [1, 6, 18, 39, 71, 111, 150, 189, 245, 327, 416, 480, 502, 480, 416, 327, 245, 189, 150, 111, 71, 39, 18, 6, 1]),
   ([10, 24], List.replicate 57 0 ++ [1, 4, 10, 21, 37, 55, 75, 105, 149, 197, 234, 251, 246, 219, 178, 140, 114, 96, 79, 65, 63, 77, 105, 142, 189, 254, 337, 421, 480, 497, 470, 407, 327, 254, 200, 158, 116, 74, 40, 18, 6, 1]),
   ([14], List.replicate 18 0 ++ [1, 4, 7, 8, 8, 9, 12, 18, 31, 52, 75, 93, 102, 103, 101, 105, 126, 168, 223, 273, 301, 302, 280, 248, 226, 227, 253, 294, 330, 343, 327, 294, 266, 264, 303, 378, 463, 527, 546, 513, 437, 339, 246, 174, 125, 94, 73, 54, 32, 12, 2]),
   ([14, 18], List.replicate 53 0 ++ [2, 10, 22, 31, 37, 46, 63, 90, 129, 183, 244, 293, 316, 311, 288, 265, 264, 303, 378, 463, 527, 546, 513, 437, 339, 246, 174, 125, 94, 73, 54, 32, 12, 2]),
   ([18], List.replicate 25 0 ++ [1, 4, 9, 18, 33, 51, 69, 92, 127, 173, 221, 261, 287, 296, 293, 292, 306, 344, 409, 492, 573, 628, 644, 628, 597, 563, 525, 481, 439, 409, 403, 440, 529, 649, 757, 815, 807, 736, 629, 531, 473, 462, 488, 530, 560, 552, 501, 421, 332, 255, 199, 155, 112, 71, 39, 18, 6, 1]),
   ([18, 24], List.replicate 73 0 ++ [1, 5, 13, 25, 40, 56, 74, 100, 138, 184, 230, 269, 294, 299, 290, 285, 299, 337, 394, 457, 506, 520, 489, 419, 332, 255, 199, 155, 112, 71, 39, 18, 6, 1]),
   ([24], List.replicate 39 0 ++ [1, 3, 5, 7, 10, 18, 32, 49, 67, 84, 97, 101, 99, 103, 120, 150, 188, 227, 259, 277, 279, 267, 253, 254, 272, 294, 308, 312, 308, 296, 284, 286, 310, 354, 409, 465, 507, 515, 479, 410, 332, 264, 210, 163, 117, 74, 40, 18, 6, 1])]

def allLengths : List ℕ := [10, 14, 18, 24]

def multiplier : List ℤ := [1, 2, 2, 1, 0, 0, 0, 1, 2, 3, 3, 2, 1, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0, -1, -2, -2, -1, 0, 0, 0, -1, -2, -3, -3, -2, -1, 0, 0, 0, -1, -2, -2, -1]

private def tailFactors (ds : List ℕ) := allLengths.diff ds
private def clearedGroup (g : Group) := applyFactors (tailFactors g.1) g.2
private def cleared : List Group → List ℤ
  | [] => []
  | g :: t => add (clearedGroup g) (cleared t)

/- Clear all ray denominators simultaneously, including repeated ray weights. -/
private theorem clear_groups (gs : List Group) (hs : ∀ g ∈ gs,
    (g.1 ++ tailFactors g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d) :
    factors allLengths * series gs = poly (cleared gs) := by
  induction gs with
  | nil => simp [series, cleared, poly]
  | cons g t ih =>
    have hg := hs g (by simp)
    have ht := ih (fun z hz => hs z (by simp [hz]))
    have hfac : factors g.1 * factors (tailFactors g.1) = factors allLengths := by
      simpa [factors] using (hg.1.map (fun d : ℕ => 1 - (PowerSeries.X : Series)^d)).prod_eq
    change factors allLengths * (contribution g + series t) = poly (add (clearedGroup g) (cleared t))
    rw [mul_add, ht, poly_add, clearedGroup, poly_factors]
    congr 1
    rw [← hfac, contribution]
    calc
      _ = (factors g.1 * geometricProduct g.1) * (factors (tailFactors g.1) * poly g.2) := by ring
      _ = _ := by rw [cancel_geometric _ hg.2, one_mul]

private theorem lengths_valid : ∀ g ∈ histogramGroups,
    (g.1 ++ tailFactors g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d := by decide +kernel

theorem weights_positive (j : Fin histogramGroups.length) (d : ℕ)
    (hd : d ∈ (histogramGroups.get j).1) : 0 < d :=
  (lengths_valid _ (List.get_mem _ _)).2 d hd

private theorem check_denominator :
    trim (mul multiplier denominator) = trim (applyFactors allLengths [1]) := by decide +kernel

private theorem check_numerator :
    trim (cleared histogramGroups) = trim (mul multiplier numerator) := by
  decide +kernel

theorem histogram_identity : poly denominator * series histogramGroups =
    poly numerator := by
  have hd := congrArg poly check_denominator
  have hp := congrArg poly check_numerator
  simp only [poly_trim, poly_mul, poly_factors] at hd hp
  have hone : poly [1] = 1 := by simp [poly]
  rw [hone, mul_one] at hd
  have hm : poly multiplier ≠ 0 := by
    intro hz
    have hc := congrArg (PowerSeries.coeff (R := ℤ) 0) hz
    rw [coeff_poly] at hc
    norm_num [multiplier, List.getD] at hc
  apply mul_left_cancel₀ hm
  rw [← mul_assoc, hd, clear_groups _ lengths_valid, hp]

end OpenMath.A033616.TscGeneratingFunction

namespace OpenMath.A033616.Correspondence

open Tsc
open OMA.S_oeis_a033616 (a ball)
open PowerSeries

noncomputable def shell (n : ℕ) : ℕ :=
  Set.ncard {v : Vertex | graph.edist origin v = (n : ℕ∞)}

theorem a_eq_shell (n : ℕ) : a n = (shell n : ℤ) := by
  change a n = (Set.ncard {v : Vertex | graph.edist origin v = (n : ℕ∞)} : ℤ)
  rw [← sphere_ncard]
  exact OpenMath.A299274.BallShell.sequence_int_eq_ncard_sphere_of_recursion cole_adj (0,0,0,0)
    ball a rfl (fun _ => rfl) rfl (fun _ => rfl) n

abbrev TscGoal : Prop :=
    mk OMA.S_oeis_a033616.a * (1 - 2 * X + 2 * X ^ 2 - X ^ 3 + X ^ 6 - 3 * X ^ 7 + 4 * X ^ 8 - 4 * X ^ 9
        + 2 * X ^ 10 - 2 * X ^ 13 + 4 * X ^ 14 - 4 * X ^ 15 + 3 * X ^ 16 - X ^ 17
        + X ^ 20 - 2 * X ^ 21 + 2 * X ^ 22 - X ^ 23 : PowerSeries ℤ) =
      1 + 2 * X + 3 * X ^ 2 + 5 * X ^ 3 + 7 * X ^ 4 + 10 * X ^ 5 + 14 * X ^ 6
        + 18 * X ^ 7 + 21 * X ^ 8 + 23 * X ^ 9 + 24 * X ^ 10 + 24 * X ^ 11 + 24 * X ^ 12
        + 24 * X ^ 13 + 23 * X ^ 14 + 21 * X ^ 15 + 18 * X ^ 16 + 14 * X ^ 17 + 10 * X ^ 18
        + 7 * X ^ 19 + 5 * X ^ 20 + 3 * X ^ 21 + 2 * X ^ 22 + X ^ 23

end OpenMath.A033616.Correspondence

namespace OpenMath.A033616.TscGeneratingFunction

open Correspondence
open OpenMath.A299896.GeneratingFunction
open PowerSeries

theorem source_of_histogram (hs : mk (fun n => (shell n : ℤ)) = series histogramGroups) :
    TscGoal := by
  have hh : mk OMA.S_oeis_a033616.a = series histogramGroups := by
    rw [show OMA.S_oeis_a033616.a = (fun n => (shell n : ℤ)) from funext a_eq_shell, hs]
  have hd : poly TscGeneratingFunction.denominator = (1 - 2 * X + 2 * X ^ 2 - X ^ 3 + X ^ 6 - 3 * X ^ 7 + 4 * X ^ 8 - 4 * X ^ 9
        + 2 * X ^ 10 - 2 * X ^ 13 + 4 * X ^ 14 - 4 * X ^ 15 + 3 * X ^ 16 - X ^ 17
        + X ^ 20 - 2 * X ^ 21 + 2 * X ^ 22 - X ^ 23 : Series) := by
    simp [TscGeneratingFunction.denominator, poly]
    ring
  have hp : poly TscGeneratingFunction.numerator = (1 + 2 * X + 3 * X ^ 2 + 5 * X ^ 3 + 7 * X ^ 4 + 10 * X ^ 5 + 14 * X ^ 6
        + 18 * X ^ 7 + 21 * X ^ 8 + 23 * X ^ 9 + 24 * X ^ 10 + 24 * X ^ 11 + 24 * X ^ 12
        + 24 * X ^ 13 + 23 * X ^ 14 + 21 * X ^ 15 + 18 * X ^ 16 + 14 * X ^ 17 + 10 * X ^ 18
        + 7 * X ^ 19 + 5 * X ^ 20 + 3 * X ^ 21 + 2 * X ^ 22 + X ^ 23 : Series) := by
    simp [TscGeneratingFunction.numerator, poly]
    ring
  unfold TscGoal
  rw [hh, ← hd, ← hp, mul_comm]
  exact histogram_identity

end OpenMath.A033616.TscGeneratingFunction

/-!# From the TSC anchor histogram to the infinite sphere series

The TSC fan has 50 rays, 96 cones, 96 vertex labels, clipping level two,
and integral dual rows of determinant one.  Only the three active rows of a
chosen cone are needed to identify its free geometric-series directions.
-/

namespace OpenMath.A033616.TscHistogram

open OpenMath.A299896
open TscData RationalFan


/- Sorted free rays of a valid cone. On shared faces, the other ray
coordinates vanish, so either incident cone gives the same free directions. -/
set_option maxRecDepth 8192 in
def freeRays (c : Fin 96) (p : Vec) : List (Fin 50) :=
  (((List.finRange 3).filter (fun j => decide (1 < dot (row1 c j) p))).map
    (activeRay c)).insertionSort (fun i j => TscData.length i ≤ TscData.length j)

variable {F : RationalFan (Fin 50) (Fin 96) Vec} (M : ChartModel F)
include M

set_option maxRecDepth 8192 in
theorem freeRays_nodup (c : Fin 96) (p : Vec) : (freeRays c p).Nodup :=
  (List.perm_insertionSort _ _).nodup_iff.mpr
    (((List.nodup_finRange 3).filter _).map (M.inj c))

set_option maxRecDepth 8192 in
theorem mem_freeRays (c : Fin 96) (p : Vec) (hc : hasPoint c p = true) (i : Fin 50) :
    i ∈ freeRays c p ↔ 1 < F.coord p i := by
  unfold freeRays
  rw [(List.perm_insertionSort _ _).mem_iff]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [M.on_row c p hc j]
    exact_mod_cast hj
  · intro hi
    by_contra! h
    have off : ∀ j, activeRay c j ≠ i := by
      intro j he
      subst i
      rw [M.on_row c p hc j] at hi
      exact h j (by exact_mod_cast hi) rfl
    rw [M.off_row c p hc i off] at hi
    norm_num at hi

set_option maxRecDepth 8192 in
noncomputable def axes (a : F.AnchorCell) (c : Fin 96) (hc : hasPoint c a.val = true)
    (ds : List ℕ) (h : (freeRays c a.val).map TscData.length = ds) :
    Fin ds.length ≃ F.Free a :=
  (finCongr (by simp [← h])).trans <|
    (List.Nodup.getEquiv _ (freeRays_nodup M c a.val)).trans <|
      Equiv.subtypeEquivRight (mem_freeRays M c a.val hc)

set_option maxRecDepth 8192 in
theorem axes_cost (a : F.AnchorCell) (c : Fin 96) (hc : hasPoint c a.val = true)
    (ds : List ℕ) (h : (freeRays c a.val).map TscData.length = ds) (j : Fin ds.length) :
    TscData.length (axes M a c hc ds h j).val = ds.get j := by
  subst ds
  change TscData.length ((freeRays c a.val)[j.val]'_) = _
  simp

open TscGeneratingFunction (histogramGroups)

/- A finite histogram of anchor labels and base distances gives all
coefficients of the infinite TSC sphere series. The supplied distance theorem
is the only graph-distance obligation of this geometric assembly step. -/
set_option maxRecDepth 8192 in
theorem sphere_series_of_counts [Fintype F.AnchorCell]
    (cone : F.AnchorCell → Fin 96)
    (valid : ∀ a, hasPoint (cone a) a.val = true)
    (label : F.AnchorCell → Fin histogramGroups.length)
    (hweights : ∀ a, (freeRays (cone a) a.val).map TscData.length =
      (histogramGroups.get (label a)).1)
    (counts : ∀ j d, (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter fun a : Tsc.Label × F.AnchorCell =>
        label a.2 = j ∧ TscTable.anchorDist a.2.val a.1 = d).card)
    (dist : ∀ x : Tsc.Vertex,
      Tsc.graph.edist Tsc.origin x = ↑(TscTable.distance x.2 x.1)) :
    PowerSeries.mk (fun n => (Correspondence.shell n : ℤ)) =
      GeneratingFunction.series histogramGroups := by
  let ds (a : Tsc.Label × F.AnchorCell) := (histogramGroups.get (label a.2)).1
  let ax (a : Tsc.Label × F.AnchorCell) :=
    axes M a.2 (cone a.2) (valid a.2) (ds a) (hweights a.2)
  apply ChartAssembly.sphere_series_of_histogram Tsc.graph Tsc.origin histogramGroups
    (fun a : Tsc.Label × F.AnchorCell => label a.2)
    (fun a => TscTable.anchorDist a.2.val a.1) (F.labeled ds ax)
    (fun a => TscGeneratingFunction.weights_positive (label a.2)) _ counts
  intro x
  have hv : F.value 2 TscData.length (fun s p => TscTable.anchorDist p s) x.1 x.2 =
      TscTable.distance x.2 x.1 :=
    M.value_eq_distance (fun s p => TscTable.anchorDist p s) x.2 x.1
  calc
    Tsc.graph.edist Tsc.origin x = ↑(TscTable.distance x.2 x.1) := dist x
    _ = ↑(F.value 2 TscData.length (fun s p => TscTable.anchorDist p s) x.1 x.2) :=
      congrArg (fun n : ℕ => (n : ℕ∞)) hv.symm
    _ = _ := congrArg (fun n : ℕ => (n : ℕ∞))
      (F.value_eq_weight TscData.length (fun s p => TscTable.anchorDist p s) ds ax
        (fun a j => axes_cost M a.2 _ (valid a.2) _ (hweights a.2) j) x)

/- Closing the finite anchor histogram and the independently verified
distance formula proves ColeBallard's original statement verbatim. -/
set_option maxRecDepth 8192 in
theorem root_of_counts [Fintype F.AnchorCell]
    (cone : F.AnchorCell → Fin 96)
    (valid : ∀ a, hasPoint (cone a) a.val = true)
    (label : F.AnchorCell → Fin histogramGroups.length)
    (hweights : ∀ a, (freeRays (cone a) a.val).map TscData.length =
      (histogramGroups.get (label a)).1)
    (counts : ∀ j d, (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter fun a : Tsc.Label × F.AnchorCell =>
        label a.2 = j ∧ TscTable.anchorDist a.2.val a.1 = d).card)
    (dist : ∀ x : Tsc.Vertex,
      Tsc.graph.edist Tsc.origin x = ↑(TscTable.distance x.2 x.1)) :
    OpenMath.A033616.Correspondence.TscGoal :=
  TscGeneratingFunction.source_of_histogram
    (sphere_series_of_counts M cone valid label hweights counts dist)

end OpenMath.A033616.TscHistogram

namespace OpenMath.A033616.TscHistogram

open TscData TscGeneratingFunction


/- Indices into the published histogram table in GeneratingFunction.lean. -/
set_option maxRecDepth 16384 in
def groupOf : List ℕ → Fin 12
  | [] => 0
  | [10] => 1
  | [10, 14] => 2
  | [10, 14, 18] => 3
  | [10, 18] => 4
  | [10, 18, 24] => 5
  | [10, 24] => 6
  | [14] => 7
  | [14, 18] => 8
  | [18] => 9
  | [18, 24] => 10
  | [24] => 11
  | _ => 0

set_option maxRecDepth 16384 in
def raysFor (c : Fin 96) (b₀ b₁ b₂ : Bool) : List (Fin 50) :=
  (((List.finRange 3).filter (fun j => pick (b₀,b₁,b₂) j)).map
    (activeRay c)).insertionSort (fun i j => TscData.length i ≤ TscData.length j)

set_option maxRecDepth 16384 in
theorem freeRays_eq (c : Fin 96) (p : Vec) : freeRays c p =
    raysFor c (decide (1 < dot (row1 c 0) p)) (decide (1 < dot (row1 c 1) p))
      (decide (1 < dot (row1 c 2) p)) := by
  have h : (fun j => pick (decide (1 < dot (row1 c 0) p), decide (1 < dot (row1 c 1) p),
      decide (1 < dot (row1 c 2) p)) j) = fun j => decide (1 < dot (row1 c j) p) := by
    funext j
    fin_cases j <;> rfl
  simp only [freeRays, raysFor, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem groups_complete : ∀ (c : Fin 96) (b₀ b₁ b₂ : Bool),
    let ws := (raysFor c b₀ b₁ b₂).map TscData.length
    (histogramGroups.get (groupOf ws)).1 = ws := by decide +kernel

set_option maxRecDepth 16384 in
def labelAt (c : Fin 96) (p : Vec) : Fin 12 :=
  groupOf ((freeRays c p).map TscData.length)

set_option maxRecDepth 16384 in
theorem labelAt_weights (c : Fin 96) (p : Vec) :
    (freeRays c p).map TscData.length = (histogramGroups.get (labelAt c p)).1 := by
  unfold labelAt
  rw [freeRays_eq]
  exact (groups_complete _ _ _ _).symm

set_option maxRecDepth 16384 in
def kind (u : Code) : Fin 12 :=
  groupOf ((raysFor u.1 (decide (1 < u.2.1.val)) (decide (1 < u.2.2.1.val))
    (decide (1 < u.2.2.2.val))).map TscData.length)

set_option maxRecDepth 16384 in
theorem kind_valid (u : Valid FastChart.locate) :
    kind u.val = labelAt u.val.1 (decode u.val) := by
  obtain ⟨h0,h1,h2,_⟩ := (correct_iff _ _).mp u.property
  simp [kind, labelAt, freeRays_eq, h0, h1, h2]

/- One integer holds both the group index and its 15-bit anchor distance code. -/
set_option maxRecDepth 16384 in
def tag (u : Code) : ℕ := (kind u).val * 32768 + TscTable.anchorCode (decode u)


set_option maxRecDepth 16384 in
private def digits : List Digits :=
  (List.finRange 3).flatMap (fun x =>
    (List.finRange 3).flatMap (fun y => (List.finRange 3).map (fun z => (x,y,z))))

set_option maxRecDepth 16384 in
private theorem digits_nodup : digits.Nodup := by decide +kernel
set_option maxRecDepth 16384 in
private theorem mem_digits : ∀ d : Digits, d ∈ digits := by decide +kernel

set_option maxRecDepth 16384 in
def ledgerDigits (c : Fin 96) : List Digits :=
  digits.filter (fun d => correct FastChart.locate (c,d))

set_option maxRecDepth 16384 in
theorem ledgerDigits_nodup (c : Fin 96) : (ledgerDigits c).Nodup := digits_nodup.filter _

set_option maxRecDepth 16384 in
theorem mem_ledgerDigits (c : Fin 96) (d : Digits) :
    d ∈ ledgerDigits c ↔ correct FastChart.locate (c,d) = true := by
  simp [ledgerDigits, mem_digits]

set_option maxRecDepth 16384 in
def ledger (c : Fin 96) : List ℕ := (ledgerDigits c).map (fun d => tag (c,d))

set_option maxRecDepth 16384 in
private theorem sum_distinct {V : Type*} [DecidableEq V] (xs : List V) (hx : xs.Nodup) (f : V → ℕ) :
    (xs.map f).sum = ∑ v ∈ xs.toFinset, f v := by
  induction xs with
  | nil => simp
  | cons v t ih =>
    have h := List.nodup_cons.mp hx
    simp [ih h.2, h.1]

set_option maxRecDepth 16384 in
theorem ledger_sum (c : Fin 96) (f : ℕ → ℕ) :
    ((ledger c).map f).sum = ∑ d : Digits,
      if correct FastChart.locate (c,d) then f (tag (c,d)) else 0 := by
  rw [ledger, List.map_map, sum_distinct _ (ledgerDigits_nodup c)]
  rw [← Finset.sum_filter]
  have hs : (ledgerDigits c).toFinset = Finset.univ.filter (fun d : Digits =>
      correct FastChart.locate (c,d) = true) := by
    ext d
    simpa only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and] using
      (mem_ledgerDigits c d)
  rw [hs]
  rfl

set_option maxRecDepth 16384 in
theorem sum_ledger (f : ℕ → ℕ) :
    ∑ u : Valid FastChart.locate, f (tag u.val) = ∑ c : Fin 96, ((ledger c).map f).sum := by
  simp_rw [ledger_sum]
  let t (u : Code) := if correct FastChart.locate u then f (tag u) else 0
  change _ = ∑ c, ∑ d, t (c,d)
  rw [← Fintype.sum_prod_type t]
  change _ = ∑ u : Code, if correct FastChart.locate u then f (tag u) else 0
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_subtype _ (by intro i; simp) (fun u => f (tag u))

end OpenMath.A033616.TscHistogram

/-! Recovery of a finite histogram from an exact evaluation at a base that
exceeds every bin count. -/
namespace OpenMath.A299896.PackedHistogram

private theorem ofDigits_ofFn {n : ℕ} (B : ℕ) (f : Fin n → ℕ) :
    Nat.ofDigits B (List.ofFn f) = ∑ i : Fin n, f i * B ^ i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem counts_on_of_packed {A : Type*} {N : ℕ} (s : Finset A)
    (key : A → Fin N) (expected : Fin N → ℕ) (B : ℕ)
    (hb : 1 < B) (hsize : s.card < B) (hsmall : ∀ k, expected k < B)
    (heval : ∑ a ∈ s, B ^ (key a).val = ∑ k : Fin N, expected k * B ^ k.val) (k : Fin N) :
    (s.filter fun a => key a = k).card = expected k := by
  let count (j : Fin N) := (s.filter fun a => key a = j).card
  have count_lt (j : Fin N) : count j < B :=
    lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) hsize
  have grouped : ∑ j, count j * B ^ j.val = ∑ a ∈ s, B ^ (key a).val := by
    rw [← Finset.sum_fiberwise s key (fun a => B ^ (key a).val)]
    apply Finset.sum_congr rfl
    intro j _
    calc
      count j * B ^ j.val = ∑ _a ∈ s.filter (fun a => key a = j), B ^ j.val := by
        simp [count]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
  have lists : List.ofFn count = List.ofFn expected := by
    apply Nat.ofDigits_inj_of_len_eq hb (by simp)
    · simpa only [List.forall_mem_ofFn_iff] using count_lt
    · simpa only [List.forall_mem_ofFn_iff] using hsmall
    · simpa only [ofDigits_ofFn] using grouped.trans heval
  exact congrFun (List.ofFn_inj.mp lists) k

/- Each coefficient of a packed histogram is the cardinality of its fiber.
The total size bound ensures that addition produces no carries. -/
theorem counts_of_packed {A : Type*} [Fintype A] {N : ℕ}
    (key : A → Fin N) (expected : Fin N → ℕ) (B : ℕ)
    (hb : 1 < B) (hsize : Fintype.card A < B) (hsmall : ∀ k, expected k < B)
    (heval : ∑ a, B ^ (key a).val = ∑ k : Fin N, expected k * B ^ k.val) (k : Fin N) :
    (Finset.univ.filter fun a => key a = k).card = expected k :=
  counts_on_of_packed Finset.univ key expected B hb hsize hsmall heval k

/- A separate packed identity in each group determines every joint fiber. -/
theorem binned_counts_of_packed {A : Type*} [Fintype A] {G N : ℕ}
    (g : A → Fin G) (d : A → Fin N) (expected : Fin G → Fin N → ℕ) (B : ℕ)
    (hb : 1 < B) (hsize : Fintype.card A < B) (hsmall : ∀ j k, expected j k < B)
    (heval : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => g a = j), B ^ (d a).val =
      ∑ k : Fin N, expected j k * B ^ k.val) (j : Fin G) (k : Fin N) :
    (Finset.univ.filter fun a => g a = j ∧ d a = k).card = expected j k := by
  have hcard := lt_of_le_of_lt (Finset.card_le_card
    (Finset.filter_subset (fun a => g a = j) Finset.univ)) hsize
  simpa only [Finset.filter_filter] using counts_on_of_packed _ d (expected j) B hb
    hcard (hsmall j) (heval j) k

end OpenMath.A299896.PackedHistogram

/-! Exact base-2³² encodings of the 96 distances in each TSC anchor row. -/
namespace OpenMath.A033616.TscHistogramWeights

open TscTable

def distFromCode (code : ℕ) (s : Fin 96) : ℕ :=
  (code >>> 8) + ((offsets (code % 256) >>> (4 * s.val)) % 16)

theorem anchorDist_eq (p : TscData.Vec) (s : Fin 96) :
    anchorDist p s = distFromCode (anchorCode p) s := rfl

/- The mass of the 96 four-bit offsets, with one base-2³² digit per distance. -/
private def masses : Array ℕ :=
  #[0x60, 0x100000004000000070000000800000008000000090000000b0000000c0000000c0000000b000000080000000400000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001,
    0x10000000300000005000000080000000d00000012000000120000000d00000008000000050000000300000001, 0x10000000300000005000000070000000a0000000e000000100000000e0000000a00000007000000050000000300000001, 0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001,
    0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x10000000400000007000000090000000c0000000f0000000f0000000c00000009000000070000000400000001, 0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001, 0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001,
    0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001, 0x10000000300000005000000080000000d00000012000000120000000d00000008000000050000000300000001, 0x100000004000000080000000a0000000a0000000a0000000a0000000a0000000a0000000a000000080000000400000001, 0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001,
    0x10000000300000005000000070000000a0000000e000000100000000e0000000a00000007000000050000000300000001, 0x1000000030000000500000007000000090000000a0000000900000008000000090000000a0000000900000007000000050000000300000001, 0x100000004000000070000000800000008000000080000000800000008000000090000000a0000000900000007000000050000000300000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001,
    0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x1000000050000000c00000011000000110000000f0000000d0000000a0000000500000001, 0x1000000050000000c0000001200000013000000100000000c000000080000000400000001,
    0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001, 0x100000004000000090000000d0000000e0000000e0000000e0000000d000000090000000400000001, 0x100000004000000090000000e000000100000000f0000000d0000000b000000080000000400000001, 0x100000004000000090000000e00000011000000110000000e0000000a000000060000000300000001,
    0x10000000400000007000000090000000c0000000f0000000f0000000c00000009000000070000000400000001, 0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001, 0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001, 0x100000004000000080000000a0000000900000008000000080000000800000008000000090000000a000000080000000400000001,
    0x100000004000000080000000a0000000a0000000a0000000a0000000a0000000a0000000a000000080000000400000001, 0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001, 0x1000000030000000500000007000000090000000a000000080000000500000005000000080000000a0000000900000007000000050000000300000001, 0x1000000040000000700000008000000080000000800000007000000050000000500000007000000080000000800000008000000070000000400000001,
    0x10000000400000007000000080000000800000008000000070000000500000005000000080000000a0000000900000007000000050000000300000001, 0x1000000030000000500000007000000090000000a0000000900000008000000090000000a0000000900000007000000050000000300000001, 0x100000004000000070000000800000008000000080000000800000008000000090000000a0000000900000007000000050000000300000001, 0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001,
    0x100000004000000090000000e000000100000000f0000000d0000000b000000080000000400000001, 0x10000000300000005000000080000000d00000012000000120000000d00000008000000050000000300000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001,
    0x1000000050000000c00000011000000110000000f0000000d0000000a0000000500000001, 0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001, 0x100000004000000090000000d0000000e0000000e0000000e0000000d000000090000000400000001, 0x100000004000000090000000e000000100000000f0000000d0000000b000000080000000400000001,
    0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x1000000050000000c00000011000000110000000f0000000d0000000a0000000500000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001,
    0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x1000000050000000c00000011000000110000000f0000000d0000000a0000000500000001, 0x1000000050000000c0000001200000013000000100000000c000000080000000400000001, 0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001,
    0x100000004000000090000000d0000000e0000000e0000000e0000000d000000090000000400000001, 0x100000004000000090000000e000000100000000f0000000d0000000b000000080000000400000001, 0x100000004000000090000000e00000011000000110000000e0000000a000000060000000300000001, 0x100000004000000090000000d0000000e0000000e0000000e0000000d000000090000000400000001,
    0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001, 0x100000004000000090000000e000000100000000f0000000d0000000b000000080000000400000001, 0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001, 0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001,
    0x100000004000000080000000a0000000900000008000000080000000800000008000000090000000a000000080000000400000001, 0x100000004000000080000000a0000000900000008000000080000000800000008000000090000000a000000080000000400000001, 0x1000000030000000500000007000000090000000a000000080000000500000005000000080000000a0000000900000007000000050000000300000001, 0x1000000040000000700000008000000080000000800000007000000050000000500000007000000080000000800000008000000070000000400000001,
    0x10000000400000007000000080000000800000008000000070000000500000005000000080000000a0000000900000007000000050000000300000001, 0x1000000040000000700000008000000080000000800000007000000050000000500000007000000080000000800000008000000070000000400000001, 0x1000000030000000500000007000000090000000a000000080000000500000005000000080000000a0000000900000007000000050000000300000001, 0x10000000400000007000000080000000800000008000000070000000500000005000000080000000a0000000900000007000000050000000300000001,
    0x10000000400000007000000090000000c0000000f0000000f0000000c00000009000000070000000400000001, 0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001, 0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001, 0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001,
    0x100000004000000090000000e000000100000000f0000000d0000000b000000080000000400000001, 0x10000000300000005000000080000000d00000012000000120000000d00000008000000050000000300000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001,
    0x1000000050000000c00000011000000110000000f0000000d0000000a0000000500000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x1000000050000000c00000011000000110000000f0000000d0000000a0000000500000001,
    0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001, 0x100000004000000090000000d0000000e0000000e0000000e0000000d000000090000000400000001, 0x100000004000000090000000e000000100000000f0000000d0000000b000000080000000400000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001,
    0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x1000000050000000c00000011000000110000000f0000000d0000000a0000000500000001, 0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001, 0x10000000400000007000000090000000c0000000f0000000f0000000c00000009000000070000000400000001,
    0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001, 0x100000004000000080000000a0000000a0000000a0000000a0000000a0000000a0000000a000000080000000400000001, 0x100000004000000080000000a0000000a0000000b0000000c0000000b0000000900000008000000070000000400000001, 0x100000004000000090000000d0000000e0000000e0000000e0000000d000000090000000400000001,
    0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001, 0x100000004000000090000000e000000100000000f0000000d0000000b000000080000000400000001, 0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001, 0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001,
    0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001, 0x1000000030000000500000007000000090000000a0000000900000008000000090000000a0000000900000007000000050000000300000001, 0x100000004000000080000000a0000000900000008000000080000000800000008000000090000000a000000080000000400000001, 0x1000000040000000700000008000000080000000800000007000000050000000500000007000000080000000800000008000000070000000400000001,
    0x1000000030000000500000007000000090000000a000000080000000500000005000000080000000a0000000900000007000000050000000300000001, 0x10000000400000007000000080000000800000008000000070000000500000005000000080000000a0000000900000007000000050000000300000001, 0x10000000300000005000000070000000a0000000e000000100000000e0000000a00000007000000050000000300000001, 0x10000000400000007000000090000000c0000000f0000000f0000000c00000009000000070000000400000001,
    0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001, 0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001,
    0x1000000050000000c00000011000000110000000f0000000d0000000a0000000500000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001, 0x10000000300000005000000080000000d00000012000000120000000d00000008000000050000000300000001,
    0x10000000300000005000000070000000a0000000e000000100000000e0000000a00000007000000050000000300000001, 0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001, 0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001, 0x10000000400000007000000090000000c0000000f0000000f0000000c00000009000000070000000400000001,
    0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001, 0x100000004000000080000000a0000000a0000000a0000000a0000000a0000000a0000000a000000080000000400000001, 0x100000004000000080000000a0000000a0000000b0000000c0000000b0000000900000008000000070000000400000001, 0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001,
    0x1000000030000000500000007000000090000000a0000000900000008000000090000000a0000000900000007000000050000000300000001, 0x100000004000000080000000a0000000a0000000a0000000a0000000a0000000a0000000a000000080000000400000001, 0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001, 0x10000000300000005000000070000000a0000000e000000100000000e0000000a00000007000000050000000300000001,
    0x100000004000000090000000d0000000e0000000e0000000e0000000d000000090000000400000001, 0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001, 0x100000004000000090000000e000000100000000f0000000d0000000b000000080000000400000001, 0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001,
    0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001,
    0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001, 0x10000000300000005000000080000000d00000012000000120000000d00000008000000050000000300000001, 0x10000000300000005000000070000000a0000000e000000100000000e0000000a00000007000000050000000300000001, 0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001,
    0x100000004000000070000000800000008000000090000000b0000000c0000000b0000000900000007000000050000000300000001, 0x100000004000000080000000a0000000900000008000000080000000800000008000000090000000a000000080000000400000001, 0x100000004000000080000000a0000000a0000000a0000000a0000000a0000000a0000000a000000080000000400000001, 0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001,
    0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001, 0x10000000400000007000000090000000c0000000f0000000f0000000c00000009000000070000000400000001, 0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001, 0x100000004000000080000000a0000000a0000000a0000000a0000000a0000000a0000000a000000080000000400000001,
    0x100000004000000080000000a0000000a0000000b0000000c0000000b0000000900000008000000070000000400000001, 0x100000004000000090000000d0000000e0000000e0000000e0000000d000000090000000400000001, 0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001, 0x100000004000000090000000e000000100000000f0000000d0000000b000000080000000400000001,
    0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001, 0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001, 0x1000000050000000b0000000f00000010000000100000000f0000000b0000000500000001, 0x100000004000000080000000c0000000f000000100000000f0000000c000000080000000400000001,
    0x1000000030000000500000007000000090000000a0000000900000008000000090000000a0000000900000007000000050000000300000001, 0x100000004000000070000000800000008000000080000000800000008000000090000000a0000000900000007000000050000000300000001, 0x100000004000000080000000a0000000900000008000000080000000800000008000000090000000a000000080000000400000001, 0x100000004000000080000000a0000000900000008000000080000000800000008000000090000000a000000080000000400000001,
    0x10000000300000005000000080000000d00000012000000120000000d00000008000000050000000300000001, 0x10000000300000005000000070000000a0000000e000000100000000e0000000a00000007000000050000000300000001, 0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001, 0x100000004000000080000000b0000000c0000000c0000000c0000000c0000000b000000080000000400000001,
    0x10000000400000007000000090000000c0000000f0000000f0000000c00000009000000070000000400000001, 0x100000004000000080000000b0000000d0000000e0000000d0000000b00000009000000070000000400000001, 0x100000004000000080000000a0000000a0000000a0000000a0000000a0000000a0000000a000000080000000400000001, 0x100000004000000080000000a0000000a0000000b0000000c0000000b0000000900000008000000070000000400000001,
    0x1000000030000000500000007000000090000000a000000080000000500000005000000080000000a0000000900000007000000050000000300000001, 0x1000000040000000700000008000000080000000800000007000000050000000500000007000000080000000800000008000000070000000400000001, 0x10000000400000007000000080000000800000008000000070000000500000005000000080000000a0000000900000007000000050000000300000001, 0x1000000030000000500000007000000090000000a0000000900000008000000090000000a0000000900000007000000050000000300000001,
    0x100000004000000070000000800000008000000080000000800000008000000090000000a0000000900000007000000050000000300000001, 0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001, 0x1000000030000000500000007000000090000000a0000000900000008000000090000000a0000000900000007000000050000000300000001, 0x100000004000000080000000a0000000900000008000000080000000800000008000000090000000a000000080000000400000001,
    0x10000000300000005000000080000000d00000012000000120000000d00000008000000050000000300000001, 0x10000000300000005000000070000000a0000000e000000100000000e0000000a00000007000000050000000300000001, 0x1000000030000000500000007000000090000000a000000080000000500000005000000080000000a0000000900000007000000050000000300000001, 0x1000000040000000700000008000000080000000800000007000000050000000500000007000000080000000800000008000000070000000400000001,
    0x10000000400000007000000080000000800000008000000070000000500000005000000080000000a0000000900000007000000050000000300000001, 0x1000000040000000700000008000000080000000800000007000000050000000500000007000000080000000800000008000000070000000400000001, 0x1000000030000000500000007000000090000000a000000080000000500000005000000080000000a0000000900000007000000050000000300000001, 0x10000000400000007000000080000000800000008000000070000000500000005000000080000000a0000000900000007000000050000000300000001,
    0x1000000030000000500000007000000090000000b0000000c0000000c0000000b0000000900000007000000050000000300000001, 0x1000000030000000500000007000000090000000a0000000900000008000000090000000a0000000900000007000000050000000300000001, 0x1000000040000000700000008000000080000000800000007000000050000000500000007000000080000000800000008000000070000000400000001, 0x1000000030000000500000007000000090000000a000000080000000500000005000000080000000a0000000900000007000000050000000300000001,
    0x10000000400000007000000080000000800000008000000070000000500000005000000080000000a0000000900000007000000050000000300000001, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60,
    0x60, 0x60, 0x60, 0x60]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedMasses : ∀ i : Fin 256,
    masses[i.val]?.getD 96 = ∑ s : Fin 96,
      (2 ^ 32 : ℕ) ^ ((offsets i.val >>> (4 * s.val)) % 16) := by
  decide +kernel

def rowMass (code : ℕ) : ℕ :=
  (2 ^ 32 : ℕ) ^ (code >>> 8) * (masses[code % 256]?.getD 96)

theorem rowMass_eq (code : ℕ) :
    rowMass code = ∑ s : Fin 96, (2 ^ 32 : ℕ) ^ distFromCode code s := by
  let i : Fin 256 := ⟨code % 256, Nat.mod_lt _ (by decide)⟩
  have h := checkedMasses i
  change masses[code % 256]?.getD 96 = _ at h
  simp only [rowMass, h, Finset.mul_sum, distFromCode, pow_add]
  rfl

end OpenMath.A033616.TscHistogramWeights

namespace OpenMath.A033616.TscData

/- The difference between support gradients on opposite sides of a wall is a
positive multiple of the inward dual row. All identities are integer identities. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem facet_data : ∀ (c : Fin 96) (j : Fin 3),
    let w := facet c j
    0 < w.2.1 ∧ 0 < w.2.2 ∧
    shiftVector (support c - support w.1) w.2.2 =
      shiftVector (row1 c j) w.2.1 := by decide +kernel

theorem dot_shift (a p : Vec) (n : ℕ) :
    dot (shiftVector a n) p = (n : ℤ) * dot a p := by
  simp only [dot, shiftVector]
  ring

theorem dot_subtract (a b p : Vec) : dot (a-b) p = dot a p - dot b p := by
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases b with ⟨b₁,b₂,b₃⟩
  simp [dot]
  ring

theorem exists_cone (p : Vec) : ∃ c : Fin 96, ∀ j : Fin 3, 0 ≤ dot (row1 c j) p := by
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 96))
    (fun i => dot (support i) p) Finset.univ_nonempty
  refine ⟨c, fun j => ?_⟩
  obtain ⟨hn, hd, hEq⟩ := facet_data c j
  have he := congrArg (fun v => dot v p) hEq
  simp only [dot_shift, dot_subtract] at he
  have hmax := hc (facet c j).1 (Finset.mem_univ _)
  have hnn : 0 ≤ ((facet c j).2.2 : ℤ) *
      (dot (support c) p - dot (support (facet c j).1) p) :=
    mul_nonneg (by positivity) (by omega)
  rw [he] at hnn
  exact nonneg_of_mul_nonneg_right hnn (by exact_mod_cast hn)

set_option maxRecDepth 65536 in
theorem hasPoint_iff (c : Fin 96) (p : Vec) :
    hasPoint c p = true ↔ ∀ j : Fin 3, 0 ≤ dot (row1 c j) p := by
  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

set_option maxRecDepth 65536 in
theorem chart_covers (p : Vec) (j : Fin 3) : 0 ≤ dot (row1 (chart p) j) p := by
  obtain ⟨c,hc⟩ := exists_cone p
  suffices hasPoint (chart p) p = true from (hasPoint_iff _ _).mp this j
  unfold chart
  generalize he : (List.finRange 96).find? (fun c => hasPoint c p) = candidate
  cases candidate with
  | none =>
    exact False.elim ((List.find?_eq_none.mp he c (by simp)) ((hasPoint_iff c p).mpr hc))
  | some c =>
    change hasPoint c p = true
    exact List.find?_some (p := fun i => hasPoint i p) he

end OpenMath.A033616.TscData

/-! Concrete three-dimensional chart rows for the TSC net. Each unimodular cone has integer dual rows.
Their values become rational coordinates in the abstract fan. -/
namespace OpenMath.A033616.TscData

open OpenMath.A299896

def extRow1 (c : Fin 96) (i : Fin 50) : Vec :=
  if activeRay c 0 = i then row1 c 0 else
  if activeRay c 1 = i then row1 c 1 else
  if activeRay c 2 = i then row1 c 2 else 0

def linearRow (v : Vec) : Vec →+ ℚ where
  toFun p := (dot v p : ℚ) / 1
  map_zero' := by simp [dot]
  map_add' := by
    intro a b
    simp [dot]
    ring

set_option maxRecDepth 65536 in
private theorem incidence_data : ∀ (c : Fin 96) (a b : Fin 3),
    (activeRay c a = activeRay c b ↔ a = b) ∧
    extRow1 c (activeRay c a) = row1 c a ∧
    dot (row1 c a) (ray (activeRay c b)) = (if a=b then 1 else 0) := by decide +kernel

theorem ext_on (c : Fin 96) (j : Fin 3) : extRow1 c (activeRay c j) = row1 c j :=
  (incidence_data c j j).2.1

theorem activeRay_injective (c : Fin 96) : Function.Injective (activeRay c) :=
  fun _ _ h => (incidence_data c _ _).1.mp h

def rayEmbedding (c : Fin 96) : Fin 3 ↪ Fin 50 := ⟨activeRay c, activeRay_injective c⟩

def raySet (c : Fin 96) : Finset (Fin 50) := Finset.univ.map (rayEmbedding c)

theorem mem_raySet {c : Fin 96} {i : Fin 50} : i ∈ raySet c ↔ ∃ j, activeRay c j = i := by
  simp [raySet, rayEmbedding]

theorem ext_off (c : Fin 96) (i : Fin 50) (h : ∀ j, activeRay c j ≠ i) : extRow1 c i = 0 := by
  simp [extRow1, h]

theorem rows_nonneg {c : Fin 96} {p : Vec} (hh : hasPoint c p = true) (i : Fin 50) :
    0 ≤ linearRow (extRow1 c i) p := by
  change 0 ≤ (dot (extRow1 c i) p : ℚ) / 1
  by_cases hi : ∃ j, activeRay c j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [(incidence_data c j j).2.1]
    exact div_nonneg (by exact_mod_cast (hasPoint_iff c p).mp hh j) (by norm_num)
  · push Not at hi
    simp [ext_off c i hi, dot]

def rows : ConeRows (Fin 50) (Fin 96) Vec where
  ray := ray
  active := raySet
  row c i := linearRow (extRow1 c i)
  inactive c i hi := by
    have h := mt mem_raySet.mpr hi
    push Not at h
    ext p
    change (dot (extRow1 c i) p : ℚ) / 1 = 0
    simp [ext_off c i h, dot]
  dual c b hb i := by
    obtain ⟨j,rfl⟩ := mem_raySet.mp hb
    change (dot (extRow1 c i) (ray (activeRay c j)) : ℚ) / 1 = _
    by_cases hi : ∃ k, activeRay c k = i
    · obtain ⟨k,rfl⟩ := hi
      rw [(incidence_data c k k).2.1, (incidence_data c k j).2.2]
      simp only [(incidence_data c j k).1]
      by_cases hkj : k = j
      · subst k; norm_num
      · rw [if_neg hkj, if_neg (Ne.symm hkj)]; norm_num
    · push Not at hi
      simp [hi, ext_off c i hi, dot]
  chart := chart
  covers p i := rows_nonneg ((hasPoint_iff _ _).mpr (chart_covers p)) i

def entryZ (k : Fin 3) (p : Vec) : ℤ := pick p k

private theorem entry_cast (k : Fin 3) (p : Vec) : (entryZ k p : ℚ) = ConeRows.entry k p := by
  fin_cases k <;> rfl

set_option maxRecDepth 65536 in
private theorem inverse_integral : ∀ (c : Fin 96) (a k : Fin 3),
    let term := fun j => dot (row1 c j) (ConeRows.axis a) * entryZ k (ray (activeRay c j))
    1 * entryZ k (ConeRows.axis a) = term 0 + term 1 + term 2 := by decide +kernel

theorem expands : rows.RowExpansion := by
  apply rows.rowExpansion_of_inverse
  intro c a k
  change ConeRows.entry k (ConeRows.axis a) = ∑ j ∈ Finset.univ.map (rayEmbedding c),
    ((dot (extRow1 c j) (ConeRows.axis a) : ℚ) / 1) * ConeRows.entry k (ray j)
  rw [Finset.sum_map, Fin.sum_univ_three]
  simp only [rayEmbedding, Function.Embedding.coeFn_mk, ext_on, ← entry_cast]
  have h := inverse_integral c a k
  dsimp only at h
  have e := congrArg (fun t : ℤ => (t : ℚ)) h
  push_cast at e
  linarith

private theorem reconstruct_axis : ∀ (c : Fin 96) (j : Fin 3),
    let p := ConeRows.axis j
    (1:ℤ) • p = (dot (row1 c 0) p) • ray (activeRay c 0) +
      (dot (row1 c 1) p) • ray (activeRay c 1) +
      (dot (row1 c 2) p) • ray (activeRay c 2) := by decide +kernel

private theorem reconstruct_of_axes (u v w a b d : Vec)
    (basis : ∀ j, let p := ConeRows.axis j
      (1:ℤ) • p = dot u p • a + dot v p • b + dot w p • d) (p : Vec) :
    (1:ℤ) • p = dot u p • a + dot v p • b + dot w p • d := by
  let f : Vec →+ Vec := {
    toFun := fun q => dot u q • a + dot v q • b + dot w q • d
    map_zero' := by simp [dot]
    map_add' := by
      intro x y
      have hd (t : Vec) : dot t (x+y) = dot t x + dot t y := by simp [dot]; ring
      simp only [hd, add_smul]
      abel }
  change (1:ℤ) • p = f p
  have hb (j : Fin 3) : f (ConeRows.axis j) = (1:ℤ) • ConeRows.axis j := (basis j).symm
  have he : p = p.1 • ConeRows.axis 0 + p.2.1 • ConeRows.axis 1 + p.2.2 • ConeRows.axis 2 := by
    ext <;> simp [ConeRows.axis]
  calc
    (1:ℤ) • p = (1:ℤ) • (p.1 • ConeRows.axis 0 + p.2.1 • ConeRows.axis 1 + p.2.2 • ConeRows.axis 2) :=
      congrArg (fun v : Vec => (1:ℤ) • v) he
    _ = f (p.1 • ConeRows.axis 0 + p.2.1 • ConeRows.axis 1 + p.2.2 • ConeRows.axis 2) := by
      simp only [map_add, map_zsmul, hb, smul_add]
      rw [smul_comm (1:ℤ) p.1, smul_comm (1:ℤ) p.2.1, smul_comm (1:ℤ) p.2.2]
    _ = f p := congrArg f he.symm

theorem reconstruct (c : Fin 96) (p : Vec) :
    (1:ℤ) • p = (dot (row1 c 0) p) • ray (activeRay c 0) +
      (dot (row1 c 1) p) • ray (activeRay c 1) +
      (dot (row1 c 2) p) • ray (activeRay c 2) :=
  reconstruct_of_axes _ _ _ _ _ _ (reconstruct_axis c) p


end OpenMath.A033616.TscData

/-! One record per anchor in its unique TSC cone. -/
namespace OpenMath.A033616.TscHistogram

set_option maxRecDepth 100000 in
/- Each entry packs the ray-cost group above its 15-bit anchor code. -/
def ledgerRows : Array (List ℕ) := #[
  [2700, 5021, 40349, 301738, 304298, 143018, 5801, 8361, 43689, 305321, 307881, 146601, 238761, 241321, 80041, 276137, 278697, 117417],
  [4780, 8115, 241075, 304052, 307635, 278451, 40108, 43443, 79795, 142772, 146355, 117171],
  [7497, 374089, 42825, 212809, 11645, 378237, 46973, 216957, 310925, 349837, 149645, 188557],
  [1576, 36682, 3753, 39081, 236713, 75433, 5501, 40829, 8361, 43689, 241321, 80041, 304781, 143501, 307881, 146601, 278697, 117417],
  [5166, 7043, 42131, 371758, 373635, 212115, 9085, 11167, 46495, 375677, 377759, 216479, 308365, 310687, 149407, 347277, 349599, 188319],
  [2941, 5801, 238761, 5023, 8117, 241077, 40351, 43445, 79797, 302221, 305321, 276137, 304543, 307637, 278453, 143263, 146357, 117173],
  [1830, 37158, 7968, 43296, 374560, 213280, 6430, 41758, 12573, 47901, 379165, 217885, 305950, 144670, 312093, 150813, 351005, 189725],
  [5404, 238364, 40732, 77084, 10012, 242972, 45340, 81692, 309532, 280348, 148252, 119068],
  [7526, 374118, 42854, 212838, 11897, 378489, 47225, 217209, 311414, 350326, 150134, 189046],
  [5754, 41082, 9335, 44663, 242295, 81015, 305272, 143992, 308855, 147575, 279671, 118391],
  [4112, 7692, 240652, 6669, 10248, 243208, 41997, 45576, 81928, 303632, 307212, 278028, 306189, 309768, 280584, 144909, 148488, 119304],
  [6433, 41761, 10012, 45340, 242972, 81692, 305953, 144673, 309532, 148252, 280348, 119068],
  [7276, 42604, 373868, 212588, 11406, 46734, 377998, 216718, 310686, 149406, 349598, 188318],
  [1356, 3507, 236467, 36461, 38835, 75187, 5262, 8115, 241075, 40590, 43443, 79795, 304542, 307635, 278451, 143262, 146355, 117171],
  [4949, 371541, 6808, 373400, 41894, 211878, 8846, 375438, 10927, 377519, 46255, 216239, 308126, 347038, 310447, 349359, 149167, 188079],
  [2702, 4783, 40111, 5555, 7866, 43194, 238515, 240826, 79546, 301982, 304303, 143023, 305075, 307386, 146106, 275891, 278202, 116922],
  [7443, 240403, 9547, 242507, 44651, 81003, 306963, 277779, 309067, 279883, 147563, 118379],
  [5640, 40968, 238600, 77320, 10003, 45331, 242963, 81683, 309523, 148243, 280339, 119059],
  [3084, 4939, 40043, 236044, 237899, 76395, 6996, 9323, 44651, 239956, 242283, 81003, 306516, 308843, 147563, 277332, 279659, 118379],
  [3414, 9557, 376149, 5741, 11884, 378476, 41069, 47212, 217196, 302934, 309077, 347989, 305261, 311404, 350316, 143981, 150124, 189036],
  [1141, 6560, 373152, 36467, 41888, 211872, 5509, 11168, 377760, 40837, 46496, 216480, 305029, 310688, 349600, 143749, 149408, 188320],
  [4722, 40049, 237682, 76401, 9093, 44421, 242053, 80773, 308613, 147333, 279429, 118149],
  [2620, 235580, 4481, 237441, 39569, 75921, 6534, 239494, 8849, 241809, 44177, 80529, 306054, 276870, 308369, 279185, 147089, 117905],
  [2950, 5265, 40593, 8609, 10925, 46253, 375201, 377517, 216237, 302470, 304785, 143505, 308129, 310445, 149165, 347041, 349357, 188077],
  [3184, 6767, 239727, 5271, 8854, 241814, 40357, 43940, 80292, 302704, 306287, 277103, 304791, 308374, 279190, 143269, 146852, 117668],
  [9326, 11413, 46499, 375918, 378005, 216483, 308846, 310933, 149411, 347758, 349845, 188323],
  [665, 35751, 6073, 41401, 372665, 211385, 4284, 39612, 10427, 45755, 377019, 215739, 303804, 142524, 309947, 148667, 348859, 187579],
  [3258, 236218, 38586, 74938, 7866, 240826, 43194, 79546, 307386, 278202, 146106, 116922],
  [1, 4002, 370594, 900, 6318, 372910, 35988, 41646, 211630, 1975, 8118, 374710, 4535, 10678, 377270, 39863, 46006, 215990, 301495, 307638, 346550, 304055, 310198, 349110, 142775, 148918, 187830],
  [1193, 3509, 38837, 234153, 236469, 75189, 5557, 8117, 43445, 238517, 241077, 79797, 305077, 307637, 146357, 275893, 278453, 117173],
  [2308, 6663, 306183, 37636, 41991, 144903, 7721, 12329, 311849, 43049, 47657, 150569, 374313, 378921, 350761, 213033, 217641, 189481],
  [6419, 41747, 305939, 144659, 12109, 47437, 311629, 150349, 378701, 217421, 350541, 189261],
  [5161, 8843, 307880, 7274, 11164, 310440, 42366, 46492, 149160, 371753, 375435, 346792, 373866, 377756, 349352, 212350, 216476, 188072],
  [4103, 6183, 41288, 303623, 305703, 144200, 9769, 11882, 46974, 309289, 311402, 149886, 376361, 378474, 216958, 348201, 350314, 188798],
  [7039, 42127, 10923, 46251, 310194, 148914, 373631, 212111, 377515, 216235, 349106, 187826],
  [3859, 303379, 5963, 305483, 41067, 143979, 9549, 309069, 11647, 311167, 46735, 149647, 376141, 347981, 378239, 350079, 216719, 188559],
  [3408, 5506, 40594, 6991, 9089, 44177, 239951, 242049, 80529, 302928, 305026, 143506, 306511, 308609, 147089, 277327, 279425, 117905],
  [9550, 376142, 11648, 378240, 46736, 216720, 309070, 347982, 311168, 350080, 149648, 188560],
  [3196, 5514, 40841, 6775, 9096, 44423, 239735, 242056, 80775, 302715, 305034, 143753, 306295, 308616, 147335, 277111, 279432, 118151],
  [9340, 375932, 11658, 378250, 46985, 216969, 308859, 347771, 311178, 350090, 149897, 188809],
  [2400, 4246, 39332, 235360, 237206, 75684, 6299, 8612, 43940, 239259, 241572, 80292, 305819, 308132, 146852, 276635, 278948, 117668],
  [2715, 8369, 374961, 5028, 10680, 377272, 40356, 46008, 215992, 302235, 307889, 346801, 304548, 310200, 349112, 143268, 148920, 187832],
  [3427, 302945, 7008, 306528, 239968, 277344, 5977, 305497, 9560, 309080, 242520, 279896, 41305, 144217, 44888, 147800, 81240, 118616],
  [1594, 4952, 237912, 5744, 9327, 242287, 305264, 308847, 279663, 36918, 40280, 76632, 41072, 44655, 81007, 143984, 147567, 118383],
  [7506, 11886, 311406, 374098, 378478, 350318, 42834, 47214, 150126, 212818, 217198, 189038],
  [5408, 372000, 9570, 376162, 309087, 347999, 7736, 374328, 12119, 378711, 311639, 350551, 43060, 213044, 47447, 217431, 150359, 189271],
  [3631, 5962, 41290, 9774, 12105, 47433, 376366, 378697, 217417, 303151, 305482, 144202, 309294, 311625, 150345, 348206, 350537, 189257],
  [5982, 9563, 242523, 41310, 44891, 81243, 305500, 309083, 279899, 144220, 147803, 118619],
  [3647, 6194, 41522, 7228, 9777, 45105, 240188, 242737, 81457, 303165, 305714, 144434, 306748, 309297, 148017, 277564, 280113, 118833],
  [1607, 36935, 4955, 40283, 237915, 76635, 5989, 41317, 9563, 44891, 242523, 81243, 305508, 144228, 309083, 147803, 279899, 118619],
  [7750, 374342, 43078, 213062, 12133, 378725, 47461, 217445, 311652, 350564, 150372, 189284],
  [6211, 12352, 378944, 41539, 47680, 217664, 305731, 311872, 350784, 144451, 150592, 189504],
  [3651, 5991, 41319, 9792, 12134, 47462, 376384, 378726, 217446, 303171, 305511, 144231, 309312, 311654, 150374, 348224, 350566, 189286],
  [5890, 41218, 10247, 45575, 309767, 148487, 238850, 77570, 243207, 81927, 280583, 119303],
  [5993, 12136, 378728, 41321, 47464, 217448, 305513, 311656, 350568, 144233, 150376, 189288],
  [5646, 7961, 43285, 9790, 12336, 47664, 309307, 311856, 150576, 372238, 374553, 213269, 376382, 378928, 217648, 348219, 350768, 189488],
  [3875, 6213, 41541, 303395, 305733, 144453, 10015, 12353, 47681, 309535, 311873, 150593, 376607, 378945, 217665, 348447, 350785, 189505],
  [7745, 12125, 311642, 43073, 47453, 150362, 374337, 378717, 350554, 213057, 217437, 189274],
  [7689, 240649, 10008, 242968, 45332, 81684, 307209, 278025, 309528, 280344, 148244, 119060],
  [4107, 6426, 41750, 10250, 12569, 47893, 376842, 379161, 217877, 303627, 305946, 144662, 309770, 312089, 150805, 348682, 351001, 189717],
  [2851, 5189, 40517, 7237, 9797, 45125, 306757, 309317, 148037, 235811, 238149, 76869, 240197, 242757, 81477, 277573, 280133, 118853],
  [7459, 306979, 9797, 309317, 45125, 148037, 240419, 277795, 242757, 280133, 81477, 118853],
  [4967, 9575, 309095, 40295, 44903, 147815, 237927, 242535, 279911, 76647, 81255, 118631],
  [12354, 311874, 47682, 150594, 378946, 350786, 217666, 189506],
  [7973, 43301, 12577, 47905, 312097, 150817, 374565, 213285, 379169, 217889, 351009, 189729],
  [10256, 309776, 12813, 312333, 48141, 151053, 376848, 348688, 379405, 351245, 218125, 189965],
  [6435, 12575, 379167, 305955, 312095, 351007, 41763, 47903, 217887, 144675, 150815, 189727],
  [10018, 309538, 376610, 348450, 12578, 312098, 379170, 351010, 47906, 150818, 217890, 189730],
  [2066, 6667, 306187, 8206, 12810, 312330, 374798, 379402, 351242, 37394, 41995, 144907, 43534, 48138, 151050, 213518, 218122, 189962],
  [8209, 374801, 12815, 379407, 312335, 351247, 43537, 213521, 48143, 218127, 151055, 189967],
  [1819, 5169, 238129, 37143, 40497, 76849, 5968, 9551, 242511, 41296, 44879, 81231, 305488, 309071, 279887, 144208, 147791, 118607],
  [7723, 43051, 374315, 213035, 12110, 47438, 378702, 217422, 311630, 150350, 350542, 189262],
  [1385, 4727, 237687, 36713, 40055, 76407, 5756, 9335, 242295, 41084, 44663, 81015, 305275, 308855, 279671, 143995, 147575, 118391],
  [7528, 42856, 374120, 212840, 11900, 47228, 378492, 217212, 311419, 150139, 350331, 189051],
  [4488, 237448, 39815, 76167, 8858, 241818, 44186, 80538, 308378, 279194, 147098, 117914],
  [5274, 40602, 10928, 46256, 377520, 216240, 304794, 143514, 310448, 149168, 349360, 188080],
  [5971, 12114, 378706, 305491, 311634, 350546, 41299, 47442, 217426, 144211, 150354, 189266],
  [3870, 303390, 10013, 309533, 376605, 348445, 6201, 305721, 12344, 311864, 378936, 350776, 41525, 144437, 47668, 150580, 217652, 189492],
  [5175, 9553, 309073, 238135, 242513, 279889, 40499, 44881, 147793, 76851, 81233, 118609],
  [7452, 240412, 306972, 277788, 9783, 242743, 309303, 280119, 45107, 81459, 148019, 118835],
  [6188, 12331, 378923, 41516, 47659, 217643, 305708, 311851, 350763, 144428, 150571, 189483],
  [3429, 7003, 239963, 5748, 9330, 242290, 41075, 44657, 81009, 302948, 306523, 277339, 305268, 308850, 279666, 143987, 147569, 118385],
  [5190, 7285, 42611, 371782, 373877, 212595, 9573, 11892, 47219, 376165, 378484, 217203, 309092, 311412, 150131, 348004, 350324, 189043],
  [7687, 307207, 9767, 309287, 44872, 147784, 240647, 278023, 242727, 280103, 81224, 118600],
  [3331, 5159, 40264, 7213, 9544, 44872, 306733, 309064, 147784, 236291, 238119, 76616, 240173, 242504, 81224, 277549, 279880, 118600],
  [5400, 9770, 309290, 40724, 45098, 148010, 238360, 242730, 280106, 77076, 81450, 118826],
  [3655, 6215, 41543, 9798, 12358, 47686, 376390, 378950, 217670, 303175, 305735, 144455, 309318, 311878, 150598, 348230, 350790, 189510],
  [6212, 41540, 305732, 144452, 9795, 45123, 309315, 148035, 242755, 81475, 280131, 118851],
  [5187, 9795, 309315, 40515, 45123, 148035, 238147, 242755, 280131, 76867, 81475, 118851],
  [7235, 9575, 44903, 306755, 309095, 147815, 240195, 242535, 81255, 277571, 279911, 118631],
  [4357, 6916, 42244, 7939, 10498, 45826, 240899, 243458, 82178, 303877, 306436, 145156, 307459, 310018, 148738, 278275, 280834, 119554],
  [5894, 372486, 8452, 375044, 43780, 213764, 10501, 377093, 13060, 379652, 48388, 218372, 310021, 348933, 312580, 351492, 151300, 190212],
  [5641, 238601, 10249, 243209, 309769, 280585, 40969, 77321, 45577, 81929, 148489, 119305],
  [5411, 10019, 309539, 238371, 242979, 280355, 40739, 45347, 148259, 77091, 81699, 119075],
  [3876, 7459, 240419, 303396, 306979, 277795, 6436, 10019, 242979, 305956, 309539, 280355, 41764, 45347, 81699, 144676, 148259, 119075],
  [6671, 306191, 10249, 309769, 243209, 280585, 41999, 144911, 45577, 148489, 81929, 119305]
]

end OpenMath.A033616.TscHistogram

/-! The packed totals of the ledger agree with the coefficient tables used
in the generating function. -/
namespace OpenMath.A033616.TscHistogram

open TscHistogramWeights TscGeneratingFunction


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def CorrectMass (j : Fin 12) : Prop :=
  (∑ c : Fin 96, ((ledgerRows[c.val]!).map
      (fun x => if x / 32768 = j.val then rowMass (x % 32768) else 0)).sum) =
    ∑ k : Fin 144, ((histogramGroups.get j).2.getD k.val 0).toNat * (2 ^ 32 : ℕ) ^ k.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private instance (j : Fin 12) : Decidable (CorrectMass j) := by unfold CorrectMass; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev CheckedMass := {j : Fin 12 // CorrectMass j}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group00 : CheckedMass := ⟨0, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group01 : CheckedMass := ⟨1, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group02 : CheckedMass := ⟨2, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group03 : CheckedMass := ⟨3, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group04 : CheckedMass := ⟨4, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group05 : CheckedMass := ⟨5, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group06 : CheckedMass := ⟨6, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group07 : CheckedMass := ⟨7, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group08 : CheckedMass := ⟨8, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group09 : CheckedMass := ⟨9, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group10 : CheckedMass := ⟨10, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group11 : CheckedMass := ⟨11, by decide +kernel⟩

/- Add the translated row masses separately for every histogram group. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ledger_mass_eq : ∀ j : Fin 12,
    (∑ c : Fin 96, ((ledgerRows[c.val]!).map
      (fun x => if x / 32768 = j.val then rowMass (x % 32768) else 0)).sum) =
    ∑ k : Fin 144, ((histogramGroups.get j).2.getD k.val 0).toNat * (2 ^ 32 : ℕ) ^ k.val := by
  intro j
  change CorrectMass j
  fin_cases j
  · exact group00.property
  · exact group01.property
  · exact group02.property
  · exact group03.property
  · exact group04.property
  · exact group05.property
  · exact group06.property
  · exact group07.property
  · exact group08.property
  · exact group09.property
  · exact group10.property
  · exact group11.property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem degrees_bounded : ∀ j : Fin 12, (histogramGroups.get j).2.length ≤ 144 := by
  decide +kernel

/- All higher coefficients are the zero default of the finite tables. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeff_eq_zero (j : Fin 12) (d : ℕ) (hd : 144 ≤ d) :
    (histogramGroups.get j).2.getD d 0 = 0 :=
  List.getD_eq_default _ _ ((degrees_bounded j).trans hd)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coeff_bounds_finite : ∀ (j : Fin 12) (k : Fin 144),
    0 ≤ (histogramGroups.get j).2.getD k.val 0 ∧
    ((histogramGroups.get j).2.getD k.val 0).toNat < 2 ^ 32 := by
  decide +kernel

/- Each expected coefficient is a nonnegative number smaller than the packing base. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeff_bounds (j : Fin 12) (d : ℕ) :
    0 ≤ (histogramGroups.get j).2.getD d 0 ∧
    ((histogramGroups.get j).2.getD d 0).toNat < 2 ^ 32 := by
  by_cases hd : d < 144
  · exact coeff_bounds_finite j ⟨d, hd⟩
  · rw [coeff_eq_zero j d (by omega)]
    decide

end OpenMath.A033616.TscHistogram

namespace OpenMath.A033616.TscHistogram

open TscData TscHistogramWeights TscGeneratingFunction Tsc
open OpenMath.A299896


set_option maxRecDepth 16384 in
private theorem code_lt (p : Vec) : TscTable.anchorCode p < 32768 :=
  Nat.mod_lt _ (by decide)

set_option maxRecDepth 16384 in
theorem dist_lt (p : Vec) (s : Fin 96) : TscTable.anchorDist p s < 144 := by
  rw [anchorDist_eq, distFromCode, Nat.shiftRight_eq_div_pow]
  have h := code_lt p
  have ht := Nat.mod_lt ((TscTable.offsets (TscTable.anchorCode p % 256)) >>> (4*s.val)) (by decide : 0<16)
  norm_num at *
  omega

set_option maxRecDepth 16384 in
private theorem tag_spec (u : Valid FastChart.locate) :
    tag u.val / 32768 = (labelAt (FastChart.locate (decode u.val)) (decode u.val)).val ∧
    tag u.val % 32768 = TscTable.anchorCode (decode u.val) := by
  have hs := ((correct_iff _ _).mp u.property).2.2.2
  rw [tag, kind_valid u, hs]
  have h := code_lt (decode u.val)
  omega

set_option maxRecDepth 16384 in
def packed (j : Fin 12) (x : ℕ) : ℕ :=
  if x / 32768 = j.val then rowMass (x % 32768) else 0

set_option maxRecDepth 16384 in
private theorem sum_at_tag (u : Valid FastChart.locate) (j : Fin 12) :
    (∑ s : Fin 96, if labelAt (FastChart.locate (decode u.val)) (decode u.val) = j then
      (2^32 : ℕ) ^ TscTable.anchorDist (decode u.val) s else 0) = packed j (tag u.val) := by
  simp only [packed, (tag_spec u).1, (tag_spec u).2, Fin.val_inj, rowMass_eq, anchorDist_eq]
  split <;> simp_all

variable {F : RationalFan (Fin 50) (Fin 96) Vec} (M : ChartModel F)

set_option maxRecDepth 16384 in
private abbrev Address := Fin 96 × F.AnchorCell

set_option maxRecDepth 16384 in
private def classOf (a : Address (F:=F)) : Fin 12 :=
  labelAt (FastChart.locate a.2.val) a.2.val

set_option maxRecDepth 16384 in
private def degree (a : Address (F:=F)) : Fin 144 :=
  ⟨TscTable.anchorDist a.2.val a.1, dist_lt _ _⟩

set_option maxRecDepth 16384 in
private abbrev addrEq := anchorCodes M FastChart.locate FastChart.locates reconstruct

set_option maxRecDepth 16384 in
private noncomputable abbrev anchorFintype : Fintype F.AnchorCell :=
  Fintype.ofEquiv (Valid FastChart.locate) (addrEq M).symm

include M in
set_option maxRecDepth 16384 in
private theorem size_bound [Fintype F.AnchorCell] : Fintype.card (Address (F:=F)) < 2^32 := by
  have h : Fintype.card (Valid FastChart.locate) ≤ Fintype.card Code :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  change Fintype.card (Fin 96 × F.AnchorCell) < _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_congr (addrEq M)]
  norm_num [Code, Digits, Fintype.card_prod] at h ⊢
  omega

include M in
set_option maxRecDepth 16384 in
theorem masses_on_ledger [Fintype F.AnchorCell] (j : Fin 12) :
    (∑ a ∈ Finset.univ.filter (fun a : Address (F:=F) => classOf a = j),
      (2^32 : ℕ)^(degree a).val) =
      ∑ c : Fin 96, ((ledger c).map (packed j)).sum := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  rw [← sum_ledger]
  rw [← (addrEq M).sum_comp (fun u => packed j (tag u.val))]
  apply Finset.sum_congr rfl
  intro a _
  let u := addrEq M a
  have hd : decode u.val = a.val := decode_encode M FastChart.locate FastChart.locates reconstruct a
  change (∑ s : Fin 96, if labelAt (FastChart.locate a.val) a.val = j then
    (2^32 : ℕ)^TscTable.anchorDist a.val s else 0) = packed j (tag u.val)
  simpa only [hd] using sum_at_tag u j

include M in
set_option maxRecDepth 16384 in
theorem counts_from_ledger [Fintype F.AnchorCell] (checked : ∀ c : Fin 96, ledger c = ledgerRows[c.val]!)
    (j : Fin 12) (d : ℕ) : (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a : Address (F:=F) =>
        classOf a = j ∧ TscTable.anchorDist a.2.val a.1 = d)).card := by
  by_cases hd : d < 144
  · let k : Fin 144 := ⟨d,hd⟩
    let expected (j : Fin 12) (k : Fin 144) := ((histogramGroups.get j).2.getD k.val 0).toNat
    have he (j : Fin 12) :
        (∑ a ∈ Finset.univ.filter (fun a : Address (F:=F) => classOf a = j),
          (2^32 : ℕ)^(degree a).val) = ∑ k : Fin 144, expected j k * (2^32 : ℕ)^k.val := by
      rw [masses_on_ledger M]; simp_rw [checked]; exact ledger_mass_eq j
    have hc := PackedHistogram.binned_counts_of_packed (classOf (F:=F)) degree expected
      (2^32 : ℕ) (by decide) (size_bound M) (fun j k => (coeff_bounds j k.val).2) he j k
    have split (a : Address (F:=F)) : degree a = k ↔ TscTable.anchorDist a.2.val a.1 = d :=
      Fin.ext_iff
    have hs : (Finset.univ.filter fun a : Address (F:=F) => classOf a = j ∧ degree a = k) =
        (Finset.univ.filter fun a : Address (F:=F) => classOf a = j ∧
          TscTable.anchorDist a.2.val a.1 = d) :=
      Finset.filter_congr fun a _ => and_congr_right fun _ => split a
    rw [hs] at hc
    rw [← Int.toNat_of_nonneg (coeff_bounds j d).1]
    change ((expected j k : ℕ) : ℤ) = _
    exact congrArg (fun t : ℕ => (t : ℤ)) hc.symm
  · rw [coeff_eq_zero j d (by omega)]
    have hempty : (Finset.univ.filter (fun a : Address (F:=F) =>
        classOf a = j ∧ TscTable.anchorDist a.2.val a.1 = d)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have e := (Finset.mem_filter.mp ha).2.2
      have hb := dist_lt a.2.val a.1
      omega
    simp [hempty]

include M in
set_option maxHeartbeats 2000000 in
/- The verified enumeration, numeric ledger and graph distance formula jointly suffice
for the exact generating function of the infinite graph. -/
set_option maxRecDepth 16384 in
theorem root_of_ledger (checked : ∀ c : Fin 96, ledger c = ledgerRows[c.val]!)
    (dist : ∀ x : Vertex, graph.edist origin x = ↑(TscTable.distance x.2 x.1)) :
    OpenMath.A033616.Correspondence.TscGoal := by
  let _ := anchorFintype M
  exact root_of_counts M (fun a => FastChart.locate a.val) (fun a => FastChart.locates a.val)
    (fun a => labelAt (FastChart.locate a.val) a.val) (fun a => labelAt_weights _ _)
    (counts_from_ledger M checked) dist

end OpenMath.A033616.TscHistogram

namespace OpenMath.A033616.TscHistogram

/- Checking four cones at a time bounds the memory needed by kernel reduction. -/
private def four (b : Fin 24) (i : Fin 4) : Fin 96 := ⟨4 * b.val + i.val, by omega⟩

private abbrev block (b : Fin 24) : Prop :=
  ∀ i : Fin 4, ledger (four b i) = ledgerRows[(four b i).val]!

private abbrev CheckedBlock := {b : Fin 24 // block b}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked00 : CheckedBlock := ⟨0, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked01 : CheckedBlock := ⟨1, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked02 : CheckedBlock := ⟨2, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked03 : CheckedBlock := ⟨3, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked04 : CheckedBlock := ⟨4, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked05 : CheckedBlock := ⟨5, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked06 : CheckedBlock := ⟨6, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked07 : CheckedBlock := ⟨7, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked08 : CheckedBlock := ⟨8, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked09 : CheckedBlock := ⟨9, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked10 : CheckedBlock := ⟨10, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked11 : CheckedBlock := ⟨11, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked12 : CheckedBlock := ⟨12, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked13 : CheckedBlock := ⟨13, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked14 : CheckedBlock := ⟨14, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked15 : CheckedBlock := ⟨15, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked16 : CheckedBlock := ⟨16, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked17 : CheckedBlock := ⟨17, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked18 : CheckedBlock := ⟨18, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked19 : CheckedBlock := ⟨19, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked20 : CheckedBlock := ⟨20, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked21 : CheckedBlock := ⟨21, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked22 : CheckedBlock := ⟨22, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked23 : CheckedBlock := ⟨23, by decide +kernel⟩

private theorem blocks (b : Fin 24) : block b := by
  fin_cases b
  · exact checked00.property
  · exact checked01.property
  · exact checked02.property
  · exact checked03.property
  · exact checked04.property
  · exact checked05.property
  · exact checked06.property
  · exact checked07.property
  · exact checked08.property
  · exact checked09.property
  · exact checked10.property
  · exact checked11.property
  · exact checked12.property
  · exact checked13.property
  · exact checked14.property
  · exact checked15.property
  · exact checked16.property
  · exact checked17.property
  · exact checked18.property
  · exact checked19.property
  · exact checked20.property
  · exact checked21.property
  · exact checked22.property
  · exact checked23.property

/- Exact numeric identification of the disjoint cone enumeration with its ledger. -/
theorem ledger_checked (c : Fin 96) : ledger c = ledgerRows[c.val]! := by
  let b : Fin 24 := ⟨c.val / 4, by omega⟩
  let i : Fin 4 := ⟨c.val % 4, Nat.mod_lt _ (by decide)⟩
  have eqn : four b i = c := Fin.ext (by change 4*(c.val/4) + c.val%4 = c.val; omega)
  simpa only [eqn] using blocks b i

end OpenMath.A033616.TscHistogram

/-! Summing the coordination numbers against the twenty-degree cyclotomic factor
of the Barker denominator produces a quadratic polynomial. Its consecutive
values imply the twenty-one-step recurrence of Sloane and Zimmermann. -/
namespace OpenMath.A033616.TscRecurrence

open PowerSeries OMA.S_oeis_a033616

private abbrev Series := PowerSeries ℤ

private noncomputable def weighted (A : Series) : List ℤ → Series
  | [] => 0
  | c :: cs => c • A + weighted A cs * X

private def weights : List ℤ := [1,1,2,3,4,5,7,7,9,9,9,9,9,7,7,5,4,3,2,1,1]
private def initialCoeffs : List ℤ := [1,5,15,36,75,142,251,420,670,1024,1506,2140,2950,3960,5193,6670,8409,10424,12725,15319,18211]
private def quad (k : ℕ) : ℤ := 152*(k : ℤ)^2+3040*(k : ℤ)+18212
private noncomputable def tailSeries : Series := mk (fun k => quad (k+1))

private theorem coeff_step (n : ℕ) (A : Series) (c : ℤ) (cs : List ℤ) :
    coeff (n+1) (weighted A (c::cs)) = c * coeff (n+1) A + coeff n (weighted A cs) := by
  rw [weighted, map_add, map_zsmul, coeff_succ_mul_X, zsmul_eq_mul, Int.cast_id]

private theorem coeff_first (A : Series) (c : ℤ) (cs : List ℤ) :
    coeff 0 (weighted A (c::cs)) = c * coeff 0 A := by
  rw [weighted, map_add, map_zsmul, coeff_zero_mul_X, add_zero, zsmul_eq_mul, Int.cast_id]

private theorem coeff_empty (n : ℕ) (A : Series) : coeff n (weighted A []) = 0 := by simp [weighted]

private theorem weighted_eq (A : Series) (cs : List ℤ) : weighted A cs = A * weighted 1 cs := by
  induction cs with
  | nil => simp [weighted]
  | cons c cs ih => simp only [weighted, ih, zsmul_eq_mul]; ring

private theorem tail_eq : tailSeries * (1-X)^3 = weighted 1 [21404,-39312,18212] := by
  have he (F : Series) : F*(1-X)^3 = F - (3 • F)*X + ((3 • F)*X)*X - ((F*X)*X)*X := by
    simp only [nsmul_eq_mul]; ring
  rw [he]
  apply PowerSeries.ext
  intro k
  rcases k with _|(_|(_|k)) <;>
    simp only [map_sub, map_add, coeff_succ_mul_X, coeff_zero_mul_X, map_nsmul,
      coeff_step, coeff_first, coeff_empty, tailSeries, coeff_mk] <;>
    norm_num [quad, coeff_one, nsmul_eq_mul] <;> ring

private def formula : Prop := mk a * (1 - 2 * X + 2 * X ^ 2 - X ^ 3 + X ^ 6 - 3 * X ^ 7 + 4 * X ^ 8 - 4 * X ^ 9
        + 2 * X ^ 10 - 2 * X ^ 13 + 4 * X ^ 14 - 4 * X ^ 15 + 3 * X ^ 16 - X ^ 17
        + X ^ 20 - 2 * X ^ 21 + 2 * X ^ 22 - X ^ 23 : PowerSeries ℤ) =
      1 + 2 * X + 3 * X ^ 2 + 5 * X ^ 3 + 7 * X ^ 4 + 10 * X ^ 5 + 14 * X ^ 6
        + 18 * X ^ 7 + 21 * X ^ 8 + 23 * X ^ 9 + 24 * X ^ 10 + 24 * X ^ 11 + 24 * X ^ 12
        + 24 * X ^ 13 + 23 * X ^ 14 + 21 * X ^ 15 + 18 * X ^ 16 + 14 * X ^ 17 + 10 * X ^ 18
        + 7 * X ^ 19 + 5 * X ^ 20 + 3 * X ^ 21 + 2 * X ^ 22 + X ^ 23

private theorem multiplied (h : formula) : weighted (mk a) weights = weighted 1 initialCoeffs + tailSeries * X^21 := by
  apply mul_right_cancel₀ (show (1-X:Series)^3 ≠ 0 by
    apply pow_ne_zero
    intro hz
    have h0 := congrArg (coeff (R:=ℤ) 0) hz
    simp at h0)
  rw [weighted_eq (mk a)]
  calc
    mk a * weighted 1 weights * (1-X)^3 = mk a * (1 - 2 * X + 2 * X ^ 2 - X ^ 3 + X ^ 6 - 3 * X ^ 7 + 4 * X ^ 8 - 4 * X ^ 9
        + 2 * X ^ 10 - 2 * X ^ 13 + 4 * X ^ 14 - 4 * X ^ 15 + 3 * X ^ 16 - X ^ 17
        + X ^ 20 - 2 * X ^ 21 + 2 * X ^ 22 - X ^ 23 : PowerSeries ℤ) := by
      rw [mul_assoc]
      congr 1
      simp [weights, weighted, zsmul_eq_mul]
      ring
    _ = _ := h
    _ = (weighted 1 initialCoeffs + tailSeries * X^21) * (1-X)^3 := by
      rw [add_mul, show tailSeries*X^21*(1-X)^3 = tailSeries*(1-X)^3*X^21 by ring, tail_eq]
      simp [initialCoeffs, weighted, zsmul_eq_mul]
      ring

private def weightedLayer (n : ℕ) : ℤ := a n + a (n + 1) + 2 * a (n + 2) + 3 * a (n + 3) + 4 * a (n + 4) + 5 * a (n + 5) + 7 * a (n + 6) + 7 * a (n + 7) + 9 * a (n + 8) + 9 * a (n + 9) + 9 * a (n + 10) + 9 * a (n + 11) + 9 * a (n + 12) + 7 * a (n + 13) + 7 * a (n + 14) + 5 * a (n + 15) + 4 * a (n + 16) + 3 * a (n + 17) + 2 * a (n + 18) + a (n + 19) + a (n + 20)

private theorem quadratic (h : formula) (n : ℕ) : weightedLayer (n+1) = quad (n+1) := by
  have hc := congrArg (coeff (R:=ℤ) (n+21)) (multiplied h)
  rw [map_add, coeff_mul_X_pow] at hc
  simp only [weights, initialCoeffs, coeff_step, coeff_empty, tailSeries, coeff_mk, coeff_one,
    Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false, if_false, mul_zero, zero_add] at hc
  simp only [weightedLayer, Nat.add_assoc, Nat.reduceAdd]
  linear_combination hc

/- The two source conjectures follow together when the growth series is known. -/
theorem main_of_gf (h : formula) : type_of% @OMA.S_oeis_a033616.main := by
  refine ⟨h, ?_⟩
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have h0 := quadratic h n
    have h1 := quadratic h (n+1)
    have he : (38*((n+1 : ℕ) : ℤ)^3+760*((n+1 : ℕ) : ℤ)^2+4553*((n+1 : ℕ) : ℤ))*quad (n+1+1) -
        (38*((n+1 : ℕ) : ℤ)^3+836*((n+1 : ℕ) : ℤ)^2+5351*((n+1 : ℕ) : ℤ))*quad (n+1) = 0 := by
      simp [quad]; ring
    rw [← h0, ← h1] at he
    simp only [weightedLayer, Nat.add_assoc, Nat.reduceAdd] at he ⊢
    linear_combination he

end OpenMath.A033616.TscRecurrence

/-! Linear lower bounds for graph distance. Each facet gradient has a
potential on the 96 labels that makes its increase along any edge at most one. -/
namespace OpenMath.A033616.TscSupportData

private def gradients : Array TscData.Vec := #[
  (-6, -4, 4), (-4, -6, 4), (-8, -2, 2), (-8, -4, 2), (-10, -4, -2), (-10, -6, -2),
  (10, 2, 4), (10, 2, 6), (6, -2, -4), (4, -4, -6), (8, 4, 10), (10, 4, 8),
  (-2, -8, 2), (-4, -8, 2), (-4, -10, -2), (-6, -10, -2), (4, -2, 8), (6, 2, 10),
  (4, -4, 6), (2, -6, 4), (-8, -6, -10), (-8, -4, -10), (-10, -4, -8), (-10, -6, -8),
  (-2, -10, -6), (-2, -10, -4), (-8, -10, -6), (-8, -10, -4), (-10, -8, -6), (-10, -8, -4),
  (2, 4, 10), (4, 2, 10), (-4, -2, 6), (-2, 2, 8), (-2, -4, 6), (2, -2, 8),
  (-10, -2, -6), (-10, -2, -4), (-2, -6, -10), (-2, -4, -10), (-4, -10, -8), (-6, -10, -8),
  (4, -6, -4), (2, -8, -4), (2, -8, -2), (6, -4, -2), (-6, 2, 4), (-4, 4, -6),
  (-6, 4, -4), (-4, 2, -8), (-2, 2, -8), (10, 4, 2), (8, 2, -2), (2, 6, 10),
  (4, 2, -6), (-4, 6, -2), (2, 8, -2), (-2, 6, -4), (-2, 8, 4), (-2, 8, 2),
  (4, 6, -4), (4, 8, -2), (6, 4, -4), (10, 8, 6), (10, 6, 8), (8, 6, 10),
  (4, 10, 2), (8, 10, 6), (2, 10, 4), (6, 10, 8), (-8, 2, -4), (-8, 2, -2),
  (2, -4, -8), (2, -2, -8), (-4, -8, -10), (-6, -8, -10), (4, -6, 2), (8, -2, 2),
  (6, -4, 4), (8, -2, 4), (-6, 4, 2), (-6, -2, -10), (-4, -2, -10), (-2, 4, 8),
  (-4, 4, 6), (-4, 6, 4), (2, 4, -6), (10, 8, 4), (10, 6, 2), (8, 4, -2),
  (4, 8, 10), (6, 8, 10), (2, 10, 6), (6, 10, 2), (8, 10, 4), (4, 10, 8)]

/- The facet gradient in integer primitive-cell coordinates. -/
def g (c : Fin 96) : TscData.Vec := gradients[c.val]?.getD (0, 0, 0)

/- Each word stores the 96 facet potentials of a fixed vertex label.
Adding 16 to the potential puts every entry in a five-bit digit. -/
private def potentials : Array ℕ := #[
  0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210, 0x9def39c6f7bdded6ce2f8be2f6beb37beb3bd675bdef78c6758ddf5ad6719b62f7c56d9c5ad5a5696b5294a5ad5b5ed6b5ed4ad2b9c6739cd2b4ad29,
  0x8c6318c6318c5ef7bdef8c6317be317be318c6318c6317bdf17c6318bdef7be318c5ef7bdef8bdef8c5ef7bdef7bdef8c6317bdef8c6318c5ef7bdef, 0x95ad2a4ad6b59ce74a0e9425063a9273a92b5296b5ad68425485a14a525093a508498e9418c6298a7394a529ce531cc73a0e5314ca4a52a514c5314a,
  0x7bdef8c5ef7bdf18bdef8c6317bdef7bdef7be317bdef7bdef7be2f7bdef7c6318c6317bdef8c6318c6318c6317bdef8c6318c6318c5ef8c6318c631, 0xa6314a4b18c61cc64a0e9425063ad473ad4c5a96c63188425686216b5250932508494c9418c62148739084218c531cc73a0e4290aa4a94a510a42908,
  0x8421094a10841d0839ce94a5273a1073a108425284210739d074250839ce7425294a10739ce9421094a1084210739ce94a528421094a1094a1084210, 0x9def3acef7bddad6c5ed9c6715b6b36b6b3bd6b7bdef77be357de35ace2f8b6718cd6d8bd6b6a5697bd294a5ad4adab7be2f4ad2bace73ad52b4ad29,
  0x8c6318c5ef7c6318c6317bdef7bdef8c6318c5ef7be318c6318be2f7c6318c5ef7bdef7be317be317c6317bdef8c6317bdef7bdef7bdef7be318c5f1, 0xa6314a4ad6b620e7525083a0e63a92842d4c5a54b5b1894a9695a14a5a92a3a0e7414c941ce5218a6394a4218c63a0e631cc4290a942529494c5310a,
  0x94a5294a5294a10839d08421073a108425294a5294a528421284a529421084210841ce739ce83a0e949ce739ce739ce84250739ce94a10949ce739ce, 0x9d6b3aceb5ad5ef7c5ef8be2f5b6717beb3aceb5ad6b58c6338d6339ce318be2f7c56d8bdad6adab7bd6b5adad5b5ab7be2f5b56d9ce319cd6d5b56b,
  0x839d0949ce73a12939d084210739ce8421073a50739ce841ce83a4e739d074a108421073a1094a5294a5294a10841ce94a5294a52849ce8425294a52, 0xae735acf39ce5ed6c5ef8be2f5b6b37bef5cdeb7ce7398c6778e637bd6719b62f7c52b8bd6b59d677bce739d6b4adab6b62d3a4e9ace73ad4e93a4e7,
  0x8c6319cdf18bdf18b5af9ce736b5ef6b6318c6738bdef7bdaf6be6f8b5ad6c6318c5ef6b5ad9c6319cdef7bdef6b5ad9ce737be319cdef9cdef8c631, 0xa6314b52d8c59ce741cea4a9253292632d4c5ad8c5ad68421475a54b4a0e83a508494c8394a7298a841084218c4298a842504294cb5252b590a5314a,
  0x94a5294a1084a5294212739ce739ce94a5294a108425294a529425084a52949ce739ce73a1073a5084a10739ce8421073a0e739ce841ce84210841d0, 0xadef5aceb5ade2f7ce317b5ed5b6718c6f5bd673ad6f79ce759d6339d6739bded6bd2b8bdef5a5ab6bd6b4a56b6bded6b5ed4ad2b8c6318c56d5b52b,
  0x9ce739ce318ce318bdf17bdef6b5ef8c6739ce318c6738c6338c6718c6318c5ef7bdad6b5ef7b62f8cdef6b5ad7bdef7be2f6b5ad8c5ef8c5ef7bdaf, 0xa5ad4b5294a5a1084a1083a0e53250842d4b5294a52d694a5495252952529420e7414c839ce629cc7418c5298c639cc73a0e5314c94a109498e6394c,
  0x8bdf19cdaf7b6339b5b18c6316b5ad7be317be717b5ad8c5ad7b66d7b5af6cdef7bdef6b5ef9ce739ce318c5ef7bdad9ce738c6738cdad8c6319ce73, 0xb6b56b531ad620e741d0942505329273b16d62d8d631894a5686256c525093a0e7410a8394a62188840c63194a4298a73a4e3210ab5252b58c842908,
  0x94212a51d083a129319094a52631ce73a5284292839ce8418e73a8e8318e64a10841ce631cea4a52a5210841ce7398ca529484252951ce94a1094a52, 0xae735bd6f9cddef7bdaf9c6714ae716b6f5cdef9cdef78c6357de75bce2f8be2f7c52b7b5296a5a98c4e739d6b3a5697be6f3a52bbd631bdce94ad29,
  0x94212949ce7425294212739ce739ce94a528420e73a1094a1093a4e74212849ce739ce73a528425284a52841ce94a108421084210741ce73a5294a12, 0xae735acef7be62f7ce317b5ed5b6718c6f5cde75bdf399ceb79de35adeb3abded6bd2b8bdad49da96bd2939d6b5b5ed5adeb3a4e99c6319cd2b4ace9,
  0x8bdf19cdad6be339bdf17bdef6b5ad8c6317be2f6b5ef8c5ef8b66d6bdf17cdef7bdef6b6318c6738ce738c5ef8c5ef8c6318c6317c5ad7be739ce33, 0xb6b56b5318c6a0e74a1083a0e5329284316d6296c635a94a9896256b5a92a3a0e7410a8398c51988741083194a531cc6320c320c8a4a52a510a428c8,
  0x9ce739ce339c6318b5b18c6316b5ef7be739ce739c6318c5f17c6719bdef7c5ef7bdad6b5ad8be2f9cdad6b5ad6b5ad8c6716b5ef9cdef9cdad7bdef, 0xa5ad4b5296b5210841d0942505325073ad4b52d6b529494a1285252a4a108420e7414c8398c731cc8414a5298c5318a842505318ea5210a514c6398c,
  0x94a52a5212942129319094a52631ce73a5294a9494210841d074290939ce74a10841ce6318c94250a51ce739ce6318c94a9273a10a51cea51ce84210, 0xadef5bd6b7bd5ef7bdaf9c6714ae716b6f5bd6f7bd6b58c5f37d673ac5ef7be2f7c52b7b56b7adab8c5294a56b4ad698c6714ad6dad631ad52b5b56b,
  0x9c6339cdef7c6739bdf36b5ad6b5ad9ce738c62f7be319ce319be6f7c6338cdad6b5ad6b6317be718ce317bdad8c5ef7be2f7bdef7c5ad7be318c5f1, 0xb6316b52d6b625084a12731cc5325094b16c5a94b5b18a5296a5a54a5a94a41cc6390a839ce521ca7414a4214a639cc6320c4290a94a109494c5310a,
  0x94212a518e73a54a39d2842106318c8425284250731ce949ce8328c739d0751ce739ce6321094a9495252841ce841ce94a52842528498c84252a5254, 0xbef77bd6f9ce62f7c5f18be2f4ae717bf37de6b7cdf399ce778de75bd6719bded6bce97b56b59da97c4e7295294adab6b62d29ce9ace31ad4e94ace9,
  0xa5294a521294a52939d284210631ce84294a52529425294a128429094210849ce7398c631ce83a50951ce6318c739ce84250631ce949ce949ce841d0, 0xadef5bd675ad6318c5f18be2f4ae2f7bef5bd6b5aceb59ce338ce719ce318c5ed6bd2b7b5ad6aded7c56b4a56b5b5ab7be2f4ad6d9cdef9cd6d6bd6d,
  0x9c633ad5f18be339ad718c6315adad7be738c6b38bdef8c5af7beaf8b5af6cdef7bdad5adad9c671ad5ef7bdad6b56b9ceb37be319d5ad9cdef8c631, 0xb6316c5ad8c5a10839909425042a5073b16c5b18c5ad694a1485a94b4a108420e7410a7314a729ca949084214a42948842904294cb5a10b590a5314a,
  0xa4a54a51d084294a39d4739ce6318c94a9494a5083a10a521093a8e842128518c6318c6321084292952107398c841ce8425073a108498c8421094a12, 0xbe737bd6b7bde718c5f37b5ed4ae2f8c737cdeb5bd6f7ad6759d673ad6739c5ab5b4e97b5ad5a5eb7c52939d295b5ab6b62d3a52b9cdef9cd2b5b52b,
  0x9c633ad5af7be75ab5b37bdef5ad6b8c6738c6717b5ef9cdef8b6ad7bdf17d5ad6b5ad5adef8c6b39d6317bdad7bdad8c6717be318cd6b8c6319ce33, 0xc6b58c5ad8c6250841d283a0e42a5084358d62d6c5b18a525695a94b5252941cc638c87318c621ca84908319085318a73a4e3210aa5210a510a5310a,
  0xace75ad5f18c6739b5b37bdef5adad8c6b59ce718be319cdf18beaf8bdf17cdad6b56b5adef8be719d5ef6b56b7bdad8c6716b5ef8cdad8c5ef8c5f1, 0xb6316c5a96b5a52941d283a0e42a0e84316c5ad6b52d6a525495292a5252949cc6390a7318c62a0c8494a4214a5318a73a4e4294ca51cea514c6394c,
  0xa4a54b59d084254a3192842105298c8429494a9283a10949d083ace839d0751ce7398c529ce94292a5a107398c7398c94a9273a109518c94a1094a12, 0xbe737cdeb7bde318bdb18be2f3a62f7bf37cdef7bd6f79ce358d6b3ace318c5ed6bce96ad6b6a5eb8cd2939d294ad697be6f3a52bad5efad52b5b52b,
  0x7bdef7bdef7c5ef7c6317bdf18c6318c5ef7bdef7bdef7bdef7c5ef7c6318c5f18c6318c6317bdef7be318c6318c6318bdef8c6317be2f7be318c631, 0x9631294318c61cc6524e83a4e742d474294b5a54b631894296961d6b5a92a324e8498ea498e521486310a4298e63a0e631cc4290a942949510a42908,
  0x739ce841ce741d0842108421284210841ce73a10739ce739ce7420e7421084a1294a5284210842108425294a52842109421094a528420e8425294a52, 0x9e7339c739ce5ab5ce2d8be6f6bef56beb5bde75be7398be778e5f7bd6719ae6f8cd6d9c56d59d276b4e93a56d5b5ed6b5ed3a4e99c6b59d4e93a4e7,
  0x84a5094252949ce741ce94a527425273a509425294a52739d074a12941ce73a52949d0841ce839ce841ce73a10739ce94a52741d094a52949ce739ce, 0x8d6b19c6b5ad5ad6c5ed9c6716be736b671ace75ad6b57be337d5f5ace2f8b6718cdaf8c56b6adab7bd6b5adef5adad7be2f5b56dace73ad56b5ad6b,
  0x7c62f9c6318c5af7bdad9ce736be316b62f8be738c6316b5af6c6318bdad6be739cdf17bdad8bdef8c5ef7be316b5ad9ce737c5f19ce319cdef7bdef, 0x95ad2a4ad6b598c641cca4a9263a9463292b5296b5ad673a1475a16b4a0e832929518e8414a7298a8414a529ce5298c842505314cb5294b594a5294a,
  0x84210841ce74a1084a52739d08421094a10841ce73a10842108420e74a52949d0842108425273a10742528421094a52839ce8421073a0e73a5294a12, 0x9e7339c6f7be5ed6d66f7b62d6beb37c6b5bde33adf399c6b79ddf5adeb3ab62d7c56d9c5af49d695b52b3a56d6be2f5adab3a4e98be738cd2b4ace9,
  0x7b5af8c5ad6bdf18bdf17bdf17bdef8c5ef6b62f6b5ad7bdad7be2d6bdf17cdf18c6317be318c6318c6739ce318c5ef9c6319ce737c5ed7be739ce73, 0xa6b54a4b5ad69cc64a0e83a4e63ad4742d6c6296c6b5a9429896a18c5a92a324e8494c9414c51946738c83214c531cc6320c320c8a4a94a58c8320c6,
  0x8ce719c6739cdef7bdaf8c6316be317be719c6739ce737bdf17ce339c5ef7be318c5af7bdad7b5ed8c5ad6b5ef6b5ad8c6716bdaf9ce319cdad6b5ad, 0x95292a4a94a51ce741ce9425063a5273a92a4a94a52948421285214a4a1083a508498e8418c731cc8418c631ce6318c842506398ea5252a518c6318c,
  0x84a50a4a12941d08398ea529463a106325094294942107398e642509398c64252949d07398c94210949ce73a106318ca529474212a5210a51ce84210, 0x9def3aceb7bd5ad6bdadaceb35b6735aeb3bd6b7bd6b57bdf36d635bc5ed7b6718cd6d7bd297adab8c5294a5ad4a56b8c6714ad6dbd673bdd295ad6b,
  0x8bdf18c5ad6c6318c6336b5af7bdef9ce317bded6b5ef8c5ef8be2d6c6338cdaf7bdef7be737be317c6738c5ef9ce318bdef8c6316bded6b6739ce33, 0xa6b54a4b18c6a0e752507320c63a9284ad6c6254b635aa4ad8a6216b62d4b3a0c7414c9418e419886390a3214c63a0e529ca320c8942529510a428c8,
  0x839d09498c6421294212739d0739ce94a1073a0e631ce841ce83a4c64212851d08421073a528425284a9494a1094a109421094a52741cc73a94a5254, 0xaef75acf39ceded6ce2f7b62d5b6b37c6f7ce675be77b9c6b99e637bdeb3ab62d7c52b8bd6d495676bce929d2b5b5ed5adeb29ca79c6739d4e93a4a7,
  0x95292a4a54a4a108399094a5263a1073a92a4a94a4a52841d074a52a41ce742108418e7398c83a0e9498c631ce6318c94a92639d0a5210a518c739ce, 0x9d6b3ace75acdef7bdaf9c6715b6316b6b3aceb5ace738c5f17ce33ac5ef7be2f7c56d7bd6b7b5ed8c56b5adad5ad6b8c6715b5afad631ad56b6b5ad,
  0x8ce71ace339c5f18b56f9ce735b5ef6b6719c6b59c6317bdaf6c6719bdad6c6318c5af6b56b8be2f9cdad6b5ef5ad6b9ceb36bdf1ad5efad5ad7bdef, 0xa5ad4b5296b51ce7398ea4a9253252632d4b52d6b5294841d275254b41ce73a508494c7394a831cc9494a5298c5294a94a925318eb5a52b594a6318c,
  0x9ce739ce318ce739c6336b5ad6b5ed9ce739ce318c6739ce739c66f7ce739cdad6b5ad7b6316b62f7c5ef6b5ad7c62f6b5ed6b5ad7bdad7bdf17c5af, 0xb5ad6a5294a5a5084a52731cc6325094ad6b5a52a52d6a5296a525295294a41cc6394a83a10629cc7418c5294a7420e631cc5294a842108418e6394c,
  0xa5294a52529525294212739ce6320e94a94a525294a9494a5494a9084a52949ce7398c732107320e849ce6318c7420e73a0e6318c841ce841d07418e, 0xad6b5ad6739d6318c6317b5ed5ae2f8c6b5ad6739ceb59ce759ce718ce739c5ed6bd6b7b5ef6aded7c5ad5ad6b6bded6b5ed5ad6b8c5ef8c5af6bd6d,
  0x939d2a518e73254a319294a126318c83a5083a928318c8498c7328c7318e651d0739ce6320ea5294a52509420e7398ca529494a949518c94252a5294, 0xbef77bd73bdde2f7bdaf9c66f4ae716b737de6f9de7399ce778de77cce2f8b62d6bce97b5296a5a98c4a5295293a5696be6f29ce9bd633bdca73a4e7,
  0x9bdf3ad5af7b6339ad719ce335adad7b6718beb38b5ad7c56d6b6ad7ad6d5cdf17bdad5adedace73ad62f8bded6b56bad6b58c6739d5ad9c6319ce73, 0xb6b56c5b1ad5a108398ea4a9042a5063316d631ad631894a5685a96c4a0e83a4e7410a73108729ca948c63194a32148742903210ac5a12c60c842908,
  0xa4a54a521084a94a42146318c631cca529494a5084252a5252a428e74a549518c6318c7325273a5084a107398c84a0e73a0e739ce7418c73a12849d0, 0xbdef7ad6b5ade718c6336adab5ae2f9cef7bde73ad6f7ad6b7ad6739d6b5ac5ab5b5297b5ef5a5eb7c56b4a5296bded5adeb4a5298c5ef8c56d5b52b,
  0xad6b5ad6339ce739bdf37bdef5aded8c6b5ad6739c6739ce338c6af8c6318cdad6b56b6adef7b62f8cdad5ad6b6bded7be2f5adad8c5ad8c5af7c5af, 0xb5ad6b5a54a52529421283a0e52a0e842d6b5a94a4a94a525494a9094a52949cc6394a731ce7320e8498c5294a639cc73a0e5298c949ce9498e7418e,
  0x9bdf3ad56d6b675ab5b38c5f15ad6b8be718be717adad8cdad7aeab6b5af6d5af6b5ad5ae2f9ceb59d6718bded7bdad9ce738c6738cd6b8be73ad675, 0xc7398c5b1ad6250841d09424e42a5073b58e6ad8d635aa529895a96c525093a0c638c87314a621ca848c6211084298a63a4e218c8b5212b58c8428c8,
  0xa4214b59d083a54a295294a125298c83a92942d4939ce8498e73ace8318e651d07398c529cca4a92b5a0e839cc6314aa52d484252a598ca4a1094a52, 0xbe737cdef9cd6318b56f9c66f3a62f6b737cdf39cdef79ce358d6b5bc5ef7be2d6bce96ad297adeb9cce739d293a5277c6b13a52bbddf1bdce94ad29,
  0xace75ad5f18c6b5abdf56b5ad5adab9ceb59ce718be31ad6319bead7c6338d56b5ad6b6ae317be718cdef6b56b7c5ed7be2f6b5ef7c56b7bdf18cdf1, 0xc6318b5a96b5a9294214731cc52a0e94b18c6294b52d6b5a96a5292a5294a498a53108731ce62a0c8494a42108639cc6320c4214a949ce9494c6394c,
  0xb5296b5a1294a94a39d4739ce529cc94ad6a529294252a5212942ce842128518c6314a62a1083a50951ce6314a741cc84250631ce8498c841d0849d0, 0xbdef7bde75ad6739bdf37b5ed4a5ed8c6f7bdeb5aceb5ad6759ceb19ce739cdab5b5296adad6ae2d8cd6b4a5295b5ab6b62d4a56b9cdad9cd6d6bd6d,
  0xa4214b598e73a96b3194841d05294a9429294292831ce951ce832cc739d07598e6318c52a0e94ad4a5a50839cc7398c94a92842529514a94252a5254, 0xcef79cdef9cde718bdb18be2d3a62f7bf79de6f7cdf39ad6779d6b5bce318bdeb5b4a76ad6b6a5eb8cce7294e74ad696be6f29ce9ad5f1ad4e94ace9,
  0xac635bddaf7be75aad738c5f14a56b8beb39c6b38b5ef8cdaf7b6ed7b5af6d5af6b56b4a5ed9c6b3ade2f7b5ab6b56b9ceb37be319d56b9c6319ce33, 0xc6b58d62d8c5a52939909424e3220e73b58d6318c5b18a5256952d4b4a108420c638c86294a72a0c951083190842948742903210ab59d0b590a5310a]

def h (c s : Fin 96) : ℤ :=
  Int.ofNat (((potentials[s.val]?.getD 0) >>> (5 * c.val)) % 32) - 16


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zero (c : Fin 96) : h c 0 = 0 := by
  revert c
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Good (s : Fin 96) : Prop :=
  ∀ e ∈ Tsc.moves s, ∀ c : Fin 96,
    h c e.1 - h c s + TscData.dot (g c) e.2 ≤ 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private instance (s : Fin 96) : Decidable (Good s) := by unfold Good; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev Checked := {s : Fin 96 // Good s}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state00 : Checked := ⟨0, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state01 : Checked := ⟨1, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state02 : Checked := ⟨2, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state03 : Checked := ⟨3, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state04 : Checked := ⟨4, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state05 : Checked := ⟨5, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state06 : Checked := ⟨6, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state07 : Checked := ⟨7, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state08 : Checked := ⟨8, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state09 : Checked := ⟨9, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state10 : Checked := ⟨10, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state11 : Checked := ⟨11, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state12 : Checked := ⟨12, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state13 : Checked := ⟨13, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state14 : Checked := ⟨14, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state15 : Checked := ⟨15, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state16 : Checked := ⟨16, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state17 : Checked := ⟨17, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state18 : Checked := ⟨18, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state19 : Checked := ⟨19, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state20 : Checked := ⟨20, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state21 : Checked := ⟨21, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state22 : Checked := ⟨22, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state23 : Checked := ⟨23, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state24 : Checked := ⟨24, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state25 : Checked := ⟨25, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state26 : Checked := ⟨26, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state27 : Checked := ⟨27, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state28 : Checked := ⟨28, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state29 : Checked := ⟨29, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state30 : Checked := ⟨30, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state31 : Checked := ⟨31, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state32 : Checked := ⟨32, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state33 : Checked := ⟨33, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state34 : Checked := ⟨34, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state35 : Checked := ⟨35, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state36 : Checked := ⟨36, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state37 : Checked := ⟨37, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state38 : Checked := ⟨38, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state39 : Checked := ⟨39, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state40 : Checked := ⟨40, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state41 : Checked := ⟨41, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state42 : Checked := ⟨42, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state43 : Checked := ⟨43, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state44 : Checked := ⟨44, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state45 : Checked := ⟨45, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state46 : Checked := ⟨46, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state47 : Checked := ⟨47, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state48 : Checked := ⟨48, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state49 : Checked := ⟨49, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state50 : Checked := ⟨50, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state51 : Checked := ⟨51, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state52 : Checked := ⟨52, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state53 : Checked := ⟨53, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state54 : Checked := ⟨54, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state55 : Checked := ⟨55, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state56 : Checked := ⟨56, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state57 : Checked := ⟨57, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state58 : Checked := ⟨58, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state59 : Checked := ⟨59, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state60 : Checked := ⟨60, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state61 : Checked := ⟨61, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state62 : Checked := ⟨62, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state63 : Checked := ⟨63, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state64 : Checked := ⟨64, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state65 : Checked := ⟨65, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state66 : Checked := ⟨66, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state67 : Checked := ⟨67, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state68 : Checked := ⟨68, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state69 : Checked := ⟨69, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state70 : Checked := ⟨70, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state71 : Checked := ⟨71, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state72 : Checked := ⟨72, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state73 : Checked := ⟨73, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state74 : Checked := ⟨74, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state75 : Checked := ⟨75, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state76 : Checked := ⟨76, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state77 : Checked := ⟨77, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state78 : Checked := ⟨78, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state79 : Checked := ⟨79, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state80 : Checked := ⟨80, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state81 : Checked := ⟨81, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state82 : Checked := ⟨82, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state83 : Checked := ⟨83, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state84 : Checked := ⟨84, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state85 : Checked := ⟨85, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state86 : Checked := ⟨86, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state87 : Checked := ⟨87, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state88 : Checked := ⟨88, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state89 : Checked := ⟨89, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state90 : Checked := ⟨90, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state91 : Checked := ⟨91, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state92 : Checked := ⟨92, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state93 : Checked := ⟨93, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state94 : Checked := ⟨94, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state95 : Checked := ⟨95, by decide +kernel⟩

/- Each linear functional plus its label potential is 1-Lipschitz along a graph edge. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge (c s : Fin 96) (e : Tsc.Move) (he : e ∈ Tsc.moves s) :
    h c e.1 - h c s + TscData.dot (g c) e.2 ≤ 1 := by
  have allStates (s : Fin 96) : Good s := by
    fin_cases s
    · exact state00.property
    · exact state01.property
    · exact state02.property
    · exact state03.property
    · exact state04.property
    · exact state05.property
    · exact state06.property
    · exact state07.property
    · exact state08.property
    · exact state09.property
    · exact state10.property
    · exact state11.property
    · exact state12.property
    · exact state13.property
    · exact state14.property
    · exact state15.property
    · exact state16.property
    · exact state17.property
    · exact state18.property
    · exact state19.property
    · exact state20.property
    · exact state21.property
    · exact state22.property
    · exact state23.property
    · exact state24.property
    · exact state25.property
    · exact state26.property
    · exact state27.property
    · exact state28.property
    · exact state29.property
    · exact state30.property
    · exact state31.property
    · exact state32.property
    · exact state33.property
    · exact state34.property
    · exact state35.property
    · exact state36.property
    · exact state37.property
    · exact state38.property
    · exact state39.property
    · exact state40.property
    · exact state41.property
    · exact state42.property
    · exact state43.property
    · exact state44.property
    · exact state45.property
    · exact state46.property
    · exact state47.property
    · exact state48.property
    · exact state49.property
    · exact state50.property
    · exact state51.property
    · exact state52.property
    · exact state53.property
    · exact state54.property
    · exact state55.property
    · exact state56.property
    · exact state57.property
    · exact state58.property
    · exact state59.property
    · exact state60.property
    · exact state61.property
    · exact state62.property
    · exact state63.property
    · exact state64.property
    · exact state65.property
    · exact state66.property
    · exact state67.property
    · exact state68.property
    · exact state69.property
    · exact state70.property
    · exact state71.property
    · exact state72.property
    · exact state73.property
    · exact state74.property
    · exact state75.property
    · exact state76.property
    · exact state77.property
    · exact state78.property
    · exact state79.property
    · exact state80.property
    · exact state81.property
    · exact state82.property
    · exact state83.property
    · exact state84.property
    · exact state85.property
    · exact state86.property
    · exact state87.property
    · exact state88.property
    · exact state89.property
    · exact state90.property
    · exact state91.property
    · exact state92.property
    · exact state93.property
    · exact state94.property
    · exact state95.property
  exact allStates s e he c

end OpenMath.A033616.TscSupportData

/-! A finite cover proof for comparing the coordinates of two cones.
Each bit labels one of the 96 concrete cones. Each selected form belongs
to an actual chart, including at shared faces. -/
namespace OpenMath.A033616.TscData

abbrev Form := Fin 192

def formTable : Array (Fin 50 × Fin 96 × Nat) := #[
  (6,0,0xffb8e03fffb8200fc0070dc3), (6,27,0x63c62f547bdfafd03df00340),
  (6,3,0xffff02ffffe7c0b00060003c), (6,13,0x6bc4f72bf05c3dc0030fffc0),
  (7,0,0x30770fd47fc7c3f03cf0003d), (7,34,0xffc0f33ff1783c0cc00f0fc0),
  (7,1,0x346ff00505e3fc03ffcf3c2), (7,32,0xfff900ffffffc003c0020cc0),
  (11,0,0x380ff03c0583fcd8f0fffc3), (11,46,0xf3f70ffcffdfc0f000f00300),
  (11,2,0x2460fc073d7bff03ff0c33c), (11,33,0xffc8f33ff1783c0ac00f0fc0),
  (22,1,0xfc7f00fc3fa7c03770f0003f), (22,18,0x63c6ff0df35ebfc0033c0bc0),
  (22,12,0x2460fc073d7bff03ff0f330), (22,16,0xfff900ffffffc00ac0030cc0),
  (1,2,0xfff900ffffffc002c0020cc4), (1,5,0x346ff00505e3fc03ffcf3e0),
  (1,3,0xcf88f02b80383c0fc30fffcb), (1,4,0xf3e70ffcffdf80f000f00310),
  (0,2,0xfd0000183f4fff9fffff), (0,37,0x63c62fd47bdfaff015f00340),
  (0,46,0xffb9e03fffb8600fc0070dc0), (10,4,0xfdb9f03f8c28400fc00f3cff),
  (10,22,0x63c6ff0df35ebfc003f00bc0), (10,28,0x380ff03c0583fccbf0fffc2),
  (10,36,0xfff900ffffffc032c0020cc0), (47,6,0xf3e70ffcffdf80f000f00340),
  (47,79,0x39dcc000205b3ffffff03f), (47,7,0xfcb900ffafa1c03fc0030cbf),
  (47,77,0x2462fc073d7bff03ff0c330), (49,6,0x9c39f0ab8420502fea0ffcff),
  (49,8,0x471fc00047fff03ff8f33f), (49,51,0xffff02ffffffc0b000600014),
  (39,6,0x6ff0000003ffd3ffdf3ff), (39,63,0xfcff00fcbfa7c03370f0003d),
  (39,11,0x9c3900f30ca1403ffccffc3f), (39,51,0x3460fc073dfbff03ff0c330),
  (36,7,0x63c6af547bdfafd015f003c0), (36,16,0x943b08d40fa3c23ffcf3a03f),
  (36,10,0xffff02ffffe7c0b000600c14), (36,18,0x475fc00047dff03ffcf23f),
  (46,8,0xfff900ffffffc002c0020dc0), (46,42,0x395cc000205f3ffffff03f),
  (46,9,0x30770fd47fc7c3f03cf0023c), (46,45,0xfdb9f03f8c28600fc00f3ccf),
  (38,8,0xc18f00300207f0fff0fffff), (38,54,0xfc7f00fc7fe7c03370f0003d),
  (38,52,0xffb9f03f8c38400fc00f3ccf), (38,72,0x3f0fc00e87c3f73ff0f03f),
  (34,9,0xffb8e03fffb8240fc0070fc0), (34,40,0x943b0cd40fa3c33ffcf0a03f),
  (34,24,0x9c39d0ab8420582feb0ffcbf), (34,38,0xffff03ffffe7c0f000600014),
  (40,10,0x395cc000205b3ffffff43f), (40,64,0xf3e70ffdffdf80f000f00300),
  (40,11,0x346ff00505e3fc03ffcfbc0), (40,65,0xfc7f00fe3fa7c03370f0003d),
  (25,10,0x63c6ff0ff35ebfc003300fc0), (25,30,0x3f0cc00ea7c3f77ff0f03f),
  (25,17,0x6ff0000003ffdbffff33f), (25,90,0xffe70ffcffdf80f000f00300),
  (19,12,0xffc0f33ff1783c08c00f1fc0), (19,15,0x30770fd47fc7c3f03cf0803c),
  (19,13,0xfcb900ffafa1c03fc0032c3f), (19,14,0x63c6ff0df35ebfc003304bc0),
  (31,12,0x943b08d40fa3c23ffcf0f03f), (31,19,0xffb8f03fffb8200fc00f0dc0),
  (31,25,0x63c62f547bdfbfd017f00340), (21,14,0xfdb9f03f8c28400fc00ffccf),
  (21,40,0xf3e70ffcffdf83f000f00300), (21,24,0xffc0f33ff1783c08c30f0fc0),
  (21,26,0xfc7f00fc3fa7c0337cf0003d), (23,16,0x346ff00505e3fc03ffdf3c0),
  (23,31,0xfc7f00fc3fa7c033f0f0003d), (23,17,0xffc6a33fffdfa4c000020fc0),
  (23,35,0x3f0cc00e87c3ff3ff0f03f), (33,18,0xfcb900ffafa1c03fc0070c3f),
  (33,76,0x2461fc073d7bff03ff0c330), (33,78,0xffc6e33fffdfa4c000000fc0),
  (33,19,0x3f0cc00e87c3f73ff8f03f), (9,20,0x380ff03c0583fcc8f1fffc2),
  (9,22,0xfcb900ffafa1c03fc0430c3f), (9,21,0xffc6a33fffdfa4c000200fc0),
  (9,23,0xc18f00300207f0fff8ffcff), (24,20,0x9c3900f20ca1403ffcfff43f),
  (24,38,0xffc0f33ff1783cc8c00f0fc0), (24,74,0xc18fc0300207f0fff0ffcff),
  (24,81,0xffff00ffffffc002c0020cc0), (4,20,0xffff02ffffe7c0b000f00014),
  (4,26,0x9c39d0ab8420502ffe0ffcbf), (4,41,0x6bc4ff2bf05c3fc0030f5fc0),
  (13,21,0xfd0000183f4fffffffeb), (13,47,0xffb8e03fffb9a00fc0070dc0),
  (13,36,0x9c39d0eb8420503fea0ffcbf), (13,49,0x6bc6f72bf05e3dc0030f5fc0),
  (32,24,0x30770fd47fc7c3f03df0003c), (32,44,0xfdb9f03f8c28500fc00f3ccf),
  (32,43,0xffc6a33fffdfacc000000fc0), (32,25,0x9c3900f20ca1403ffecff43f),
  (5,26,0x63c6ff0df35ebfc007300bc0), (5,29,0xfcb900ffafa1c03fe0030c3f),
  (5,27,0xcf88f02b80383c0fcb0fffc3), (5,28,0xf3e70ffcffdf80f010f00300),
  (8,30,0xffff02ffffe7c0b240600014), (8,31,0x6bc4f72bf05c3dc8830f5fc0),
  (8,32,0x471fc00047dff53ff8f23f), (12,30,0x380ff03c0583fcccf0fffc2),
  (12,83,0x307f0fd47fc7c3f03cf0003c), (12,53,0xffc6a33fffffa4c000000fc0),
  (12,33,0x6ff0000003fff3ffdf33f), (2,36,0x346ff00505e3fd03ffcf3c0),
  (2,71,0xfdb9f0bf8c28400fc00f3ccf), (2,70,0xffc6a37fffdfa4c000000fc0),
  (2,37,0xc18f00300207f2fff0ffcff), (37,38,0x395cc000205b7ffffff03f),
  (37,73,0xfff902ffffffc002c0020cc0), (37,72,0xcf88f12b80383c0fc30fffc3),
  (37,39,0xfc7f00fc3fa7c0b370f0003d), (41,39,0xff0000183fcfff9fffeb),
  (41,50,0x943f08d40fa7c23ffcf0a03f), (41,54,0xfff8e03ffff8200fc0070dc0),
  (20,40,0xcf88f02b80383d0fc30fffc3), (20,75,0xfc7f08fc3fa7c03370f0003d),
  (20,74,0xffc6a73fffdfa4c000000fc0), (20,41,0x9c3900f20ca1423ffccff43f),
  (35,42,0xf3e70ffcffdfa4f000f00300), (35,76,0x9c3950f20ca1403ffccff43f),
  (35,43,0x3f0cc00e87dbf73ff0f03f), (35,77,0xfff9a0ffffffc002c0020cc0),
  (3,46,0x6ff0000007ffd3ffdf33f), (3,85,0xffe6a33fffdfa4c000000fc0),
  (3,84,0xcf98f02b80383c0fc30fffc3), (3,80,0x2470fc073d7bff03ff0c330),
  (16,47,0x346ff00505ebfc03ffcf3c0), (16,55,0xfdb9f03f8ca8400fc00f3ccf),
  (16,48,0x395cc000215b3ffffff03f), (16,57,0xffc0f33ff3783c08c00f0fc0),
  (27,47,0x9c3900f20ea1c03ffccff43f), (27,60,0x3c0ff03d0583fcc8f0fffc2),
  (27,49,0x6ff0000063ffd3ffdf33f), (27,56,0xfdb9f03fad28400fc00f3ccf),
  (14,48,0x63c6ff0df3dfbfc003300bc0), (14,80,0xc39f00300207f0fff0ffcff),
  (14,58,0xffc0f33ffd783c08c00f0fc0), (14,70,0x6ffc000003ffd3ffdf33f),
  (26,49,0xfcb900ffafa3c03fc0030c3f), (26,82,0x384ff03c0583fcc8f0fffc2),
  (26,81,0x3b5cc000205b3ffffff03f), (26,50,0xffc0f33ff17c3c08c00f0fc0),
  (48,51,0xc18f00300287f0fff0ffcff), (48,89,0x32770fd47fc7c3f03cf0003c),
  (48,88,0xfdb900ffafa1c03fc0030c3f), (48,52,0x6ff0000103ffd3ffdf33f),
  (15,53,0x8fd0000383f4fff9fffeb), (15,58,0x73c62f547fdfafd015f00340),
  (15,84,0x771fc00047dff03ff8f23f), (15,90,0xefc4f72bf05c3dc0030f5fc0),
  (42,54,0x6ff0000403ffd3ffdf33f), (42,60,0xfcb900ffbfa1c03fc0030c3f),
  (42,62,0xcf88f02bc0383c0fc30fffc3), (42,86,0x7f0cc00e87c3f73ff0f03f),
  (18,55,0x471fc002c7dff03ff8f23f), (18,56,0x6bc4f72ff15c3dc0030f5fc0),
  (18,59,0x9c39d0bb8c20502fea0ffcbf), (30,56,0x3f0cc00f87c3f73ff0f03f),
  (30,93,0xef88f02b80383c0fc30fffc3), (30,61,0x346ff00705e3fc03ffcf3c0),
  (30,66,0x9c3900f60ca1403ffccff43f), (17,58,0x395cc004205b3ffffff03f),
  (17,68,0x63c6ff1df35ebfc003300bc0), (17,92,0xdf88f02b80383c0fc30fffc3),
  (17,59,0x2460fc07bd7bff03ff0c330), (43,60,0x471fc05047dff03ff8f23f),
  (43,87,0xdcb9d0ab8420502fea0ffcbf), (43,61,0xb43b08d42fa3c23ffcf0a03f),
  (43,88,0x300fd0000183f4fff9fffeb), (45,63,0x63c62f5cfbdfafd015f00340),
  (45,64,0xfd0300183f4fff9fffeb), (45,69,0x9c3b08f40fa3c23ffcf0a03f),
  (44,63,0xc18f00380207f0fff0ffcff), (44,94,0x70770fd47fc7c3f03cf0003c),
  (44,87,0x3c6ff00505e3fc03ffcf3c0), (44,67,0x9c3900fa0ca1403ffccff43f),
  (28,66,0x22460fc473d7bff03ff0c330), (28,69,0x8c18f02300207f0fff0ffcff),
  (28,67,0x4380ff0bc0583fcc8f0fffc2), (28,68,0x103f0cd00e87c3f73ff0f03f),
  (29,69,0x63c6ff2df35ebfc003300bc0), (29,90,0x4395cc000205b3ffffff03f),
  (29,95,0xb0770fd47fc7c3f03cf0003c), (29,91,0xb80ff03c0583fcc8f0fffc2)]
def incidenceTable : Array (Nat) := #[
  0x100800000402000000014, 0x3c, 0xc00000003000000000, 0x3100000000400000000000,
  0x8000000020014900000, 0x3c000000, 0x2800a02b, 0x500000003,
  0xfc0000000, 0xf00000, 0x3030c00030, 0x180000000040030000000d,
  0x800000020000240000000, 0x200400003801000600000, 0x2100c00c81000000000000, 0x943800000420000000000000,
  0x281800000000000, 0x100000100c00000000000000, 0x140b80000000000000, 0xf000,
  0xc000000030000000000, 0x3000f00c000, 0xc000d3002, 0x880030000,
  0x60c00000000c000300000, 0xc00000200200000c0020400, 0x600000006000000000000, 0x4000003306800000000000,
  0xf000003c0000000000000000, 0x8c0000200000000000000000, 0x200000042100000000000000, 0x10000000100002085000,
  0x180003000000, 0x500000000000000c0000, 0x50000000d4001000200, 0xf00000003c0000000000,
  0xc0000000000000070c80, 0x300000000c000000000, 0x20003004050000000000300, 0x180000180080000000008c0,
  0x30000000000000c00, 0x4402000044008000000000, 0x4000005040000000000000, 0x638000007000000000000000,
  0x408000088000000000000000, 0x800002b8000000000000000, 0x240000000300, 0xa00000000000000000c0,
  0x30000000018000000000000, 0x20000018200000000140]
def selectionTable : Array (List Form) := #[
  [0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [4, 5, 6, 7], [0, 1, 2, 3], [16, 17, 18, 19], [8, 9, 10, 11],
  [20, 21, 22], [16, 17, 18, 19], [0, 1, 2, 3], [8, 9, 10, 11], [16, 17, 18, 19], [20, 21, 22], [23, 24, 25, 26], [16, 17, 18, 19],
  [23, 24, 25, 26], [0, 1, 2, 3], [27, 28, 29, 30], [31, 32, 33], [34, 35, 36, 37], [27, 28, 29, 30], [34, 35, 36, 37], [38, 39, 40, 41],
  [42, 43, 44, 45], [46, 47, 48, 49], [31, 32, 33], [42, 43, 44, 45], [50, 51, 52, 53], [46, 47, 48, 49], [54, 55, 56, 57], [58, 59, 60, 61],
  [38, 39, 40, 41], [54, 55, 56, 57], [38, 39, 40, 41], [34, 35, 36, 37], [62, 63, 64, 65], [66, 67, 68], [12, 13, 14, 15], [62, 63, 64, 65],
  [12, 13, 14, 15], [0, 1, 2, 3], [62, 63, 64, 65], [69, 70, 71, 72], [66, 67, 68], [62, 63, 64, 65], [0, 1, 2, 3], [69, 70, 71, 72],
  [73, 74, 75, 76], [12, 13, 14, 15], [38, 39, 40, 41], [73, 74, 75, 76], [38, 39, 40, 41], [58, 59, 60, 61], [77, 78, 79, 80], [38, 39, 40, 41],
  [12, 13, 14, 15], [77, 78, 79, 80], [12, 13, 14, 15], [66, 67, 68], [81, 82, 83, 84], [85, 86, 87, 88], [89, 90, 91], [81, 82, 83, 84],
  [92, 93, 94, 95], [85, 86, 87, 88], [81, 82, 83, 84], [23, 24, 25, 26], [92, 93, 94, 95], [81, 82, 83, 84], [89, 90, 91], [23, 24, 25, 26],
  [96, 97, 98, 99], [69, 70, 71, 72], [50, 51, 52, 53], [96, 97, 98, 99], [66, 67, 68], [69, 70, 71, 72], [100, 101, 102, 103], [89, 90, 91],
  [69, 70, 71, 72], [100, 101, 102, 103], [69, 70, 71, 72], [0, 1, 2, 3], [100, 101, 102, 103], [23, 24, 25, 26], [89, 90, 91], [100, 101, 102, 103],
  [0, 1, 2, 3], [23, 24, 25, 26], [104, 105, 106], [58, 59, 60, 61], [107, 108, 109, 110], [104, 105, 106], [73, 74, 75, 76], [58, 59, 60, 61],
  [104, 105, 106], [8, 9, 10, 11], [4, 5, 6, 7], [104, 105, 106], [107, 108, 109, 110], [8, 9, 10, 11], [104, 105, 106], [4, 5, 6, 7],
  [12, 13, 14, 15], [104, 105, 106], [12, 13, 14, 15], [73, 74, 75, 76], [111, 112, 113, 114], [92, 93, 94, 95], [23, 24, 25, 26], [111, 112, 113, 114],
  [23, 24, 25, 26], [20, 21, 22], [115, 116, 117, 118], [50, 51, 52, 53], [85, 86, 87, 88], [115, 116, 117, 118], [85, 86, 87, 88], [119, 120, 121],
  [122, 123, 124, 125], [50, 51, 52, 53], [69, 70, 71, 72], [122, 123, 124, 125], [69, 70, 71, 72], [89, 90, 91], [126, 127, 128, 129], [50, 51, 52, 53],
  [42, 43, 44, 45], [126, 127, 128, 129], [96, 97, 98, 99], [50, 51, 52, 53], [126, 127, 128, 129], [66, 67, 68], [96, 97, 98, 99], [126, 127, 128, 129],
  [42, 43, 44, 45], [31, 32, 33], [130, 131, 132, 133], [20, 21, 22], [8, 9, 10, 11], [134, 135, 136, 137], [138, 139, 140, 141], [92, 93, 94, 95],
  [134, 135, 136, 137], [92, 93, 94, 95], [142, 143, 144, 145], [146, 147, 148, 149], [92, 93, 94, 95], [138, 139, 140, 141], [146, 147, 148, 149], [138, 139, 140, 141],
  [119, 120, 121], [150, 151, 152, 153], [34, 35, 36, 37], [31, 32, 33], [150, 151, 152, 153], [31, 32, 33], [46, 47, 48, 49], [154, 155, 156, 157],
  [107, 108, 109, 110], [58, 59, 60, 61], [158, 159, 160, 161], [46, 47, 48, 49], [119, 120, 121], [162, 163, 164], [134, 135, 136, 137], [142, 143, 144, 145],
  [162, 163, 164], [165, 166, 167, 168], [138, 139, 140, 141], [162, 163, 164], [138, 139, 140, 141], [134, 135, 136, 137], [169, 170, 171, 172], [142, 143, 144, 145],
  [154, 155, 156, 157], [169, 170, 171, 172], [162, 163, 164], [142, 143, 144, 145], [173, 174, 175, 176], [158, 159, 160, 161], [138, 139, 140, 141], [173, 174, 175, 176],
  [138, 139, 140, 141], [165, 166, 167, 168], [173, 174, 175, 176], [46, 47, 48, 49], [158, 159, 160, 161], [177, 178, 179], [34, 35, 36, 37], [180, 181, 182, 183],
  [177, 178, 179], [54, 55, 56, 57], [34, 35, 36, 37], [177, 178, 179], [58, 59, 60, 61], [54, 55, 56, 57], [184, 185, 186, 187], [165, 166, 167, 168],
  [162, 163, 164], [184, 185, 186, 187], [177, 178, 179], [180, 181, 182, 183], [184, 185, 186, 187], [162, 163, 164], [169, 170, 171, 172], [184, 185, 186, 187],
  [188, 189, 190, 191], [177, 178, 179], [111, 112, 113, 114], [142, 143, 144, 145], [92, 93, 94, 95], [111, 112, 113, 114], [20, 21, 22], [142, 143, 144, 145],
  [115, 116, 117, 118], [46, 47, 48, 49], [50, 51, 52, 53], [115, 116, 117, 118], [119, 120, 121], [46, 47, 48, 49], [122, 123, 124, 125], [85, 86, 87, 88],
  [50, 51, 52, 53], [122, 123, 124, 125], [89, 90, 91], [85, 86, 87, 88], [126, 127, 128, 129], [77, 78, 79, 80], [66, 67, 68], [126, 127, 128, 129],
  [31, 32, 33], [27, 28, 29, 30], [126, 127, 128, 129], [38, 39, 40, 41], [77, 78, 79, 80], [126, 127, 128, 129], [27, 28, 29, 30], [38, 39, 40, 41],
  [130, 131, 132, 133], [142, 143, 144, 145], [20, 21, 22], [146, 147, 148, 149], [85, 86, 87, 88], [92, 93, 94, 95], [146, 147, 148, 149], [119, 120, 121],
  [85, 86, 87, 88], [154, 155, 156, 157], [8, 9, 10, 11], [107, 108, 109, 110], [154, 155, 156, 157], [130, 131, 132, 133], [8, 9, 10, 11], [154, 155, 156, 157],
  [142, 143, 144, 145], [130, 131, 132, 133], [158, 159, 160, 161], [119, 120, 121], [138, 139, 140, 141], [173, 174, 175, 176], [180, 181, 182, 183], [34, 35, 36, 37],
  [173, 174, 175, 176], [34, 35, 36, 37], [150, 151, 152, 153], [173, 174, 175, 176], [150, 151, 152, 153], [46, 47, 48, 49], [188, 189, 190, 191], [154, 155, 156, 157],
  [58, 59, 60, 61], [188, 189, 190, 191], [58, 59, 60, 61], [177, 178, 179], [184, 185, 186, 187], [169, 170, 171, 172], [154, 155, 156, 157], [184, 185, 186, 187],
  [173, 174, 175, 176], [165, 166, 167, 168], [184, 185, 186, 187], [180, 181, 182, 183], [173, 174, 175, 176], [184, 185, 186, 187], [154, 155, 156, 157], [188, 189, 190, 191]]

def formRay (g : Form) : Fin 50 := (formTable[g.val]!).1
def owner (g : Form) : Fin 96 := (formTable[g.val]!).2.1
def cover (g : Form) : Nat := (formTable[g.val]!).2.2
def incident (i : Fin 50) : Nat := incidenceTable[i.val]!
def candidates (c : Fin 96) (j : Fin 3) : List Form := selectionTable[3*c.val+j.val]!
def coverUnion : List Form → Nat
  | [] => 0
  | g :: gs => cover g ||| coverUnion gs

end OpenMath.A033616.TscData

namespace OpenMath.A033616.TscData

open OpenMath.A299896

def low1 (t i : Fin 50) : ℤ := if t = i then 1 else 0

set_option maxRecDepth 65536 in
theorem incident_checked : ∀ (c : Fin 96) (t : Fin 3),
    (incident (activeRay c t)).testBit c.val = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem cover_checked : ∀ (c : Fin 96) (j : Fin 3),
    coverUnion (candidates c j) = 2^96-1 := by decide +kernel

def majorizes (c : Fin 96) (j : Fin 3) (g : Form) : Prop :=
  formRay g = activeRay c j ∧ ∀ t : Fin 3,
    low1 (activeRay c t) (formRay g) ≤ dot (extRow1 (owner g) (formRay g)) (ray (activeRay c t))

instance : Decidable (majorizes c j g) := by unfold majorizes; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sources_checked : ∀ (c : Fin 96) (j : Fin 3),
    (candidates c j).all (fun g => decide (majorizes c j g)) = true := by decide +kernel

private def lowerOK (g : Form) (b : Fin 50) : Prop :=
    (cover g &&& incident b) = 0 ∨
    dot (extRow1 (owner g) (formRay g)) (ray b) ≤ low1 b (formRay g)

private instance : Decidable (lowerOK g b) := by unfold lowerOK; infer_instance

private def indexedForm (n : Fin 12) (i : Fin 16) : Form :=
  ⟨(16*n.val+i.val) % 192, Nat.mod_lt _ (by decide)⟩

private abbrev LowerBlock := {n : Fin 12 // ∀ (i : Fin 16) (b : Fin 50), lowerOK (indexedForm n i) b}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock00 : LowerBlock := ⟨0, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock01 : LowerBlock := ⟨1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock02 : LowerBlock := ⟨2, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock03 : LowerBlock := ⟨3, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock04 : LowerBlock := ⟨4, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock05 : LowerBlock := ⟨5, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock06 : LowerBlock := ⟨6, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock07 : LowerBlock := ⟨7, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock08 : LowerBlock := ⟨8, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock09 : LowerBlock := ⟨9, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock10 : LowerBlock := ⟨10, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock11 : LowerBlock := ⟨11, by decide +kernel⟩

private theorem lowerBlock_all (n : Fin 12) : ∀ (i : Fin 16) (b : Fin 50), lowerOK (indexedForm n i) b := by
  fin_cases n
  · exact lowerBlock00.property
  · exact lowerBlock01.property
  · exact lowerBlock02.property
  · exact lowerBlock03.property
  · exact lowerBlock04.property
  · exact lowerBlock05.property
  · exact lowerBlock06.property
  · exact lowerBlock07.property
  · exact lowerBlock08.property
  · exact lowerBlock09.property
  · exact lowerBlock10.property
  · exact lowerBlock11.property

theorem targets_checked (g : Form) (b : Fin 50) : (cover g &&& incident b) = 0 ∨
    dot (extRow1 (owner g) (formRay g)) (ray b) ≤ low1 b (formRay g) := by
  let n : Fin 12 := ⟨g.val/16, by have := g.isLt; omega⟩
  let i : Fin 16 := ⟨g.val%16, Nat.mod_lt _ (by decide)⟩
  have e : indexedForm n i = g := Fin.ext (by
    change (16*(g.val/16) + g.val%16)%192 = g.val
    have := g.isLt
    omega)
  exact e ▸ lowerBlock_all n i b

private theorem choose_cover (forms : List Form) (d : Fin 96)
    (h : (coverUnion forms).testBit d.val = true) :
    ∃ g ∈ forms, (cover g).testBit d.val = true := by
  induction forms with
  | nil => simp [coverUnion] at h
  | cons g gs ih =>
    simp only [coverUnion, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hg | hgs
    · exact ⟨g, List.mem_cons_self, hg⟩
    · obtain ⟨f,hmem,hf⟩ := ih hgs
      exact ⟨f, List.mem_cons_of_mem _ hmem, hf⟩

theorem integral_sandwich (c : Fin 96) (j : Fin 3) (d : Fin 96) :
    ∃ k : Fin 96, (∀ t, low1 (activeRay c t) (activeRay c j) ≤
       dot (extRow1 k (activeRay c j)) (ray (activeRay c t))) ∧
       ∀ t, dot (extRow1 k (activeRay c j)) (ray (activeRay d t)) ≤ low1 (activeRay d t) (activeRay c j) := by
  have hb : (coverUnion (candidates c j)).testBit d.val = true := by
    rw [cover_checked, Nat.testBit_two_pow_sub_one]; simp
  obtain ⟨g, hmem, hd⟩ := choose_cover _ _ hb
  have h := of_decide_eq_true ((List.all_eq_true.mp (sources_checked c j)) g hmem)
  obtain ⟨hid,hup⟩ := h
  refine ⟨owner g, ?_, ?_⟩
  · simpa only [hid] using hup
  · intro t
    rcases targets_checked g (activeRay d t) with hz | good
    · have hz' := congrArg (fun n : ℕ => n.testBit d.val) hz
      simp [Nat.testBit_and, hd, incident_checked] at hz'
    · simpa only [hid] using good

theorem sandwiches : rows.Sandwiches := by
  apply rows.sandwiches_of_active
  intro c i hi d
  obtain ⟨j,rfl⟩ := mem_raySet.mp hi
  obtain ⟨k, hlo, hhi⟩ := integral_sandwich c j d
  refine ⟨k, ?_, ?_⟩
  · intro b hb
    obtain ⟨t,rfl⟩ := mem_raySet.mp hb
    have h := hlo t
    change (if activeRay c t = activeRay c j then (1 : ℚ) else 0) ≤
      (dot (extRow1 k (activeRay c j)) (ray (activeRay c t)) : ℚ) / 1
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 1)).mpr
    unfold low1 at h
    split_ifs at h ⊢ <;> norm_num <;> exact_mod_cast h
  · intro b hb
    obtain ⟨t,rfl⟩ := mem_raySet.mp hb
    have h := hhi t
    change (dot (extRow1 k (activeRay c j)) (ray (activeRay d t)) : ℚ) / 1 ≤
      (if activeRay d t = activeRay c j then (1 : ℚ) else 0)
    apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 1)).mpr
    unfold low1 at h
    split_ifs at h ⊢ <;> norm_num <;> exact_mod_cast h

end OpenMath.A033616.TscData

namespace OpenMath.A033616.TscData

open OpenMath.A299896

def fan : RationalFan (Fin 50) (Fin 96) Vec := rows.toFan expands sandwiches

theorem model : ChartModel fan where
  ray_eq _ := rfl
  inj := activeRay_injective
  chosen p := (hasPoint_iff _ _).mpr (chart_covers p)
  on_row c p hp j := by
    rw [fan.coord_eq_row (c := c) (rows_nonneg hp)]
    change (dot (extRow1 c (activeRay c j)) p : ℚ) / 1 = _
    rw [ext_on, div_one]
  off_row c p hp i hi := by
    rw [fan.coord_eq_row (c := c) (rows_nonneg hp)]
    change (dot (extRow1 c i) p : ℚ) / 1 = 0
    simp [ext_off c i hi, dot]

theorem fold_eq_of_hasPoint {c : Fin 96} {p : Vec} (hc : hasPoint c p = true) :
    fold p = foldIn c p := model.fold_eq_foldIn hc

end OpenMath.A033616.TscData

/-! A tight affine lower bound on every free chart.
The finite witness gives a small choice of facets for each anchor.
Its inequalities are checked against the actual ray geometry and label distances. -/
namespace OpenMath.A033616.TscSupportTight
open TscData TscHistogram TscSupportData

private def witnessWordsLeaf0 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x86e5b2f171203d6e7c087
  | 1 => 0x223ed80af
  | 2 => 0xa8880af
  | 3 => 0x2444f81
  | 4 => 0x88f81
  | 5 => 0x1101
  | 6 => 0x1081
  | _ => 0x1
private def witnessWordsLeaf1 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x382022088b
  | 1 => 0x101
  | 2 => 0x44101
  | 3 => 0x4684101
  | 4 => 0x111
  | 5 => 0x2
  | 6 => 0x882
  | _ => 0x1182
private def witnessWordsLeaf2 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x47a3201af
  | 1 => 0xa3201af
  | 2 => 0x1af
  | 3 => 0x1783
  | 4 => 0x3
  | 5 => 0x203
  | 6 => 0x4
  | _ => 0x5d8965ec0283
private def witnessWordsLeaf3 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb85
  | 1 => 0x11d2a65f20283
  | 2 => 0x95305
  | 3 => 0x2f4d20283
  | 4 => 0x1305
  | 5 => 0x283
  | 6 => 0x5
  | _ => 0xc14203
private def witnessWordsLeaf4 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x304
  | 1 => 0x305
  | 2 => 0x6
  | 3 => 0xb022007
  | 4 => 0x1a07
  | 5 => 0x407
  | 6 => 0x7
  | _ => 0x1c588
private def witnessWordsLeaf5 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x588
  | 1 => 0x388
  | 2 => 0x8
  | 3 => 0x7ef453568243b7
  | 4 => 0x121dab4
  | 5 => 0x3f1425ab7
  | 6 => 0x4b5
  | _ => 0x53568ac487
private def witnessWordsLeaf6 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x15b568b8487
  | 1 => 0x3568b8487
  | 2 => 0x29a89
  | 3 => 0x1a89
  | 4 => 0x29589
  | 5 => 0xad709
  | 6 => 0x1709
  | _ => 0x509
private def witnessWordsLeaf7 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x9
  | 1 => 0x12acc8a
  | 2 => 0x48a
  | 3 => 0xacc8a
  | 4 => 0xa
  | 5 => 0x2558a
  | 6 => 0x158a
  | _ => 0x2ddc8505b468900f8b
private def witnessWordsLeaf8 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb
  | 1 => 0x2db6b908f8b
  | 2 => 0x42190600b
  | 3 => 0x60b
  | 4 => 0x10610b
  | 5 => 0x210b
  | 6 => 0x843208b
  | _ => 0x170600c
private def witnessWordsLeaf9 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x10600c
  | 1 => 0x58c
  | 2 => 0xc
  | 3 => 0x2c641
  | 4 => 0x208c
  | 5 => 0x9ac9ab4694
  | 6 => 0x4c694
  | _ => 0x9ab4694
private def witnessWordsLeaf10 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x694
  | 1 => 0x4ca0d
  | 2 => 0xa0d
  | 3 => 0xd
  | 4 => 0x70d
  | 5 => 0xe
  | 6 => 0x64a2b0e2878d
  | _ => 0xb0c9a28b478d
private def witnessWordsLeaf11 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1a28b478d
  | 1 => 0xc8f
  | 2 => 0x64d0f
  | 3 => 0xd0f
  | 4 => 0x78d
  | 5 => 0xf
  | 6 => 0x203c70d
  | _ => 0x80f
private def witnessWordsLeaf12 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x80e
  | 1 => 0x10
  | 2 => 0x2c411
  | 3 => 0x11
  | 4 => 0x4888b
  | 5 => 0x911
  | 6 => 0x892
  | _ => 0x90b
private def witnessWordsLeaf13 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x12
  | 1 => 0x72934413
  | 2 => 0xa13
  | 3 => 0x13c413
  | 4 => 0x13
  | 5 => 0x9e52693
  | 6 => 0x2793
  | _ => 0x4e694
private def witnessWordsLeaf14 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2694
  | 1 => 0x994
  | 2 => 0x14
  | 3 => 0x173074d95
  | 4 => 0x3a60d95
  | 5 => 0x3daea19164ecdb95
  | 6 => 0x15
  | _ => 0x29164f4d415
private def witnessWordsLeaf15 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x5ca96
  | 1 => 0x5cc15
  | 2 => 0xc15
  | 3 => 0xb15
  | 4 => 0x625cb30
  | 5 => 0x1916
  | 6 => 0x2916
  | _ => 0xb96
private def witnessWordsLeaf16 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x16
  | 1 => 0x62c0b17
  | 2 => 0x17
  | 3 => 0x54b17
  | 4 => 0xb17
  | 5 => 0x3074a97
  | 6 => 0x74c17
  | _ => 0x74a98
private def witnessWordsLeaf17 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xe98
  | 1 => 0x54b98
  | 2 => 0xc17
  | 3 => 0xa98
  | 4 => 0x18
  | 5 => 0xac519
  | 6 => 0x19
  | _ => 0xc941e3562b
private def witnessWordsLeaf18 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb0cab
  | 1 => 0xb0799
  | 2 => 0x1619
  | 3 => 0x799
  | 4 => 0x5a68cac
  | 5 => 0xcac
  | 6 => 0x69619
  | _ => 0xd19
private def witnessWordsLeaf19 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x161a283c6ad
  | 1 => 0x2c32b479a
  | 2 => 0x6479a
  | 3 => 0x1a283c6ad
  | 4 => 0xb479a
  | 5 => 0x79a
  | 6 => 0xb0d2d
  | _ => 0x586569a
private def witnessWordsLeaf20 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xc9a
  | 1 => 0xd2d
  | 2 => 0x169a
  | 3 => 0x1a
  | 4 => 0xa4a9b
  | 5 => 0x149b
  | 6 => 0xa8a9b
  | _ => 0x151b
private def witnessWordsLeaf21 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xf1c2e54e9b
  | 1 => 0xe1b
  | 2 => 0x3054e9b
  | 3 => 0x1b
  | 4 => 0x3c70e9b
  | 5 => 0xe9b
  | 6 => 0x3a6cf1c
  | _ => 0xf1c
private def witnessWordsLeaf22 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xd9c
  | 1 => 0x1c
  | 2 => 0x78b9d
  | 3 => 0xc1d
  | 4 => 0xf1d
  | 5 => 0x1d
  | 6 => 0xe9e
  | _ => 0x1e
private def witnessWordsLeaf23 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1b1f
  | 1 => 0x220491f
  | 2 => 0x1f
  | 3 => 0x91f
  | 4 => 0x2280f92
  | 5 => 0x80f92
  | 6 => 0x44920
  | _ => 0x1012
private def witnessWordsLeaf24 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x101f
  | 1 => 0x20
  | 2 => 0x509f
  | 3 => 0xa1
  | 4 => 0x28909f
  | 5 => 0x288fa1
  | 6 => 0x50a2
  | _ => 0x5121
private def witnessWordsLeaf25 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x109f
  | 1 => 0x21
  | 2 => 0x8909f
  | 3 => 0x88fa1
  | 4 => 0x10a2
  | 5 => 0x1121
  | 6 => 0xa888fb6
  | _ => 0x2a22
private def witnessWordsLeaf26 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x111f
  | 1 => 0x22
  | 2 => 0x202911a14048f91
  | 3 => 0x48d211
  | 4 => 0x80a4407d1a1
  | 5 => 0x9223
  | 6 => 0x4051a1
  | _ => 0x123
private def witnessWordsLeaf27 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x24468501f
  | 1 => 0x11a4
  | 2 => 0x24407d1a1
  | 3 => 0x1223
  | 4 => 0x11a1
  | 5 => 0x23
  | 6 => 0x4849011
  | _ => 0x1211
private def witnessWordsLeaf28 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1220
  | 1 => 0x24
  | 2 => 0x17a50a0e3b1
  | 3 => 0x11c2a5
  | 4 => 0x2a5
  | 5 => 0x11d2b1
  | 6 => 0x23a5
  | _ => 0x25
private def witnessWordsLeaf29 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x90992c7
  | 1 => 0x9a3a5
  | 2 => 0x1325
  | 3 => 0x12c7
  | 4 => 0x23af4c141c8
  | 5 => 0x2f4c141c8
  | 6 => 0x474b202a6
  | _ => 0x1202a6
private def witnessWordsLeaf30 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x942a6
  | 1 => 0x2a6
  | 2 => 0x11d348
  | 3 => 0x1348
  | 4 => 0x8e96426
  | 5 => 0x2426
  | 6 => 0x12a6
  | _ => 0x26
private def witnessWordsLeaf31 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x24a7
  | 1 => 0x27
  | 2 => 0x51253b7
  | 3 => 0x4994dd427
  | 4 => 0x1427
  | 5 => 0x13c9
  | 6 => 0x509e4ca
  | _ => 0x9329427
private def witnessWordsLeaf32 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3d50cebb7
  | 1 => 0x50cebb7
  | 2 => 0x57a6dd9a8
  | 3 => 0x29a8
  | 4 => 0x129437
  | 5 => 0x129ba8
  | 6 => 0x28
  | _ => 0x144a
private def witnessWordsLeaf33 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2528
  | 1 => 0x526caa7
  | 2 => 0xda9
  | 3 => 0x14a7
  | 4 => 0x29
  | 5 => 0x25a9
  | 6 => 0x4b546d495
  | _ => 0x986d515
private def witnessWordsLeaf34 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xa8da9
  | 1 => 0xdaa
  | 2 => 0x992d4aa
  | 3 => 0x262a
  | 4 => 0x1529
  | 5 => 0x2a
  | 6 => 0x2694104d587
  | _ => 0x243ab
private def witnessWordsLeaf35 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb84ab
  | 1 => 0x2452b
  | 2 => 0x52b
  | 3 => 0x13a6ab
  | 4 => 0x172b
  | 5 => 0x2b
  | 6 => 0xb562b
  | _ => 0x162b
private def witnessWordsLeaf36 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x16ac
  | 1 => 0x2c
  | 2 => 0x58526ad
  | 3 => 0x162d
  | 4 => 0x526ad
  | 5 => 0x2d
  | 6 => 0xb16cd
  | _ => 0x26ad
private def witnessWordsLeaf37 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x5739707
  | 1 => 0x139707
  | 2 => 0x56243ae
  | 3 => 0x243ae
  | 4 => 0xac4ae
  | 5 => 0x4ae
  | 6 => 0xad74e
  | _ => 0x272e
private def witnessWordsLeaf38 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x15ae
  | 1 => 0x2e
  | 2 => 0x1daf
  | 3 => 0x2aaf
  | 4 => 0x28af
  | 5 => 0x2f
  | 6 => 0xad568af
  | _ => 0xe583d
private def witnessWordsLeaf39 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x30
  | 1 => 0xe58b0
  | 2 => 0x18b0
  | 3 => 0x1cb0
  | 4 => 0x74e18b0
  | 5 => 0x1d30
  | 6 => 0x1161b960ed8af
  | _ => 0x1db1
private def witnessWordsLeaf40 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1831
  | 1 => 0x31
  | 2 => 0xe1831
  | 3 => 0x1c31
  | 4 => 0x7b5d9b2
  | 5 => 0x32
  | 6 => 0x19b2
  | _ => 0xf59d7
private def witnessWordsLeaf41 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x19d7
  | 1 => 0x2bb3
  | 2 => 0x33
  | 3 => 0xd03d9
  | 4 => 0x3b4
  | 5 => 0x2cb4
  | 6 => 0x34
  | _ => 0xb565ab4
private def witnessWordsLeaf42 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2d35
  | 1 => 0x1ab4
  | 2 => 0x35
  | 3 => 0x2edb8abe336
  | 4 => 0x11adb6
  | 5 => 0x2db6
  | 6 => 0x36
  | _ => 0x176db6
private def witnessWordsLeaf43 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x37
  | 1 => 0x15dbbd
  | 2 => 0xf6bb7
  | 3 => 0x2bb7
  | 4 => 0xfdeb7
  | 5 => 0x1fb7
  | 6 => 0x76c583c8ae21b9
  | _ => 0xed8c586e5e38
private def witnessWordsLeaf44 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x76c5e38
  | 1 => 0x62c1cb8
  | 2 => 0x18b8
  | 3 => 0x62c1d38
  | 4 => 0x4578e21b9
  | 5 => 0x4586e5e38
  | 6 => 0x1e38
  | _ => 0x1cb8
private def witnessWordsLeaf45 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x38
  | 1 => 0x1d38
  | 2 => 0xbd0df39
  | 3 => 0x1f39
  | 4 => 0xc1c39
  | 5 => 0x1839
  | 6 => 0x21b9
  | _ => 0x39
private def witnessWordsLeaf46 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1c39
  | 1 => 0x74c1c39
  | 2 => 0xc1c3a
  | 3 => 0xc1d39
  | 4 => 0x183a
  | 5 => 0xe9c39
  | 6 => 0x1c3a
  | _ => 0x1d39
private def witnessWordsLeaf47 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3a
  | 1 => 0x8abeebb
  | 2 => 0x2ebb
  | 3 => 0x3b
  | 4 => 0xbb0ddc5
  | 5 => 0x115ddd
  | 6 => 0x1ddd
  | _ => 0xf22bb
private def witnessWordsLeaf48 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x116ebb
  | 1 => 0x1e3b
  | 2 => 0x175dc5
  | 3 => 0x76f21c5
  | 4 => 0xee2bc
  | 5 => 0x1dbc
  | 6 => 0x10de45
  | _ => 0x22bc
private def witnessWordsLeaf49 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3c
  | 1 => 0xede45
  | 2 => 0x1e45
  | 3 => 0x2bbd
  | 4 => 0x22406f7ac3d
  | 5 => 0x3d
  | 6 => 0x1bbd
  | _ => 0x17ac3d
private def witnessWordsLeaf50 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2f3e
  | 1 => 0x3e
  | 2 => 0xddfbd
  | 3 => 0x1bbf
  | 4 => 0x1fbd
  | 5 => 0x3f
  | 6 => 0xbf62240
  | _ => 0x2c40
private def witnessWordsLeaf51 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2e468506240
  | 1 => 0x2240
  | 2 => 0x20c0
  | 3 => 0x40
  | 4 => 0x10a041
  | 5 => 0x2041
  | 6 => 0x2141
  | _ => 0x41
private def witnessWordsLeaf52 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x23448302e42
  | 1 => 0x20c2
  | 2 => 0x2e42
  | 3 => 0x42
  | 4 => 0x5e8d161c4
  | 5 => 0x22c3
  | 6 => 0x2f43
  | _ => 0x43
private def witnessWordsLeaf53 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2fc4
  | 1 => 0x2344
  | 2 => 0x44
  | 3 => 0x1761c5
  | 4 => 0x2ec5
  | 5 => 0x21c5
  | 6 => 0x45
  | _ => 0xb96e246
private def witnessWordsLeaf54 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x172246
  | 1 => 0x172dc6
  | 2 => 0x2e46
  | 3 => 0x2246
  | 4 => 0x46
  | 5 => 0x1223b1
  | 6 => 0x23b1
  | _ => 0x2447
private def witnessWordsLeaf55 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x47
  | 1 => 0x8ebe8c8
  | 2 => 0x11e451
  | 3 => 0xbe8c8
  | 4 => 0x28c8
  | 5 => 0x23c8
  | 6 => 0x48
  | _ => 0x24b7
private def witnessWordsLeaf56 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x49
  | 1 => 0x2549
  | 2 => 0x2537
  | 3 => 0x4a
  | 4 => 0x96a4aa7
  | 5 => 0x12d4a7
  | 6 => 0x12caa7
  | _ => 0x25a7
private def witnessWordsLeaf57 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x14cb
  | 1 => 0x4b
  | 2 => 0x2998aa595
  | 3 => 0x132595
  | 4 => 0xaa615
  | 5 => 0x2615
  | 6 => 0x52aa64b
  | _ => 0x264b
private def witnessWordsLeaf58 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x154c
  | 1 => 0x4c
  | 2 => 0x293c9cd
  | 3 => 0xa4d
  | 4 => 0x27cd
  | 5 => 0x4d
  | 6 => 0xa022707
  | _ => 0x2707
private def witnessWordsLeaf59 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x284e
  | 1 => 0x4e
  | 2 => 0x4d0f3c988
  | 3 => 0x1349cf
  | 4 => 0x13c988
  | 5 => 0x9cf
  | 6 => 0x9d3684f
  | _ => 0x26cf
private def witnessWordsLeaf60 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x284f
  | 1 => 0x4f
  | 2 => 0x1e808
  | 3 => 0x2808
  | 4 => 0x2750
  | 5 => 0x50
  | 6 => 0x1457bb
  | _ => 0x17d1
private def witnessWordsLeaf61 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x28bb
  | 1 => 0x51
  | 2 => 0x1597d1
  | 3 => 0x2b51
  | 4 => 0xa749933
  | 5 => 0x2932
  | 6 => 0x29d2
  | _ => 0x52
private def witnessWordsLeaf62 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x29b3
  | 1 => 0x53
  | 2 => 0xbea36
  | 3 => 0x2a36
  | 4 => 0x17d4
  | 5 => 0x54
  | 6 => 0xbeabb
  | _ => 0x17d5
private def witnessWordsLeaf63 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xbeb55
  | 1 => 0x2abb
  | 2 => 0x55
  | 3 => 0x2b55
  | 4 => 0x515f5aabb
  | 5 => 0xa2bead6
  | 6 => 0x146b3b
  | _ => 0x28d6
private def witnessWordsLeaf64 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x15aabb
  | 1 => 0x2ad6
  | 2 => 0x2b3b
  | 3 => 0x56
  | 4 => 0x1ed7
  | 5 => 0x57
  | 6 => 0x2058
  | _ => 0x8902fd8
private def witnessWordsLeaf65 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x58
  | 1 => 0x2fd8
  | 2 => 0x59
  | 3 => 0x2d59
  | 4 => 0x5a
  | 5 => 0x11ae5b
  | 6 => 0x2e5b
  | _ => 0x18235b
private def witnessWordsLeaf66 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x235b
  | 1 => 0x5b
  | 2 => 0x305b
  | 3 => 0x235c
  | 4 => 0x5c
  | 5 => 0x8b6eec6
  | 6 => 0x2ddd
  | _ => 0x22dd
private def witnessWordsLeaf67 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x5d
  | 1 => 0x11635d
  | 2 => 0x225e
  | 3 => 0x5e
  | 4 => 0x225f
  | 5 => 0x5f
  | 6 => 0x16f046
  | _ => 0x2de0
private def witnessWordsLeaf68 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3046
  | 1 => 0x60
  | 2 => 0x0
  | 3 => 0x0
  | 4 => 0x0
  | 5 => 0x0
  | 6 => 0x0
  | _ => 0x0
private def witnessWordsBranch1_0 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => witnessWordsLeaf0 n
  | 1 => witnessWordsLeaf1 n
  | 2 => witnessWordsLeaf2 n
  | 3 => witnessWordsLeaf3 n
  | 4 => witnessWordsLeaf4 n
  | 5 => witnessWordsLeaf5 n
  | 6 => witnessWordsLeaf6 n
  | _ => witnessWordsLeaf7 n
private def witnessWordsBranch1_1 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => witnessWordsLeaf8 n
  | 1 => witnessWordsLeaf9 n
  | 2 => witnessWordsLeaf10 n
  | 3 => witnessWordsLeaf11 n
  | 4 => witnessWordsLeaf12 n
  | 5 => witnessWordsLeaf13 n
  | 6 => witnessWordsLeaf14 n
  | _ => witnessWordsLeaf15 n
private def witnessWordsBranch1_2 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => witnessWordsLeaf16 n
  | 1 => witnessWordsLeaf17 n
  | 2 => witnessWordsLeaf18 n
  | 3 => witnessWordsLeaf19 n
  | 4 => witnessWordsLeaf20 n
  | 5 => witnessWordsLeaf21 n
  | 6 => witnessWordsLeaf22 n
  | _ => witnessWordsLeaf23 n
private def witnessWordsBranch1_3 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => witnessWordsLeaf24 n
  | 1 => witnessWordsLeaf25 n
  | 2 => witnessWordsLeaf26 n
  | 3 => witnessWordsLeaf27 n
  | 4 => witnessWordsLeaf28 n
  | 5 => witnessWordsLeaf29 n
  | 6 => witnessWordsLeaf30 n
  | _ => witnessWordsLeaf31 n
private def witnessWordsBranch1_4 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => witnessWordsLeaf32 n
  | 1 => witnessWordsLeaf33 n
  | 2 => witnessWordsLeaf34 n
  | 3 => witnessWordsLeaf35 n
  | 4 => witnessWordsLeaf36 n
  | 5 => witnessWordsLeaf37 n
  | 6 => witnessWordsLeaf38 n
  | _ => witnessWordsLeaf39 n
private def witnessWordsBranch1_5 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => witnessWordsLeaf40 n
  | 1 => witnessWordsLeaf41 n
  | 2 => witnessWordsLeaf42 n
  | 3 => witnessWordsLeaf43 n
  | 4 => witnessWordsLeaf44 n
  | 5 => witnessWordsLeaf45 n
  | 6 => witnessWordsLeaf46 n
  | _ => witnessWordsLeaf47 n
private def witnessWordsBranch1_6 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => witnessWordsLeaf48 n
  | 1 => witnessWordsLeaf49 n
  | 2 => witnessWordsLeaf50 n
  | 3 => witnessWordsLeaf51 n
  | 4 => witnessWordsLeaf52 n
  | 5 => witnessWordsLeaf53 n
  | 6 => witnessWordsLeaf54 n
  | _ => witnessWordsLeaf55 n
private def witnessWordsBranch1_7 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => witnessWordsLeaf56 n
  | 1 => witnessWordsLeaf57 n
  | 2 => witnessWordsLeaf58 n
  | 3 => witnessWordsLeaf59 n
  | 4 => witnessWordsLeaf60 n
  | 5 => witnessWordsLeaf61 n
  | 6 => witnessWordsLeaf62 n
  | _ => witnessWordsLeaf63 n
private def witnessWordsBranch1_8 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => witnessWordsLeaf64 n
  | 1 => witnessWordsLeaf65 n
  | 2 => witnessWordsLeaf66 n
  | 3 => witnessWordsLeaf67 n
  | 4 => witnessWordsLeaf68 n
  | 5 => 0
  | 6 => 0
  | _ => 0
private def witnessWordsBranch2_0 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => witnessWordsBranch1_0 n
  | 1 => witnessWordsBranch1_1 n
  | 2 => witnessWordsBranch1_2 n
  | 3 => witnessWordsBranch1_3 n
  | 4 => witnessWordsBranch1_4 n
  | 5 => witnessWordsBranch1_5 n
  | 6 => witnessWordsBranch1_6 n
  | _ => witnessWordsBranch1_7 n
private def witnessWordsBranch2_1 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => witnessWordsBranch1_8 n
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0
private def witnessWords (n : ℕ) : ℕ :=
  match (n / 512) % 8 with
  | 0 => witnessWordsBranch2_0 n
  | 1 => witnessWordsBranch2_1 n
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def coneWordsLeaf0 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x701c0701c0701c0701c0701c0701c0701c0701c0701c06018060140400c0200400
  | 1 => 0xd0340f0340d0380d0340c0240902c090240a024090200701c0601c0700c0701c00
  | 2 => 0x140501405014050140501404c1304c1304c1304c1304c1204802048120041104000
  | 3 => 0x160581605415054140501405816058150541504c1304c0701c0701c0701c0200400
  | 4 => 0x1e074140781d0501e074140781d04c1e074130781d04c1c06c11068190401805c00
  | 5 => 0x220841e0801f0741605414088210782007c1d0581504c22084180801f05c0701c00
  | 6 => 0x2609826098260982509425098260982609826094250942409024090240902308c00
  | _ => 0x2a0a4250a8290942a0a4250a8290942a0a4250a8290942a0a4230a82908c2809c00
private def coneWordsLeaf1 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x380e0370e0380dc360d4340cc330c8330cc320c4300bc2e0b82d0b02c0ac2409000
  | 1 => 0x3c0f03e0e83a0f4370dc340f03c0f83a0e83d0c8320bc3c0f03b0e83a0e42d0ac00
  | 2 => 0x4010045100401104310c4610040114401004410c431084010041100400fc2809c00
  | 3 => 0x4a124431284910c4c12c461284910c4a12443120471082a0a8280a42909c2308c00
  | 4 => 0x5314c5314c5314c5314c5314852148521485214451144501404f1384e1340c02000
  | 5 => 0x55150531545414c5515053154541445515051154541440d0340c024090200701c00
  | 6 => 0x5d1745d1705c1705314c531745d1745c1705c148521445b16859160571584f13400
  | _ => 0x611805517c5e1505d17053184601545f178541745c144611800717c5e01c5915800
private def coneWordsLeaf2 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x6318c6319465194661986618c6318c6519465190641906318c0c188620202809c00
  | 1 => 0x681a0661a068198681a06619c671906719c6419c6719040100281004009c410fc00
  | 2 => 0x6c1b06e1b06c1b86a1a86d1b06c1ac6c1b06b1a86a1a4631882818c6209c0c02000
  | 3 => 0x721c46a1c8711a8701bc6d1c8711a8721c46a1c06f1a4501380c1404e0204f13400
  | 4 => 0x761d87b1d8761ec7a1e4781d8761ec761d87b1e8791e0761d8771d8761d4741cc00
  | 5 => 0x802007f200801fc7b1ec78200801fc802007f1ec7b1e07e1f47c1f87d1f0771d400
  | 6 => 0x82208822108420c7f1fc782088220884210831fc7f1e082208182048105c7c1f000
  | _ => 0x8c22c7a228891e48220c782308b1e88a22479208831e08821c74218851cc1805c00
private def coneWordsLeaf3 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x8e238972489225895254942388e24c92248912409023c8e238592348d1583b0e400
  | 1 => 0xa3288a12809f27897258942749c26c9a2649824c9123c5b1604f168571345915800
  | 2 => 0xab2acad2acab2b4a92a4ac2acab2a8ab2acaa2a4a92a0a729874294a41cc5915800
  | 3 => 0xb12c0a92c4b02a4af2b8ac2c4b02a4b12c0a92bcae2a06117c591805e1580701c00
  | 4 => 0xb52d4b42d4b52d0ad2b4ac2ccb32c8b32ccb22a8aa2a0882181821c8505c741cc00
  | 5 => 0xb72dcaf2d8b62b8b42d0ac2dcb72bcb62d8ae2c8b22a022080070841f01c1805c00
  | 6 => 0xba2e8ba2e8ba2e8ba2e8ba2e8ba2ecba2e8bb2e8ba2e4b82e0412e0b80fcb82e000
  | _ => 0xc1304c1300c0300ba2e8ba2fcbf2f8bd2f4bc2ecbb2e4681a06619c67190410fc00
private def coneWordsLeaf4 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xc9334cc324cb328c9320ba30cc7318c3314c430cc22e40601402018040040600c00
  | 1 => 0xd1340ba344d02e8cc328ba344d02e8d1340ba318c42e4cf338b833cce2e00200400
  | 2 => 0xdd370c936cda320d9360ba35cd630cd5350c234cd22e40f02c060380a00c0c02000
  | 3 => 0xe1384d9380e0360c1300ba37cdf34cde378d22f8bc2e46318c0c194650206619000
  | 4 => 0xe7398eb39ce63acea3a4e839ce6394e7398e5390e3388822047c208811f01805c00
  | 5 => 0xf73d8ea3d4f43a4f33c8e83c4f0390ef3b8e33b4ec3881c0681806c1905c1104000
  | 6 => 0xf93e0fd3e4f83f4fc3fcfe3e4f83f4f93e0fd3f0fb3e8f93e03b3e4f80e4771d400
  | _ => 0x106418fc421083fd0741cfe419063f105414fb411043e90340c77409021d50140000
private def coneWordsLeaf5 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x10c4310d4310c4350c4310d4310c42d0c4310b4290a4248e2343b2388d0e45915800
  | 1 => 0x1154510c45514431134490d44510429114410a43d0e424a729459298a4158741cc00
  | 2 => 0x11d4751d4751d4751c4711b4691a4691946519461174583e0f83b0f43d0e4340bc00
  | 3 => 0x1214852047d1f4791d4751b485214811f47d1e4691945895254942409023c3b0e400
  | 4 => 0x1254952748d23499204791b495254912348d224811e458a126c4f278981349423c00
  | 5 => 0x1314c11c4c5304712f4b91b4b52c4612b4a9174a528458360d4340c4300bc2409000
  | 6 => 0x1354d5344d5354d1334cd364d5354d1354d5344cd334c81204811048120400200400
  | _ => 0x1384e13d4e1384f53a4e93c4e1384ed384e13b4e93a4e5384e1374e1384dc7c1f000
private def coneWordsLeaf6 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1415013a505404e9435093c505404e9415013a50d424e5415007c505401f13f4f800
  | 1 => 0x1455154551545515465194651545515455154551144511384e07c4e1381f1374dc00
  | 2 => 0x14a529465294a5194a52946525495114952544525495114851d37521474dd0140000
  | 3 => 0x14e5394d5394e5354e5394d5314c52d4c5314b5314c52c24090230902408c2409000
  | 4 => 0x1525454e549515395053d4d54951531525454c5414f52c2e0b0240b82c0902d0ac00
  | 5 => 0x156559565595655955555575595655956559565555454cb82e0b82e0b82e0410fc00
  | 6 => 0x1585615d561585715b5695956158575585615c56d5a565585602d561580ad0140000
  | _ => 0x1685a1695a16859d66595645896258d62589615815f579435093c50d424e53f4f800
private def coneWordsLeaf7 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x16f5bd6e5bd6f5b96f5c1645bd6f5b96f5bd6e5b56c5796b5ad6a5ad6b5a9374dc00
  | 1 => 0x1785dd6f5d9755c16959d645d1735b5725c56c58d615793d4ed374f53b4dd3c4e400
  | 2 => 0x17b5ed815e9805fd7e5f5825ed7b6057a6017f5f97d5f17b5ed3f5e9794f95754c00
  | 3 => 0x18861d8a61584625815fd826218761985611836057f5f166595645815f5793f4f800
  | 4 => 0x18d6358d6358d6358d6358f6358d6398d6358e6358d6318b62d5962d8b565374dc00
  | 5 => 0x1916458d64591635906418f64591635916458d641906316b5ad375ad6b4dd6a5a800
  | 6 => 0x19565595651946518d6358f64d9364d92649926398e6315d5742d5715c0ad5956400
  | _ => 0x19b66d9a66d9b669996659866d9b6699b66d9a665996619765c2365d9708d9665800
private def coneWordsLeaf8 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x19f67d9e6759d6719a6699867d9f6799d6759c6699a6604c12c46120471082308c00
  | 1 => 0x1a368da2685a16819e6719868da3689a1685a06799c6604511441110440fc4610800
  | 2 => 0x1a769da669da7699a5695a469da7699a769da6695a56916e5b96a5b96e5a96457800
  | 3 => 0x1aa6a9a96a9aa6a5a86a1a46a9aa6a5aa6a9a96a1a86919966598665996619665800
  | 4 => 0x1ae6b5a56b9ad695ac6ada46b9ad695ae6b5a56b1ab6918a6196462583579825f000
  | 5 => 0x1b46d1b46cdb36cda96a5a46d1b46d1b36cdb36a5a9691b26c9b16c1b06bd9866000
  | 6 => 0x1b86e1b76e1b86dceb3ace86d9b66d5b66d9b5394e5389415053f501404f87c1f000
  | _ => 0x1be6f8f36f5bd3c9b76dce86f9be3b5bd6f4ec6d5b5389bc6ec116e9b90413f4f800
private def coneWordsLeaf9 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1c0701c1701c0704fd3f4fe701c06fdc0701bf3f4fd3e83c0e82d0f03a0ac3b0e400
  | 1 => 0x1c370d0770dc341dc1704fe709c2411c2709046fdbf3e95856101561584002d0ac00
  | 2 => 0x1c9725c9721c87210d4350d71dc7719c5715c442d0b424f93e4773e0f81d43b0e400
  | 3 => 0x1d17411373dce449c97210d735cc43dcb7290e719c4424761d8741d8761cc771d400
  | 4 => 0x1d5755d4755d5751274991b74dd3749d374dd249122458701bc6d1c06f1a44f13400
  | 5 => 0x1d97652f765d94b9d87611b75dd74a5d775d28759d64582609824098260902509400
  | 6 => 0x1e1785e077ddf779d47511b775dd771db76dda749d24586e1ac281b86b09c6d1a400
  | _ => 0x1e5791d8795e4761e07791b78de2759e3789d6771da4582a0a4250a8290942809c00
private def coneWordsLeaf10 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1e97a5eb79de77a9344d1367a5e97a1e779de64d1344c9bc6e93f6edb94f81104000
  | 1 => 0x1ef7bdee7b5ed7b145515467bdef7b9ed7b5ec515455107e1f8771f47d1d47c1f000
  | 2 => 0x1f17c14a7c5f0529ee7b1467c5f0525f17c1497b9ec511034090140d02400771d400
  | 3 => 0x1f57d5f57cdf37cd56559577d5f57d1f37cdf25595654ccf33c02338ce004b82e000
  | 4 => 0x1fa7e9fb7e9fa7e5f57cd577ddf77e1f77ddf67d1f254d334cd364cd334c80200400
  | 5 => 0x2038097b806005e9fb7e5577fdfe5edfd7f1797e1f654deb7a13f7a9e64f9364c800
  | 6 => 0x2058155b812045698b62d598160556e048115a62d8b565485210151d47401374dc00
  | _ => 0x2088220982208826088218f81a0681e0681a0781a066319765d9665d976582308c00
private def coneWordsLeaf11 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x20a82a0882a0a8220a8298f82a0a81a0a82a0682a0a6314d52c235354b08d4d52c00
  | 1 => 0x20c82e0a8320b829956518f8320b82a0c82e0a64d926315053d4d5414f52c2d0ac00
  | 2 => 0x211846128461083e0e835b18461184a118420f83a0d6bd55555575555454c410fc00
  | 3 => 0x2148520e84e13835b26c9b18521483a1384e0d6c1b06bda268841681a00fd9866000
  | 4 => 0x21885dac862176ae18865a4862176b21885dab85a156917e5f5825f97d5f15754c00
  | 5 => 0x21b86e1b86e1b869a6699a486e1b86e1b86e1a699a6691906418f641906316a5a800
  | 6 => 0x21d871a88761c6a21b869a48761c6a21d871a886e1a6920981d96826076598f63000
  | _ => 0x2218861888220865b46cda487e1f85a1e87a156d1b3692128495783e0f54db16bc00
private def coneWordsBranch1_0 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => coneWordsLeaf0 n
  | 1 => coneWordsLeaf1 n
  | 2 => coneWordsLeaf2 n
  | 3 => coneWordsLeaf3 n
  | 4 => coneWordsLeaf4 n
  | 5 => coneWordsLeaf5 n
  | 6 => coneWordsLeaf6 n
  | _ => coneWordsLeaf7 n
private def coneWordsBranch1_1 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => coneWordsLeaf8 n
  | 1 => coneWordsLeaf9 n
  | 2 => coneWordsLeaf10 n
  | 3 => coneWordsLeaf11 n
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0
private def coneWords (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => coneWordsBranch1_0 n
  | 1 => coneWordsBranch1_1 n
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def possible (c : Fin 96) (d : Digits) : List (Fin 96) :=
  let addr := 9*d.1.val + 3*d.2.1.val + d.2.2.val
  let b := witnessWords (((coneWords c.val) >>> (10*addr)) % 1024)
  (List.range (b.log2/7 + 1)).map fun j =>
    ⟨(((b >>> (7*j)) % 128) - 1) % 96, Nat.mod_lt _ (by decide)⟩

private abbrev slopes (c : Fin 96) (d : Digits) (t : Fin 96) : Prop :=
  (1 < d.1.val → dot (g t) (ray (activeRay c 0)) = (length (activeRay c 0) : ℤ)) ∧
  (1 < d.2.1.val → dot (g t) (ray (activeRay c 1)) = (length (activeRay c 1) : ℤ)) ∧
  (1 < d.2.2.val → dot (g t) (ray (activeRay c 2)) = (length (activeRay c 2) : ℤ))

private def candidates (c : Fin 96) (d : Digits) (p : Vec) : List (Fin 96 × ℤ) :=
  ((possible c d).filter (fun t => decide (slopes c d t))).map (fun t => (t, dot (g t) p))

private def checkAt (c : Fin 96) (d : Digits) : Bool :=
  let p := decode (c,d)
  if FastChart.locate p != c then true else
    let options := candidates c d p
    (List.finRange 96).all fun s =>
      options.any fun o => h o.1 s + o.2 == (TscTable.anchorDist p s : ℤ)

private abbrev block (c : Fin 96) : Prop := ∀ d : Digits, checkAt c d = true
private abbrev Checked := {c : Fin 96 // block c}

private theorem candidates_sound (c : Fin 96) (d : Digits)
    (hc : FastChart.locate (decode (c,d)) = c) (ok : checkAt c d = true) (s : Tsc.Label) :
    ∃ t, h t s + dot (g t) (decode (c,d)) = (TscTable.anchorDist (decode (c,d)) s : ℤ) ∧
      slopes c d t := by
  have hfalse : ¬ (FastChart.locate (decode (c,d)) != c) = true := by simp [hc]
  rw [checkAt, if_neg hfalse] at ok
  have hs := List.all_eq_true.mp ok s (List.mem_finRange s)
  obtain ⟨o, ho, hv⟩ := List.any_eq_true.mp hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
  exact ⟨t, by simpa using hv, of_decide_eq_true (List.mem_filter.mp ht).2⟩

private theorem tight_of_blocks (checked : ∀ c, block c)
    (a : fan.AnchorCell) (s : Tsc.Label) : ∃ t,
    h t s + dot (g t) a.val = (TscTable.anchorDist a.val s : ℤ) ∧
      ∀ i, 1 < fan.coord a.val i → dot (g t) (ray i) = (length i : ℤ) := by
  let u := anchorCodes model FastChart.locate FastChart.locates reconstruct a
  have hd : decode u.val = a.val := decode_encode model FastChart.locate FastChart.locates reconstruct a
  obtain ⟨h0,h1,h2,hc⟩ := (correct_iff _ _).mp u.property
  have hp : hasPoint u.val.1 (decode u.val) = true := hc ▸ FastChart.locates (decode u.val)
  obtain ⟨t,ht,hs⟩ := candidates_sound u.val.1 u.val.2 hc (checked _ _) s
  refine ⟨t, by simpa only [hd] using ht, ?_⟩
  intro i hi
  rw [← hd] at hi
  by_cases hh : ∃ j, activeRay u.val.1 j = i
  · obtain ⟨j,rfl⟩ := hh
    rw [model.on_row _ _ hp j] at hi
    fin_cases j
    · change (1 : ℚ) < (dot (row1 u.val.1 0) (decode u.val) : ℚ) at hi
      rw [h0] at hi
      exact hs.1 (by exact_mod_cast hi)
    · change (1 : ℚ) < (dot (row1 u.val.1 1) (decode u.val) : ℚ) at hi
      rw [h1] at hi
      exact hs.2.1 (by exact_mod_cast hi)
    · change (1 : ℚ) < (dot (row1 u.val.1 2) (decode u.val) : ℚ) at hi
      rw [h2] at hi
      exact hs.2.2 (by exact_mod_cast hi)
  · push Not at hh
    rw [model.off_row _ _ hp _ hh] at hi
    norm_num at hi

set_option maxHeartbeats 0 in
private def checked00 : Checked := ⟨0, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked01 : Checked := ⟨1, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked02 : Checked := ⟨2, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked03 : Checked := ⟨3, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked04 : Checked := ⟨4, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked05 : Checked := ⟨5, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked06 : Checked := ⟨6, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked07 : Checked := ⟨7, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked08 : Checked := ⟨8, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked09 : Checked := ⟨9, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked10 : Checked := ⟨10, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked11 : Checked := ⟨11, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked12 : Checked := ⟨12, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked13 : Checked := ⟨13, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked14 : Checked := ⟨14, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked15 : Checked := ⟨15, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked16 : Checked := ⟨16, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked17 : Checked := ⟨17, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked18 : Checked := ⟨18, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked19 : Checked := ⟨19, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked20 : Checked := ⟨20, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked21 : Checked := ⟨21, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked22 : Checked := ⟨22, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked23 : Checked := ⟨23, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked24 : Checked := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked25 : Checked := ⟨25, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked26 : Checked := ⟨26, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked27 : Checked := ⟨27, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked28 : Checked := ⟨28, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked29 : Checked := ⟨29, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked30 : Checked := ⟨30, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked31 : Checked := ⟨31, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked32 : Checked := ⟨32, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked33 : Checked := ⟨33, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked34 : Checked := ⟨34, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked35 : Checked := ⟨35, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked36 : Checked := ⟨36, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked37 : Checked := ⟨37, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked38 : Checked := ⟨38, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked39 : Checked := ⟨39, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked40 : Checked := ⟨40, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked41 : Checked := ⟨41, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked42 : Checked := ⟨42, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked43 : Checked := ⟨43, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked44 : Checked := ⟨44, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked45 : Checked := ⟨45, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked46 : Checked := ⟨46, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked47 : Checked := ⟨47, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked48 : Checked := ⟨48, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked49 : Checked := ⟨49, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked50 : Checked := ⟨50, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked51 : Checked := ⟨51, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked52 : Checked := ⟨52, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked53 : Checked := ⟨53, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked54 : Checked := ⟨54, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked55 : Checked := ⟨55, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked56 : Checked := ⟨56, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked57 : Checked := ⟨57, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked58 : Checked := ⟨58, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked59 : Checked := ⟨59, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked60 : Checked := ⟨60, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked61 : Checked := ⟨61, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked62 : Checked := ⟨62, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked63 : Checked := ⟨63, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked64 : Checked := ⟨64, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked65 : Checked := ⟨65, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked66 : Checked := ⟨66, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked67 : Checked := ⟨67, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked68 : Checked := ⟨68, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked69 : Checked := ⟨69, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked70 : Checked := ⟨70, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked71 : Checked := ⟨71, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked72 : Checked := ⟨72, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked73 : Checked := ⟨73, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked74 : Checked := ⟨74, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked75 : Checked := ⟨75, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked76 : Checked := ⟨76, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked77 : Checked := ⟨77, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked78 : Checked := ⟨78, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked79 : Checked := ⟨79, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked80 : Checked := ⟨80, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked81 : Checked := ⟨81, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked82 : Checked := ⟨82, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked83 : Checked := ⟨83, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked84 : Checked := ⟨84, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked85 : Checked := ⟨85, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked86 : Checked := ⟨86, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked87 : Checked := ⟨87, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked88 : Checked := ⟨88, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked89 : Checked := ⟨89, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked90 : Checked := ⟨90, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked91 : Checked := ⟨91, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked92 : Checked := ⟨92, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked93 : Checked := ⟨93, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked94 : Checked := ⟨94, by decide +kernel⟩

set_option maxHeartbeats 0 in
private def checked95 : Checked := ⟨95, by decide +kernel⟩

private theorem all_blocks (c : Fin 96) : block c := by
  fin_cases c
  · exact checked00.property
  · exact checked01.property
  · exact checked02.property
  · exact checked03.property
  · exact checked04.property
  · exact checked05.property
  · exact checked06.property
  · exact checked07.property
  · exact checked08.property
  · exact checked09.property
  · exact checked10.property
  · exact checked11.property
  · exact checked12.property
  · exact checked13.property
  · exact checked14.property
  · exact checked15.property
  · exact checked16.property
  · exact checked17.property
  · exact checked18.property
  · exact checked19.property
  · exact checked20.property
  · exact checked21.property
  · exact checked22.property
  · exact checked23.property
  · exact checked24.property
  · exact checked25.property
  · exact checked26.property
  · exact checked27.property
  · exact checked28.property
  · exact checked29.property
  · exact checked30.property
  · exact checked31.property
  · exact checked32.property
  · exact checked33.property
  · exact checked34.property
  · exact checked35.property
  · exact checked36.property
  · exact checked37.property
  · exact checked38.property
  · exact checked39.property
  · exact checked40.property
  · exact checked41.property
  · exact checked42.property
  · exact checked43.property
  · exact checked44.property
  · exact checked45.property
  · exact checked46.property
  · exact checked47.property
  · exact checked48.property
  · exact checked49.property
  · exact checked50.property
  · exact checked51.property
  · exact checked52.property
  · exact checked53.property
  · exact checked54.property
  · exact checked55.property
  · exact checked56.property
  · exact checked57.property
  · exact checked58.property
  · exact checked59.property
  · exact checked60.property
  · exact checked61.property
  · exact checked62.property
  · exact checked63.property
  · exact checked64.property
  · exact checked65.property
  · exact checked66.property
  · exact checked67.property
  · exact checked68.property
  · exact checked69.property
  · exact checked70.property
  · exact checked71.property
  · exact checked72.property
  · exact checked73.property
  · exact checked74.property
  · exact checked75.property
  · exact checked76.property
  · exact checked77.property
  · exact checked78.property
  · exact checked79.property
  · exact checked80.property
  · exact checked81.property
  · exact checked82.property
  · exact checked83.property
  · exact checked84.property
  · exact checked85.property
  · exact checked86.property
  · exact checked87.property
  · exact checked88.property
  · exact checked89.property
  · exact checked90.property
  · exact checked91.property
  · exact checked92.property
  · exact checked93.property
  · exact checked94.property
  · exact checked95.property

/- On each anchor, the lower bound is tight on a single affine function
that also gives the exact cost on all freely extendible directions. -/
theorem tight (a : fan.AnchorCell) (s : Tsc.Label) : ∃ c,
    h c s + dot (g c) a.val = (TscTable.anchorDist a.val s : ℤ) ∧
      ∀ i, 1 < fan.coord a.val i → dot (g c) (ray i) = (length i : ℤ) :=
  tight_of_blocks all_blocks a s

end OpenMath.A033616.TscSupportTight

/-! Distance certificates for the TSC net from supporting linear functions.
A feasible potential bounds the length of every walk from below. A path to an
anchor and cycles returning to label zero realize the opposite inequality. -/

namespace OpenMath.A033616.TscSupport

open Tsc TscData
open OpenMath.A299896

private def linear (g : Cell) : Cell →+ ℤ where
  toFun := dot g
  map_zero' := by simp [dot]
  map_add' := by
    rintro ⟨x,y,z⟩ ⟨a,b,c⟩
    simp [dot]
    ring

private theorem walk_bound (f : Vertex → ℤ)
    (step : ∀ x y, graph.Adj x y → f y ≤ f x + 1) {u v : Vertex} (w : graph.Walk u v) :
    f v ≤ f u + (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons a b c e w ih =>
    have h := step a b e
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/- An integer supporting function at the root gives a lower bound on the
extended graph distance, including the case of an unreachable vertex. -/
theorem lower (g : Cell) (h : Label → ℤ) (root_zero : h 0 = 0)
    (feasible : ∀ s, ∀ e ∈ moves s, h e.1 - h s + dot g e.2 ≤ 1)
    (p : Cell) (s : Label) (d : ℕ) (value : h s + dot g p = d) :
    (d : ℕ∞) ≤ graph.edist origin (s,p) := by
  let f (x : Vertex) := h x.1 + linear g x.2
  have step (x y : Vertex) (he : graph.Adj x y) : f y ≤ f x + 1 := by
    have hh := feasible x.1 (y.1, y.2-x.2) he
    change h y.1 - h x.1 + linear g (y.2-x.2) ≤ 1 at hh
    rw [map_sub] at hh
    dsimp [f]
    omega
  rw [graph.edist_eq_sInf, le_sInf_iff]
  rintro _ ⟨w,rfl⟩
  have hwalk := walk_bound f step w
  change h s + dot g p ≤ h 0 + dot g 0 + (w.length : ℤ) at hwalk
  have hnat : d ≤ w.length := by
    simpa only [value, root_zero, show dot g 0 = 0 from (linear g).map_zero,
      zero_add, Nat.cast_le] using hwalk
  change (d : ℕ∞) ≤ (w.length : ℕ∞)
  exact_mod_cast hnat

/- Translation of a walk preserves its length and every move. -/
private def translation (k : Cell) : graph →g graph where
  toFun x := (x.1, k+x.2)
  map_rel' {x y} h := by
    change (y.1, (k+y.2)-(k+x.2)) ∈ moves x.1
    change (y.1, y.2-x.2) ∈ moves x.1 at h
    simpa only [add_sub_add_left_eq_sub] using h

private theorem translated_le (k : Cell) (x y : Vertex) :
    graph.edist ((translation k) x) ((translation k) y) ≤ graph.edist x y := by
  rw [graph.edist_eq_sInf (u := x) (v := y), le_sInf_iff]
  rintro _ ⟨w,rfl⟩
  simpa only [SimpleGraph.Walk.length_map] using graph.edist_le (w.map (translation k))

/- Prepend a path returning to label zero, then translate the remaining path. -/
theorem append_from_root {a b : Cell} {s : Label} {m n : ℕ}
    (ha : graph.edist origin (0,a) ≤ (m : ℕ∞))
    (hb : graph.edist origin (s,b) ≤ (n : ℕ∞)) :
    graph.edist origin (s,a+b) ≤ ((m+n : ℕ) : ℕ∞) := by
  have ht := translated_le a origin (s,b)
  change graph.edist (0,a+0) (s,a+b) ≤ graph.edist origin (s,b) at ht
  rw [add_zero] at ht
  rw [Nat.cast_add]
  exact (graph.edist_triangle (u := origin) (v := (0,a)) (w := (s,a+b))).trans
    (add_le_add ha (ht.trans hb))

private theorem repeat_cycle {v : Cell} {l : ℕ}
    (h : graph.edist origin (0,v) ≤ (l : ℕ∞)) (n : ℕ) :
    graph.edist origin (0,n • v) ≤ ((n*l : ℕ) : ℕ∞) := by
  induction n with
  | zero => simp [origin]
  | succ n ih =>
    simpa only [succ_nsmul, Nat.succ_mul] using append_from_root ih h

private theorem sum_cycles {I : Type*} [DecidableEq I] (v : I → Cell) (l k : I → ℕ)
    (cycles : ∀ i, graph.edist origin (0,v i) ≤ (l i : ℕ∞)) (S : Finset I) :
    graph.edist origin (0,∑ i ∈ S, k i • v i) ≤ ((∑ i ∈ S, k i*l i : ℕ) : ℕ∞) := by
  induction S using Finset.induction_on with
  | empty => simp [origin]
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using append_from_root (repeat_cycle (cycles i) (k i)) ih

/- A finite collection of predecessor witnesses bounds the distance at every
vertex in the collection. The witnesses may include vertices outside the
anchor set. -/
theorem upper_of_predecessors (good : Vertex → Prop) (d : Vertex → ℕ)
    (zero : ∀ x, good x → d x = 0 → x = origin)
    (pred : ∀ x, good x → d x ≠ 0 → ∃ y, good y ∧ graph.Adj x y ∧ d y + 1 = d x)
    (x : Vertex) (hx : good x) : graph.edist origin x ≤ (d x : ℕ∞) := by
  suffices aux : ∀ n y, good y → d y = n → graph.edist origin y ≤ (n : ℕ∞) from
    aux _ x hx rfl
  intro n
  induction n with
  | zero =>
    intro y hy hz
    rw [zero y hy hz, graph.edist_self]
    simp
  | succ n ih =>
    intro y hy hz
    obtain ⟨z,hzgood,hzy,heq⟩ := pred y hy (by omega)
    have hz' : d z = n := by omega
    have near : graph.edist z y = 1 := graph.edist_eq_one_iff_adj.mpr hzy.symm
    have ht := graph.edist_triangle (u := origin) (v := z) (w := y)
    rw [near] at ht
    simpa only [Nat.cast_succ] using ht.trans (add_le_add (ih z hzgood hz') le_rfl)

private theorem ray_occurs : ∀ i : Fin 50, ∃ (c : Fin 96) (j : Fin 3), activeRay c j = i := by
  decide +kernel

private theorem ray_is_anchor (i : Fin 50) : ∀ k, fan.coord (ray i) k ≤ 2 := by
  obtain ⟨c,j,hj⟩ := ray_occurs i
  have hi : i ∈ fan.active c := mem_raySet.mpr ⟨j,hj⟩
  have dual := fan.dual c i hi
  have pos (k) : 0 ≤ fan.row c k (fan.ray i) := by
    rw [dual k]
    split_ifs <;> norm_num
  intro k
  rw [← model.ray_eq i,fan.coord_eq_row pos k, dual k]
  split_ifs <;> norm_num

private theorem ray_value : ∀ i : Fin 50, TscTable.anchorDist (ray i) 0 = length i := by
  decide +kernel

/- Each unit ray is already an anchor. The finite anchor-path certificate
therefore supplies all fifty closed-label paths used for translation. -/
theorem cycles_of_anchors (anchors : ∀ (a : fan.AnchorCell) (s : Label),
    graph.edist origin (s,a.val) ≤ (TscTable.anchorDist a.val s : ℕ∞)) :
    ∀ i, graph.edist origin (0,ray i) ≤ (length i : ℕ∞) := by
  intro i
  have h := anchors ⟨ray i,ray_is_anchor i⟩ 0
  change graph.edist origin (0,ray i) ≤ (TscTable.anchorDist (ray i) 0 : ℕ∞) at h
  simpa only [ray_value] using h

set_option maxHeartbeats 1200000 in
/- Distances on the infinite graph from finite anchor distances, feasible
edge potentials, and paths along the fifty rays. Each label of an anchor can
choose its own supporting function. -/
theorem metric (g : Fin 96 → Cell) (h : Fin 96 → Label → ℤ)
    (root_zero : ∀ c, h c 0 = 0)
    (feasible : ∀ c s, ∀ e ∈ moves s, h c e.1 - h c s + dot (g c) e.2 ≤ 1)
    (saturates : ∀ (a : fan.AnchorCell) (s : Label), ∃ c,
      h c s + dot (g c) a.val = (TscTable.anchorDist a.val s : ℤ) ∧
      ∀ i, 1 < fan.coord a.val i → dot (g c) (ray i) = (length i : ℤ))
    (anchors : ∀ (a : fan.AnchorCell) (s : Label),
      graph.edist origin (s,a.val) ≤ (TscTable.anchorDist a.val s : ℕ∞))
    (cycles : ∀ i, graph.edist origin (0,ray i) ≤ (length i : ℕ∞))
    (x : Vertex) : graph.edist origin x = (TscTable.distance x.2 x.1 : ℕ∞) := by
  rcases x with ⟨s,p⟩
  let a := fan.cell p
  let k := fan.excess 2 p
  let w := ∑ i, k i • ray i
  let n := ∑ i, k i * length i
  let b := TscTable.anchorDist a.val s
  have p_eq : p = a.val+w := by
    change p = (p-∑ i, k i • fan.ray i) + ∑ i, k i • ray i
    simp_rw [model.ray_eq]
    abel
  have d_eq : TscTable.distance p s = b+n :=
    (model.value_eq_distance (fun t q => TscTable.anchorDist q t) p s).symm
  change graph.edist origin (s,p) = (TscTable.distance p s : ℕ∞)
  rw [d_eq]
  apply le_antisymm
  · have hsum := sum_cycles ray length k cycles Finset.univ
    have hh := append_from_root hsum (anchors a s)
    change graph.edist origin (s,w+a.val) ≤ ((n+b : ℕ) : ℕ∞) at hh
    rw [show w+a.val = p by rw [add_comm]; exact p_eq.symm] at hh
    simpa only [Nat.add_comm n b] using hh
  · obtain ⟨c,base,slope⟩ := saturates a s
    apply lower (g c) (h c) (root_zero c) (feasible c) p s (b+n)
    have weight : linear (g c) w = (n : ℤ) := by
      simp only [w, n, map_sum, Nat.cast_sum, Nat.cast_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_nsmul, nsmul_eq_mul]
      by_cases hi : k i = 0
      · simp [hi]
      · have hs := slope i (fan.excess_free hi)
        change linear (g c) (ray i) = _ at hs
        rw [hs]
    change h c s + linear (g c) p = _
    rw [p_eq, map_add, weight, Nat.cast_add]
    change h c s + (dot (g c) a.val + (n : ℤ)) = (b : ℤ) + n
    omega

end OpenMath.A033616.TscSupport

/-! The tight affine supports and attainable anchor distances give
both conjectures on the original T1 graph. -/
namespace OpenMath.A033616

open Tsc TscData

theorem source_of_anchor_paths (anchors : ∀ (a : fan.AnchorCell) (s : Label),
    graph.edist origin (s,a.val) ≤ (TscTable.anchorDist a.val s : ℕ∞)) :
    type_of% @OMA.S_oeis_a033616.main :=
  TscRecurrence.main_of_gf (TscHistogram.root_of_ledger model TscHistogram.ledger_checked
    (TscSupport.metric TscSupportData.g TscSupportData.h TscSupportData.zero
      TscSupportData.edge TscSupportTight.tight anchors (TscSupport.cycles_of_anchors anchors)))

end OpenMath.A033616

/-! A six-bit ray number certifies an entire anchor row. The remaining
rows choose one of four graph neighbors for each label. For the few labels
where this choice cannot shorten the path, the verifier tries a ray. -/

namespace OpenMath.A033616.TscSupportUpper
open Tsc TscData

private def pointerRowsBlock1 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x9c0026000000000000000000000000000000000000
  | _ => 0

private def pointerRowsBlock2 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x9c00000006c0000000000000000000000000000000
  | 1 => 0
  | 2 => 0x1c000700000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock4 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x4e26000000000000000000000000000000000000

private def pointerRowsBlock5 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x54000006c0000000000000000000000000000000
  | 2 => 0x1c000700000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock8 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4e2a150000000000000000000000000000000000
  | 1 => 0x4e000006c0000000000000000000000000000000
  | 2 => 0x2a000a80000000000000000000000000000000
  | 3 => 0xe0700000000000000000000000000000000
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock11 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4e00130000000000000000000000000000000000
  | 1 => 0x27150000000000000000000000000000000000
  | 2 => 0x4e2a000a83600000000000000000000000000000
  | 3 => 0xe0700000000000000000000000000000000
  | 4 => 0xe0003800000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock13 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x8c0023000000000000000000000000000000000000
  | _ => 0

private def pointerRowsBlock14 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x27130000000000000000000000000000000000
  | 2 => 0x27150a80000000000000000000000000000000
  | 3 => 0x2b150a83600000000000000000000000000000
  | 4 => 0x9c00000e0703800000380000000000000000000000
  | 5 => 0
  | 6 => 0x1c000000000000380000000000000000000000
  | _ => 0

private def pointerRowsBlock16 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x4623000000000000000000000000000000000000

private def pointerRowsBlock17 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4c00130000000000000000000000000000000000
  | 1 => 0
  | 2 => 0x27150a80000000000000000000000000000000
  | 3 => 0x27150a83600000000000000000000000000000
  | 4 => 0x4e001587054000d8000000000000000000000000
  | 5 => 0x5600000703800000380000000000000000000000
  | 6 => 0x1c0e00000000d8380000000000000000000000
  | _ => 0

private def pointerRowsBlock19 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x27000000023000000000000540000000140000000000000000000000
  | _ => 0

private def pointerRowsBlock20 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x27000000000000004623118000000000000005000000000000000000
  | 1 => 0x26130000000000000000000000000000000000
  | 2 => 0x27000980000000000000000000000000000000
  | 3 => 0x138a80000000000000000000000000000000
  | 4 => 0x27000000027158a8541b00000000a000000000000000000
  | 5 => 0x4e2b0007038000d8380000000000000000000000
  | 6 => 0x2b0e070001c0d8380000000000000000000000
  | _ => 0xe0000000000380000000000000000000000

private def pointerRowsBlock21 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x70000000000000e000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x4c0013000000000000000000
  | _ => 0

private def pointerRowsBlock22 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x190000000118000000000540000000140000000000000000000000

private def pointerRowsBlock23 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x9c4e001388c0000000642a000a8140000000000000000000000
  | 1 => 0x1889c0000000000023118000000000000a05000000000000000000
  | 2 => 0x4e00000000026130980000000001400000000000000000000
  | 3 => 0x138980000000000000000000000000000000
  | 4 => 0x138000000138a85400000001400000000000000000000
  | 5 => 0x1609c0027158ac541b0d8001c0a000000000000000000
  | 6 => 0x2b15870381c0d8380000000000000000000000
  | _ => 0xe07000000d8380000000000000000000000

private def pointerRowsBlock24 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x700000000001c00000000000000000000
  | 2 => 0x7c380000000220e000000000000000000
  | 3 => 0
  | 4 => 0xe0003800000000000000000000
  | 5 => 0x4c2600000000000000000000
  | 6 => 0x4c0013000000000000000000
  | _ => 0

private def pointerRowsBlock25 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x24000000023000000000000540000000140000000000000000000000
  | _ => 0x178000000118000000000540000000140000000000000000000000

private def pointerRowsBlock26 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xc800000008c0000000540000000140000000000000000000000
  | 1 => 0x64fa000bc46000008c2a000a8140000000000000000000000
  | 2 => 0x28140c462271389c4e231188c32150c8140a05028140000000000000
  | 3 => 0x31138000000130980000000281400000000000000000000
  | 4 => 0x9c000013b7d8800000280000000000000000000000
  | 5 => 0xb04e0013b88541b000381400000000000000000000
  | 6 => 0x28140b05827158ac38ad0d8381c0a050280000000000000
  | _ => 0x16070381c0d8380000000000000000000000

private def pointerRowsBlock27 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x700000000380000000000000000000000
  | 1 => 0x7c3800000441c00000000000000000000
  | 2 => 0x7c3e1c00070220e000000000000000000
  | 3 => 0x7400000e0700000070000000000000000
  | 4 => 0x7400000f84ca400000380000000000000
  | 5 => 0x4c2600000000000000000000
  | 6 => 0x4c0013000000000000000000
  | _ => 0x4c0000088000000000000000

private def pointerRowsBlock28 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4c00000003c0000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock29 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x9048001208c0000000542a000a8140000000000000000000000
  | 1 => 0x642f000bc46000008c2a000a8140000000000000000000000
  | 2 => 0x327c8005e230008c2a000a8140000000000000000000000
  | 3 => 0xa05032193b1ea2f1188c46153b0140a05028000000000000000
  | 4 => 0x5028188c44e2713b6d7c190c828140a050000000000000000
  | 5 => 0x62270009d8a000c8280000000000000000000000
  | 6 => 0x140a0582c138ad96a845038140a050000000000000000
  | _ => 0xa0502c16330381c480381c0e050000000000000000

private def pointerRowsBlock30 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb038000e0380000000000000000000000
  | 1 => 0x7c3e1c0e0441c00000000000000000000
  | 2 => 0x743e1f0e1bc220e000000000000000000
  | 3 => 0x743a000f9c80011070000000000000000
  | 4 => 0x3a000f84ca200078000000000000000
  | 5 => 0xe84c2611000000000000000000
  | 6 => 0xe84c0013078000000000000000
  | _ => 0x4c0000078000000000000000

private def pointerRowsBlock31 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x840021000000000000000000000000000000000000
  | _ => 0x4221000000000000000000000000000000000000

private def pointerRowsBlock32 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x30000000000000004621108000000000000005000000000000000000
  | 1 => 0x180c00000000000023108000000000000a05000000000000000000
  | 2 => 0x28140c060321209048231188c2a150b0140a05028140000000000000
  | 3 => 0xa05032193e05e2f1188c4615398140a05028000000000000000
  | 4 => 0x28140c9b8f11788c46153b8140a05000000000000000000
  | 5 => 0x140a1eef37636d7e9f3f968820b000000000000000000
  | 6 => 0xa050317709d8ca442828140a000000000000000000
  | _ => 0x50281631d98a9458381c0a000000000000000000

private def pointerRowsBlock33 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x28160b1541c488381c0e000000000000000000
  | 1 => 0x502c160743eb0390441c0e0180c0000000000000
  | 2 => 0xa0582c0e8743a1f4a9b4220e0700c0603000000000
  | 3 => 0x1d0e8003a1d4b1c0220f000380600000000000
  | 4 => 0x1d00000001d0e84ca00f000000003000000000
  | 5 => 0xe84c260f000000000000000000
  | 6 => 0x4c2613000000000000000000
  | _ => 0x2612000000000000000000

private def pointerRowsBlock34 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2612090000000000000000
  | 1 => 0x12090000000000000000
  | 2 => 0x12000480000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock35 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4200108000000000000000000000000000000000
  | 1 => 0x21108000000000000000000000000000000000
  | 2 => 0x6000000000024108840000000000c00000000000000000000
  | 3 => 0x30180000000120840000000580c00000000000000000000
  | 4 => 0x5028180c1e824123556a160b14c0c06030000000000000000
  | 5 => 0x140a1ecf274b61749a3c158160b000000000000000000
  | 6 => 0x502876b7180a04016c1600000000000000000000
  | _ => 0x28143818ea54317c1600000000000000000000

private def pointerRowsBlock36 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1438d9aaa4618c8a00000000000000000000
  | 1 => 0x28168b43aae4919c9403018000000000000000
  | 2 => 0x502d168743a1d4a1a81e0f0180c0600000000000
  | 3 => 0xe874001d0e9b81e000780c0000000000000
  | 4 => 0xe80000000e9c49e00000000600000000000
  | 5 => 0x742400000000000000000000
  | 6 => 0x742412000000000000000000
  | _ => 0x2412000000000000000000

private def pointerRowsBlock37 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2400090000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock38 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x21000840000000000000000000000000000000
  | 3 => 0x108840000000000000000000000000000000
  | 4 => 0xc00000120856400000180000000000000000000000
  | 5 => 0x60f0000916c000b0180000000000000000000000
  | 6 => 0xa0503075365769b3c8180c06000000000000000000
  | _ => 0x281437582a14082c1600000000000000000000

private def pointerRowsBlock39 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xa190a6439800000000000000000000000
  | 1 => 0x143919cab469908c38000000000000000000
  | 2 => 0x28168b43a1d499a01e030180c0000000000000
  | 3 => 0x743a000e9ac000f018000000000000000
  | 4 => 0x7400000e8489c000000c0000000000000
  | 5 => 0x482400000000000000000000
  | 6 => 0x480012000000000000000000
  | _ => 0

private def pointerRowsBlock41 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4200108000000000000000000000000000000000
  | 1 => 0x21108000000000000000000000000000000000
  | 2 => 0x2410ac80000000000000000000000000000000
  | 3 => 0x123440000000000000000000000000000000
  | 4 => 0x180000000123496200000000c00000000000000000000
  | 5 => 0xc060001234d6616000180c00000000000000000000
  | 6 => 0x140a06030743596e980b0180c06030000000000000000
  | _ => 0x502875b69789c3d15c0c06000000000000000000

private def pointerRowsBlock42 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1437984a2411701600000000000000000000
  | 1 => 0x1438592a744184860b000000000000000000
  | 2 => 0x143959eac471948e391a8000000000000000
  | 3 => 0x2877b99a0af361a4963b1b0d06600000000000
  | 4 => 0x502d168743a1d0e9b09a0f0783c0603018000000
  | 5 => 0xe8740000000482400000001e03000000000
  | 6 => 0xe8000000000482412000000000018000000
  | _ => 0x2412000000000000000000

private def pointerRowsBlock43 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2400090000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x800020000000000000000000000000000000000000
  | _ => 0x4020000000000000000000000000000000000000

private def pointerRowsBlock44 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4020100000000000000000000000000000000000
  | 1 => 0x20100000000000000000000000000000000000
  | 2 => 0x20100800000000000000000000000000000000
  | 3 => 0x22100802c00000000000000000000000000000
  | 4 => 0x25000000022110804014000000006000000000000000000
  | 5 => 0x1289400241108840140a0000c06000000000000000000
  | 6 => 0x25128944a257388968970a01c0c06030180000000000000
  | _ => 0x944a2512b5d70173a01c0e06030000000000000000

private def pointerRowsBlock45 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x25128957a9d3d81c0e07000000000000000000
  | 1 => 0x28148a586a3418300402010000000000000000
  | 2 => 0x28148a5941a449201837010080000000000000
  | 3 => 0x28170b85c1e47998903a008040200000000000
  | 4 => 0x28170b85c1e0f0409804020040201000000000
  | 5 => 0x502e170b85c1e0f040203d020100201008040000
  | 6 => 0xa05a2d0e8743a1d0e8402010078100801008040201
  | _ => 0x1d0e8000000000002010000000000000040200

private def pointerRowsBlock46 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1d000000000000002010080000000000000001
  | 1 => 0x10080000000000000000
  | 2 => 0x10000400000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock47 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x4000000580000000000000000000000000000000
  | 2 => 0x4420000802800000000000000000000000000000
  | 3 => 0x22100802800000000000000000000000000000
  | 4 => 0x44001108040000a0000000000000000000000000
  | 5 => 0x4822000882e000a01c0000000000000000000000
  | 6 => 0x25110882e170a01c0000000000000000000000
  | _ => 0x12b502e170a01c0000000000000000000000

private def pointerRowsBlock48 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x9572000b81c0000000000000000000000
  | 1 => 0x4a25128944a9e3e0200e02010080000000000000
  | 2 => 0x5029148a4341a421741802010080400000000000
  | 3 => 0xa434000d188000c060000000000000000
  | 4 => 0x5029148b8341a0d0409204060040201008000000
  | 5 => 0x502e170b83c1e0f040203c020100201008040000
  | 6 => 0xb83c000f0400010020000801000000000
  | _ => 0xb83c000f0400000080100004008000000

private def pointerRowsBlock49 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x743a000e84000000003c0800020040000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock50 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x800000000500000000000000000000000000000000
  | 1 => 0x4000000500000000000000000000000000000000
  | 2 => 0x20000800000000000000000000000000000000
  | 3 => 0x1005c0000000000000000000000000000000
  | 4 => 0x8800001105c2e000001c0000000000000000000000
  | 5 => 0x44000005c2e000001c0000000000000000000000
  | 6 => 0x221105c00170a01c0000000000000000000000
  | _ => 0x1285c00000a01c0000000000000000000000

private def pointerRowsBlock51 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x9400000001c0000000000000000000000
  | 1 => 0x9430990b8200e00000000000000000000
  | 2 => 0x944a251286834183e9601007010080402000000000
  | 3 => 0x14868001a0d1781800010080000000000000
  | 4 => 0x6800000d0348800000300000000000000
  | 5 => 0x148680000000401a00000000201000000000
  | 6 => 0xa0522917068341a0d0402010020100801008040201
  | _ => 0x783c000f0400000080100004008000000

private def pointerRowsBlock52 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x780000000400000000100000000040000
  | 1 => 0x780000000400000000000800000000200
  | 2 => 0x740000000400000000000004000000001
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock53 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x200005c0000000000000000000000000000000
  | 3 => 0xb85c0000000000000000000000000000000
  | 4 => 0xb8002e00000000000000000000000000000
  | 5 => 0
  | 6 => 0x220b80000000a01c0000000000000000000000
  | _ => 0xb80000000001c0000000000000000000000

private def pointerRowsBlock54 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x603000000200e00000000000000000000
  | 2 => 0x6830183a9501007000000000000000000
  | 3 => 0x250d00034183f1641808000080400000000000
  | 4 => 0xd00000000d0348400000000400000000000
  | 5 => 0x341a00000000000000000000
  | 6 => 0xd0000000000401a0d000000000008000000
  | _ => 0x290d000000000000200d000000000000040200

private def pointerRowsBlock55 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x6834000d0400000000100800020040000
  | 1 => 0x780000000400000000000800000000200
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock56 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x170005c0000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x170000000000001c0000000000000000000000
  | _ => 0

private def pointerRowsBlock57 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x600000000000e00000000000000000000
  | 2 => 0x6030180005c1007000000000000000000
  | 3 => 0x6830000c1540008038000000000000000
  | 4 => 0x1a0000000180d024800c000000002000000000
  | 5 => 0x341a00000000000000000000
  | 6 => 0x34000d000000000000000000
  | _ => 0x1a0d000000000000000000

private def pointerRowsBlock58 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1a00000000000000200d068000000000000001
  | 1 => 0
  | 2 => 0x680000000400000000000004000000001
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock60 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x603000000001007000000000000000000
  | 3 => 0x6000000c05c0000038000000000000000
  | 4 => 0x30000c0247e00040000000000000000
  | 5 => 0xd024120c000000000000000000
  | 6 => 0x341a0d000000000000000000
  | _ => 0

private def pointerRowsBlock61 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1a00068000000000000000
  | 1 => 0xd068000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock63 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x600000000000007000000000000000000
  | 3 => 0
  | 4 => 0x6000000c0247c000001c0000000000000
  | 5 => 0xc024120c000000000000000000
  | 6 => 0x241209000000000000000000
  | _ => 0x1a0d000000000000000000

private def pointerRowsBlock64 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0xd000340000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock66 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0xc0002e00000000000000000000
  | 5 => 0x241200000000000000000000
  | 6 => 0xc0240009060000000000000000
  | _ => 0x1209000000000000000000

private def pointerRowsBlock67 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1a00068000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock69 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0x241200000000000000000000
  | 6 => 0x240009000000000000000000
  | _ => 0x240000048000000000000000

private def pointerRowsBlock70 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1209048000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock72 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x240009000000000000000000
  | _ => 0x240000048000000000000000

private def pointerRowsBlock73 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x9048000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def pointerRowsBlock75 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x240009000000000000000000
  | _ => 0

private def pointerRowsBlock76 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x240000000240000000000000
  | 1 => 0
  | 2 => 0x9000240000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def pointerRowsTree8_0 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => 0
  | 1 => pointerRowsBlock1 n
  | 2 => pointerRowsBlock2 n
  | 3 => 0
  | 4 => pointerRowsBlock4 n
  | 5 => pointerRowsBlock5 n
  | 6 => 0
  | _ => 0

def pointerRowsTree8_1 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => pointerRowsBlock8 n
  | 1 => 0
  | 2 => 0
  | 3 => pointerRowsBlock11 n
  | 4 => 0
  | 5 => pointerRowsBlock13 n
  | 6 => pointerRowsBlock14 n
  | _ => 0

def pointerRowsTree8_2 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => pointerRowsBlock16 n
  | 1 => pointerRowsBlock17 n
  | 2 => 0
  | 3 => pointerRowsBlock19 n
  | 4 => pointerRowsBlock20 n
  | 5 => pointerRowsBlock21 n
  | 6 => pointerRowsBlock22 n
  | _ => pointerRowsBlock23 n

def pointerRowsTree8_3 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => pointerRowsBlock24 n
  | 1 => pointerRowsBlock25 n
  | 2 => pointerRowsBlock26 n
  | 3 => pointerRowsBlock27 n
  | 4 => pointerRowsBlock28 n
  | 5 => pointerRowsBlock29 n
  | 6 => pointerRowsBlock30 n
  | _ => pointerRowsBlock31 n

def pointerRowsTree8_4 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => pointerRowsBlock32 n
  | 1 => pointerRowsBlock33 n
  | 2 => pointerRowsBlock34 n
  | 3 => pointerRowsBlock35 n
  | 4 => pointerRowsBlock36 n
  | 5 => pointerRowsBlock37 n
  | 6 => pointerRowsBlock38 n
  | _ => pointerRowsBlock39 n

def pointerRowsTree8_5 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => 0
  | 1 => pointerRowsBlock41 n
  | 2 => pointerRowsBlock42 n
  | 3 => pointerRowsBlock43 n
  | 4 => pointerRowsBlock44 n
  | 5 => pointerRowsBlock45 n
  | 6 => pointerRowsBlock46 n
  | _ => pointerRowsBlock47 n

def pointerRowsTree8_6 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => pointerRowsBlock48 n
  | 1 => pointerRowsBlock49 n
  | 2 => pointerRowsBlock50 n
  | 3 => pointerRowsBlock51 n
  | 4 => pointerRowsBlock52 n
  | 5 => pointerRowsBlock53 n
  | 6 => pointerRowsBlock54 n
  | _ => pointerRowsBlock55 n

def pointerRowsTree8_7 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => pointerRowsBlock56 n
  | 1 => pointerRowsBlock57 n
  | 2 => pointerRowsBlock58 n
  | 3 => 0
  | 4 => pointerRowsBlock60 n
  | 5 => pointerRowsBlock61 n
  | 6 => 0
  | _ => pointerRowsBlock63 n

def pointerRowsTree8_8 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => pointerRowsBlock64 n
  | 1 => 0
  | 2 => pointerRowsBlock66 n
  | 3 => pointerRowsBlock67 n
  | 4 => 0
  | 5 => pointerRowsBlock69 n
  | 6 => pointerRowsBlock70 n
  | _ => 0

def pointerRowsTree8_9 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => pointerRowsBlock72 n
  | 1 => pointerRowsBlock73 n
  | 2 => 0
  | 3 => pointerRowsBlock75 n
  | 4 => pointerRowsBlock76 n
  | 5 => 0
  | 6 => 0
  | _ => 0

def pointerRowsTree64_0 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => pointerRowsTree8_0 n
  | 1 => pointerRowsTree8_1 n
  | 2 => pointerRowsTree8_2 n
  | 3 => pointerRowsTree8_3 n
  | 4 => pointerRowsTree8_4 n
  | 5 => pointerRowsTree8_5 n
  | 6 => pointerRowsTree8_6 n
  | _ => pointerRowsTree8_7 n

def pointerRowsTree64_1 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => pointerRowsTree8_8 n
  | 1 => pointerRowsTree8_9 n
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def pointerRows (n : ℕ) : ℕ :=
  match (n / 512) % 8 with
  | 0 => pointerRowsTree64_0 n
  | 1 => pointerRowsTree64_1 n
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def neighborCodesBlock0 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x8000990181016051c0221121100073401000400010540000
  | 1 => 0x8000994181016051c0ae116110007f405000400090580000
  | 2 => 0x8000990181016052c0e21223120173401201400010540010
  | 3 => 0x80009a4191015051f0ae004010006f6050006000a05b0000
  | 4 => 0x8c04990a8d45605288e240001241724e126148a41ba45414
  | 5 => 0x8000990181016011c0621121100073401000400010540000
  | 6 => 0x8000994181016052c0ae004012017f405201400090580010
  | _ => 0x8c049a4a9d4d5052a8ae404012416a6a526368acabab5824

private def neighborCodesBlock1 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x80009a4a91415051a8ae404010006a6a506060a0abab5000
  | 1 => 0x404564a594d5063a8bf40405281aaaa5252acacaaaa5824
  | 2 => 0x564a51415061a8bf40405000aaaa5050a0a0aaaa5000
  | 3 => 0x4240507454530f344107232b18101cd1151c4d41504d414
  | 4 => 0x42455074945306344f372305181b18d1251cc941ae4d414
  | 5 => 0x42455444948306044b472705181b98992518c9cdae8d814
  | 6 => 0x6020b9018101201140621121000051401000400010540000
  | _ => 0x42456475949106364b740405181a9a99252ac9ceaead824

private def neighborCodesBlock2 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x8c0499018d056052c0e20000124173401201480410540414
  | 1 => 0x404564659495063a8b740405281aaaa5252acacaaaa5824
  | 2 => 0xa000890181014011c0621121000053401000400010540000
  | 3 => 0x8000994181016011c06a116110007f4050004000905c0000
  | 4 => 0x80009a4a91415052a8ae404012016a6a526360a0abab5020
  | 5 => 0x404564a594d5052a8ae40405281aaaa5263acacabab5824
  | 6 => 0x404564a594d5063a8bf70705281aaaa5252acacaaaa5824
  | _ => 0xa000ab41a1015011f06a004000005f5050005000a05f0000

private def neighborCodesBlock3 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x564a51415051a8ae40405000aaaa5060a0a0abab5000
  | 1 => 0x564a51415063a8bf40405201aaaa5252a0a0aaaa5020
  | 2 => 0x566a51615161abbf40405000aaaa5050a0a0aaaa5000
  | 3 => 0x546a50615101ab4b41415000aaaa5090a0a0aeae5000
  | 4 => 0x2000676a61615121ab7b404040009a9a509090a0aeae5000
  | 5 => 0x2000676161115121f17b004040009f9050009000a05e0000
  | 6 => 0x2000606120119101314b11414000df105000100060520000
  | _ => 0x2000635121119121314911914000dc104000100040510000

private def neighborCodesBlock4 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x48240d018505201240121222014101401101440410040414
  | 1 => 0x4240504454430d044104000b18101cd1171c4d41504d414
  | 2 => 0x4240507454534b744104804bd8d01cd1559c4d4150494d8
  | 3 => 0x5814b9018d05201240621223014151401201480410540414
  | 4 => 0x481499018d05205240e21223114171401201480410540414
  | 5 => 0x42455044944305044e040005181b18d1261cc941be4d414
  | 6 => 0x42455444948346444b44848598db9899e598c9cdae898dc
  | _ => 0x5010f1010101201100621121000051001000000010500000

private def neighborCodesBlock5 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x5010b9018101201240621223010151401201400010540010
  | 1 => 0x8c2499018d05205240e21223114171401201480410540414
  | 2 => 0x42455444948305044a440405181b98992618c9cdbe8d814
  | 3 => 0x42456445948146464b44848598da9a99e5aac9ceaea98ec
  | 4 => 0x6000b90181016011c0621121000053401000400010540000
  | 5 => 0x8000990181016012c0621223120173401201400010540010
  | 6 => 0x8c04994a8d4d605288ae404012417a4a526148ac9ba85814
  | _ => 0x404564659495867a8b748485a8daaaa5a5aacacaaaa58ac

private def neighborCodesBlock6 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xa000b94181016011c06a11a100005f4050004000905c0000
  | 1 => 0x80009a4191015011f06a004010006f6050006000a05f0000
  | 2 => 0x564a51415052a8ae40405201aaaa5263a0a0abab5020
  | 3 => 0x404564a594d586fa8bf48485a8daaaa5a5aacacaaaa58ac
  | 4 => 0xa000ab61a1115111f16a004000005f5050005000a05f0000
  | 5 => 0x566a51615111ab6a40405000aaaa50a0a0a0afaf5000
  | 6 => 0x566a5161596dabbf48485804aaaa5858a0a0aaaa5080
  | _ => 0x2000646160115101f14a004040009f9050009000a05f0000

private def neighborCodesBlock7 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x546a50615909ab4b48485804aaaa589ca0a0aeae5080
  | 1 => 0x101546a5063594dab8f48485824aaaa5858a3a3aaaa5281
  | 2 => 0x2000606120119101314a00404000df105000100060530000
  | 3 => 0x2000676a61615929ab7b484848049a9a589c90a0aeae5080
  | 4 => 0x2000605120119101314900804000dc104000100040510000
  | 5 => 0x2000606120119d09314b04484804df105804100060520040
  | 6 => 0x2301646a60635909ab4b484848149a9a589c92a3aeae5281
  | _ => 0x2000605120119d093149048c4804dc104804100040510040

private def neighborCodesBlock8 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x581401010505301200111212014100000101040400000414
  | 1 => 0x48140d04c54430d04410b2223141014d117144d41504d414
  | 2 => 0x5270504464434b444107a36adbe01cd1559c5d6150496da
  | 3 => 0x501001010101201100111111000000000000000000000000
  | 4 => 0x501001010101201200111212010100000101000000000010
  | 5 => 0x581401010505201200121222014101001101040410000414
  | 6 => 0x48140d018505201240121222314101401101440410040414
  | _ => 0x48140d01c50530d240121222314101401101440410040414

private def neighborCodesBlock9 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xcc240d04c54430d04410b2223141014d117144d41504d414
  | 1 => 0x42405044544349444104804bd8d01cd1579c4d4150494d8
  | 2 => 0x5270544464834b444144844a9be09c9955985ded5089ada
  | 3 => 0x5270644564814b464144844a9ae09f9955aa5dee50a9aea
  | 4 => 0x5010f1010101201100611111000050000000000000500000
  | 5 => 0x5010f1010101201200621223010151001201000010500010
  | 6 => 0x481499018d05201240621223114171401201480410540414
  | _ => 0x8c24990bcd45305244e2b2231141714d126148941be4d414

private def neighborCodesBlock10 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x42455444948345444a44848598db9899e698c9cdbe898dc
  | 1 => 0x52756445b48146464b4484859aea9a99e5aaf9eeaea9aef
  | 2 => 0x5000f1010101a01100611111000050000000000000500000
  | 3 => 0x5000f1010101a01100621121000053001000000010500000
  | 4 => 0x8000994181016012c06a12a312017f4052014000905c0010
  | 5 => 0x404564a594d585ea8ae48485a8daaaa5a6bacacabab58ac
  | 6 => 0x50556445b485864a8b448485aafaaaa5a5aafafaaaa5aaf
  | _ => 0x5000f1110111a11101611111000050000000000000500000

private def neighborCodesBlock11 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x5000f1510111a1110169119100005c004000000040500000
  | 1 => 0xa000e36121119111316a11a100005f105000100060530000
  | 2 => 0x566a51615919ab6a48485804aaaa58aca0a0afaf5080
  | 3 => 0x101566a53635b6fabbf48485a27aaaa5a5aa3a3aaaa52a3
  | 4 => 0x50556645b685b64abb448485aafaaaa5a5aafafaaaa5aaf
  | 5 => 0x5000e051201191013149119100005c104000100040510000
  | 6 => 0xa000e051201191013149119100005c104000100040510000
  | _ => 0x2000606120119d09314a04484804df105804100060530040

private def neighborCodesBlock12 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x101546a50635909ab4b48485824aaaa589ca3a3aeae5281
  | 1 => 0x2301606a206399092f4b44484814da1a589412a36ea25241
  | 2 => 0x2301605120129d09314904484814dc104804120140510141
  | 3 => 0x2301605a206299092f4944484814d81b489412a14ea15141
  | 4 => 0x48580d04c58400d04410a22231410145317144541504e414
  | 5 => 0x48580d00c50400d040101222314101403101440410040414
  | 6 => 0x5ef0504468404b444106a36a5ba01c53559c5561504a6da
  | _ => 0x585801010505001200111212014100000101040400000414

private def neighborCodesBlock13 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x485801010505001200121222314101003101040410000414
  | 1 => 0x48580d04c58404944410ae2635490145357944541504a4d8
  | 2 => 0x5ef0504468404944410ae26a5ba01c53579c5561504a7da
  | 3 => 0x5af0584468804b444146a76a5ba05c5b559855ad508aada
  | 4 => 0x505001010101001100111111000000000000000000000000
  | 5 => 0x505001010101001200111212010100000101000000000010
  | 6 => 0x485801010505041a00121626354901003505040410000458
  | _ => 0x5af0584468804944414aee6a5ba05c5b579855ad508abda

private def neighborCodesBlock14 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x5af0684568804b454144844a5aa05f5a55aa55af50aaafa
  | 1 => 0x5040f1110111811101611111000050000000000000500000
  | 2 => 0x5040f1d101118d190169159d040454004804000040500040
  | 3 => 0x18152ae13e3ca1a1e6ae7af5627e6266ba723637fb36370
  | 4 => 0x58d56a45ba84a649ab4484856aba6a66b5aaf6bbaba6abf
  | 5 => 0x5040f0d10011810101491191000054004000000040500000
  | 6 => 0x5040e0d120118d091149159d040454104804100040510040
  | _ => 0x238160d120128d091149159d4414d4104804120140510141

private def neighborCodesBlock15 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x18150ae10e3c9091e4b44485424e626689423637eb27241
  | 1 => 0x18154a450e04a449a8448485627a6a66b5aa363baba62b3
  | 2 => 0x5040e0d12011810111491191000054104000100040510000
  | 3 => 0x2381609e20e289091e4944484414d417489412614eb17141
  | 4 => 0x18154ac50e0494c9a8c48485424a6a66858a363baba7281
  | 5 => 0x238160d120128d09114904484414d4104804120140510141
  | 6 => 0x48580101050500d200121222314101003101040410000414
  | _ => 0x485801010505001200111212314100000101040400000414

private def neighborCodesBlock16 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x485801000504049400101626354901003505040410000458
  | 1 => 0x495a0d04c68404944410ae26257a0145357945561504a7da
  | 2 => 0x484801010505001200111212014100000101040400000414
  | 3 => 0x485801010505041600111616354900000505040400000458
  | 4 => 0x495a0104068404940410a626257a0105357505561500a75a
  | 5 => 0x56b0504468404944410ae26a5ba01c53579c5561504a7da
  | 6 => 0x5ef0507468404b74410ae36a5ba01c53559c5561504a6da
  | _ => 0x585801010505041a00111616054900000505040400000458

private def neighborCodesBlock17 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x495a01000604041400101616257a0000050505050000055a
  | 1 => 0x55a0104068404940410a626a5fa0105357505561500a75a
  | 2 => 0x5af0584468804b44414aef6a5ba05c5b559855ad508aada
  | 3 => 0x505001110111011101111111000000000000000000000000
  | 4 => 0x505001110111051901111515040400000404000000000040
  | 5 => 0x525201110212061a01111616051600000505010100000152
  | 6 => 0x55a019406b806140614a696a5fa0405c5f505594500ad5a
  | _ => 0x5af02b416b806b41614a7f6a5ea0535e556255a7502aa7a

private def neighborCodesBlock18 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x5af06b456b806b456144844a5aa05f5a55aa55af50aaafa
  | 1 => 0x404000110011810101011111000000000000000000000000
  | 2 => 0x5040001100118d0901011515040400000404000000000040
  | 3 => 0x524100d100128d0901091595041404004404010140000141
  | 4 => 0x124100d13012cd0911091595c41404104404110140010141
  | 5 => 0x181009410e0ca041e04e796e727043745d6317145016172
  | 6 => 0x58d00a414a8ca841e044444a6eb06366556257b75026a7a
  | _ => 0x58d04a454a84a849a044844a6ab06f6655aa57bb50a6aba

private def neighborCodesBlock19 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x5241e0d120128d091149159d041454104804120140510141
  | 1 => 0x124160d120128d091149159d4414d4104804120140510141
  | 2 => 0x2381609e30e2c9091e49e59d4414d417489412614eb17141
  | 3 => 0x181509410e0c9041e4444485424e427489433614eb17141
  | 4 => 0x18150a410e0ca441e8444485627e6266b5623637ab26273
  | 5 => 0x18150a410e0c9441e8444485424e626685423637ab27241
  | 6 => 0x485801010505049600111616354900000505040400000458
  | _ => 0x495a01000604049400101616257a0000050505050000055a

private def neighborCodesBlock20 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x495a0104068404940410a616257a0005057505550500a55a
  | 1 => 0x56b0504468404b44410ae36a5ba01c53559c5561504a6da
  | 2 => 0x5a5a01000604041400101616055a0000050505050000055a
  | 3 => 0x55a0104068404940410a616a5fa0005057505550500a55a
  | 4 => 0x55a0104068404b40410a636a5fa0105355505561500a65a
  | 5 => 0x5a5a01100614061401101616055a0000050505050000055a
  | 6 => 0x55a011406b406140610a616a5fa000505f505550500a55a
  | _ => 0x55a019406b806b40614a6d6a5fa0405c55505594500a95a

private def neighborCodesBlock21 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x525200110012050901011515041400000404010100000141
  | 1 => 0x125200d00010060401041696c5160400c505010140000152
  | 2 => 0x55a009414b806041604a796a5ea0435c5d635594501ad7a
  | 3 => 0x5bf009414b806841604a7d6a5ea0435c55635594501a97a
  | 4 => 0x5241001100128d0901011515041400000404010100000141
  | 5 => 0x1241009430e0c9041e04e595c414041744d4117145017141
  | 6 => 0x58d009414a8ca841e04c4c4a7eb0437455635794501697a
  | _ => 0x524100d120128d0911091595041404104404110140010141

private def neighborCodesBlock22 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3381009430e0c9041e04e595c414041744d4117145017141
  | 1 => 0x181009410e0c9041e044444e424043744d4317145017141
  | 2 => 0x181009410e0ca841e044444e72704374556317145016172
  | 3 => 0x181509410e0c9441e8444485424e427485433614ab17141
  | 4 => 0x55a0104068404b40410a616a5fa0005055505550500a55a
  | 5 => 0x55a011406b406b40610a616a5fa0005055505550500a55a
  | 6 => 0x165a0010041406040100161685da0000050505050000055a
  | _ => 0x55a009404b806040604a696a5fa0405c5d505594500ad5a

private def neighborCodesBlock23 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x55a009414b806841604a7d6a5ea0435c55635594501a97a
  | 1 => 0x125200d00010050801081595c4140400c404010140000141
  | 2 => 0x1252009430f006041604a796c5160415c5d611514501a172
  | 3 => 0x124100d03010cd0411041595c41404104404110140010141
  | 4 => 0x181009c10e0c98c1e004444e42404374454317145017141
  | 5 => 0x55a001404b606040601a616a5fa000505d505550500a55a
  | 6 => 0x125200100010060401001616c51600000505010100000152
  | _ => 0x165a019406b806340614a69685da0405c5d505594500ad5a

private def neighborCodesBlock24 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x125200d03010050411041595c4140410c404110140010141
  | 1 => 0x165a011406b406340610a61685da000505d505550500a55a
  | 2 => 0x125200100010050801001515c41400000404010100000141
  | 3 => 0x165a009434b806041604a79685da0415c5d615594501ad7a
  | 4 => 0x1252009430f005041604a595c4140415c4d411514501b141
  | 5 => 0x165a0110061406340110161685da0000050505050000055a
  | 6 => 0x125200110012060401011616c51600000505010100000152
  | _ => 0x125201110212050901111515c41400000404010100000141

def neighborCodesTree8_0 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => neighborCodesBlock0 n
  | 1 => neighborCodesBlock1 n
  | 2 => neighborCodesBlock2 n
  | 3 => neighborCodesBlock3 n
  | 4 => neighborCodesBlock4 n
  | 5 => neighborCodesBlock5 n
  | 6 => neighborCodesBlock6 n
  | _ => neighborCodesBlock7 n

def neighborCodesTree8_1 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => neighborCodesBlock8 n
  | 1 => neighborCodesBlock9 n
  | 2 => neighborCodesBlock10 n
  | 3 => neighborCodesBlock11 n
  | 4 => neighborCodesBlock12 n
  | 5 => neighborCodesBlock13 n
  | 6 => neighborCodesBlock14 n
  | _ => neighborCodesBlock15 n

def neighborCodesTree8_2 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => neighborCodesBlock16 n
  | 1 => neighborCodesBlock17 n
  | 2 => neighborCodesBlock18 n
  | 3 => neighborCodesBlock19 n
  | 4 => neighborCodesBlock20 n
  | 5 => neighborCodesBlock21 n
  | 6 => neighborCodesBlock22 n
  | _ => neighborCodesBlock23 n

def neighborCodesTree8_3 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => neighborCodesBlock24 n
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def neighborCodes (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => neighborCodesTree8_0 n
  | 1 => neighborCodesTree8_1 n
  | 2 => neighborCodesTree8_2 n
  | 3 => neighborCodesTree8_3 n
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def pointer (p : Cell) : ℕ :=
  if -12 ≤ p.1 ∧ p.1 ≤ 12 ∧ -12 ≤ p.2.1 ∧ p.2.1 ≤ 12 ∧ -12 ≤ p.2.2 ∧ p.2.2 ≤ 12 then
    let n := (p.2.1+12).toNat + 25*(p.2.2+12).toNat
    ((pointerRows n) >>> (9*(p.1+12).toNat)) % 512
  else 0

def whole (p : Cell) (i : Fin 50) : Bool :=
  let q := p - ray i
  let a := TscTable.anchorCode p
  let b := TscTable.anchorCode q
  pointer q != 0 && (b % 256 == a % 256) && ((b >>> 8) + length i == a >>> 8)

def pick (s : Label) (j : Fin 4) : Move := (moves s)[j.val]!

def moveAt (p : Cell) (s : Label) : Move :=
  let word := neighborCodes (pointer p - 51)
  pick s ⟨(word >>> (2*s.val)) % 4, Nat.mod_lt _ (by decide)⟩

def next (x : Vertex) : Vertex := addMove x (moveAt x.2 x.1)

def near (p : Cell) (s : Label) : Bool :=
  let y := next (s,p)
  pointer y.2 != 0 && (TscTable.anchorDist y.2 y.1 + 1 == TscTable.anchorDist p s)

def byRay (p : Cell) (s : Label) (i : Fin 50) : Bool :=
  let q := p - ray i
  pointer q != 0 && (TscTable.anchorDist q s + length i == TscTable.anchorDist p s)

def labelOK (p : Cell) (s : Label) : Bool :=
  if TscTable.anchorDist p s = 0 then decide ((s,p) = origin)
  else near p s || (List.finRange 50).any (byRay p s)

def cellOK (p : Cell) : Bool :=
  let t := pointer p
  if t = 0 then true else if t ≤ 50 then whole p (Fin.ofNat 50 (t-1))
  else (List.finRange 96).all (labelOK p)

end OpenMath.A033616.TscSupportUpper

/-! Interpretation of the finite upper certificate for the TSC net. A row
can be translated along one ray for every label at once. Other rows combine
individual moves and ray translations, each of which lowers the integer
distance to be proved. -/

namespace OpenMath.A033616.TscSupportUpper

open Tsc TscData TscTable

private theorem ray_positive : ∀ i : Fin 50, 0 < length i := by decide +kernel

private theorem pick_mem : ∀ (s : Label) (j : Fin 4), pick s j ∈ moves s := by decide +kernel

private theorem next_adj (s : Label) (p : Cell) : graph.Adj (s,p) (next (s,p)) := by
  let e := moveAt p s
  change (e.1, p+e.2-p) ∈ moves s
  rw [show p+e.2-p = e.2 by abel]
  exact pick_mem _ _

private theorem all_labels_of_whole {p : Cell} {i : Fin 50} (h : whole p i = true) (s : Label) :
    pointer (p-ray i) ≠ 0 ∧ anchorDist (p-ray i) s + length i = anchorDist p s := by
  simp only [whole, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨hp,off⟩,base⟩ := h
  refine ⟨hp,?_⟩
  simp only [anchorDist, off]
  omega

/- Each entry of the finite table is a graph-distance upper bound. Only
membership, the local integer checks, and the independently verified
root-label paths along the fifty rays enter this induction. -/
theorem bound_of_checks
    (cells : ∀ p, pointer p ≠ 0 → cellOK p = true)
    (cycles : ∀ i, graph.edist origin (0,ray i) ≤ (length i : ℕ∞))
    (p : Cell) (s : Label) (valid : pointer p ≠ 0) :
    graph.edist origin (s,p) ≤ (anchorDist p s : ℕ∞) := by
  suffices aux : ∀ n (p : Cell) (s : Label), pointer p ≠ 0 → anchorDist p s = n →
      graph.edist origin (s,p) ≤ (n : ℕ∞) from aux _ p s valid rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p s live dist
    have hray (i : Fin 50) (hlive : pointer (p-ray i) ≠ 0)
        (hcost : anchorDist (p-ray i) s + length i = anchorDist p s) :
        graph.edist origin (s,p) ≤ (n : ℕ∞) := by
      have smaller : anchorDist (p-ray i) s < n := by have := ray_positive i; omega
      have prev := ih _ smaller _ s hlive rfl
      have path := TscSupport.append_from_root (cycles i) prev
      rw [show ray i + (p-ray i) = p by abel,
        show length i + anchorDist (p-ray i) s = n by omega] at path
      exact path
    have hcell := cells p live
    by_cases isWhole : pointer p ≤ 50
    · have h : whole p (Fin.ofNat 50 (pointer p-1)) = true := by
        simpa only [cellOK, if_neg live, if_pos isWhole] using hcell
      obtain ⟨hlive,hcost⟩ := all_labels_of_whole h s
      exact hray _ hlive hcost
    · have all : (List.finRange 96).all (labelOK p) = true := by
        simpa only [cellOK, if_neg live, if_neg isWhole] using hcell
      have h := List.all_eq_true.mp all s (List.mem_finRange s)
      by_cases z : anchorDist p s = 0
      · have hr : (s,p) = origin := by simpa [labelOK,z] using h
        rw [hr,graph.edist_self]
        exact bot_le
      · have alt : near p s = true ∨ (List.finRange 50).any (byRay p s) = true := by
          simpa only [labelOK,if_neg z,Bool.or_eq_true] using h
        rcases alt with hn|hr
        · let y := next (s,p)
          have hnext : pointer y.2 ≠ 0 ∧ anchorDist y.2 y.1 + 1 = anchorDist p s := by
            simpa only [near, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hn
          have less : anchorDist y.2 y.1 < n := by have := hnext.2; omega
          have prev := ih _ less y.2 y.1 hnext.1 rfl
          have step : graph.edist y (s,p) = 1 := graph.edist_eq_one_iff_adj.mpr (next_adj s p).symm
          have path := graph.edist_triangle (u := origin) (v := y) (w := (s,p))
          rw [step] at path
          have sum : ((anchorDist y.2 y.1 : ℕ∞) + 1) = (n : ℕ∞) := by
            exact_mod_cast (show anchorDist y.2 y.1 + 1 = n from hnext.2.trans dist)
          rw [← sum]
          exact path.trans (add_le_add prev le_rfl)
        · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hr
          have hh : pointer (p-ray i) ≠ 0 ∧ anchorDist (p-ray i) s + length i = anchorDist p s := by
            simpa only [byRay, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hi
          exact hray i hh.1 hh.2

end OpenMath.A033616.TscSupportUpper

/-! Kernel checks of the shortcut certificate on its entire finite support. -/
namespace OpenMath.A033616.TscSupportUpperCheck
open Tsc TscData TscSupportUpper

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def box (x y z : Fin 25) : Cell :=
  ((x.val : ℤ) - 12, (y.val : ℤ) - 12, (z.val : ℤ) - 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def Row (z y : Fin 25) : Prop :=
  ∀ x : Fin 25, cellOK (box x y z) = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private instance (z y : Fin 25) : Decidable (Row z y) := by unfold Row; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private abbrev CheckedRow (z : Fin 25) := {y : Fin 25 // Row z y}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def Slice (z : Fin 25) : Prop := ∀ y, Row z y
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private abbrev Checked := {z : Fin 25 // Slice z}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_00 : CheckedRow 0 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_01 : CheckedRow 0 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_02 : CheckedRow 0 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_03 : CheckedRow 0 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_04 : CheckedRow 0 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_05 : CheckedRow 0 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_06 : CheckedRow 0 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_07 : CheckedRow 0 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_08 : CheckedRow 0 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_09 : CheckedRow 0 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_10 : CheckedRow 0 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_11 : CheckedRow 0 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_12 : CheckedRow 0 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_13 : CheckedRow 0 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_14 : CheckedRow 0 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_15 : CheckedRow 0 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_16 : CheckedRow 0 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_17 : CheckedRow 0 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_18 : CheckedRow 0 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_19 : CheckedRow 0 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_20 : CheckedRow 0 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_21 : CheckedRow 0 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_22 : CheckedRow 0 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_23 : CheckedRow 0 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r00_24 : CheckedRow 0 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer00 : Checked := ⟨0, by
  intro y
  fin_cases y
  · exact r00_00.property
  · exact r00_01.property
  · exact r00_02.property
  · exact r00_03.property
  · exact r00_04.property
  · exact r00_05.property
  · exact r00_06.property
  · exact r00_07.property
  · exact r00_08.property
  · exact r00_09.property
  · exact r00_10.property
  · exact r00_11.property
  · exact r00_12.property
  · exact r00_13.property
  · exact r00_14.property
  · exact r00_15.property
  · exact r00_16.property
  · exact r00_17.property
  · exact r00_18.property
  · exact r00_19.property
  · exact r00_20.property
  · exact r00_21.property
  · exact r00_22.property
  · exact r00_23.property
  · exact r00_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_00 : CheckedRow 1 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_01 : CheckedRow 1 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_02 : CheckedRow 1 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_03 : CheckedRow 1 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_04 : CheckedRow 1 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_05 : CheckedRow 1 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_06 : CheckedRow 1 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_07 : CheckedRow 1 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_08 : CheckedRow 1 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_09 : CheckedRow 1 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_10 : CheckedRow 1 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_11 : CheckedRow 1 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_12 : CheckedRow 1 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_13 : CheckedRow 1 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_14 : CheckedRow 1 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_15 : CheckedRow 1 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_16 : CheckedRow 1 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_17 : CheckedRow 1 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_18 : CheckedRow 1 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_19 : CheckedRow 1 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_20 : CheckedRow 1 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_21 : CheckedRow 1 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_22 : CheckedRow 1 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_23 : CheckedRow 1 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r01_24 : CheckedRow 1 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer01 : Checked := ⟨1, by
  intro y
  fin_cases y
  · exact r01_00.property
  · exact r01_01.property
  · exact r01_02.property
  · exact r01_03.property
  · exact r01_04.property
  · exact r01_05.property
  · exact r01_06.property
  · exact r01_07.property
  · exact r01_08.property
  · exact r01_09.property
  · exact r01_10.property
  · exact r01_11.property
  · exact r01_12.property
  · exact r01_13.property
  · exact r01_14.property
  · exact r01_15.property
  · exact r01_16.property
  · exact r01_17.property
  · exact r01_18.property
  · exact r01_19.property
  · exact r01_20.property
  · exact r01_21.property
  · exact r01_22.property
  · exact r01_23.property
  · exact r01_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_00 : CheckedRow 2 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_01 : CheckedRow 2 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_02 : CheckedRow 2 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_03 : CheckedRow 2 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_04 : CheckedRow 2 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_05 : CheckedRow 2 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_06 : CheckedRow 2 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_07 : CheckedRow 2 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_08 : CheckedRow 2 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_09 : CheckedRow 2 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_10 : CheckedRow 2 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_11 : CheckedRow 2 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_12 : CheckedRow 2 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_13 : CheckedRow 2 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_14 : CheckedRow 2 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_15 : CheckedRow 2 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_16 : CheckedRow 2 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_17 : CheckedRow 2 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_18 : CheckedRow 2 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_19 : CheckedRow 2 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_20 : CheckedRow 2 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_21 : CheckedRow 2 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_22 : CheckedRow 2 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_23 : CheckedRow 2 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r02_24 : CheckedRow 2 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer02 : Checked := ⟨2, by
  intro y
  fin_cases y
  · exact r02_00.property
  · exact r02_01.property
  · exact r02_02.property
  · exact r02_03.property
  · exact r02_04.property
  · exact r02_05.property
  · exact r02_06.property
  · exact r02_07.property
  · exact r02_08.property
  · exact r02_09.property
  · exact r02_10.property
  · exact r02_11.property
  · exact r02_12.property
  · exact r02_13.property
  · exact r02_14.property
  · exact r02_15.property
  · exact r02_16.property
  · exact r02_17.property
  · exact r02_18.property
  · exact r02_19.property
  · exact r02_20.property
  · exact r02_21.property
  · exact r02_22.property
  · exact r02_23.property
  · exact r02_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_00 : CheckedRow 3 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_01 : CheckedRow 3 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_02 : CheckedRow 3 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_03 : CheckedRow 3 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_04 : CheckedRow 3 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_05 : CheckedRow 3 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_06 : CheckedRow 3 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_07 : CheckedRow 3 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_08 : CheckedRow 3 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_09 : CheckedRow 3 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_10 : CheckedRow 3 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_11 : CheckedRow 3 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_12 : CheckedRow 3 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_13 : CheckedRow 3 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_14 : CheckedRow 3 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_15 : CheckedRow 3 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_16 : CheckedRow 3 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_17 : CheckedRow 3 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_18 : CheckedRow 3 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_19 : CheckedRow 3 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_20 : CheckedRow 3 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_21 : CheckedRow 3 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_22 : CheckedRow 3 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_23 : CheckedRow 3 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r03_24 : CheckedRow 3 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer03 : Checked := ⟨3, by
  intro y
  fin_cases y
  · exact r03_00.property
  · exact r03_01.property
  · exact r03_02.property
  · exact r03_03.property
  · exact r03_04.property
  · exact r03_05.property
  · exact r03_06.property
  · exact r03_07.property
  · exact r03_08.property
  · exact r03_09.property
  · exact r03_10.property
  · exact r03_11.property
  · exact r03_12.property
  · exact r03_13.property
  · exact r03_14.property
  · exact r03_15.property
  · exact r03_16.property
  · exact r03_17.property
  · exact r03_18.property
  · exact r03_19.property
  · exact r03_20.property
  · exact r03_21.property
  · exact r03_22.property
  · exact r03_23.property
  · exact r03_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_00 : CheckedRow 4 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_01 : CheckedRow 4 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_02 : CheckedRow 4 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_03 : CheckedRow 4 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_04 : CheckedRow 4 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_05 : CheckedRow 4 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_06 : CheckedRow 4 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_07 : CheckedRow 4 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_08 : CheckedRow 4 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_09 : CheckedRow 4 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_10 : CheckedRow 4 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_11 : CheckedRow 4 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_12 : CheckedRow 4 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_13 : CheckedRow 4 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_14 : CheckedRow 4 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_15 : CheckedRow 4 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_16 : CheckedRow 4 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_17 : CheckedRow 4 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_18 : CheckedRow 4 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_19 : CheckedRow 4 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_20 : CheckedRow 4 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_21 : CheckedRow 4 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_22 : CheckedRow 4 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_23 : CheckedRow 4 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r04_24 : CheckedRow 4 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer04 : Checked := ⟨4, by
  intro y
  fin_cases y
  · exact r04_00.property
  · exact r04_01.property
  · exact r04_02.property
  · exact r04_03.property
  · exact r04_04.property
  · exact r04_05.property
  · exact r04_06.property
  · exact r04_07.property
  · exact r04_08.property
  · exact r04_09.property
  · exact r04_10.property
  · exact r04_11.property
  · exact r04_12.property
  · exact r04_13.property
  · exact r04_14.property
  · exact r04_15.property
  · exact r04_16.property
  · exact r04_17.property
  · exact r04_18.property
  · exact r04_19.property
  · exact r04_20.property
  · exact r04_21.property
  · exact r04_22.property
  · exact r04_23.property
  · exact r04_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_00 : CheckedRow 5 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_01 : CheckedRow 5 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_02 : CheckedRow 5 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_03 : CheckedRow 5 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_04 : CheckedRow 5 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_05 : CheckedRow 5 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_06 : CheckedRow 5 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_07 : CheckedRow 5 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_08 : CheckedRow 5 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_09 : CheckedRow 5 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_10 : CheckedRow 5 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_11 : CheckedRow 5 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_12 : CheckedRow 5 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_13 : CheckedRow 5 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_14 : CheckedRow 5 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_15 : CheckedRow 5 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_16 : CheckedRow 5 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_17 : CheckedRow 5 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_18 : CheckedRow 5 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_19 : CheckedRow 5 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_20 : CheckedRow 5 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_21 : CheckedRow 5 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_22 : CheckedRow 5 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_23 : CheckedRow 5 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r05_24 : CheckedRow 5 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer05 : Checked := ⟨5, by
  intro y
  fin_cases y
  · exact r05_00.property
  · exact r05_01.property
  · exact r05_02.property
  · exact r05_03.property
  · exact r05_04.property
  · exact r05_05.property
  · exact r05_06.property
  · exact r05_07.property
  · exact r05_08.property
  · exact r05_09.property
  · exact r05_10.property
  · exact r05_11.property
  · exact r05_12.property
  · exact r05_13.property
  · exact r05_14.property
  · exact r05_15.property
  · exact r05_16.property
  · exact r05_17.property
  · exact r05_18.property
  · exact r05_19.property
  · exact r05_20.property
  · exact r05_21.property
  · exact r05_22.property
  · exact r05_23.property
  · exact r05_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_00 : CheckedRow 6 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_01 : CheckedRow 6 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_02 : CheckedRow 6 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_03 : CheckedRow 6 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_04 : CheckedRow 6 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_05 : CheckedRow 6 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_06 : CheckedRow 6 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_07 : CheckedRow 6 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_08 : CheckedRow 6 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_09 : CheckedRow 6 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_10 : CheckedRow 6 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_11 : CheckedRow 6 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_12 : CheckedRow 6 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_13 : CheckedRow 6 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_14 : CheckedRow 6 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_15 : CheckedRow 6 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_16 : CheckedRow 6 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_17 : CheckedRow 6 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_18 : CheckedRow 6 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_19 : CheckedRow 6 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_20 : CheckedRow 6 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_21 : CheckedRow 6 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_22 : CheckedRow 6 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_23 : CheckedRow 6 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r06_24 : CheckedRow 6 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer06 : Checked := ⟨6, by
  intro y
  fin_cases y
  · exact r06_00.property
  · exact r06_01.property
  · exact r06_02.property
  · exact r06_03.property
  · exact r06_04.property
  · exact r06_05.property
  · exact r06_06.property
  · exact r06_07.property
  · exact r06_08.property
  · exact r06_09.property
  · exact r06_10.property
  · exact r06_11.property
  · exact r06_12.property
  · exact r06_13.property
  · exact r06_14.property
  · exact r06_15.property
  · exact r06_16.property
  · exact r06_17.property
  · exact r06_18.property
  · exact r06_19.property
  · exact r06_20.property
  · exact r06_21.property
  · exact r06_22.property
  · exact r06_23.property
  · exact r06_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_00 : CheckedRow 7 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_01 : CheckedRow 7 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_02 : CheckedRow 7 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_03 : CheckedRow 7 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_04 : CheckedRow 7 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_05 : CheckedRow 7 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_06 : CheckedRow 7 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_07 : CheckedRow 7 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_08 : CheckedRow 7 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_09 : CheckedRow 7 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_10 : CheckedRow 7 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_11 : CheckedRow 7 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_12 : CheckedRow 7 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_13 : CheckedRow 7 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_14 : CheckedRow 7 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_15 : CheckedRow 7 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_16 : CheckedRow 7 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_17 : CheckedRow 7 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_18 : CheckedRow 7 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_19 : CheckedRow 7 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_20 : CheckedRow 7 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_21 : CheckedRow 7 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_22 : CheckedRow 7 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_23 : CheckedRow 7 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r07_24 : CheckedRow 7 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer07 : Checked := ⟨7, by
  intro y
  fin_cases y
  · exact r07_00.property
  · exact r07_01.property
  · exact r07_02.property
  · exact r07_03.property
  · exact r07_04.property
  · exact r07_05.property
  · exact r07_06.property
  · exact r07_07.property
  · exact r07_08.property
  · exact r07_09.property
  · exact r07_10.property
  · exact r07_11.property
  · exact r07_12.property
  · exact r07_13.property
  · exact r07_14.property
  · exact r07_15.property
  · exact r07_16.property
  · exact r07_17.property
  · exact r07_18.property
  · exact r07_19.property
  · exact r07_20.property
  · exact r07_21.property
  · exact r07_22.property
  · exact r07_23.property
  · exact r07_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_00 : CheckedRow 8 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_01 : CheckedRow 8 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_02 : CheckedRow 8 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_03 : CheckedRow 8 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_04 : CheckedRow 8 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_05 : CheckedRow 8 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_06 : CheckedRow 8 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_07 : CheckedRow 8 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_08 : CheckedRow 8 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_09 : CheckedRow 8 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_10 : CheckedRow 8 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_11 : CheckedRow 8 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_12 : CheckedRow 8 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_13 : CheckedRow 8 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_14 : CheckedRow 8 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_15 : CheckedRow 8 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_16 : CheckedRow 8 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_17 : CheckedRow 8 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_18 : CheckedRow 8 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_19 : CheckedRow 8 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_20 : CheckedRow 8 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_21 : CheckedRow 8 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_22 : CheckedRow 8 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_23 : CheckedRow 8 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r08_24 : CheckedRow 8 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer08 : Checked := ⟨8, by
  intro y
  fin_cases y
  · exact r08_00.property
  · exact r08_01.property
  · exact r08_02.property
  · exact r08_03.property
  · exact r08_04.property
  · exact r08_05.property
  · exact r08_06.property
  · exact r08_07.property
  · exact r08_08.property
  · exact r08_09.property
  · exact r08_10.property
  · exact r08_11.property
  · exact r08_12.property
  · exact r08_13.property
  · exact r08_14.property
  · exact r08_15.property
  · exact r08_16.property
  · exact r08_17.property
  · exact r08_18.property
  · exact r08_19.property
  · exact r08_20.property
  · exact r08_21.property
  · exact r08_22.property
  · exact r08_23.property
  · exact r08_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_00 : CheckedRow 9 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_01 : CheckedRow 9 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_02 : CheckedRow 9 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_03 : CheckedRow 9 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_04 : CheckedRow 9 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_05 : CheckedRow 9 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_06 : CheckedRow 9 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_07 : CheckedRow 9 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_08 : CheckedRow 9 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_09 : CheckedRow 9 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_10 : CheckedRow 9 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_11 : CheckedRow 9 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_12 : CheckedRow 9 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_13 : CheckedRow 9 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_14 : CheckedRow 9 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_15 : CheckedRow 9 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_16 : CheckedRow 9 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_17 : CheckedRow 9 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_18 : CheckedRow 9 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_19 : CheckedRow 9 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_20 : CheckedRow 9 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_21 : CheckedRow 9 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_22 : CheckedRow 9 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_23 : CheckedRow 9 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r09_24 : CheckedRow 9 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer09 : Checked := ⟨9, by
  intro y
  fin_cases y
  · exact r09_00.property
  · exact r09_01.property
  · exact r09_02.property
  · exact r09_03.property
  · exact r09_04.property
  · exact r09_05.property
  · exact r09_06.property
  · exact r09_07.property
  · exact r09_08.property
  · exact r09_09.property
  · exact r09_10.property
  · exact r09_11.property
  · exact r09_12.property
  · exact r09_13.property
  · exact r09_14.property
  · exact r09_15.property
  · exact r09_16.property
  · exact r09_17.property
  · exact r09_18.property
  · exact r09_19.property
  · exact r09_20.property
  · exact r09_21.property
  · exact r09_22.property
  · exact r09_23.property
  · exact r09_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_00 : CheckedRow 10 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_01 : CheckedRow 10 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_02 : CheckedRow 10 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_03 : CheckedRow 10 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_04 : CheckedRow 10 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_05 : CheckedRow 10 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_06 : CheckedRow 10 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_07 : CheckedRow 10 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_08 : CheckedRow 10 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_09 : CheckedRow 10 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_10 : CheckedRow 10 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_11 : CheckedRow 10 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_12 : CheckedRow 10 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_13 : CheckedRow 10 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_14 : CheckedRow 10 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_15 : CheckedRow 10 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_16 : CheckedRow 10 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_17 : CheckedRow 10 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_18 : CheckedRow 10 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_19 : CheckedRow 10 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_20 : CheckedRow 10 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_21 : CheckedRow 10 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_22 : CheckedRow 10 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_23 : CheckedRow 10 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r10_24 : CheckedRow 10 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer10 : Checked := ⟨10, by
  intro y
  fin_cases y
  · exact r10_00.property
  · exact r10_01.property
  · exact r10_02.property
  · exact r10_03.property
  · exact r10_04.property
  · exact r10_05.property
  · exact r10_06.property
  · exact r10_07.property
  · exact r10_08.property
  · exact r10_09.property
  · exact r10_10.property
  · exact r10_11.property
  · exact r10_12.property
  · exact r10_13.property
  · exact r10_14.property
  · exact r10_15.property
  · exact r10_16.property
  · exact r10_17.property
  · exact r10_18.property
  · exact r10_19.property
  · exact r10_20.property
  · exact r10_21.property
  · exact r10_22.property
  · exact r10_23.property
  · exact r10_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_00 : CheckedRow 11 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_01 : CheckedRow 11 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_02 : CheckedRow 11 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_03 : CheckedRow 11 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_04 : CheckedRow 11 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_05 : CheckedRow 11 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_06 : CheckedRow 11 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_07 : CheckedRow 11 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_08 : CheckedRow 11 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_09 : CheckedRow 11 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_10 : CheckedRow 11 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_11 : CheckedRow 11 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_12 : CheckedRow 11 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_13 : CheckedRow 11 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_14 : CheckedRow 11 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_15 : CheckedRow 11 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_16 : CheckedRow 11 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_17 : CheckedRow 11 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_18 : CheckedRow 11 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_19 : CheckedRow 11 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_20 : CheckedRow 11 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_21 : CheckedRow 11 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_22 : CheckedRow 11 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_23 : CheckedRow 11 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r11_24 : CheckedRow 11 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer11 : Checked := ⟨11, by
  intro y
  fin_cases y
  · exact r11_00.property
  · exact r11_01.property
  · exact r11_02.property
  · exact r11_03.property
  · exact r11_04.property
  · exact r11_05.property
  · exact r11_06.property
  · exact r11_07.property
  · exact r11_08.property
  · exact r11_09.property
  · exact r11_10.property
  · exact r11_11.property
  · exact r11_12.property
  · exact r11_13.property
  · exact r11_14.property
  · exact r11_15.property
  · exact r11_16.property
  · exact r11_17.property
  · exact r11_18.property
  · exact r11_19.property
  · exact r11_20.property
  · exact r11_21.property
  · exact r11_22.property
  · exact r11_23.property
  · exact r11_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_00 : CheckedRow 12 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_01 : CheckedRow 12 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_02 : CheckedRow 12 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_03 : CheckedRow 12 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_04 : CheckedRow 12 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_05 : CheckedRow 12 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_06 : CheckedRow 12 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_07 : CheckedRow 12 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_08 : CheckedRow 12 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_09 : CheckedRow 12 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_10 : CheckedRow 12 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_11 : CheckedRow 12 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_12 : CheckedRow 12 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_13 : CheckedRow 12 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_14 : CheckedRow 12 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_15 : CheckedRow 12 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_16 : CheckedRow 12 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_17 : CheckedRow 12 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_18 : CheckedRow 12 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_19 : CheckedRow 12 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_20 : CheckedRow 12 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_21 : CheckedRow 12 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_22 : CheckedRow 12 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_23 : CheckedRow 12 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r12_24 : CheckedRow 12 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer12 : Checked := ⟨12, by
  intro y
  fin_cases y
  · exact r12_00.property
  · exact r12_01.property
  · exact r12_02.property
  · exact r12_03.property
  · exact r12_04.property
  · exact r12_05.property
  · exact r12_06.property
  · exact r12_07.property
  · exact r12_08.property
  · exact r12_09.property
  · exact r12_10.property
  · exact r12_11.property
  · exact r12_12.property
  · exact r12_13.property
  · exact r12_14.property
  · exact r12_15.property
  · exact r12_16.property
  · exact r12_17.property
  · exact r12_18.property
  · exact r12_19.property
  · exact r12_20.property
  · exact r12_21.property
  · exact r12_22.property
  · exact r12_23.property
  · exact r12_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_00 : CheckedRow 13 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_01 : CheckedRow 13 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_02 : CheckedRow 13 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_03 : CheckedRow 13 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_04 : CheckedRow 13 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_05 : CheckedRow 13 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_06 : CheckedRow 13 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_07 : CheckedRow 13 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_08 : CheckedRow 13 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_09 : CheckedRow 13 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_10 : CheckedRow 13 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_11 : CheckedRow 13 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_12 : CheckedRow 13 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_13 : CheckedRow 13 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_14 : CheckedRow 13 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_15 : CheckedRow 13 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_16 : CheckedRow 13 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_17 : CheckedRow 13 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_18 : CheckedRow 13 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_19 : CheckedRow 13 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_20 : CheckedRow 13 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_21 : CheckedRow 13 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_22 : CheckedRow 13 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_23 : CheckedRow 13 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r13_24 : CheckedRow 13 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer13 : Checked := ⟨13, by
  intro y
  fin_cases y
  · exact r13_00.property
  · exact r13_01.property
  · exact r13_02.property
  · exact r13_03.property
  · exact r13_04.property
  · exact r13_05.property
  · exact r13_06.property
  · exact r13_07.property
  · exact r13_08.property
  · exact r13_09.property
  · exact r13_10.property
  · exact r13_11.property
  · exact r13_12.property
  · exact r13_13.property
  · exact r13_14.property
  · exact r13_15.property
  · exact r13_16.property
  · exact r13_17.property
  · exact r13_18.property
  · exact r13_19.property
  · exact r13_20.property
  · exact r13_21.property
  · exact r13_22.property
  · exact r13_23.property
  · exact r13_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_00 : CheckedRow 14 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_01 : CheckedRow 14 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_02 : CheckedRow 14 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_03 : CheckedRow 14 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_04 : CheckedRow 14 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_05 : CheckedRow 14 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_06 : CheckedRow 14 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_07 : CheckedRow 14 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_08 : CheckedRow 14 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_09 : CheckedRow 14 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_10 : CheckedRow 14 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_11 : CheckedRow 14 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_12 : CheckedRow 14 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_13 : CheckedRow 14 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_14 : CheckedRow 14 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_15 : CheckedRow 14 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_16 : CheckedRow 14 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_17 : CheckedRow 14 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_18 : CheckedRow 14 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_19 : CheckedRow 14 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_20 : CheckedRow 14 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_21 : CheckedRow 14 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_22 : CheckedRow 14 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_23 : CheckedRow 14 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r14_24 : CheckedRow 14 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer14 : Checked := ⟨14, by
  intro y
  fin_cases y
  · exact r14_00.property
  · exact r14_01.property
  · exact r14_02.property
  · exact r14_03.property
  · exact r14_04.property
  · exact r14_05.property
  · exact r14_06.property
  · exact r14_07.property
  · exact r14_08.property
  · exact r14_09.property
  · exact r14_10.property
  · exact r14_11.property
  · exact r14_12.property
  · exact r14_13.property
  · exact r14_14.property
  · exact r14_15.property
  · exact r14_16.property
  · exact r14_17.property
  · exact r14_18.property
  · exact r14_19.property
  · exact r14_20.property
  · exact r14_21.property
  · exact r14_22.property
  · exact r14_23.property
  · exact r14_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_00 : CheckedRow 15 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_01 : CheckedRow 15 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_02 : CheckedRow 15 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_03 : CheckedRow 15 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_04 : CheckedRow 15 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_05 : CheckedRow 15 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_06 : CheckedRow 15 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_07 : CheckedRow 15 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_08 : CheckedRow 15 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_09 : CheckedRow 15 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_10 : CheckedRow 15 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_11 : CheckedRow 15 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_12 : CheckedRow 15 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_13 : CheckedRow 15 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_14 : CheckedRow 15 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_15 : CheckedRow 15 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_16 : CheckedRow 15 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_17 : CheckedRow 15 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_18 : CheckedRow 15 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_19 : CheckedRow 15 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_20 : CheckedRow 15 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_21 : CheckedRow 15 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_22 : CheckedRow 15 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_23 : CheckedRow 15 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r15_24 : CheckedRow 15 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer15 : Checked := ⟨15, by
  intro y
  fin_cases y
  · exact r15_00.property
  · exact r15_01.property
  · exact r15_02.property
  · exact r15_03.property
  · exact r15_04.property
  · exact r15_05.property
  · exact r15_06.property
  · exact r15_07.property
  · exact r15_08.property
  · exact r15_09.property
  · exact r15_10.property
  · exact r15_11.property
  · exact r15_12.property
  · exact r15_13.property
  · exact r15_14.property
  · exact r15_15.property
  · exact r15_16.property
  · exact r15_17.property
  · exact r15_18.property
  · exact r15_19.property
  · exact r15_20.property
  · exact r15_21.property
  · exact r15_22.property
  · exact r15_23.property
  · exact r15_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_00 : CheckedRow 16 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_01 : CheckedRow 16 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_02 : CheckedRow 16 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_03 : CheckedRow 16 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_04 : CheckedRow 16 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_05 : CheckedRow 16 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_06 : CheckedRow 16 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_07 : CheckedRow 16 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_08 : CheckedRow 16 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_09 : CheckedRow 16 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_10 : CheckedRow 16 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_11 : CheckedRow 16 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_12 : CheckedRow 16 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_13 : CheckedRow 16 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_14 : CheckedRow 16 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_15 : CheckedRow 16 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_16 : CheckedRow 16 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_17 : CheckedRow 16 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_18 : CheckedRow 16 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_19 : CheckedRow 16 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_20 : CheckedRow 16 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_21 : CheckedRow 16 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_22 : CheckedRow 16 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_23 : CheckedRow 16 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r16_24 : CheckedRow 16 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer16 : Checked := ⟨16, by
  intro y
  fin_cases y
  · exact r16_00.property
  · exact r16_01.property
  · exact r16_02.property
  · exact r16_03.property
  · exact r16_04.property
  · exact r16_05.property
  · exact r16_06.property
  · exact r16_07.property
  · exact r16_08.property
  · exact r16_09.property
  · exact r16_10.property
  · exact r16_11.property
  · exact r16_12.property
  · exact r16_13.property
  · exact r16_14.property
  · exact r16_15.property
  · exact r16_16.property
  · exact r16_17.property
  · exact r16_18.property
  · exact r16_19.property
  · exact r16_20.property
  · exact r16_21.property
  · exact r16_22.property
  · exact r16_23.property
  · exact r16_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_00 : CheckedRow 17 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_01 : CheckedRow 17 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_02 : CheckedRow 17 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_03 : CheckedRow 17 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_04 : CheckedRow 17 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_05 : CheckedRow 17 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_06 : CheckedRow 17 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_07 : CheckedRow 17 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_08 : CheckedRow 17 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_09 : CheckedRow 17 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_10 : CheckedRow 17 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_11 : CheckedRow 17 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_12 : CheckedRow 17 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_13 : CheckedRow 17 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_14 : CheckedRow 17 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_15 : CheckedRow 17 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_16 : CheckedRow 17 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_17 : CheckedRow 17 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_18 : CheckedRow 17 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_19 : CheckedRow 17 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_20 : CheckedRow 17 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_21 : CheckedRow 17 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_22 : CheckedRow 17 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_23 : CheckedRow 17 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r17_24 : CheckedRow 17 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer17 : Checked := ⟨17, by
  intro y
  fin_cases y
  · exact r17_00.property
  · exact r17_01.property
  · exact r17_02.property
  · exact r17_03.property
  · exact r17_04.property
  · exact r17_05.property
  · exact r17_06.property
  · exact r17_07.property
  · exact r17_08.property
  · exact r17_09.property
  · exact r17_10.property
  · exact r17_11.property
  · exact r17_12.property
  · exact r17_13.property
  · exact r17_14.property
  · exact r17_15.property
  · exact r17_16.property
  · exact r17_17.property
  · exact r17_18.property
  · exact r17_19.property
  · exact r17_20.property
  · exact r17_21.property
  · exact r17_22.property
  · exact r17_23.property
  · exact r17_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_00 : CheckedRow 18 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_01 : CheckedRow 18 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_02 : CheckedRow 18 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_03 : CheckedRow 18 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_04 : CheckedRow 18 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_05 : CheckedRow 18 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_06 : CheckedRow 18 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_07 : CheckedRow 18 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_08 : CheckedRow 18 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_09 : CheckedRow 18 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_10 : CheckedRow 18 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_11 : CheckedRow 18 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_12 : CheckedRow 18 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_13 : CheckedRow 18 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_14 : CheckedRow 18 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_15 : CheckedRow 18 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_16 : CheckedRow 18 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_17 : CheckedRow 18 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_18 : CheckedRow 18 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_19 : CheckedRow 18 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_20 : CheckedRow 18 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_21 : CheckedRow 18 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_22 : CheckedRow 18 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_23 : CheckedRow 18 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r18_24 : CheckedRow 18 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer18 : Checked := ⟨18, by
  intro y
  fin_cases y
  · exact r18_00.property
  · exact r18_01.property
  · exact r18_02.property
  · exact r18_03.property
  · exact r18_04.property
  · exact r18_05.property
  · exact r18_06.property
  · exact r18_07.property
  · exact r18_08.property
  · exact r18_09.property
  · exact r18_10.property
  · exact r18_11.property
  · exact r18_12.property
  · exact r18_13.property
  · exact r18_14.property
  · exact r18_15.property
  · exact r18_16.property
  · exact r18_17.property
  · exact r18_18.property
  · exact r18_19.property
  · exact r18_20.property
  · exact r18_21.property
  · exact r18_22.property
  · exact r18_23.property
  · exact r18_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_00 : CheckedRow 19 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_01 : CheckedRow 19 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_02 : CheckedRow 19 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_03 : CheckedRow 19 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_04 : CheckedRow 19 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_05 : CheckedRow 19 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_06 : CheckedRow 19 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_07 : CheckedRow 19 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_08 : CheckedRow 19 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_09 : CheckedRow 19 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_10 : CheckedRow 19 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_11 : CheckedRow 19 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_12 : CheckedRow 19 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_13 : CheckedRow 19 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_14 : CheckedRow 19 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_15 : CheckedRow 19 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_16 : CheckedRow 19 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_17 : CheckedRow 19 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_18 : CheckedRow 19 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_19 : CheckedRow 19 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_20 : CheckedRow 19 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_21 : CheckedRow 19 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_22 : CheckedRow 19 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_23 : CheckedRow 19 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r19_24 : CheckedRow 19 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer19 : Checked := ⟨19, by
  intro y
  fin_cases y
  · exact r19_00.property
  · exact r19_01.property
  · exact r19_02.property
  · exact r19_03.property
  · exact r19_04.property
  · exact r19_05.property
  · exact r19_06.property
  · exact r19_07.property
  · exact r19_08.property
  · exact r19_09.property
  · exact r19_10.property
  · exact r19_11.property
  · exact r19_12.property
  · exact r19_13.property
  · exact r19_14.property
  · exact r19_15.property
  · exact r19_16.property
  · exact r19_17.property
  · exact r19_18.property
  · exact r19_19.property
  · exact r19_20.property
  · exact r19_21.property
  · exact r19_22.property
  · exact r19_23.property
  · exact r19_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_00 : CheckedRow 20 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_01 : CheckedRow 20 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_02 : CheckedRow 20 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_03 : CheckedRow 20 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_04 : CheckedRow 20 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_05 : CheckedRow 20 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_06 : CheckedRow 20 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_07 : CheckedRow 20 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_08 : CheckedRow 20 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_09 : CheckedRow 20 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_10 : CheckedRow 20 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_11 : CheckedRow 20 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_12 : CheckedRow 20 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_13 : CheckedRow 20 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_14 : CheckedRow 20 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_15 : CheckedRow 20 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_16 : CheckedRow 20 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_17 : CheckedRow 20 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_18 : CheckedRow 20 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_19 : CheckedRow 20 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_20 : CheckedRow 20 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_21 : CheckedRow 20 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_22 : CheckedRow 20 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_23 : CheckedRow 20 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r20_24 : CheckedRow 20 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer20 : Checked := ⟨20, by
  intro y
  fin_cases y
  · exact r20_00.property
  · exact r20_01.property
  · exact r20_02.property
  · exact r20_03.property
  · exact r20_04.property
  · exact r20_05.property
  · exact r20_06.property
  · exact r20_07.property
  · exact r20_08.property
  · exact r20_09.property
  · exact r20_10.property
  · exact r20_11.property
  · exact r20_12.property
  · exact r20_13.property
  · exact r20_14.property
  · exact r20_15.property
  · exact r20_16.property
  · exact r20_17.property
  · exact r20_18.property
  · exact r20_19.property
  · exact r20_20.property
  · exact r20_21.property
  · exact r20_22.property
  · exact r20_23.property
  · exact r20_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_00 : CheckedRow 21 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_01 : CheckedRow 21 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_02 : CheckedRow 21 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_03 : CheckedRow 21 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_04 : CheckedRow 21 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_05 : CheckedRow 21 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_06 : CheckedRow 21 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_07 : CheckedRow 21 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_08 : CheckedRow 21 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_09 : CheckedRow 21 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_10 : CheckedRow 21 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_11 : CheckedRow 21 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_12 : CheckedRow 21 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_13 : CheckedRow 21 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_14 : CheckedRow 21 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_15 : CheckedRow 21 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_16 : CheckedRow 21 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_17 : CheckedRow 21 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_18 : CheckedRow 21 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_19 : CheckedRow 21 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_20 : CheckedRow 21 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_21 : CheckedRow 21 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_22 : CheckedRow 21 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_23 : CheckedRow 21 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r21_24 : CheckedRow 21 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer21 : Checked := ⟨21, by
  intro y
  fin_cases y
  · exact r21_00.property
  · exact r21_01.property
  · exact r21_02.property
  · exact r21_03.property
  · exact r21_04.property
  · exact r21_05.property
  · exact r21_06.property
  · exact r21_07.property
  · exact r21_08.property
  · exact r21_09.property
  · exact r21_10.property
  · exact r21_11.property
  · exact r21_12.property
  · exact r21_13.property
  · exact r21_14.property
  · exact r21_15.property
  · exact r21_16.property
  · exact r21_17.property
  · exact r21_18.property
  · exact r21_19.property
  · exact r21_20.property
  · exact r21_21.property
  · exact r21_22.property
  · exact r21_23.property
  · exact r21_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_00 : CheckedRow 22 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_01 : CheckedRow 22 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_02 : CheckedRow 22 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_03 : CheckedRow 22 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_04 : CheckedRow 22 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_05 : CheckedRow 22 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_06 : CheckedRow 22 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_07 : CheckedRow 22 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_08 : CheckedRow 22 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_09 : CheckedRow 22 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_10 : CheckedRow 22 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_11 : CheckedRow 22 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_12 : CheckedRow 22 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_13 : CheckedRow 22 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_14 : CheckedRow 22 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_15 : CheckedRow 22 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_16 : CheckedRow 22 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_17 : CheckedRow 22 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_18 : CheckedRow 22 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_19 : CheckedRow 22 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_20 : CheckedRow 22 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_21 : CheckedRow 22 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_22 : CheckedRow 22 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_23 : CheckedRow 22 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r22_24 : CheckedRow 22 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer22 : Checked := ⟨22, by
  intro y
  fin_cases y
  · exact r22_00.property
  · exact r22_01.property
  · exact r22_02.property
  · exact r22_03.property
  · exact r22_04.property
  · exact r22_05.property
  · exact r22_06.property
  · exact r22_07.property
  · exact r22_08.property
  · exact r22_09.property
  · exact r22_10.property
  · exact r22_11.property
  · exact r22_12.property
  · exact r22_13.property
  · exact r22_14.property
  · exact r22_15.property
  · exact r22_16.property
  · exact r22_17.property
  · exact r22_18.property
  · exact r22_19.property
  · exact r22_20.property
  · exact r22_21.property
  · exact r22_22.property
  · exact r22_23.property
  · exact r22_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_00 : CheckedRow 23 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_01 : CheckedRow 23 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_02 : CheckedRow 23 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_03 : CheckedRow 23 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_04 : CheckedRow 23 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_05 : CheckedRow 23 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_06 : CheckedRow 23 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_07 : CheckedRow 23 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_08 : CheckedRow 23 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_09 : CheckedRow 23 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_10 : CheckedRow 23 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_11 : CheckedRow 23 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_12 : CheckedRow 23 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_13 : CheckedRow 23 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_14 : CheckedRow 23 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_15 : CheckedRow 23 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_16 : CheckedRow 23 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_17 : CheckedRow 23 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_18 : CheckedRow 23 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_19 : CheckedRow 23 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_20 : CheckedRow 23 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_21 : CheckedRow 23 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_22 : CheckedRow 23 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_23 : CheckedRow 23 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r23_24 : CheckedRow 23 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer23 : Checked := ⟨23, by
  intro y
  fin_cases y
  · exact r23_00.property
  · exact r23_01.property
  · exact r23_02.property
  · exact r23_03.property
  · exact r23_04.property
  · exact r23_05.property
  · exact r23_06.property
  · exact r23_07.property
  · exact r23_08.property
  · exact r23_09.property
  · exact r23_10.property
  · exact r23_11.property
  · exact r23_12.property
  · exact r23_13.property
  · exact r23_14.property
  · exact r23_15.property
  · exact r23_16.property
  · exact r23_17.property
  · exact r23_18.property
  · exact r23_19.property
  · exact r23_20.property
  · exact r23_21.property
  · exact r23_22.property
  · exact r23_23.property
  · exact r23_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_00 : CheckedRow 24 := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_01 : CheckedRow 24 := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_02 : CheckedRow 24 := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_03 : CheckedRow 24 := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_04 : CheckedRow 24 := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_05 : CheckedRow 24 := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_06 : CheckedRow 24 := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_07 : CheckedRow 24 := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_08 : CheckedRow 24 := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_09 : CheckedRow 24 := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_10 : CheckedRow 24 := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_11 : CheckedRow 24 := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_12 : CheckedRow 24 := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_13 : CheckedRow 24 := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_14 : CheckedRow 24 := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_15 : CheckedRow 24 := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_16 : CheckedRow 24 := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_17 : CheckedRow 24 := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_18 : CheckedRow 24 := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_19 : CheckedRow 24 := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_20 : CheckedRow 24 := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_21 : CheckedRow 24 := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_22 : CheckedRow 24 := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_23 : CheckedRow 24 := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def r24_24 : CheckedRow 24 := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def layer24 : Checked := ⟨24, by
  intro y
  fin_cases y
  · exact r24_00.property
  · exact r24_01.property
  · exact r24_02.property
  · exact r24_03.property
  · exact r24_04.property
  · exact r24_05.property
  · exact r24_06.property
  · exact r24_07.property
  · exact r24_08.property
  · exact r24_09.property
  · exact r24_10.property
  · exact r24_11.property
  · exact r24_12.property
  · exact r24_13.property
  · exact r24_14.property
  · exact r24_15.property
  · exact r24_16.property
  · exact r24_17.property
  · exact r24_18.property
  · exact r24_19.property
  · exact r24_20.property
  · exact r24_21.property
  · exact r24_22.property
  · exact r24_23.property
  · exact r24_24.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified (z : Fin 25) : Slice z := by
  fin_cases z
  · exact layer00.property
  · exact layer01.property
  · exact layer02.property
  · exact layer03.property
  · exact layer04.property
  · exact layer05.property
  · exact layer06.property
  · exact layer07.property
  · exact layer08.property
  · exact layer09.property
  · exact layer10.property
  · exact layer11.property
  · exact layer12.property
  · exact layer13.property
  · exact layer14.property
  · exact layer15.property
  · exact layer16.property
  · exact layer17.property
  · exact layer18.property
  · exact layer19.property
  · exact layer20.property
  · exact layer21.property
  · exact layer22.property
  · exact layer23.property
  · exact layer24.property

/- Every cell to which the certificate assigned a pointer passes its local check. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cells (p : Cell) (hp : pointer p ≠ 0) : cellOK p = true := by
  rcases p with ⟨x, y, z⟩
  by_cases h : -12 ≤ x ∧ x ≤ 12 ∧ -12 ≤ y ∧ y ≤ 12 ∧ -12 ≤ z ∧ z ≤ 12
  · let xi : Fin 25 := ⟨(x + 12).toNat, by omega⟩
    let yi : Fin 25 := ⟨(y + 12).toNat, by omega⟩
    let zi : Fin 25 := ⟨(z + 12).toNat, by omega⟩
    have ex : (xi.val : ℤ) - 12 = x := by dsimp [xi]; omega
    have ey : (yi.val : ℤ) - 12 = y := by dsimp [yi]; omega
    have ez : (zi.val : ℤ) - 12 = z := by dsimp [zi]; omega
    simpa only [box, ex, ey, ez] using verified zi yi xi
  · exact (hp (by simp [pointer, h])).elim

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_codes : ∀ (c : Fin 96) (a b d : Fin 3),
    pointer (TscHistogram.decode (c, a, b, d)) ≠ 0 := by
  decide +kernel

/- The finite certificate contains every cell of the complete fan's anchor set. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem anchor_present (a : fan.AnchorCell) : pointer a.val ≠ 0 := by
  let u := TscHistogram.encode model FastChart.locate FastChart.locates a
  have eqn := TscHistogram.decode_encode model FastChart.locate FastChart.locates reconstruct a
  change TscHistogram.decode u = a.val at eqn
  rw [← eqn]
  exact all_codes u.1 u.2.1 u.2.2.1 u.2.2.2

end OpenMath.A033616.TscSupportUpperCheck

/-! The root label can follow a path of the specified cost to its translate
by each of the 50 ray generators. A digit chooses one of its four neighbors. -/
namespace OpenMath.A033616.TscSupportPaths

open Tsc

private theorem degree_four : ∀ s : Label, (moves s).length = 4 := by
  decide +kernel

private def chosen (s : Label) (k : Fin 4) : Move :=
  (moves s)[k.val]'(by rw [degree_four]; exact k.isLt)

private theorem adjacent (v : Vertex) (k : Fin 4) :
    graph.Adj v (addMove v (chosen v.1 k)) := by
  apply mem_neighbors.mp
  apply Finset.mem_image.mpr
  refine ⟨chosen v.1 k, List.mem_toFinset.mpr ?_, rfl⟩
  exact List.getElem_mem _

private def follow (v : Vertex) : List (Fin 4) → Vertex
  | [] => v
  | k :: ks => follow (addMove v (chosen v.1 k)) ks

private theorem distance_bound (v : Vertex) (ks : List (Fin 4)) :
    graph.edist v (follow v ks) ≤ (ks.length : ℕ∞) := by
  induction ks generalizing v with
  | nil => simp [follow]
  | cons k ks ih =>
    let u := addMove v (chosen v.1 k)
    have step : graph.edist v u ≤ 1 := graph.edist_le_one_iff_adj_or_eq.mpr (.inl (adjacent v k))
    calc
      graph.edist v (follow v (k :: ks)) ≤ graph.edist v u + graph.edist u (follow u ks) :=
        graph.edist_triangle
      _ ≤ 1 + (ks.length : ℕ∞) := add_le_add step (ih u)
      _ = ((k :: ks).length : ℕ∞) := by simp [add_comm]

private def paths : Array (List (Fin 4)) := #[
  [2, 2, 0, 0, 3, 3, 2, 1, 0, 1, 1, 3, 1, 1, 1, 0, 3, 2, 0, 1, 0, 2, 3, 3],
  [2, 2, 0, 0, 3, 3, 2, 0, 0, 0, 0, 1, 3, 1, 3, 2, 3, 3],
  [2, 2, 0, 0, 3, 3, 2, 1, 0, 1, 1, 3, 1, 1, 1, 3, 2, 3],
  [2, 0, 2, 0, 0, 0, 1, 2, 3, 1, 0, 2, 0, 1, 0, 2, 3, 3],
  [3, 0, 3, 3, 2, 3, 0, 2, 3, 3, 3, 3, 2, 3, 0, 1, 3, 3, 2, 3, 2, 3, 3, 3],
  [3, 0, 3, 3, 2, 3, 0, 2, 0, 2, 1, 3, 2, 3, 2, 3, 3, 3],
  [1, 1, 2, 0, 1, 3, 3, 0, 1, 2, 3, 2, 3, 3],
  [1, 1, 0, 2, 0, 0, 2, 2, 1, 2, 3, 0, 1, 2, 3, 2, 3, 3],
  [1, 1, 0, 2, 0, 0, 2, 2, 1, 2, 3, 0, 1, 2, 3, 1, 1, 2, 2, 1, 0, 2, 2, 3],
  [3, 0, 3, 3, 2, 3, 0, 2, 3, 1, 3, 2, 1, 0, 2, 3, 2, 3],
  [2, 2, 0, 0, 3, 3, 2, 3, 3, 3],
  [1, 1, 0, 2, 0, 1, 0, 2, 3, 3],
  [1, 1, 0, 2, 0, 0, 2, 2, 1, 2, 3, 2, 0, 1, 0, 2, 2, 3],
  [2, 2, 0, 1, 3, 2, 3, 2, 2, 1, 1, 3, 2, 3],
  [2, 0, 2, 0, 0, 0, 1, 2, 2, 3],
  [2, 0, 1, 0, 2, 2, 3, 2, 0, 1, 0, 2, 2, 3],
  [2, 0, 2, 0, 3, 3, 2, 1, 2, 3, 3, 2, 2, 1, 1, 3, 2, 3],
  [2, 0, 2, 0, 3, 3, 2, 1, 2, 3, 1, 0, 0, 0, 1, 1, 2, 3],
  [2, 0, 2, 0, 3, 3, 2, 1, 2, 3, 3, 2, 2, 1, 0, 3, 0, 1, 1, 0, 1, 1, 2, 3],
  [1, 2, 0, 2, 3, 2, 3, 0, 2, 0, 1, 2, 0, 3, 2, 2, 3, 3],
  [3, 0, 3, 3, 2, 3, 0, 2, 3, 3, 2, 1, 0, 2, 2, 2, 3, 3],
  [1, 2, 0, 2, 3, 2, 2, 2, 3, 3],
  [1, 1, 0, 2, 0, 0, 2, 3, 3, 3],
  [1, 1, 0, 2, 0, 0, 2, 2, 1, 2, 3, 0, 0, 0, 2, 3, 2, 3],
  [3, 0, 3, 1, 1, 2, 2, 3, 2, 3],
  [0, 0, 0, 0, 1, 2, 1, 0, 2, 3],
  [3, 0, 3, 1, 1, 3, 3, 3, 0, 1, 0, 2, 2, 1, 2, 3, 2, 3],
  [2, 0, 2, 0, 3, 3, 3, 3, 3, 3],
  [0, 1, 0, 1, 0, 0, 0, 1, 2, 3],
  [0, 1, 0, 1, 0, 0, 0, 1, 2, 0, 0, 0, 1, 2, 1, 0, 2, 3],
  [2, 0, 2, 0, 3, 3, 2, 1, 2, 3, 3, 1, 1, 2, 3, 2, 3, 3],
  [1, 2, 0, 2, 3, 2, 3, 0, 2, 2, 3, 3, 2, 1, 0, 2, 2, 2, 0, 0, 2, 3, 3, 3],
  [1, 2, 0, 2, 3, 2, 3, 0, 2, 2, 3, 3, 2, 1, 3, 2, 3, 3],
  [0, 0, 1, 0, 2, 3, 2, 3, 0, 2, 0, 2, 0, 0, 2, 3, 3, 3],
  [3, 0, 1, 3, 2, 3, 3, 3, 2, 1, 3, 2, 3, 3],
  [0, 0, 1, 0, 2, 3, 2, 2, 3, 3],
  [0, 0, 0, 2, 3, 2, 3, 0, 0, 0, 2, 3, 2, 3],
  [3, 0, 3, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 2, 2, 3, 3, 3],
  [0, 2, 0, 3, 3, 2, 2, 3, 3, 3],
  [0, 1, 2, 0, 0, 0, 2, 2, 3, 3],
  [0, 1, 2, 0, 0, 0, 2, 2, 0, 0, 0, 1, 2, 0, 0, 3, 2, 3],
  [3, 0, 3, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 2, 2, 0, 3, 3, 3, 3, 3, 3],
  [0, 2, 0, 3, 3, 2, 3, 3, 3, 0, 2, 0, 3, 3, 3, 3, 3, 3],
  [0, 1, 2, 0, 1, 3, 3, 1, 1, 2, 3, 2, 3, 3],
  [0, 1, 2, 0, 0, 0, 2, 2, 1, 0, 2, 2, 0, 0, 3, 2, 3, 3],
  [0, 1, 2, 0, 0, 0, 2, 2, 1, 0, 2, 2, 0, 0, 3, 2, 0, 0, 1, 2, 1, 0, 2, 3],
  [0, 2, 0, 3, 2, 3, 1, 2, 3, 3, 3, 3, 2, 1, 3, 2, 3, 3],
  [0, 2, 0, 3, 2, 3, 1, 2, 3, 0, 2, 1, 0, 1, 2, 2, 3, 3],
  [0, 2, 0, 3, 2, 3, 1, 2, 3, 3, 1, 0, 1, 3, 1, 2, 3, 3],
  [0, 2, 0, 3, 2, 3, 1, 2, 3, 3, 3, 1, 2, 1, 2, 0, 1, 3, 0, 1, 2, 2, 3, 3]]

private def route (i : Fin 50) : List (Fin 4) := paths[i.val]?.getD []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem endpoints : ∀ i : Fin 50,
    follow origin (route i) = (0, TscData.ray i) ∧
    (route i).length = TscData.length i := by
  decide +kernel

theorem cycles (i : Fin 50) :
    graph.edist origin (0, TscData.ray i) ≤ (TscData.length i : ℕ∞) := by
  obtain ⟨dest, len⟩ := endpoints i
  rw [← dest, ← len]
  exact distance_bound origin (route i)

end OpenMath.A033616.TscSupportPaths

/-! The finite certificate gives paths of the required lengths to all labels
of all 1,445 anchors. -/

namespace OpenMath.A033616.TscSupportUpper

open Tsc TscData OpenMath.A299896

theorem anchors (a : fan.AnchorCell) (s : Label) :
    graph.edist origin (s,a.val) ≤ (TscTable.anchorDist a.val s : ℕ∞) :=
  bound_of_checks TscSupportUpperCheck.cells TscSupportPaths.cycles a.val s
    (TscSupportUpperCheck.anchor_present a)

end OpenMath.A033616.TscSupportUpper

theorem OMA.solution : type_of% @OMA.S_oeis_a033616.main :=
  OpenMath.A033616.source_of_anchor_paths OpenMath.A033616.TscSupportUpper.anchors
