import OMAStatements.S_mo_285963

/-!
# Subcube directions after deleting vertices

The theorem `vertex_directions` proves Conjecture 1 of the MathOverflow question in all
dimensions. In characteristic two the coordinate differences commute and square to zero.
The common kernel of k generic linear combinations has dimension at least 2^(n-k).
It contains a nonzero function vanishing on the deleted vertices. On a component where
the function is nonzero, the difference equations have a singular coefficient matrix.
Specializing to the flips in a given direction produces a whole subcube in that component.

For Conjecture 2, it suffices to treat maximal deletion sets. When at most one vertex
is deleted per parallel A-cube, `meeting_cube` finds an intact representative of every
direction meeting an intact A-cube. The theorem `two_exchanges` gives a facet path for
directions obtained from A by exchanging at most two axes.

Problem proposed by karpasi. The original edge theorem is due to Andrei Kotlov.
The upstream Lean statement credits Sudharsan Rajendiran. Proof and reduction by @UlteriorAI.
https://mathoverflow.net/questions/285963
https://doi.org/10.1006/eujc.1999.0362
-/

namespace OMA.R_mo_285963_R1
open OMA.S_mo_285963
open scoped BigOperators
open Module

/-- Each square-zero operator has kernel dimension at least half the dimension of its domain.
Commutativity lets us iterate this estimate and impose the linear constraints given by L. -/
private theorem jointKernel {K : Type*} [Field K] {W : Type*} [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (k : ℕ)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : Fin k → Module.End K V) (sq : ∀ i x, T i (T i x) = 0)
    (comm : ∀ i j x, T i (T j x) = T j (T i x)) (L : V →ₗ[K] W)
    (h : 2 ^ k * finrank K W < finrank K V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 ∧ ∀ i, T i v = 0 := by
  classical
  induction k generalizing V with
  | zero =>
    have hn : ¬ Function.Injective L := by
      intro hi
      have := LinearMap.finrank_le_finrank_of_injective hi
      exact (not_lt_of_ge this) (by simpa using h)
    obtain ⟨v, hv, hv0⟩ := (LinearMap.ker L).ne_bot_iff.mp (fun he => hn (LinearMap.ker_eq_bot.mp he))
    exact ⟨v, hv0, hv, fun i => i.elim0⟩
  | succ k ih =>
    let U := LinearMap.ker (T 0)
    have hle : LinearMap.range (T 0) ≤ U := by
      rintro _ ⟨v, rfl⟩
      exact sq 0 v
    have hdim := Submodule.finrank_mono hle
    have hnull := (T 0).finrank_range_add_finrank_ker
    change finrank K (LinearMap.range (T 0)) + finrank K U = finrank K V at hnull
    let T' (i : Fin k) : Module.End K U := (T i.succ).restrict (p := U) (by
      intro x hx
      change T 0 (T i.succ x) = 0
      rw [comm, show T 0 x = 0 from hx, map_zero])
    have h' : 2 ^ k * finrank K W < finrank K U := by
      rw [pow_succ] at h
      nlinarith
    obtain ⟨v, hv, hL, hT⟩ := ih T' (fun i x => Subtype.ext (sq i.succ x))
      (fun i j x => Subtype.ext (comm i.succ j.succ x)) (L.comp U.subtype) h'
    refine ⟨v, fun e => hv (Subtype.ext e), hL, ?_⟩
    exact Fin.cases v.property (fun i => congrArg Subtype.val (hT i))

private def flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j = i then !(x j) else x j

private theorem flip_twice {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem flip_comm {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    flip i (flip j x) = flip j (flip i x) := by
  funext t
  unfold flip
  split_ifs <;> rfl

private theorem flip_adj {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Adj x (flip i x) := by
  unfold Adj
  have he : (Finset.univ.filter (fun j => x j ≠ flip i x j)) = {i} := by
    ext j
    by_cases h : j = i
    · subst j
      simp [flip]
    · simp [flip, h]
  simp [he]

private def diff {n : ℕ} (K : Type*) [Field K] (i : Fin n) :
    Module.End K ((Fin n → Bool) → K) where
  toFun f x := f x + f (flip i x)
  map_add' f g := by ext x; simp; abel
  map_smul' r f := by ext x; simp [mul_add]

private theorem diff_comm {n : ℕ} {K : Type*} [Field K] (i j : Fin n) :
    Commute (diff K i) (diff K j) := by
  change diff K i * diff K j = diff K j * diff K i
  apply LinearMap.ext
  intro f
  funext x
  change (f x + f (flip j x)) + (f (flip i x) + f (flip j (flip i x))) =
    (f x + f (flip i x)) + (f (flip j x) + f (flip i (flip j x)))
  rw [flip_comm i j]
  abel

private theorem diff_sq {n : ℕ} {K : Type*} [Field K] [CharP K 2] (i : Fin n) :
    diff K i * diff K i = 0 := by
  apply LinearMap.ext
  intro f
  funext x
  change (f x + f (flip i x)) + (f (flip i x) + f (flip i (flip i x))) = 0
  rw [flip_twice, add_comm (f (flip i x)), CharTwo.add_self_eq_zero]

private def weighted {n : ℕ} {K : Type*} [Field K] (a : Fin n → K) :=
  ∑ i, a i • diff K i

private theorem weighted_comm {n : ℕ} {K : Type*} [Field K] (a b : Fin n → K) :
    Commute (weighted a) (weighted b) := by
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  exact ((diff_comm i j).smul_left _).smul_right _

private theorem weighted_sq {n : ℕ} {K : Type*} [Field K] [CharP K 2] (a : Fin n → K) :
    weighted a * weighted a = 0 := by
  classical
  let t (i : Fin n) := a i • diff K i
  have hs (s : Finset (Fin n)) : (∑ i ∈ s, t i) * (∑ i ∈ s, t i) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hc : Commute (t i) (∑ j ∈ s, t j) := Commute.sum_right _ _ _
        (fun j _ => ((diff_comm i j).smul_left _).smul_right _)
      have hz : t i * t i = 0 := by simp [t, diff_sq]
      rw [Finset.sum_insert hi, add_mul, mul_add, mul_add, hz, ih, zero_add, add_zero, hc.eq]
      apply LinearMap.ext
      intro f
      funext x
      exact CharTwo.add_self_eq_zero _
  exact hs Finset.univ

private abbrev Poly (σ : Type*) := MvPolynomial σ (ZMod 2)
private abbrev Frac (σ : Type*) := FractionRing (Poly σ)

/-- An injective specialization supplies a polynomial left inverse up to a nonzero determinant. -/
private theorem generic_injective {σ I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix J I (Poly σ)) (a : σ → ZMod 2)
    (h : Function.Injective (M.map (MvPolynomial.eval a)).mulVec) :
    Function.Injective (M.map (algebraMap (Poly σ) (Frac σ))).mulVec := by
  classical
  let e := MvPolynomial.eval a
  let B := M.map e
  obtain ⟨g, hg⟩ := B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let N := LinearMap.toMatrix' g
  have hN : N * B = 1 := by
    have hB : LinearMap.toMatrix' B.mulVecLin = B := LinearMap.toMatrix'_toLin' _
    simpa only [LinearMap.toMatrix'_comp, hB, LinearMap.toMatrix'_id, N] using
      congrArg LinearMap.toMatrix' hg
  let P := N.map (MvPolynomial.C : ZMod 2 →+* Poly σ) * M
  have hP : P.map e = 1 := by
    rw [show P.map e = (N.map MvPolynomial.C).map e * B from Matrix.map_mul]
    have hE : (N.map MvPolynomial.C).map e = N := by ext; simp [e]
    rwa [hE]
  have hdet : P.det ≠ 0 := by
    intro hz
    have : e P.det = (P.map e).det := e.map_det P
    rw [hz, map_zero, hP, Matrix.det_one] at this
    exact zero_ne_one this
  let f := algebraMap (Poly σ) (Frac σ)
  have hf : (P.map f).det ≠ 0 := by
    rw [← show f P.det = (P.map f).det from f.map_det P]
    exact fun hz => hdet ((IsFractionRing.injective (Poly σ) (Frac σ)).eq_iff.mp
      (hz.trans f.map_zero.symm))
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((P.map f).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr hf))
  intro x y hxy
  apply hinj
  simp only [P, Matrix.map_mul, ← Matrix.mulVec_mulVec]
  exact congrArg _ hxy

private theorem cube_of_closed {n : ℕ} (U : (Fin n → Bool) → Prop) (D : Finset (Fin n))
    (cl : ∀ i ∈ D, ∀ x, U x → U (flip i x)) (x : Fin n → Bool) (hx : U x) :
    ∀ y ∈ cube D x, U y := by
  classical
  induction D using Finset.induction_on generalizing x with
  | empty =>
    intro y hy
    exact (show y = x from funext fun j => hy j (by simp)) ▸ hx
  | @insert i D hi ih =>
    intro y hy
    have hrest (j : Fin n) (hj : j ∉ D) (hji : j ≠ i) : y j = x j :=
      hy j (by simp [hj, hji])
    have hcl := fun j (hj : j ∈ D) => cl j (Finset.mem_insert_of_mem hj)
    by_cases h : y i = x i
    · apply ih hcl x hx y
      intro j hj
      by_cases hji : j = i
      · simpa [hji] using h
      · exact hrest j hj hji
    · apply ih hcl (flip i x) (cl i (by simp) x hx) y
      intro j hj
      by_cases hji : j = i
      · subst j
        cases h₁ : y i <;> cases h₂ : x i <;> simp_all [flip]
      · simpa [flip, hji] using hrest j hj hji

private abbrev Vertex (n : ℕ) := Fin n → Bool

private def extend {n : ℕ} {K : Type*} [Zero K] (C : Finset (Vertex n)) (g : C → K)
    (x : Vertex n) : K := if h : x ∈ C then g ⟨x, h⟩ else 0

/-- The rows are the weighted coordinate differences at vertices of C, with zero boundary values. -/
private def stencil {n k : ℕ} {R : Type*} [CommRing R] (C : Finset (Vertex n))
    (a : Fin k → Fin n → R) : Matrix (Fin k × C) C R :=
  fun p y => ∑ i, a p.1 i * ((if p.2 = y then 1 else 0) +
    (if flip i p.2.val = y.val then 1 else 0))

private theorem stencil_map {n k : ℕ} {R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (C : Finset (Vertex n)) (a : Fin k → Fin n → R) :
    (stencil C a).map φ = stencil C (fun j i => φ (a j i)) := by
  ext p y
  simp only [Matrix.map_apply, stencil, map_sum, map_mul, map_add]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

private theorem stencil_apply {n k : ℕ} {K : Type*} [Field K] (C : Finset (Vertex n))
    (a : Fin k → Fin n → K) (g : C → K) (j : Fin k) (x : C) :
    (stencil C a).mulVec g (j, x) = ∑ i, a j i * (g x + extend C g (flip i x)) := by
  classical
  have eval (z : Vertex n) :
      (∑ y : C, (if z = y.val then (1 : K) else 0) * g y) = extend C g z := by
    by_cases hz : z ∈ C
    · let w : C := ⟨z, hz⟩
      have he (y : C) : z = y.val ↔ y = w := ⟨fun h => Subtype.ext h.symm, fun h => by
        subst y
        rfl⟩
      simp [he, extend, hz, w]
    · have hn (y : C) : z ≠ y.val := fun e => hz (e ▸ y.property)
      simp [hn, extend, hz]
  simp only [Matrix.mulVec, dotProduct, stencil, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, eval]
  congr 2
  simp

/-- Specialize the rows to the individual flips in D. The support of a nonzero kernel vector
is then closed under those flips, including at the boundary of C. -/
private theorem cube_from_singular {n k : ℕ} (C : Finset (Vertex n))
    (D : Finset (Fin n)) (hD : D.card = k)
    (M : Matrix (Fin k × C) C (Poly (Fin k × Fin n)))
    (hM : M = stencil C (fun j i => MvPolynomial.X (j, i)))
    (sing : ¬ Function.Injective (M.map (algebraMap _ (Frac (Fin k × Fin n)))).mulVec) :
    ∃ w : Vertex n, ∀ y ∈ cube D w, y ∈ C := by
  classical
  let e : Fin k ≃ D := (Fintype.equivFinOfCardEq (by simpa using hD)).symm
  let a (p : Fin k × Fin n) : ZMod 2 := if p.2 = (e p.1).val then 1 else 0
  have hinj : ¬ Function.Injective (M.map (MvPolynomial.eval a)).mulVec :=
    fun h => sing (generic_injective M a h)
  have hk : LinearMap.ker (M.map (MvPolynomial.eval a)).mulVecLin ≠ ⊥ :=
    fun h => hinj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨g, hg, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hg' : (stencil C (fun j i => a (j, i))).mulVec g = 0 := by
    change (M.map (MvPolynomial.eval a)).mulVec g = 0 at hg
    simpa [hM, stencil_map] using hg
  have cl (i : Fin n) (hi : i ∈ D) (x : Vertex n) (hx : extend C g x ≠ 0) :
      extend C g (flip i x) ≠ 0 := by
    have hxC : x ∈ C := by by_contra hn; exact hx (by simp [extend, hn])
    let w : C := ⟨x, hxC⟩
    let j := e.symm ⟨i, hi⟩
    have hej : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply _)
    have hrow := congrFun hg' (j, w)
    rw [stencil_apply] at hrow
    have hsum : g w + extend C g (flip i x) = 0 := by
      simpa [a, hej, w] using hrow
    intro hz
    apply hx
    rw [hz, add_zero] at hsum
    simpa [extend, hxC, w] using hsum
  obtain ⟨x, hx⟩ : ∃ x : C, g x ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have hw : extend C g x.val ≠ 0 := by simpa [extend, x.property] using hx
  refine ⟨x.val, fun y hy => ?_⟩
  have h := cube_of_closed (fun z => extend C g z ≠ 0) D cl x.val hw y hy
  by_contra hn
  exact h (by simp [extend, hn])

/-- The vertex-connected generalization of Kotlov's theorem, for every cube dimension. -/
theorem vertex_directions (n k : ℕ) (hkn : k < n) (S : Finset (Fin n → Bool))
    (hS : S.card < 2 ^ (n - k)) :
    ∃ v, v ∉ S ∧ ∀ D : Finset (Fin n), D.card = k → ∃ x, (∀ y ∈ cube D x, y ∉ S) ∧
      ∀ y ∈ cube D x, Relation.ReflTransGen (AdjOff S) v y := by
  classical
  let σ := Fin k × Fin n
  let K := Frac σ
  let inc := algebraMap (Poly σ) K
  let a (j : Fin k) (i : Fin n) : K := inc (MvPolynomial.X (j, i))
  let T (j : Fin k) := weighted (a j)
  let L : (Vertex n → K) →ₗ[K] (S → K) := LinearMap.pi fun s => LinearMap.proj s.val
  have dimlt : 2 ^ k * finrank K (S → K) < finrank K (Vertex n → K) := by
    have he : k + (n-k) = n := by omega
    have hp := Nat.mul_lt_mul_of_pos_left hS (show 0 < 2 ^ k by positivity)
    simpa [Module.finrank_pi, Vertex, Fintype.card_fun, ← pow_add, he] using hp
  have sq (j : Fin k) (f : Vertex n → K) : T j (T j f) = 0 :=
    congrArg (fun A : Module.End K (Vertex n → K) => A f) (weighted_sq (a j))
  have comm (j l : Fin k) (f : Vertex n → K) : T j (T l f) = T l (T j f) :=
    congrArg (fun A : Module.End K (Vertex n → K) => A f) (weighted_comm (a j) (a l)).eq
  obtain ⟨f, hne, hfS, hfT⟩ := jointKernel k T sq comm L dimlt
  have vanish (x : Vertex n) (hx : x ∈ S) : f x = 0 := congrFun hfS ⟨x, hx⟩
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have hvS : v ∉ S := fun h => hv (vanish v h)
  let C := Finset.univ.filter (fun x : Vertex n =>
    x ∉ S ∧ Relation.ReflTransGen (AdjOff S) v x)
  have memC (x : Vertex n) : x ∈ C ↔ x ∉ S ∧ Relation.ReflTransGen (AdjOff S) v x := by
    simp [C]
  have hvC := (memC v).mpr ⟨hvS, .refl⟩
  let g (x : C) := f x.val
  have gf (x : C) (i : Fin n) : extend C g (flip i x.val) = f (flip i x.val) := by
    by_cases h : flip i x.val ∈ S
    · have hn : flip i x.val ∉ C := fun hc => ((memC _).mp hc).1 h
      simp [extend, hn, vanish _ h]
    · obtain ⟨hx, path⟩ := (memC x.val).mp x.property
      have hc := (memC _).mpr ⟨h, path.tail ⟨hx, h, flip_adj i x.val⟩⟩
      simp [extend, hc, g]
  let M := stencil C (fun (j : Fin k) (i : Fin n) => (MvPolynomial.X (j,i) : Poly σ))
  have ker : (M.map inc).mulVec g = 0 := by
    funext p
    rcases p with ⟨j,x⟩
    rw [show M.map inc = stencil C a from stencil_map _ _ _, stencil_apply]
    simpa [T, weighted, diff, g, gf, LinearMap.sum_apply, Finset.sum_apply] using
      congrFun (hfT j) x.val
  have sing : ¬ Function.Injective (M.map inc).mulVec := by
    intro hi
    have hg := hi (ker.trans (Matrix.mulVec_zero _).symm)
    exact hv (congrFun hg ⟨v, hvC⟩)
  refine ⟨v, hvS, fun D hD => ?_⟩
  obtain ⟨w, hw⟩ := cube_from_singular C D hD M rfl sing
  exact ⟨w, fun y hy => ((memC _).mp (hw y hy)).1, fun y hy => ((memC _).mp (hw y hy)).2⟩

private theorem self_cube {n : ℕ} (D : Finset (Fin n)) (x : Vertex n) : x ∈ cube D x :=
  fun _ _ => rfl

private theorem edges_at {n : ℕ} {S : Finset (Vertex n)} {C C' : Set (Vertex n)}
    (hC : IsKCubeOff S 1 C) (hC' : IsKCubeOff S 1 C') {z : Vertex n}
    (hz : z ∈ C) (hz' : z ∈ C') : FacetAdj S 1 C C' := by
  have he (y : Vertex n) (h : y ∈ cube ∅ z) : y = z := funext fun i => h i (by simp)
  exact ⟨hC, hC', ∅, z, rfl, fun y hy => he y hy ▸ hz, fun y hy => he y hy ▸ hz'⟩

private theorem edge_of_adj {n : ℕ} {S : Finset (Vertex n)} {u v : Vertex n}
    (h : AdjOff S u v) : ∃ C, IsKCubeOff S 1 C ∧ u ∈ C ∧ v ∈ C := by
  obtain ⟨hu, hv, ha⟩ := h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ha
  have he (j : Fin n) : u j ≠ v j ↔ j = i := by
    simpa using Finset.ext_iff.mp hi j
  have same (j : Fin n) (hj : j ∉ ({i} : Finset (Fin n))) : v j = u j := by
    by_contra hn
    exact hj (by simpa using (he j).mp (Ne.symm hn))
  refine ⟨cube {i} u, ⟨⟨{i}, u, by simp, rfl⟩, ?_⟩, self_cube _ _, same⟩
  intro z hz
  by_cases hui : z i = u i
  · have ez : z = u := by
      funext j
      by_cases hj : j = i
      · simpa [hj] using hui
      · exact hz j (by simpa using hj)
    exact ez ▸ hu
  · have hvi : z i = v i := by
      have huv := (he i).mpr rfl
      cases h₁ : z i <;> cases h₂ : u i <;> cases h₃ : v i <;> simp_all
    have ez : z = v := by
      funext j
      by_cases hj : j = i
      · simpa [hj] using hvi
      · have hn : j ∉ ({i} : Finset (Fin n)) := by simpa using hj
        exact (hz j hn).trans (same j hn).symm
    exact ez ▸ hv

private theorem reverse_walk {n : ℕ} {S : Finset (Vertex n)} {u v : Vertex n}
    (h : Relation.ReflTransGen (AdjOff S) u v) : Relation.ReflTransGen (AdjOff S) v u := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    refine ih.head ⟨h.2.1, h.1, ?_⟩
    simpa [Adj, ne_comm] using h.2.2

private theorem walk_edges {n : ℕ} {S : Finset (Vertex n)} {u v : Vertex n}
    {C : Set (Vertex n)} (hC : IsKCubeOff S 1 C) (hu : u ∈ C)
    (h : Relation.ReflTransGen (AdjOff S) u v) :
    ∃ C', IsKCubeOff S 1 C' ∧ v ∈ C' ∧ Relation.ReflTransGen (FacetAdj S 1) C C' := by
  induction h with
  | refl => exact ⟨C, hC, hu, .refl⟩
  | tail _ step ih =>
    obtain ⟨B, hB, hw, hp⟩ := ih
    obtain ⟨B', hB', hw', hv'⟩ := edge_of_adj step
    exact ⟨B', hB', hv', hp.tail (edges_at hB hB' hw hw')⟩

theorem facet_one {n : ℕ} (hn : 1 < n) (S : Finset (Fin n → Bool))
    (hS : S.card < 2 ^ (n - 1)) :
    ∃ C, IsKCubeOff S 1 C ∧ ∀ D : Finset (Fin n), D.card = 1 → ∃ x,
      IsKCubeOff S 1 (cube D x) ∧ Relation.ReflTransGen (FacetAdj S 1) C (cube D x) := by
  obtain ⟨v, _, hv⟩ := vertex_directions n 1 hn S hS
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨x, hxs, hxv⟩ := hv {i} (by simp)
  have hC : IsKCubeOff S 1 (cube {i} x) := ⟨⟨{i}, x, by simp, rfl⟩, hxs⟩
  refine ⟨_, hC, fun D hD => ?_⟩
  obtain ⟨z, hzs, hzv⟩ := hv D hD
  have hZ : IsKCubeOff S 1 (cube D z) := ⟨⟨D, z, hD, rfl⟩, hzs⟩
  have path := (reverse_walk (hxv x (self_cube _ _))).trans (hzv z (self_cube _ _))
  obtain ⟨B, hB, hz, hp⟩ := walk_edges hC (self_cube _ _) path
  exact ⟨z, hZ, hp.tail (edges_at hB hZ hz (self_cube _ _))⟩

private theorem cube_same {n : ℕ} {A : Finset (Fin n)} {w z : Vertex n}
    (hz : z ∈ cube A w) : cube A z = cube A w := by
  ext u
  exact ⟨fun h i hi => (h i hi).trans (hz i hi),
    fun h i hi => (h i hi).trans (hz i hi).symm⟩

/-- If each parallel A-cube contains at most one deletion, every direction has an intact
representative through a point of any given intact A-cube. -/
theorem meeting_cube {n : ℕ} {S : Finset (Fin n → Bool)} {A D : Finset (Fin n)}
    (cards : A.card = D.card) {w : Fin n → Bool} (hw : ∀ v ∈ cube A w, v ∉ S)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, v ∈ cube A u → u = v) :
    ∃ z ∈ cube A w, ∀ v ∈ cube D z, v ∉ S := by
  classical
  let P := S.filter (fun u => u ∈ cube (A ∪ D) w)
  let restrictBits (E : Finset (Fin n)) (u : P) : E → Bool := fun i => u.val i.val
  have hP (u : P) : u.val ∈ S ∧ u.val ∈ cube (A ∪ D) w := Finset.mem_filter.mp u.property
  have inj : Function.Injective (restrictBits (D \ A)) := by
    intro u v he
    apply Subtype.ext
    apply hinj u.val (hP u).1 v.val (hP v).1
    intro t hA
    by_cases hD : t ∈ D
    · exact (congrFun he ⟨t, Finset.mem_sdiff.mpr ⟨hD, hA⟩⟩).symm
    · have ht : t ∉ A ∪ D := by simp [hA, hD]
      exact ((hP v).2 t ht).trans ((hP u).2 t ht).symm
  have miss : ¬ Function.Surjective (restrictBits (D \ A)) := by
    intro hs
    obtain ⟨u, hu⟩ := hs (fun i => w i.val)
    apply hw u.val _ (hP u).1
    intro t hA
    by_cases hD : t ∈ D
    · exact congrFun hu ⟨t, Finset.mem_sdiff.mpr ⟨hD, hA⟩⟩
    · exact (hP u).2 t (by simp [hA, hD])
  have size := Fintype.card_lt_of_injective_not_surjective _ inj miss
  have miss' : ¬ Function.Surjective (restrictBits (A \ D)) := by
    intro hs
    have le := Fintype.card_le_of_surjective _ hs
    have hc := Finset.card_sdiff_comm cards
    simp only [Fintype.card_fun, Fintype.card_coe] at size le
    rw [hc] at le
    exact (not_lt_of_ge le) size
  obtain ⟨b, hb⟩ : ∃ b, ∀ u, restrictBits (A \ D) u ≠ b := by
    simpa only [Function.Surjective, not_forall, not_exists] using miss'
  let z (t : Fin n) := if h : t ∈ A \ D then b ⟨t, h⟩ else w t
  have hz : z ∈ cube A w := fun t ht => by simp [z, ht]
  refine ⟨z, hz, fun v hv hs => ?_⟩
  have mem : v ∈ P := Finset.mem_filter.mpr ⟨hs, fun t ht =>
    (hv t (fun h => ht (Finset.mem_union_right _ h))).trans
      (hz t (fun h => ht (Finset.mem_union_left _ h)))⟩
  apply hb ⟨v, mem⟩
  funext t
  have ht := Finset.mem_sdiff.mp t.property
  exact (hv t.val ht.2).trans (by simp only [z, dif_pos t.property])

private theorem short_exchange {n k : ℕ} {S : Finset (Vertex n)} {A D : Finset (Fin n)}
    {z : Vertex n} (hA : A.card = k) (goodA : IsKCubeOff S k (cube A z))
    (goodD : IsKCubeOff S k (cube D z)) (near : (A \ D).card ≤ 1)
    (cards : A.card = D.card) :
    Relation.ReflTransGen (FacetAdj S k) (cube A z) (cube D z) := by
  classical
  by_cases h : A = D
  · subst D
    exact .refl
  have hp : (A \ D).Nonempty := by
    by_contra! he
    exact h (Finset.eq_of_subset_of_card_le (by simpa using he) cards.ge)
  have h1 : (A \ D).card = 1 := by have := hp.card_pos; omega
  have hi := Finset.card_sdiff_add_card_inter A D
  refine .single ⟨goodA, goodD, A ∩ D, z, by omega, ?_, ?_⟩
  · exact fun _ hy t ht => hy t (fun h => ht (Finset.mem_inter.mp h).1)
  · exact fun _ hy t ht => hy t (fun h => ht (Finset.mem_inter.mp h).2)

/-- The anchor connects to every direction obtained by replacing at most two free coordinates. -/
theorem two_exchanges {n k : ℕ} {S : Finset (Fin n → Bool)} {A D : Finset (Fin n)}
    (hA : A.card = k) (hD : D.card = k) {w : Fin n → Bool}
    (hw : ∀ v ∈ cube A w, v ∉ S)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, v ∈ cube A u → u = v)
    (near : (A \ D).card ≤ 2) :
    ∃ z, IsKCubeOff S k (cube D z) ∧
      Relation.ReflTransGen (FacetAdj S k) (cube A w) (cube D z) := by
  classical
  have cards := hA.trans hD.symm
  obtain ⟨z, hzA, hzD⟩ := meeting_cube cards hw hinj
  have eqA := cube_same hzA
  have goodA : IsKCubeOff S k (cube A z) := ⟨⟨A, z, hA, rfl⟩, eqA.symm ▸ hw⟩
  have goodD : IsKCubeOff S k (cube D z) := ⟨⟨D, z, hD, rfl⟩, hzD⟩
  refine ⟨z, goodD, eqA ▸ ?_⟩
  by_cases h1 : (A \ D).card ≤ 1
  · exact short_exchange hA goodA goodD h1 cards
  have h2 : (A \ D).card = 2 := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (D \ A).card by
    rw [Finset.card_sdiff_comm cards.symm, h2]; decide)
  obtain ⟨hjD, hjA⟩ := Finset.mem_sdiff.mp hj
  let q := flip j z
  -- A deletion in the neighboring A-cube must disagree with z on A \ D.
  obtain ⟨i, hi, avoid⟩ : ∃ i ∈ A \ D, ∀ v ∈ S, v ∈ cube A q → v i ≠ z i := by
    by_cases some : ∃ u ∈ S, u ∈ cube A q
    · obtain ⟨u, hu, huq⟩ := some
      have diffBit : ∃ i ∈ A \ D, u i ≠ z i := by
        by_contra! he
        apply hzD u _ hu
        intro t htD
        by_cases htA : t ∈ A
        · exact he t (Finset.mem_sdiff.mpr ⟨htA, htD⟩)
        · have htj : t ≠ j := fun e => htD (e ▸ hjD)
          simpa [q, flip, htj] using huq t htA
      obtain ⟨i, hi, hbit⟩ := diffBit
      refine ⟨i, hi, fun v hv hvq => ?_⟩
      have e := hinj u hu v hv (fun t ht => (hvq t ht).trans (huq t ht).symm)
      simpa [← e] using hbit
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (A \ D).card by omega)
      exact ⟨i, hi, fun v hv hvq => (some ⟨v, hv, hvq⟩).elim⟩
  obtain ⟨hiA, hiD⟩ := Finset.mem_sdiff.mp hi
  let B := insert j (A.erase i)
  have hjB : j ∉ A.erase i := fun h => hjA (Finset.mem_of_mem_erase h)
  have hB : B.card = k := by
    simp [B, hjB, Finset.card_erase_of_mem hiA, hA]
    have := Finset.card_pos.mpr ⟨i, hiA⟩
    omega
  have hAB : A \ B ⊆ {i} := by
    intro t ht
    simp [B] at ht ⊢
    by_contra hn
    exact ht.2.2 hn ht.1
  have hBD : B \ D = (A \ D).erase i := by ext t; simp [B]; grind
  have goodB : IsKCubeOff S k (cube B z) := by
    refine ⟨⟨B, z, hB, rfl⟩, fun v hv hs => ?_⟩
    have same (t : Fin n) (ht : t ∉ A) (htj : t ≠ j) : v t = z t :=
      hv t (by simp [B, ht, htj])
    by_cases bit : v j = z j
    · apply goodA.2 v _ hs
      intro t ht
      by_cases htj : t = j
      · simpa [htj] using bit
      · exact same t ht htj
    · have hvq : v ∈ cube A q := by
        intro t ht
        by_cases htj : t = j
        · subst t
          cases h₁ : v j <;> cases h₂ : z j <;> simp_all [q, flip]
        · simpa [q, flip, htj] using same t ht htj
      apply avoid v hs hvq
      exact hv i (by have ij : i ≠ j := fun e => hiD (e ▸ hjD); simp [B, ij])
  apply (short_exchange hA goodA goodB (by simpa using Finset.card_le_card hAB)
    (hA.trans hB.symm)).trans
  apply short_exchange hB goodB goodD _ (hB.trans hD.symm)
  simp [hBD, Finset.card_erase_of_mem hi, h2]

/-- At the maximal deletion budget, a direction with injective projection has a unique
surviving cube. It remains to reach directions exchanging at least three free axes. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k < n → ∀ S : Finset (Fin n → Bool),
    S.card + 1 = 2 ^ (n - k) → ∀ A : Finset (Fin n), A.card = k →
    (∀ u ∈ S, ∀ v ∈ S, v ∈ cube A u → u = v) →
    ∀ w, (∀ y ∈ cube A w, y ∉ S) → ∀ D : Finset (Fin n), D.card = k →
    3 ≤ (A \ D).card → ∃ x, IsKCubeOff S k (cube D x) ∧
      Relation.ReflTransGen (FacetAdj S k) (cube A w) (cube D x)

/-- The other maximal deletion sets have a pair of deleted vertices in a common parallel
cube for every direction. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k < n → ∀ S : Finset (Fin n → Bool),
    S.card + 1 = 2 ^ (n - k) →
    (∀ A : Finset (Fin n), A.card = k → ∃ u ∈ S, ∃ v ∈ S, v ∈ cube A u ∧ u ≠ v) →
    ∃ C, IsKCubeOff S k C ∧ ∀ D : Finset (Fin n), D.card = k → ∃ x,
      IsKCubeOff S k (cube D x) ∧ Relation.ReflTransGen (FacetAdj S k) C (cube D x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_285963.main := by
  classical
  intro h₁ h₂
  refine ⟨vertex_directions, ?_⟩
  intro n k hk hkn S hS
  by_cases e : k = 1
  · subst k
    exact facet_one hkn S hS
  have hk2 : 2 ≤ k := by omega
  let m := 2 ^ (n - k)
  have hm : m ≤ Fintype.card (Fin n → Bool) := by
    simpa [m, Fintype.card_fun] using
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n k))
  obtain ⟨T, hST, ht⟩ := Finset.exists_superset_card_eq (s := S) (n := m - 1)
    (by change S.card < m at hS; omega) (by omega)
  have full : T.card + 1 = 2 ^ (n - k) := by change T.card + 1 = m; change S.card < m at hS; omega
  have lt : T.card < 2 ^ (n-k) := by omega
  have big : ∃ C, IsKCubeOff T k C ∧ ∀ D : Finset (Fin n), D.card = k → ∃ x,
      IsKCubeOff T k (cube D x) ∧ Relation.ReflTransGen (FacetAdj T k) C (cube D x) := by
    by_cases ha : ∃ A : Finset (Fin n), A.card = k ∧
        ∀ u ∈ T, ∀ v ∈ T, v ∈ cube A u → u = v
    · obtain ⟨A, hA, inj⟩ := ha
      obtain ⟨_, _, hv⟩ := vertex_directions n k hkn T lt
      obtain ⟨w, hw, _⟩ := hv A hA
      refine ⟨cube A w, ⟨⟨A, w, hA, rfl⟩, hw⟩, fun D hD => ?_⟩
      by_cases near : (A \ D).card ≤ 2
      · exact two_exchanges hA hD hw inj near
      · exact h₁ n k hk2 hkn T full A hA inj w hw D hD (by omega)
    · apply h₂ n k hk2 hkn T full
      intro A hA
      by_contra! hn
      exact ha ⟨A, hA, hn⟩
  have weaken {C : Set (Vertex n)} (hc : IsKCubeOff T k C) : IsKCubeOff S k C :=
    ⟨hc.1, fun y hy hs => hc.2 y hy (hST hs)⟩
  obtain ⟨C, hc, cover⟩ := big
  refine ⟨C, weaken hc, fun D hD => ?_⟩
  obtain ⟨x, hx, path⟩ := cover D hD
  exact ⟨x, weaken hx, Relation.ReflTransGen.mono (fun _ _ h => ⟨weaken h.1, weaken h.2.1, h.2.2⟩)
    _ _ path⟩

end OMA.R_mo_285963_R1
