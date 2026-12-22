import OMAStatements.S_mo_510858

/-! Credit: @bigdegenenergy.

An adjacency-preserving integer labeling for a positive power of the path
is already a quasi-isometry: unit steps give one bound and summing the
integer displacements along a shortest walk gives the other. We split off
this case before asking for the random-walk implication on other graphs.
-/

namespace OMA.R_mo_510858_R1

open Filter SimpleGraph
open OMA.S_mo_510858 (walkLaw expectedIntersections latticeDistance QuasiIsometricToLattice)

universe u w

/-- A positive power of the doubly infinite path needs no intersection bound. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (m : ℕ) (e : V ≃ ℤ),
    G.Connected → 0 < m →
    (∀ x y : V, G.Adj x y ↔
      0 < (e x - e y).natAbs ∧ (e x - e y).natAbs ≤ m) →
    QuasiIsometricToLattice G 1

/-- The random-walk implication for graphs not admitting such a labeling. -/
def H2 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) (v : V) (neighbors : ∀ x : V, (G.neighborFinset x).Nonempty),
    G.Connected → 0 < d → G.IsRegularOfDegree d →
    (∀ x y : V, ∃ e : G ≃g G, e x = y) →
    (¬ ∃ (m : ℕ) (e : V ≃ ℤ), 0 < m ∧
      ∀ x y : V, G.Adj x y ↔
        0 < (e x - e y).natAbs ∧ (e x - e y).natAbs ≤ m) →
    (∃ (c α : ℝ), 0 < c ∧ 0 < α ∧
      ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ expectedIntersections G neighbors v n) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ QuasiIsometricToLattice G k

/-- The special case is unconditional. -/
theorem positivePowerCase : H1 := by
  intro V G m e hc hm he
  have hwalk {x y : V} (p : G.Walk x y) :
      (e x - e y).natAbs ≤ m * p.length := by
    induction p with
    | nil => simp
    | @cons x y z h p ih =>
      have hsum : e x - e z = (e x - e y) + (e y - e z) := by ring
      calc
        (e x - e z).natAbs ≤ (e x - e y).natAbs + (e y - e z).natAbs := by
          rw [hsum]
          exact Int.natAbs_add_le _ _
        _ ≤ m + m * p.length := Nat.add_le_add ((he x y).mp h).2 ih
        _ = m * (Walk.cons h p).length := by
          simp [Nat.mul_add, Nat.add_comm]
  have hgap (x y : V) : (e x - e y).natAbs ≤ m * G.dist x y := by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
    simpa only [hp] using hwalk p
  have hunit (a : ℤ) : G.Adj (e.symm a) (e.symm (a + 1)) := by
    apply (he _ _).mpr
    have hsub : a - (a + 1) = -1 := by ring
    simpa [hsub] using (show 0 < (1 : ℕ) ∧ 1 ≤ m from ⟨by decide, hm⟩)
  have hsteps (a : ℤ) (n : ℕ) : G.dist (e.symm a) (e.symm (a + n)) ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← add_assoc]
      calc
        _ ≤ G.dist (e.symm a) (e.symm (a + n)) +
            G.dist (e.symm (a + n)) (e.symm (a + n + 1)) := hc.dist_triangle
        _ ≤ n + 1 := Nat.add_le_add ih (dist_eq_one_iff_adj.mpr (hunit (a + n))).le
  have hordered (x y : V) (hxy : e x ≤ e y) :
      G.dist x y ≤ (e y - e x).natAbs := by
    have h : e x + ((e y - e x).natAbs : ℤ) = e y := by omega
    simpa only [h, e.symm_apply_apply] using hsteps (e x) (e y - e x).natAbs
  have hdist (x y : V) : G.dist x y ≤ (e x - e y).natAbs := by
    rcases le_total (e x) (e y) with h | h
    · convert hordered x y h using 1
      rw [show e x - e y = -(e y - e x) by ring, Int.natAbs_neg]
    · rw [SimpleGraph.dist_comm]
      exact hordered y x h
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine ⟨fun x _ => e x, (m : ℝ), 0, hmR, le_rfl, ?_, ?_⟩
  · intro x y
    simp only [latticeDistance, Fin.sum_univ_one, sub_zero, add_zero]
    have hd : (G.dist x y : ℝ) ≤ ((e x - e y).natAbs : ℝ) := by
      exact_mod_cast hdist x y
    have hg : ((e x - e y).natAbs : ℝ) ≤ (m : ℝ) * (G.dist x y : ℝ) := by
      exact_mod_cast hgap x y
    refine ⟨?_, hg⟩
    apply (div_le_iff₀ (show (0 : ℝ) < (m : ℝ) by linarith)).mpr
    calc
      (G.dist x y : ℝ) ≤ ((e x - e y).natAbs : ℝ) := hd
      _ ≤ ((e x - e y).natAbs : ℝ) * (m : ℝ) := le_mul_of_one_le_right (by positivity) hmR
  · intro z
    refine ⟨e.symm (z 0), ?_⟩
    simp [latticeDistance]

/-- Connected locally finite graphs have countably many vertices. -/
private theorem countableVertices {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) (hc : G.Connected) : Countable V := by
  classical
  let ball : ℕ → Finset V := Nat.rec {v} (fun _ s => s.biUnion (fun x => G.neighborFinset x))
  have hw {x y : V} (p : G.Walk x y) (hy : y = v) : x ∈ ball p.length := by
    induction p with
    | nil => simpa [ball] using hy
    | @cons x y z h p ih =>
      change x ∈ ball (p.length + 1)
      exact Finset.mem_biUnion.mpr ⟨y, ih hy, (G.mem_neighborFinset _ _).mpr h.symm⟩
  have hcover : (⋃ n : ℕ, {x : V | x ∈ ball n}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨p⟩ := hc x v
    exact Set.mem_iUnion.mpr ⟨p.length, hw p rfl⟩
  have hs : (Set.univ : Set V).Countable := by
    rw [← hcover]
    exact Set.countable_iUnion fun n => (ball n).finite_toSet.countable
  exact Set.countable_univ_iff.mp hs

private theorem degree_transport {V : Type u} {W : Type w} {G : SimpleGraph V}
    {J : SimpleGraph W} [G.LocallyFinite] [J.LocallyFinite] (e : G ≃g J) (x : V) :
    J.degree (e x) = G.degree x := by
  unfold SimpleGraph.degree SimpleGraph.neighborFinset
  simpa only [Set.toFinset_card] using (Fintype.card_congr (e.mapNeighborSet x)).symm

/-- The expected intersection count does not depend on vertex labels. -/
private theorem intersection_transport {V : Type u} {W : Type w} {G : SimpleGraph V}
    {J : SimpleGraph W} [G.LocallyFinite] [J.LocallyFinite] (e : G ≃g J)
    (g : ∀ x, (G.neighborFinset x).Nonempty) (j : ∀ y, (J.neighborFinset y).Nonempty)
    (v : V) (n : ℕ) : expectedIntersections J j (e v) n = expectedIntersections G g v n := by
  classical
  have hk (x y : V) :
      PMF.uniformOfFinset (J.neighborFinset (e x)) (j (e x)) (e y) =
        PMF.uniformOfFinset (G.neighborFinset x) (g x) y := by
    simp only [PMF.uniformOfFinset_apply, mem_neighborFinset, e.map_rel_iff,
      card_neighborFinset_eq_degree, degree_transport e]
  have hw (i : ℕ) (x : V) : walkLaw J j (e v) i (e x) = walkLaw G g v i x := by
    induction i generalizing x with
    | zero =>
      have hh : e x = e v ↔ x = v := e.toEquiv.injective.eq_iff
      simp only [walkLaw, PMF.pure_apply, hh]
    | succ i ih =>
      simp only [walkLaw, PMF.bind_apply]
      rw [← e.toEquiv.tsum_eq (fun y => walkLaw J j (e v) i y *
        PMF.uniformOfFinset (J.neighborFinset y) (j y) (e x))]
      exact tsum_congr fun y => by rw [show e.toEquiv y = e y from rfl, ih y, hk]
  unfold expectedIntersections
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  calc
    _ = ∑' x : V, walkLaw J j (e v) i (e x) * walkLaw J j (e v) l (e x) :=
      (e.toEquiv.tsum_eq _).symm
    _ = _ := tsum_congr fun x => by rw [hw, hw]

private theorem hom_dist_le {V : Type u} {W : Type w} {G : SimpleGraph V}
    {J : SimpleGraph W} (f : G →g J) (hc : G.Connected) (x y : V) :
    J.dist (f x) (f y) ≤ G.dist x y := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  simpa only [Walk.length_map, hp] using J.dist_le (p.map f)

private theorem lattice_transport {V : Type u} {W : Type w} {G : SimpleGraph V}
    {J : SimpleGraph W} (e : G ≃g J) (hc : G.Connected) (k : ℕ) :
    QuasiIsometricToLattice J k → QuasiIsometricToLattice G k := by
  have he (x y : V) : J.dist (e x) (e y) = G.dist x y := by
    apply le_antisymm (hom_dist_le e.toHom hc x y)
    simpa using hom_dist_le e.symm.toHom (e.connected_iff.mp hc) (e x) (e y)
  rintro ⟨f, A, B, hA, hB, hf, hs⟩
  refine ⟨fun x => f (e x), A, B, hA, hB, fun x y => ?_, fun z => ?_⟩
  · simpa only [he] using hf (e x) (e y)
  · obtain ⟨y, hy⟩ := hs z
    exact ⟨e.symm y, by simpa using hy⟩

/-- Split by the adjacency labeling after transporting to a small vertex type. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_510858.main := by
  intro h1 h2 V _ G _ d v neighbors hc hd hr ht hi
  classical
  letI : Countable V := countableVertices G v hc
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat V
  let W : Type := Set.range f
  let e : V ≃ W := Equiv.ofInjective f hf
  let J : SimpleGraph W := G.map e
  let E : G ≃g J := Iso.map e G
  letI : Infinite W := Infinite.of_injective e e.injective
  letI : J.LocallyFinite := fun y =>
    Fintype.ofEquiv (G.neighborSet (E.symm y))
      ((E.symm.mapNeighborSet y).symm)
  have hJc := E.connected_iff.mp hc
  have hJd : J.IsRegularOfDegree d := by
    intro y
    obtain ⟨x, rfl⟩ := E.toEquiv.surjective y
    exact (degree_transport E x).trans (hr x)
  have hJt (x y : W) : ∃ a : J ≃g J, a x = y := by
    obtain ⟨a, ha⟩ := ht (E.symm x) (E.symm y)
    exact ⟨(E.symm.trans a).trans E, by simp [ha]⟩
  have hJn (x : W) : (J.neighborFinset x).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_neighborFinset_eq_degree, hJd x]
    exact hd
  have hJi : ∃ (c α : ℝ), 0 < c ∧ 0 < α ∧
      ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ expectedIntersections J hJn (E v) n := by
    simpa only [intersection_transport E neighbors hJn v] using hi
  suffices h : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ QuasiIsometricToLattice J k by
    obtain ⟨k, hlow, hhigh, hk⟩ := h
    exact ⟨k, hlow, hhigh, lattice_transport E hc k hk⟩
  classical
  by_cases h : ∃ (m : ℕ) (a : W ≃ ℤ), 0 < m ∧
      ∀ x y : W, J.Adj x y ↔
        0 < (a x - a y).natAbs ∧ (a x - a y).natAbs ≤ m
  · obtain ⟨m, a, hm, ha⟩ := h
    exact ⟨1, le_rfl, by decide, h1 W J m a hJc hm ha⟩
  · exact h2 W J d (E v) hJn hJc hd hJd hJt h hJi

end OMA.R_mo_510858_R1
