import OMAStatements.S_wp_abundance_conjecture

/-!
# Divisorial avoidance at individual closed points

A rational function avoiding one closed point may require a power depending
on the point. The unit locus is open, so finitely many such powers suffice.
Taking their product and raising each section separately works even when
none of the original degrees divides another.
-/

namespace OMA.R_wp_abundance_conjecture_R2

open AlgebraicGeometry CategoryTheory Order TopologicalSpace OMA.S_wp_abundance_conjecture
open scoped AlgebraicGeometry BigOperators

private def generated {X : Scheme} [IsIntegral X] (L : CartierData X) (n : ℕ) (x : X) :
    Prop :=
  ∃ (s : X.functionField) (a : ∀ i, Γ(X, L.U i)),
    (∀ i, letI := L.nonempty i
          X.germToFunctionField (L.U i) (a i) = s * (L.equation i).val ^ n) ∧
    ∃ (i : Fin L.size) (hi : x ∈ L.U i), IsUnit (X.presheaf.germ (L.U i) x hi (a i))

private lemma open_generated {X : Scheme} [IsIntegral X] (L : CartierData X) (n : ℕ) :
    IsOpen {x | generated L n x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨s, a, ha, i, hi, hu⟩
  refine ⟨↑(X.basicOpen (a i)), ?_, (X.basicOpen (a i)).isOpen,
    (X.mem_basicOpen (a i) x hi).mpr hu⟩
  intro y hy
  have hyi : y ∈ L.U i := X.basicOpen_le (a i) hy
  exact ⟨s, a, ha, i, hyi, (X.mem_basicOpen (a i) y hyi).mp hy⟩

private lemma raise_degree {X : Scheme} [IsIntegral X] (L : CartierData X) (x : X)
    {n m : ℕ} (h : generated L n x) (hd : n ∣ m) : generated L m x := by
  obtain ⟨s, a, ha, i, hi, hu⟩ := h
  obtain ⟨k, rfl⟩ := hd
  refine ⟨s ^ k, fun j => a j ^ k, ?_, i, hi, ?_⟩
  · intro j
    rw [map_pow, ha j, mul_pow, pow_mul]
  · rw [map_pow]
    exact hu.pow k

private lemma closed_specialization {X : Type*} [TopologicalSpace X] [T0Space X]
    [NoetherianSpace X] (x : X) : ∃ y : X, x ⤳ y ∧ IsClosed ({y} : Set X) := by
  let S : Set (Closeds X) := {C | ∃ y, x ⤳ y ∧ C = Closeds.closure {y}}
  obtain ⟨C, ⟨y, hxy, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min S ⟨_, x, specializes_refl x, rfl⟩
  refine ⟨y, hxy, ?_⟩
  suffices closure ({y} : Set X) = {y} from this ▸ isClosed_closure
  apply Set.Subset.antisymm _ subset_closure
  intro z hz
  have hyz : y ⤳ z := specializes_iff_mem_closure.mpr hz
  have hle : Closeds.closure {z} ≤ Closeds.closure {y} :=
    specializes_iff_closure_subset.mp hyz
  have hge := le_of_eq (hle.eq_of_not_lt
    (hmin (Closeds.closure {z}) ⟨z, hxy.trans hyz, rfl⟩)).symm
  have hzy : z ⤳ y := specializes_iff_closure_subset.mpr hge
  exact (hzy.antisymm hyz).eq

private lemma common_power {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] (L : CartierData X)
    (h : ∀ x : X, IsClosed ({x} : Set X) → ∃ n : ℕ, 0 < n ∧ generated L n x) :
    IsSemiample L := by
  let _ : AlgebraicGeometry.IsNoetherian X :=
    (AlgebraicGeometry.isNoetherian_iff X).mpr ⟨inferInstance, inferInstance⟩
  let U : ℕ+ → Set X := fun n => {x | generated L n.val x}
  have ho : ∀ n, IsOpen (U n) := fun n => open_generated L n.val
  have hc : Set.univ ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨y, hxy, hy⟩ := closed_specialization x
    obtain ⟨n, hn, hny⟩ := h y hy
    exact Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hxy.mem_open (ho ⟨n, hn⟩) hny⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨∏ n ∈ t, n.val, Finset.prod_pos (fun i _ => i.property), fun x => ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hn
  exact raise_degree L x hx (Finset.dvd_prod_of_mem (fun j : ℕ+ => j.val) hi)

private lemma compact_projective {K : Type} [Field K] {X : Scheme} {f : X ⟶ FieldSpec K}
    (h : IsProjectiveOver f) : CompactSpace X := by
  obtain ⟨N, i, hi, _⟩ := h
  let G := projectiveGrading K N
  let _ : GradedAlgebra G := MvPolynomial.gradedAlgebra
  let _ : IsScalarTower K ↥(G 0) (MvPolynomial (Fin (N + 1)) K) :=
    ⟨fun a b c => smul_mul_assoc a b.val c⟩
  let _ : Algebra.FiniteType ↥(G 0) (MvPolynomial (Fin (N + 1)) K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  have hp : CompactSpace (Proj G) := by
    have ht := QuasiCompact.isCompact_preimage (f := Proj.toSpecZero G)
      Set.univ isOpen_univ isCompact_univ
    exact isCompact_univ_iff.mp (by simpa only [Set.preimage_univ] using ht)
  exact i.isClosedEmbedding.compactSpace

private lemma order_power {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (y : X) (s : X.functionField) (hs : s ≠ 0) (n : ℕ) :
    Scheme.ord (s ^ n) y = (n : ℤ) * Scheme.ord s y := by
  induction n with
  | zero =>
    have e := Scheme.ord_mul (X := X) (x := y) (f := 1) (g := 1) one_ne_zero one_ne_zero
    simpa using e.symm
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ hs) hs, ih, Nat.cast_succ, add_mul, one_mul]

/-- On a normal scheme, orders along prime divisors detect regularity.
Those through a point also detect whether a regular germ is a unit. -/
def H1 : Prop :=
  ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X],
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    ∀ (U : X.Opens) [Nonempty U] (r : X.functionField), r ≠ 0 →
      (∀ y ∈ U, coheight y = 1 → 0 ≤ Scheme.ord r y) →
      ∃ a : Γ(X, U), X.germToFunctionField U a = r ∧
        ∀ x : X, ∀ hx : x ∈ U,
          (∀ y ∈ U, coheight y = 1 → y ⤳ x → Scheme.ord r y = 0) →
          IsUnit (X.presheaf.germ U x hx a)

/-- For each closed point, move a positive multiple to an effective divisor
whose support misses that point. The degree can depend on the point. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ FieldSpec K),
    IsProjectiveOver f →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    ∀ (d : ℕ), topologicalKrullDim X = (d : WithBot ℕ∞) →
    ∀ v : Fin d → X.functionField, rationalForm f v ≠ 0 →
    ∀ (m : ℕ), 0 < m → ∀ L : CartierData X,
      IsCanonicalMultiple f (rationalForm f v) m L → IsKlt f v m L →
      IsNef f L → ∀ x : X, IsClosed ({x} : Set X) →
        ∃ (n : ℕ) (s : X.functionField), 0 < n ∧ s ≠ 0 ∧
          ∀ y : X, coheight y = 1 → ∀ i, y ∈ L.U i →
            let k := Scheme.ord s y + (n : ℤ) * Scheme.ord (L.equation i).val y
            0 ≤ k ∧ (y ⤳ x → k = 0)

theorem main : H1 → H2 → type_of% @OMA.S_wp_abundance_conjecture.main := by
  intro h1 h2 K _ _ _ X _ _ f hp hn d hd v hv m hm L hc hk hnef
  let _ := compact_projective hp
  apply common_power L
  intro x hx
  obtain ⟨n, s, hpos, hs, h⟩ := h2 K X f hp hn d hd v hv m hm L hc hk hnef x hx
  let r := fun i => s * (L.equation i).val ^ n
  have ord (i : Fin L.size) (y : X) : Scheme.ord (r i) y =
      Scheme.ord s y + (n : ℤ) * Scheme.ord (L.equation i).val y := by
    dsimp only [r]
    rw [Scheme.ord_mul hs (pow_ne_zero _ (L.equation i).ne_zero),
      order_power y _ (L.equation i).ne_zero]
  have localSection (i : Fin L.size) :=
    @h1 X _ _ hn (L.U i) (L.nonempty i) (r i)
      (mul_ne_zero hs (pow_ne_zero _ (L.equation i).ne_zero))
      (fun y hy hy' => by rw [ord]; exact (h y hy' i hy).1)
  choose a ha hu using localSection
  have hxt : x ∈ (⨆ i, L.U i) := by rw [L.covers]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxt
  refine ⟨n, hpos, s, a, ha, i, hi, hu i x hi ?_⟩
  intro y hy hy' hxy
  rw [ord]
  exact (h y hy' i hy).2 hxy

end OMA.R_wp_abundance_conjecture_R2
