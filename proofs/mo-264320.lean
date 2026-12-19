import OMAStatements.S_mo_264320

/-! Count invariant chord diagrams by taking unions of orbits and recording the degree
at every vertex in a multivariate monomial. -/

open OMA.S_mo_264320
open scoped Pointwise

namespace ChordCount

variable {n : ℕ}

private theorem mem_edgeOrbit {g : G n} {e f : Chord n} :
    e ∈ edgeOrbit g f ↔ edgeOrbit g e = edgeOrbit g f := by
  constructor
  · intro h
    have h' : e ∈ MulAction.orbit (Subgroup.zpowers g) f := by simpa [edgeOrbit] using h
    ext x
    simp only [edgeOrbit, Set.Finite.mem_toFinset, MulAction.orbit_eq_iff.mpr h']
  · intro h
    rw [← h]
    simp [edgeOrbit]

private theorem orbit_smul (g : G n) (a : Subgroup.zpowers g) (e : Chord n) :
    edgeOrbit g (a • e) = edgeOrbit g e := by
  apply mem_edgeOrbit.mp
  simpa only [edgeOrbit, Set.Finite.mem_toFinset] using MulAction.mem_orbit e a

private theorem mem_union {g : G n} {T : Finset (Finset (Chord n))}
    (hT : T ⊆ edgeOrbits g) (e : Chord n) :
    e ∈ T.biUnion id ↔ edgeOrbit g e ∈ T := by
  classical
  constructor
  · intro h
    obtain ⟨O, hO, he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (hT hO)
    rwa [mem_edgeOrbit.mp he]
  · intro h
    exact Finset.mem_biUnion.mpr ⟨_, h, mem_edgeOrbit.mpr rfl⟩

private theorem union_fixed {g : G n} {T : Finset (Finset (Chord n))}
    (hT : T ⊆ edgeOrbits g) : g • T.biUnion id = T.biUnion id := by
  classical
  let a : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
  ext e
  constructor
  · intro h
    obtain ⟨f, hf, rfl⟩ := Finset.mem_smul_finset.mp h
    apply (mem_union hT _).mpr
    change edgeOrbit g (a • f) ∈ T
    rw [orbit_smul]
    exact (mem_union hT _).mp hf
  · intro h
    refine Finset.mem_smul_finset.mpr ⟨g⁻¹ • e, ?_, smul_inv_smul _ _⟩
    apply (mem_union hT _).mpr
    change edgeOrbit g (a⁻¹ • e) ∈ T
    rw [orbit_smul]
    exact (mem_union hT _).mp h

private theorem image_subset (g : G n) (D : Finset (Chord n)) :
    D.image (edgeOrbit g) ⊆ edgeOrbits g := by
  classical
  exact Finset.image_subset_image (Finset.subset_univ D)

private theorem image_union {g : G n} {T : Finset (Finset (Chord n))}
    (hT : T ⊆ edgeOrbits g) : (T.biUnion id).image (edgeOrbit g) = T := by
  classical
  ext O
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact (mem_union hT e).mp he
  · intro h
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (hT h)
    exact Finset.mem_image.mpr ⟨e, (mem_union hT e).mpr h, rfl⟩

private theorem union_image {g : G n} {D : Finset (Chord n)} (hD : g • D = D) :
    (D.image (edgeOrbit g)).biUnion id = D := by
  classical
  have hstab : Subgroup.zpowers g ≤ MulAction.stabilizer (G n) D :=
    Subgroup.zpowers_le.mpr hD
  ext e
  rw [mem_union (image_subset g D)]
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ := Finset.mem_image.mp h
    have hmem : e ∈ edgeOrbit g f := mem_edgeOrbit.mpr he.symm
    have h' : e ∈ MulAction.orbit (Subgroup.zpowers g) f := by simpa [edgeOrbit] using hmem
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp h'
    have hfix : (a : G n) • D = D := hstab a.property
    exact hfix ▸ Finset.smul_mem_smul_finset (a := (a : G n)) hf
  · exact Finset.mem_image_of_mem _

private theorem union_degree {g : G n} {T : Finset (Finset (Chord n))}
    (hT : T ⊆ edgeOrbits g) :
    ∑ e ∈ T.biUnion id, ends e = ∑ O ∈ T, ∑ e ∈ O, ends e := by
  classical
  apply Finset.sum_biUnion
  intro O hO P hP hne
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hT hO)
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hT hP)
  exact hne ((mem_edgeOrbit.mp he).symm.trans (mem_edgeOrbit.mp hf))

private theorem degree_at (D : Finset (Chord n)) (v : V n) :
    (∑ e ∈ D, ends e) v = (D.filter fun e => v ∈ e.val).card := by
  classical
  simp [ends, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

private theorem degree_diagram (D : Finset (Chord n)) :
    (∑ e ∈ D, ends e) = allOnce n ↔ D ∈ diagrams n := by
  classical
  have hone (v : V n) : allOnce n v = 1 := by
    simp [allOnce, Finsupp.finsetSum_apply, Finsupp.single_apply]
  change _ ↔ ∀ v : V n, ∃! e : Chord n, e ∈ D ∧ v ∈ e.val
  rw [Finsupp.ext_iff]
  simp only [degree_at, hone, Finset.card_eq_one_iff_existsUnique, Finset.mem_filter]

open Classical in
private noncomputable def choices (g : G n) : Finset (Finset (Finset (Chord n))) :=
  (edgeOrbits g).powerset.filter fun T => (∑ O ∈ T, ∑ e ∈ O, ends e) = allOnce n

private theorem mem_choices {g : G n} {T : Finset (Finset (Chord n))} :
    T ∈ choices g ↔ T ⊆ edgeOrbits g ∧ T.biUnion id ∈ diagrams n := by
  classical
  simp only [choices, Finset.mem_filter, Finset.mem_powerset]
  exact and_congr_right fun hT => (union_degree hT ▸ degree_diagram (T.biUnion id))

private noncomputable def choicesEquiv (g : G n) :
    ↥(choices g) ≃ MulAction.fixedBy (Diagram n) g where
  toFun T := ⟨⟨T.val.biUnion id, (mem_choices.mp T.property).2⟩,
    Subtype.ext (union_fixed (mem_choices.mp T.property).1)⟩
  invFun D := ⟨D.val.val.image (edgeOrbit g), mem_choices.mpr ⟨image_subset g D.val.val, by
    rw [union_image (show g • D.val.val = D.val.val from congrArg Subtype.val D.property)]
    exact D.val.property⟩⟩
  left_inv T := Subtype.ext (image_union (mem_choices.mp T.property).1)
  right_inv D := Subtype.ext (Subtype.ext (union_image (congrArg Subtype.val D.property)))

private theorem coefficient_card (g : G n) : fixedCoefficient g = (choices g).card := by
  classical
  unfold fixedCoefficient choices
  rw [Finset.prod_one_add, MvPolynomial.coeff_sum]
  simp only [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  simp [eq_comm]

end ChordCount

theorem OMA.solution : type_of% @OMA.S_mo_264320.main := by
  classical
  intro n
  let (g : G n) : Fintype (MulAction.fixedBy (Diagram n) g) := Fintype.ofFinite _
  let : Fintype (Quotient (MulAction.orbitRel (G n) (Diagram n))) := Fintype.ofFinite _
  have hfix (g : G n) : fixedCoefficient g = Fintype.card (MulAction.fixedBy (Diagram n) g) := by
    rw [ChordCount.coefficient_card, ← Fintype.card_coe]
    exact Fintype.card_congr (ChordCount.choicesEquiv g)
  simp_rw [hfix]
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, DihedralGroup.card,
    Nat.mul_div_cancel _ (by positivity : 0 < 2 * size n), Nat.card_eq_fintype_card]
