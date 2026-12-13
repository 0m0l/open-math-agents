import OMAStatements.S_mo_264320
import Mathlib

/-!
# Proof for MathOverflow 264320: Counting forbidden chord diagrams via Burnside's lemma

We prove `OMA.S_mo_264320.main`: for every `n : ℕ`, the number of `DihedralGroup (size n)`-orbits
of `Diagram n` equals `(∑ g : G n, fixedCoefficient g) / (2 * size n)`.

For each symmetry `g : G n`:
1. The `Subgroup.zpowers g`-orbits `edgeOrbits g` partition `Chord n`, so subsets `S ⊆ edgeOrbits g`
   biject with `g`-fixed subsets `D : Finset (Chord n)` via `S ↦ S.biUnion id`.
2. Expanding `∏ O ∈ edgeOrbits g, (1 + MvPolynomial.monomial (∑ e ∈ O, ends e) 1)` shows
   `fixedCoefficient g` counts subsets `S ⊆ edgeOrbits g` whose union `D` satisfies
   `∑ e ∈ D, ends e = allOnce n`, which holds iff every vertex lies on a unique chord in `D`,
   i.e., `D ∈ diagrams n`.
3. Summing over `g : G n` and dividing by `Nat.card (G n) = 2 * size n` via Burnside's lemma yields
   the orbit count.
-/

namespace OMA.P_mo_264320

open OMA.S_mo_264320
open scoped Classical Pointwise

private lemma mem_edgeOrbit_iff {n : ℕ} (g : G n) (e f : Chord n) :
    f ∈ edgeOrbit g e ↔ f ∈ MulAction.orbit (Subgroup.zpowers g) e := by
  rw [edgeOrbit, Set.Finite.mem_toFinset]

private lemma mem_edgeOrbit_self {n : ℕ} (g : G n) (e : Chord n) :
    e ∈ edgeOrbit g e :=
  (mem_edgeOrbit_iff g e e).mpr (MulAction.mem_orbit_self e)

private lemma edgeOrbit_eq_of_mem {n : ℕ} (g : G n) {e f : Chord n}
    (hf : f ∈ edgeOrbit g e) : edgeOrbit g f = edgeOrbit g e := by
  ext x
  rw [mem_edgeOrbit_iff, mem_edgeOrbit_iff]
  rw [MulAction.orbit_eq_iff.mpr ((mem_edgeOrbit_iff g e f).mp hf)]

private lemma edgeOrbits_pairwiseDisjoint {n : ℕ} (g : G n) :
    (edgeOrbits g : Set (Finset (Chord n))).PairwiseDisjoint id := by
  intro O₁ hO₁ O₂ hO₂ hne
  rw [Finset.mem_coe, edgeOrbits, Finset.mem_image] at hO₁ hO₂
  rcases hO₁ with ⟨e₁, -, rfl⟩
  rcases hO₂ with ⟨e₂, -, rfl⟩
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  rw [← edgeOrbit_eq_of_mem g hx₁, ← edgeOrbit_eq_of_mem g hx₂]

private lemma inv_smul_mem_edgeOrbit_iff {n : ℕ} (g : G n) (e x : Chord n) :
    g⁻¹ • x ∈ edgeOrbit g e ↔ x ∈ edgeOrbit g e := by
  rw [mem_edgeOrbit_iff, mem_edgeOrbit_iff]
  constructor
  · rintro ⟨h, hh⟩
    have hg : g ∈ Subgroup.zpowers g := Subgroup.mem_zpowers g
    refine ⟨⟨g, hg⟩ * h, ?_⟩
    change (g * (h : G n)) • e = x
    rw [mul_smul, show (h : G n) • e = g⁻¹ • x from hh, smul_inv_smul]
  · rintro ⟨h, rfl⟩
    have hgi : g⁻¹ ∈ Subgroup.zpowers g := inv_mem (Subgroup.mem_zpowers g)
    exact ⟨⟨g⁻¹, hgi⟩ * h, mul_smul g⁻¹ (h : G n) e⟩

private lemma smul_biUnion_eq {n : ℕ} (g : G n) {S : Finset (Finset (Chord n))}
    (hS : S ⊆ edgeOrbits g) :
    g • S.biUnion id = S.biUnion id := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hx
    rw [Finset.mem_biUnion] at hy ⊢
    rcases hy with ⟨O, hO, hyO⟩
    refine ⟨O, hO, ?_⟩
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (hS hO)
    dsimp only [id]
    rwa [← inv_smul_mem_edgeOrbit_iff g e (g • y), inv_smul_smul]
  · intro hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨O, hO, hxO⟩
    refine Finset.mem_smul_finset.mpr ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩
    rw [Finset.mem_biUnion]
    refine ⟨O, hO, ?_⟩
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (hS hO)
    exact (inv_smul_mem_edgeOrbit_iff g e x).mpr hxO

private lemma biUnion_inj {n : ℕ} (g : G n) {S₁ S₂ : Finset (Finset (Chord n))}
    (h₁ : S₁ ⊆ edgeOrbits g) (h₂ : S₂ ⊆ edgeOrbits g)
    (heq : S₁.biUnion id = S₂.biUnion id) : S₁ = S₂ := by
  ext O
  constructor
  · intro hO₁
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (h₁ hO₁)
    have he : e ∈ S₂.biUnion id := by
      rw [← heq]
      exact Finset.mem_biUnion.mpr ⟨edgeOrbit g e, hO₁, mem_edgeOrbit_self g e⟩
    obtain ⟨O', hO', heO'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp (h₂ hO')
    have heqO := edgeOrbit_eq_of_mem g heO'
    rw [heqO]
    exact hO'
  · intro hO₂
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (h₂ hO₂)
    have he : e ∈ S₁.biUnion id := by
      rw [heq]
      exact Finset.mem_biUnion.mpr ⟨edgeOrbit g e, hO₂, mem_edgeOrbit_self g e⟩
    obtain ⟨O', hO', heO'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp (h₁ hO')
    have heqO := edgeOrbit_eq_of_mem g heO'
    rw [heqO]
    exact hO'

private lemma fixed_subset_eq_biUnion {n : ℕ} (g : G n) (D : Finset (Chord n))
    (hD : g • D = D) :
    (D.image (edgeOrbit g)).biUnion id = D := by
  ext x
  constructor
  · intro hx
    obtain ⟨O, hO, hxO⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨h, rfl⟩ := (mem_edgeOrbit_iff g e x).mp hxO
    have hstab : g ∈ MulAction.stabilizer (G n) D := hD
    have hz : Subgroup.zpowers g ≤ MulAction.stabilizer (G n) D :=
      Subgroup.zpowers_le.mpr hstab
    have hmem : (h : G n) ∈ MulAction.stabilizer (G n) D := hz h.2
    rw [MulAction.mem_stabilizer_iff] at hmem
    rw [← hmem]
    exact Finset.smul_mem_smul_finset he
  · intro hx
    exact Finset.mem_biUnion.mpr
      ⟨edgeOrbit g x, Finset.mem_image_of_mem _ hx, mem_edgeOrbit_self g x⟩

private lemma ends_apply {n : ℕ} (e : Chord n) (v : V n) :
    ends e v = if v ∈ e.val then 1 else 0 := by
  simp only [ends, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  split_ifs with hv
  · simp [hv]
  · simp [hv]

private lemma sum_ends_eq_allOnce_iff {n : ℕ} (D : Finset (Chord n)) :
    (∑ e ∈ D, ends e = allOnce n) ↔ D ∈ (diagrams n : Set (Finset (Chord n))) := by
  have hsum : ∀ v : V n, (∑ e ∈ D, ends e) v = (D.filter (fun e => v ∈ e.val)).card := by
    intro v
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.card_filter]
    exact Finset.sum_congr rfl fun e _ => ends_apply e v
  have hall : ∀ v : V n, allOnce n v = 1 := by
    intro v
    simp only [allOnce, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finsupp.ext_iff]
  simp only [hsum, hall]
  change (∀ v : V n, (D.filter (fun e => v ∈ e.val)).card = 1) ↔
    ∀ v : V n, ∃! e : Chord n, e ∈ D ∧ v ∈ e.val
  refine forall_congr' fun v => ?_
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, ?_, fun f hf => ?_⟩
    · have hmem : e ∈ D.filter (fun c => v ∈ c.val) := by rw [he]; simp
      exact (Finset.mem_filter.mp hmem).2 |> And.intro (Finset.mem_filter.mp hmem).1
    · have hmem : f ∈ D.filter (fun c => v ∈ c.val) := Finset.mem_filter.mpr hf
      rw [he, Finset.mem_singleton] at hmem
      exact hmem
  · rintro ⟨e, he, huniq⟩
    refine ⟨e, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hf => huniq f hf, fun hf => hf ▸ he⟩

private lemma fixedCoefficient_eq_sum {n : ℕ} (g : G n) :
    fixedCoefficient g =
      ((edgeOrbits g).powerset.filter (fun S =>
        ∑ O ∈ S, ∑ e ∈ O, ends e = allOnce n)).card := by
  let w : Finset (Chord n) → (V n →₀ ℕ) := fun O => ∑ e ∈ O, ends e
  have hmon : ∀ S : Finset (Finset (Chord n)),
      (∏ O ∈ S, MvPolynomial.monomial (w O) (1 : ℕ)) =
        MvPolynomial.monomial (∑ O ∈ S, w O) (1 : ℕ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert O S hO ih =>
        rw [Finset.prod_insert hO, Finset.sum_insert hO, ih, MvPolynomial.monomial_mul, mul_one]
  have hprod :
      (∏ O ∈ edgeOrbits g, (1 + MvPolynomial.monomial (w O) (1 : ℕ))) =
        ∑ S ∈ (edgeOrbits g).powerset, MvPolynomial.monomial (∑ O ∈ S, w O) (1 : ℕ) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun S _ => hmon S
  dsimp only [fixedCoefficient]
  change MvPolynomial.coeff (allOnce n)
      (∏ O ∈ edgeOrbits g, (1 + MvPolynomial.monomial (w O) (1 : ℕ))) = _
  rw [hprod, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.card_filter]

private lemma fixedCoefficient_eq_card_fixedBy {n : ℕ} (g : G n) :
    fixedCoefficient g = Nat.card (MulAction.fixedBy (Diagram n) g) := by
  rw [fixedCoefficient_eq_sum, Nat.card_eq_fintype_card]
  let P := (edgeOrbits g).powerset.filter (fun S => ∑ O ∈ S, ∑ e ∈ O, ends e = allOnce n)
  change P.card = Fintype.card (MulAction.fixedBy (Diagram n) g)
  rw [← Fintype.card_coe P]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨S, hS⟩ =>
        ⟨⟨S.biUnion id, by
            obtain ⟨hSpow, hSsum⟩ := Finset.mem_filter.mp hS
            have hSsub : S ⊆ edgeOrbits g := Finset.mem_powerset.mp hSpow
            have hsum_bi : ∑ O ∈ S, ∑ e ∈ O, ends e = ∑ e ∈ S.biUnion id, ends e := by
              symm
              exact Finset.sum_biUnion
                ((edgeOrbits_pairwiseDisjoint g).subset (Finset.coe_subset.mpr hSsub))
            rw [hsum_bi, sum_ends_eq_allOnce_iff] at hSsum
            exact hSsum⟩, by
          rw [MulAction.mem_fixedBy]
          apply Subtype.ext
          change g • S.biUnion id = S.biUnion id
          exact smul_biUnion_eq g (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)⟩
      invFun := fun ⟨D, hD⟩ =>
        ⟨D.1.image (edgeOrbit g), by
          rw [MulAction.mem_fixedBy] at hD
          have hDval : g • D.1 = D.1 := congrArg Subtype.val hD
          have hSsub : D.1.image (edgeOrbit g) ⊆ edgeOrbits g := by
            intro O hO
            obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hO
            exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
          have hbi : (D.1.image (edgeOrbit g)).biUnion id = D.1 :=
            fixed_subset_eq_biUnion g D.1 hDval
          have hSsum : ∑ O ∈ D.1.image (edgeOrbit g), ∑ e ∈ O, ends e = allOnce n := by
            have hsum_bi : ∑ O ∈ D.1.image (edgeOrbit g), ∑ e ∈ O, ends e =
                ∑ e ∈ (D.1.image (edgeOrbit g)).biUnion id, ends e := by
              symm
              exact Finset.sum_biUnion
                ((edgeOrbits_pairwiseDisjoint g).subset (Finset.coe_subset.mpr hSsub))
            rw [hsum_bi, hbi, sum_ends_eq_allOnce_iff]
            exact D.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSsum⟩⟩
      left_inv := fun ⟨S, hS⟩ => by
        obtain ⟨hSpow, -⟩ := Finset.mem_filter.mp hS
        have hSsub : S ⊆ edgeOrbits g := Finset.mem_powerset.mp hSpow
        apply Subtype.ext
        apply biUnion_inj g _ hSsub
        · exact fixed_subset_eq_biUnion g (S.biUnion id) (smul_biUnion_eq g hSsub)
        · intro O hO
          obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hO
          exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
      right_inv := fun ⟨D, hD⟩ => by
        rw [MulAction.mem_fixedBy] at hD
        have hDval : g • D.1 = D.1 := congrArg Subtype.val hD
        apply Subtype.ext
        apply Subtype.ext
        exact fixed_subset_eq_biUnion g D.1 hDval }

private lemma burnside_natCard (H X : Type) [Group H] [Fintype H] [MulAction H X] [Fintype X] :
    ∑ g : H, Nat.card (MulAction.fixedBy X g) =
      Nat.card (Quotient (MulAction.orbitRel H X)) * Nat.card H := by
  simp only [Nat.card_eq_fintype_card]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H X

private lemma main_body : ∀ n : ℕ, Nat.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) =
    (∑ g : G n, fixedCoefficient g) / (2 * size n) := by
  intro n
  have hburn :
      ∑ g : G n, Nat.card (MulAction.fixedBy (Diagram n) g) =
        Nat.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) * Nat.card (G n) :=
    burnside_natCard (G n) (Diagram n)
  have : NeZero (size n) := ⟨by dsimp [size]; positivity⟩
  have hcardG : Nat.card (G n) = 2 * size n := by
    rw [Nat.card_eq_fintype_card]
    exact DihedralGroup.card
  have hsum : (∑ g : G n, fixedCoefficient g) =
      Nat.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) * (2 * size n) := by
    calc
      ∑ g : G n, fixedCoefficient g = ∑ g : G n, Nat.card (MulAction.fixedBy (Diagram n) g) := by
        refine Finset.sum_congr rfl fun g _ => fixedCoefficient_eq_card_fixedBy g
      _ = Nat.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) * Nat.card (G n) := hburn
      _ = Nat.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) * (2 * size n) := by
        rw [hcardG]
  rw [hsum, Nat.mul_div_cancel _ (by positivity)]

end OMA.P_mo_264320

theorem OMA.solution : type_of% @OMA.S_mo_264320.main :=
  OMA.P_mo_264320.main_body
