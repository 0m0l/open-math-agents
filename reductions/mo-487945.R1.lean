import OMAStatements.S_mo_487945

-- Credit: @bigdegenenergy

namespace OMA.R_mo_487945_R1

open OMA.S_mo_487945

universe u v

/-- Within one DVR, the endomorphism count is unchanged by replacing its uniformizer.
The hypotheses use `Type` models; below we show why these suffice for finite residue fields. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (n : ℕ) (partition : n.Partition) (π ρ : R),
    Irreducible π → Irreducible ρ →
    endomorphismPairCount π partition = endomorphismPairCount ρ partition

/-- The polynomial-count question, which does not use the endomorphism comparison. -/
def H2 : Prop :=
  ∀ (h r : ℕ) (f : Fin r → MvPolynomial (Fin (h + 1)) ℤ) (m : ℕ), 0 < m →
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
      ∀ (R : Type) (S : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] (π : R) (ρ : S),
        Irreducible π → Irreducible ρ →
        Nat.card (IsLocalRing.ResidueField R) = p →
        Nat.card (IsLocalRing.ResidueField S) = p →
        polynomialSolutionCount π m f = polynomialSolutionCount ρ m f

/-- Across DVRs with equal residue-field size, it suffices to match the counts
for one choice of uniformizer in each ring. The choices may depend on the partition. -/
def H3 : Prop :=
  ∀ (q : ℕ), IsPrimePow q → ∀ (n : ℕ) (partition : n.Partition),
    ∀ (R : Type) (S : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [CommRing S] [IsDomain S] [IsDiscreteValuationRing S],
      Nat.card (IsLocalRing.ResidueField R) = q →
      Nat.card (IsLocalRing.ResidueField S) = q →
      ∃ (π₀ : R) (ρ₀ : S), Irreducible π₀ ∧ Irreducible ρ₀ ∧
        endomorphismPairCount π₀ partition = endomorphismPairCount ρ₀ partition

section UniformizerChange

/-- On a fixed module, rescale the second endomorphism by a unit. -/
private theorem card_rescale {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : Rˣ) (a b : R) (hab : (e : R) * a = b) :
    Nat.card {xy : Module.End R M × Module.End R M //
      xy.1 * xy.2 = a • 1 ∧ xy.2 * xy.1 = a • 1} =
    Nat.card {xy : Module.End R M × Module.End R M //
      xy.1 * xy.2 = b • 1 ∧ xy.2 * xy.1 = b • 1} := by
  have hba : (↑(e⁻¹) : R) * b = a := by
    rw [← hab, ← mul_assoc]
    simp
  apply Nat.card_congr
  refine
    { toFun := fun xy => ⟨(xy.1.1, (e : R) • xy.1.2), ?_, ?_⟩
      invFun := fun xy => ⟨(xy.1.1, (↑(e⁻¹) : R) • xy.1.2), ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change xy.1.1 * ((e : R) • xy.1.2) = b • 1
    rw [mul_smul_comm, xy.2.1, smul_smul, hab]
  · change ((e : R) • xy.1.2) * xy.1.1 = b • 1
    rw [smul_mul_assoc, xy.2.2, smul_smul, hab]
  · change xy.1.1 * ((↑(e⁻¹) : R) • xy.1.2) = a • 1
    rw [mul_smul_comm, xy.2.1, smul_smul, hba]
  · change ((↑(e⁻¹) : R) • xy.1.2) * xy.1.1 = a • 1
    rw [smul_mul_assoc, xy.2.2, smul_smul, hba]
  · rintro ⟨⟨x, y⟩, _⟩
    apply Subtype.ext
    change (x, (↑(e⁻¹) : R) • ((e : R) • y)) = (x, y)
    simp [smul_smul]
  · rintro ⟨⟨x, y⟩, _⟩
    apply Subtype.ext
    change (x, (e : R) • ((↑(e⁻¹) : R) • y)) = (x, y)
    simp [smul_smul]

private theorem count_uniformizer_change (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (n : ℕ) (partition : n.Partition) (π ρ : R)
    (hπ : Irreducible π) (hρ : Irreducible ρ) :
    endomorphismPairCount π partition = endomorphismPairCount ρ partition := by
  have hI : Ideal.span ({π} : Set R) = Ideal.span {ρ} :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ).symm.trans
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ρ).mp hρ)
  obtain ⟨e, he⟩ := Ideal.span_singleton_eq_span_singleton.mp hI
  let parts := partition.parts.sort (· ≤ ·)
  let Iπ : Fin parts.length → Ideal R := fun i => Ideal.span {π ^ parts.get i}
  let Iρ : Fin parts.length → Ideal R := fun i => Ideal.span {ρ ^ parts.get i}
  have hpow : Iπ = Iρ := by
    funext i
    change Ideal.span ({π ^ parts.get i} : Set R) = Ideal.span {ρ ^ parts.get i}
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, hI]
  let countWithRho := fun I : Fin parts.length → Ideal R =>
    let E := Module.End R ((i : Fin parts.length) → R ⧸ I i)
    Nat.card {xy : E × E // xy.1 * xy.2 = ρ • 1 ∧ xy.2 * xy.1 = ρ • 1}
  calc
    endomorphismPairCount π partition = countWithRho Iπ :=
      card_rescale (M := PartitionModule π partition) e π ρ ((mul_comm _ _).trans he)
    _ = countWithRho Iρ := congrArg countWithRho hpow
    _ = endomorphismPairCount ρ partition := rfl

/-- The fixed-DVR part is unconditional. -/
theorem fixedDVR : H1 := count_uniformizer_change

end UniformizerChange

section ChangeOfUniverse

open IsDiscreteValuationRing

/-- A DVR with finite residue field embeds into the product of its finite adic quotients. -/
private theorem small_dvr (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) (hfin : Nat.card (IsLocalRing.ResidueField R) ≠ 0) :
    Small.{0} R := by
  letI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero hfin
  let I : ℕ → Ideal R := fun n => IsLocalRing.maximalIdeal R ^ n
  letI (n : ℕ) : Finite (R ⧸ I n) :=
    IsLocalRing.finite_quotient_iff.mpr ⟨n, le_rfl⟩
  apply small_of_injective (f := fun x : R => fun n : ℕ => Ideal.Quotient.mk (I n) x)
  intro x y hxy
  by_contra hne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (fun ht => hne (sub_eq_zero.mp (addVal_eq_top_iff.mp ht)))
  have hm : x - y ∈ I (k + 1) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mp (congrFun hxy (k + 1))
  have hdvd : π ^ (k + 1) ∣ x - y := by
    change x - y ∈ (IsLocalRing.maximalIdeal R) ^ (k + 1) at hm
    rw [(irreducible_iff_uniformizer π).mp hπ, Ideal.span_singleton_pow] at hm
    exact Ideal.mem_span_singleton.mp hm
  have hv := addVal_le_iff_dvd.mpr hdvd
  rw [addVal_pow, addVal_uniformizer hπ, nsmul_one, ← hk] at hv
  exact (not_le_of_gt (show (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) by
    exact_mod_cast Nat.lt_succ_self k)) hv

private theorem quotient_transport {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (π : R) (m : ℕ) :
    ∃ d : UniformizerQuotient π m ≃+* UniformizerQuotient (e π) m,
      ∀ a, d (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e a) := by
  have hi : Ideal.span ({(e π) ^ m} : Set S) =
      (Ideal.span ({π ^ m} : Set R)).map (e : R →+* S) := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  exact ⟨Ideal.quotientEquiv _ _ e hi, Ideal.quotientEquiv_mk _ _ e hi⟩

private theorem polynomial_transport {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (π : R) (m : ℕ) {h r : ℕ} (f : Fin r → MvPolynomial (Fin (h + 1)) ℤ) :
    polynomialSolutionCount π m f = polynomialSolutionCount (e π) m f := by
  obtain ⟨d, hd⟩ := quotient_transport e π m
  unfold polynomialSolutionCount
  apply Nat.card_congr
  refine (Equiv.piCongrRight (fun _ : Fin h => d.toEquiv)).subtypeEquiv ?_
  intro x
  change (∀ i, (f i).eval₂ (Int.castRingHom _) (Fin.lastCases (Ideal.Quotient.mk _ π) x) = 0) ↔
    (∀ i, (f i).eval₂ (Int.castRingHom _)
      (Fin.lastCases (Ideal.Quotient.mk _ (e π)) (fun j => d (x j))) = 0)
  have ha : (fun j => d (Fin.lastCases (Ideal.Quotient.mk _ π) x j)) =
      Fin.lastCases (Ideal.Quotient.mk _ (e π)) (fun j => d (x j)) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.lastCases_last] using hd π
    · simp only [Fin.lastCases_castSucc]
  have hc : (d : UniformizerQuotient π m →+* UniformizerQuotient (e π) m).comp
      (Int.castRingHom _) = Int.castRingHom _ := by
    ext z
    simp
  apply forall_congr'
  intro i
  have heval := (f i).hom_eval₂ (Int.castRingHom (UniformizerQuotient π m))
    (d : UniformizerQuotient π m →+* UniformizerQuotient (e π) m)
    (Fin.lastCases (Ideal.Quotient.mk _ π) x)
  rw [hc] at heval
  change d ((f i).eval₂ (Int.castRingHom _) (Fin.lastCases (Ideal.Quotient.mk _ π) x)) =
    (f i).eval₂ (Int.castRingHom _) (fun j => d (Fin.lastCases (Ideal.Quotient.mk _ π) x j)) at heval
  rw [ha] at heval
  rw [← d.map_eq_zero_iff, heval]

private theorem endomorphism_transport {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (π : R) {n : ℕ} (partition : n.Partition) :
    endomorphismPairCount π partition = endomorphismPairCount (e π) partition := by
  classical
  let parts := partition.parts.sort (· ≤ ·)
  have Q := fun i : Fin parts.length => quotient_transport e π (parts.get i)
  choose d hd using Q
  letI := RingHomInvPair.of_ringEquiv e
  letI := RingHomInvPair.of_ringEquiv_symm e
  let l : PartitionModule π partition ≃ₛₗ[(e : R →+* S)] PartitionModule (e π) partition :=
    { toEquiv := Equiv.piCongrRight (fun i => (d i).toEquiv)
      map_add' := by
        intro x y
        funext i
        exact (d i).map_add _ _
      map_smul' := by
        intro a x
        funext i
        change d i (Ideal.Quotient.mk _ a * x i) = Ideal.Quotient.mk _ (e a) * d i (x i)
        rw [map_mul, hd i] }
  let E := l.conjRingEquiv
  have hs : E (π • 1) = e π • 1 := by
    apply LinearMap.ext
    intro x
    change (l.conjRingEquiv (π • 1)) x = _
    simp [LinearEquiv.conjRingEquiv_apply_apply, LinearEquiv.map_smulₛₗ]
  unfold endomorphismPairCount
  apply Nat.card_congr
  refine (E.toEquiv.prodCongr E.toEquiv).subtypeEquiv ?_
  intro xy
  change (xy.1 * xy.2 = π • 1 ∧ xy.2 * xy.1 = π • 1) ↔
    (E xy.1 * E xy.2 = e π • 1 ∧ E xy.2 * E xy.1 = e π • 1)
  rw [← hs, ← map_mul, ← map_mul, E.injective.eq_iff, E.injective.eq_iff]

end ChangeOfUniverse

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_487945.main := by
  intro h1 h2 h3
  constructor
  · intro h r f m hm
    obtain ⟨B, hB⟩ := h2 h r f m hm
    refine ⟨B, ?_⟩
    intro p hp hpB R S _ _ _ _ _ _ π ρ hπ hρ hR hS
    letI : Small.{0} R := small_dvr R π hπ (hR.trans_ne hp.ne_zero)
    letI : Small.{0} S := small_dvr S ρ hρ (hS.trans_ne hp.ne_zero)
    let eR : R ≃+* Shrink.{0} R := (Shrink.ringEquiv R).symm
    let eS : S ≃+* Shrink.{0} S := (Shrink.ringEquiv S).symm
    letI : IsDiscreteValuationRing (Shrink.{0} R) := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eR
    letI : IsDiscreteValuationRing (Shrink.{0} S) := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eS
    have hR' := (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv eR).toEquiv).symm.trans hR
    have hS' := (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv eS).toEquiv).symm.trans hS
    calc
      polynomialSolutionCount π m f = polynomialSolutionCount (eR π) m f := polynomial_transport eR π m f
      _ = polynomialSolutionCount (eS ρ) m f :=
        hB p hp hpB _ _ _ _ ((MulEquiv.irreducible_iff eR).mpr hπ)
          ((MulEquiv.irreducible_iff eS).mpr hρ) hR' hS'
      _ = polynomialSolutionCount ρ m f := (polynomial_transport eS ρ m f).symm
  · intro q hq n partition R S _ _ _ _ _ _ π ρ hπ hρ hR hS
    have hq0 : q ≠ 0 := hq.pos.ne'
    letI : Small.{0} R := small_dvr R π hπ (hR.trans_ne hq0)
    letI : Small.{0} S := small_dvr S ρ hρ (hS.trans_ne hq0)
    let eR : R ≃+* Shrink.{0} R := (Shrink.ringEquiv R).symm
    let eS : S ≃+* Shrink.{0} S := (Shrink.ringEquiv S).symm
    letI : IsDiscreteValuationRing (Shrink.{0} R) := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eR
    letI : IsDiscreteValuationRing (Shrink.{0} S) := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eS
    have hR' := (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv eR).toEquiv).symm.trans hR
    have hS' := (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv eS).toEquiv).symm.trans hS
    obtain ⟨π₀, ρ₀, hπ₀, hρ₀, hcount⟩ := h3 q hq n partition _ _ hR' hS'
    calc
      endomorphismPairCount π partition = endomorphismPairCount (eR π) partition :=
        endomorphism_transport eR π partition
      _ = endomorphismPairCount π₀ partition :=
        h1 _ n partition _ _ ((MulEquiv.irreducible_iff eR).mpr hπ) hπ₀
      _ = endomorphismPairCount ρ₀ partition := hcount
      _ = endomorphismPairCount (eS ρ) partition :=
        h1 _ n partition _ _ hρ₀ ((MulEquiv.irreducible_iff eS).mpr hρ)
      _ = endomorphismPairCount ρ partition := (endomorphism_transport eS ρ partition).symm

end OMA.R_mo_487945_R1
