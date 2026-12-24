import OMAStatements.S_mo_496781
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.RamificationInertia.Galois

namespace OMA.P_mo_496781

open OMA.S_mo_496781 Polynomial

private lemma exists_prime_over {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (P : Ideal R) (hPp : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ Q : Ideal S, Q.IsPrime ∧ Q ≠ ⊥ ∧ Q.LiesOver P := by
  have : P.IsPrime := hPp
  obtain ⟨Q, _, hQp, hQcom⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal S) (by simp)
  refine ⟨Q, hQp, fun hQ0 => hP0 ?_, ⟨hQcom.symm⟩⟩
  rw [← hQcom, hQ0, eq_bot_iff]
  intro r hr
  simp only [Ideal.mem_comap, Ideal.mem_bot] at hr
  exact (FaithfulSMul.algebraMap_injective R S) (by simpa using hr)

private lemma under_ne_bot {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    (Q : Ideal S) (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) :
    Q.under R ≠ ⊥ := by
  have : Q.IsPrime := hQp
  exact mt Ideal.eq_bot_of_comap_eq_bot hQ0

private lemma map_ne_bot_of_ne_bot {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [FaithfulSMul R S] {P : Ideal R} (hP0 : P ≠ ⊥) :
    Ideal.map (algebraMap R S) P ≠ ⊥ := by
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hP0 with ⟨r, hr, hr0⟩
  intro hbot
  have hmem : algebraMap R S r ∈ (⊥ : Ideal S) := hbot ▸ Ideal.mem_map_of_mem _ hr
  rw [Ideal.mem_bot] at hmem
  exact hr0 ((FaithfulSMul.algebraMap_injective R S) (by simpa using hmem))

private lemma ramif_eq_one_of_not_le_sq {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    [FaithfulSMul R S] [Module.IsTorsionFree R S]
    (Q : Ideal S) (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (hnot : ¬ Ideal.map (algebraMap R S) (Q.under R) ≤ Q ^ 2) :
    Q.ramificationIdx R = 1 := by
  have : Q.IsPrime := hQp
  let P := Q.under R
  have hP0 : P ≠ ⊥ := under_ne_bot Q hQp hQ0
  have : Q.LiesOver P := ⟨rfl⟩
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (p := P) (q := Q) hP0]
  exact Ideal.ramificationIdx'_spec (by rw [pow_one, Ideal.map_le_iff_le_comap]) hnot

private lemma not_le_sq_of_ramif_eq_one {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    [FaithfulSMul R S] [Module.IsTorsionFree R S]
    (Q : Ideal S) (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (h1 : Q.ramificationIdx R = 1) :
    ¬ Ideal.map (algebraMap R S) (Q.under R) ≤ Q ^ 2 := by
  have : Q.IsPrime := hQp
  let P := Q.under R
  have hP0 : P ≠ ⊥ := under_ne_bot Q hQp hQ0
  have : Q.LiesOver P := ⟨rfl⟩
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (p := P) (q := Q) hP0] at h1
  intro hle2
  classical
  have hbdd : ∃ m : ℕ, ¬ Ideal.map (algebraMap R S) P ≤ Q ^ m := by
    by_contra hall
    have hbot : Ideal.map (algebraMap R S) P = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      have hmem : x ∈ ⨅ m : ℕ, Q ^ m :=
        Ideal.mem_iInf.mpr fun m => not_not.mp fun hnm => hall ⟨m, fun h => hnm (h hx)⟩
      rwa [Ideal.iInf_pow_eq_bot_of_isDomain Q hQp.ne_top] at hmem
    exact map_ne_bot_of_ne_bot hP0 hbot
  let m₀ := Nat.find hbdd
  have hm₀ : ¬ Ideal.map (algebraMap R S) P ≤ Q ^ m₀ := Nat.find_spec hbdd
  have hge : 3 ≤ m₀ := by
    by_contra hlt
    interval_cases m₀
    · exact hm₀ (by simp)
    · exact hm₀ (by rw [pow_one, Ideal.map_le_iff_le_comap])
    · exact hm₀ hle2
  have hprev : Ideal.map (algebraMap R S) P ≤ Q ^ (m₀ - 1) :=
    not_not.mp (Nat.find_min hbdd (by omega))
  have hsp : P.ramificationIdx' Q = m₀ - 1 :=
    Ideal.ramificationIdx'_spec hprev (by rwa [Nat.sub_add_cancel (by omega)])
  omega

private lemma ramif_tower_fields (A B C : Type*) [Field A] [Field B] [Field C]
    [NumberField A] [NumberField B] [NumberField C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (Q : Ideal (NumberField.RingOfIntegers C)) (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) :
    Q.ramificationIdx (NumberField.RingOfIntegers A) =
      (Q.under (NumberField.RingOfIntegers B)).ramificationIdx (NumberField.RingOfIntegers A) *
      Q.ramificationIdx (NumberField.RingOfIntegers B) := by
  have : Q.IsPrime := hQp
  let QB := Q.under (NumberField.RingOfIntegers B)
  let QA := Q.under (NumberField.RingOfIntegers A)
  have : QB.IsPrime := Ideal.comap_isPrime _ Q
  have hQB0 : QB ≠ ⊥ := under_ne_bot Q hQp hQ0
  have hQA0 : QA ≠ ⊥ := under_ne_bot Q hQp hQ0
  have hQAB : QB.under (NumberField.RingOfIntegers A) = QA := by
    ext x; simp [QB, QA, Ideal.under_def]
  have : QB.LiesOver QA := ⟨hQAB.symm⟩
  have : Q.LiesOver QB := ⟨rfl⟩
  have : Q.LiesOver QA := ⟨rfl⟩
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (p := QA) (q := Q) hQA0,
      ← Ideal.ramificationIdx'_eq_ramificationIdx (p := QA) (q := QB) hQA0,
      ← Ideal.ramificationIdx'_eq_ramificationIdx (p := QB) (q := Q) hQB0]
  exact Ideal.ramificationIdx'_algebra_tower
    (map_ne_bot_of_ne_bot hQB0) (map_ne_bot_of_ne_bot hQA0)
    (Ideal.map_le_iff_le_comap.mpr le_rfl)

private lemma unram_of_ringEquiv (p : ℕ) (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]
    {E₁ E₂ : IntermediateField F Qbar} [FiniteDimensional F E₂]
    (eF : F ≃+* F) (eE : E₁ ≃+* E₂)
    (hcomm : ∀ x : F, eE (algebraMap F E₁ x) = algebraMap F E₂ (eF x))
    (h₁ : IsUnramifiedOutside p F E₁) : IsUnramifiedOutside p F E₂ := by
  have : FiniteDimensional F E₁ := h₁.1
  have : NumberField F := ⟨⟩
  have : NumberField E₁ := { to_finiteDimensional := Module.Finite.trans F E₁ }
  have : NumberField E₂ := { to_finiteDimensional := Module.Finite.trans F E₂ }
  refine ⟨inferInstance, fun Q₂ hQ₂p hQ₂0 hp₂ => ?_⟩
  let rF := NumberField.RingOfIntegers.mapRingEquiv eF
  let rE := NumberField.RingOfIntegers.mapRingEquiv eE
  have hrcomm : ∀ x : NumberField.RingOfIntegers F,
      rE (algebraMap _ _ x) = algebraMap _ _ (rF x) := fun x => Subtype.ext (hcomm x.1)
  let Q₁ : Ideal (NumberField.RingOfIntegers E₁) := Ideal.comap rE.toRingHom Q₂
  have hQ₁p : Q₁.IsPrime := Ideal.comap_isPrime rE.toRingHom Q₂
  have hQ₁0 : Q₁ ≠ ⊥ := by
    intro h0; apply hQ₂0; rw [eq_bot_iff]; intro y hy
    have hmem : rE.symm y ∈ Q₁ := by
      show rE (rE.symm y) ∈ Q₂; rwa [rE.apply_symm_apply]
    rw [h0, Ideal.mem_bot] at hmem
    simpa using congrArg rE hmem
  have hp₁ : (p : NumberField.RingOfIntegers E₁) ∉ Q₁ := fun hm => hp₂ (by simpa [Q₁] using hm)
  refine ramif_eq_one_of_not_le_sq Q₂ hQ₂p hQ₂0 fun hle2 =>
    not_le_sq_of_ramif_eq_one Q₁ hQ₁p hQ₁0 (h₁.2 Q₁ hQ₁p hQ₁0 hp₁) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  have hx2 : rF x ∈ Q₂.under (NumberField.RingOfIntegers F) := by
    show algebraMap _ _ (rF x) ∈ Q₂; rw [← hrcomm x]; exact hx
  have hmem := hle2 (Ideal.mem_map_of_mem _ hx2)
  rw [← hrcomm x] at hmem
  have hmapQ : Ideal.map rE.toRingHom Q₁ = Q₂ := Ideal.map_comap_of_surjective _ rE.surjective Q₂
  rw [← hmapQ, ← Ideal.map_pow] at hmem
  rcases (Ideal.mem_map_iff_of_surjective _ rE.surjective).mp hmem with ⟨w, hw, hew⟩
  change algebraMap _ _ x ∈ Q₁ ^ 2
  rwa [← rE.injective hew]

private lemma unram_of_le (p : ℕ) (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]
    {E₁ E₂ : IntermediateField F Qbar} (hle : E₁ ≤ E₂)
    (h₂ : IsUnramifiedOutside p F E₂) : IsUnramifiedOutside p F E₁ := by
  have : FiniteDimensional F E₂ := h₂.1
  let E₂' : IntermediateField E₁ Qbar := IntermediateField.extendScalars hle
  have : FiniteDimensional F E₂' := by change FiniteDimensional F E₂; infer_instance
  have : FiniteDimensional E₁ E₂' := Module.Finite.right F E₁ E₂'
  have : FiniteDimensional F E₁ := Module.Finite.left F E₁ E₂'
  have : NumberField F := ⟨⟩
  have : NumberField E₁ := { to_finiteDimensional := Module.Finite.trans F E₁ }
  have : NumberField E₂' := { to_finiteDimensional := Module.Finite.trans F E₂' }
  have h₂' : ∀ Q : Ideal (NumberField.RingOfIntegers E₂'),
      Q.IsPrime → Q ≠ ⊥ → (p : NumberField.RingOfIntegers E₂') ∉ Q →
        Q.ramificationIdx (NumberField.RingOfIntegers F) = 1 := h₂.2
  refine ⟨inferInstance, fun Q₁ hQ₁p hQ₁0 hp₁ => ?_⟩
  obtain ⟨Q₂, hQ₂p, hQ₂0, hlo⟩ :=
    exists_prime_over (S := NumberField.RingOfIntegers E₂') Q₁ hQ₁p hQ₁0
  have hp₂ : (p : NumberField.RingOfIntegers E₂') ∉ Q₂ := by
    intro hm; apply hp₁; rw [hlo.over, Ideal.mem_comap, map_natCast]; exact hm
  have htow := ramif_tower_fields F E₁ E₂' Q₂ hQ₂p hQ₂0
  rw [h₂' Q₂ hQ₂p hQ₂0 hp₂, ← hlo.over] at htow
  exact Nat.eq_one_of_mul_eq_one_right htow.symm

private lemma card_inertia_gal (A B : Type*) [Field A] [Field B]
    [NumberField A] [NumberField B] [Algebra A B] [IsGalois A B] [FiniteDimensional A B]
    (Q : Ideal (NumberField.RingOfIntegers B)) (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) :
    Nat.card (Q.inertia Gal(B/A)) = Q.ramificationIdx (NumberField.RingOfIntegers A) := by
  have : Q.IsPrime := hQp
  have : Q.IsMaximal := hQp.isMaximal hQ0
  let P := Q.under (NumberField.RingOfIntegers A)
  have hP0 : P ≠ ⊥ := under_ne_bot Q hQp hQ0
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have : Q.LiesOver P := ⟨rfl⟩
  have : Finite (NumberField.RingOfIntegers A ⧸ P) := by
    let pZ := P.under ℤ
    have : pZ.IsPrime := Ideal.comap_isPrime _ P
    have hpZ0 : pZ ≠ ⊥ := under_ne_bot P (Ideal.IsMaximal.isPrime inferInstance) hP0
    have : pZ.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hpZ0
    obtain ⟨n, hn⟩ := IsPrincipalIdealRing.principal pZ
    have hn0 : n.natAbs ≠ 0 := fun h => hpZ0 (by rw [hn, Int.natAbs_eq_zero.mp h]; simp)
    have : NeZero n.natAbs := ⟨hn0⟩
    have hsp : pZ = Ideal.span {(n.natAbs : ℤ)} := by
      rw [hn, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs n
    have : Finite (ℤ ⧸ pZ) := by
      rw [hsp]; exact Finite.of_equiv _ (Int.quotientSpanNatEquivZMod n.natAbs).toEquiv.symm
    let b := Module.Free.chooseBasis ℤ (NumberField.RingOfIntegers A)
    let φ : (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers A) → (ℤ ⧸ pZ)) →
        (NumberField.RingOfIntegers A ⧸ P) := fun f =>
      ∑ i, Quotient.liftOn' (f i)
        (fun c => Ideal.Quotient.mk P (c • b i))
        fun c₁ c₂ hrel => Ideal.Quotient.eq.mpr (by
          have hc : c₁ - c₂ ∈ pZ := by
            simpa [Submodule.quotientRel_def] using (Ideal.Quotient.eq.mp (Quotient.sound' hrel))
          have hsub : c₁ • b i - c₂ • b i = algebraMap ℤ _ (c₁ - c₂) * b i := by
            rw [← sub_smul, zsmul_eq_mul, eq_intCast]
          rw [hsub]; exact Ideal.mul_mem_right _ P hc)
    refine Finite.of_surjective φ fun y => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨fun i => Ideal.Quotient.mk pZ (b.repr a i), ?_⟩
    change (∑ i, Ideal.Quotient.mk P ((b.repr a i) • b i)) = Ideal.Quotient.mk P a
    rw [← map_sum, b.sum_repr a]
  have hbij := Ideal.bijective_algebraMap_quotient_residueField P
  have : Finite P.ResidueField := Finite.of_equiv _ (Equiv.ofBijective _ hbij)
  have : Fintype P.ResidueField := Fintype.ofFinite P.ResidueField
  have h1 : Nat.card (Q.inertia Gal(B/A)) =
      P.ramificationIdxIn (NumberField.RingOfIntegers B) :=
    Ideal.card_inertia_eq_ramificationIdxIn P Q
  rw [h1, Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(B/A)]

private lemma ramif_dvd_finrank_gal (A B : Type*) [Field A] [Field B]
    [NumberField A] [NumberField B] [Algebra A B] [IsGalois A B] [FiniteDimensional A B]
    (Q : Ideal (NumberField.RingOfIntegers B)) (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) :
    Q.ramificationIdx (NumberField.RingOfIntegers A) ∣ Module.finrank A B := by
  rw [← card_inertia_gal A B Q hQp hQ0, ← IsGalois.card_aut_eq_finrank A B]
  exact Subgroup.card_subgroup_dvd_card (Q.inertia Gal(B/A))

private lemma inertia_fixes_unram_tower (p : ℕ)
    (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]
    {E M : IntermediateField F Qbar} [FiniteDimensional F M] [IsGalois F M]
    (hle : E ≤ M) (hE : IsUnramifiedOutside p F E)
    (Q : Ideal (NumberField.RingOfIntegers M)) (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (hp : (p : NumberField.RingOfIntegers M) ∉ Q) :
    ∀ g ∈ Q.inertia Gal(M/F), ∀ x : M, (x : Qbar) ∈ E → g x = x := by
  have : FiniteDimensional F E := hE.1
  let M' : IntermediateField E Qbar := IntermediateField.extendScalars hle
  have : FiniteDimensional F M' := by change FiniteDimensional F M; infer_instance
  have : FiniteDimensional E M' := Module.Finite.right F E M'
  have : IsGalois F M' := by change IsGalois F M; infer_instance
  have : IsGalois E M' := IsGalois.tower_top_of_isGalois F E M'
  have : NumberField F := ⟨⟩
  have : NumberField E := { to_finiteDimensional := Module.Finite.trans F E }
  have : NumberField M := { to_finiteDimensional := Module.Finite.trans F M }
  have : NumberField M' := { to_finiteDimensional := Module.Finite.trans F M' }
  let Q' : Ideal (NumberField.RingOfIntegers M') := Q
  have hQ'p : Q'.IsPrime := hQp
  have hQ'0 : Q' ≠ ⊥ := hQ0
  let QE := Q'.under (NumberField.RingOfIntegers E)
  have hQEp : QE.IsPrime := Ideal.comap_isPrime _ Q'
  have hQE0 : QE ≠ ⊥ := under_ne_bot Q' hQ'p hQ'0
  have hpE : (p : NumberField.RingOfIntegers E) ∉ QE := by
    intro hm; apply hp
    have : (p : NumberField.RingOfIntegers M') ∈ Q' := by
      rw [← map_natCast (algebraMap (NumberField.RingOfIntegers E)
        (NumberField.RingOfIntegers M'))]; exact hm
    exact this
  have htow := ramif_tower_fields F E M' Q' hQ'p hQ'0
  rw [hE.2 QE hQEp hQE0 hpE, one_mul] at htow
  have hc1 := card_inertia_gal F M Q hQp hQ0
  have hc2 := card_inertia_gal E M' Q' hQ'p hQ'0
  let H : Subgroup Gal(M/F) :=
    { carrier := {g | ∀ x : M, (x : Qbar) ∈ E → g x = x}
      mul_mem' := fun hg hh x hx => (congrArg _ (hh x hx)).trans (hg x hx)
      one_mem' := fun _ _ => rfl
      inv_mem' := fun {g} hg x hx =>
        (congrArg g.symm (hg x hx)).symm.trans (g.symm_apply_apply x) }
  let eIH : (Q.inertia Gal(M/F) ⊓ H : Subgroup Gal(M/F)) ≃* Q'.inertia Gal(M'/E) :=
    { toFun := fun g =>
        ⟨{ toRingEquiv := g.1.toRingEquiv
           commutes' := fun x => g.2.2 ⟨x.1, hle x.2⟩ x.2 }, g.2.1⟩
      invFun := fun h =>
        ⟨{ toRingEquiv := h.1.toRingEquiv
           commutes' := fun x => h.1.commutes (algebraMap F E x) },
          h.2, fun x hx => h.1.commutes ⟨x.1, hx⟩⟩
      left_inv := fun _ => Subtype.ext (AlgEquiv.ext fun _ => rfl)
      right_inv := fun _ => Subtype.ext (AlgEquiv.ext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }
  have hceq : Nat.card (Q.inertia Gal(M/F) ⊓ H : Subgroup Gal(M/F)) =
      Nat.card (Q.inertia Gal(M/F)) := by
    rw [Nat.card_congr eIH.toEquiv, hc2, ← htow]; exact hc1.symm
  have hsub : Q.inertia Gal(M/F) ⊓ H = Q.inertia Gal(M/F) :=
    Subgroup.eq_of_le_of_card_ge inf_le_left (le_of_eq hceq.symm)
  intro g hg
  exact ((hsub.symm ▸ hg : g ∈ (Q.inertia Gal(M/F) ⊓ H : Subgroup Gal(M/F)))).2

private def fixedSubfield {F : IntermediateField ℚ Qbar} (M : IntermediateField F Qbar)
    (g : Gal(M/F)) : IntermediateField F Qbar where
  carrier := {z | ∃ hz : z ∈ M, g ⟨z, hz⟩ = ⟨z, hz⟩}
  add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨M.add_mem ha hb, by
    change g (⟨_, ha⟩ + ⟨_, hb⟩) = _; rw [map_add, ea, eb]; rfl⟩
  zero_mem' := ⟨M.zero_mem, by change g 0 = 0; exact map_zero g⟩
  mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨M.mul_mem ha hb, by
    change g (⟨_, ha⟩ * ⟨_, hb⟩) = _; rw [map_mul, ea, eb]; rfl⟩
  one_mem' := ⟨M.one_mem, by change g 1 = 1; exact map_one g⟩
  inv_mem' := fun {a} ⟨ha, ea⟩ => ⟨M.inv_mem ha, by
    let x : M := ⟨a, ha⟩
    have hx : g x = x := ea
    have hxi : g x⁻¹ = x⁻¹ := (map_inv₀ g x).trans (congrArg Inv.inv hx)
    exact hxi⟩
  algebraMap_mem' := fun r => ⟨M.algebraMap_mem r, g.commutes r⟩

private noncomputable def ncl (F : IntermediateField ℚ Qbar) (E : IntermediateField F Qbar) :
    IntermediateField F Qbar :=
  ⨆ σ : E →ₐ[F] Qbar, σ.fieldRange

private lemma le_ncl (F : IntermediateField ℚ Qbar) (E : IntermediateField F Qbar) :
    E ≤ ncl F E := by
  intro z hz
  have hmem : z ∈ (IsScalarTower.toAlgHom F E Qbar).fieldRange := ⟨⟨z, hz⟩, rfl⟩
  exact (le_iSup (fun σ : E →ₐ[F] Qbar => σ.fieldRange) (IsScalarTower.toAlgHom F E Qbar)) hmem

private lemma fd_ncl (F : IntermediateField ℚ Qbar) (E : IntermediateField F Qbar)
    [FiniteDimensional F E] : FiniteDimensional F (ncl F E) := by
  have : ∀ σ : E →ₐ[F] Qbar, FiniteDimensional F σ.fieldRange := fun σ =>
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField σ).toLinearEquiv
  unfold ncl
  exact IntermediateField.finiteDimensional_iSup_of_finite

private lemma exists_qbar_aut_extending {F : IntermediateField ℚ Qbar}
    {A : IntermediateField F Qbar} [FiniteDimensional F A] (σ : A →ₐ[F] Qbar) :
    ∃ f : Qbar →ₐ[F] Qbar, ∀ y : A, f (y : Qbar) = σ y := by
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have halg : Algebra.IsAlgebraic A Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) A
  let algσ : Algebra A Qbar := σ.toRingHom.toAlgebra
  have htf : @Module.IsTorsionFree A Qbar _ _ algσ.toModule :=
    @Module.IsTorsionFree.mk A Qbar _ _ algσ.toModule fun a ha x y hxy => by
      have ha0 : a ≠ 0 := ha.ne_zero
      have hxy' : σ a * x = σ a * y := hxy
      have h0 : σ a * (x - y) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hxy'
      have hσa : σ a ≠ 0 := fun h => ha0 (σ.injective (h.trans σ.map_zero.symm))
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hσa)
  let e : @AlgHom A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ :=
    @IsAlgClosed.lift Qbar _ _ A _ _ Qbar _ _ A.instAlgebraSubtypeMem algσ inferInstance htf halg
  have he : ∀ y : A,
    (@AlgHom.toRingHom A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ e) (y : Qbar) = σ y :=
    fun y => @AlgHom.commutes A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ e y
  exact ⟨{ toRingHom := @AlgHom.toRingHom A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ e
           commutes' := fun r => (he (algebraMap F A r)).trans (σ.commutes r) }, he⟩

private lemma ncl_map_le (F : IntermediateField ℚ Qbar) (E : IntermediateField F Qbar)
    (f : Qbar →ₐ[F] Qbar) : (ncl F E).map f ≤ ncl F E := by
  rintro _ ⟨u, hu, rfl⟩
  have hle : ncl F E ≤ (ncl F E).comap f := iSup_le fun σ _ ⟨w, hw⟩ =>
    hw ▸ (le_iSup (fun σ' : E →ₐ[F] Qbar => σ'.fieldRange) (f.comp σ)) ⟨w, rfl⟩
  exact hle hu

private lemma normal_ncl (F : IntermediateField ℚ Qbar) (E : IntermediateField F Qbar)
    [FiniteDimensional F E] : Normal F (ncl F E) := by
  classical
  have : FiniteDimensional F (ncl F E) := fd_ncl F E
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic F Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  refine Normal.mk fun x => ?_
  have hxI : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hxbI : IsIntegral F (x : Qbar) := (Algebra.IsAlgebraic.isAlgebraic (x : Qbar)).isIntegral
  have hmx : minpoly F (x : Qbar) = minpoly F x :=
    minpoly.algHom_eq (IntermediateField.val (ncl F E)) (IntermediateField.val (ncl F
      E)).injective x
  have hsp : Splits ((minpoly F x).map (algebraMap F Qbar)) := IsAlgClosed.splits _
  rw [Polynomial.splits_iff_card_roots] at hsp ⊢
  have hsub : ((minpoly F x).map (algebraMap F Qbar)).roots.toFinset ⊆
      (((minpoly F x).map (algebraMap F (ncl F E))).roots.map
        (IntermediateField.val (ncl F E))).toFinset := by
    intro r hr
    have hr0 : aeval r (minpoly F (x : Qbar)) = 0 := by
      rw [hmx, aeval_def, ← eval_map]
      exact (mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hxI))).mp
        (Multiset.mem_toFinset.mp hr)
    have hmeq : minpoly F (x : Qbar) = minpoly F r :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxbI) hr0 (minpoly.monic hxbI)
    let eAd : IntermediateField.adjoin F ({(x : Qbar)} : Set Qbar) ≃ₐ[F]
        IntermediateField.adjoin F ({r} : Set Qbar) :=
      (IntermediateField.adjoin.powerBasis hxbI).equivOfMinpoly
        (IntermediateField.adjoin.powerBasis ((Algebra.IsAlgebraic.isAlgebraic (R :=
          F) r).isIntegral))
        (by
          have h1 : minpoly F (IntermediateField.adjoin.powerBasis hxbI).gen =
              minpoly F (x : Qbar) := by
            rw [IntermediateField.adjoin.powerBasis_gen]
            exact (minpoly.algHom_eq (IntermediateField.val _)
              (IntermediateField.val _).injective _).symm
          have h2 : minpoly F (IntermediateField.adjoin.powerBasis
              ((Algebra.IsAlgebraic.isAlgebraic (R := F) r).isIntegral)).gen = minpoly F r := by
            rw [IntermediateField.adjoin.powerBasis_gen]
            exact (minpoly.algHom_eq (IntermediateField.val _)
              (IntermediateField.val _).injective _).symm
          rw [h1, h2, hmeq])
    have : FiniteDimensional F (IntermediateField.adjoin F ({(x : Qbar)} : Set Qbar)) :=
      IntermediateField.adjoin.finiteDimensional hxbI
    obtain ⟨f, hf⟩ := exists_qbar_aut_extending ((IntermediateField.val _).comp eAd.toAlgHom)
    have hfx : f (x : Qbar) = r := by
      have := hf (IntermediateField.AdjoinSimple.gen F (x : Qbar))
      have he : (eAd (IntermediateField.AdjoinSimple.gen F (x : Qbar)) : Qbar) = r := by
        change (eAd (IntermediateField.adjoin.powerBasis hxbI).gen : Qbar) = r
        simpa [eAd] using congrArg Subtype.val ((IntermediateField.adjoin.powerBasis
          hxbI).equivOfMinpoly_gen (IntermediateField.adjoin.powerBasis
          ((Algebra.IsAlgebraic.isAlgebraic (R := F) r).isIntegral)) _)
      exact this.trans he
    have hrmem : r ∈ ncl F E := ncl_map_le F E f ⟨(x : Qbar), x.2, hfx⟩
    rw [Multiset.mem_toFinset, Multiset.mem_map]
    refine ⟨⟨r, hrmem⟩, (mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hxI))).mpr ?_, rfl⟩
    apply (IntermediateField.val (ncl F E)).injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map]
    have hc : (IntermediateField.val (ncl F E)).toRingHom.comp (algebraMap F (ncl F E)) =
        algebraMap F Qbar := by ext y; rfl
    rw [hc, eval_map, ← aeval_def, ← hmx]; exact hr0
  have hsep : (minpoly F x).Separable := (minpoly.irreducible hxI).separable
  have hnd1 : ((minpoly F x).map (algebraMap F Qbar)).roots.Nodup :=
    Polynomial.nodup_roots hsep.map
  have hle_card : ((minpoly F x).map (algebraMap F Qbar)).roots.card ≤
      ((minpoly F x).map (algebraMap F (ncl F E))).roots.card :=
    calc ((minpoly F x).map (algebraMap F Qbar)).roots.card
        = ((minpoly F x).map (algebraMap F Qbar)).roots.toFinset.card :=
          (Multiset.toFinset_card_of_nodup hnd1).symm
      _ ≤ (((minpoly F x).map (algebraMap F (ncl F E))).roots.map _).toFinset.card :=
          Finset.card_le_card hsub
      _ ≤ (((minpoly F x).map (algebraMap F (ncl F E))).roots.map _).card :=
          Multiset.toFinset_card_le _
      _ = ((minpoly F x).map (algebraMap F (ncl F E))).roots.card := Multiset.card_map _ _
  have hge_card := Polynomial.card_roots' ((minpoly F x).map (algebraMap F (ncl F E)))
  rw [Polynomial.natDegree_map] at hsp hge_card ⊢
  omega

private lemma unram_normalClosure (p : ℕ) (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]
    {E : IntermediateField F Qbar} (hE : IsUnramifiedOutside p F E) :
    IsUnramifiedOutside p F (ncl F E) := by
  have : FiniteDimensional F E := hE.1
  let M : IntermediateField F Qbar := ncl F E
  have : FiniteDimensional F M := fd_ncl F E
  have : Normal F M := normal_ncl F E
  have : IsGalois F M := IsGalois.mk
  have : NumberField F := ⟨⟩
  have : NumberField M := { to_finiteDimensional := Module.Finite.trans F M }
  refine ⟨inferInstance, fun Q hQp hQ0 hp => ?_⟩
  rw [← card_inertia_gal F M Q hQp hQ0]
  have hbot : Q.inertia Gal(M/F) = ⊥ := by
    rw [eq_bot_iff]; intro g hg
    have hleK : M ≤ fixedSubfield M g := by
      refine iSup_le fun σ : E →ₐ[F] Qbar => ?_
      have hσM : σ.fieldRange ≤ M := le_iSup (fun τ : E →ₐ[F] Qbar => τ.fieldRange) σ
      let eσ : E ≃ₐ[F] σ.fieldRange := AlgEquiv.ofInjectiveField σ
      have : FiniteDimensional F σ.fieldRange := LinearEquiv.finiteDimensional eσ.toLinearEquiv
      have hσU : IsUnramifiedOutside p F σ.fieldRange :=
        unram_of_ringEquiv p F (RingEquiv.refl F) eσ.toRingEquiv (fun x => eσ.commutes x) hE
      exact fun z hz =>
        ⟨hσM hz, inertia_fixes_unram_tower p F hσM hσU Q hQp hQ0 hp g hg ⟨z, hσM hz⟩ hz⟩
    exact AlgEquiv.ext fun x => (hleK x.2).2
  rw [hbot]; simp

private lemma unram_sup (p : ℕ) (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]
    {E₁ E₂ : IntermediateField F Qbar}
    (h₁ : IsUnramifiedOutside p F E₁) (h₂ : IsUnramifiedOutside p F E₂) :
    IsUnramifiedOutside p F (E₁ ⊔ E₂) := by
  have : FiniteDimensional F E₁ := h₁.1
  have : FiniteDimensional F E₂ := h₂.1
  have hN₁ := unram_normalClosure p F h₁
  have hN₂ := unram_normalClosure p F h₂
  have : FiniteDimensional F (ncl F E₁) := hN₁.1
  have : FiniteDimensional F (ncl F E₂) := hN₂.1
  let M : IntermediateField F Qbar := ncl F (ncl F E₁ ⊔ ncl F E₂)
  have : FiniteDimensional F M := fd_ncl F _
  have : Normal F M := normal_ncl F _
  have : IsGalois F M := IsGalois.mk
  have h1M : ncl F E₁ ≤ M := le_sup_left.trans (le_ncl F _)
  have h2M : ncl F E₂ ≤ M := le_sup_right.trans (le_ncl F _)
  have : NumberField F := ⟨⟩
  have : NumberField M := { to_finiteDimensional := Module.Finite.trans F M }
  have hM : IsUnramifiedOutside p F M := by
    refine ⟨inferInstance, fun Q hQp hQ0 hp => ?_⟩
    rw [← card_inertia_gal F M Q hQp hQ0]
    have hbot : Q.inertia Gal(M/F) = ⊥ := by
      rw [eq_bot_iff]; intro g hg
      have h12 : ncl F E₁ ⊔ ncl F E₂ ≤ fixedSubfield M g := sup_le
        (fun z hz => ⟨h1M hz, inertia_fixes_unram_tower p F h1M hN₁
          Q hQp hQ0 hp g hg ⟨z, h1M hz⟩ hz⟩)
        (fun z hz => ⟨h2M hz, inertia_fixes_unram_tower p F h2M hN₂
          Q hQp hQ0 hp g hg ⟨z, h2M hz⟩ hz⟩)
      have hleG : M ≤ fixedSubfield M g := iSup_le fun σ => by
        obtain ⟨f, hf⟩ := exists_qbar_aut_extending σ
        rintro _ ⟨w, rfl⟩
        have hfw : σ w = f (w : Qbar) := (hf w).symm
        change σ w ∈ fixedSubfield M g; rw [hfw]
        have hmap : ncl F E₁ ⊔ ncl F E₂ ≤ (ncl F E₁ ⊔ ncl F E₂).comap f := sup_le
          (fun u hu => (le_sup_left : ncl F E₁ ≤ ncl F E₁ ⊔ ncl F E₂)
            (ncl_map_le F E₁ f ⟨u, hu, rfl⟩))
          (fun u hu => (le_sup_right : ncl F E₂ ≤ ncl F E₁ ⊔ ncl F E₂)
            (ncl_map_le F E₂ f ⟨u, hu, rfl⟩))
        exact h12 (hmap w.2)
      exact AlgEquiv.ext fun x => (hleG x.2).2
    rw [hbot]; simp
  exact unram_of_le p F
    (sup_le ((le_ncl F E₁).trans h1M)
            ((le_ncl F E₂).trans h2M)) hM

private lemma unram_bot (p : ℕ) (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] :
    IsUnramifiedOutside p F (⊥ : IntermediateField F Qbar) := by
  let e : F ≃ₐ[F] (⊥ : IntermediateField F Qbar) := (IntermediateField.botEquiv F Qbar).symm
  have : NumberField F := ⟨⟩
  have : NumberField (⊥ : IntermediateField F Qbar) :=
    { to_finiteDimensional := Module.Finite.trans F (⊥ : IntermediateField F Qbar) }
  refine ⟨inferInstance, fun Q hQp hQ0 _ => ?_⟩
  let rE := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  have hmap : Ideal.map (algebraMap (NumberField.RingOfIntegers F)
      (NumberField.RingOfIntegers (⊥ : IntermediateField F Qbar)))
      (Q.under (NumberField.RingOfIntegers F)) = Q := by
    have halg : algebraMap (NumberField.RingOfIntegers F)
        (NumberField.RingOfIntegers (⊥ : IntermediateField F Qbar)) = rE.toRingHom := by
      ext x; rfl
    rw [Ideal.under_def, halg]
    exact Ideal.map_comap_of_surjective _ rE.surjective Q
  refine ramif_eq_one_of_not_le_sq Q hQp hQ0 fun hle2 => ?_
  rw [hmap] at hle2
  have heq : Q * Q = Q * ⊤ := by
    rw [← sq, Ideal.mul_top]; exact le_antisymm (Ideal.pow_le_self (by norm_num)) hle2
  exact hQp.ne_top (mul_left_cancel₀ hQ0 heq)

private lemma poly_sub_div_X_sub {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (g : R[X]) (γ : S) :
    ∃ q : (Algebra.adjoin R ({γ} : Set S))[X],
      g.map (algebraMap R S) - C (aeval γ g) =
        (X - C γ) * q.map (Subalgebra.val (Algebra.adjoin R ({γ} : Set S))).toRingHom := by
  induction g using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁, hq₁⟩
    rcases ih₂ with ⟨q₂, hq₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    rw [Polynomial.map_add, map_add, C_add, add_sub_add_comm, hq₁, hq₂,
      Polynomial.map_add, mul_add]
  | monomial n r =>
    let γA : Algebra.adjoin R ({γ} : Set S) := ⟨γ, Algebra.self_mem_adjoin_singleton R γ⟩
    refine ⟨C (algebraMap R _ r) * ∑ i ∈ Finset.range n, C (γA ^ (n - 1 - i)) * X ^ i, ?_⟩
    have hpow : ∀ m : ℕ, (X : S[X]) ^ m - C (γ ^ m) =
        (X - C γ) * ∑ i ∈ Finset.range m, C (γ ^ (m - 1 - i)) * X ^ i := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, C_1, one_mul,
          mul_add]
        have hidx : ∑ i ∈ Finset.range m, C (γ ^ (m - i)) * (X : S[X]) ^ i =
            C γ * ∑ i ∈ Finset.range m, C (γ ^ (m - 1 - i)) * X ^ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
          have him : i < m := Finset.mem_range.mp hi
          have he : m - i = (m - 1 - i) + 1 := by omega
          rw [he, pow_succ', C_mul, mul_assoc]
        rw [hidx]; symm
        calc (X - C γ) * (C γ * ∑ i ∈ Finset.range m,
          C (γ ^ (m - 1 - i)) * X ^ i) + (X - C γ) * X ^ m
            = C γ * ((X - C γ) * ∑ i ∈ Finset.range m,
              C (γ ^ (m - 1 - i)) * X ^ i) + (X - C γ) * X ^ m := by ring
          _ = C γ * (X ^ m - C (γ ^ m)) + (X - C γ) * X ^ m := by rw [ih]
          _ = X ^ (m + 1) - C (γ ^ (m + 1)) := by simp only [pow_succ', C_mul]; ring
    have hlhs : (monomial n r).map (algebraMap R S) - C (aeval γ (monomial n r)) =
        C (algebraMap R S r) * (X ^ n - C (γ ^ n)) := by
      rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial, C_mul, mul_sub]
    have hrhs : (C (algebraMap R (Algebra.adjoin R ({γ} : Set S)) r) *
        ∑ i ∈ Finset.range n, C (γA ^ (n - 1 - i)) * X ^ i).map
          (Subalgebra.val (Algebra.adjoin R ({γ} : Set S))).toRingHom =
        C (algebraMap R S r) * ∑ i ∈ Finset.range n, C (γ ^ (n - 1 - i)) * X ^ i := by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]; rfl
    rw [hlhs, hrhs, hpow n]; ring

private lemma unram_at_prime_of_conductor (p : ℕ) (F : IntermediateField ℚ Qbar)
    [FiniteDimensional ℚ F] [NumberField F] {E : Type*} [Field E] [NumberField E] [Algebra F E]
    {k r : ℕ} {a b : NumberField.RingOfIntegers F} (hab : a * b = (p : _) ^ r) (hpk : 0 < p ^ k)
    {γO : NumberField.RingOfIntegers E} (hγO_pow : γO ^ (p ^ k) = algebraMap _ _ a)
    {g hpol : (NumberField.RingOfIntegers F)[X]} (_hgm : g.Monic) (hhpol : X ^ (p ^ k) - C a =
      g * hpol)
    (hcond : ∀ y : NumberField.RingOfIntegers E,
      ∃ s : (NumberField.RingOfIntegers F)[X],
        aeval γO s = (p : NumberField.RingOfIntegers E) ^ (k + r) * y)
    (Q : Ideal (NumberField.RingOfIntegers E)) (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (hpQ : (p : NumberField.RingOfIntegers E) ∉ Q)
    (hg0 : aeval γO g = 0) :
    Q.ramificationIdx (NumberField.RingOfIntegers F) = 1 := by
  have hQm : Q.IsMaximal := hQp.isMaximal hQ0
  let P := Q.under (NumberField.RingOfIntegers F)
  have : Q.IsPrime := hQp
  have : P.IsPrime := Ideal.comap_isPrime _ Q
  have hP0 : P ≠ ⊥ := under_ne_bot Q hQp hQ0
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have hpP : (p : NumberField.RingOfIntegers F) ∉ P := fun hm => hpQ (by simpa [P] using hm)
  have haP : a ∉ P := fun hm =>
    hpP (Ideal.IsPrime.mem_of_pow_mem inferInstance r (hab ▸ Ideal.mul_mem_right b P hm))
  refine ramif_eq_one_of_not_le_sq Q hQp hQ0 fun hle2 => ?_
  have : Q.IsMaximal := hQm
  let mkP := Ideal.Quotient.mk P
  let mkQ := Ideal.Quotient.mk Q
  let algPQ : Algebra (NumberField.RingOfIntegers F ⧸ P) (NumberField.RingOfIntegers E ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_rfl : P ≤ Ideal.comap (algebraMap _ _) Q)
  let φPQ : (NumberField.RingOfIntegers F ⧸ P) →+* (NumberField.RingOfIntegers E ⧸ Q) :=
    Ideal.Quotient.lift P (mkQ.comp (algebraMap _ _))
      (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hpoly_mod : ∀ u : (NumberField.RingOfIntegers F)[X],
      u.map mkP = 0 → aeval γO u ∈ Ideal.map (algebraMap _ _) P := by
    intro u hu
    rw [aeval_eq_sum_range]
    refine Ideal.sum_mem _ fun i _ => ?_
    have hc : u.coeff i ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (by
      simpa using congrArg (fun w => w.coeff i) hu)
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hc)
  have hcancel_Q2 : ∀ x v : NumberField.RingOfIntegers E, v ∉ Q → x * v ∈ Q ^ 2 → x ∈ Q ^ 2 := by
    intro x v hv hxv
    have htop : Q ⊔ Ideal.span {v} = ⊤ := by
      by_contra hne
      have heq : Q = Q ⊔ Ideal.span {v} := hQm.eq_of_le hne le_sup_left
      exact hv (heq.symm ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self v))
    have hcop : IsCoprime Q (Ideal.span {v}) := Ideal.isCoprime_iff_sup_eq.mpr htop
    rcases Ideal.isCoprime_iff_exists.mp hcop.pow_left with ⟨u₁, hu₁, u₂, hu₂, h1⟩
    rcases Ideal.mem_span_singleton.mp hu₂ with ⟨w, rfl⟩
    have := congrArg (x * ·) h1
    rw [mul_one, mul_add] at this
    rw [← this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ x hu₁)
      (by have : x * (v * w) = (x * v) * w := by ring
          rw [this]; exact Ideal.mul_mem_right w _ hxv)
  let gbar := g.map mkP
  let γbar : NumberField.RingOfIntegers E ⧸ Q := mkQ γO
  have heval_mod : ∀ u : (NumberField.RingOfIntegers F)[X],
      eval₂ φPQ γbar (u.map mkP) = mkQ (aeval γO u) := fun u => by
    rw [eval₂_map]
    have hcomp : φPQ.comp mkP = mkQ.comp (algebraMap _ _) := by ext x; rfl
    rw [hcomp, aeval_def, ← hom_eval₂]
  have hgbar0 : eval₂ φPQ γbar gbar = 0 := by
    rw [heval_mod, hg0, map_zero]
  let _ : Field (NumberField.RingOfIntegers F ⧸ P) := Ideal.Quotient.field P
  let _ := algPQ
  have hφeq : ∀ u : (NumberField.RingOfIntegers F ⧸ P)[X], aeval γbar u = eval₂ φPQ γbar u :=
    fun _ => rfl
  let qbar : (NumberField.RingOfIntegers F ⧸ P)[X] :=
    minpoly (NumberField.RingOfIntegers F ⧸ P) γbar
  have hqdvd : qbar ∣ gbar :=
    minpoly.dvd (NumberField.RingOfIntegers F ⧸ P) γbar (by rw [hφeq]; exact hgbar0)
  rcases hqdvd with ⟨rbar, hrbar⟩
  have hrbar_ne : eval₂ φPQ γbar rbar ≠ 0 := by
    intro hr0
    have hq2 : qbar * qbar ∣ (X ^ (p ^ k) - C a).map mkP := by
      rcases minpoly.dvd (NumberField.RingOfIntegers F ⧸ P) γbar (by rw [hφeq]; exact hr0) with
        ⟨w, rfl⟩
      exact ⟨w * hpol.map mkP, by
        rw [hhpol, Polynomial.map_mul]; change gbar * _ =
        _; rw [hrbar]; change qbar * (qbar * w) * _ = _; ring⟩
    rcases hq2 with ⟨w, hw⟩
    have hdw := congrArg (fun P => eval₂ φPQ γbar (derivative P)) hw
    have hq0 : eval₂ φPQ γbar qbar = 0 := by rw [← hφeq]; exact minpoly.aeval _ γbar
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul,
      eval₂_add, eval₂_mul, hq0, zero_mul, mul_zero, add_zero, eval₂_X_pow] at hdw
    let _ : Field (NumberField.RingOfIntegers E ⧸ Q) := Ideal.Quotient.field Q
    have hpk_ne : eval₂ φPQ γbar (C ((p ^ k : ℕ) : NumberField.RingOfIntegers F ⧸ P)) ≠ 0 := by
      rw [eval₂_C, map_natCast, Nat.cast_pow]
      exact pow_ne_zero k fun h0 => hpQ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hγbar0 : γbar = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hdw).resolve_left hpk_ne)
    have ha0 : mkQ (algebraMap _ _ a) = 0 := by
      rw [← hγO_pow, map_pow]; exact (congrArg (· ^ (p ^ k)) hγbar0).trans (zero_pow hpk.ne')
    exact haP (show algebraMap _ _ a ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp ha0)
  obtain ⟨q₀, hq₀⟩ := Polynomial.map_surjective mkP Ideal.Quotient.mk_surjective qbar
  obtain ⟨r₀, hr₀⟩ := Polynomial.map_surjective mkP Ideal.Quotient.mk_surjective rbar
  have hr₀_not : aeval γO r₀ ∉ Q := fun hm =>
    hrbar_ne (by rw [← hr₀, heval_mod]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have hqr_in : aeval γO q₀ * aeval γO r₀ ∈ Q ^ 2 := by
    have hdiff : aeval γO (g - q₀ * r₀) ∈ Q ^ 2 := hle2 (hpoly_mod _ (by
      rw [Polynomial.map_sub, Polynomial.map_mul, hq₀, hr₀]; exact sub_eq_zero.mpr hrbar))
    rw [map_sub, map_mul, hg0, zero_sub] at hdiff
    exact (Q ^ 2).neg_mem_iff.mp hdiff
  have hq₀_in : aeval γO q₀ ∈ Q ^ 2 := hcancel_Q2 _ _ hr₀_not hqr_in
  have hQne : ¬ (Q ≤ Q ^ 2) := fun hle => by
    have heq : Q * Q = Q * ⊤ := by
      rw [← sq, Ideal.mul_top]; exact le_antisymm (Ideal.pow_le_self (by norm_num)) hle
    exact hQp.ne_top (mul_left_cancel₀ hQ0 heq)
  obtain ⟨z, hzQ, hzQ2⟩ : ∃ z ∈ Q, z ∉ Q ^ 2 := by
    exact Set.not_subset.mp hQne
  obtain ⟨s, hs⟩ := hcond z
  have hsQ : eval₂ φPQ γbar (s.map mkP) = 0 := by
    rw [heval_mod, hs]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ hzQ)
  rcases minpoly.dvd (NumberField.RingOfIntegers F ⧸ P) γbar (by rw [hφeq]; exact hsQ) with
    ⟨tbar, htbar⟩
  obtain ⟨t₀, ht₀⟩ := Polynomial.map_surjective mkP Ideal.Quotient.mk_surjective tbar
  have hs_in : aeval γO s ∈ Q ^ 2 := by
    have hdiff : aeval γO (s - q₀ * t₀) ∈ Q ^ 2 := hle2 (hpoly_mod _ (by
      rw [Polynomial.map_sub, Polynomial.map_mul, hq₀, ht₀]; exact sub_eq_zero.mpr htbar))
    have : aeval γO s = aeval γO (s - q₀ * t₀) + aeval γO q₀ * aeval γO t₀ := by
      rw [map_sub, map_mul]; ring
    rw [this]
    exact Ideal.add_mem _ hdiff (Ideal.mul_mem_right _ _ hq₀_in)
  rw [hs, mul_comm] at hs_in
  exact hzQ2 (hcancel_Q2 z _ (fun hm => hpQ (hQp.mem_of_pow_mem _ hm)) hs_in)

private lemma unram_adjoin_prime_pow_root (p : ℕ) (hp : p.Prime)
    (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]
    {k r : ℕ} {a b : NumberField.RingOfIntegers F} (hab : a * b = (p : _) ^ r)
    {γ : Qbar} (hγ : γ ^ (p ^ k) = ((a : F) : Qbar)) :
    IsUnramifiedOutside p F (IntermediateField.adjoin F ({γ} : Set Qbar)) := by
  have : NumberField F := ⟨⟩
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hγ_intF : IsIntegral (NumberField.RingOfIntegers F) γ :=
    ⟨X ^ (p ^ k) - C a, monic_X_pow_sub_C a hpk.ne', by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, hγ]
      exact sub_self _⟩
  have hγ_intZ : IsIntegral ℤ γ :=
    isIntegral_trans (R := ℤ) (A := NumberField.RingOfIntegers F) γ hγ_intF
  have hγ_intK : IsIntegral F γ :=
    ⟨X ^ (p ^ k) - C (a : F), monic_X_pow_sub_C _ hpk.ne', by simp [hγ]⟩
  let E : IntermediateField F Qbar := IntermediateField.adjoin F ({γ} : Set Qbar)
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hγ_intK
  have : NumberField E := { to_finiteDimensional := Module.Finite.trans F E }
  let γE : E := IntermediateField.AdjoinSimple.gen F γ
  let γO : NumberField.RingOfIntegers E := ⟨γE, by
    change IsIntegral ℤ γE
    rcases hγ_intZ with ⟨f, hfm, hf0⟩
    refine ⟨f, hfm, Subtype.ext ?_⟩
    change (algebraMap E Qbar) (eval₂ (algebraMap ℤ E) γE f) = 0
    rw [← hf0, Polynomial.hom_eval₂]
    rfl⟩
  have hγO_pow : γO ^ (p ^ k) = algebraMap _ _ a := by
    apply Subtype.ext; apply Subtype.ext
    change γ ^ (p ^ k) = ((a : F) : Qbar); exact hγ
  have hγO_int : IsIntegral (NumberField.RingOfIntegers F) γO :=
    ⟨X ^ (p ^ k) - C a, monic_X_pow_sub_C a hpk.ne', by simp [hγO_pow]⟩
  let g : (NumberField.RingOfIntegers F)[X] := minpoly (NumberField.RingOfIntegers F) γO
  have hgm : g.Monic := minpoly.monic hγO_int
  have hgF : minpoly F γE = g.map (algebraMap (NumberField.RingOfIntegers F) F) := by
    exact minpoly.isIntegrallyClosed_eq_field_fractions F E hγO_int
  have hgdvd : g ∣ X ^ (p ^ k) - C a :=
    minpoly.isIntegrallyClosed_dvd hγO_int (by simp [aeval_def, hγO_pow])
  rcases hgdvd with ⟨hpol, hhpol⟩
  have heuler : ∀ y : NumberField.RingOfIntegers E,
      aeval γO (derivative g) * y ∈
        Algebra.adjoin (NumberField.RingOfIntegers F) ({γO} : Set _) := by
    obtain ⟨qA, hqA⟩ := poly_sub_div_X_sub g γO
    have hg0 : aeval γO g = 0 := minpoly.aeval _ _
    rw [hg0, C_0, sub_zero] at hqA
    have hderiv_eval : (qA.map (Subalgebra.val _).toRingHom).eval γO =
        aeval γO (derivative g) := by
      have hd := congrArg derivative hqA
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        Polynomial.derivative_map] at hd
      have he := congrArg (Polynomial.eval γO) hd
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at he
      rw [← he, aeval_def, eval_map]
    intro y
    let tpoly : (NumberField.RingOfIntegers F)[X] :=
      ∑ i ∈ Finset.range (qA.natDegree + 1),
        C (⟨Algebra.trace F E (((qA.coeff i : NumberField.RingOfIntegers E) : E) * (y : E)),
            Algebra.isIntegral_trace (R := ℤ)
              (NumberField.RingOfIntegers.isIntegral_coe
                ((qA.coeff i : NumberField.RingOfIntegers E) * y))⟩ :
          NumberField.RingOfIntegers F) * X ^ i
    have heqE : ((aeval γO tpoly : NumberField.RingOfIntegers E) : E) =
        ((aeval γO (derivative g) * y : NumberField.RingOfIntegers E) : E) := by
      apply (algebraMap E Qbar).injective
      let ι₀ : E →ₐ[F] Qbar := IsScalarTower.toAlgHom F E Qbar
      have htr : ∀ z : E, algebraMap F Qbar (Algebra.trace F E z) =
          ∑ σ : E →ₐ[F] Qbar, σ z := fun z =>
        trace_eq_sum_embeddings Qbar
      have hlhs : algebraMap E Qbar ((aeval γO tpoly : NumberField.RingOfIntegers E) : E) =
          ∑ σ : E →ₐ[F] Qbar, σ (y : E) *
            ∑ i ∈ Finset.range (qA.natDegree + 1),
              σ ((qA.coeff i : NumberField.RingOfIntegers E) : E) * γ ^ i := by
        simp only [tpoly, map_sum]
        trans ∑ i ∈ Finset.range (qA.natDegree + 1),
            (∑ σ : E →ₐ[F] Qbar, σ (((qA.coeff i : NumberField.RingOfIntegers E) : E) * (y : E))) *
              γ ^ i
        · refine Finset.sum_congr rfl fun i _ => ?_
          let u : NumberField.RingOfIntegers F :=
            ⟨Algebra.trace F E (((qA.coeff i : NumberField.RingOfIntegers E) : E) * (y : E)),
              Algebra.isIntegral_trace
                ((NumberField.RingOfIntegers.isIntegral_coe _).mul
                  (NumberField.RingOfIntegers.isIntegral_coe y))⟩
          have hval : aeval γO (C u * X ^ i) =
              algebraMap (NumberField.RingOfIntegers F) (NumberField.RingOfIntegers E) u *
                γO ^ i := by rw [map_mul, aeval_C, map_pow, aeval_X]
          have h1 := congrArg (fun z : NumberField.RingOfIntegers E =>
            algebraMap E Qbar (z : E)) hval
          have hcoe : (((algebraMap (NumberField.RingOfIntegers F) (NumberField.RingOfIntegers E)
            u *
              γO ^ i : NumberField.RingOfIntegers E) : E) : Qbar) =
              algebraMap F Qbar (u : F) * γ ^ i := rfl
          exact h1.trans (hcoe.trans (congrArg (· * γ ^ i)
            (htr (((qA.coeff i : NumberField.RingOfIntegers E) : E) * (y : E)))))
        · simp_rw [Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlhs, Finset.sum_eq_single ι₀]
      · have hsum0 : ∑ i ∈ Finset.range (qA.natDegree + 1),
            ι₀ ((qA.coeff i : NumberField.RingOfIntegers E) : E) * γ ^ i =
            algebraMap E Qbar ((aeval γO (derivative g) : NumberField.RingOfIntegers E) : E) := by
          rw [← hderiv_eval, eval_eq_sum_range' (lt_of_le_of_lt
            natDegree_map_le (Nat.lt_succ_self _))]
          simp only [coeff_map, map_sum, map_mul, map_pow]
          rfl
        rw [hsum0]; simp only [map_mul]; change ι₀ (y : E) * _ = _ * ι₀ (y : E); ring
      · intro σ _ hσ
        have hγne : γ ≠ σ γE := by
          intro heq
          apply hσ
          exact (IntermediateField.adjoin.powerBasis hγ_intK).algHom_ext
            (by rw [IntermediateField.adjoin.powerBasis_gen]; exact heq.symm)
        have hprod : (γ - σ γE) * ∑ i ∈ Finset.range (qA.natDegree + 1),
            σ ((qA.coeff i : NumberField.RingOfIntegers E) : E) * γ ^ i = 0 := by
          let fOE : NumberField.RingOfIntegers E →+* Qbar :=
            σ.toRingHom.comp (algebraMap (NumberField.RingOfIntegers E) E)
          have hmap := congrArg (fun P => Polynomial.eval γ (P.map fOE)) hqA
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            eval_mul, eval_sub, eval_X, eval_C] at hmap
          have hl0 : Polynomial.eval γ ((g.map (algebraMap _ _)).map fOE) = 0 := by
            rw [Polynomial.map_map]
            have hcomp : fOE.comp (algebraMap (NumberField.RingOfIntegers F)
                (NumberField.RingOfIntegers E)) =
                (algebraMap F Qbar).comp (algebraMap (NumberField.RingOfIntegers F) F) := by
              ext x; exact σ.commutes x.1
            rw [hcomp, ← Polynomial.map_map, ← hgF]
            have h0 : ι₀.toRingHom (eval₂ (algebraMap F E) γE (minpoly F γE)) = 0 := by
              change ι₀ (aeval γE (minpoly F γE)) = 0
              rw [minpoly.aeval, map_zero]
            rw [Polynomial.hom_eval₂] at h0
            rw [eval_map]
            have hcomp2 : ι₀.toRingHom.comp (algebraMap F E) = algebraMap F Qbar := by
              ext x; rfl
            rw [hcomp2] at h0; exact h0
          rw [hl0] at hmap
          rw [hmap]; congr 1
          rw [Polynomial.map_map, eval_eq_sum_range' (lt_of_le_of_lt
            natDegree_map_le (Nat.lt_succ_self _))]
          refine Finset.sum_congr rfl fun i _ => by rw [coeff_map]; rfl
        rw [(mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hγne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ ι₀) h
    have heqO : aeval γO tpoly = aeval γO (derivative g) * y := Subtype.ext heqE
    rw [← heqO, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨tpoly, rfl⟩
  have hcond : ∀ y : NumberField.RingOfIntegers E,
      ∃ s : (NumberField.RingOfIntegers F)[X],
        aeval γO s = (p : NumberField.RingOfIntegers E) ^ (k + r) * y := by
    have hd := congrArg (fun P => aeval γO (derivative P)) hhpol
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      derivative_mul, map_add, map_mul, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at hd
    have hpkr : (p : NumberField.RingOfIntegers E) ^ (k + r) =
        aeval γO (derivative g) * (aeval γO hpol * γO * algebraMap _ _ b) := by
      have h1 : p ^ k - 1 + 1 = p ^ k := Nat.sub_add_cancel hpk
      calc (p : NumberField.RingOfIntegers E) ^ (k + r)
          = (p : _) ^ k * algebraMap _ _ ((p : NumberField.RingOfIntegers F) ^ r) := by
            rw [pow_add, map_pow, map_natCast]
        _ = (p : _) ^ k * (γO ^ (p ^ k) * algebraMap _ _ b) := by
            rw [← hab, map_mul, hγO_pow]
        _ = ((p : _) ^ k * γO ^ (p ^ k - 1)) * (γO * algebraMap _ _ b) := by
            conv_lhs => rw [← h1, pow_succ]
            ring
        _ = (aeval γO (derivative g) * aeval γO hpol) * (γO * algebraMap _ _ b) := by
            have hd' : (p : NumberField.RingOfIntegers E) ^ k * γO ^ (p ^ k - 1) =
                aeval γO (derivative g) * aeval γO hpol := by
              rw [aeval_C, map_natCast, Nat.cast_pow, map_pow, aeval_X] at hd
              exact hd
            rw [hd']
        _ = aeval γO (derivative g) * (aeval γO hpol * γO * algebraMap _ _ b) := by ring
    intro y
    have hmem := heuler (aeval γO hpol * γO * algebraMap _ _ b * y)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    rcases hmem with ⟨s, hs⟩
    exact ⟨s, hs.trans (by rw [hpkr]; ring)⟩
  exact ⟨inferInstance, fun Q hQp hQ0 hpQ =>
    unram_at_prime_of_conductor p F hab hpk hγO_pow hgm hhpol hcond Q hQp hQ0 hpQ (minpoly.aeval _
      _)⟩

private lemma exists_root_of_monic {P : ℚ[X]} (hP : 0 < P.natDegree) :
    ∃ z : Qbar, aeval z P = 0 := by
  have hdeg : (P.map (algebraMap ℚ Qbar)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ Qbar).injective]
    exact ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hP)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨z, by rw [aeval_def, ← eval_map]; exact hz⟩

private noncomputable abbrev cmKplus : IntermediateField ℚ Qbar := ⊥

private lemma natDeg_X_sq_add_two_pos : 0 < (X ^ 2 + C 2 : ℚ[X]).natDegree := by
  have h : (X ^ 2 + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  omega

private noncomputable def theta : Qbar :=
  Classical.choose (exists_root_of_monic natDeg_X_sq_add_two_pos)

private lemma theta_sq : theta ^ 2 = -2 := by
  have h : aeval theta (X ^ 2 + C 2 : ℚ[X]) = 0 :=
    Classical.choose_spec (exists_root_of_monic natDeg_X_sq_add_two_pos)
  simp only [map_add, map_pow, aeval_X, map_ofNat] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma rat_sq_ne_neg_two (q : ℚ) : q ^ 2 ≠ -2 := by
  intro h; have : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q; linarith

private lemma rat_sq_ne_six (q : ℚ) : q ^ 2 ≠ 6 := by
  intro h
  have hnum : (q.num : ℚ) ^ 2 = 6 * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 hd)] at h; exact h
  have hint : q.num ^ 2 = 6 * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have h2n : (2 : ℤ) ∣ q.num :=
    Int.prime_two.dvd_of_dvd_pow (⟨3 * (q.den : ℤ) ^ 2, by linarith⟩ : (2 : ℤ) ∣ q.num ^ 2)
  rcases h2n with ⟨m, hm⟩
  rw [hm] at hint
  have h2d : (2 : ℤ) ∣ (q.den : ℤ) :=
    Int.prime_two.dvd_of_dvd_pow (by
      have : 2 * m ^ 2 = 3 * (q.den : ℤ) ^ 2 := by linarith
      have hd3 : (2 : ℤ) ∣ 3 * (q.den : ℤ) ^ 2 := ⟨m ^ 2, by linarith⟩
      exact (Int.prime_two.dvd_mul.mp hd3).resolve_left (by omega))
  have h2dn : 2 ∣ q.den := Int.ofNat_dvd.mp h2d
  have h2nn : 2 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp ⟨m, hm⟩
  have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  have : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2nn h2dn
  omega

private lemma irred_of_deg_two_or_three {P : ℚ[X]} (hPm : P.Monic)
    (hd : P.natDegree = 2 ∨ P.natDegree = 3) (hnr : ∀ q : ℚ, P.eval q ≠ 0) : Irreducible P := by
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h => by simp [h] at hab; exact hPm.ne_zero hab
  have hb0 : b ≠ 0 := fun h => by simp [h] at hab; exact hPm.ne_zero hab
  have hsum : a.natDegree + b.natDegree = P.natDegree := by rw [hab, natDegree_mul ha0 hb0]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff.mpr ⟨a.coeff 0,
      isUnit_iff_ne_zero.mpr fun h0 => ha0 ((Polynomial.eq_C_of_natDegree_eq_zero ha).trans
        (by rw [h0, C_0])), (Polynomial.eq_C_of_natDegree_eq_zero ha).symm⟩)
  · by_cases hb : b.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff.mpr ⟨b.coeff 0,
        isUnit_iff_ne_zero.mpr fun h0 => hb0 ((Polynomial.eq_C_of_natDegree_eq_zero hb).trans
          (by rw [h0, C_0])), (Polynomial.eq_C_of_natDegree_eq_zero hb).symm⟩)
    · exfalso
      have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
      rcases h1 with h1 | h1
      · have hlc : a.coeff 1 ≠ 0 := by rw [← h1]; exact mt Polynomial.leadingCoeff_eq_zero.mp ha0
        have haeq : a = C (a.coeff 1) * X + C (a.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
        have hr : P.eval (-a.coeff 0 / a.coeff 1) = 0 := by
          rw [hab, eval_mul]
          have haev : a.eval (-a.coeff 0 / a.coeff 1) = 0 := by
            have := congrArg (eval (-a.coeff 0 / a.coeff 1)) haeq
            rw [eval_add, eval_mul, eval_X, eval_C, eval_C] at this
            rw [this]; field_simp; ring
          rw [haev, zero_mul]
        exact hnr _ hr
      · have hlc : b.coeff 1 ≠ 0 := by rw [← h1]; exact mt Polynomial.leadingCoeff_eq_zero.mp hb0
        have hbeq : b = C (b.coeff 1) * X + C (b.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
        have hr : P.eval (-b.coeff 0 / b.coeff 1) = 0 := by
          rw [hab, eval_mul]
          have hbev : b.eval (-b.coeff 0 / b.coeff 1) = 0 := by
            have := congrArg (eval (-b.coeff 0 / b.coeff 1)) hbeq
            rw [eval_add, eval_mul, eval_X, eval_C, eval_C] at this
            rw [this]; field_simp; ring
          rw [hbev, mul_zero]
        exact hnr _ hr

private lemma irred_X_sq_add_two : Irreducible (X ^ 2 + C 2 : ℚ[X]) :=
  irred_of_deg_two_or_three (Polynomial.monic_X_pow_add_C 2 (by norm_num))
    (Or.inl (by compute_degree!)) fun q hev => by
      simp only [eval_add, eval_pow, eval_X, eval_C] at hev
      exact rat_sq_ne_neg_two q (eq_neg_of_add_eq_zero_left hev)

private lemma theta_isIntegral : IsIntegral ℚ theta :=
  ⟨X ^ 2 + C 2, Polynomial.monic_X_pow_add_C 2 (by norm_num), by simp [theta_sq]⟩

private lemma minpoly_theta : minpoly ℚ theta = X ^ 2 + C 2 :=
  (minpoly.eq_of_irreducible_of_monic irred_X_sq_add_two
    (by simp [theta_sq]) (Polynomial.monic_X_pow_add_C 2 (by norm_num))).symm

private noncomputable def cmK : IntermediateField ℚ Qbar :=
  IntermediateField.adjoin ℚ ({theta} : Set Qbar)

private lemma fd_cmK : FiniteDimensional ℚ cmK :=
  IntermediateField.adjoin.finiteDimensional theta_isIntegral

private lemma finrank_cmK : Module.finrank ℚ cmK = 2 := by
  unfold cmK; rw [IntermediateField.adjoin.finrank theta_isIntegral, minpoly_theta]
  compute_degree!

private lemma cm_pair_holds :
    let _ : FiniteDimensional ℚ cmK := fd_cmK
    IsCMFieldPair cmK cmKplus := by
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  refine ⟨bot_le, ?_, ?_, ?_⟩
  · rw [NumberField.isTotallyReal_iff]
    intro v
    rcases v with ⟨_, ⟨φ, rfl⟩⟩
    refine ⟨φ, ?_, rfl⟩
    ext x
    obtain ⟨q, hq⟩ : ∃ q : ℚ, algebraMap ℚ cmKplus q = x :=
      ⟨(IntermediateField.botEquiv ℚ Qbar) x, by
        apply (IntermediateField.botEquiv ℚ Qbar).injective; simp⟩
    rw [← hq]
    change (starRingEnd ℂ) (φ (algebraMap ℚ cmKplus q)) = _
    simp only [eq_ratCast, map_ratCast]
  · rw [NumberField.isTotallyComplex_iff]
    intro v
    rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
    rintro ⟨φ, hreal, rfl⟩
    let θK : cmK := IntermediateField.AdjoinSimple.gen ℚ theta
    have hθsq : (φ θK) ^ 2 = -2 := by
      have : θK ^ 2 = -2 := Subtype.ext (by change theta ^ 2 = -2; exact theta_sq)
      rw [← map_pow, this, map_neg, map_ofNat]
    have hconj : (starRingEnd ℂ) (φ θK) = φ θK := RingHom.congr_fun hreal θK
    have him : (φ θK).im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hre : ((φ θK).re : ℂ) = φ θK := Complex.ext rfl him.symm
    have hresq : (φ θK).re ^ 2 = -2 := by
      have : (((φ θK).re ^ 2 : ℝ) : ℂ) = (-2 : ℂ) := by
        push_cast; rw [hre, hθsq]
      exact_mod_cast this
    linarith [sq_nonneg (φ θK).re]
  · rw [finrank_cmK]
    have h1 : Module.finrank ℚ cmKplus = 1 :=
      IntermediateField.finrank_bot
    omega

private lemma cmK_hom_theta (g : cmK →ₐ[ℚ] Qbar) :
    let θK : cmK := IntermediateField.AdjoinSimple.gen ℚ theta
    g θK = theta ∨ g θK = -theta := by
  intro θK
  have hsq : (g θK) ^ 2 = theta ^ 2 := by
    have : θK ^ 2 = -2 := Subtype.ext (by change theta ^ 2 = -2; exact theta_sq)
    rw [← map_pow, this, map_neg, map_ofNat, theta_sq]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

private lemma theta_ne_zero : theta ≠ 0 := by
  intro h; have := theta_sq; rw [h] at this; norm_num at this

private lemma one_sub_theta_ne_zero : (1 : Qbar) - theta ≠ 0 := by
  intro h
  have : theta = 1 := (sub_eq_zero.mp h).symm
  have hs := theta_sq; rw [this] at hs; norm_num at hs

private lemma one_add_theta_ne_zero : (1 : Qbar) + theta ≠ 0 := by
  intro h
  have : theta = -1 := eq_neg_of_add_eq_zero_right h
  have hs := theta_sq; rw [this] at hs; norm_num at hs

private noncomputable def alphaQ : Qbar := (1 + theta) / (1 - theta)

private lemma alphaQ_mem_cmK : alphaQ ∈ cmK :=
  cmK.div_mem (cmK.add_mem cmK.one_mem (IntermediateField.mem_adjoin_simple_self ℚ theta))
    (cmK.sub_mem cmK.one_mem (IntermediateField.mem_adjoin_simple_self ℚ theta))

private lemma alphaQ_ne_zero : alphaQ ≠ 0 :=
  div_ne_zero one_add_theta_ne_zero one_sub_theta_ne_zero

private lemma exists_cube_root (a : Qbar) : ∃ b : Qbar, b ^ 3 = a := by
  have hdeg : (X ^ 3 - C a : Qbar[X]).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num) a]; norm_num
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root _ hdeg
  rw [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hb
  exact ⟨b, hb⟩

private noncomputable def betaQ : Qbar := Classical.choose (exists_cube_root alphaQ)

private lemma betaQ_cubed : betaQ ^ 3 = alphaQ :=
  Classical.choose_spec (exists_cube_root alphaQ)

private lemma betaQ_ne_zero : betaQ ≠ 0 := fun h =>
  alphaQ_ne_zero (by rw [← betaQ_cubed, h]; norm_num)

private lemma betaQ_mem_KSigma : betaQ ∈ maxUnramifiedOutside 3 cmK := by
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  have : NumberField cmK := ⟨⟩
  let θK : cmK := ⟨theta, IntermediateField.mem_adjoin_simple_self ℚ theta⟩
  have hθint : IsIntegral ℤ θK :=
    ⟨X ^ 2 + C 2, Polynomial.monic_X_pow_add_C 2 (by norm_num), Subtype.ext (by
      simp only [eval₂_add, eval₂_X_pow, eval₂_C]; change theta ^ 2 + 2 = 0; rw [theta_sq]; ring)⟩
  let θO : NumberField.RingOfIntegers cmK := ⟨θK, hθint⟩
  let aO : NumberField.RingOfIntegers cmK := 3 * (1 - θO)
  let bO : NumberField.RingOfIntegers cmK := 1 + θO
  have hab : aO * bO = (3 : NumberField.RingOfIntegers cmK) ^ 2 := by
    apply Subtype.ext; apply Subtype.ext
    change (3 : Qbar) * (1 - theta) * (1 + theta) = 3 ^ 2
    have hmul : (1 - theta) * (1 + theta) = 3 := by
      calc (1 - theta) * (1 + theta) = 1 - theta ^ 2 := by ring
        _ = 3 := by rw [theta_sq]; norm_num
    rw [mul_assoc, hmul]; norm_num
  let γ : Qbar := (1 - theta) * betaQ
  have hγ : γ ^ (3 ^ 1) = ((aO : cmK) : Qbar) := by
    have hmul : (1 - theta) * (1 + theta) = 3 := by
      calc (1 - theta) * (1 + theta) = 1 - theta ^ 2 := by ring
        _ = 3 := by rw [theta_sq]; norm_num
    change ((1 - theta) * betaQ) ^ 3 = 3 * (1 - theta)
    rw [mul_pow, betaQ_cubed, alphaQ, pow_succ (1 - theta) 2, mul_assoc,
      mul_div_cancel₀ _ one_sub_theta_ne_zero, sq, mul_assoc, hmul, mul_comm]
  have hunr : IsUnramifiedOutside 3 cmK (IntermediateField.adjoin cmK ({γ} : Set Qbar)) :=
    unram_adjoin_prime_pow_root 3 Nat.prime_three cmK hab hγ
  have hγmem : γ ∈ sSup {E : IntermediateField cmK Qbar | IsUnramifiedOutside 3 cmK E} :=
    (le_sSup (s := {E : IntermediateField cmK Qbar | IsUnramifiedOutside 3 cmK E}) hunr)
      (IntermediateField.mem_adjoin_simple_self cmK γ)
  have h1mem : (1 - theta) ∈ sSup {E : IntermediateField cmK Qbar | IsUnramifiedOutside 3 cmK E} :=
    (sSup {E : IntermediateField cmK Qbar | IsUnramifiedOutside 3 cmK E}).algebraMap_mem
      ⟨1 - theta, cmK.sub_mem cmK.one_mem (IntermediateField.mem_adjoin_simple_self ℚ theta)⟩
  have hb : betaQ = γ / (1 - theta) := (mul_div_cancel_left₀ betaQ one_sub_theta_ne_zero).symm
  rw [hb]
  exact (sSup {E : IntermediateField cmK Qbar | IsUnramifiedOutside 3 cmK E}).div_mem hγmem h1mem

private lemma mu3_mem_KSigma {z : Qbar} {n : ℕ} (hz : z ^ (3 ^ n) = 1) :
    z ∈ maxUnramifiedOutside 3 cmK := by
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  have : NumberField cmK := ⟨⟩
  have hab : (1 : NumberField.RingOfIntegers cmK) * 1 = (3 : _) ^ 0 := by simp
  have hγ : z ^ (3 ^ n) = (((1 : NumberField.RingOfIntegers cmK) : cmK) : Qbar) := by
    simpa using hz
  have hunr := unram_adjoin_prime_pow_root 3 Nat.prime_three cmK hab hγ
  exact (le_sSup (s := {E : IntermediateField cmK Qbar | IsUnramifiedOutside 3 cmK E}) hunr)
    (IntermediateField.mem_adjoin_simple_self cmK z)

private lemma mem_KSigma_iff (x : Qbar) :
    x ∈ maxUnramifiedOutside 3 cmK ↔
      ∃ E : IntermediateField cmK Qbar, IsUnramifiedOutside 3 cmK E ∧ x ∈ E := by
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  constructor
  · intro hx
    let U : IntermediateField cmK Qbar :=
      { carrier := {z | ∃ E : IntermediateField cmK Qbar, IsUnramifiedOutside 3 cmK E ∧ z ∈ E}
        add_mem' := fun ⟨E₁, h₁, m₁⟩ ⟨E₂, h₂, m₂⟩ =>
          ⟨E₁ ⊔ E₂, unram_sup 3 cmK h₁ h₂, (E₁ ⊔ E₂).add_mem ((le_sup_left : E₁ ≤
            E₁ ⊔ E₂) m₁) ((le_sup_right : E₂ ≤ E₁ ⊔ E₂) m₂)⟩
        zero_mem' := ⟨⊥, unram_bot 3 cmK, (⊥ : IntermediateField cmK Qbar).zero_mem⟩
        mul_mem' := fun ⟨E₁, h₁, m₁⟩ ⟨E₂, h₂, m₂⟩ =>
          ⟨E₁ ⊔ E₂, unram_sup 3 cmK h₁ h₂, (E₁ ⊔ E₂).mul_mem ((le_sup_left : E₁ ≤
            E₁ ⊔ E₂) m₁) ((le_sup_right : E₂ ≤ E₁ ⊔ E₂) m₂)⟩
        one_mem' := ⟨⊥, unram_bot 3 cmK, (⊥ : IntermediateField cmK Qbar).one_mem⟩
        inv_mem' := fun {_} ⟨E, h, m⟩ => ⟨E, h, E.inv_mem m⟩
        algebraMap_mem' := fun r =>
          ⟨⊥, unram_bot 3 cmK, (⊥ : IntermediateField cmK Qbar).algebraMap_mem r⟩ }
    have hle : sSup {E : IntermediateField cmK Qbar | IsUnramifiedOutside 3 cmK E} ≤ U :=
      sSup_le fun E hE z hz => ⟨E, hE, hz⟩
    exact hle hx
  · rintro ⟨E, hE, hx⟩
    exact (le_sSup (s := {E : IntermediateField cmK Qbar | IsUnramifiedOutside 3 cmK E}) hE) hx

private lemma exists_qbar_hom_rat {A : IntermediateField ℚ Qbar} [FiniteDimensional ℚ A]
    (σ : A →ₐ[ℚ] Qbar) : ∃ f : Qbar →ₐ[ℚ] Qbar, ∀ y : A, f (y : Qbar) = σ y := by
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have halg : Algebra.IsAlgebraic A Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) A
  let algσ : Algebra A Qbar := σ.toRingHom.toAlgebra
  have htf : @Module.IsTorsionFree A Qbar _ _ algσ.toModule :=
    @Module.IsTorsionFree.mk A Qbar _ _ algσ.toModule fun a ha x y hxy => by
      have ha0 : a ≠ 0 := ha.ne_zero
      have hxy' : σ a * x = σ a * y := hxy
      have h0 : σ a * (x - y) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hxy'
      have hσa : σ a ≠ 0 := fun h => ha0 (σ.injective (h.trans σ.map_zero.symm))
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hσa)
  let e : @AlgHom A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ :=
    @IsAlgClosed.lift Qbar _ _ A _ _ Qbar _ _ A.instAlgebraSubtypeMem algσ inferInstance htf halg
  have he : ∀ y : A,
    (@AlgHom.toRingHom A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ e) (y : Qbar) = σ y :=
    fun y => @AlgHom.commutes A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ e y
  exact ⟨{ toRingHom := @AlgHom.toRingHom A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ e
           commutes' := fun q => (he (algebraMap ℚ A q)).trans (σ.commutes q) }, he⟩

private lemma exists_qbar_hom_sending {x r : Qbar} (hx : IsIntegral ℚ x) (hr : IsIntegral ℚ r)
    (hm : minpoly ℚ x = minpoly ℚ r) : ∃ f : Qbar →ₐ[ℚ] Qbar, f x = r := by
  let eAd : IntermediateField.adjoin ℚ ({x} : Set Qbar) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ ({r} : Set Qbar) :=
    (IntermediateField.adjoin.powerBasis hx).equivOfMinpoly
      (IntermediateField.adjoin.powerBasis hr) (by
        rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen]
        have h1 := minpoly.algHom_eq
          (IntermediateField.val (IntermediateField.adjoin ℚ ({x} : Set Qbar)))
          (IntermediateField.val _).injective (IntermediateField.AdjoinSimple.gen ℚ x)
        have h2 := minpoly.algHom_eq
          (IntermediateField.val (IntermediateField.adjoin ℚ ({r} : Set Qbar)))
          (IntermediateField.val _).injective (IntermediateField.AdjoinSimple.gen ℚ r)
        exact h1.symm.trans (hm.trans h2))
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({x} : Set Qbar)) :=
    IntermediateField.adjoin.finiteDimensional hx
  obtain ⟨f, hf⟩ := exists_qbar_hom_rat ((IntermediateField.val _).comp eAd.toAlgHom)
  refine ⟨f, (hf (IntermediateField.AdjoinSimple.gen ℚ x)).trans ?_⟩
  have hgen : eAd (IntermediateField.adjoin.powerBasis hx).gen =
      (IntermediateField.adjoin.powerBasis hr).gen :=
    (IntermediateField.adjoin.powerBasis hx).equivOfMinpoly_gen
      (IntermediateField.adjoin.powerBasis hr) _
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen] at hgen
  exact congrArg Subtype.val hgen

private lemma normal_of_qbar_stable (M : IntermediateField ℚ Qbar)
    (hstab : ∀ (f : Qbar →ₐ[ℚ] Qbar) (z : Qbar), z ∈ M → f z ∈ M) : Normal ℚ M := by
  classical
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic ℚ M := Algebra.IsAlgebraic.of_injective
    (IntermediateField.val M) (IntermediateField.val M).injective
  refine Normal.mk fun x => ?_
  have hxI : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hxbI : IsIntegral ℚ (x : Qbar) := (Algebra.IsAlgebraic.isAlgebraic (x : Qbar)).isIntegral
  have hmx : minpoly ℚ (x : Qbar) = minpoly ℚ x :=
    minpoly.algHom_eq (IntermediateField.val M) (IntermediateField.val M).injective x
  have hsp : Splits ((minpoly ℚ x).map (algebraMap ℚ Qbar)) := IsAlgClosed.splits _
  rw [Polynomial.splits_iff_card_roots] at hsp ⊢
  have hsub : ((minpoly ℚ x).map (algebraMap ℚ Qbar)).roots.toFinset ⊆
      (((minpoly ℚ x).map (algebraMap ℚ M)).roots.map (IntermediateField.val M)).toFinset := by
    intro r hr
    have hr0 : aeval r (minpoly ℚ (x : Qbar)) = 0 := by
      rw [hmx, aeval_def, ← eval_map]
      exact (mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hxI))).mp
        (Multiset.mem_toFinset.mp hr)
    have hri : IsIntegral ℚ r := (Algebra.IsAlgebraic.isAlgebraic r).isIntegral
    obtain ⟨f, hfx⟩ := exists_qbar_hom_sending hxbI hri
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxbI) hr0 (minpoly.monic hxbI))
    have hrmem : r ∈ M := hfx ▸ hstab f (x : Qbar) x.2
    rw [Multiset.mem_toFinset, Multiset.mem_map]
    refine ⟨⟨r, hrmem⟩, (mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hxI))).mpr ?_, rfl⟩
    apply (IntermediateField.val M).injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map]
    have hc : (IntermediateField.val M).toRingHom.comp (algebraMap ℚ M) = algebraMap ℚ Qbar := by
      ext q; rfl
    rw [hc, eval_map, ← aeval_def, ← hmx]; exact hr0
  have hnd := Polynomial.nodup_roots ((minpoly.irreducible hxI).separable.map (f :=
    algebraMap ℚ Qbar))
  have hlec : ((minpoly ℚ x).map (algebraMap ℚ Qbar)).roots.card ≤
      ((minpoly ℚ x).map (algebraMap ℚ M)).roots.card :=
    ((Multiset.toFinset_card_of_nodup hnd).symm.le.trans (Finset.card_le_card hsub)).trans
      ((Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le)
  have hgec := Polynomial.card_roots' ((minpoly ℚ x).map (algebraMap ℚ M))
  rw [Polynomial.natDegree_map] at hsp hgec ⊢; omega

private lemma normal_KSigma : Normal ℚ (maxUnramifiedOutside 3 cmK) := by
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  have hstab : ∀ (f : Qbar →ₐ[ℚ] Qbar) (x : Qbar),
      x ∈ maxUnramifiedOutside 3 cmK → f x ∈ maxUnramifiedOutside 3 cmK := by
    intro f x hx
    rcases (mem_KSigma_iff x).mp hx with ⟨E, hE, hxE⟩
    have : FiniteDimensional cmK E := hE.1
    have hfθ : f theta = theta ∨ f theta = -theta :=
      cmK_hom_theta (f.comp (IntermediateField.val cmK))
    have hfK : ∀ y : cmK, f (y : Qbar) ∈ cmK := by
      let Kf : IntermediateField ℚ Qbar := cmK.comap f
      have hθKf : theta ∈ Kf := by
        show f theta ∈ cmK
        rcases hfθ with h | h <;> rw [h]
        · exact IntermediateField.mem_adjoin_simple_self ℚ theta
        · exact cmK.neg_mem (IntermediateField.mem_adjoin_simple_self ℚ theta)
      have hle : cmK ≤ Kf :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hθKf)
      exact fun y => hle y.2
    let gK : cmK →ₐ[ℚ] cmK :=
      { toRingHom :=
          { toFun := fun y => ⟨f y, hfK y⟩
            map_one' := Subtype.ext f.map_one
            map_mul' := fun a b => Subtype.ext (f.map_mul a b)
            map_zero' := Subtype.ext f.map_zero
            map_add' := fun a b => Subtype.ext (f.map_add a b) }
        commutes' := fun q => Subtype.ext (f.commutes q) }
    have hgK_bij : Function.Bijective gK :=
      ⟨gK.injective,
        LinearMap.injective_iff_surjective.mp (show Function.Injective gK.toLinearMap from
        gK.injective)⟩
    let eK : cmK ≃+* cmK := RingEquiv.ofBijective gK.toRingHom hgK_bij
    let Ef : IntermediateField cmK Qbar :=
      { carrier := f '' (E : Set Qbar)
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, E.add_mem ha hb, f.map_add a b⟩
        zero_mem' := ⟨0, E.zero_mem, f.map_zero⟩
        mul_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a * b, E.mul_mem ha hb, f.map_mul a b⟩
        one_mem' := ⟨1, E.one_mem, f.map_one⟩
        inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, E.inv_mem ha, map_inv₀ f a⟩
        algebraMap_mem' := fun y => by
          obtain ⟨y₀, hy₀⟩ := hgK_bij.2 y
          refine ⟨(y₀ : Qbar), E.algebraMap_mem y₀, ?_⟩
          exact congrArg Subtype.val hy₀ }
    let eE : E ≃+* Ef :=
      { toFun := fun a => ⟨f a, a.1, a.2, rfl⟩
        invFun := fun b => ⟨Classical.choose b.2, (Classical.choose_spec b.2).1⟩
        left_inv := fun a => Subtype.ext (f.injective (Classical.choose_spec
          (⟨a.1, a.2, rfl⟩ : ∃ u ∈ E, f u = f a)).2)
        right_inv := fun b => Subtype.ext (Classical.choose_spec b.2).2
        map_mul' := fun a b => Subtype.ext (f.map_mul a b)
        map_add' := fun a b => Subtype.ext (f.map_add a b) }
    have : FiniteDimensional ℚ E := Module.Finite.trans cmK E
    let eEQ : E ≃ₐ[ℚ] Ef :=
      { eE with commutes' := fun q => Subtype.ext (f.commutes q) }
    have : FiniteDimensional ℚ Ef := LinearEquiv.finiteDimensional eEQ.toLinearEquiv
    have : FiniteDimensional cmK Ef := Module.Finite.right ℚ cmK Ef
    have hEf : IsUnramifiedOutside 3 cmK Ef :=
      unram_of_ringEquiv 3 cmK eK eE (fun _ => rfl) hE
    exact (mem_KSigma_iff (f x)).mpr ⟨Ef, hEf, x, hxE, rfl⟩
  exact normal_of_qbar_stable (maxUnramifiedOutside 3 cmK) hstab

private lemma fixed_by_relGal {L M : IntermediateField ℚ Qbar}
    (hN : Normal ℚ M) {x : M} (hfix : ∀ σ : relGal L M, σ.1 x = x) :
    (x : Qbar) ∈ L := by
  let _ : Normal ℚ M := hN
  let _ : IsGalois ℚ M := IsGalois.mk
  let LM : IntermediateField ℚ M :=
    { carrier := {y : M | (y : Qbar) ∈ L}
      add_mem' := fun ha hb => L.add_mem ha hb
      zero_mem' := L.zero_mem
      mul_mem' := fun ha hb => L.mul_mem ha hb
      one_mem' := L.one_mem
      inv_mem' := fun {_} ha => L.inv_mem ha
      algebraMap_mem' := fun q => L.algebraMap_mem q }
  have : x ∈ IntermediateField.fixedField LM.fixingSubgroup := fun ⟨g, hg⟩ =>
    hfix ⟨g, fun y hy => hg ⟨y, hy⟩⟩
  rw [InfiniteGalois.fixedField_fixingSubgroup LM] at this
  exact this

private lemma Kinf_le_KSigma : cyclotomicZp 3 cmK ≤ maxUnramifiedOutside 3 cmK := by
  refine sup_le ?_ ?_
  · intro x hx
    exact (mem_KSigma_iff x).mpr ⟨⊥,
      let _ := fd_cmK; unram_bot 3 cmK,
      (⊥ : IntermediateField cmK Qbar).algebraMap_mem ⟨x, hx⟩⟩
  · refine sSup_le fun F hF => hF.1.trans ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨n, hz⟩
    exact mu3_mem_KSigma hz

private lemma irred_witness_cubic : Irreducible (X ^ 3 - C 27 * X + C 18 : ℚ[X]) := by
  have hPm : (X ^ 3 - C 27 * X + C 18 : ℚ[X]).Monic := by
    have he : (X ^ 3 - C 27 * X + C 18 : ℚ[X]) = X ^ 3 + (-C 27 * X + C 18) := by ring
    rw [he]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  refine irred_of_deg_two_or_three hPm (Or.inr (by compute_degree!)) fun q hev => ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hev
  have hqint : IsIntegral ℤ q :=
    ⟨X ^ 3 - C 27 * X + C 18, by
      have hm : (X ^ 3 - C 27 * X + C 18 : ℤ[X]) = X ^ 3 + (-C 27 * X + C 18) := by ring
      rw [hm]; exact Polynomial.monic_X_pow_add (by compute_degree!),
     by
       simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
       exact_mod_cast hev⟩
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqint
  have hm : m ^ 3 - 27 * m + 18 = 0 := by
    have hq' : (m : ℚ) ^ 3 - 27 * (m : ℚ) + 18 = 0 := hev
    exact_mod_cast hq'
  have h3m : (3 : ℤ) ∣ m :=
    Int.prime_three.dvd_of_dvd_pow (⟨9 * m - 6, by linarith⟩ : (3 : ℤ) ∣ m ^ 3)
  rcases h3m with ⟨k, rfl⟩
  have h1 : 3 * k ^ 3 - 9 * k + 2 = 0 := by linarith
  have h2 : (3 : ℤ) ∣ 2 := ⟨3 * k - k ^ 3, by linarith⟩
  omega

private lemma betaQ_not_mem_K_mu3 :
    betaQ ∉ IntermediateField.adjoin ℚ ({theta} ∪ {z : Qbar | ∃ n : ℕ, z ^ (3 ^ n) = 1}) := by
  intro hmem
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  let L : IntermediateField ℚ Qbar :=
    IntermediateField.adjoin ℚ ({theta} ∪ {z : Qbar | ∃ n : ℕ, z ^ (3 ^ n) = 1})
  let w : Qbar := 3 * (betaQ + betaQ⁻¹)
  have hwL : w ∈ L := L.mul_mem (by exact_mod_cast L.algebraMap_mem (3 : ℚ))
    (L.add_mem hmem (L.inv_mem hmem))
  have hw0 : w ^ 3 - 27 * w + 18 = 0 := by
    have hb := betaQ_ne_zero
    have h1 : w ^ 3 - 27 * w = 27 * (betaQ ^ 3 + (betaQ ^ 3)⁻¹) := by
      simp only [w]; field_simp; ring
    have h2 : alphaQ + alphaQ⁻¹ = -2 / 3 := by
      have h1s := one_sub_theta_ne_zero
      have h1a := one_add_theta_ne_zero
      simp only [alphaQ]; field_simp
      linear_combination 4 * theta_sq
    rw [h1, betaQ_cubed, inv_eq_one_div, ← inv_eq_one_div, h2]; norm_num
  have hLstab : ∀ f : Qbar →ₐ[ℚ] Qbar, ∀ z ∈ L, f z ∈ L := by
    intro f
    have hle : L ≤ L.comap f := IntermediateField.adjoin_le_iff.mpr fun z hz => by
      rcases hz with hθ | ⟨n, hzn⟩
      · rcases Set.mem_singleton_iff.mp hθ with rfl
        have hsq : (f theta) ^ 2 = theta ^ 2 := by
          rw [← map_pow, theta_sq, map_neg, map_ofNat]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
        · show f theta ∈ L; rw [he]; exact IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)
        · show f theta ∈ L; rw [he]
          exact L.neg_mem (IntermediateField.subset_adjoin ℚ _ (Or.inl rfl))
      · show f z ∈ L
        exact IntermediateField.subset_adjoin ℚ _
          (Or.inr ⟨n, by rw [← map_pow, hzn, map_one]⟩)
    exact fun z hz => hle hz
  have hLcomm : ∀ g₁ g₂ : Gal(L/ℚ), g₁ * g₂ = g₂ * g₁ := by
    intro g₁ g₂
    have hgen : L ≤
        { carrier := {z | ∃ hz : z ∈ L, (g₁ * g₂) ⟨z, hz⟩ = (g₂ * g₁) ⟨z, hz⟩}
          add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨L.add_mem ha hb, by
            change (g₁ * g₂) (⟨_, ha⟩ + ⟨_, hb⟩) = (g₂ * g₁) (⟨_, ha⟩ + ⟨_, hb⟩)
            rw [map_add, map_add, ea, eb]⟩
          zero_mem' := ⟨L.zero_mem, by change (g₁ * g₂) 0 = (g₂ * g₁) 0; simp⟩
          mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨L.mul_mem ha hb, by
            change (g₁ * g₂) (⟨_, ha⟩ * ⟨_, hb⟩) = (g₂ * g₁) (⟨_, ha⟩ * ⟨_, hb⟩)
            rw [map_mul, map_mul, ea, eb]⟩
          one_mem' := ⟨L.one_mem, by change (g₁ * g₂) 1 = (g₂ * g₁) 1; simp⟩
          inv_mem' := fun {a} ⟨ha, ea⟩ => ⟨L.inv_mem ha, by
            let x : L := ⟨a, ha⟩
            change (g₁ * g₂) x⁻¹ = (g₂ * g₁) x⁻¹
            rw [map_inv₀, map_inv₀, ea]⟩
          algebraMap_mem' := fun q => ⟨L.algebraMap_mem q, by
            change (g₁ * g₂) (algebraMap ℚ L q) = (g₂ * g₁) (algebraMap ℚ L q); simp⟩ } := by
      refine IntermediateField.adjoin_le_iff.mpr fun z hz => ?_
      have hzL : z ∈ L := IntermediateField.subset_adjoin ℚ _ hz
      refine ⟨hzL, ?_⟩
      let zL : L := ⟨z, hzL⟩
      rcases hz with hθ | ⟨n, hzn⟩
      · rcases Set.mem_singleton_iff.mp hθ with rfl
        have hs1 : g₁ zL = zL ∨ g₁ zL = -zL := sq_eq_sq_iff_eq_or_eq_neg.mp (by
          have h1 : zL ^ 2 = -2 := Subtype.ext theta_sq
          have h2 : g₁ (zL ^ 2) = -2 := by rw [h1, map_neg, map_ofNat]
          rw [map_pow] at h2; exact h2.trans h1.symm)
        have hs2 : g₂ zL = zL ∨ g₂ zL = -zL := sq_eq_sq_iff_eq_or_eq_neg.mp (by
          apply (IntermediateField.val L).injective
          change (g₂ zL : Qbar) ^ 2 = theta ^ 2
          have : zL ^ 2 = -2 := Subtype.ext theta_sq
          have h2 : g₂ (zL ^ 2) = -2 := by rw [this, map_neg, map_ofNat]
          rw [map_pow] at h2
          exact (congrArg Subtype.val h2).trans theta_sq.symm)
        change g₁ (g₂ zL) = g₂ (g₁ zL)
        rcases hs1 with e1 | e1 <;> rcases hs2 with e2 | e2 <;> simp [e1, e2]
      ·
        let H : Subgroup Lˣ :=
          { carrier := {u | u ^ (3 ^ n) = 1}
            one_mem' := one_pow _
            mul_mem' := fun {a b} ha hb => by
              change (a * b) ^ (3 ^ n) = 1; rw [mul_pow, ha, hb, one_mul]
            inv_mem' := fun {a} ha => by
              change a⁻¹ ^ (3 ^ n) = 1; rw [inv_pow, ha, inv_one] }
        have : Finite H := by
          classical
          have hne : (X ^ (3 ^ n) - C 1 : L[X]) ≠ 0 :=
            Polynomial.X_pow_sub_C_ne_zero (pow_pos (by norm_num) n) 1
          have hsub : {u : L | u ^ (3 ^ n) = 1} ⊆
              (((X ^ (3 ^ n) - C 1 : L[X]).roots.toFinset) : Set L) := fun u hu => by
            rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne]
            change eval u (X ^ (3 ^ n) - C 1) = 0
            rw [eval_sub, eval_pow, eval_X, eval_C, hu, sub_self]
          have hfin : Set.Finite {u : L | u ^ (3 ^ n) = 1} :=
            (Finset.finite_toSet _).subset hsub
          have : Finite {u : L | u ^ (3 ^ n) = 1} := hfin.to_subtype
          exact Finite.of_injective (fun u : H => (⟨(u.1 : L), by
            simpa using congrArg Units.val u.2⟩ : {u : L | u ^ (3 ^ n) = 1}))
            fun a b hab => Subtype.ext (Units.ext (congrArg Subtype.val hab))
        have hcyc : IsCyclic H := isCyclic_of_injective_ringHom
          ((Units.coeHom L).comp H.subtype)
          (fun a b hab => Subtype.ext (Units.ext hab))
        obtain ⟨gen, hgenH⟩ := hcyc.exists_generator
        have hz0 : (zL : L) ≠ 0 := fun h0 => by
          have : (z : Qbar) = 0 := congrArg Subtype.val h0
          rw [this, zero_pow (pow_ne_zero n (by norm_num))] at hzn; exact zero_ne_one hzn
        let uz : H := ⟨Units.mk0 zL hz0, Units.ext (Subtype.ext hzn)⟩
        let actH : Gal(L/ℚ) → H → H := fun g u =>
          ⟨Units.map g.toRingHom.toMonoidHom u.1, by
            change (Units.map g.toRingHom.toMonoidHom u.1) ^ (3 ^ n) = 1
            rw [← map_pow, u.2, map_one]⟩
        obtain ⟨k₁, hk₁⟩ := hgenH (actH g₁ gen)
        obtain ⟨k₂, hk₂⟩ := hgenH (actH g₂ gen)
        obtain ⟨kz, hkz⟩ := hgenH uz
        have hact_pow : ∀ (g : Gal(L/ℚ)) (m : ℤ), actH g (gen ^ m) = (actH g gen) ^ m :=
          fun g m => Subtype.ext (by
            change Units.map g.toRingHom.toMonoidHom ((gen ^ m).1) = ((actH g gen).1) ^ m
            rw [SubgroupClass.coe_zpow, map_zpow])
        have heqH : actH g₁ (actH g₂ uz) = actH g₂ (actH g₁ uz) := by
          rw [← hkz, hact_pow, ← hk₂, hact_pow, ← zpow_mul, ← hk₁, ← zpow_mul,
            hact_pow, ← hk₁, hact_pow, ← zpow_mul, ← hk₂, ← zpow_mul]
          congr 1; ring
        exact congrArg (fun u : H => (u.1 : L)) heqH
    exact AlgEquiv.ext fun x => (hgen x.2).2
  let P : ℚ[X] := X ^ 3 - C 27 * X + C 18
  have hPm : P.Monic := by
    have : P = X ^ 3 + (-C 27 * X + C 18) := by simp only [P]; ring
    rw [this]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hPirr : Irreducible P := irred_witness_cubic
  have hwP : aeval w P = 0 := by
    simp only [P, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]; exact hw0
  have hminw : minpoly ℚ w = P := (minpoly.eq_of_irreducible_of_monic hPirr hwP hPm).symm
  have hwI : IsIntegral ℚ w := ⟨P, hPm, hwP⟩
  let Qw : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ ({w} : Set Qbar)
  have : FiniteDimensional ℚ Qw := IntermediateField.adjoin.finiteDimensional hwI
  have hall_in_Qw : ∀ r : Qbar, aeval r P = 0 → r ∈ Qw := by
    intro r hr
    have hrI : IsIntegral ℚ r := ⟨P, hPm, hr⟩
    have hminr : minpoly ℚ r = P := (minpoly.eq_of_irreducible_of_monic hPirr hr hPm).symm
    obtain ⟨f, hfw⟩ := exists_qbar_hom_sending hwI hrI (hminw.trans hminr.symm)
    have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_injective
      (IntermediateField.val L) (IntermediateField.val L).injective
    let gLhom : L →ₐ[ℚ] L :=
      { toRingHom :=
          { toFun := fun z => ⟨f z, hLstab f z z.2⟩
            map_one' := Subtype.ext f.map_one
            map_mul' := fun a b => Subtype.ext (f.map_mul a b)
            map_zero' := Subtype.ext f.map_zero
            map_add' := fun a b => Subtype.ext (f.map_add a b) }
        commutes' := fun q => Subtype.ext (f.commutes q) }
    let gL : Gal(L/ℚ) := AlgEquiv.ofBijective gLhom (Algebra.IsAlgebraic.algHom_bijective gLhom)
    have hLnorm : Normal ℚ L := normal_of_qbar_stable L hLstab
    have hQwL : Qw ≤ L := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hwL)
    let rL : L := gL ⟨w, hwL⟩
    have hrfix : ∀ h : relGal Qw L, h.1 rL = rL := fun h => by
      change (h.1 * gL) ⟨w, hwL⟩ = gL ⟨w, hwL⟩
      rw [hLcomm h.1 gL]
      exact congrArg gL (h.2 ⟨w, hwL⟩ (IntermediateField.mem_adjoin_simple_self ℚ w))
    have hrin : (rL : Qbar) ∈ Qw := fixed_by_relGal hLnorm hrfix
    simpa [rL, gL, gLhom, hfw] using hrin
  have hfrQw : Module.finrank ℚ Qw = 3 := by
    rw [IntermediateField.adjoin.finrank hwI, hminw]; dsimp only [P]; compute_degree!
  have hQwNorm : Normal ℚ Qw := by
    classical
    refine Normal.mk fun x => ?_
    have hPsp : Splits (P.map (algebraMap ℚ Qw)) := by
      have hsp := IsAlgClosed.splits (P.map (algebraMap ℚ Qbar))
      rw [Polynomial.splits_iff_card_roots] at hsp ⊢
      have hsub : (P.map (algebraMap ℚ Qbar)).roots.toFinset ⊆
          ((P.map (algebraMap ℚ Qw)).roots.map (IntermediateField.val Qw)).toFinset := by
        intro r hr
        have hr0 : aeval r P = 0 := by
          rw [aeval_def, ← eval_map]
          exact (mem_roots (Polynomial.map_ne_zero hPirr.ne_zero)).mp (Multiset.mem_toFinset.mp hr)
        rw [Multiset.mem_toFinset, Multiset.mem_map]
        refine ⟨⟨r, hall_in_Qw r hr0⟩,
          (mem_roots (Polynomial.map_ne_zero hPirr.ne_zero)).mpr ?_, rfl⟩
        apply (IntermediateField.val Qw).injective
        rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map]
        have hc : (IntermediateField.val Qw).toRingHom.comp (algebraMap ℚ Qw) =
          algebraMap ℚ Qbar :=
          by ext q; rfl
        rw [hc, eval_map, ← aeval_def]; exact hr0
      have hnd := Polynomial.nodup_roots (hPirr.separable.map (f := algebraMap ℚ Qbar))
      have hlec : (P.map (algebraMap ℚ Qbar)).roots.card ≤ (P.map (algebraMap ℚ Qw)).roots.card :=
        ((Multiset.toFinset_card_of_nodup hnd).symm.le.trans (Finset.card_le_card hsub)).trans
          ((Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le)
      have hgec := Polynomial.card_roots' (P.map (algebraMap ℚ Qw))
      rw [Polynomial.natDegree_map] at hsp hgec ⊢; omega
    have hspI : Polynomial.IsSplittingField ℚ Qw P := ⟨hPsp, by
      rw [eq_top_iff]; intro y _
      let w₁ : Qw := IntermediateField.AdjoinSimple.gen ℚ w
      have hw1P : aeval w₁ P = 0 := (IntermediateField.val Qw).injective (by
        exact (Polynomial.aeval_algHom_apply Qw.val w₁ P).symm.trans (hwP.trans
          Qw.val.map_zero.symm))
      have hw1_mem : w₁ ∈ P.rootSet Qw :=
        Polynomial.mem_rootSet.mpr ⟨hPirr.ne_zero, hw1P⟩
      have hy : y ∈ Algebra.adjoin ℚ ({(IntermediateField.adjoin.powerBasis hwI).gen} : Set Qw) :=
        (IntermediateField.adjoin.powerBasis hwI).adjoin_gen_eq_top.symm ▸ Algebra.mem_top
      rw [IntermediateField.adjoin.powerBasis_gen] at hy
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hw1_mem) hy⟩
    have : Polynomial.IsSplittingField ℚ Qw P := hspI
    exact (Normal.of_isSplittingField P).splits x
  let _ : Normal ℚ Qw := hQwNorm
  let _ : IsGalois ℚ Qw := IsGalois.mk
  have hcard : Nat.card Gal(Qw/ℚ) = 3 := by
    rw [IsGalois.card_aut_eq_finrank, hfrQw]
  have : Nontrivial Gal(Qw/ℚ) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ, hσ1⟩ := exists_ne (1 : Gal(Qw/ℚ))
  let w₁ : Qw := ⟨w, IntermediateField.mem_adjoin_simple_self ℚ w⟩
  let w₂ : Qw := σ w₁
  let w₃ : Qw := σ w₂
  have hσ3 : σ ^ 3 = 1 := by
    rw [← hcard]
    have : Fintype Gal(Qw/ℚ) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hw₃ : σ w₃ = w₁ := by
    change (σ ^ 3) w₁ = w₁; rw [hσ3]; rfl
  have h12 : w₁ ≠ w₂ := fun heq => hσ1 <| by
      have hgen : σ.toAlgHom (IntermediateField.adjoin.powerBasis hwI).gen =
          (AlgEquiv.refl : Gal(Qw/ℚ)).toAlgHom (IntermediateField.adjoin.powerBasis hwI).gen := by
        rw [IntermediateField.adjoin.powerBasis_gen]; exact heq.symm
      have hhom := (IntermediateField.adjoin.powerBasis hwI).algHom_ext hgen
      exact AlgEquiv.ext fun y => AlgHom.congr_fun hhom y
  have h23 : w₂ ≠ w₃ := fun heq => h12 (σ.injective heq)
  have h31 : w₃ ≠ w₁ := fun heq => h23 (σ.injective (by
    change w₃ = σ w₃; rw [hw₃, heq]))
  have hP1 : aeval w₁ P = 0 := (IntermediateField.val Qw).injective (by
    exact (Polynomial.aeval_algHom_apply Qw.val w₁ P).symm.trans (hwP.trans Qw.val.map_zero.symm))
  have hP2 : aeval w₂ P = 0 := by simpa [w₂, aeval_algEquiv] using congrArg σ hP1
  have hP3 : aeval w₃ P = 0 := by simpa [w₃, aeval_algEquiv] using congrArg σ hP2
  have hfac : P.map (algebraMap ℚ Qw) = (X - C w₁) * (X - C w₂) * (X - C w₃) := by
    have hd1 : X - C w₁ ∣ P.map (algebraMap ℚ Qw) :=
      dvd_iff_isRoot.mpr (by rw [IsRoot, eval_map, ← aeval_def]; exact hP1)
    rcases hd1 with ⟨q₁, hq₁⟩
    have hd2 : X - C w₂ ∣ q₁ := dvd_iff_isRoot.mpr (by
      have := congrArg (eval w₂) hq₁
      rw [eval_map, ← aeval_def, hP2, eval_mul, eval_sub, eval_X, eval_C] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr h12.symm))
    rcases hd2 with ⟨q₂, hq₂⟩
    have hd3 : X - C w₃ ∣ q₂ := dvd_iff_isRoot.mpr (by
      have := congrArg (eval w₃) (hq₁.trans (by rw [hq₂]))
      rw [eval_map, ← aeval_def, hP3, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C,
        eval_C] at this
      have h' := (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr h31)
      exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr h23.symm))
    rcases hd3 with ⟨q₃, hq₃⟩
    have hfull : P.map (algebraMap ℚ Qw) = (X - C w₁) * (X - C w₂) * (X - C w₃) * q₃ := by
      rw [hq₁, hq₂, hq₃]; ring
    have hq3m : q₃.Monic := by
      have hm1 : ((X - C w₁) * (X - C w₂) * (X - C w₃)).Monic :=
        ((monic_X_sub_C w₁).mul (monic_X_sub_C w₂)).mul (monic_X_sub_C w₃)
      exact hm1.of_mul_monic_left (hfull ▸ hPm.map _)
    have hq3d : q₃.natDegree = 0 := by
      have hd := congrArg natDegree hfull
      have hm1 : ((X - C w₁) * (X - C w₂) * (X - C w₃)).Monic :=
        ((monic_X_sub_C w₁).mul (monic_X_sub_C w₂)).mul (monic_X_sub_C w₃)
      rw [natDegree_mul hm1.ne_zero hq3m.ne_zero, Polynomial.natDegree_map] at hd
      have hdP : P.natDegree = 3 := by simp only [P]; compute_degree!
      have hd3' : ((X - C w₁) * (X - C w₂) * (X - C w₃)).natDegree = 3 := by
        rw [natDegree_mul ((monic_X_sub_C w₁).mul (monic_X_sub_C w₂)).ne_zero
            (monic_X_sub_C w₃).ne_zero,
          natDegree_mul (monic_X_sub_C w₁).ne_zero (monic_X_sub_C w₂).ne_zero,
          natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
      omega
    rw [Polynomial.eq_one_of_monic_natDegree_zero hq3m hq3d, mul_one] at hfull
    exact hfull
  have hexp : (X - C w₁) * (X - C w₂) * (X - C w₃) =
      X ^ 3 - C (w₁ + w₂ + w₃) * X ^ 2 + C (w₁ * w₂ + w₂ * w₃ + w₃ * w₁) * X -
        C (w₁ * w₂ * w₃) := by simp only [map_add, map_mul]; ring
  have hv1 : w₁ + w₂ + w₃ = 0 := by
    have hc := congrArg (fun Q => Q.coeff 2) (hfac.trans hexp)
    simp only [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul,
      coeff_X, coeff_C] at hc
    norm_num at hc; linear_combination hc
  have hv2 : w₁ * w₂ + w₂ * w₃ + w₃ * w₁ = -27 := by
    have hc := congrArg (fun Q => Q.coeff 1) (hfac.trans hexp)
    simp only [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul,
      coeff_X, coeff_C, map_ofNat] at hc
    norm_num at hc; linear_combination hc.symm
  have hv3 : w₁ * w₂ * w₃ = -18 := by
    have hc := congrArg (fun Q => Q.coeff 0) (hfac.trans hexp)
    simp only [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul,
      coeff_X, coeff_C, map_ofNat] at hc
    norm_num at hc; linear_combination hc
  let δ : Qw := (w₁ - w₂) * (w₂ - w₃) * (w₃ - w₁)
  have hσδ : σ δ = δ := by
    simp only [δ, map_mul, map_sub, hw₃]; change (w₂ - w₃) * (w₃ - w₁) * (w₁ - w₂) = _; ring
  have hgenσ : Subgroup.zpowers σ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have hdvd := Subgroup.card_subgroup_dvd_card (Subgroup.zpowers σ)
    rw [hcard] at hdvd
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exfalso; apply hσ1
      have : Subsingleton (Subgroup.zpowers σ) := Finite.card_le_one_iff_subsingleton.mp h1.le
      exact congrArg Subtype.val (Subsingleton.elim
        (⟨σ, Subgroup.mem_zpowers σ⟩ : Subgroup.zpowers σ) ⟨1, one_mem _⟩)
    · rw [h3, hcard]
  have hδfix : δ ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(Qw/ℚ)) := by
    rw [← hgenσ]; rintro ⟨g, hg⟩
    change g δ = δ
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
    have hnpow : ∀ n : ℕ, (σ ^ n) δ = δ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ']; change σ ((σ ^ n) δ) = δ; rw [ih, hσδ]
    cases k with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnpow n
    | negSucc n =>
      rw [zpow_negSucc]
      exact (congrArg (fun y => (σ ^ (n + 1)).symm y) (hnpow (n + 1))).symm.trans
        ((σ ^ (n + 1)).symm_apply_apply δ)
  rw [IsGalois.fixedField_top] at hδfix
  rcases IntermediateField.mem_bot.mp hδfix with ⟨d, hd⟩
  have hδsq : δ ^ 2 = 69984 := by
    let e₁ := w₁ + w₂ + w₃
    let e₂ := w₁ * w₂ + w₂ * w₃ + w₃ * w₁
    let e₃ := w₁ * w₂ * w₃
    have hid : δ ^ 2 = e₁ ^ 2 * e₂ ^ 2 - 4 * e₂ ^ 3 - 4 * e₁ ^ 3 * e₃ -
        27 * e₃ ^ 2 + 18 * e₁ * e₂ * e₃ := by
      simp only [δ, e₁, e₂, e₃]; ring
    rw [hid]; simp only [e₁, e₂, e₃, hv1, hv2, hv3]; norm_num
  have hdsq : (d / 108) ^ 2 = 6 := by
    have hd2 : algebraMap ℚ Qw (d ^ 2) = algebraMap ℚ Qw 69984 := by
      rw [map_pow, hd, hδsq, map_ofNat]
    have hd2q : d ^ 2 = 69984 := (algebraMap ℚ Qw).injective hd2
    rw [div_pow, hd2q]; norm_num
  exact rat_sq_ne_six (d / 108) hdsq

private lemma circle_exists_root (w : Circle) {d : ℕ} (hd : 0 < d) :
    ∃ u : Circle, u ^ d = w := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
  let z : ℂ := Complex.exp (Complex.log (w : ℂ) / (d : ℂ))
  have hzd : z ^ d = (w : ℂ) := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd0, Complex.exp_log hw0]
  have hzn : ‖z‖ = 1 := by
    have hpow : ‖z‖ ^ d = 1 := by rw [← norm_pow, hzd]; exact mem_sphere_zero_iff_norm.mp w.2
    exact (pow_left_inj₀ (norm_nonneg z) zero_le_one hd.ne').mp (hpow.trans (one_pow d).symm)
  exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr hzn⟩, Subtype.ext (by
    change z ^ d = (w : ℂ); exact hzd)⟩

private lemma exists_nontrivial_char {A : Type*} [CommGroup A] {x₀ : A}
    (hx1 : x₀ ≠ 1) (hx3 : x₀ ^ 3 = 1) :
    ∃ φ : pontryaginDual A, φ.1 x₀ ≠ 1 := by
  let ωc : ℂ := Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)
  have hωn : ‖ωc‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let ω : Circle := ⟨ωc, mem_sphere_zero_iff_norm.mpr hωn⟩
  have hω3 : ω ^ 3 = 1 := Subtype.ext (by
    change ωc ^ 3 = 1
    rw [← Complex.exp_nat_mul]
    have : (3 : ℂ) * ((2 * Real.pi / 3 : ℝ) * Complex.I) = (2 * Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ((3 : ℕ) : ℂ) = (3 : ℂ) by norm_num, this, Complex.exp_two_pi_mul_I])
  have hω1 : ω ≠ 1 := by
    intro h
    have hre : ωc.re = 1 := by simpa using congrArg (fun z : Circle => (z : ℂ).re) h
    rw [Complex.exp_ofReal_mul_I_re] at hre
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    linarith
  let PChar := {p : Σ H : Subgroup A, H →* Circle // ∃ hx : x₀ ∈ p.1, p.2 ⟨x₀, hx⟩ = ω}
  let rle : PChar → PChar → Prop := fun p q =>
    ∃ hle : p.1.1 ≤ q.1.1, ∀ a : p.1.1, q.1.2 ⟨a.1, hle a.2⟩ = p.1.2 a
  have hord : ∀ k : ℤ, x₀ ^ k = 1 → ω ^ k = 1 := by
    intro k hk
    have hmod : x₀ ^ (k % 3) = 1 := by
      have he : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
      have hx3z : x₀ ^ (3 : ℤ) = 1 := by exact_mod_cast hx3
      rw [he, zpow_add, zpow_mul, hx3z, one_zpow, one_mul] at hk; exact hk
    have hk0 : k % 3 = 0 := by
      have hge := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
      interval_cases hr : k % 3
      · rfl
      · rw [zpow_one] at hmod; exact (hx1 hmod).elim
      · have : x₀ = 1 := by
          have hx2 : x₀ ^ (2 : ℕ) = 1 := by exact_mod_cast hmod
          calc x₀ = x₀ ^ 3 * (x₀ ^ 2)⁻¹ := by group
            _ = 1 := by rw [hx3, hx2]; simp
        exact (hx1 this).elim
    have he : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
    have hω3z : ω ^ (3 : ℤ) = 1 := by exact_mod_cast hω3
    rw [he, hk0, add_zero, zpow_mul, hω3z, one_zpow]
  let H₀ : Subgroup A := Subgroup.zpowers x₀
  let ψ₀ : H₀ →* Circle :=
    { toFun := fun a => ω ^ (Classical.choose (Subgroup.mem_zpowers_iff.mp a.2))
      map_one' := hord _ (Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (one_mem H₀)))
      map_mul' := fun a b => by
        set ka := Classical.choose (Subgroup.mem_zpowers_iff.mp a.2)
        set kb := Classical.choose (Subgroup.mem_zpowers_iff.mp b.2)
        set kab := Classical.choose (Subgroup.mem_zpowers_iff.mp (a * b).2)
        have ha : x₀ ^ ka = a.1 := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp a.2)
        have hb : x₀ ^ kb = b.1 := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp b.2)
        have hab : x₀ ^ kab = (a * b).1 :=
          Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (a * b).2)
        have h1 : x₀ ^ (kab - (ka + kb)) = 1 := by
          rw [zpow_sub, zpow_add, ha, hb, hab]; exact mul_inv_cancel _
        have hωeq := hord _ h1
        rw [zpow_sub, mul_inv_eq_one, zpow_add] at hωeq
        exact hωeq }
  let p₀ : PChar := ⟨⟨H₀, ψ₀⟩, Subgroup.mem_zpowers x₀, by
    set k := Classical.choose (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers x₀))
    have hk : x₀ ^ k = x₀ :=
      Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers x₀))
    have h1 : x₀ ^ (k - 1) = 1 := by rw [zpow_sub, zpow_one, hk, mul_inv_cancel]
    have hωeq := hord _ h1
    rwa [zpow_sub, zpow_one, mul_inv_eq_one] at hωeq⟩
  have : Std.Refl rle := ⟨fun p => ⟨le_rfl, fun _ => rfl⟩⟩
  have hchain : ∀ c : Set PChar, IsChain rle c → ∃ ub : PChar, ∀ p ∈ c, rle p ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let Hc : Subgroup A :=
        { carrier := ⋃ p ∈ c, (p.1.1 : Set A)
          one_mem' := by rcases hne with ⟨p, hp⟩; exact Set.mem_biUnion hp p.1.1.one_mem
          mul_mem' := fun {a b} ha hb => by
            rcases Set.mem_iUnion₂.mp ha with ⟨p₁, hp₁, ha₁⟩
            rcases Set.mem_iUnion₂.mp hb with ⟨p₂, hp₂, hb₂⟩
            rcases hc.total hp₁ hp₂ with ⟨h12, _⟩ | ⟨h21, _⟩
            · exact Set.mem_biUnion hp₂ (p₂.1.1.mul_mem (h12 ha₁) hb₂)
            · exact Set.mem_biUnion hp₁ (p₁.1.1.mul_mem ha₁ (h21 hb₂))
          inv_mem' := fun {a} ha => by
            rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, ha'⟩
            exact Set.mem_biUnion hp (p.1.1.inv_mem ha') }
      have hcompat : ∀ (p₁ p₂ : PChar), p₁ ∈ c → p₂ ∈ c →
          ∀ (x : A) (h₁ : x ∈ p₁.1.1) (h₂ : x ∈ p₂.1.1),
            p₁.1.2 ⟨x, h₁⟩ = p₂.1.2 ⟨x, h₂⟩ := fun p₁ p₂ hp₁ hp₂ x h₁ h₂ => by
        rcases hc.total hp₁ hp₂ with ⟨_, he⟩ | ⟨_, he⟩
        · exact (he ⟨x, h₁⟩).symm
        · exact he ⟨x, h₂⟩
      let pickP : ∀ a : Hc, {p : PChar // p ∈ c ∧ a.1 ∈ p.1.1} := fun a =>
        let h := Set.mem_iUnion₂.mp a.2
        ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
          Classical.choose_spec (Classical.choose_spec h)⟩
      let ψc : Hc →* Circle :=
        { toFun := fun a => (pickP a).1.1.2 ⟨a.1, (pickP a).2.2⟩
          map_one' := by
            have := hcompat (pickP 1).1 (pickP 1).1 (pickP 1).2.1 (pickP 1).2.1 1
              (pickP 1).2.2 (pickP 1).1.1.1.one_mem
            exact this.trans (pickP 1).1.1.2.map_one
          map_mul' := fun a b => by
            rcases hc.total (pickP a).2.1 (pickP b).2.1 with ⟨h12, _⟩ | ⟨h21, _⟩
            · set q := (pickP b).1
              have hq : q ∈ c := (pickP b).2.1
              have haq : a.1 ∈ q.1.1 := h12 (pickP a).2.2
              have hbq : b.1 ∈ q.1.1 := (pickP b).2.2
              rw [hcompat (pickP (a * b)).1 q (pickP (a * b)).2.1 hq _ (pickP (a * b)).2.2
                    (q.1.1.mul_mem haq hbq),
                  hcompat (pickP a).1 q (pickP a).2.1 hq _ (pickP a).2.2 haq]
              exact q.1.2.map_mul ⟨a.1, haq⟩ ⟨b.1, hbq⟩
            · set q := (pickP a).1
              have hq : q ∈ c := (pickP a).2.1
              have haq : a.1 ∈ q.1.1 := (pickP a).2.2
              have hbq : b.1 ∈ q.1.1 := h21 (pickP b).2.2
              rw [hcompat (pickP (a * b)).1 q (pickP (a * b)).2.1 hq _ (pickP (a * b)).2.2
                    (q.1.1.mul_mem haq hbq),
                  hcompat (pickP b).1 q (pickP b).2.1 hq _ (pickP b).2.2 hbq]
              exact q.1.2.map_mul ⟨a.1, haq⟩ ⟨b.1, hbq⟩ }
      rcases hne with ⟨p₁, hp₁⟩
      rcases p₁.2 with ⟨hx₁, hω₁⟩
      have hxHc : x₀ ∈ Hc := Set.mem_biUnion hp₁ hx₁
      refine ⟨⟨⟨Hc, ψc⟩, hxHc, (hcompat (pickP ⟨x₀, hxHc⟩).1 p₁
        (pickP ⟨x₀, hxHc⟩).2.1 hp₁ x₀ (pickP ⟨x₀, hxHc⟩).2.2 hx₁).trans hω₁⟩,
        fun p hp => ⟨fun z hz => Set.mem_biUnion hp hz, fun a =>
          hcompat (pickP ⟨a.1, Set.mem_biUnion hp a.2⟩).1 p
            (pickP ⟨a.1, Set.mem_biUnion hp a.2⟩).2.1 hp a.1 _ a.2⟩⟩
    · exact ⟨p₀, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded (r := rle) hchain
    (fun {_ _ _} h₁ h₂ => ⟨h₁.1.trans h₂.1, fun a => (h₂.2 ⟨a.1, h₁.1 a.2⟩).trans (h₁.2 a)⟩)
  have htop : m.1.1 = ⊤ := by
    classical
    by_contra hne
    have hex : ∃ g : A, g ∉ m.1.1 := by
      by_contra hall
      exact hne (eq_top_iff.mpr fun g _ => not_not.mp fun hg => hall ⟨g, hg⟩)
    rcases hex with ⟨g, hg⟩
    let H := m.1.1
    let ψ := m.1.2
    let H' : Subgroup A := H ⊔ Subgroup.zpowers g
    have hmem' : ∀ y ∈ H', ∃ h ∈ H, ∃ k : ℤ, y = h * g ^ k := fun y hy => by
      rw [Subgroup.mem_sup] at hy
      rcases hy with ⟨h, hh, _, ⟨k, rfl⟩, rfl⟩
      exact ⟨h, hh, k, rfl⟩
    have hexu : ∃ u : Circle, ∀ k : ℤ, ∀ hk : g ^ k ∈ H, ψ ⟨g ^ k, hk⟩ = u ^ k := by
      by_cases hpow : ∃ n : ℕ, 0 < n ∧ g ^ n ∈ H
      · let d := Nat.find hpow
        obtain ⟨hd0, hgd⟩ := Nat.find_spec hpow
        obtain ⟨u, hu⟩ := circle_exists_root (ψ ⟨g ^ d, hgd⟩) hd0
        refine ⟨u, fun k hk => ?_⟩
        have hrem_nat : (k % (d : ℤ)).toNat < d :=
          (Int.toNat_lt (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hd0.ne'))).mpr
            (Int.emod_lt_of_pos k (Nat.cast_pos.mpr hd0))
        have hrem_eq : ((k % (d : ℤ)).toNat : ℤ) = k % (d : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hd0.ne'))
        have hdiv : k = (d : ℤ) * (k / (d : ℤ)) + ((k % (d : ℤ)).toNat : ℤ) := by
          rw [hrem_eq]; exact (Int.mul_ediv_add_emod k d).symm
        have hrem_in : g ^ (k % (d : ℤ)).toNat ∈ H := by
          have : g ^ ((k % (d : ℤ)).toNat : ℤ) = g ^ k * ((g ^ d) ^ (k / (d : ℤ)))⁻¹ := by
            rw [← zpow_natCast g d, ← zpow_mul, ← zpow_sub]
            congr 1; linarith
          rw [← zpow_natCast, this]
          exact H.mul_mem hk (H.inv_mem (H.zpow_mem hgd _))
        have hr0 : (k % (d : ℤ)).toNat = 0 := by
          by_contra hne0
          exact Nat.find_min hpow hrem_nat ⟨Nat.pos_of_ne_zero hne0, hrem_in⟩
        have hk_eq : k = (d : ℤ) * (k / (d : ℤ)) := by
          rw [hr0] at hdiv; simpa using hdiv
        have hgk : (⟨g ^ k, hk⟩ : H) = (⟨g ^ d, hgd⟩ : H) ^ (k / (d : ℤ)) := Subtype.ext (by
          change g ^ k = (g ^ d) ^ (k / (d : ℤ))
          rw [← zpow_natCast, ← zpow_mul, ← hk_eq])
        rw [hgk, map_zpow, ← hu, ← zpow_natCast u d, ← zpow_mul, ← hk_eq]
      · refine ⟨1, fun k hk => ?_⟩
        rw [one_zpow]
        have hk0 : k = 0 := by
          by_contra hne0
          have habs : 0 < k.natAbs := Int.natAbs_pos.mpr hne0
          have hin : g ^ k.natAbs ∈ H := by
            rcases Int.natAbs_eq k with he | he
            · have : g ^ (k.natAbs : ℤ) = g ^ k := by rw [← he]
              rw [← zpow_natCast, this]; exact hk
            · have : g ^ (k.natAbs : ℤ) = (g ^ k)⁻¹ := by
                rw [← zpow_neg, show -k = (k.natAbs : ℤ) by omega]
              rw [← zpow_natCast, this]; exact H.inv_mem hk
          exact hpow ⟨k.natAbs, habs, hin⟩
        subst hk0; exact (congrArg ψ (Subtype.ext (zpow_zero g))).trans ψ.map_one
    rcases hexu with ⟨u, hu⟩
    let rep : ∀ y : H', {p : A × ℤ // p.1 ∈ H ∧ y.1 = p.1 * g ^ p.2} := fun y =>
      let h1 := hmem' y.1 y.2
      let a := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let k := Classical.choose h2.2
      ⟨(a, k), h2.1, Classical.choose_spec h2.2⟩
    have hwd : ∀ (h₁ h₂ : A) (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) (k₁ k₂ : ℤ),
        h₁ * g ^ k₁ = h₂ * g ^ k₂ → ψ ⟨h₁, hh₁⟩ * u ^ k₁ = ψ ⟨h₂, hh₂⟩ * u ^ k₂ := by
      intro h₁ h₂ hh₁ hh₂ k₁ k₂ heq
      have hgk : g ^ (k₁ - k₂) = h₁⁻¹ * h₂ := by
        rw [zpow_sub, eq_comm, inv_mul_eq_iff_eq_mul, ← mul_assoc, heq]; group
      have hgin : g ^ (k₁ - k₂) ∈ H := hgk ▸ H.mul_mem (H.inv_mem hh₁) hh₂
      have hψ := hu (k₁ - k₂) hgin
      have hψ2 : ψ ⟨g ^ (k₁ - k₂), hgin⟩ = (ψ ⟨h₁, hh₁⟩)⁻¹ * ψ ⟨h₂, hh₂⟩ := by
        rw [← map_inv, ← map_mul]; congr 1; exact Subtype.ext hgk
      rw [hψ2, zpow_sub] at hψ
      calc ψ ⟨h₁, hh₁⟩ * u ^ k₁
          = ψ ⟨h₁, hh₁⟩ * ((u ^ k₁ * (u ^ k₂)⁻¹) * u ^ k₂) := by simp
        _ = ψ ⟨h₁, hh₁⟩ * (((ψ ⟨h₁, hh₁⟩)⁻¹ * ψ ⟨h₂, hh₂⟩) * u ^ k₂) := by rw [← hψ]
        _ = ψ ⟨h₂, hh₂⟩ * u ^ k₂ := by group
    let ψ' : H' →* Circle :=
      { toFun := fun y => ψ ⟨(rep y).1.1, (rep y).2.1⟩ * u ^ (rep y).1.2
        map_one' := by
          have hw := hwd (rep 1).1.1 1 (rep 1).2.1 H.one_mem (rep 1).1.2 0
            ((rep 1).2.2.symm.trans (by simp))
          rw [zpow_zero, mul_one] at hw
          exact hw.trans ψ.map_one
        map_mul' := fun y₁ y₂ => by
          have := hwd (rep (y₁ * y₂)).1.1 ((rep y₁).1.1 * (rep y₂).1.1)
            (rep (y₁ * y₂)).2.1 (H.mul_mem (rep y₁).2.1 (rep y₂).2.1)
            (rep (y₁ * y₂)).1.2 ((rep y₁).1.2 + (rep y₂).1.2)
            ((rep (y₁ * y₂)).2.2.symm.trans (by
              have e1 : y₁.1 = (rep y₁).1.1 * g ^ (rep y₁).1.2 := (rep y₁).2.2
              have e2 : y₂.1 = (rep y₂).1.1 * g ^ (rep y₂).1.2 := (rep y₂).2.2
              have hmul : y₁.1 * y₂.1 =
                  ((rep y₁).1.1 * g ^ (rep y₁).1.2) * ((rep y₂).1.1 * g ^ (rep y₂).1.2) :=
                congrArg₂ (· * ·) e1 e2
              exact hmul.trans (by rw [mul_mul_mul_comm, ← zpow_add])))
          rw [this]
          have hm1 : ψ ⟨(rep y₁).1.1 * (rep y₂).1.1, H.mul_mem (rep y₁).2.1 (rep y₂).2.1⟩ =
              ψ ⟨(rep y₁).1.1, (rep y₁).2.1⟩ * ψ ⟨(rep y₂).1.1, (rep y₂).2.1⟩ :=
            ψ.map_mul ⟨(rep y₁).1.1, (rep y₁).2.1⟩ ⟨(rep y₂).1.1, (rep y₂).2.1⟩
          rw [hm1, zpow_add, mul_mul_mul_comm] }
    have hle' : H ≤ H' := le_sup_left
    have hext : ∀ a : H, ψ' ⟨a.1, hle' a.2⟩ = ψ a := fun a => by
      have hw := hwd (rep ⟨a.1, hle' a.2⟩).1.1 a.1 (rep ⟨a.1, hle' a.2⟩).2.1 a.2
        (rep ⟨a.1, hle' a.2⟩).1.2 0 ((rep ⟨a.1, hle' a.2⟩).2.2.symm.trans (by simp))
      rw [zpow_zero, mul_one] at hw; exact hw
    rcases m.2 with ⟨hxm, hωm⟩
    let m' : PChar := ⟨⟨H', ψ'⟩, hle' hxm, (hext ⟨x₀, hxm⟩).trans hωm⟩
    have hm_le : rle m m' := ⟨hle', hext⟩
    rcases hm m' hm_le with ⟨hback, _⟩
    exact hg (hback (Subgroup.mem_sup_right (Subgroup.mem_zpowers g)))
  refine ⟨⟨fun a => m.1.2 ⟨a, htop.symm ▸ Subgroup.mem_top a⟩, fun x y =>
    m.1.2.map_mul ⟨x, htop.symm ▸ Subgroup.mem_top x⟩ ⟨y, htop.symm ▸ Subgroup.mem_top y⟩⟩, ?_⟩
  rcases m.2 with ⟨hxm, hωm⟩
  change m.1.2 ⟨x₀, htop.symm ▸ Subgroup.mem_top x₀⟩ ≠ 1
  have : (⟨x₀, htop.symm ▸ Subgroup.mem_top x₀⟩ : m.1.1) = ⟨x₀, hxm⟩ := rfl
  rw [this, hωm]; exact hω1

private lemma gal_zpow_fix {M : Type*} [Field M] [Algebra ℚ M] (g : Gal(M/ℚ)) (x : M)
    (h1 : g x = x) (m : ℤ) : (g ^ m) x = x := by
  have hnat : ∀ n : ℕ, (g ^ n) x = x := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ']; exact (congrArg g ih).trans h1
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
    change (g ^ (n + 1))⁻¹ x = x
    exact (congrArg (fun u => (g ^ (n + 1))⁻¹ u) (hnat (n + 1))).symm.trans
      ((g ^ (n + 1)).symm_apply_apply x)

private noncomputable def kummerCocycle :
    cocycles1 3 (cyclotomicZp 3 cmK) (maxUnramifiedOutside 3 cmK) := by
  let M := maxUnramifiedOutside 3 cmK
  let L := cyclotomicZp 3 cmK
  let βM : M := ⟨betaQ, betaQ_mem_KSigma⟩
  have hβM0 : βM ≠ 0 := fun h => betaQ_ne_zero (congrArg Subtype.val h)
  let βU : Mˣ := Units.mk0 βM hβM0
  have hαL : alphaQ ∈ L := (le_sup_left : cmK ≤ L) alphaQ_mem_cmK
  let αM : M := ⟨alphaQ, Kinf_le_KSigma hαL⟩
  have hβ3 : βM ^ 3 = αM := Subtype.ext betaQ_cubed
  let f : relGal L M → muPInfty 3 M := fun σ =>
    ⟨Units.map σ.1.toRingHom.toMonoidHom βU * βU⁻¹, 1, by
      rw [pow_one, mul_pow, inv_pow, ← map_pow]
      apply Units.ext
      rw [Units.val_mul, Units.coe_map, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, Units.val_one]
      change σ.1 (βM ^ 3) * (βM ^ 3)⁻¹ = 1
      rw [hβ3, σ.2 αM hαL, mul_inv_cancel₀ (fun h => alphaQ_ne_zero (congrArg Subtype.val h))]⟩
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic ℚ M := Algebra.IsAlgebraic.of_injective
    (IntermediateField.val M) (IntermediateField.val M).injective
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({βM} : Set M)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic βM).isIntegral
  have hHo : IsOpen ((IntermediateField.adjoin ℚ ({βM} : Set M)).fixingSubgroup : Set Gal(M/ℚ)) :=
    (IntermediateField.adjoin ℚ ({βM} : Set M)).fixingSubgroup_isOpen
  have hflc : IsLocallyConstant f := (IsLocallyConstant.iff_exists_open f).mpr fun σ => by
    let S : Set Gal(M/ℚ) := {g | g βM = σ.1 βM}
    have hSo : IsOpen S := by
      let Hβ : Subgroup Gal(M/ℚ) := (IntermediateField.adjoin ℚ ({βM} : Set M)).fixingSubgroup
      have heq : S = (fun g : Gal(M/ℚ) => σ.1⁻¹ * g) ⁻¹' (Hβ : Set Gal(M/ℚ)) := by
        ext g
        constructor
        · rintro hg ⟨y, hy⟩
          change (σ.1⁻¹ * g) y = y
          have h1 : (σ.1⁻¹ * g) βM = βM := by
            change σ.1.symm (g βM) = βM; rw [show g βM = σ.1 βM from hg, σ.1.symm_apply_apply]
          have hle : IntermediateField.adjoin ℚ ({βM} : Set M) ≤
              IntermediateField.fixedField (Subgroup.zpowers (σ.1⁻¹ * g)) :=
            IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr fun z => by
              rcases Subgroup.mem_zpowers_iff.mp z.2 with ⟨k, hk⟩
              change z.1 βM = βM; rw [← hk]; exact gal_zpow_fix (σ.1⁻¹ * g) βM h1 k)
          exact hle hy ⟨σ.1⁻¹ * g, Subgroup.mem_zpowers _⟩
        · intro hg
          have h1 : (σ.1⁻¹ * g) βM = βM := hg ⟨βM, IntermediateField.mem_adjoin_simple_self ℚ βM⟩
          change g βM = σ.1 βM
          simpa using congrArg σ.1 h1
      rw [heq]; exact hHo.preimage (continuous_const.mul continuous_id)
    refine ⟨Subtype.val ⁻¹' S, hSo.preimage continuous_subtype_val, rfl, fun τ hτ => ?_⟩
    apply Subtype.ext; apply Units.ext
    change τ.1 βM * βM⁻¹ = σ.1 βM * βM⁻¹
    rw [show τ.1 βM = σ.1 βM from hτ]
  refine ⟨f, hflc, fun σ τ => ?_⟩
  apply Subtype.ext; apply Units.ext
  change σ.1 (τ.1 βM) * βM⁻¹ = (σ.1 βM * βM⁻¹) * σ.1 (τ.1 βM * βM⁻¹)
  have hσβ0 : σ.1 βM ≠ 0 := fun h => hβM0 (by simpa using congrArg σ.1.symm h)
  rw [map_mul, map_inv₀]; field_simp

private lemma kummerCocycle_val (σ : relGal (cyclotomicZp 3 cmK) (maxUnramifiedOutside 3 cmK)) :
    ((kummerCocycle.1 σ).1 : maxUnramifiedOutside 3 cmK) =
      σ.1 ⟨betaQ, betaQ_mem_KSigma⟩ * (⟨betaQ, betaQ_mem_KSigma⟩ : maxUnramifiedOutside 3 cmK)⁻¹ :=
  rfl

private lemma kummerClass_mem_minus :
    (QuotientGroup.mk kummerCocycle :
      galoisH1 3 (cyclotomicZp 3 cmK) (maxUnramifiedOutside 3 cmK)) ∈
      galoisH1Minus 3 cmK cmKplus := by
  let M := maxUnramifiedOutside 3 cmK
  let L := cyclotomicZp 3 cmK
  let βM : M := ⟨betaQ, betaQ_mem_KSigma⟩
  have hβM0 : βM ≠ 0 := fun h => betaQ_ne_zero (congrArg Subtype.val h)
  let βU : Mˣ := Units.mk0 βM hβM0
  let αM : M := ⟨alphaQ, Kinf_le_KSigma ((le_sup_left : cmK ≤ L) alphaQ_mem_cmK)⟩
  have hβ3 : βM ^ 3 = αM := Subtype.ext betaQ_cubed
  have hθM : theta ∈ M := Kinf_le_KSigma ((le_sup_left : cmK ≤ L)
    (IntermediateField.mem_adjoin_simple_self ℚ theta))
  let θM : M := ⟨theta, hθM⟩
  simp only [galoisH1Minus, Subgroup.mem_iInf]
  intro c hc
  have hcθ : c θM = -θM := by
    have hsq : (c θM) ^ 2 = θM ^ 2 := by
      have h2 : θM ^ 2 = -2 := Subtype.ext theta_sq
      rw [← map_pow, h2, map_neg, map_ofNat]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left fun hpos => ?_
    rcases hc.2.1 with ⟨x, hxK, hcx⟩
    have hfixK : cmK ≤
        { carrier := {z | ∃ hz : z ∈ M, c ⟨z, hz⟩ = ⟨z, hz⟩}
          add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨M.add_mem ha hb, by
            change c (⟨_, ha⟩ + ⟨_, hb⟩) = _; rw [map_add, ea, eb]; rfl⟩
          zero_mem' := ⟨M.zero_mem, by change c 0 = 0; exact map_zero c⟩
          mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨M.mul_mem ha hb, by
            change c (⟨_, ha⟩ * ⟨_, hb⟩) = _; rw [map_mul, ea, eb]; rfl⟩
          one_mem' := ⟨M.one_mem, by change c 1 = 1; exact map_one c⟩
          inv_mem' := fun {a} ⟨ha, ea⟩ => ⟨M.inv_mem ha, by
            let u : M := ⟨a, ha⟩; exact (map_inv₀ c u).trans (congrArg Inv.inv ea)⟩
          algebraMap_mem' := fun q => ⟨M.algebraMap_mem q, c.commutes q⟩ } :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨hθM, hpos⟩)
    exact hcx (hfixK hxK).2
  have hcα : c αM = αM⁻¹ := by
    have hαeq : αM = (1 + θM) / (1 - θM) := Subtype.ext rfl
    rw [hαeq, map_div₀, map_add, map_sub, map_one, hcθ, inv_div]
    congr 1 <;> ring
  let ζ : muPInfty 3 M := ⟨Units.map c.toRingHom.toMonoidHom βU * βU, 1, by
    rw [pow_one, mul_pow, ← map_pow]; apply Units.ext
    rw [Units.val_mul, Units.coe_map, Units.val_pow_eq_pow_val, Units.val_one]
    change c (βM ^ 3) * βM ^ 3 = 1
    rw [hβ3, hcα, inv_mul_cancel₀ (fun h => alphaQ_ne_zero (congrArg Subtype.val h))]⟩
  show QuotientGroup.mk (conjCocycles1 c hc.2.2 kummerCocycle) =
    QuotientGroup.mk (kummerCocycle⁻¹)
  rw [QuotientGroup.eq]
  refine ⟨ζ⁻¹, fun σ => Subtype.ext (Units.ext ?_)⟩
  have hcβ0 : c βM ≠ 0 := fun h => hβM0 (by simpa using congrArg c.symm h)
  have hσβ0 : σ.1 βM ≠ 0 := fun h => hβM0 (by simpa using congrArg σ.1.symm h)
  have hσcβ0 : σ.1 (c βM) ≠ 0 := fun h => hcβ0 (by simpa using congrArg σ.1.symm h)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply,
    Units.val_mul, Units.val_inv_eq_inv_val, inv_inv, map_inv]
  have h1 : (((conjCocycles1 c hc.2.2 kummerCocycle).1 σ).1 : M) =
      σ.1 (c βM) * (c βM)⁻¹ := by
    change c (((kummerCocycle.1 ((conjRelGal c hc.2.2).symm σ)).1 : M)) = _
    rw [kummerCocycle_val, map_mul, map_inv₀]
    have hcc : c ((c⁻¹ * σ.1 * c) βM) = σ.1 (c βM) := by
      change (c * (c⁻¹ * σ.1 * c)) βM = (σ.1 * c) βM
      rw [← mul_assoc c (c⁻¹ * σ.1) c, mul_inv_cancel_left]
    exact congrArg (· * (c βM)⁻¹) hcc
  have h3 : ((galActMu σ.1 ζ).1 : M) = σ.1 (c βM) * σ.1 βM := by
    change σ.1 (c βM * βM) = _; exact map_mul σ.1 (c βM) βM
  have h4 : (ζ.1 : M) = c βM * βM := rfl
  have h2 : ((kummerCocycle.1 σ).1 : M) = σ.1 βM * βM⁻¹ := kummerCocycle_val σ
  rw [h1, h2, h3, h4]
  field_simp

private lemma kummerCocycle_not_coboundary :
    kummerCocycle ∉ coboundaries1 3 (cyclotomicZp 3 cmK) (maxUnramifiedOutside 3 cmK) := by
  rintro ⟨η, hη⟩
  let M := maxUnramifiedOutside 3 cmK
  let L := cyclotomicZp 3 cmK
  let βM : M := ⟨betaQ, betaQ_mem_KSigma⟩
  have hβM0 : βM ≠ 0 := fun h => betaQ_ne_zero (congrArg Subtype.val h)
  have hfix : ∀ σ : relGal L M, σ.1 (βM * (η.1 : M)⁻¹) = βM * (η.1 : M)⁻¹ := fun σ => by
    have h := congrArg (fun u : muPInfty 3 M => (u.1 : M)) (hη σ)
    have hrhs : (((galActMu σ.1 η * η⁻¹ : muPInfty 3 M).1 : Mˣ) : M) =
        σ.1 (η.1 : M) * (η.1 : M)⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]; rfl
    have h' : σ.1 βM * βM⁻¹ = σ.1 (η.1 : M) * (η.1 : M)⁻¹ :=
      (kummerCocycle_val σ).symm.trans (h.trans hrhs)
    have hη0 : (η.1 : M) ≠ 0 := Units.ne_zero η.1
    have hση0 : σ.1 (η.1 : M) ≠ 0 :=
      fun h0 => hη0 (σ.1.injective (h0.trans σ.1.map_zero.symm))
    have hσβ : σ.1 βM = σ.1 (η.1 : M) * (η.1 : M)⁻¹ * βM :=
      ((inv_mul_cancel_right₀ hβM0 (σ.1 βM)).symm).trans (congrArg (· * βM) h')
    rw [map_mul, map_inv₀, hσβ]
    calc σ.1 (η.1 : M) * (η.1 : M)⁻¹ * βM * (σ.1 (η.1 : M))⁻¹
        = (σ.1 (η.1 : M) * (σ.1 (η.1 : M))⁻¹) * (βM * (η.1 : M)⁻¹) := by ring
      _ = βM * (η.1 : M)⁻¹ := by rw [mul_inv_cancel₀ hση0, one_mul]
  have hinL : ((βM * (η.1 : M)⁻¹ : M) : Qbar) ∈ L := fixed_by_relGal normal_KSigma hfix
  let Kmu : IntermediateField ℚ Qbar :=
    IntermediateField.adjoin ℚ ({theta} ∪ {z : Qbar | ∃ n : ℕ, z ^ (3 ^ n) = 1})
  have hLKmu : L ≤ Kmu := sup_le
    (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (IntermediateField.subset_adjoin ℚ _ (Or.inl rfl))))
    (sSup_le fun F hF => hF.1.trans (IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_right))
  have hηKmu : ((η.1 : M) : Qbar) ∈ Kmu := by
    rcases η.2 with ⟨n, hn⟩
    exact IntermediateField.subset_adjoin ℚ _
      (Or.inr ⟨n, congrArg Subtype.val (congrArg Units.val hn)⟩)
  have hη0 : ((η.1 : M) : Qbar) ≠ 0 := fun h0 => Units.ne_zero η.1 (Subtype.ext h0)
  have hβeq : betaQ = ((βM * (η.1 : M)⁻¹ : M) : Qbar) * ((η.1 : M) : Qbar) :=
    (inv_mul_cancel_right₀ hη0 betaQ).symm
  exact betaQ_not_mem_K_mu3 (hβeq ▸ Kmu.mul_mem (hLKmu hinL) hηKmu)

private lemma kummerCocycle_cubed : kummerCocycle ^ 3 = 1 := by
  let M := maxUnramifiedOutside 3 cmK
  let L := cyclotomicZp 3 cmK
  let βM : M := ⟨betaQ, betaQ_mem_KSigma⟩
  have hαL : alphaQ ∈ L := (le_sup_left : cmK ≤ L) alphaQ_mem_cmK
  let αM : M := ⟨alphaQ, Kinf_le_KSigma hαL⟩
  have hβ3 : βM ^ 3 = αM := Subtype.ext betaQ_cubed
  have hαM0 : αM ≠ 0 := fun h => alphaQ_ne_zero (congrArg Subtype.val h)
  refine Subtype.ext (funext fun σ => Subtype.ext (Units.ext ?_))
  have hpow : (((kummerCocycle ^ 3).1 σ).1 : M) = ((kummerCocycle.1 σ).1 : M) ^ 3 := rfl
  rw [hpow, kummerCocycle_val, mul_pow, inv_pow, ← map_pow, hβ3, σ.2 αM hαL]
  exact mul_inv_cancel₀ hαM0

private lemma nontrivial_dual_of_order_three {A : Type*} [CommGroup A]
    (H : Subgroup A) {q₀ : A} (hmem : q₀ ∈ H) (hq1 : q₀ ≠ 1) (hq3 : q₀ ^ 3 = 1) :
    Nontrivial (pontryaginDual H) := by
  let x₀ : H := ⟨q₀, hmem⟩
  have hx1 : x₀ ≠ 1 := fun h => hq1 (congrArg Subtype.val h)
  have hx3 : x₀ ^ 3 = 1 := Subtype.ext hq3
  obtain ⟨φ, hφ⟩ := exists_nontrivial_char hx1 hx3
  exact ⟨⟨φ, 1, fun heq => hφ (congrFun (congrArg Subtype.val heq) x₀)⟩⟩

private lemma kummerClass_ne_one :
    (QuotientGroup.mk kummerCocycle :
      galoisH1 3 (cyclotomicZp 3 cmK) (maxUnramifiedOutside 3 cmK)) ≠ 1 :=
  fun h1 => kummerCocycle_not_coboundary ((QuotientGroup.eq_one_iff kummerCocycle).mp h1)

private lemma kummerClass_cubed :
    (QuotientGroup.mk kummerCocycle :
      galoisH1 3 (cyclotomicZp 3 cmK) (maxUnramifiedOutside 3 cmK)) ^ 3 = 1 := by
  have h1 : (QuotientGroup.mk (kummerCocycle ^ 3) :
      galoisH1 3 (cyclotomicZp 3 cmK) (maxUnramifiedOutside 3 cmK)) =
      (QuotientGroup.mk kummerCocycle) ^ 3 := rfl
  rw [← h1, kummerCocycle_cubed]; rfl

private lemma nontrivial_dual_H1Minus :
    Nontrivial (pontryaginDual (galoisH1Minus 3 cmK cmKplus)) :=
  nontrivial_dual_of_order_three (galoisH1Minus 3 cmK cmKplus) kummerClass_mem_minus
    kummerClass_ne_one kummerClass_cubed

private abbrev IsUnramRat (F : IntermediateField ℚ Qbar) : Prop :=
  IsUnramifiedOutside 3 (⊥ : IntermediateField ℚ Qbar)
    (IntermediateField.extendScalars (bot_le : (⊥ : IntermediateField ℚ Qbar) ≤ F))

private lemma isGalois_of_normal {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [FiniteDimensional K L] [Normal K L] : IsGalois K L :=
  { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
    to_normal := inferInstance }

private lemma card_gal_rat (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] [Normal ℚ F] :
    Nat.card Gal(F/ℚ) = Module.finrank ℚ F := by
  have : IsGalois ℚ F := isGalois_of_normal
  exact IsGalois.card_aut_eq_finrank ℚ F

private lemma pow_natCard {G : Type*} [Group G] [Finite G] (x : G) : x ^ Nat.card G = 1 := by
  have _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one

private lemma finrank_eq_card_fixing {M : IntermediateField ℚ Qbar}
    [FiniteDimensional ℚ M] [Normal ℚ M] (F0 : IntermediateField ℚ M) :
    Module.finrank F0 M = Nat.card F0.fixingSubgroup := by
  have : IsGalois ℚ M := isGalois_of_normal
  have h1 := IntermediateField.finrank_fixedField_eq_card F0.fixingSubgroup
  rwa [IsGalois.fixedField_fixingSubgroup F0] at h1

private lemma ideal_nf_prod {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (hI0 : I ≠ ⊥) :
    (UniqueFactorizationMonoid.normalizedFactors I).prod = I := by
  have hnf : ∀ f : Multiset (Ideal R), (∀ b ∈ f, Prime b) →
      UniqueFactorizationMonoid.normalizedFactors f.prod = f := fun f => by
    induction f using Multiset.induction_on with
    | empty => intro _; exact UniqueFactorizationMonoid.normalizedFactors_one
    | cons P t ih =>
      intro hf
      have hP : Prime P := hf P (Multiset.mem_cons_self P t)
      have ht : ∀ Q ∈ t, Prime Q := fun Q hQ => hf Q (Multiset.mem_cons_of_mem hQ)
      have ht0 : t.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => (ht 0 h0).ne_zero rfl
      rw [Multiset.prod_cons, UniqueFactorizationMonoid.normalizedFactors_mul hP.ne_zero ht0,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP.irreducible,
        associated_iff_eq.mp (normalize_associated P), ih ht, Multiset.singleton_add]
  obtain ⟨f, hf, hfa⟩ := UniqueFactorizationMonoid.exists_prime_factors I hI0
  have heq : f.prod = I := associated_iff_eq.mp hfa
  rw [← heq, hnf f hf]

private lemma mem_mul_of_mem_sup_normal {G : Type*} [Group G] {N H : Subgroup G}
    (hN : N.Normal) {x : G} (hx : x ∈ N ⊔ H) : ∃ a ∈ N, ∃ b ∈ H, a * b = x := by
  let S : Subgroup G :=
    { carrier := {g | ∃ a ∈ N, ∃ b ∈ H, a * b = g}
      one_mem' := ⟨1, N.one_mem, 1, H.one_mem, mul_one 1⟩
      mul_mem' := fun ⟨a₁, ha₁, b₁, hb₁, e₁⟩ ⟨a₂, ha₂, b₂, hb₂, e₂⟩ =>
        ⟨a₁ * (b₁ * a₂ * b₁⁻¹), N.mul_mem ha₁ (hN.conj_mem a₂ ha₂ b₁),
         b₁ * b₂, H.mul_mem hb₁ hb₂, by rw [← e₁, ← e₂]; group⟩
      inv_mem' := fun ⟨a, ha, b, hb, e⟩ =>
        ⟨b⁻¹ * a⁻¹ * b, by simpa using hN.conj_mem a⁻¹ (N.inv_mem ha) b⁻¹,
         b⁻¹, H.inv_mem hb, by rw [← e]; group⟩ }
  have hle : N ⊔ H ≤ S := sup_le
    (fun a ha => ⟨a, ha, 1, H.one_mem, mul_one a⟩)
    (fun b hb => ⟨1, N.one_mem, b, hb, one_mul b⟩)
  exact hle hx

private lemma normal_sup_of_normal {K : Type*} [Field K] [Algebra K Qbar]
    [Algebra ℚ K] [IsScalarTower ℚ K Qbar]
    (F₁ F₂ : IntermediateField K Qbar) (hn1 : Normal K F₁) (hn2 : Normal K F₂) :
    Normal K ↥(F₁ ⊔ F₂) := by
  have : Normal K F₁ := hn1
  have : Normal K F₂ := hn2
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let _ : Algebra.IsAlgebraic K F₁ := Algebra.IsAlgebraic.of_injective F₁.val F₁.val.injective
  let _ : Algebra.IsAlgebraic K F₂ := Algebra.IsAlgebraic.of_injective F₂.val F₂.val.injective
  have hstab : ∀ (f : Qbar →ₐ[K] Qbar) (z : Qbar), z ∈ F₁ ⊔ F₂ → f z ∈ F₁ ⊔ F₂ := fun f => by
    have hle : F₁ ⊔ F₂ ≤ (F₁ ⊔ F₂).comap f := sup_le
      (fun x hx => by
        let r : F₁ →ₐ[K] F₁ := f.restrictNormal' F₁
        have hc : (r ⟨x, hx⟩ : Qbar) = f x := f.restrictNormal_commutes F₁ ⟨x, hx⟩
        change f x ∈ F₁ ⊔ F₂; rw [← hc]; exact (le_sup_left : F₁ ≤ F₁ ⊔ F₂) (r ⟨x, hx⟩).2)
      (fun x hx => by
        let r : F₂ →ₐ[K] F₂ := f.restrictNormal' F₂
        have hc : (r ⟨x, hx⟩ : Qbar) = f x := f.restrictNormal_commutes F₂ ⟨x, hx⟩
        change f x ∈ F₁ ⊔ F₂; rw [← hc]; exact (le_sup_right : F₂ ≤ F₁ ⊔ F₂) (r ⟨x, hx⟩).2)
    exact fun z hz => hle hz
  classical
  let M := F₁ ⊔ F₂
  let _ : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.of_injective M.val M.val.injective
  refine Normal.mk fun x => ?_
  have hxI : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hsp : ((minpoly K x).map (algebraMap K Qbar)).Splits := IsAlgClosed.splits _
  have hmx : minpoly K (x : Qbar) = minpoly K x := minpoly.algHom_eq M.val M.val.injective x
  have hsub : ((minpoly K x).map (algebraMap K Qbar)).roots.toFinset ⊆
      (((minpoly K x).map (algebraMap K M)).roots.map M.val.toRingHom).toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots
      (Polynomial.map_ne_zero (minpoly.ne_zero hxI)), Polynomial.IsRoot,
      Polynomial.eval_map, ← Polynomial.aeval_def] at hr
    have hrI : IsIntegral K r := ⟨minpoly K x, minpoly.monic hxI, hr⟩
    have hmr : minpoly K (x : Qbar) = minpoly K r :=
      hmx.trans (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxI) hr (minpoly.monic
        hxI))
    have hxQI : IsIntegral K (x : Qbar) := hxI.map M.val
    let pb1 := IntermediateField.adjoin.powerBasis hxQI
    let pb2 := IntermediateField.adjoin.powerBasis hrI
    have hmp : minpoly K pb1.gen = minpoly K pb2.gen := by
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen]
      have e1 := minpoly.algHom_eq (IntermediateField.adjoin K ({(x : Qbar)} : Set Qbar)).val
        (IntermediateField.adjoin K ({(x : Qbar)} : Set Qbar)).val.injective
        (IntermediateField.AdjoinSimple.gen K (x : Qbar))
      have e2 := minpoly.algHom_eq (IntermediateField.adjoin K ({r} : Set Qbar)).val
        (IntermediateField.adjoin K ({r} : Set Qbar)).val.injective
        (IntermediateField.AdjoinSimple.gen K r)
      exact e1.symm.trans (hmr.trans e2)
    let A := IntermediateField.adjoin K ({(x : Qbar)} : Set Qbar)
    let σ : A →ₐ[K] Qbar :=
      (IntermediateField.adjoin K ({r} : Set Qbar)).val.comp (pb1.equivOfMinpoly pb2 hmp).toAlgHom
    have halgA : Algebra.IsAlgebraic A Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) A
    let algσ : Algebra A Qbar := σ.toRingHom.toAlgebra
    have htf : @Module.IsTorsionFree A Qbar _ _ algσ.toModule :=
      @Module.IsTorsionFree.mk A Qbar _ _ algσ.toModule fun a ha u v huv => by
        have h0 : σ a * (u - v) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr huv
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
          fun h => ha.ne_zero (σ.injective (h.trans σ.map_zero.symm)))
    let e : @AlgHom A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ :=
      @IsAlgClosed.lift Qbar _ _ A _ _ Qbar _ _ A.instAlgebraSubtypeMem algσ inferInstance htf
        halgA
    have he : ∀ y : A, (@AlgHom.toRingHom A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ e) y.1 =
      σ y :=
      fun y => @AlgHom.commutes A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ e y
    let f : Qbar →ₐ[K] Qbar :=
      { toRingHom := @AlgHom.toRingHom A Qbar Qbar _ _ _ A.instAlgebraSubtypeMem algσ e
        commutes' := fun k => (he (algebraMap K A k)).trans (σ.commutes k) }
    have hfx : f (x : Qbar) = r := by
      have h1 := he (IntermediateField.AdjoinSimple.gen K (x : Qbar))
      have h2 := congrArg Subtype.val (pb1.equivOfMinpoly_gen pb2 hmp)
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen] at h2
      exact h1.trans h2
    have hrM : r ∈ M := hfx ▸ hstab f (x : Qbar) x.2
    rw [Multiset.mem_toFinset, Multiset.mem_map]
    refine ⟨⟨r, hrM⟩, ?_, rfl⟩
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hxI)), Polynomial.IsRoot]
    apply M.val.injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map]
    have hc : M.val.toRingHom.comp (algebraMap K M) = algebraMap K Qbar := RingHom.ext fun _ => rfl
    rw [hc, Polynomial.eval_map, ← Polynomial.aeval_def]; exact hr
  have hsep : (minpoly K x).Separable := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    exact (minpoly.irreducible hxI).separable
  have hnd := Polynomial.nodup_roots (hsep.map (f := algebraMap K Qbar))
  have hlec : ((minpoly K x).map (algebraMap K Qbar)).roots.card ≤
      ((minpoly K x).map (algebraMap K M)).roots.card :=
    ((Multiset.toFinset_card_of_nodup hnd).symm.le.trans (Finset.card_le_card hsub)).trans
      ((Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le)
  have hgec := Polynomial.card_roots' ((minpoly K x).map (algebraMap K M))
  rw [Polynomial.splits_iff_card_roots] at hsp ⊢
  change ((minpoly K x).map (algebraMap K M)).roots.card =
    ((minpoly K x).map (algebraMap K M)).natDegree
  rw [Polynomial.natDegree_map] at hsp hgec ⊢; omega

private lemma restrict_gal_of_le {F M : IntermediateField ℚ Qbar} [FiniteDimensional ℚ F]
    [Normal ℚ F] (hle : F ≤ M) :
    ∃ r : Gal(M/ℚ) →* Gal(F/ℚ), ∀ (g : Gal(M/ℚ)) (y : F),
      ((r g y : F) : Qbar) = ((g ⟨y.1, hle y.2⟩ : M) : Qbar) := by
  let inc : F →ₐ[ℚ] M :=
    { toRingHom :=
        { toFun := fun z => ⟨z.1, hle z.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      commutes' := fun _ => rfl }
  let _ : Algebra F M := inc.toRingHom.toAlgebra
  have : IsScalarTower ℚ F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨AlgEquiv.restrictNormalHom F, fun g y =>
    congrArg Subtype.val (g.restrictNormal_commutes F y)⟩

private lemma ramif_over_bot_eq_rat (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]
    (Q : Ideal (NumberField.RingOfIntegers F)) (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) :
    (Q : Ideal (NumberField.RingOfIntegers
      (IntermediateField.extendScalars (bot_le : (⊥ : IntermediateField ℚ Qbar) ≤
        F)))).ramificationIdx
      (NumberField.RingOfIntegers (⊥ : IntermediateField ℚ Qbar)) =
    Q.ramificationIdx (NumberField.RingOfIntegers ℚ) := by
  let B : IntermediateField ℚ Qbar := ⊥
  let FB := IntermediateField.extendScalars (bot_le : B ≤ F)
  let e : ℚ ≃+* B := (IntermediateField.botEquiv ℚ Qbar).symm.toRingEquiv
  let eO : NumberField.RingOfIntegers ℚ ≃+* NumberField.RingOfIntegers B :=
    { toFun := fun x => ⟨e x.1, x.2.map (IntermediateField.botEquiv ℚ Qbar).symm.toAlgHom⟩
      invFun := fun y => ⟨e.symm y.1, y.2.map (IntermediateField.botEquiv ℚ Qbar).toAlgHom⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun a b => Subtype.ext (e.map_mul a.1 b.1)
      map_add' := fun a b => Subtype.ext (e.map_add a.1 b.1) }
  have hcomp : (algebraMap (NumberField.RingOfIntegers B) (NumberField.RingOfIntegers FB)).comp
      eO.toRingHom = algebraMap (NumberField.RingOfIntegers ℚ) (NumberField.RingOfIntegers F) :=
    RingHom.ext fun x => Subtype.ext rfl
  have hmap : Ideal.map (algebraMap (NumberField.RingOfIntegers B) (NumberField.RingOfIntegers FB))
      (Ideal.under (NumberField.RingOfIntegers B) (Q : Ideal (NumberField.RingOfIntegers FB))) =
      Ideal.map (algebraMap (NumberField.RingOfIntegers ℚ) (NumberField.RingOfIntegers F))
      (Ideal.under (NumberField.RingOfIntegers ℚ) Q) := by
    have hu : Ideal.map eO.toRingHom (Ideal.under (NumberField.RingOfIntegers ℚ) Q) =
        Ideal.under (NumberField.RingOfIntegers B) (Q : Ideal (NumberField.RingOfIntegers
          FB)) := by
      ext b; constructor
      · intro hb
        refine (Ideal.map_le_iff_le_comap.mpr fun a ha => ?_) hb
        change ((algebraMap _ (NumberField.RingOfIntegers FB)).comp eO.toRingHom) a ∈ Q
        rw [hcomp]; exact ha
      · intro hb
        have ha : eO.symm b ∈ Ideal.under (NumberField.RingOfIntegers ℚ) Q := by
          change (algebraMap (NumberField.RingOfIntegers ℚ) (NumberField.RingOfIntegers F))
            (eO.symm b) ∈ Q
          rw [← hcomp]; change algebraMap _ _ (eO (eO.symm b)) ∈ Q
          rw [eO.apply_symm_apply]; exact hb
        exact Ideal.mem_map_iff_of_surjective _ eO.surjective |>.mpr
          ⟨eO.symm b, ha, eO.apply_symm_apply b⟩
    rw [← hu, Ideal.map_map]; exact congrArg (Ideal.map · _) hcomp
  let pQ : Ideal (NumberField.RingOfIntegers ℚ) := Ideal.under (NumberField.RingOfIntegers ℚ) Q
  let pB : Ideal (NumberField.RingOfIntegers B) :=
    Ideal.under (NumberField.RingOfIntegers B) (Q : Ideal (NumberField.RingOfIntegers FB))
  let _ : FiniteDimensional ℚ FB := ‹FiniteDimensional ℚ F›
  have : NumberField F := {}
  let _ : FiniteDimensional ℚ B := inferInstance
  have : NumberField B := {}
  have : NumberField FB := {}
  have : Q.IsPrime := hQp
  have : (Q : Ideal (NumberField.RingOfIntegers FB)).IsPrime := hQp
  have : Q.LiesOver pQ := ⟨rfl⟩
  have : (Q : Ideal (NumberField.RingOfIntegers FB)).LiesOver pB := ⟨rfl⟩
  have hpQ0 : pQ ≠ ⊥ := under_ne_bot Q hQp hQ0
  have hpB0 : pB ≠ ⊥ :=
    under_ne_bot (R :=
      NumberField.RingOfIntegers B) (Q : Ideal (NumberField.RingOfIntegers FB)) hQp hQ0
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (p := pB)
        (q := (Q : Ideal (NumberField.RingOfIntegers FB))) (hp := hpB0),
      ← Ideal.ramificationIdx'_eq_ramificationIdx (p := pQ) (q := Q) (hp := hpQ0)]
  unfold Ideal.ramificationIdx'
  have hiff : ∀ n : ℕ,
      Ideal.map (algebraMap (NumberField.RingOfIntegers B) (NumberField.RingOfIntegers FB))
        (Ideal.under (NumberField.RingOfIntegers B) (Q : Ideal (NumberField.RingOfIntegers FB))) ≤
        (Q : Ideal (NumberField.RingOfIntegers FB)) ^ n ↔
      Ideal.map (algebraMap (NumberField.RingOfIntegers ℚ) (NumberField.RingOfIntegers F))
        (Ideal.under (NumberField.RingOfIntegers ℚ) Q) ≤ Q ^ n := fun n =>
    ⟨fun h x hx => h (hmap.symm ▸ hx), fun h x hx => h (hmap ▸ hx)⟩
  exact congrArg sSup (Set.ext hiff)

private lemma fd_sup {K : Type*} [Field K] [Algebra K Qbar]
    (F₁ F₂ : IntermediateField K Qbar) [FiniteDimensional K F₁] [FiniteDimensional K F₂] :
    FiniteDimensional K ↥(F₁ ⊔ F₂) :=
  IntermediateField.finiteDimensional_sup F₁ F₂

private lemma bij_of_inj_of_natCard {α β : Type*} [Finite α] [Finite β] {f : α → β}
    (hf : Function.Injective f) (hc : Nat.card α = Nat.card β) : Function.Bijective f := by
  classical
  have _ := Fintype.ofFinite α
  have _ := Fintype.ofFinite β
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc]⟩

private lemma two_pow_lifting_three (k : ℕ) :
    ∃ m : ℕ, 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * m ∧ ¬ 3 ∣ m := by
  induction k with
  | zero => exact ⟨1, by norm_num, by omega⟩
  | succ k ih =>
    rcases ih with ⟨m, hm, hnd⟩
    refine ⟨m + 3 ^ (k + 1) * m ^ 2 + 3 ^ (2 * k + 1) * m ^ 3, ?_, ?_⟩
    · have hexp : 2 * 3 ^ (k + 1) = (2 * 3 ^ k) * 3 := by ring
      rw [hexp, pow_mul, hm]
      have h1 : 3 ^ (k + 1 + 1) * (3 ^ (k + 1) * m ^ 2) = 3 * (3 ^ (k + 1) * m) ^ 2 := by
        calc 3 ^ (k + 1 + 1) * (3 ^ (k + 1) * m ^ 2)
            = 3 * (3 ^ (k + 1) * 3 ^ (k + 1)) * m ^ 2 := by ring
          _ = 3 * (3 ^ (k + 1) * m) ^ 2 := by ring
      have h2 : 3 ^ (k + 1 + 1) * (3 ^ (2 * k + 1) * m ^ 3) = (3 ^ (k + 1) * m) ^ 3 := by
        have hp : (k + 1 + 1) + (2 * k + 1) = (k + 1) * 3 := by omega
        calc 3 ^ (k + 1 + 1) * (3 ^ (2 * k + 1) * m ^ 3)
            = 3 ^ ((k + 1 + 1) + (2 * k + 1)) * m ^ 3 := by rw [pow_add]; ring
          _ = (3 ^ (k + 1)) ^ 3 * m ^ 3 := by rw [hp, pow_mul]
          _ = (3 ^ (k + 1) * m) ^ 3 := by ring
      linear_combination h1 + h2
    · intro hd
      apply hnd
      have hsub : 3 ∣ 3 ^ (k + 1) * m ^ 2 + 3 ^ (2 * k + 1) * m ^ 3 := by
        refine dvd_add (dvd_mul_of_dvd_left ⟨3 ^ k, by ring⟩ _)
          (dvd_mul_of_dvd_left ⟨3 ^ (2 * k), by ring⟩ _)
      exact (Nat.dvd_add_iff_left hsub).mpr (by rwa [← add_assoc])

private lemma zmod_three_pow_units_cyclic (n : ℕ) :
    IsCyclic (ZMod (3 ^ (n + 1)))ˣ := by
  have hne : Fact (0 < 3 ^ (n + 1)) := ⟨pow_pos (by norm_num) _⟩
  let _ := hne
  have hcop : Nat.Coprime 2 (3 ^ (n + 1)) :=
    (Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by omega) |>.pow_right _
  let u : (ZMod (3 ^ (n + 1)))ˣ := ZMod.unitOfCoprime 2 hcop
  have hcard : Fintype.card (ZMod (3 ^ (n + 1)))ˣ = 2 * 3 ^ n := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos n)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  have hord : orderOf u = 2 * 3 ^ n := by
    have hdvd : orderOf u ∣ 2 * 3 ^ n := hcard ▸ orderOf_dvd_card (x := u)
    by_contra hne_ord
    have hnot_odd : ¬ orderOf u ∣ 3 ^ n := fun ho => by
      have hu1 : u ^ (3 ^ n) = 1 := orderOf_dvd_iff_pow_eq_one.mp ho
      have hval : ((2 : ℕ) : ZMod (3 ^ (n + 1))) ^ (3 ^ n) = 1 := by
        simpa [u] using congrArg (fun x : (ZMod (3 ^ (n + 1)))ˣ => (x : ZMod (3 ^ (n + 1)))) hu1
      have hd3 : 3 ∣ 2 ^ (3 ^ n) - 1 := by
        have hpos : 1 ≤ 2 ^ (3 ^ n) := Nat.one_le_pow _ _ (by norm_num)
        have hd : 3 ^ (n + 1) ∣ 2 ^ (3 ^ n) - 1 := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one,
            hval, sub_self]
        exact dvd_trans ⟨3 ^ n, by ring⟩ hd
      have hmod : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := fun m => by
        induction m with
        | zero => norm_num
        | succ m ih =>
          have : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by ring
          rw [this]; omega
      have h3odd : ∃ m : ℕ, 3 ^ n = 2 * m + 1 := by
        have : Odd (3 ^ n) := (show Odd 3 from ⟨1, by ring⟩).pow
        exact this
      rcases h3odd with ⟨m, hm⟩
      rw [hm] at hd3
      rcases hd3 with ⟨c, hc⟩
      have hpos' : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_pow _ _ (by norm_num)
      have := hmod m
      omega
    cases n with
    | zero =>
      rcases (Nat.dvd_prime Nat.prime_two).mp (by simpa using hdvd) with h1 | h2
      · exact hnot_odd (by simp [h1])
      · exact hne_ord (by simpa using h2)
    | succ k =>
      have hd2 : orderOf u ∣ 2 * 3 ^ k := by
        have hgcd : Nat.Coprime 2 (3 ^ (k + 1)) :=
          ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by omega)).pow_right _
        have h2d : 2 ∣ orderOf u := by
          by_contra h2n
          have hc2 : Nat.Coprime (orderOf u) 2 :=
            (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2n |>.symm
          exact hnot_odd (hc2.dvd_of_dvd_mul_left hdvd)
        rcases h2d with ⟨t, ht⟩
        have htd : t ∣ 3 ^ (k + 1) := by
          refine Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) ?_
          simpa [ht] using hdvd
        rcases (Nat.dvd_prime_pow Nat.prime_three).mp htd with ⟨j, hjk, rfl⟩
        have hjlt : j ≤ k := by
          by_contra hgt
          have hjeq : j = k + 1 := by omega
          exact hne_ord (by rw [ht, hjeq])
        rw [ht]; exact mul_dvd_mul_left 2 (pow_dvd_pow 3 hjlt)
      have hu1 : u ^ (2 * 3 ^ k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
      have hval : ((2 : ℕ) : ZMod (3 ^ (k + 2))) ^ (2 * 3 ^ k) = 1 := by
        simpa [u] using congrArg (fun x : (ZMod (3 ^ (k + 2)))ˣ => (x : ZMod (3 ^ (k + 2)))) hu1
      obtain ⟨m, hm, hnd⟩ := two_pow_lifting_three k
      have hpos : 1 ≤ 2 ^ (2 * 3 ^ k) := Nat.one_le_pow _ _ (by norm_num)
      have hd : 3 ^ (k + 2) ∣ 2 ^ (2 * 3 ^ k) - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one,
          hval, sub_self]
      have hsub : 2 ^ (2 * 3 ^ k) - 1 = 3 ^ (k + 1) * m := by omega
      rw [hsub, show 3 ^ (k + 2) = 3 ^ (k + 1) * 3 by ring] at hd
      exact hnd ((Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) (k + 1))).mp hd)
  refine ⟨⟨u, fun x => ?_⟩⟩
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, hcard]
  exact Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top x)

private lemma natDeg_X_sq_add_X_add_one_pos : 0 < (X ^ 2 + X + C 1 : ℚ[X]).natDegree := by
  have h : (X ^ 2 + X + C 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  omega

private noncomputable def zeta3pow : ℕ → Qbar
  | 0 => Classical.choose (exists_root_of_monic natDeg_X_sq_add_X_add_one_pos)
  | n + 1 => Classical.choose (exists_cube_root (zeta3pow n))

private lemma zeta3pow_zero_quad : (zeta3pow 0) ^ 2 + zeta3pow 0 + 1 = 0 := by
  have h : aeval (zeta3pow 0) (X ^ 2 + X + C 1 : ℚ[X]) = 0 :=
    Classical.choose_spec (exists_root_of_monic natDeg_X_sq_add_X_add_one_pos)
  simpa [map_add, map_pow, aeval_X] using h

private lemma zeta3pow_succ_cubed (n : ℕ) : (zeta3pow (n + 1)) ^ 3 = zeta3pow n :=
  Classical.choose_spec (exists_cube_root (zeta3pow n))

private lemma zeta3pow_prim (n : ℕ) : IsPrimitiveRoot (zeta3pow n) (3 ^ (n + 1)) := by
  induction n with
  | zero =>
    have hq := zeta3pow_zero_quad
    have h3 : (zeta3pow 0) ^ 3 = 1 := by
      have : (zeta3pow 0) ^ 3 - 1 = (zeta3pow 0 - 1) * ((zeta3pow 0) ^ 2 + zeta3pow 0 + 1) := by
        ring
      rw [hq, mul_zero] at this; exact sub_eq_zero.mp this
    have hne1 : zeta3pow 0 ≠ 1 := fun h => by
      rw [h] at hq; norm_num at hq
    refine IsPrimitiveRoot.mk_of_lt (zeta3pow 0) (by norm_num) (by simpa using h3) fun l hl0 hl3
      hl => ?_
    have : l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl
    · exact hne1 (by simpa using hl)
    · have hz0 : zeta3pow 0 ≠ 0 := fun h => by rw [h] at h3; norm_num at h3
      have : zeta3pow 0 = 1 := by
        calc zeta3pow 0 = (zeta3pow 0) ^ 3 * ((zeta3pow 0) ^ 2)⁻¹ := by field_simp
          _ = 1 := by rw [h3, hl, inv_one, mul_one]
      exact hne1 this
  | succ n ih =>
    have hc := zeta3pow_succ_cubed n
    refine (IsPrimitiveRoot.iff_def (zeta3pow (n + 1)) (3 ^ (n + 1 + 1))).mpr ⟨?_, fun l hl => ?_⟩
    · rw [show 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) by ring, pow_mul, hc]
      exact ih.pow_eq_one
    · by_cases h3l : 3 ∣ l
      · rcases h3l with ⟨m, rfl⟩
        rw [pow_mul, hc] at hl
        have hd := ih.dvd_of_pow_eq_one m hl
        rw [show 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) by ring]
        exact mul_dvd_mul_left 3 hd
      · have hcop : Nat.Coprime l 3 :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3l |>.symm
        have hz1 : (zeta3pow n) ^ l = 1 := by
          rw [← hc, ← pow_mul, mul_comm, pow_mul, hl, one_pow]
        have hd : 3 ^ (n + 1) ∣ l := ih.dvd_of_pow_eq_one l hz1
        exact absurd (dvd_trans ⟨3 ^ n, by ring⟩ hd) h3l

private lemma zeta3pow_pow_diff (n d : ℕ) : (zeta3pow (n + d)) ^ (3 ^ d) = zeta3pow n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', pow_mul, show n + (d + 1) = (n + d) + 1 by omega, zeta3pow_succ_cubed, ih]

private noncomputable abbrev CycField (n : ℕ) : IntermediateField ℚ Qbar :=
  IntermediateField.adjoin ℚ ({zeta3pow n} : Set Qbar)

private lemma zeta3pow_int (n : ℕ) : IsIntegral ℚ (zeta3pow n) :=
  ⟨X ^ (3 ^ (n + 1)) - C 1, Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero _ (by norm_num)),
    by simp [(zeta3pow_prim n).pow_eq_one]⟩

private lemma fd_CycField (n : ℕ) : FiniteDimensional ℚ (CycField n) :=
  IntermediateField.adjoin.finiteDimensional (zeta3pow_int n)

private lemma CycField_mono {m n : ℕ} (hmn : m ≤ n) : CycField m ≤ CycField n := by
  rw [CycField, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have heq : zeta3pow m = (zeta3pow n) ^ (3 ^ (n - m)) := by
    have := zeta3pow_pow_diff m (n - m)
    rw [show m + (n - m) = n by omega] at this; exact this.symm
  rw [heq]
  exact Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self ℚ (zeta3pow n)) _

private lemma minpoly_zeta3pow (n : ℕ) :
    minpoly ℚ (zeta3pow n) = Polynomial.cyclotomic (3 ^ (n + 1)) ℚ :=
  ((zeta3pow_prim n).minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat (pow_pos (by norm_num) (n + 1)))).symm

private lemma finrank_CycField (n : ℕ) : Module.finrank ℚ (CycField n) = 2 * 3 ^ n := by
  rw [CycField, IntermediateField.adjoin.finrank (zeta3pow_int n), minpoly_zeta3pow,
    Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos n)]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring

private lemma roots_of_three_pow_eq_powers (n : ℕ) {z : Qbar} (hz : z ^ (3 ^ (n + 1)) = 1) :
    ∃ k < 3 ^ (n + 1), (zeta3pow n) ^ k = z := by
  classical
  let m := 3 ^ (n + 1)
  have hm : 0 < m := pow_pos (by norm_num) _
  let P : Qbar[X] := X ^ m - C 1
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hm 1
  let S : Finset Qbar := (Finset.range m).image fun k => (zeta3pow n) ^ k
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact (zeta3pow_prim n).pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have hSsub : S ⊆ P.roots.toFinset := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X,
      eval_C, ← pow_mul, mul_comm, pow_mul, (zeta3pow_prim n).pow_eq_one, one_pow, sub_self]
  have hzmem : z ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X,
      eval_C, hz, sub_self]
  have hSeq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hSsub (by
    have h1 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
    have h2 : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C (n := m) (r := (1 : Qbar))
    omega)
  rcases Finset.mem_image.mp (hSeq.symm ▸ hzmem) with ⟨k, hk, hkz⟩
  exact ⟨k, Finset.mem_range.mp hk, hkz⟩

private lemma normal_CycField (n : ℕ) : Normal ℚ (CycField n) :=
  normal_of_qbar_stable (CycField n) fun f z hz => by
    have hle : CycField n ≤ (CycField n).comap f := by
      rw [CycField, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      change f (zeta3pow n) ∈ CycField n
      have hf1 : (f (zeta3pow n)) ^ (3 ^ (n + 1)) = 1 := by
        rw [← map_pow, (zeta3pow_prim n).pow_eq_one, map_one]
      obtain ⟨k, _, hk⟩ := roots_of_three_pow_eq_powers n hf1
      rw [← hk]
      exact Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self ℚ (zeta3pow n)) k
    exact hle hz

private lemma unram_CycField (n : ℕ) : IsUnramRat (CycField n) := by
  let B : IntermediateField ℚ Qbar := ⊥
  have heq : IntermediateField.extendScalars (bot_le : B ≤ CycField n) =
      IntermediateField.adjoin B ({zeta3pow n} : Set Qbar) := by
    apply le_antisymm
    · intro x hx
      have hle : CycField n ≤
          (IntermediateField.adjoin B ({zeta3pow n} : Set Qbar)).restrictScalars ℚ := by
        rw [CycField, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact IntermediateField.mem_adjoin_simple_self B (zeta3pow n)
      exact hle hx
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.mem_adjoin_simple_self ℚ (zeta3pow n)
  unfold IsUnramRat
  change IsUnramifiedOutside 3 B (IntermediateField.extendScalars (bot_le : B ≤ CycField n))
  rw [heq]
  exact unram_adjoin_prime_pow_root 3 Nat.prime_three B (k := n + 1) (r := 0) (a := 1) (b :=
    1) (by simp)
    ((zeta3pow_prim n).pow_eq_one.trans rfl)

private noncomputable def cycGalToZMod (n : ℕ) :
    Gal(CycField n / ℚ) →* (ZMod (3 ^ (n + 1)))ˣ := by
  let _ : Fact (0 < 3 ^ (n + 1)) := ⟨pow_pos (by norm_num) _⟩
  let m := 3 ^ (n + 1)
  let ζC : CycField n := IntermediateField.AdjoinSimple.gen ℚ (zeta3pow n)
  have hζm : ζC ^ m = 1 := Subtype.ext (zeta3pow_prim n).pow_eq_one
  have hex : ∀ σ : Gal(CycField n / ℚ), ∃ k < m, ζC ^ k = σ ζC := fun σ => by
    have h1 : ((σ ζC : CycField n) : Qbar) ^ m = 1 := by
      have : (σ ζC) ^ m = 1 := by rw [← map_pow, hζm, map_one]
      exact congrArg Subtype.val this
    obtain ⟨k, hkm, hk⟩ := roots_of_three_pow_eq_powers n h1
    exact ⟨k, hkm, Subtype.ext hk⟩
  let idx : Gal(CycField n / ℚ) → ℕ := fun σ => Classical.choose (hex σ)
  have hidx_lt : ∀ σ, idx σ < m := fun σ => (Classical.choose_spec (hex σ)).1
  have hidx_eq : ∀ σ, ζC ^ idx σ = σ ζC := fun σ => (Classical.choose_spec (hex σ)).2
  have hpow_mod : ∀ a b : ℕ, a ≡ b [MOD m] → ζC ^ a = ζC ^ b := fun a b hab => by
    rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, pow_add, pow_add,
      pow_mul, pow_mul, hζm, one_pow, one_pow, one_mul, one_mul, hab]
  have hmod_of_pow : ∀ a b : ℕ, ζC ^ a = ζC ^ b → (a : ZMod m) = (b : ZMod m) := fun a b hab => by
    have h1 : (zeta3pow n) ^ (a % m) = (zeta3pow n) ^ (b % m) := by
      have ha : ζC ^ (a % m) = ζC ^ a := hpow_mod _ _ (Nat.mod_modEq a m)
      have hb : ζC ^ (b % m) = ζC ^ b := hpow_mod _ _ (Nat.mod_modEq b m)
      exact congrArg Subtype.val ((ha.trans hab).trans hb.symm)
    have heq := (zeta3pow_prim n).pow_inj (Nat.mod_lt a (pow_pos (by norm_num) _))
      (Nat.mod_lt b (pow_pos (by norm_num) _)) h1
    exact (ZMod.natCast_eq_natCast_iff a b m).mpr heq
  have hmul : ∀ σ τ : Gal(CycField n / ℚ),
      ((idx (σ * τ) : ℕ) : ZMod m) = (idx σ : ZMod m) * (idx τ : ZMod m) := fun σ τ => by
    rw [← Nat.cast_mul]
    apply hmod_of_pow
    rw [hidx_eq, show (σ * τ) ζC = σ (τ ζC) from rfl,
      ← hidx_eq τ, map_pow, ← hidx_eq σ, ← pow_mul, mul_comm]
  have hone : ((idx 1 : ℕ) : ZMod m) = 1 :=
    (hmod_of_pow (idx 1) 1 (by rw [hidx_eq, pow_one]; rfl)).trans Nat.cast_one
  exact
    { toFun := fun σ =>
        { val := (idx σ : ZMod m)
          inv := (idx σ⁻¹ : ZMod m)
          val_inv := by rw [← hmul, mul_inv_cancel, hone]
          inv_val := by rw [← hmul, inv_mul_cancel, hone] }
      map_one' := Units.ext hone
      map_mul' := fun σ τ => Units.ext (hmul σ τ) }

private lemma cycGalToZMod_spec (n : ℕ) (σ : Gal(CycField n / ℚ)) :
    σ (IntermediateField.AdjoinSimple.gen ℚ (zeta3pow n)) =
      (IntermediateField.AdjoinSimple.gen ℚ (zeta3pow n)) ^
        ((cycGalToZMod n σ : ZMod (3 ^ (n + 1))).val) := by
  let m := 3 ^ (n + 1)
  have hm : 0 < m := pow_pos (by norm_num) _
  let _ : Fact (0 < m) := ⟨hm⟩
  let ζC : CycField n := IntermediateField.AdjoinSimple.gen ℚ (zeta3pow n)
  have h1 : ((σ ζC : CycField n) : Qbar) ^ m = 1 := by
    have : (σ ζC) ^ m = 1 := by
      rw [← map_pow, show ζC ^ m = 1 from Subtype.ext (zeta3pow_prim n).pow_eq_one, map_one]
    exact congrArg Subtype.val this
  have hex : ∃ k < m, ζC ^ k = σ ζC := by
    obtain ⟨k, hkm, hk⟩ := roots_of_three_pow_eq_powers n h1
    exact ⟨k, hkm, Subtype.ext hk⟩
  have hspec := Classical.choose_spec hex
  have hpow : ζC ^ Classical.choose hex = σ ζC := hspec.2
  have hlt : Classical.choose hex < m := hspec.1
  have hcast : (cycGalToZMod n σ : ZMod m) = ((Classical.choose hex : ℕ) : ZMod m) := rfl
  have hval : (cycGalToZMod n σ : ZMod m).val = Classical.choose hex := by
    rw [hcast]; exact ZMod.val_natCast_of_lt hlt
  exact hval.symm ▸ hpow.symm

private noncomputable def cycGalEquiv (n : ℕ) :
    Gal(CycField n / ℚ) ≃* (ZMod (3 ^ (n + 1)))ˣ := by
  let _ : FiniteDimensional ℚ (CycField n) := fd_CycField n
  let _ : Normal ℚ (CycField n) := normal_CycField n
  have hinj : Function.Injective (cycGalToZMod n) := fun σ τ h => by
    have hval := congrArg (fun u : (ZMod (3 ^ (n + 1)))ˣ => (u : ZMod (3 ^ (n + 1))).val) h
    have hgen : σ (IntermediateField.adjoin.powerBasis (zeta3pow_int n)).gen =
        τ (IntermediateField.adjoin.powerBasis (zeta3pow_int n)).gen := by
      rw [IntermediateField.adjoin.powerBasis_gen, cycGalToZMod_spec, cycGalToZMod_spec, hval]
    have hhom := (IntermediateField.adjoin.powerBasis (zeta3pow_int n)).algHom_ext (f :=
      σ.toAlgHom) (g := τ.toAlgHom) hgen
    exact AlgEquiv.ext fun y => AlgHom.congr_fun hhom y
  have hbij : Function.Bijective (cycGalToZMod n) := by
    refine ⟨hinj, ?_⟩
    have hc1 : Nat.card Gal(CycField n / ℚ) = 2 * 3 ^ n :=
      (card_gal_rat (CycField n)).trans (finrank_CycField n)
    have hc2 : Nat.card (ZMod (3 ^ (n + 1)))ˣ = 2 * 3 ^ n := by
      let _ : Fact (0 < 3 ^ (n + 1)) := ⟨pow_pos (by norm_num) _⟩
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos n)]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
    exact (bij_of_inj_of_natCard hinj (hc1.trans hc2.symm)).2
  exact MulEquiv.ofBijective (cycGalToZMod n) hbij

private noncomputable def cycConj (n : ℕ) : Gal(CycField n / ℚ) :=
  (cycGalEquiv n).symm (-1)

private lemma cycConj_zeta (n : ℕ) :
    cycConj n (IntermediateField.AdjoinSimple.gen ℚ (zeta3pow n)) =
      (IntermediateField.AdjoinSimple.gen ℚ (zeta3pow n))⁻¹ := by
  let m := 3 ^ (n + 1)
  have hm : 1 < m := by
    calc 1 < 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos n)
  let _ : Fact (0 < m) := ⟨by omega⟩
  let ζC : CycField n := IntermediateField.AdjoinSimple.gen ℚ (zeta3pow n)
  have h1 : (cycGalToZMod n (cycConj n) : ZMod m) = -1 :=
    congrArg Units.val ((cycGalEquiv n).apply_symm_apply (-1))
  rw [cycGalToZMod_spec]; change ζC ^ ((cycGalToZMod n (cycConj n) : ZMod m).val) = ζC⁻¹; rw [h1]
  have hval : (-1 : ZMod m).val = m - 1 := by
    have : (-1 : ZMod m) = ((m - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub hm.le, ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [this, ZMod.val_natCast_of_lt (by omega)]
  rw [hval]
  apply mul_left_cancel₀ (show ζC ≠ 0 from fun h =>
    (zeta3pow_prim n).ne_zero (by omega) (congrArg Subtype.val h))
  rw [← pow_succ', show m - 1 + 1 = m by omega,
    show ζC ^ m = 1 from Subtype.ext (zeta3pow_prim n).pow_eq_one,
    mul_inv_cancel₀ (fun h => (zeta3pow_prim n).ne_zero (by omega) (congrArg Subtype.val h))]

private lemma cycConj_sq (n : ℕ) : (cycConj n) ^ 2 = 1 :=
  (cycGalEquiv n).injective (by simp [cycConj])

private lemma cycConj_ne_one (n : ℕ) : cycConj n ≠ 1 := fun h => by
  have h1 : (-1 : (ZMod (3 ^ (n + 1)))ˣ) = 1 := by
    simpa [cycConj] using congrArg (cycGalEquiv n) h
  have h2 : (-1 : ZMod (3 ^ (n + 1))) = 1 := congrArg Units.val h1
  have h3 : ((2 : ℕ) : ZMod (3 ^ (n + 1))) = 0 := by
    have : (1 : ZMod (3 ^ (n + 1))) + 1 = 0 := by
      conv_lhs => arg 1; rw [← h2]
      exact neg_add_cancel 1
    rwa [one_add_one_eq_two] at this
  have hd : 3 ^ (n + 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp h3
  have hle := Nat.le_of_dvd (by norm_num) hd
  have h3le : 3 ≤ 3 ^ (n + 1) :=
    le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos n))
  omega

private noncomputable def QField (n : ℕ) : IntermediateField ℚ Qbar :=
  (IntermediateField.fixedField (Subgroup.zpowers (cycConj n))).map (CycField n).val

private lemma QField_mem_iff (n : ℕ) (x : Qbar) :
    x ∈ QField n ↔ ∃ hx : x ∈ CycField n, cycConj n ⟨x, hx⟩ = ⟨x, hx⟩ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy ⟨cycConj n, Subgroup.mem_zpowers _⟩⟩
  · rintro ⟨hx, hfix⟩
    refine ⟨⟨x, hx⟩, fun ⟨g, hg⟩ => ?_, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
    change ((cycConj n) ^ k) ⟨x, hx⟩ = ⟨x, hx⟩
    have hnp : ∀ m : ℕ, ((cycConj n) ^ m) ⟨x, hx⟩ = ⟨x, hx⟩ := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ']
        change cycConj n (((cycConj n) ^ m) ⟨x, hx⟩) = _
        rw [ih, hfix]
    cases k with
    | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnp m
    | negSucc m =>
      rw [zpow_negSucc]
      exact (congrArg ((cycConj n) ^ (m + 1)).symm (hnp (m + 1))).symm.trans
        (((cycConj n) ^ (m + 1)).symm_apply_apply _)

private lemma QField_le_CycField (n : ℕ) : QField n ≤ CycField n :=
  fun _ hx => ((QField_mem_iff n _).mp hx).1

private lemma fd_of_le {A B : IntermediateField ℚ Qbar} [FiniteDimensional ℚ B]
    (hle : A ≤ B) : FiniteDimensional ℚ A := by
  let A0 : Submodule ℚ B :=
    { carrier := {y | y.1 ∈ A}
      add_mem' := fun ha hb => A.add_mem ha hb
      zero_mem' := A.zero_mem
      smul_mem' := fun q y hy => by
        have hq : ((q • y : B) : Qbar) = algebraMap ℚ Qbar q * y.1 := by
          rw [Algebra.smul_def]; rfl
        change ((q • y : B) : Qbar) ∈ A; rw [hq]
        exact A.mul_mem (A.algebraMap_mem q) hy }
  let e : A0 ≃ₗ[ℚ] A :=
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e

private lemma finrank_le_of_le {A B : IntermediateField ℚ Qbar} [FiniteDimensional ℚ B]
    (hle : A ≤ B) : Module.finrank ℚ A ≤ Module.finrank ℚ B := by
  let _ : FiniteDimensional ℚ A := fd_of_le hle
  let E' := IntermediateField.extendScalars hle
  have hm := Module.finrank_mul_finrank ℚ A E'
  have hB : Module.finrank ℚ E' = Module.finrank ℚ B := rfl
  rw [hB] at hm
  exact Nat.le_of_dvd Module.finrank_pos ⟨_, hm.symm⟩

private lemma fd_QField (n : ℕ) : FiniteDimensional ℚ (QField n) := by
  let _ : FiniteDimensional ℚ (CycField n) := fd_CycField n
  exact fd_of_le (QField_le_CycField n)

private lemma unram_QField (n : ℕ) : IsUnramRat (QField n) := by
  let _ : FiniteDimensional ℚ (CycField n) := fd_CycField n
  let _ : FiniteDimensional ℚ (QField n) := fd_QField n
  exact unram_of_le 3 (⊥ : IntermediateField ℚ Qbar)
    (E₁ := IntermediateField.extendScalars (bot_le : ⊥ ≤ QField n))
    (E₂ := IntermediateField.extendScalars (bot_le : ⊥ ≤ CycField n))
    (QField_le_CycField n) (unram_CycField n)

private lemma cycGal_comm (n : ℕ) (a b : Gal(CycField n / ℚ)) : a * b = b * a :=
  (cycGalEquiv n).injective (by simp only [map_mul, mul_comm])

private lemma finrank_QField (n : ℕ) : Module.finrank ℚ (QField n) = 3 ^ n := by
  let _ : FiniteDimensional ℚ (CycField n) := fd_CycField n
  let _ : Normal ℚ (CycField n) := normal_CycField n
  let H := Subgroup.zpowers (cycConj n)
  let F0 := IntermediateField.fixedField H
  have hord : orderOf (cycConj n) = 2 :=
    orderOf_eq_prime (cycConj_sq n) (cycConj_ne_one n)
  have hcardH : Nat.card H = 2 := (Nat.card_zpowers (cycConj n)).trans hord
  have hfrF0 : Module.finrank F0 (CycField n) = 2 :=
    (IntermediateField.finrank_fixedField_eq_card H).trans hcardH
  have hmul := Module.finrank_mul_finrank ℚ F0 (CycField n)
  rw [hfrF0, finrank_CycField n] at hmul
  have hF0 : Module.finrank ℚ F0 = 3 ^ n := by omega
  exact (LinearEquiv.finrank_eq
    (IntermediateField.equivMap F0 (CycField n).val).toLinearEquiv).symm.trans hF0

private lemma normal_fixedField_map {M : IntermediateField ℚ Qbar} [FiniteDimensional ℚ M]
    [Normal ℚ M] (H : Subgroup Gal(M/ℚ)) [hHn : H.Normal] :
    Normal ℚ ((IntermediateField.fixedField H).map M.val) := by
  let F0 := IntermediateField.fixedField H
  let _ : IsGalois ℚ M := isGalois_of_normal
  have hgal0 : IsGalois ℚ F0 := IsGalois.of_fixedField_normal_subgroup H
  have : Normal ℚ F0 := hgal0.to_normal
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra.IsAlgebraic ℚ ↥(F0.map M.val) :=
    Algebra.IsAlgebraic.of_injective (F0.map M.val).val (F0.map M.val).val.injective
  refine Normal.mk fun y => ?_
  let e := IntermediateField.equivMap F0 M.val
  have hmp : minpoly ℚ y = minpoly ℚ (e.symm y) := by
    exact (minpoly.algEquiv_eq e.symm y).symm
  rw [hmp]
  have hsp : ((minpoly ℚ (e.symm y)).map (algebraMap ℚ F0)).Splits :=
    hgal0.to_normal.splits (e.symm y)
  have hmap : (minpoly ℚ (e.symm y)).map (algebraMap ℚ ↥(F0.map M.val)) =
      ((minpoly ℚ (e.symm y)).map (algebraMap ℚ F0)).map e.toRingHom := by
    rw [Polynomial.map_map]; congr 1
  rw [hmap]; exact hsp.map e.toRingHom

private lemma gal_fixedField_map_equiv {M : IntermediateField ℚ Qbar} [FiniteDimensional ℚ M]
    [Normal ℚ M] (H : Subgroup Gal(M/ℚ)) [H.Normal] :
    Nonempty (Gal(((IntermediateField.fixedField H).map M.val) / ℚ) ≃* (Gal(M/ℚ) ⧸ H)) := by
  let F0 := IntermediateField.fixedField H
  let e1 : Gal(F0/ℚ) ≃* Gal((F0.map M.val) / ℚ) :=
    (IntermediateField.equivMap F0 M.val).autCongr
  let _ : IsGalois ℚ M := isGalois_of_normal
  have hgal0 : IsGalois ℚ F0 := IsGalois.of_fixedField_normal_subgroup H
  have : Normal ℚ F0 := hgal0.to_normal
  let r : Gal(M/ℚ) →* Gal(F0/ℚ) := AlgEquiv.restrictNormalHom F0
  have hsurj : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective M
  have hker : r.ker = H := by
    ext g
    rw [MonoidHom.mem_ker]
    constructor
    · intro hg
      have hmem : g ∈ F0.fixingSubgroup := fun y => by
        change g y.1 = y.1
        have := AlgEquiv.congr_fun hg y
        have hr : (r g y : M) = g y.1 := AlgEquiv.restrictNormal_commutes g F0 y
        exact hr.symm.trans (congrArg Subtype.val this)
      rwa [IntermediateField.fixingSubgroup_fixedField H] at hmem
    · intro hg
      refine AlgEquiv.ext fun y => Subtype.ext ?_
      exact (AlgEquiv.restrictNormal_commutes g F0 y).trans (y.2 ⟨g, hg⟩)
  let e2 : (Gal(M/ℚ) ⧸ H) ≃* Gal(F0/ℚ) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective r hsurj)
  exact ⟨e1.symm.trans e2.symm⟩

private lemma normal_QField (n : ℕ) : Normal ℚ (QField n) := by
  let _ : FiniteDimensional ℚ (CycField n) := fd_CycField n
  let _ : Normal ℚ (CycField n) := normal_CycField n
  let H := Subgroup.zpowers (cycConj n)
  have hHn : H.Normal := ⟨fun g hg a => by
    have : a * g * a⁻¹ = g := by rw [cycGal_comm n a g, mul_inv_cancel_right]
    rwa [this]⟩
  exact @normal_fixedField_map (CycField n) _ _ H hHn

private lemma cyclic_QField (n : ℕ) : IsCyclic Gal(QField n / ℚ) := by
  let _ : FiniteDimensional ℚ (CycField n) := fd_CycField n
  let _ : Normal ℚ (CycField n) := normal_CycField n
  let H := Subgroup.zpowers (cycConj n)
  have hHn : H.Normal := ⟨fun g hg a => by
    rw [cycGal_comm n a g, mul_inv_cancel_right]; exact hg⟩
  obtain ⟨e⟩ := @gal_fixedField_map_equiv (CycField n) _ _ H hHn
  have hcycC : IsCyclic Gal(CycField n / ℚ) := by
    have := zmod_three_pow_units_cyclic n
    obtain ⟨u, hu⟩ := this.exists_generator
    exact ⟨(cycGalEquiv n).symm u, fun g => by
      rcases hu (cycGalEquiv n g) with ⟨k, hk⟩
      exact ⟨k, (cycGalEquiv n).injective (by simp [hk])⟩⟩
  obtain ⟨g₀, hg₀⟩ := hcycC.exists_generator
  refine ⟨e.symm (QuotientGroup.mk g₀), fun x => ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e x)
  rcases hg₀ g with ⟨k, rfl⟩
  refine ⟨k, e.injective ?_⟩
  change e (e.symm (QuotientGroup.mk g₀) ^ k) = e x
  rw [map_zpow, e.apply_symm_apply, ← hg]; rfl

private lemma pgroup_QField (n : ℕ) : IsPGroup 3 Gal(QField n / ℚ) := by
  let _ : FiniteDimensional ℚ (QField n) := fd_QField n
  let _ : Normal ℚ (QField n) := normal_QField n
  refine IsPGroup.iff_card.mpr ⟨n, ?_⟩
  exact (card_gal_rat (QField n)).trans (finrank_QField n)

private lemma QField_mono {m n : ℕ} (hmn : m ≤ n) : QField m ≤ QField n := by
  intro x hx
  rcases (QField_mem_iff m x).mp hx with ⟨hxm, hfixm⟩
  have hle : CycField m ≤ CycField n := CycField_mono hmn
  refine (QField_mem_iff n x).mpr ⟨hle hxm, ?_⟩
  let _ : FiniteDimensional ℚ (CycField m) := fd_CycField m
  let _ : Normal ℚ (CycField m) := normal_CycField m
  obtain ⟨rm, hrm⟩ := restrict_gal_of_le hle
  let r : Gal(CycField m / ℚ) := rm (cycConj n)
  have hrc : ∀ y : CycField m, ((r y : CycField m) : Qbar) =
      ((cycConj n ⟨y.1, hle y.2⟩ : CycField n) : Qbar) := hrm (cycConj n)
  have hreq : r = cycConj m := by
    have hgen : r (IntermediateField.adjoin.powerBasis (zeta3pow_int m)).gen =
        cycConj m (IntermediateField.adjoin.powerBasis (zeta3pow_int m)).gen := by
      rw [IntermediateField.adjoin.powerBasis_gen, cycConj_zeta m]
      apply Subtype.ext
      rw [hrc]
      let ζn : CycField n := IntermediateField.AdjoinSimple.gen ℚ (zeta3pow n)
      have heq : (⟨zeta3pow m, hle (IntermediateField.mem_adjoin_simple_self ℚ (zeta3pow m))⟩ :
          CycField n) = ζn ^ (3 ^ (n - m)) := Subtype.ext (by
        have := zeta3pow_pow_diff m (n - m)
        rw [show m + (n - m) = n by omega] at this
        exact this.symm)
      have hinv : cycConj n ⟨zeta3pow m,
        hle (IntermediateField.mem_adjoin_simple_self ℚ (zeta3pow m))⟩ = (⟨zeta3pow m,
        hle (IntermediateField.mem_adjoin_simple_self ℚ (zeta3pow m))⟩ : CycField n)⁻¹ := by
        rw [heq, map_pow, cycConj_zeta n, inv_pow, ← heq]
      exact congrArg Subtype.val hinv
    have hhom := (IntermediateField.adjoin.powerBasis (zeta3pow_int m)).algHom_ext (f :=
      r.toAlgHom) (g := (cycConj m).toAlgHom) hgen
    exact AlgEquiv.ext fun y => AlgHom.congr_fun hhom y
  apply Subtype.ext
  change ((cycConj n ⟨x, hle hxm⟩ : CycField n) : Qbar) = x
  rw [← hrc ⟨x, hxm⟩]; exact congrArg Subtype.val ((AlgEquiv.congr_fun hreq ⟨x, hxm⟩).trans hfixm)

private lemma QField_le_ratCyc (n : ℕ) : QField n ≤ ratCyclotomicZp 3 := by
  let _ : FiniteDimensional ℚ (QField n) := fd_QField n
  let _ : Normal ℚ (QField n) := normal_QField n
  have hgalQ : IsGalois ℚ (QField n) := isGalois_of_normal
  refine le_sSup ⟨(QField_le_CycField n).trans ?_,
    fd_QField n, hgalQ, pgroup_QField n⟩
  rw [CycField, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  exact IntermediateField.subset_adjoin ℚ _ ⟨n + 1, (zeta3pow_prim n).pow_eq_one⟩

private lemma directed_union_mem_of_fd {ι : Type*} [Nonempty ι]
    (C : ι → IntermediateField ℚ Qbar) (hdir : ∀ i j, ∃ k, C i ≤ C k ∧ C j ≤ C k)
    {F : IntermediateField ℚ Qbar} [FiniteDimensional ℚ F] (hF : F ≤ ⨆ i, C i) :
    ∃ i, F ≤ C i := by
  have hsup_mem : ∀ x : Qbar, x ∈ ⨆ i, C i ↔ ∃ i, x ∈ C i := fun x => by
    let U : IntermediateField ℚ Qbar :=
      { carrier := {z | ∃ i, z ∈ C i}
        add_mem' := fun ⟨i, hi⟩ ⟨j, hj⟩ => by
          obtain ⟨k, hik, hjk⟩ := hdir i j; exact ⟨k, (C k).add_mem (hik hi) (hjk hj)⟩
        zero_mem' := ⟨Classical.arbitrary ι, (C _).zero_mem⟩
        mul_mem' := fun ⟨i, hi⟩ ⟨j, hj⟩ => by
          obtain ⟨k, hik, hjk⟩ := hdir i j; exact ⟨k, (C k).mul_mem (hik hi) (hjk hj)⟩
        one_mem' := ⟨Classical.arbitrary ι, (C _).one_mem⟩
        inv_mem' := fun {_} ⟨i, hi⟩ => ⟨i, (C i).inv_mem hi⟩
        algebraMap_mem' := fun q => ⟨Classical.arbitrary ι, (C _).algebraMap_mem q⟩ }
    have heq : (⨆ i, C i) = U :=
      le_antisymm (iSup_le fun i z hz => ⟨i, hz⟩) (fun z ⟨i, hi⟩ => (le_iSup C i) hi)
    rw [heq]; rfl
  let b := Module.finBasis ℚ F
  have hfin : ∀ s : Finset (Fin (Module.finrank ℚ F)), ∃ i, ∀ r ∈ s, (b r : Qbar) ∈ C i := by
    classical
    intro s
    refine Finset.induction_on s ⟨Classical.arbitrary ι, fun _ h => absurd h (by simp)⟩ ?_
    intro r s _ ih
    rcases ih with ⟨i₁, hi₁⟩
    rcases (hsup_mem (b r : Qbar)).mp (hF (b r).2) with ⟨i₂, hi₂⟩
    obtain ⟨k, h1, h2⟩ := hdir i₁ i₂
    refine ⟨k, fun t ht => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | hts
    · exact h2 hi₂
    · exact h1 (hi₁ t hts)
  obtain ⟨i, hi⟩ := hfin Finset.univ
  refine ⟨i, fun x hx => ?_⟩
  have hrep := b.sum_repr ⟨x, hx⟩
  have hval : x = ∑ r, algebraMap ℚ Qbar ((b.repr ⟨x, hx⟩) r) * (b r : Qbar) := by
    have := congrArg Subtype.val hrep.symm
    simpa [Algebra.smul_def] using this
  rw [hval]
  exact (C i).sum_mem fun r _ =>
    (C i).mul_mem ((C i).algebraMap_mem _) (hi r (Finset.mem_univ r))

private lemma ratCyc_eq_iSup_QField : ratCyclotomicZp 3 = ⨆ n : ℕ, QField n := by
  refine le_antisymm ?_ (iSup_le QField_le_ratCyc)
  refine sSup_le fun F ⟨hFmu, hfd, hgal, hpF⟩ => ?_
  let _ : FiniteDimensional ℚ F := hfd
  have hnorm : Normal ℚ F := hgal.to_normal
  let _ : Normal ℚ F := hnorm
  have hmu_le : IntermediateField.adjoin ℚ {z : Qbar | ∃ n : ℕ, z ^ (3 ^ n) = 1} ≤
      ⨆ n : ℕ, CycField n := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨m, hm⟩
    have hm1 : z ^ (3 ^ (m + 1)) = 1 := by rw [pow_succ, pow_mul, hm, one_pow]
    obtain ⟨k, _, hk⟩ := roots_of_three_pow_eq_powers m hm1
    rw [← hk]
    exact (le_iSup CycField m)
      (Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self ℚ (zeta3pow m)) k)
  obtain ⟨n, hn⟩ := directed_union_mem_of_fd CycField
    (fun i j => ⟨max i j, CycField_mono (le_max_left i j), CycField_mono (le_max_right i j)⟩)
    (hFmu.trans hmu_le)
  refine le_trans ?_ (le_iSup QField n)
  obtain ⟨r, hr⟩ := restrict_gal_of_le hn
  have hr1 : r (cycConj n) = 1 := by
    have hsq : (r (cycConj n)) ^ 2 = 1 := by rw [← map_pow, cycConj_sq n, map_one]
    obtain ⟨k, hk⟩ := hpF (r (cycConj n))
    have hd2 : orderOf (r (cycConj n)) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    have hd3 : orderOf (r (cycConj n)) ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one hk
    have hcop : Nat.Coprime 2 (3 ^ k) :=
      ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by omega)).pow_right k
    have ho1 : orderOf (r (cycConj n)) = 1 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd2 hd3)
    exact orderOf_eq_one_iff.mp ho1
  intro x hx
  refine (QField_mem_iff n x).mpr ⟨hn hx, Subtype.ext ?_⟩
  rw [← hr (cycConj n) ⟨x, hx⟩, hr1]; rfl

private lemma dedekind_count_of_le_not_le {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P I : Ideal R} (hPp : P.IsPrime) (hP0 : P ≠ ⊥) (hI0 : I ≠ ⊥) :
    I ≤ P ^ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) ∧
      ¬ I ≤ P ^ (Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) + 1) := by
  classical
  let facs := UniqueFactorizationMonoid.normalizedFactors I
  have hprod : facs.prod = I :=
    ideal_nf_prod hI0
  refine ⟨?_, fun hle1 => ?_⟩
  · rw [← hprod]
    have hPpr : Prime P := Ideal.prime_of_isPrime hP0 hPp
    have hPn : normalize P = P := associated_iff_eq.mp (normalize_associated P)
    refine Ideal.dvd_iff_le.mp
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hP0) (hprod.symm ▸ hI0)).mpr ?_)
    rw [hprod, UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hPpr.irreducible,
      hPn, Multiset.nsmul_singleton, Multiset.le_iff_count]
    intro Q'; simp only [Multiset.count_replicate]; split_ifs with h
    · subst h; exact le_rfl
    · exact Nat.zero_le _
  · have hdvd : P ^ (Multiset.count P facs + 1) ∣ I := Ideal.dvd_iff_le.mpr hle1
    have hPpr : Prime P := Ideal.prime_of_isPrime hP0 hPp
    have hsub := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hP0) hI0).mp hdvd
    have hPn : normalize P = P := associated_iff_eq.mp (normalize_associated P)
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hPpr.irreducible,
      hPn, Multiset.nsmul_singleton] at hsub
    have := Multiset.count_le_of_le P hsub
    rw [Multiset.count_replicate_self] at this; dsimp only [facs] at *; omega

private lemma ord_cube_not_le_succ {R : Type*} [CommRing R] [IsDedekindDomain R]
    {Q J : Ideal R} (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hJ0 : J ≠ ⊥)
    (v : ℕ) (hnv : ¬ J ≤ Q ^ (v + 1)) : ¬ J ^ 3 ≤ Q ^ (3 * v + 1) := by
  classical
  intro hle
  have hQpr : Prime Q := Ideal.prime_of_isPrime hQ0 hQp
  have hQn : normalize Q = Q := associated_iff_eq.mp (normalize_associated Q)
  have hsub := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero _ hQ0) (pow_ne_zero 3 hJ0)).mp (Ideal.dvd_iff_le.mpr hle)
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hQpr.irreducible,
    hQn, Multiset.nsmul_singleton] at hsub
  have hcnt := Multiset.count_le_of_le Q hsub
  rw [Multiset.count_replicate_self, Multiset.count_nsmul] at hcnt
  have hvc : v + 1 ≤ Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors J) := by omega
  have hJle := (dedekind_count_of_le_not_le hQp hQ0 hJ0).1
  exact hnv (hJle.trans (Ideal.pow_le_pow_right hvc))

private lemma ord_map_not_le_succ {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] {f : R →+* S} (hf : Function.Injective f)
    {P I : Ideal R} {Q : Ideal S} (hPp : P.IsPrime) (hP0 : P ≠ ⊥)
    (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hover : P = Ideal.comap f Q)
    (hnotsq : ¬ Ideal.map f P ≤ Q ^ 2) (hI0 : I ≠ ⊥)
    (m : ℕ) (hnm : ¬ I ≤ P ^ (m + 1)) : ¬ Ideal.map f I ≤ Q ^ (m + 1) := by
  classical
  intro hle
  let facs := UniqueFactorizationMonoid.normalizedFactors I
  have hprod : facs.prod = I :=
    ideal_nf_prod hI0
  have hcm : Multiset.count P facs ≤ m := by
    by_contra hgt
    have hgt' : m + 1 ≤ Multiset.count P facs := Nat.succ_le_of_lt (lt_of_not_ge hgt)
    exact hnm ((dedekind_count_of_le_not_le hPp hP0 hI0).1.trans (Ideal.pow_le_pow_right hgt'))
  let rest := facs - Multiset.replicate (Multiset.count P facs) P
  have hfacs_eq : facs = Multiset.replicate (Multiset.count P facs) P + rest := by
    ext P'
    simp only [rest, Multiset.count_add, Multiset.count_sub, Multiset.count_replicate]
    by_cases h : P = P'
    · subst h; rw [if_pos rfl, Nat.add_sub_of_le le_rfl]
    · rw [if_neg h, zero_add, Nat.sub_zero]
  have hInot : P ∉ rest := by
    rw [← Multiset.count_eq_zero]
    simp only [rest, Multiset.count_sub, Multiset.count_replicate_self, tsub_self]
  have hIeq : I = P ^ Multiset.count P facs * rest.prod := by
    conv_lhs => rw [← hprod, hfacs_eq]
    rw [Multiset.prod_add, Multiset.prod_replicate]
  have hrest_nle : ¬ Ideal.map f rest.prod ≤ Q := by
    have hnot : ∀ M : Multiset (Ideal R), (∀ P' ∈ M, Irreducible P' ∧ P' ≠ P) →
        ¬ Ideal.map f M.prod ≤ Q := by
      intro M
      refine Multiset.induction_on M ?_ ?_
      · intro _
        simp only [Multiset.prod_zero, Ideal.one_eq_top, Ideal.map_top, top_le_iff]
        exact hQp.ne_top
      · intro P' M ih hM hleQ
        rw [Multiset.prod_cons, Ideal.map_mul] at hleQ
        rcases hQp.mul_le.mp hleQ with h1 | h2
        · have ⟨hP'irr, hP'ne⟩ := hM P' (Multiset.mem_cons_self P' M)
          have hP'le : P' ≤ P := by rw [hover, ← Ideal.map_le_iff_le_comap]; exact h1
          have hP'p : P'.IsPrime :=
            Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP'irr)
          exact hP'ne ((hP'p.isMaximal hP'irr.ne_zero).eq_of_le hPp.ne_top hP'le)
        · exact ih (fun P'' h'' => hM P'' (Multiset.mem_cons_of_mem h'')) h2
    refine hnot rest fun P' hP' => ?_
    have hmem : P' ∈ facs := Multiset.mem_of_le tsub_le_self hP'
    exact ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor P' hmem,
      fun heq => hInot (heq ▸ hP')⟩
  have hmapI : Ideal.map f I =
      (Ideal.map f P) ^ Multiset.count P facs * Ideal.map f rest.prod := by
    rw [hIeq, Ideal.map_mul, Ideal.map_pow]
  have hmap0 : ∀ J : Ideal R, J ≠ ⊥ → Ideal.map f J ≠ ⊥ := fun J hJ hbot => by
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    have : f z = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem f hz)
    exact hz0 (hf (this.trans f.map_zero.symm))
  have hmapP0 : Ideal.map f P ≠ ⊥ := hmap0 P hP0
  have hmapR0 : Ideal.map f rest.prod ≠ ⊥ := hmap0 rest.prod (by
    intro hr0; rw [hr0, Submodule.mul_bot] at hIeq; exact hI0 hIeq)
  have hcntP : Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors (Ideal.map f P)) ≤
      1 := by
    by_contra hgt
    have h2 : 2 ≤ Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors (Ideal.map f
      P)) := by omega
    exact hnotsq ((dedekind_count_of_le_not_le hQp hQ0 hmapP0).1.trans (Ideal.pow_le_pow_right h2))
  have hcntR : Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors (Ideal.map f
      rest.prod)) = 0 := by
    by_contra hne
    have h1 := (dedekind_count_of_le_not_le hQp hQ0 hmapR0).1.trans
      (Ideal.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr hne))
    rw [pow_one] at h1; exact hrest_nle h1
  have hmapI0 : Ideal.map f I ≠ ⊥ := hmap0 I hI0
  have hQpr : Prime Q := Ideal.prime_of_isPrime hQ0 hQp
  have hQn : normalize Q = Q := associated_iff_eq.mp (normalize_associated Q)
  have hsub := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero _ hQ0) hmapI0).mp (Ideal.dvd_iff_le.mpr hle)
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hQpr.irreducible,
    hQn, Multiset.nsmul_singleton] at hsub
  have hcntI := Multiset.count_le_of_le Q hsub
  rw [Multiset.count_replicate_self] at hcntI
  rw [hmapI, UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hmapP0) hmapR0,
    UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_add,
    Multiset.count_nsmul, hcntR, add_zero] at hcntI
  nlinarith

private lemma exp_zero_of_rat_cube_eq_three_even {a : ℕ} {q : ℚ} (ha : a < 3)
    (h : q ^ 3 = (3 : ℚ) ^ (2 * a)) : a = 0 := by
  have hqI : IsIntegral ℤ q :=
    ⟨X ^ 3 - C ((3 : ℤ) ^ (2 * a)), Polynomial.monic_X_pow_sub_C _ (by norm_num), by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_pow]
      change q ^ 3 - (3 : ℚ) ^ (2 * a) = 0; rw [h, sub_self]⟩
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqI
  have hm' : (m : ℚ) = q := hm
  have hmZ : m ^ 3 = (3 : ℤ) ^ (2 * a) :=
    Int.cast_injective (α := ℚ) (by push_cast; rw [hm', h])
  have hnN : m.natAbs ^ 3 = 3 ^ (2 * a) := by
    have h1 := congrArg Int.natAbs hmZ
    rw [Int.natAbs_pow, Int.natAbs_pow] at h1; exact h1
  have hdvd : m.natAbs ∣ 3 ^ (2 * a) := ⟨m.natAbs ^ 2, by rw [← hnN]; ring⟩
  rcases (Nat.dvd_prime_pow Nat.prime_three).mp hdvd with ⟨k, _, hk⟩
  have hnN' : (3 ^ k) ^ 3 = 3 ^ (2 * a) := hk ▸ hnN
  rw [← pow_mul] at hnN'
  have heq : k * 3 = 2 * a := Nat.pow_right_injective (by norm_num : 1 < 3) hnN'
  omega

private noncomputable abbrev omegaCyc0 : CycField 0 :=
    IntermediateField.AdjoinSimple.gen ℚ (zeta3pow 0)

private lemma rat_coord_cyc0 (x : CycField 0) :
    ∃ a b : ℚ, x = algebraMap ℚ (CycField 0) a +
      algebraMap ℚ (CycField 0) b * omegaCyc0 := by
  let pb := IntermediateField.adjoin.powerBasis (zeta3pow_int 0)
  have hdim : pb.dim = 2 := by
    rw [IntermediateField.adjoin.powerBasis_dim, minpoly_zeta3pow 0,
      Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow Nat.prime_three (by norm_num)]
    norm_num
  have hrep := pb.basis.sum_repr x
  let f0 : Fin pb.dim := ⟨0, by omega⟩
  let f1 : Fin pb.dim := ⟨1, by omega⟩
  refine ⟨pb.basis.repr x f0, pb.basis.repr x f1, ?_⟩
  have huniv : (Finset.univ : Finset (Fin pb.dim)) = {f0, f1} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hne : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
  have hsum : (∑ i, (pb.basis.repr x) i • pb.basis i) =
      algebraMap ℚ (CycField 0) (pb.basis.repr x f0) +
        algebraMap ℚ (CycField 0) (pb.basis.repr x f1) * omegaCyc0 := by
    rw [huniv, Finset.sum_pair hne, pb.basis_eq_pow, pb.basis_eq_pow,
      IntermediateField.adjoin.powerBasis_gen]
    change (pb.basis.repr x f0) • omegaCyc0 ^ 0 +
      (pb.basis.repr x f1) • omegaCyc0 ^ 1 = _
    simp only [pow_zero, pow_one, Algebra.smul_def, mul_one]
  exact hrep.symm.trans hsum

private lemma rat_coord_cyc0_unique {a₁ b₁ a₂ b₂ : ℚ}
    (h : algebraMap ℚ (CycField 0) a₁ +
      algebraMap ℚ (CycField 0) b₁ * omegaCyc0 =
      algebraMap ℚ (CycField 0) a₂ +
      algebraMap ℚ (CycField 0) b₂ * omegaCyc0) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let ω : CycField 0 := omegaCyc0
  have hb : b₁ = b₂ := by
    by_contra hne
    have hω : ω = algebraMap ℚ (CycField 0) ((a₂ - a₁) / (b₁ - b₂)) := by
      have h1 : algebraMap ℚ (CycField 0) (b₁ - b₂) * ω = algebraMap ℚ (CycField 0) (a₂ - a₁) := by
        rw [map_sub, map_sub]
        have h' : algebraMap ℚ (CycField 0) a₁ + algebraMap ℚ (CycField 0) b₁ * ω =
          algebraMap ℚ (CycField 0) a₂ + algebraMap ℚ (CycField 0) b₂ * ω := h
        linear_combination h'
      have hne' : algebraMap ℚ (CycField 0) (b₁ - b₂) ≠ 0 :=
        fun h0 => sub_ne_zero.mpr hne ((algebraMap ℚ (CycField 0)).injective (h0.trans (map_zero
          _).symm))
      rw [map_div₀, eq_div_iff hne', mul_comm]; exact h1
    let q := (a₂ - a₁) / (b₁ - b₂)
    have hq0 : q ^ 2 + q + 1 = 0 := by
      apply (algebraMap ℚ (CycField 0)).injective
      rw [map_add, map_add, map_pow, map_one, map_zero, ← hω]
      exact Subtype.ext zeta3pow_zero_quad
    nlinarith [sq_nonneg (q + 1 / 2)]
  subst hb
  have ha : algebraMap ℚ (CycField 0) a₁ = algebraMap ℚ (CycField 0) a₂ := add_right_cancel h
  exact ⟨(algebraMap ℚ (CycField 0)).injective ha, rfl⟩

private lemma cyc0_omega_quad :
    (omegaCyc0) ^ 2 +
      omegaCyc0 + 1 = 0 :=
  Subtype.ext zeta3pow_zero_quad

private lemma cycConj0_omega :
    cycConj 0 (omegaCyc0) =
      -1 - omegaCyc0 := by
  let ω : CycField 0 := omegaCyc0
  rw [cycConj_zeta 0]
  have hω0 : ω ≠ 0 := fun h =>
    (zeta3pow_prim 0).ne_zero (by norm_num) (congrArg Subtype.val h)
  apply mul_left_cancel₀ hω0
  rw [mul_inv_cancel₀ hω0]
  have hq : ω ^ 2 + ω + 1 = 0 := cyc0_omega_quad
  dsimp only [ω] at hq ⊢; linear_combination hq

private lemma int_coord_ringOfIntegers_cyc0 (y : NumberField.RingOfIntegers (CycField 0)) :
    ∃ a b : ℤ, (y : CycField 0) = (a : CycField 0) +
      (b : CycField 0) * omegaCyc0 := by
  let ω : CycField 0 := omegaCyc0
  obtain ⟨u, v, huv⟩ := rat_coord_cyc0 (y : CycField 0)
  have hyI : IsIntegral ℤ (y : CycField 0) := NumberField.RingOfIntegers.isIntegral_coe y
  have hcyI : IsIntegral ℤ (cycConj 0 (y : CycField 0)) := hyI.map (cycConj 0)
  have hcy : cycConj 0 (y : CycField 0) =
      algebraMap ℚ (CycField 0) (u - v) + algebraMap ℚ (CycField 0) (-v) * ω := by
    calc cycConj 0 (y : CycField 0)
        = algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * cycConj 0 ω := by
            rw [huv, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes]
      _ = algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * (-1 - ω) :=
            congrArg _ (congrArg _ cycConj0_omega)
      _ = algebraMap ℚ (CycField 0) (u - v) + algebraMap ℚ (CycField 0) (-v) * ω := by
            rw [map_sub, map_neg]; ring
  have htr_eq : (y : CycField 0) + cycConj 0 (y : CycField 0) =
      algebraMap ℚ (CycField 0) (2 * u - v) := by
    calc (y : CycField 0) + cycConj 0 (y : CycField 0)
        = (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * ω) +
          (algebraMap ℚ (CycField 0) (u - v) + algebraMap ℚ (CycField 0) (-v) * ω) :=
            congrArg₂ (· + ·) huv hcy
      _ = algebraMap ℚ (CycField 0) (2 * u - v) := by
            rw [map_sub, map_sub, map_neg, map_mul, map_ofNat]; ring
  have hnm_eq : (y : CycField 0) * cycConj 0 (y : CycField 0) =
      algebraMap ℚ (CycField 0) (u ^ 2 - u * v + v ^ 2) := by
    trans (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * ω) *
      (algebraMap ℚ (CycField 0) (u - v) + algebraMap ℚ (CycField 0) (-v) * ω)
    · exact congrArg₂ (· * ·) huv hcy
    have hω2 : ω ^ 2 = -ω - 1 := by
      have hq : ω ^ 2 + ω + 1 = 0 := cyc0_omega_quad
      linear_combination hq
    calc (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * ω) *
          (algebraMap ℚ (CycField 0) (u - v) + algebraMap ℚ (CycField 0) (-v) * ω)
        = algebraMap ℚ (CycField 0) u * algebraMap ℚ (CycField 0) (u - v) +
          (algebraMap ℚ (CycField 0) u * algebraMap ℚ (CycField 0) (-v) +
            algebraMap ℚ (CycField 0) v * algebraMap ℚ (CycField 0) (u - v)) * ω +
          algebraMap ℚ (CycField 0) v * algebraMap ℚ (CycField 0) (-v) * ω ^ 2 := by ring
      _ = algebraMap ℚ (CycField 0) (u ^ 2 - u * v + v ^ 2) := by
          rw [hω2]; simp only [map_sub, map_add, map_neg, map_pow, map_mul]; ring
  have rat_int : ∀ q : ℚ, IsIntegral ℤ (algebraMap ℚ (CycField 0) q) → ∃ m : ℤ, (m : ℚ) = q :=
    fun q hq => IsIntegrallyClosed.isIntegral_iff.mp
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ (CycField 0))
        (algebraMap ℚ (CycField 0)).injective |>.mp hq)
  obtain ⟨t, ht⟩ := rat_int (2 * u - v) (htr_eq ▸ hyI.add hcyI)
  obtain ⟨n, hn⟩ := rat_int (u ^ 2 - u * v + v ^ 2) (hnm_eq ▸ hyI.mul hcyI)
  have hvsq : 3 * v ^ 2 = ((4 * n - t ^ 2 : ℤ) : ℚ) := by
    push_cast; rw [ht, hn]; ring
  have hv_den : v.den = 1 := by
    by_contra hne
    obtain ⟨ℓ, hℓp, hℓd⟩ := Nat.exists_prime_and_dvd hne
    have heqZ : 3 * v.num ^ 2 = (4 * n - t ^ 2) * (v.den : ℤ) ^ 2 := by
      have h1 : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.pos.ne'
      have h2 : 3 * (v.num : ℚ) ^ 2 = ((4 * n - t ^ 2 : ℤ) : ℚ) * (v.den : ℚ) ^ 2 := by
        have hv : v = (v.num : ℚ) / (v.den : ℚ) := (Rat.num_div_den v).symm
        rw [hv, div_pow] at hvsq; field_simp at hvsq; linear_combination hvsq
      exact Int.cast_injective (α := ℚ) (by push_cast; push_cast at h2; exact h2)
    have hℓZ : ((ℓ : ℤ) ^ 2) ∣ 3 * v.num ^ 2 := by
      rw [heqZ]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hℓd) 2) _
    have hcop1 : IsCoprime (ℓ : ℤ) v.num := by
      refine (Nat.prime_iff_prime_int.mp hℓp).coprime_iff_not_dvd.mpr fun hd => ?_
      have hdN : ℓ ∣ v.num.natAbs := Int.natCast_dvd.mp hd
      have h1 : ℓ ∣ v.num.natAbs.gcd v.den := Nat.dvd_gcd hdN hℓd
      rw [v.reduced] at h1; exact hℓp.not_dvd_one h1
    have hcop : IsCoprime ((ℓ : ℤ) ^ 2) (v.num ^ 2) := hcop1.pow
    have hℓ3 : ((ℓ : ℤ) ^ 2) ∣ 3 := hcop.dvd_of_dvd_mul_right hℓZ
    have hℓ3N : ℓ ^ 2 ∣ 3 := Int.natCast_dvd_natCast.mp (by simpa using hℓ3)
    have hle := Nat.le_of_dvd (by norm_num) hℓ3N
    have := hℓp.two_le
    nlinarith
  let b : ℤ := v.num
  have hvb : (b : ℚ) = v := by
    have := (Rat.num_div_den v).symm; rw [hv_den, Nat.cast_one, div_one] at this; exact this.symm
  have htb : (4 * n - t ^ 2 : ℤ) = 3 * b ^ 2 :=
    Int.cast_injective (by rw [← hvsq, ← hvb]; push_cast; ring)
  have heven : (2 : ℤ) ∣ t + b := by
    have : (t + b) * (t - b) = 4 * (n - b ^ 2) := by linarith
    have h2 : (2 : ℤ) ∣ (t + b) * (t - b) := ⟨2 * (n - b ^ 2), by linarith⟩
    rcases Int.prime_two.dvd_or_dvd h2 with h | h
    · exact h
    · rcases h with ⟨c, hc⟩; exact ⟨c + b, by linarith⟩
  rcases heven with ⟨a, ha⟩
  have hua : (a : ℚ) = u := by
    have : (2 : ℚ) * (a : ℚ) = (t : ℚ) + (b : ℚ) := by exact_mod_cast ha.symm
    rw [ht, hvb] at this; linarith
  refine ⟨a, b, ?_⟩
  exact huv.trans (by simp only [← hua, ← hvb, eq_ratCast, Rat.cast_intCast])

private noncomputable def omegaO : NumberField.RingOfIntegers (CycField 0) :=
  ⟨omegaCyc0,
    ⟨X ^ 2 + X + C 1, by
      have : (X ^ 2 + X + C 1 : ℤ[X]) = X ^ 2 + (X + C 1) := by ring
      rw [this]; exact Polynomial.monic_X_pow_add (by compute_degree!),
      by rw [eval₂_add, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_one]; exact cyc0_omega_quad⟩⟩

private noncomputable def eisNormQ (x : CycField 0) : ℚ :=
  Classical.choose (show ∃ q : ℚ, algebraMap ℚ (CycField 0) q = x * cycConj 0 x from by
      obtain ⟨u, v, rfl⟩ := rat_coord_cyc0 x
      refine ⟨u ^ 2 - u * v + v ^ 2, ?_⟩
      let ω : CycField 0 := omegaCyc0
      have hω2 : ω ^ 2 = -ω - 1 := by
        have hq : ω ^ 2 + ω + 1 = 0 := cyc0_omega_quad
        linear_combination hq
      have hcc : cycConj 0 (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * ω) =
          algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * (-1 - ω) := by
        rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes]
        exact congrArg _ (congrArg _ cycConj0_omega)
      symm
      change (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * ω) *
        cycConj 0 (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * ω) = _
      rw [hcc]
      calc (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * ω) *
            (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * (-1 - ω))
          = algebraMap ℚ (CycField 0) u * algebraMap ℚ (CycField 0) u -
            algebraMap ℚ (CycField 0) u * algebraMap ℚ (CycField 0) v -
            algebraMap ℚ (CycField 0) v * algebraMap ℚ (CycField 0) v * (ω ^ 2 + ω) := by ring
        _ = algebraMap ℚ (CycField 0) (u ^ 2 - u * v + v ^ 2) := by
            rw [hω2]; simp only [map_sub, map_add, map_pow, map_mul]; ring)

private lemma eisNormQ_spec (x : CycField 0) :
    algebraMap ℚ (CycField 0) (eisNormQ x) = x * cycConj 0 x := by
  unfold eisNormQ
  exact Classical.choose_spec (_ : ∃ q : ℚ, algebraMap ℚ (CycField 0) q = x * cycConj 0 x)

private lemma eisNormQ_coord (u v : ℚ) :
    eisNormQ (algebraMap ℚ (CycField 0) u +
      algebraMap ℚ (CycField 0) v * omegaCyc0) =
      u ^ 2 - u * v + v ^ 2 := by
  apply (algebraMap ℚ (CycField 0)).injective
  rw [eisNormQ_spec]
  let ω : CycField 0 := omegaCyc0
  have hω2 : ω ^ 2 = -ω - 1 := by
    have hq : ω ^ 2 + ω + 1 = 0 := cyc0_omega_quad
    linear_combination hq
  have hcc : cycConj 0 (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * ω) =
      algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * (-1 - ω) := by
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes]
    exact congrArg _ (congrArg _ cycConj0_omega)
  change (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * ω) *
    cycConj 0 (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * ω) = _
  rw [hcc]
  calc (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * ω) *
        (algebraMap ℚ (CycField 0) u + algebraMap ℚ (CycField 0) v * (-1 - ω))
      = algebraMap ℚ (CycField 0) u * algebraMap ℚ (CycField 0) u -
        algebraMap ℚ (CycField 0) u * algebraMap ℚ (CycField 0) v -
        algebraMap ℚ (CycField 0) v * algebraMap ℚ (CycField 0) v * (ω ^ 2 + ω) := by ring
    _ = algebraMap ℚ (CycField 0) (u ^ 2 - u * v + v ^ 2) := by
        rw [hω2]; simp only [map_sub, map_add, map_pow, map_mul]; ring

private lemma eisNormQ_mul (x y : CycField 0) :
    eisNormQ (x * y) = eisNormQ x * eisNormQ y := by
  apply (algebraMap ℚ (CycField 0)).injective
  rw [map_mul, eisNormQ_spec, eisNormQ_spec, eisNormQ_spec, map_mul]; ring

private lemma eisNormQ_nonneg (x : CycField 0) : 0 ≤ eisNormQ x := by
  obtain ⟨u, v, rfl⟩ := rat_coord_cyc0 x
  rw [eisNormQ_coord]
  nlinarith [sq_nonneg (2 * u - v), sq_nonneg v]

private lemma eisNormQ_eq_zero_iff (x : CycField 0) : eisNormQ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨u, v, rfl⟩ := rat_coord_cyc0 x
    rw [eisNormQ_coord] at h
    have hv : v = 0 := by nlinarith [sq_nonneg (2 * u - v), sq_nonneg v]
    have hu : u = 0 := by subst hv; nlinarith
    simp only [hu, hv, map_zero, zero_mul, add_zero]
  · rintro rfl
    apply (algebraMap ℚ (CycField 0)).injective
    rw [eisNormQ_spec, map_zero, map_zero, mul_zero]

private noncomputable def eisNormNat (y : NumberField.RingOfIntegers (CycField 0)) : ℕ :=
  (eisNormQ (y : CycField 0)).num.toNat

private lemma eisNormNat_cast (y : NumberField.RingOfIntegers (CycField 0)) :
    ((eisNormNat y : ℕ) : ℚ) = eisNormQ (y : CycField 0) := by
  obtain ⟨a, b, hab⟩ := int_coord_ringOfIntegers_cyc0 y
  have hq : eisNormQ (y : CycField 0) = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℚ) := by
    have hab' : (y : CycField 0) = algebraMap ℚ (CycField 0) (a : ℚ) +
        algebraMap ℚ (CycField 0) (b : ℚ) * omegaCyc0 := by
      simpa using hab
    rw [hab', eisNormQ_coord]; push_cast; ring
  have hnn : 0 ≤ a ^ 2 - a * b + b ^ 2 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  have hnum : (eisNormQ (y : CycField 0)).num = a ^ 2 - a * b + b ^ 2 := by
    rw [hq]
    exact Rat.num_intCast _
  have hnat : ((eisNormNat y : ℕ) : ℤ) = a ^ 2 - a * b + b ^ 2 := by
    dsimp only [eisNormNat]; rw [hnum]; exact Int.toNat_of_nonneg hnn
  rw [hq]; exact_mod_cast hnat

private lemma eisNormNat_mul (x y : NumberField.RingOfIntegers (CycField 0)) :
    eisNormNat (x * y) = eisNormNat x * eisNormNat y := by
  have : ((eisNormNat (x * y) : ℕ) : ℚ) = ((eisNormNat x * eisNormNat y : ℕ) : ℚ) := by
    rw [Nat.cast_mul, eisNormNat_cast, eisNormNat_cast, eisNormNat_cast]
    exact eisNormQ_mul (x : CycField 0) (y : CycField 0)
  exact_mod_cast this

private lemma eis_pir : IsPrincipalIdealRing (NumberField.RingOfIntegers (CycField 0)) := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · exact ⟨0, by simp [hI]⟩
  obtain ⟨x₀, hx₀I, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hex : ∃ n : ℕ, ∃ x ∈ I, x ≠ 0 ∧ eisNormNat x = n := ⟨eisNormNat x₀, x₀, hx₀I, hx₀0, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨x, hxI, hx0, hxn⟩ := Nat.find_spec hex
  refine ⟨x, le_antisymm (fun y hyI => ?_)
    ((Ideal.span_singleton_le_iff_mem I).mpr hxI)⟩
  have hxK0 : (x : CycField 0) ≠ 0 := fun h => hx0 (Subtype.ext h)
  obtain ⟨u, v, huv⟩ := rat_coord_cyc0 ((y : CycField 0) / (x : CycField 0))
  let a : ℤ := round u
  let b : ℤ := round v
  have hau : |u - (a : ℚ)| ≤ 1 / 2 := abs_sub_round u
  have hbv : |v - (b : ℚ)| ≤ 1 / 2 := abs_sub_round v
  let q : NumberField.RingOfIntegers (CycField 0) := (a : _) + (b : _) * omegaO
  let r : NumberField.RingOfIntegers (CycField 0) := y - q * x
  have hrI : r ∈ I := I.sub_mem hyI (I.mul_mem_left q hxI)
  have hr0 : r = 0 := by
    by_contra hrne
    have hlt : eisNormNat r < n₀ := by
      have hqlt : ((eisNormNat r : ℕ) : ℚ) < ((n₀ : ℕ) : ℚ) := by
        dsimp only [n₀]; rw [← hxn, eisNormNat_cast, eisNormNat_cast]
        have hreq : (r : CycField 0) =
            (algebraMap ℚ (CycField 0) (u - a) +
              algebraMap ℚ (CycField 0) (v - b) *
                omegaCyc0) * (x : CycField 0) := by
          have hyx : (y : CycField 0) =
              (algebraMap ℚ (CycField 0) u +
                algebraMap ℚ (CycField 0) v *
                  omegaCyc0) * (x : CycField 0) := by
            rw [← huv, div_mul_cancel₀ _ hxK0]
          have hqK : (q : CycField 0) = algebraMap ℚ (CycField 0) (a : ℚ) +
              algebraMap ℚ (CycField 0) (b : ℚ) * omegaCyc0 := by
            change (a : CycField 0) + (b : CycField 0) * omegaCyc0 = _
            simp only [eq_ratCast, Rat.cast_intCast]
          change (y : CycField 0) - (q : CycField 0) * (x : CycField 0) = _
          exact (congrArg₂ (· - ·) hyx (congrArg (· *
            (x : CycField 0)) hqK)).trans (by rw [map_sub, map_sub]; ring)
        rw [hreq, eisNormQ_mul, eisNormQ_coord]
        have hxpos : 0 < eisNormQ (x : CycField 0) :=
          lt_of_le_of_ne (eisNormQ_nonneg _)
            (fun h => hxK0 ((eisNormQ_eq_zero_iff _).mp h.symm))
        have hdu : (u - a) ^ 2 ≤ 1 / 4 := by
          have := sq_le_sq.mpr (show |u - (a : ℚ)| ≤ |1 / 2| by simpa using hau)
          nlinarith
        have hdv : (v - b) ^ 2 ≤ 1 / 4 := by
          have := sq_le_sq.mpr (show |v - (b : ℚ)| ≤ |1 / 2| by simpa using hbv)
          nlinarith
        have hduv : |(u - a) * (v - b)| ≤ 1 / 4 := by
          rw [abs_mul]
          calc |u - (a : ℚ)| * |v - (b : ℚ)| ≤ (1 / 2) * (1 / 2) :=
                mul_le_mul hau hbv (abs_nonneg _) (by norm_num)
            _ = 1 / 4 := by norm_num
        have hsmall : (u - a) ^ 2 - (u - a) * (v - b) + (v - b) ^ 2 < 1 := by
          have := neg_abs_le ((u - a) * (v - b))
          linarith
        nlinarith
      exact_mod_cast hqlt
    exact Nat.find_min hex hlt ⟨r, hrI, hrne, rfl⟩
  rw [Ideal.mem_span_singleton]
  exact ⟨q, by rw [mul_comm]; exact sub_eq_zero.mp hr0⟩

private lemma eis_unit_form (u : (NumberField.RingOfIntegers (CycField 0))ˣ) :
    ∃ (j : ℕ) (s : NumberField.RingOfIntegers (CycField 0)),
      j < 3 ∧ (u : NumberField.RingOfIntegers (CycField 0)) = omegaO ^ j * s ^ 3 := by
  have hn1 : eisNormNat (u : NumberField.RingOfIntegers (CycField 0)) = 1 := by
    have := eisNormNat_mul (u : _) ((u⁻¹ : (NumberField.RingOfIntegers (CycField 0))ˣ) : _)
    rw [show (u : NumberField.RingOfIntegers (CycField 0)) *
      (u⁻¹ : (NumberField.RingOfIntegers (CycField 0))ˣ) = 1 from Units.mul_inv u] at this
    have h1 : eisNormNat 1 = 1 := by
      have : ((eisNormNat 1 : ℕ) : ℚ) = 1 := by
        rw [eisNormNat_cast]
        apply (algebraMap ℚ (CycField 0)).injective
        rw [eisNormQ_spec]; simp only [map_one, mul_one]
      exact_mod_cast this
    rw [h1] at this
    exact Nat.eq_one_of_mul_eq_one_right this.symm
  obtain ⟨a, b, hab⟩ := int_coord_ringOfIntegers_cyc0 (u : _)
  have heq : a ^ 2 - a * b + b ^ 2 = 1 := by
    have hq : eisNormQ ((u : NumberField.RingOfIntegers (CycField 0)) : CycField 0) = 1 := by
      rw [← eisNormNat_cast, hn1, Nat.cast_one]
    have hab' : ((u : NumberField.RingOfIntegers (CycField 0)) : CycField 0) =
        algebraMap ℚ (CycField 0) (a : ℚ) +
          algebraMap ℚ (CycField 0) (b : ℚ) *
            omegaCyc0 := by simpa using hab
    have hq' := (congrArg eisNormQ hab').symm.trans hq; rw [eisNormQ_coord] at hq'; have hq := hq'
    exact_mod_cast hq
  have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by linarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
  have hb_cases : b = 0 ∨ b = 1 ∨ b = -1 := by
    have h1 : -1 ≤ b := by nlinarith
    have h2 : b ≤ 1 := by nlinarith
    omega
  have hω2 : omegaO ^ 2 = -1 - omegaO := Subtype.ext (by
    change omegaCyc0 ^ 2 = -1 - omegaCyc0
    linear_combination cyc0_omega_quad)
  rcases hb_cases with rfl | rfl | rfl
  · have ha : a = 1 ∨ a = -1 := by
      have : a ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp this with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases ha with rfl | rfl
    · exact ⟨0, 1, by omega, Subtype.ext (hab.trans (by
        simp only [pow_zero, one_pow, mul_one]; push_cast; change _ = (1 : CycField 0); ring))⟩
    · exact ⟨0, -1, by omega, Subtype.ext (hab.trans (by
        have h1 : omegaO ^ 0 * (-1) ^ 3 = -1 := by ring
        rw [h1]; push_cast; change _ = (-1 : CycField 0); ring))⟩
  · have ha : a = 0 ∨ a = 1 := by
      have : (2 * a - 1) ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp this with h | h <;> omega
    rcases ha with rfl | rfl
    · exact ⟨1, 1, by omega, Subtype.ext (by
        refine hab.trans ?_; push_cast; change _ = omegaCyc0 ^ 1 * 1 ^ 3; ring)⟩
    · refine ⟨2, -1, by omega, ?_⟩
      have : omegaO ^ 2 * (-1) ^ 3 = 1 + omegaO := by rw [hω2]; ring
      rw [this]
      exact Subtype.ext (hab.trans (by push_cast; change _ = (1 : CycField 0) + omegaCyc0; ring))
  · have ha : a = 0 ∨ a = -1 := by
      have : (2 * a + 1) ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp this with h | h <;> omega
    rcases ha with rfl | rfl
    · exact ⟨1, -1, by omega, Subtype.ext (by
        refine hab.trans ?_; push_cast; change _ = omegaCyc0 ^ 1 * (-1) ^ 3; ring)⟩
    · refine ⟨2, 1, by omega, ?_⟩
      have : omegaO ^ 2 * 1 ^ 3 = -1 - omegaO := by rw [hω2]; ring
      rw [this]
      exact Subtype.ext (hab.trans (by push_cast; change _ = (-1 : CycField 0) - omegaCyc0; ring))

private noncomputable def piEis : NumberField.RingOfIntegers (CycField 0) := 1 - omegaO

private lemma piEis_norm : eisNormNat piEis = 3 := by
  have : ((eisNormNat piEis : ℕ) : ℚ) = 3 := by
    rw [eisNormNat_cast]
    have heq : (piEis : CycField 0) = algebraMap ℚ (CycField 0) 1 +
        algebraMap ℚ (CycField 0) (-1) * omegaCyc0 := by
      change (1 : CycField 0) - omegaCyc0 = _; simp only [map_one, map_neg]; ring
    rw [heq, eisNormQ_coord]; norm_num
  exact_mod_cast this

private lemma three_eq_unit_mul_piEis_sq :
    (3 : NumberField.RingOfIntegers (CycField 0)) = (-omegaO ^ 2) * piEis ^ 2 := by
  apply Subtype.ext
  let ω : CycField 0 := omegaCyc0
  change (3 : CycField 0) = (-ω ^ 2) * (1 - ω) ^ 2
  have hq : ω ^ 2 + ω + 1 = 0 := cyc0_omega_quad
  linear_combination (ω ^ 2 - 3 * ω + 3) * hq

private lemma piEis_prime : Prime piEis := by
  let _ : IsPrincipalIdealRing (NumberField.RingOfIntegers (CycField 0)) := eis_pir
  have hirr : Irreducible piEis := by
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · rcases hu with ⟨u, hu⟩
      have := eisNormNat_mul (u : _) ((u⁻¹ : (NumberField.RingOfIntegers (CycField 0))ˣ) : _)
      have h1 : eisNormNat (u : NumberField.RingOfIntegers (CycField 0)) = 3 := by
        rw [hu, piEis_norm]
      rw [show (u : NumberField.RingOfIntegers (CycField 0)) *
        (u⁻¹ : (NumberField.RingOfIntegers (CycField 0))ˣ) = 1 from Units.mul_inv u, h1] at this
      have h1 : eisNormNat 1 = 1 := by
        have : ((eisNormNat 1 : ℕ) : ℚ) = 1 := by
          rw [eisNormNat_cast]; apply (algebraMap ℚ (CycField 0)).injective
          rw [eisNormQ_spec]; simp only [map_one, mul_one]
        exact_mod_cast this
      rw [h1] at this; omega
    · have hn : eisNormNat a * eisNormNat b = 3 := by
        rw [← eisNormNat_mul, ← hab, piEis_norm]
      have hunit_of_norm1 : ∀ z : NumberField.RingOfIntegers (CycField 0),
          eisNormNat z = 1 → IsUnit z := fun z hz => by
        have hczI : IsIntegral ℤ (cycConj 0 (z : CycField 0)) :=
          (NumberField.RingOfIntegers.isIntegral_coe z).map (cycConj 0)
        let cz : NumberField.RingOfIntegers (CycField 0) := ⟨cycConj 0 (z : CycField 0), hczI⟩
        have hmul : z * cz = 1 := Subtype.ext (by
          change (z : CycField 0) * cycConj 0 (z : CycField 0) = 1
          rw [← eisNormQ_spec, ← eisNormNat_cast, hz, Nat.cast_one, map_one])
        exact IsUnit.of_mul_eq_one cz hmul
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ ⟨eisNormNat b, hn.symm⟩ with ha1 | ha3
      · exact Or.inl (hunit_of_norm1 a ha1)
      · rw [ha3] at hn; exact Or.inr (hunit_of_norm1 b (by omega))
  have hmax : (Ideal.span {piEis}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  exact (Ideal.span_singleton_prime (fun h => by
    have := piEis_norm; rw [h] at this
    have h0 : ((eisNormNat 0 : ℕ) : ℚ) = 0 := by
      rw [eisNormNat_cast]
      exact (eisNormQ_eq_zero_iff 0).mpr rfl
    have h0' : eisNormNat 0 = 0 := by exact_mod_cast h0
    omega)).mp hmax.isPrime

private lemma eis_factor_cube_outside_three
    {x : NumberField.RingOfIntegers (CycField 0)} (hx0 : x ≠ 0)
    (hdiv3 : ∀ P : Ideal (NumberField.RingOfIntegers (CycField 0)),
      P.IsPrime → P ≠ ⊥ → (3 : NumberField.RingOfIntegers (CycField 0)) ∉ P →
        ∀ m : ℕ, Ideal.span {x} ≤ P ^ m → ¬ Ideal.span {x} ≤ P ^ (m + 1) → 3 ∣ m) :
    ∃ (a b : ℕ) (γ : CycField 0),
      a < 3 ∧ b < 3 ∧ γ ≠ 0 ∧
        (x : CycField 0) = (omegaO : CycField 0) ^ b * (piEis : CycField 0) ^ a * γ ^ 3 := by
  classical
  let _ : FiniteDimensional ℚ (CycField 0) := fd_CycField 0
  let R := NumberField.RingOfIntegers (CycField 0)
  let _ : IsPrincipalIdealRing R := eis_pir
  let I : Ideal R := Ideal.span {x}
  have hI0 : I ≠ ⊥ := by simp [I, hx0]
  let P₃ : Ideal R := Ideal.span {piEis}
  have hP3p : P₃.IsPrime := Ideal.span_singleton_prime piEis_prime.ne_zero |>.mpr piEis_prime
  have hP30 : P₃ ≠ ⊥ := by simp [P₃, piEis_prime.ne_zero]
  have huniqP3 : ∀ P : Ideal R, P.IsPrime → (3 : R) ∈ P → P = P₃ := fun P hPp h3P => by
    rw [three_eq_unit_mul_piEis_sq] at h3P
    have hpiP : piEis ∈ P := by
      rcases hPp.mem_or_mem h3P with hu | hpi2
      · exfalso
        have h1 : (1 : R) ∈ P := by
          have : (-omegaO ^ 2) * (-omegaO) = 1 := Subtype.ext (by
            let ω : CycField 0 := omegaCyc0
            change (-ω ^ 2) * (-ω) = 1
            linear_combination (ω - 1) * cyc0_omega_quad)
          rw [← this]; exact P.mul_mem_right _ hu
        exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      · exact hPp.mem_of_pow_mem 2 hpi2
    have hle : P₃ ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hpiP
    exact ((hP3p.isMaximal hP30).eq_of_le hPp.ne_top hle).symm
  let facs := UniqueFactorizationMonoid.normalizedFactors I
  have hprod : facs.prod = I :=
    ideal_nf_prod hI0
  let e₃ : ℕ := Multiset.count P₃ facs
  have hmult3 : ∀ P ∈ facs.toFinset, P ≠ P₃ → 3 ∣ Multiset.count P facs := fun P hPf hPne => by
    have hPmem : P ∈ facs := Multiset.mem_toFinset.mp hPf
    have hPirr : Irreducible P :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPmem
    have hPp : P.IsPrime :=
      Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr)
    have hP0 : P ≠ ⊥ := hPirr.ne_zero
    have h3nP : (3 : R) ∉ P := fun h3 => hPne (huniqP3 P hPp h3)
    let m := Multiset.count P facs
    have hle_m : I ≤ P ^ m := by
      rw [← hprod]
      rw [hprod]; exact (dedekind_count_of_le_not_le hPp hP0 hI0).1
    have hnle_m1 : ¬ I ≤ P ^ (m + 1) := fun hle1 => by
      have hdvd : P ^ (m + 1) ∣ facs.prod := by rw [hprod]; exact Ideal.dvd_iff_le.mpr hle1
      have hPnorm : normalize P = P :=
        UniqueFactorizationMonoid.normalize_normalized_factor P hPmem
      have hle_cnt : m + 1 ≤ Multiset.count P facs := by
        have hsub := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero (m + 1) hP0) (hprod.symm ▸ hI0)).mp hdvd
        have hnf_pow : UniqueFactorizationMonoid.normalizedFactors (P ^ (m + 1)) =
            Multiset.replicate (m + 1) P := by
          rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hPirr, hPnorm,
            Multiset.nsmul_singleton]
        rw [hprod, hnf_pow] at hsub
        simpa [Multiset.count_replicate] using Multiset.count_le_of_le P hsub
      omega
    exact hdiv3 P hPp hP0 h3nP m hle_m hnle_m1
  let J : Ideal R := ∏ P ∈ facs.toFinset.erase P₃, P ^ (Multiset.count P facs / 3)
  have hIeq : I = P₃ ^ e₃ * J ^ 3 := by
    have hpmc : facs.prod = ∏ P ∈ facs.toFinset, P ^ Multiset.count P facs :=
      Finset.prod_multiset_count facs
    rw [← hprod, hpmc]
    have hJ3 : J ^ 3 = ∏ P ∈ facs.toFinset.erase P₃, P ^ Multiset.count P facs := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun P hP => ?_
      rw [← pow_mul, Nat.div_mul_cancel
        (hmult3 P (Finset.mem_of_mem_erase hP) (Finset.ne_of_mem_erase hP))]
    rw [hJ3]
    by_cases hmem : P₃ ∈ facs.toFinset
    · exact (Finset.mul_prod_erase facs.toFinset (fun P => P ^ Multiset.count P facs) hmem).symm
    · have he0 : e₃ = 0 := Multiset.count_eq_zero.mpr (fun h => hmem (Multiset.mem_toFinset.mpr h))
      rw [Finset.erase_eq_of_notMem hmem, he0, pow_zero, one_mul]
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal J
  have hspan : Ideal.span {x} = Ideal.span {piEis ^ e₃ * g ^ 3} := by
    change I = _
    rw [hIeq, hg, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
  have hassoc : Associated (piEis ^ e₃ * g ^ 3) x :=
    (Ideal.span_singleton_eq_span_singleton.mp hspan).symm
  rcases hassoc with ⟨u, hu⟩
  obtain ⟨b, s, hb3, hub⟩ := eis_unit_form u
  have hg0 : (g : CycField 0) ≠ 0 := fun h => by
    have : g = 0 := Subtype.ext h
    rw [this] at hu; simp at hu; exact hx0 hu.symm
  have hs0 : (s : CycField 0) ≠ 0 := fun h => by
    have : s = 0 := Subtype.ext h
    rw [this] at hub; simp at hub
  have hpi0 : (piEis : CycField 0) ≠ 0 :=
    fun h => piEis_prime.ne_zero (Subtype.ext h)
  refine ⟨e₃ % 3, b, (piEis : CycField 0) ^ (e₃ / 3) * (g : CycField 0) * (s : CycField 0),
    Nat.mod_lt _ (by norm_num), hb3,
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hpi0) hg0) hs0, ?_⟩
  have hux : (x : CycField 0) =
      (piEis : CycField 0) ^ e₃ * (g : CycField 0) ^ 3 *
        ((omegaO : CycField 0) ^ b * (s : CycField 0) ^ 3) := by
    have := congrArg (fun z : R => (z : CycField 0)) hu.symm
    rw [hub] at this; simpa using this
  have hpie : (piEis : CycField 0) ^ e₃ =
      (piEis : CycField 0) ^ (e₃ % 3) * ((piEis : CycField 0) ^ (e₃ / 3)) ^ 3 := by
    rw [← pow_mul, ← pow_add, mul_comm (e₃ / 3) 3, Nat.mod_add_div]
  rw [hux, hpie]; ring

private lemma dedekind_ord_eq_of_le_not_le {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P I : Ideal R} (hPp : P.IsPrime) (hP0 : P ≠ ⊥) (hI0 : I ≠ ⊥) :
    ∃ m : ℕ, I ≤ P ^ m ∧ ¬ I ≤ P ^ (m + 1) :=
  ⟨_, dedekind_count_of_le_not_le hPp hP0 hI0⟩

private lemma dedekind_ord_unique {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P I : Ideal R} {m₁ m₂ : ℕ} (h1 : I ≤ P ^ m₁) (hn1 : ¬ I ≤ P ^ (m₁ + 1))
    (h2 : I ≤ P ^ m₂) (hn2 : ¬ I ≤ P ^ (m₂ + 1)) : m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hn1 (h2.trans (Ideal.pow_le_pow_right hlt))
  · exact hn2 (h1.trans (Ideal.pow_le_pow_right hgt))

private lemma clear_denom_integral {L : Type*} [Field L] [Algebra ℚ L]
    (β₀ : L) (hβ₀I : IsIntegral ℚ β₀) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : L) * β₀) := by
  classical
  let p := minpoly ℚ β₀
  have hpm : p.Monic := minpoly.monic hβ₀I
  let m := p.natDegree
  let D : ℕ := ∏ i ∈ Finset.range m, (p.coeff i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hDint : ∀ i ∈ Finset.range m, ∃ c : ℤ, (c : ℚ) = (D : ℚ) * p.coeff i := fun i hi => by
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j => (p.coeff j).den) hi
    let r : ℚ := p.coeff i
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hDt : (D : ℚ) = (r.den : ℚ) * (t : ℚ) := by exact_mod_cast ht
    refine ⟨(t : ℤ) * r.num, ?_⟩
    have hr : p.coeff i = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [Int.cast_mul, Int.cast_natCast, hDt, hr]; field_simp
  let ci : ℕ → ℤ := fun i =>
    if hi : i ∈ Finset.range m then (D : ℤ) ^ (m - 1 - i) * Classical.choose (hDint i hi) else 0
  have hci : ∀ i ∈ Finset.range m, (ci i : ℚ) = (D : ℚ) ^ (m - i) * p.coeff i := fun i hi => by
    have hilt : i < m := Finset.mem_range.mp hi
    simp only [ci, dif_pos hi, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Classical.choose_spec (hDint i hi)]
    rw [← mul_assoc, ← pow_succ, show m - 1 - i + 1 = m - i by omega]
  let Qp : ℤ[X] := X ^ m + ∑ i ∈ Finset.range m, C (ci i) * X ^ i
  have hQm : Qp.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr ?_)
    intro i hi
    exact (Polynomial.degree_C_mul_X_pow_le i (ci i)).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  refine ⟨(D : ℤ), Int.natCast_ne_zero.mpr hDpos.ne', Qp, hQm, ?_⟩
  have hpeq : p = X ^ m + ∑ i ∈ Finset.range m, C (p.coeff i) * X ^ i := by
    have h1 := p.as_sum_range_C_mul_X_pow
    rw [Finset.sum_range_succ, show p.coeff m = 1 from hpm.leadingCoeff, C_1, one_mul,
      add_comm] at h1
    exact h1
  have h0 : aeval β₀ p = 0 := minpoly.aeval ℚ β₀
  rw [hpeq, map_add, map_pow, aeval_X, map_sum] at h0
  simp only [Qp, eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C]
  have hsum : ∑ i ∈ Finset.range m,
        (algebraMap ℤ L) (ci i) * ((↑(D : ℤ) : L) * β₀) ^ i =
      (algebraMap ℚ L (D : ℚ)) ^ m *
        ∑ i ∈ Finset.range m, algebraMap ℚ L (p.coeff i) * β₀ ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < m := Finset.mem_range.mp hi
    have hcast : (algebraMap ℤ L) (ci i) = algebraMap ℚ L (ci i : ℚ) := by simp
    have hDcast : (↑(D : ℤ) : L) = algebraMap ℚ L (D : ℚ) := by simp
    rw [hcast, hci i hi, map_mul, map_pow, mul_pow, hDcast]
    have hpow : (algebraMap ℚ L (D : ℚ)) ^ (m - i) * (algebraMap ℚ L (D : ℚ)) ^ i =
        (algebraMap ℚ L (D : ℚ)) ^ m := by rw [← pow_add, show m - i + i = m by omega]
    calc algebraMap ℚ L (D : ℚ) ^ (m - i) * algebraMap ℚ L (p.coeff i) *
            (algebraMap ℚ L (D : ℚ) ^ i * β₀ ^ i)
        = (algebraMap ℚ L (D : ℚ) ^ (m - i) * algebraMap ℚ L (D : ℚ) ^ i) *
            (algebraMap ℚ L (p.coeff i) * β₀ ^ i) := by ring
      _ = algebraMap ℚ L (D : ℚ) ^ m * (algebraMap ℚ L (p.coeff i) * β₀ ^ i) := by rw [hpow]
  have hlead : ((↑(D : ℤ) : L) * β₀) ^ m = (algebraMap ℚ L (D : ℚ)) ^ m * β₀ ^ m := by
    have hDcast : (↑(D : ℤ) : L) = algebraMap ℚ L (D : ℚ) := by simp
    rw [mul_pow, hDcast]
  have h0' : β₀ ^ m + ∑ i ∈ Finset.range m, algebraMap ℚ L (p.coeff i) * β₀ ^ i = 0 := by
    simpa only [map_mul, map_pow, aeval_X, aeval_C] using h0
  rw [hlead, hsum, ← mul_add, h0', mul_zero]

private lemma kummer_cube_ord_dvd_three (E : IntermediateField ℚ Qbar)
    [hEFD : FiniteDimensional ℚ E] [hEN : Normal ℚ E]
    (hfr : Module.finrank ℚ E = 3) (hunr : IsUnramRat E)
    (hfrEk : Module.finrank ℚ ↥(E ⊔ CycField 0) = 6)
    (βO : NumberField.RingOfIntegers ↥(E ⊔ CycField 0)) (hβ0 : (βO : ↥(E ⊔ CycField 0)) ≠ 0)
    (αO : NumberField.RingOfIntegers (CycField 0)) (hαO0 : αO ≠ 0)
    (hβα : ((αO : CycField 0) : Qbar) =
      (((βO : ↥(E ⊔ CycField 0)) ^ 3 : ↥(E ⊔ CycField 0)) : Qbar))
    (P : Ideal (NumberField.RingOfIntegers (CycField 0)))
    (hPp : P.IsPrime) (hP0 : P ≠ ⊥) (h3P : (3 : NumberField.RingOfIntegers (CycField 0)) ∉ P)
    (m : ℕ) (hlem : Ideal.span {αO} ≤ P ^ m) (hnlem : ¬ Ideal.span {αO} ≤ P ^ (m + 1)) :
    3 ∣ m := by
  let k := CycField 0
  let _ : FiniteDimensional ℚ k := fd_CycField 0
  let _ : Normal ℚ k := normal_CycField 0
  have hfrk : Module.finrank ℚ k = 2 := by rw [finrank_CycField 0]; norm_num
  let Ek : IntermediateField ℚ Qbar := E ⊔ k
  have hEkFD : FiniteDimensional ℚ Ek := fd_sup E k
  have hEkN : Normal ℚ Ek := normal_sup_of_normal E k hEN (normal_CycField 0)
  let Ek_k := IntermediateField.extendScalars (le_sup_right : k ≤ Ek)
  let Ek_E := IntermediateField.extendScalars (le_sup_left : E ≤ Ek)
  let _ : FiniteDimensional ℚ Ek_k := hEkFD
  let _ : FiniteDimensional ℚ Ek_E := hEkFD
  let _ : Normal ℚ Ek_k := hEkN
  let _ : Normal ℚ Ek_E := hEkN
  let _ : FiniteDimensional k Ek_k := FiniteDimensional.right ℚ k Ek_k
  let _ : FiniteDimensional E Ek_E := FiniteDimensional.right ℚ E Ek_E
  have : NumberField k := {}
  have : NumberField E := {}
  have : NumberField Ek_k := {}
  have : NumberField Ek_E := {}
  obtain ⟨Q, hQp, hQ0, hQlies⟩ :=
    exists_prime_over (S := NumberField.RingOfIntegers Ek_k) P hPp hP0
  have hQover : P = Q.under (NumberField.RingOfIntegers k) := hQlies.over
  let Q2 : Ideal (NumberField.RingOfIntegers Ek_E) :=
    { carrier := {x | (⟨⟨x.1.1, x.1.2⟩, x.2⟩ : NumberField.RingOfIntegers Ek_k) ∈ Q}
      add_mem' := fun ha hb => Q.add_mem ha hb
      zero_mem' := Q.zero_mem
      smul_mem' := fun a _ hx => Q.mul_mem_left ⟨⟨a.1.1, a.1.2⟩, a.2⟩ hx }
  have hQ2p : Q2.IsPrime := ⟨fun ht => hQp.ne_top
      ((Ideal.eq_top_iff_one Q).mpr ((Ideal.eq_top_iff_one Q2).mp ht)),
    fun hxy => hQp.mem_or_mem hxy⟩
  have hQ20 : Q2 ≠ ⊥ := fun hb => hQ0 ((Submodule.eq_bot_iff Q).mpr fun x hx =>
    Subtype.ext (Subtype.ext (congrArg (fun z : NumberField.RingOfIntegers Ek_E => z.1.1)
      ((Submodule.eq_bot_iff Q2).mp hb ⟨⟨x.1.1, x.1.2⟩, x.2⟩ hx))))
  let QE : Ideal (NumberField.RingOfIntegers E) := Q2.under (NumberField.RingOfIntegers E)
  have hQEp : QE.IsPrime := Ideal.comap_isPrime _ Q2
  have hQE0 : QE ≠ ⊥ := under_ne_bot Q2 hQ2p hQ20
  have heE1 : QE.ramificationIdx (NumberField.RingOfIntegers ℚ) = 1 := by
    rw [← ramif_over_bot_eq_rat E QE hQEp hQE0]
    exact hunr.2 QE hQEp hQE0 (fun h3 => h3P (hQover ▸ h3))
  have heEk1 := ramif_tower_fields ℚ E Ek_E Q2 hQ2p hQ20
  have heEk2 := ramif_tower_fields ℚ k Ek_k Q hQp hQ0
  rw [heE1, one_mul] at heEk1
  have hd_k : Q.ramificationIdx (NumberField.RingOfIntegers k) ∣ 3 := by
    have : Normal k Ek_k := Normal.tower_top_of_normal ℚ k Ek_k
    have : IsGalois k Ek_k := isGalois_of_normal
    have hfr3 : Module.finrank k Ek_k = 3 := by
      have hm := Module.finrank_mul_finrank ℚ k Ek_k
      have h6 : Module.finrank ℚ Ek_k = 6 := hfrEk
      rw [hfrk, h6] at hm; omega
    rw [← hfr3]; exact ramif_dvd_finrank_gal k Ek_k Q hQp hQ0
  have hd_E : Q2.ramificationIdx (NumberField.RingOfIntegers E) ∣ 2 := by
    have : Normal E Ek_E := Normal.tower_top_of_normal ℚ E Ek_E
    have : IsGalois E Ek_E := isGalois_of_normal
    have hfr2 : Module.finrank E Ek_E = 2 := by
      have hm := Module.finrank_mul_finrank ℚ E Ek_E
      have h6 : Module.finrank ℚ Ek_E = 6 := hfrEk
      rw [hfr, h6] at hm; omega
    rw [← hfr2]; exact ramif_dvd_finrank_gal E Ek_E Q2 hQ2p hQ20
  have heQP1 : Q.ramificationIdx (NumberField.RingOfIntegers k) = 1 := by
    have hsame : Q.ramificationIdx (NumberField.RingOfIntegers ℚ) =
        Q2.ramificationIdx (NumberField.RingOfIntegers ℚ) := rfl
    have hdvd2 : Q.ramificationIdx (NumberField.RingOfIntegers k) ∣ 2 :=
      dvd_trans ⟨_, (heEk1.symm.trans (hsame.symm.trans heEk2)).trans (mul_comm _ _)⟩ hd_E
    have h1 : Q.ramificationIdx (NumberField.RingOfIntegers k) ∣ 1 :=
      (show Nat.Coprime 3 2 by norm_num) ▸ Nat.dvd_gcd hd_k hdvd2
    exact Nat.eq_one_of_dvd_one h1
  have hmap_not_sq : ¬ Ideal.map
      (algebraMap (NumberField.RingOfIntegers k) (NumberField.RingOfIntegers Ek_k)) P ≤ Q ^ 2 := by
    rw [hQover]; exact not_le_sq_of_ramif_eq_one Q hQp hQ0 heQP1
  let βOk : NumberField.RingOfIntegers Ek_k := ⟨⟨βO.1.1, βO.1.2⟩, βO.2⟩
  have hβOk0 : βOk ≠ 0 := fun h =>
    hβ0 (Subtype.ext (congrArg (fun z : NumberField.RingOfIntegers Ek_k => z.1.1) h))
  have hβspan0 : Ideal.span {βOk} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hβOk0
  have hαspan0 : Ideal.span {αO} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hαO0
  obtain ⟨v, hv1, hv2⟩ := dedekind_ord_eq_of_le_not_le hQp hQ0 hβspan0
  have hαspan : Ideal.map
      (algebraMap (NumberField.RingOfIntegers k) (NumberField.RingOfIntegers Ek_k))
      (Ideal.span {αO}) = Ideal.span {βOk} ^ 3 := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
    congr 1; congr 1
    exact Subtype.ext (Subtype.ext hβα)
  have hpow_mono : ∀ {I J : Ideal (NumberField.RingOfIntegers Ek_k)} (h : I ≤ J) (r : ℕ),
      I ^ r ≤ J ^ r := fun h r => by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h
  have hmap_le_m : Ideal.span {βOk} ^ 3 ≤ Q ^ m := by
    rw [← hαspan]
    exact (Ideal.map_mono hlem).trans (by
      rw [Ideal.map_pow]
      exact hpow_mono (Ideal.map_le_iff_le_comap.mpr hQover.le) m)
  have hmap_nle_m1 : ¬ Ideal.span {βOk} ^ 3 ≤ Q ^ (m + 1) := by
    rw [← hαspan]
    exact ord_map_not_le_succ
      (R := NumberField.RingOfIntegers k) (S := NumberField.RingOfIntegers Ek_k)
      (fun a b hab => Subtype.ext (Subtype.ext
        (show ((a : k) : Qbar) = ((b : k) : Qbar) from
          congrArg (fun z : NumberField.RingOfIntegers Ek_k => z.1.1) hab)))
      hPp hP0 hQp hQ0 hQover hmap_not_sq hαspan0 m hnlem
  have h3v_le : Ideal.span {βOk} ^ 3 ≤ Q ^ (3 * v) := by
    rw [mul_comm, pow_mul]; exact hpow_mono hv1 3
  have h3v_nle : ¬ Ideal.span {βOk} ^ 3 ≤ Q ^ (3 * v + 1) :=
    ord_cube_not_le_succ hQp hQ0 hβspan0 v hv2
  exact ⟨v, dedekind_ord_unique hmap_le_m hmap_nle_m1 h3v_le h3v_nle⟩

private lemma eq_QField1_of_kummer_gen (E : IntermediateField ℚ Qbar)
    [hEFD : FiniteDimensional ℚ E] [hEN : Normal ℚ E]
    (hfr : Module.finrank ℚ E = 3)
    (hfrEk : Module.finrank ℚ ↥(E ⊔ CycField 0) = 6)
    (x : Qbar) (hxEk : x ∈ E ⊔ CycField 0) (hxk : x ∉ CycField 0) (hx9 : x ^ 9 = 1) :
    E = QField 1 := by
  let k := CycField 0
  let Ek : IntermediateField ℚ Qbar := E ⊔ k
  let _ : FiniteDimensional ℚ k := fd_CycField 0
  let _ : FiniteDimensional ℚ Ek := fd_sup E k
  have hfrk : Module.finrank ℚ k = 2 := by rw [finrank_CycField 0]; norm_num
  have hx_C1 : x ∈ CycField 1 := by
    obtain ⟨j, _, hj⟩ := roots_of_three_pow_eq_powers 1 (by simpa using hx9)
    rw [← hj]
    exact Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self ℚ (zeta3pow 1)) j
  let M0 : IntermediateField ℚ Qbar := k ⊔ IntermediateField.adjoin ℚ ({x} : Set Qbar)
  have hM0_le_Ek : M0 ≤ Ek := sup_le le_sup_right
    (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxEk))
  have hM0_le_C1 : M0 ≤ CycField 1 := sup_le (CycField_mono (by omega))
    (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx_C1))
  have : FiniteDimensional ℚ M0 := fd_of_le hM0_le_Ek
  have hk_lt : Module.finrank ℚ k < Module.finrank ℚ M0 := by
    by_contra hle
    have hk_le : k ≤ M0 := le_sup_left
    have hfre : Module.finrank ℚ k = Module.finrank ℚ M0 :=
      le_antisymm (finrank_le_of_le hk_le) (not_lt.mp hle)
    have hsub := Submodule.eq_of_le_of_finrank_eq
      (S₁ := k.toSubmodule) (S₂ := M0.toSubmodule) hk_le hfre
    have hxM0 : x ∈ M0 := (le_sup_right : _ ≤ M0) (IntermediateField.mem_adjoin_simple_self ℚ x)
    exact hxk ((SetLike.ext_iff.mp hsub x).mpr hxM0)
  have hM0_eq : M0 = Ek := by
    have hd1 : 2 ∣ Module.finrank ℚ M0 := by
      let M' := IntermediateField.extendScalars (le_sup_left : k ≤ M0)
      have hm := Module.finrank_mul_finrank ℚ k M'
      rw [hfrk] at hm; exact ⟨_, hm.symm⟩
    have hd2 : Module.finrank ℚ M0 ∣ 6 := by
      let E' := IntermediateField.extendScalars hM0_le_Ek
      let _ : FiniteDimensional ℚ E' := ‹FiniteDimensional ℚ Ek›
      have hm := Module.finrank_mul_finrank ℚ M0 E'
      have h6 : Module.finrank ℚ E' = 6 := hfrEk
      rw [h6] at hm; exact ⟨_, hm.symm⟩
    have hfrM0 : Module.finrank ℚ M0 = 6 := by
      rw [hfrk] at hk_lt
      rcases hd1 with ⟨c, hc⟩
      have hc3 : c ∣ 3 := by
        rcases hd2 with ⟨d, hd⟩; rw [hc, mul_assoc] at hd
        exact ⟨d, by linarith⟩
      rcases Nat.prime_three.eq_one_or_self_of_dvd c hc3 with rfl | rfl <;> omega
    have hsub := Submodule.eq_of_le_of_finrank_eq
      (S₁ := M0.toSubmodule) (S₂ := Ek.toSubmodule) hM0_le_Ek (hfrM0.trans hfrEk.symm)
    ext z; exact SetLike.ext_iff.mp hsub z
  have hEk_le_C1 : Ek ≤ CycField 1 := by rw [← hM0_eq]; exact hM0_le_C1
  have hE_le_C1 : E ≤ CycField 1 := (le_sup_left : E ≤ Ek).trans hEk_le_C1
  let _ : FiniteDimensional ℚ (CycField 1) := fd_CycField 1
  let _ : Normal ℚ (CycField 1) := normal_CycField 1
  have hcE : Nat.card Gal(E/ℚ) = 3 := (card_gal_rat E).trans hfr
  have hE_le_Q1 : E ≤ QField 1 := by
    obtain ⟨r1, hr1⟩ := restrict_gal_of_le hE_le_C1
    have hr1_eq : r1 (cycConj 1) = 1 := by
      have h2 : (r1 (cycConj 1)) ^ 2 = 1 := by rw [← map_pow, cycConj_sq 1, map_one]
      have h3 : (r1 (cycConj 1)) ^ 3 = 1 := by rw [← hcE]; exact pow_natCard _
      have ho1 : orderOf (r1 (cycConj 1)) = 1 := by
        have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3)
        have hg1 : Nat.gcd 2 3 = 1 := by norm_num
        rw [hg1] at hd; exact Nat.eq_one_of_dvd_one hd
      exact orderOf_eq_one_iff.mp ho1
    intro z hz
    refine ⟨⟨z, hE_le_C1 hz⟩, fun ⟨g, hg⟩ => Subtype.ext ?_, rfl⟩
    have hfix1 : (cycConj 1 ⟨z, hE_le_C1 hz⟩ : Qbar) = z := by
      rw [← hr1 (cycConj 1) ⟨z, hz⟩, hr1_eq]; rfl
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨m, rfl⟩
    have hnp : ∀ j : ℕ, ((cycConj 1 ^ j) ⟨z, hE_le_C1 hz⟩ : Qbar) = z := fun j => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ']
        have hstep : (cycConj 1 ^ j) ⟨z, hE_le_C1 hz⟩ = ⟨z, hE_le_C1 hz⟩ := Subtype.ext ih
        change (cycConj 1 ((cycConj 1 ^ j) ⟨z, hE_le_C1 hz⟩) : Qbar) = z
        rw [hstep]; exact hfix1
    cases m with
    | ofNat j => exact hnp j
    | negSucc j =>
      change ((cycConj 1 ^ (j + 1))⁻¹ ⟨z, hE_le_C1 hz⟩ : Qbar) = z
      have hf : (cycConj 1 ^ (j + 1)) ⟨z, hE_le_C1 hz⟩ = ⟨z, hE_le_C1 hz⟩ :=
        Subtype.ext (hnp (j + 1))
      have hinv : (cycConj 1 ^ (j + 1))⁻¹ ⟨z, hE_le_C1 hz⟩ = ⟨z, hE_le_C1 hz⟩ :=
        (cycConj 1 ^ (j + 1)).injective (by
          change ((cycConj 1 ^ (j + 1)) * (cycConj 1 ^ (j + 1))⁻¹) ⟨z, hE_le_C1 hz⟩ = _
          rw [mul_inv_cancel, hf]; rfl)
      exact congrArg Subtype.val hinv
  let _ : FiniteDimensional ℚ (QField 1) := fd_QField 1
  have hfrQ1 : Module.finrank ℚ (QField 1) = 3 := by rw [finrank_QField 1]; norm_num
  have hsub := Submodule.eq_of_le_of_finrank_eq
    (S₁ := E.toSubmodule) (S₂ := (QField 1).toSubmodule) hE_le_Q1 (hfr.trans hfrQ1.symm)
  ext z; exact SetLike.ext_iff.mp hsub z

private lemma unique_deg_three_unram_three (E : IntermediateField ℚ Qbar)
    [FiniteDimensional ℚ E] [Normal ℚ E] (hfr : Module.finrank ℚ E = 3)
    (hunr : IsUnramRat E) : E = QField 1 := by
  classical
  let k := CycField 0
  let _ : FiniteDimensional ℚ k := fd_CycField 0
  let _ : Normal ℚ k := normal_CycField 0
  have hfrk : Module.finrank ℚ k = 2 := by rw [finrank_CycField 0]; norm_num
  let Ek : IntermediateField ℚ Qbar := E ⊔ k
  have : FiniteDimensional ℚ Ek := fd_sup E k
  have : Normal ℚ Ek := normal_sup_of_normal E k ‹Normal ℚ E› (normal_CycField 0)
  have hfrEk : Module.finrank ℚ Ek = 6 := by
    have hd3 : 3 ∣ Module.finrank ℚ Ek := by
      let E' := IntermediateField.extendScalars (le_sup_left : E ≤ Ek)
      have := Module.finrank_mul_finrank ℚ E E'
      rw [hfr] at this; exact ⟨_, this.symm⟩
    have hd2 : 2 ∣ Module.finrank ℚ Ek := by
      let k' := IntermediateField.extendScalars (le_sup_right : k ≤ Ek)
      have := Module.finrank_mul_finrank ℚ k k'
      rw [hfrk] at this; exact ⟨_, this.symm⟩
    have hd6 : 6 ∣ Module.finrank ℚ Ek :=
      (show Nat.Coprime 3 2 by norm_num).mul_dvd_of_dvd_of_dvd hd3 hd2
    have hle6 : Module.finrank ℚ Ek ≤ 6 := by
      let Ek_E := IntermediateField.extendScalars (le_sup_left : E ≤ Ek)
      let _ : FiniteDimensional ℚ Ek_E := ‹FiniteDimensional ℚ Ek›
      let _ : FiniteDimensional E Ek_E := FiniteDimensional.right ℚ E Ek_E
      have heqE : Ek_E = IntermediateField.adjoin E ({zeta3pow 0} : Set Qbar) := le_antisymm
        (fun z hz =>
          (show Ek ≤ (IntermediateField.adjoin E ({zeta3pow 0} : Set Qbar)).restrictScalars ℚ from
          sup_le (fun x hx => (IntermediateField.adjoin E _).algebraMap_mem ⟨x, hx⟩)
            (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
              (IntermediateField.mem_adjoin_simple_self E (zeta3pow 0))))) hz)
        (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
          ((le_sup_right : k ≤ Ek) (IntermediateField.mem_adjoin_simple_self ℚ (zeta3pow 0)))))
      have hζI : IsIntegral E (zeta3pow 0) := (zeta3pow_int 0).tower_top
      have hdeg : (minpoly E (zeta3pow 0)).natDegree ≤ 2 := by
        have hdvd : minpoly E (zeta3pow 0) ∣ (X ^ 2 + X + C 1 : E[X]) :=
          minpoly.dvd E _ (by simpa [map_add, map_pow, aeval_X] using zeta3pow_zero_quad)
        have hm' : (X ^ 2 + X + C 1 : E[X]).Monic := by
          have : (X ^ 2 + X + C 1 : E[X]) = X ^ 2 + (X + C 1) := by ring
          rw [this]; exact Polynomial.monic_X_pow_add (by compute_degree!)
        calc (minpoly E (zeta3pow 0)).natDegree ≤ (X ^ 2 + X + C 1 : E[X]).natDegree :=
              Polynomial.natDegree_le_of_dvd hdvd hm'.ne_zero
          _ = 2 := by compute_degree!
      have hfrE2 : Module.finrank E Ek_E ≤ 2 := by
        rw [heqE, IntermediateField.adjoin.finrank hζI]; exact hdeg
      have hm := Module.finrank_mul_finrank ℚ E Ek_E
      have hEk' : Module.finrank ℚ Ek_E = Module.finrank ℚ Ek := rfl
      rw [hfr, hEk'] at hm; omega
    have hpos : 0 < Module.finrank ℚ Ek := Module.finrank_pos
    rcases hd6 with ⟨c, hc⟩; omega
  obtain ⟨rE, hrE⟩ := restrict_gal_of_le (le_sup_left : E ≤ Ek)
  obtain ⟨rk, hrk⟩ := restrict_gal_of_le (le_sup_right : k ≤ Ek)
  let prodHom : Gal(Ek/ℚ) →* Gal(E/ℚ) × Gal(k/ℚ) := MonoidHom.prod rE rk
  have hprod_inj : Function.Injective prodHom := fun g₁ g₂ h => by
    have hE : rE g₁ = rE g₂ := congrArg Prod.fst h
    have hk : rk g₁ = rk g₂ := congrArg Prod.snd h
    have hle : Ek ≤ { carrier := {z | ∃ hz : z ∈ Ek, g₁ ⟨z, hz⟩ = g₂ ⟨z, hz⟩}
                      add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨Ek.add_mem ha hb, by
                        change g₁ (⟨_, ha⟩ + ⟨_, hb⟩) = g₂ (⟨_, ha⟩ + ⟨_, hb⟩)
                        rw [map_add, map_add, ea, eb]⟩
                      zero_mem' := ⟨Ek.zero_mem, by change g₁ 0 = g₂ 0; simp⟩
                      mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨Ek.mul_mem ha hb, by
                        change g₁ (⟨_, ha⟩ * ⟨_, hb⟩) = g₂ (⟨_, ha⟩ * ⟨_, hb⟩)
                        rw [map_mul, map_mul, ea, eb]⟩
                      one_mem' := ⟨Ek.one_mem, by change g₁ 1 = g₂ 1; simp⟩
                      inv_mem' := fun {a} ⟨ha, ea⟩ => ⟨Ek.inv_mem ha, by
                        let u : Ek := ⟨a, ha⟩
                        exact (map_inv₀ g₁ u).trans ((congrArg Inv.inv ea).trans (map_inv₀ g₂
                          u).symm)⟩
                      algebraMap_mem' := fun q => ⟨Ek.algebraMap_mem q,
                        (g₁.commutes q).trans (g₂.commutes q).symm⟩ } :=
      sup_le
        (fun x hx => ⟨(le_sup_left : E ≤ Ek) hx, Subtype.ext (by
          rw [← hrE g₁ ⟨x, hx⟩, ← hrE g₂ ⟨x, hx⟩, hE])⟩)
        (fun x hx => ⟨(le_sup_right : k ≤ Ek) hx, Subtype.ext (by
          rw [← hrk g₁ ⟨x, hx⟩, ← hrk g₂ ⟨x, hx⟩, hk])⟩)
    exact AlgEquiv.ext fun y => (hle y.2).2
  have hcE : Nat.card Gal(E/ℚ) = 3 := (card_gal_rat E).trans hfr
  have hck : Nat.card Gal(k/ℚ) = 2 := (card_gal_rat k).trans hfrk
  have hcEk : Nat.card Gal(Ek/ℚ) = 6 := (card_gal_rat Ek).trans hfrEk
  have hprod_bij : Function.Bijective prodHom :=
    bij_of_inj_of_natCard hprod_inj (by rw [hcEk, Nat.card_prod, hcE, hck])
  let prodEq : Gal(Ek/ℚ) ≃* Gal(E/ℚ) × Gal(k/ℚ) := MulEquiv.ofBijective prodHom hprod_bij
  have hntE : Nontrivial Gal(E/ℚ) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σE, hσE1⟩ := exists_ne (1 : Gal(E/ℚ))
  let σ : Gal(Ek/ℚ) := prodEq.symm (σE, 1)
  let τ : Gal(Ek/ℚ) := prodEq.symm (1, cycConj 0)
  have hσ1 : σ ≠ 1 := fun h => hσE1 (by
    have h1 := congrArg prodEq h
    rw [map_one, prodEq.apply_symm_apply] at h1
    exact congrArg Prod.fst h1)
  have hσ3 : σ ^ 3 = 1 := prodEq.injective (by
    simp only [σ, map_pow, map_one, MulEquiv.apply_symm_apply, Prod.pow_def, one_pow]
    have : σE ^ 3 = 1 := by rw [← hcE]; exact pow_natCard _
    simp [this])
  have hσ2 : σ ^ 2 ≠ 1 := fun h => by
    have ho := orderOf_dvd_of_pow_eq_one h
    have ho3 := orderOf_dvd_of_pow_eq_one hσ3
    have ho1 : orderOf σ = 1 :=
      Nat.eq_one_of_dvd_one ((show Nat.Coprime 2 3 by norm_num) ▸ Nat.dvd_gcd ho ho3)
    exact hσ1 (orderOf_eq_one_iff.mp ho1)
  have hστ : σ * τ = τ * σ := prodEq.injective (by
    simp only [σ, τ, map_mul, MulEquiv.apply_symm_apply, Prod.mk_mul_mk, mul_one, one_mul])
  have hσfixk : ∀ x : k, σ ⟨x.1, (le_sup_right : k ≤ Ek) x.2⟩ =
      ⟨x.1, (le_sup_right : k ≤ Ek) x.2⟩ := fun x => Subtype.ext (by
    rw [← hrk σ x]
    have : rk σ = 1 := congrArg Prod.snd (prodEq.apply_symm_apply (σE, 1))
    rw [this]; rfl)
  have hτk : ∀ x : k, τ ⟨x.1, (le_sup_right : k ≤ Ek) x.2⟩ =
      ⟨(cycConj 0 x : Qbar), (le_sup_right : k ≤ Ek) (cycConj 0 x).2⟩ := fun x => Subtype.ext (by
    rw [← hrk τ x]
    have : rk τ = cycConj 0 := congrArg Prod.snd (prodEq.apply_symm_apply (1, cycConj 0))
    rw [this])
  have hfixed_σ : ∀ z : Ek, σ z = z → z.1 ∈ k := fun z hz => by
    let Hσ := Subgroup.zpowers σ
    have hordσ : orderOf σ = 3 := orderOf_eq_prime hσ3 hσ1
    have hcHσ : Nat.card Hσ = 3 := (Nat.card_zpowers σ).trans hordσ
    let F0 := IntermediateField.fixedField Hσ
    let k0 : IntermediateField ℚ Ek :=
      { carrier := {w | w.1 ∈ k}
        add_mem' := fun ha hb => k.add_mem ha hb
        zero_mem' := k.zero_mem
        mul_mem' := fun ha hb => k.mul_mem ha hb
        one_mem' := k.one_mem
        inv_mem' := fun {_} ha => k.inv_mem ha
        algebraMap_mem' := fun q => k.algebraMap_mem q }
    have hk0le : k0 ≤ F0 := fun w hw ⟨g, hg⟩ => by
      change g w = w
      rcases Subgroup.mem_zpowers_iff.mp hg with ⟨m, rfl⟩
      have hnp : ∀ j : ℕ, (σ ^ j) w = w := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [pow_succ']; change σ ((σ ^ j) w) = w; rw [ih]; exact hσfixk ⟨w.1, hw⟩
      cases m with
      | ofNat j => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnp j
      | negSucc j =>
        rw [zpow_negSucc]
        exact (congrArg (σ ^ (j + 1)).symm (hnp (j + 1))).symm.trans ((σ ^ (j +
          1)).symm_apply_apply w)
    have hfrF0 : Module.finrank ℚ F0 = 2 := by
      have hm := Module.finrank_mul_finrank ℚ F0 Ek
      rw [IntermediateField.finrank_fixedField_eq_card, hcHσ, hfrEk] at hm; omega
    have hfrk0 : Module.finrank ℚ k0 = 2 := by
      let ek : k0 ≃ₐ[ℚ] k :=
        { toFun := fun w => ⟨w.1, w.2⟩
          invFun := fun w => ⟨⟨w.1, (le_sup_right : k ≤ Ek) w.2⟩, w.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      exact (LinearEquiv.finrank_eq ek.toLinearEquiv).trans hfrk
    have hk0eq : k0 = F0 := by
      have : k0.toSubmodule = F0.toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq (S₁ := k0.toSubmodule) (S₂ :=
          F0.toSubmodule) hk0le (hfrk0.trans hfrF0.symm)
      ext w; exact SetLike.ext_iff.mp this w
    have hzF0 : z ∈ F0 := fun ⟨g, hg⟩ => by
      change g z = z
      rcases Subgroup.mem_zpowers_iff.mp hg with ⟨m, rfl⟩
      have hnp : ∀ j : ℕ, (σ ^ j) z = z := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [pow_succ']; change σ ((σ ^ j) z) = z; rw [ih, hz]
      cases m with
      | ofNat j => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnp j
      | negSucc j =>
        rw [zpow_negSucc]
        exact (congrArg (σ ^ (j + 1)).symm (hnp (j + 1))).symm.trans ((σ ^ (j +
          1)).symm_apply_apply z)
    rw [← hk0eq] at hzF0; exact hzF0
  let ωk : k := omegaCyc0
  let ωEk : Ek := ⟨ωk.1, (le_sup_right : k ≤ Ek) ωk.2⟩
  have hωEk3 : ωEk ^ 3 = 1 := Subtype.ext (zeta3pow_prim 0).pow_eq_one
  have hωEk_q : ωEk ^ 2 + ωEk + 1 = 0 := Subtype.ext zeta3pow_zero_quad
  have hσω : σ ωEk = ωEk := hσfixk ωk
  have hτω : τ ωEk = ωEk ^ 2 := by
    have h1 := hτk ωk
    have h2 : cycConj 0 ωk = ωk ^ 2 := by
      rw [cycConj0_omega]; linear_combination -cyc0_omega_quad
    rw [h2] at h1; exact h1
  have hex_res : ∃ β : Ek, β ≠ 0 ∧ σ β = ωEk * β := by
    by_contra hall
    let fHom : Fin 3 → (Ek →* Ek) :=
      fun i => (σ ^ (i : ℕ) : Gal(Ek/ℚ)).toRingEquiv.toMulEquiv.toMonoidHom
    have hinj : Function.Injective fHom := by
      intro i j hij
      have hge : σ ^ (i : ℕ) = σ ^ (j : ℕ) := AlgEquiv.ext fun y => DFunLike.congr_fun hij y
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.reduceFinMk, pow_zero, pow_one] at hge ⊢
      · exact absurd hge.symm hσ1
      · exact absurd hge.symm hσ2
      · exact absurd hge hσ1
      · exact absurd (mul_left_cancel hge : (1 : Gal(Ek/ℚ)) = σ).symm hσ1
      · exact absurd hge hσ2
      · exact absurd (mul_left_cancel hge : σ = 1) hσ1
    have hli' : LinearIndependent Ek (fun i : Fin 3 => (fHom i : Ek → Ek)) :=
      (linearIndependent_monoidHom Ek Ek).comp fHom hinj
    have hfin : ∑ i : Fin 3, (![(1 : Ek), ωEk ^ 2, ωEk] i) • (fHom i : Ek → Ek) = 0 := by
      funext y
      rw [Fin.sum_univ_three]
      change (1 : Ek) * y + ωEk ^ 2 * σ y + ωEk * (σ ^ 2) y = 0
      rw [one_mul]
      by_contra hne
      apply hall ⟨y + ωEk ^ 2 * σ y + ωEk * (σ ^ 2) y, hne, ?_⟩
      have hσ3y : σ ((σ ^ 2) y) = y := by change (σ ^ 3) y = y; rw [hσ3]; rfl
      have hσ2y : σ (σ y) = (σ ^ 2) y := by rw [sq]; rfl
      simp only [map_add, map_mul, map_pow, hσω, hσ2y, hσ3y]
      linear_combination -(σ y) * (ωEk - 1) * hωEk_q
    exact one_ne_zero ((Fintype.linearIndependent_iff.mp hli') ![(1 : Ek), ωEk ^ 2, ωEk] hfin 0)
  obtain ⟨β₀, hβ₀0, hσβ₀⟩ := hex_res
  have hβ₀I : IsIntegral ℚ β₀ := Algebra.IsIntegral.isIntegral β₀
  obtain ⟨d, hd0, hβI⟩ := clear_denom_integral β₀ hβ₀I
  let β : Ek := (d : Ek) * β₀
  have hβ0 : β ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hd0) hβ₀0
  have hσβ : σ β = ωEk * β := by
    simp only [β, map_mul, map_intCast, hσβ₀]; ring
  let βO : NumberField.RingOfIntegers Ek := ⟨β, hβI⟩
  have hσβ3 : σ (β ^ 3) = β ^ 3 := by
    rw [map_pow, hσβ, mul_pow, hωEk3, one_mul]
  have hα_in_k : (β ^ 3 : Ek).1 ∈ k := hfixed_σ (β ^ 3) hσβ3
  let αk : k := ⟨(β ^ 3 : Ek).1, hα_in_k⟩
  have hαI : IsIntegral ℤ αk := by
    have h1 : IsIntegral ℤ ((β ^ 3 : Ek) : Qbar) :=
      (hβI.pow 3).map (IsScalarTower.toAlgHom ℤ Ek Qbar)
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ k Qbar) k.val.injective).mp h1
  let αO : NumberField.RingOfIntegers k := ⟨αk, hαI⟩
  have hαO0 : αO ≠ 0 := fun h => pow_ne_zero 3 hβ0
    (Subtype.ext (congrArg (fun z : NumberField.RingOfIntegers k => z.1.1) h))
  have hdiv3 : ∀ P : Ideal (NumberField.RingOfIntegers k),
      P.IsPrime → P ≠ ⊥ → (3 : NumberField.RingOfIntegers k) ∉ P →
        ∀ m : ℕ, Ideal.span {αO} ≤ P ^ m → ¬ Ideal.span {αO} ≤ P ^ (m + 1) → 3 ∣ m :=
    kummer_cube_ord_dvd_three E hfr hunr hfrEk βO hβ0 αO hαO0 rfl
  obtain ⟨a, b, γ, ha3, hb3, hγ0, hαfac⟩ :=
    eis_factor_cube_outside_three hαO0 (fun P hPp hP0 h3P =>
    hdiv3 P hPp hP0 h3P)
  let γEk : Ek := ⟨(γ : k).1, (le_sup_right : k ≤ Ek) (γ : k).2⟩
  have hγEk0 : γEk ≠ 0 := fun h =>
    hγ0 (Subtype.ext (show (γ : Qbar) = 0 from congrArg (fun z : Ek => (z : Qbar)) h))
  let β₁ : Ek := β / γEk
  have hβ₁0 : β₁ ≠ 0 := div_ne_zero hβ0 hγEk0
  have hσβ₁ : σ β₁ = ωEk * β₁ := by
    have hσγ : σ γEk = γEk := hσfixk (γ : k)
    change σ (β / γEk) = ωEk * (β / γEk)
    rw [map_div₀, hσβ, hσγ, mul_div_assoc]
  let πk : k := (piEis : k)
  let α₁ : k := ωk ^ b * πk ^ a
  have hβ₁3 : β₁ ^ 3 = ⟨α₁.1, (le_sup_right : k ≤ Ek) α₁.2⟩ := by
    simp only [β₁, div_pow]
    rw [div_eq_iff (pow_ne_zero 3 hγEk0)]
    apply Subtype.ext
    exact (congrArg Subtype.val hαfac).trans (by rfl)
  have hστβ₁ : σ (τ β₁) = ωEk ^ 2 * τ β₁ := by
    have : (σ * τ) β₁ = (τ * σ) β₁ := by rw [hστ]
    change σ (τ β₁) = τ (σ β₁) at this
    rw [this, hσβ₁, map_mul, hτω]
  have hc0_fix : σ (β₁ * τ β₁) = β₁ * τ β₁ := by
    rw [map_mul, hσβ₁, hστβ₁]
    calc ωEk * β₁ * (ωEk ^ 2 * τ β₁) = ωEk ^ 3 * (β₁ * τ β₁) := by ring
      _ = β₁ * τ β₁ := by rw [hωEk3, one_mul]
  have hc0_in : (β₁ * τ β₁ : Ek).1 ∈ k := hfixed_σ _ hc0_fix
  let c₀ : k := ⟨(β₁ * τ β₁ : Ek).1, hc0_in⟩
  have hc0_3 : c₀ ^ 3 = (3 : k) ^ a := by
    have hEk : (⟨c₀.1, (le_sup_right : k ≤ Ek) c₀.2⟩ : Ek) ^ 3 =
        ⟨(α₁ * cycConj 0 α₁).1, (le_sup_right : k ≤ Ek) (α₁ * cycConj 0 α₁).2⟩ := by
      have heq : (⟨c₀.1, (le_sup_right : k ≤ Ek) c₀.2⟩ : Ek) = β₁ * τ β₁ := rfl
      rw [heq, mul_pow, ← map_pow, hβ₁3, hτk α₁]; rfl
    have hck3 : c₀ ^ 3 = α₁ * cycConj 0 α₁ := Subtype.ext (by
      have h1 := congrArg Subtype.val hEk
      exact h1)
    rw [hck3]
    simp only [α₁, map_mul, map_pow]
    have hωnorm : ωk * cycConj 0 ωk = 1 := by
      rw [cycConj_zeta 0, mul_inv_cancel₀ (fun h =>
        (zeta3pow_prim 0).ne_zero (by norm_num) (congrArg Subtype.val h))]
    have hπnorm : πk * cycConj 0 πk = 3 := by
      rw [← eisNormQ_spec, ← eisNormNat_cast, piEis_norm]; norm_num
    calc ωk ^ b * πk ^ a * ((cycConj 0 ωk) ^ b * (cycConj 0 πk) ^ a)
        = (ωk * cycConj 0 ωk) ^ b * (πk * cycConj 0 πk) ^ a := by ring
      _ = (3 : k) ^ a := by rw [hωnorm, hπnorm, one_pow, one_mul]
  have ha0 : a = 0 := by
    have hnm : (eisNormQ c₀) ^ 3 = 3 ^ (2 * a) := by
      have h1 : eisNormQ (c₀ ^ 3) = (eisNormQ c₀) ^ 3 := by
        rw [pow_three, eisNormQ_mul, eisNormQ_mul, pow_three]
      have h2 : ∀ r : ℕ, eisNormQ ((3 : k) ^ r) = 3 ^ (2 * r) := fun r => by
        induction r with
        | zero =>
          simp only [pow_zero, mul_zero]
          apply (algebraMap ℚ k).injective; rw [eisNormQ_spec, map_one, map_one, one_mul]
        | succ m ih =>
          rw [pow_succ', eisNormQ_mul, ih]
          have h3n : eisNormQ (3 : k) = 9 := by
            apply (algebraMap ℚ k).injective
            rw [eisNormQ_spec, map_ofNat, map_ofNat]; norm_num
          rw [h3n, Nat.mul_succ]; ring
      rw [← h1, hc0_3, h2 a]
    exact exp_zero_of_rat_cube_eq_three_even ha3 hnm
  subst ha0
  have hb0 : b ≠ 0 := fun h => by
    subst h
    simp only [α₁, pow_zero, one_mul] at hβ₁3
    have hβ₁3' : β₁ ^ 3 = 1 := hβ₁3
    obtain ⟨j, hj3, hj⟩ := roots_of_three_pow_eq_powers 0 (congrArg Subtype.val hβ₁3')
    have hβ₁_in_k : β₁.1 ∈ k := by
      rw [← hj]
      exact Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self ℚ (zeta3pow 0)) j
    have hfix : σ β₁ = β₁ := hσfixk ⟨β₁.1, hβ₁_in_k⟩
    rw [hσβ₁] at hfix
    have hω1 : ωEk = 1 := mul_right_cancel₀ hβ₁0 (hfix.trans (one_mul β₁).symm)
    exact (zeta3pow_prim 0).ne_one (by norm_num) (congrArg Subtype.val hω1)
  have hβ₁9 : (β₁.1 : Qbar) ^ 9 = 1 := by
    have hω3 : ωk ^ 3 = 1 := Subtype.ext (zeta3pow_prim 0).pow_eq_one
    have hα1_3 : α₁ ^ 3 = 1 := by
      dsimp only [α₁]
      rw [pow_zero, mul_one, ← pow_mul, mul_comm b 3, pow_mul, hω3, one_pow]
    have hb9 : β₁ ^ 9 = 1 := by
      rw [show 9 = 3 * 3 by norm_num, pow_mul, hβ₁3]
      apply Subtype.ext
      have h1 : ((α₁ ^ 3 : k) : Qbar) = 1 := by rw [hα1_3]; rfl
      exact h1
    exact congrArg Subtype.val hb9
  have hβ₁_nk : β₁.1 ∉ k := fun hk => by
    have hfix : σ β₁ = β₁ := hσfixk ⟨β₁.1, hk⟩
    rw [hσβ₁] at hfix
    have hω1 : ωEk = 1 := mul_right_cancel₀ hβ₁0 (hfix.trans (one_mul β₁).symm)
    exact (zeta3pow_prim 0).ne_one (by norm_num) (congrArg Subtype.val hω1)
  exact eq_QField1_of_kummer_gen E hfr hfrEk β₁.1 β₁.2 hβ₁_nk hβ₁9

private lemma finite_ab_three_group_dichotomy {G : Type*} [Group G] [Finite G]
    (hcomm : ∀ a b : G, a * b = b * a) (hp : IsPGroup 3 G) :
    IsCyclic G ∨ ∃ N₁ N₂ : Subgroup G, N₁ ≠ N₂ ∧ N₁.index = 3 ∧ N₂.index = 3 := by
  classical
  let P3 : Subgroup G :=
    { carrier := {g | ∃ x : G, x ^ 3 = g}
      one_mem' := ⟨1, one_pow 3⟩
      mul_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, by
        rw [← hx, ← hy, ← (show Commute x y from hcomm x y).mul_pow 3]⟩
      inv_mem' := fun ⟨x, hx⟩ => ⟨x⁻¹, by rw [inv_pow, hx]⟩ }
  have hP3n : P3.Normal := ⟨fun g hg a => by rw [hcomm a g, mul_inv_cancel_right]; exact hg⟩
  let Q := G ⧸ P3
  have hQcomm : ∀ a b : Q, a * b = b * a := fun a b => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    exact congrArg QuotientGroup.mk (hcomm x y)
  have hQ3 : ∀ q : Q, q ^ 3 = 1 := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff (x ^ 3)).mpr ⟨x, rfl⟩
  by_cases hle : Nat.card Q ≤ 3
  · left
    have hgenQ : ∃ g : G, ∀ x : G, ∃ (k : ℕ) (y : G), x = g ^ k * y ^ 3 := by
      by_cases h1 : Nat.card Q ≤ 1
      · have : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp h1
        refine ⟨1, fun x => ⟨0, ?_⟩⟩
        have hq1 : (QuotientGroup.mk x : Q) = 1 := Subsingleton.elim _ _
        rcases (QuotientGroup.eq_one_iff x).mp hq1 with ⟨y, hy⟩
        exact ⟨y, by rw [pow_zero, one_mul, hy]⟩
      · have hnt : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨q, hq1⟩ := exists_ne (1 : Q)
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hord : orderOf (QuotientGroup.mk g : Q) = 3 :=
          orderOf_eq_prime (hQ3 _) hq1
        have htop : Subgroup.zpowers (QuotientGroup.mk g : Q) = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          have hcQ : Nat.card Q = 3 := by
            have hd := orderOf_dvd_natCard (x := (QuotientGroup.mk g : Q))
            rw [hord] at hd; exact le_antisymm hle (Nat.le_of_dvd (by omega) hd)
          rw [Nat.card_zpowers, hord, hcQ]
        refine ⟨g, fun x => ?_⟩
        have hmem : (QuotientGroup.mk x : Q) ∈ Subgroup.zpowers (QuotientGroup.mk g : Q) :=
          htop.symm ▸ Subgroup.mem_top _
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
        let kn : ℕ := (k % 3).toNat
        have hkn : (QuotientGroup.mk g : Q) ^ kn = (QuotientGroup.mk g : Q) ^ k := by
          have hkdiv : k = 3 * (k / 3) + (kn : ℤ) := by
            have hnn : ((kn : ℕ) : ℤ) = k % 3 :=
              Int.toNat_of_nonneg (Int.emod_nonneg k (by norm_num))
            rw [hnn]; exact (Int.mul_ediv_add_emod k 3).symm
          conv_rhs => rw [hkdiv]
          rw [zpow_add, zpow_mul, zpow_ofNat, hQ3, one_zpow, one_mul, zpow_natCast]
        rw [← hkn, ← QuotientGroup.mk_pow] at hk
        have hinv : (g ^ kn)⁻¹ * x ∈ P3 := QuotientGroup.eq.mp hk
        rcases hinv with ⟨y, hy⟩
        exact ⟨kn, y, by rw [hy, mul_inv_cancel_left]⟩
    obtain ⟨g, hgen⟩ := hgenQ
    have hpow_comm : ∀ (a b : G) (n : ℕ), (a * b) ^ n = a ^ n * b ^ n := fun a b n =>
      (show Commute a b from hcomm a b).mul_pow n
    have hind : ∀ t : ℕ, ∀ x : G, ∃ (k : ℕ) (y : G), x = g ^ k * y ^ (3 ^ t) := fun t => by
      induction t with
      | zero => intro x; exact ⟨0, x, by simp⟩
      | succ t ih =>
        intro x
        obtain ⟨k, y, hxy⟩ := ih x
        obtain ⟨l, z, hyz⟩ := hgen y
        refine ⟨k + l * 3 ^ t, z, ?_⟩
        rw [hxy, hyz, hpow_comm, ← pow_mul, ← pow_mul, pow_add, ← mul_assoc,
          show 3 * 3 ^ t = 3 ^ (t + 1) by ring]
    obtain ⟨t, ht⟩ := IsPGroup.iff_card.mp hp
    refine ⟨⟨g, fun x => ?_⟩⟩
    obtain ⟨k, y, hxy⟩ := hind t x
    have hy1 : y ^ (3 ^ t) = 1 := by rw [← ht]; exact pow_natCard _
    exact ⟨(k : ℤ), by change g ^ (k : ℤ) = x; rw [zpow_natCast, hxy, hy1, mul_one]⟩
  · right
    have hnt : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨q₁, hq₁⟩ := exists_ne (1 : Q)
    have hord1 : orderOf q₁ = 3 := orderOf_eq_prime (hQ3 q₁) hq₁
    have hne_top : Subgroup.zpowers q₁ ≠ ⊤ := fun htop => by
      have : Nat.card Q = 3 := by
        rw [← Subgroup.card_top (G := Q), ← htop, Nat.card_zpowers, hord1]
      omega
    obtain ⟨q₂, hq₂⟩ : ∃ q₂ : Q, q₂ ∉ Subgroup.zpowers q₁ := by
      by_contra hall
      exact hne_top (eq_top_iff.mpr fun x _ => by_contra fun hx => hall ⟨x, hx⟩)
    let cgQ : CommGroup Q :=
      { (inferInstance : Group Q) with mul_comm := hQcomm }
    let _ : AddCommGroup (Additive Q) := @Additive.addCommGroup Q cgQ
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let modQ : Module (ZMod 3) (Additive Q) :=
      { smul := fun c a => Additive.ofMul ((Additive.toMul a) ^ c.val)
        one_smul := fun a => by change Additive.ofMul ((Additive.toMul a) ^ 1) = a; simp
        mul_smul := fun c₁ c₂ a => by
          change Additive.ofMul ((Additive.toMul a) ^ (c₁ * c₂).val) =
            Additive.ofMul (((Additive.toMul a) ^ c₂.val) ^ c₁.val)
          rw [← pow_mul, mul_comm c₂.val c₁.val, ZMod.val_mul]
          have hdiv := (Nat.div_add_mod (c₁.val * c₂.val) 3).symm
          conv_rhs => rw [hdiv]
          rw [pow_add, pow_mul, hQ3, one_pow, one_mul]
        smul_zero := fun c => by
          change Additive.ofMul ((1 : Q) ^ c.val) = Additive.ofMul 1
          rw [one_pow]
        smul_add := fun c a b => by
          change Additive.ofMul ((Additive.toMul a * Additive.toMul b) ^ c.val) =
            Additive.ofMul ((Additive.toMul a) ^ c.val * (Additive.toMul b) ^ c.val)
          rw [(show Commute (Additive.toMul a) (Additive.toMul b) from hQcomm _ _).mul_pow]
        add_smul := fun c₁ c₂ a => by
          change Additive.ofMul ((Additive.toMul a) ^ (c₁ + c₂).val) =
            Additive.ofMul ((Additive.toMul a) ^ c₁.val * (Additive.toMul a) ^ c₂.val)
          rw [← pow_add, ZMod.val_add]
          have hdiv := (Nat.div_add_mod (c₁.val + c₂.val) 3).symm
          conv_rhs => rw [hdiv]
          rw [pow_add, pow_mul, hQ3, one_pow, one_mul]
        zero_smul := fun a => by
          change Additive.ofMul ((Additive.toMul a) ^ 0) = Additive.ofMul 1
          rw [pow_zero] }
    let _ : Module (ZMod 3) (Additive Q) := modQ
    let v : Fin 2 → Additive Q := ![Additive.ofMul q₁, Additive.ofMul q₂]
    have hli : LinearIndependent (ZMod 3) v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      have hmul : q₁ ^ (c 0).val * q₂ ^ (c 1).val = 1 := hc
      have hc1 : c 1 = 0 := by
        by_contra hne
        have hinv : (c 1) * (c 1)⁻¹ = 1 := ZMod.mul_inv_of_unit _ (isUnit_iff_ne_zero.mpr hne)
        have hsm := congrArg (fun a : Additive Q => (c 1)⁻¹ • a) hc
        simp only [smul_add, ← mul_smul, smul_zero] at hsm
        rw [mul_comm (c 1)⁻¹ (c 1), hinv, one_smul] at hsm
        have hq2eq : q₂ = (q₁ ^ (((c 1)⁻¹ * c 0).val))⁻¹ := eq_inv_of_mul_eq_one_right hsm
        exact hq₂ (hq2eq ▸ inv_mem (pow_mem (Subgroup.mem_zpowers q₁) _))
      have hc0 : c 0 = 0 := by
        rw [hc1, ZMod.val_zero, pow_zero, mul_one] at hmul
        have hd : 3 ∣ (c 0).val := by have := orderOf_dvd_of_pow_eq_one hmul; rwa [hord1] at this
        have hlt : (c 0).val < 3 := ZMod.val_lt (c 0)
        have hv0 : (c 0).val = 0 := by omega
        exact (ZMod.val_eq_zero (c 0)).mp hv0
      intro i; fin_cases i
      · exact hc0
      · exact hc1

    let S := Submodule.span (ZMod 3) (Set.range v)
    let bS : Module.Basis (Fin 2) (ZMod 3) S := Module.Basis.span hli
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
    let l1S : S →ₗ[ZMod 3] ZMod 3 := bS.coord 0
    let l2S : S →ₗ[ZMod 3] ZMod 3 := bS.coord 1
    let prS : Additive Q →ₗ[ZMod 3] S :=
      (LinearMap.fst (ZMod 3) S C).comp (Submodule.prodEquivOfIsCompl S C hC).symm.toLinearMap
    have hprS : ∀ s : S, prS s.1 = s := fun s => by
      have h1 : (Submodule.prodEquivOfIsCompl S C hC) (s, 0) = s.1 := by
        change s.1 + (0 : C).1 = s.1; exact add_zero s.1
      have h2 : (Submodule.prodEquivOfIsCompl S C hC).symm s.1 = (s, 0) :=
        (Submodule.prodEquivOfIsCompl S C hC).symm_apply_eq.mpr h1.symm
      change ((Submodule.prodEquivOfIsCompl S C hC).symm s.1).1 = s; rw [h2]
    let l1 : Additive Q →ₗ[ZMod 3] ZMod 3 := l1S.comp prS
    let l2 : Additive Q →ₗ[ZMod 3] ZMod 3 := l2S.comp prS
    let toHom : (Additive Q →ₗ[ZMod 3] ZMod 3) → (G →* Multiplicative (ZMod 3)) := fun l =>
      { toFun := fun g => Multiplicative.ofAdd (l (Additive.ofMul (QuotientGroup.mk g)))
        map_one' := by change Multiplicative.ofAdd (l 0) = Multiplicative.ofAdd 0; rw [map_zero]
        map_mul' := fun x y => by
          rw [QuotientGroup.mk_mul]
          change Multiplicative.ofAdd (l (Additive.ofMul (QuotientGroup.mk x) +
            Additive.ofMul (QuotientGroup.mk y))) = _
          rw [map_add, ofAdd_add] }
    have hidx : ∀ l : Additive Q →ₗ[ZMod 3] ZMod 3,
        (∃ a, l a = 1) → (toHom l).ker.index = 3 := fun l ⟨a, ha⟩ => by
      have hsurj : Function.Surjective (toHom l) := fun z => by
        let c : ZMod 3 := Multiplicative.toAdd z
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul (c • a))
        refine ⟨g, ?_⟩
        change Multiplicative.ofAdd (l (Additive.ofMul (QuotientGroup.mk g))) = z
        rw [hg]
        change Multiplicative.ofAdd (l (c • a)) = z
        rw [map_smul, ha, smul_eq_mul, mul_one]
        rfl
      rw [Subgroup.index_ker, show (toHom l).range = ⊤ from MonoidHom.range_eq_top.mpr hsurj,
        Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 3]
    have hv0S : v 0 ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hv1S : v 1 ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hb0 : (⟨v 0, hv0S⟩ : S) = bS 0 :=
      Subtype.ext (congrArg Subtype.val (Module.Basis.span_apply hli (0 : Fin 2)).symm)
    have hb1 : (⟨v 1, hv1S⟩ : S) = bS 1 :=
      Subtype.ext (congrArg Subtype.val (Module.Basis.span_apply hli (1 : Fin 2)).symm)
    have hl1_v0 : l1 (v 0) = 1 := by
      change l1S (prS (⟨v 0, hv0S⟩ : S).1) = 1
      rw [hprS, hb0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    have hl2_v0 : l2 (v 0) = 0 := by
      change l2S (prS (⟨v 0, hv0S⟩ : S).1) = 0
      rw [hprS, hb0, Module.Basis.coord_apply, Module.Basis.repr_self]
      exact Finsupp.single_eq_of_ne (fun h => by have := congrArg Fin.val h; norm_num at this)
    have hl2_v1 : l2 (v 1) = 1 := by
      change l2S (prS (⟨v 1, hv1S⟩ : S).1) = 1
      rw [hprS, hb1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    refine ⟨(toHom l1).ker, (toHom l2).ker, fun heq => ?_,
      hidx l1 ⟨v 0, hl1_v0⟩, hidx l2 ⟨v 1, hl2_v1⟩⟩
    obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective q₁
    have h2 : g₁ ∈ (toHom l2).ker := by
      rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (l2 (Additive.ofMul (QuotientGroup.mk g₁))) = 1
      rw [hg₁]; change Multiplicative.ofAdd (l2 (v 0)) = 1; rw [hl2_v0]; rfl
    have h1 : g₁ ∈ (toHom l1).ker := heq.symm ▸ h2
    rw [MonoidHom.mem_ker] at h1
    have : l1 (v 0) = 0 := by
      have : Multiplicative.ofAdd (l1 (Additive.ofMul (QuotientGroup.mk g₁))) =
          Multiplicative.ofAdd 0 := h1
      rw [hg₁] at this; exact Multiplicative.ofAdd.injective this
    exact one_ne_zero (hl1_v0.symm.trans this)

private lemma exists_nontrivial_zmod3_hom {B : Type*} [CommGroup B] [Finite B]
    (hp : IsPGroup 3 B) (hnt : Nontrivial B) :
    ∃ ψ : B →* Multiplicative (ZMod 3), ψ ≠ 1 := by
  rcases finite_ab_three_group_dichotomy (G := B) mul_comm hp with hcyc | ⟨N, _, _, hidx, _⟩
  · obtain ⟨g, hg⟩ := hcyc.exists_generator
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hp
    have hkpos : 0 < k := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0
      have : Nat.card B ≤ 1 := by omega
      exact not_subsingleton B (Finite.card_le_one_iff_subsingleton.mp this)
    have hord : orderOf g = 3 ^ k := by
      rw [← Nat.card_zpowers, htop, Subgroup.card_top, hk]
    have hex : ∀ x : B, ∃ m : ℤ, g ^ m = x := fun x => hg x
    have hdvd3_of_zpow : ∀ m : ℤ, g ^ m = 1 → (3 : ℤ) ∣ m := fun m hm => by
      have hd : ((orderOf g : ℕ) : ℤ) ∣ m := orderOf_dvd_iff_zpow_eq_one.mpr hm
      rw [hord, Nat.cast_pow] at hd
      exact dvd_trans ⟨(3 : ℤ) ^ (k - 1), by
        cases k with | zero => omega | succ r => simp [pow_succ']⟩ hd
    let ψ : B →* Multiplicative (ZMod 3) :=
      { toFun := fun x => Multiplicative.ofAdd (((Classical.choose (hex x) : ℤ) : ZMod 3))
        map_one' := by
          have hd3 := hdvd3_of_zpow _ (Classical.choose_spec (hex 1))
          change Multiplicative.ofAdd (((Classical.choose (hex 1) : ℤ) : ZMod 3)) =
            Multiplicative.ofAdd 0
          rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd3]
        map_mul' := fun x y => by
          have hx := Classical.choose_spec (hex x)
          have hy := Classical.choose_spec (hex y)
          have hxy := Classical.choose_spec (hex (x * y))
          have heq : g ^ (Classical.choose (hex (x * y)) -
              (Classical.choose (hex x) + Classical.choose (hex y))) = 1 := by
            rw [zpow_sub, zpow_add, hx, hy, hxy, mul_inv_cancel]
          have hd3 := hdvd3_of_zpow _ heq
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd3
          push_cast at h0
          change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
          rw [← ofAdd_add, sub_eq_zero.mp h0] }
    refine ⟨ψ, fun h1 => ?_⟩
    have hψg : ψ g = 1 := by rw [h1]; rfl
    have hz0 : ((Classical.choose (hex g) : ℤ) : ZMod 3) = 0 := Multiplicative.ofAdd.injective hψg
    have hspec : g ^ (Classical.choose (hex g) - 1) = 1 := by
      rw [zpow_sub, zpow_one, Classical.choose_spec (hex g), mul_inv_cancel]
    have hd : (3 : ℤ) ∣ Classical.choose (hex g) - 1 := hdvd3_of_zpow _ hspec
    have hd' : (3 : ℤ) ∣ Classical.choose (hex g) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz0
    have : (3 : ℤ) ∣ 1 := by
      rcases hd with ⟨a, ha⟩; rcases hd' with ⟨b, hb⟩; exact ⟨b - a, by linarith⟩
    omega
  · have hNn : N.Normal := inferInstance
    let Q := B ⧸ N
    have hcQ : Nat.card Q = 3 := hidx
    have hntQ : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨q, hq1⟩ := exists_ne (1 : Q)
    have hq3 : q ^ 3 = 1 := by rw [← hcQ]; exact pow_natCard _
    have hord : orderOf q = 3 := orderOf_eq_prime hq3 hq1
    have htop : Subgroup.zpowers q = ⊤ := by
      apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hord, hcQ]
    have hex : ∀ y : Q, ∃ m : ℤ, q ^ m = y := fun y =>
      Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top y)
    have hdvd3q : ∀ m : ℤ, q ^ m = 1 → (3 : ℤ) ∣ m := fun m hm => by
      have hd : ((orderOf q : ℕ) : ℤ) ∣ m := orderOf_dvd_iff_zpow_eq_one.mpr hm
      rw [hord] at hd; exact hd
    let f : Q →* Multiplicative (ZMod 3) :=
      { toFun := fun y => Multiplicative.ofAdd (((Classical.choose (hex y) : ℤ) : ZMod 3))
        map_one' := by
          change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
          rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (hdvd3q _ (Classical.choose_spec (hex
            1)))]
        map_mul' := fun x y => by
          have heq : q ^ (Classical.choose (hex (x * y)) -
              (Classical.choose (hex x) + Classical.choose (hex y))) = 1 := by
            rw [zpow_sub, zpow_add, Classical.choose_spec (hex x), Classical.choose_spec (hex y),
              Classical.choose_spec (hex (x * y)), mul_inv_cancel]
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (hdvd3q _ heq)
          push_cast at h0
          change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
          rw [← ofAdd_add, sub_eq_zero.mp h0] }
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨f.comp (QuotientGroup.mk' N), fun h1 => ?_⟩
    have hz0 : ((Classical.choose (hex (QuotientGroup.mk b)) : ℤ) : ZMod 3) = 0 :=
      Multiplicative.ofAdd.injective (show f (QuotientGroup.mk b) = 1 from by
        change (f.comp (QuotientGroup.mk' N)) b = 1; rw [h1]; rfl)
    have hd' : (3 : ℤ) ∣ _ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz0
    have hd : (3 : ℤ) ∣ Classical.choose (hex (QuotientGroup.mk b)) - 1 :=
      hdvd3q _ (by rw [zpow_sub, zpow_one, Classical.choose_spec (hex _), mul_inv_cancel])
    have : (3 : ℤ) ∣ 1 := by
      rcases hd with ⟨a, ha⟩; rcases hd' with ⟨c, hc⟩; exact ⟨c - a, by linarith⟩
    omega

private lemma cyclic_subgroup_eq_of_card_eq {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic G) {H₁ H₂ : Subgroup G} (hc : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  classical
  have _ := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hcomm : ∀ a b : G, a * b = b * a := fun a b => by
    rcases hg a with ⟨i, rfl⟩; rcases hg b with ⟨j, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  let n := Nat.card H₁
  let S : Subgroup G :=
    { carrier := {x | x ^ n = 1}
      one_mem' := one_pow n
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ n = 1
        rw [(show Commute a b from hcomm a b).mul_pow, ha, hb, one_mul]
      inv_mem' := fun {a} ha => by change a⁻¹ ^ n = 1; rw [inv_pow, ha, inv_one] }
  have h1le : H₁ ≤ S := fun x hx => by
    have : (⟨x, hx⟩ : H₁) ^ n = 1 := pow_natCard _
    exact congrArg Subtype.val this
  have h2le : H₂ ≤ S := fun x hx => by
    have : (⟨x, hx⟩ : H₂) ^ n = 1 := by change _ ^ Nat.card H₁ = 1; rw [hc]; exact pow_natCard _
    exact congrArg Subtype.val this
  have hn_dvd : n ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H₁
  rcases hn_dvd with ⟨d, hd⟩
  have hn0 : 0 < n := Nat.card_pos
  have hd0 : 0 < d := by
    have : 0 < Nat.card G := Nat.card_pos
    rcases Nat.eq_zero_or_pos d with hd0' | h
    · rw [hd0', mul_zero] at hd; omega
    · exact h
  have hord : orderOf g = n * d := by
    rw [← hd, ← Subgroup.card_top (G := G),
      ← (eq_top_iff.mpr fun x _ => hg x : Subgroup.zpowers g = ⊤), Nat.card_zpowers]
  have hcardS : Nat.card S ≤ n := by
    let φ : Fin n → G := fun i => g ^ (i.1 * d)
    have hsurj : ∀ x : S, ∃ i : Fin n, φ i = x.1 := fun ⟨x, hx⟩ => by
      rcases hg x with ⟨k, rfl⟩
      have hnd_pos : (0 : ℤ) < ((n * d : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.mul_pos hn0 hd0)
      let r : ℕ := (k % ((n * d : ℕ) : ℤ)).toNat
      have hr_lt : r < n * d :=
        (Int.toNat_lt (Int.emod_nonneg k hnd_pos.ne')).mpr (Int.emod_lt_of_pos k hnd_pos)
      have hgr : g ^ r = g ^ k := by
        have hdiv : k = ((n * d : ℕ) : ℤ) * (k / ((n * d : ℕ) : ℤ)) + (r : ℤ) := by
          have hrZ : (r : ℤ) = k % ((n * d : ℕ) : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg k hnd_pos.ne')
          rw [hrZ]; exact (Int.mul_ediv_add_emod k ((n * d : ℕ) : ℤ)).symm
        conv_rhs => rw [hdiv]
        rw [zpow_add, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one,
          one_zpow, one_mul, zpow_natCast]
      have hrn : g ^ (r * n) = 1 := by rw [pow_mul, hgr]; exact hx
      have hdvd : n * d ∣ r * n := by have := orderOf_dvd_of_pow_eq_one hrn; rwa [hord] at this
      have hdr : d ∣ r := (Nat.mul_dvd_mul_iff_left hn0).mp (by rwa [mul_comm r n] at hdvd)
      rcases hdr with ⟨j, hjr⟩
      have hj : j < n := by nlinarith
      exact ⟨⟨j, hj⟩, by dsimp only [φ]; rw [mul_comm j d, ← hjr, hgr]⟩
    let idx : S → Fin n := fun x => Classical.choose (hsurj x)
    have hinj : Function.Injective idx := fun x y hxy => Subtype.ext (by
      exact (Classical.choose_spec (hsurj x)).symm.trans
        ((congrArg φ hxy).trans (Classical.choose_spec (hsurj y))))
    calc Nat.card S ≤ Nat.card (Fin n) := Nat.card_le_card_of_injective idx hinj
      _ = n := Nat.card_fin n
  have heq1 : H₁ = S := Subgroup.eq_of_le_of_card_ge h1le hcardS
  have heq2 : H₂ = S := Subgroup.eq_of_le_of_card_ge h2le (hc ▸ hcardS)
  exact heq1.trans heq2.symm

private lemma gal_sup_embed {F₁ F₂ : IntermediateField ℚ Qbar}
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂] [Normal ℚ F₁] [Normal ℚ F₂] :
    ∃ φ : Gal(↥(F₁ ⊔ F₂) / ℚ) →* Gal(F₁/ℚ) × Gal(F₂/ℚ), Function.Injective φ := by
  obtain ⟨r1, hr1⟩ := restrict_gal_of_le (le_sup_left : F₁ ≤ F₁ ⊔ F₂)
  obtain ⟨r2, hr2⟩ := restrict_gal_of_le (le_sup_right : F₂ ≤ F₁ ⊔ F₂)
  refine ⟨MonoidHom.prod r1 r2, fun g₁ g₂ h => ?_⟩
  let M := F₁ ⊔ F₂
  have h1 : r1 g₁ = r1 g₂ := congrArg Prod.fst h
  have h2 : r2 g₁ = r2 g₂ := congrArg Prod.snd h
  have hle : M ≤
      { carrier := {z | ∃ hz : z ∈ M, g₁ ⟨z, hz⟩ = g₂ ⟨z, hz⟩}
        add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨M.add_mem ha hb, by
          change g₁ (⟨_, ha⟩ + ⟨_, hb⟩) = g₂ (⟨_, ha⟩ + ⟨_, hb⟩); rw [map_add, map_add, ea, eb]⟩
        zero_mem' := ⟨M.zero_mem, by change g₁ 0 = g₂ 0; simp⟩
        mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨M.mul_mem ha hb, by
          change g₁ (⟨_, ha⟩ * ⟨_, hb⟩) = g₂ (⟨_, ha⟩ * ⟨_, hb⟩); rw [map_mul, map_mul, ea, eb]⟩
        one_mem' := ⟨M.one_mem, by change g₁ 1 = g₂ 1; simp⟩
        inv_mem' := fun {a} ⟨ha, ea⟩ => ⟨M.inv_mem ha, by
          let u : M := ⟨a, ha⟩
          exact (map_inv₀ g₁ u).trans ((congrArg Inv.inv ea).trans (map_inv₀ g₂ u).symm)⟩
        algebraMap_mem' := fun q => ⟨M.algebraMap_mem q,
          (g₁.commutes q).trans (g₂.commutes q).symm⟩ } :=
    sup_le
      (fun x hx => ⟨(le_sup_left : F₁ ≤ M) hx, Subtype.ext (by
        rw [← hr1 g₁ ⟨x, hx⟩, ← hr1 g₂ ⟨x, hx⟩, h1])⟩)
      (fun x hx => ⟨(le_sup_right : F₂ ≤ M) hx, Subtype.ext (by
        rw [← hr2 g₁ ⟨x, hx⟩, ← hr2 g₂ ⟨x, hx⟩, h2])⟩)
  exact AlgEquiv.ext fun y => (hle y.2).2

private lemma ab_three_unram_le_ratCyc (F : IntermediateField ℚ Qbar)
    [FiniteDimensional ℚ F] [Normal ℚ F]
    (hcomm : ∀ a b : Gal(F/ℚ), a * b = b * a)
    (hpF : IsPGroup 3 Gal(F/ℚ)) (hunr : IsUnramRat F) :
    F ≤ ratCyclotomicZp 3 := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hpF
  have hfrF : Module.finrank ℚ F = 3 ^ m :=
    (card_gal_rat F).symm.trans hm
  let _ : FiniteDimensional ℚ (QField m) := fd_QField m
  let _ : Normal ℚ (QField m) := normal_QField m
  let M : IntermediateField ℚ Qbar := F ⊔ QField m
  have : FiniteDimensional ℚ M := fd_sup F (QField m)
  have : Normal ℚ M := normal_sup_of_normal F (QField m) ‹Normal ℚ F› (normal_QField m)
  have hunrM : IsUnramRat M := by
    let B : IntermediateField ℚ Qbar := ⊥
    have heq : IntermediateField.extendScalars (bot_le : B ≤ M) =
        IntermediateField.extendScalars (bot_le : B ≤ F) ⊔
          IntermediateField.extendScalars (bot_le : B ≤ QField m) := by
      apply le_antisymm
      · intro x hx
        have hle : M ≤ (IntermediateField.extendScalars (bot_le : B ≤ F) ⊔
            IntermediateField.extendScalars (bot_le : B ≤ QField m)).restrictScalars ℚ :=
          sup_le (fun z hz =>
            (le_sup_left : IntermediateField.extendScalars (bot_le : B ≤ F) ≤ _) hz)
            (fun z hz =>
              (le_sup_right : IntermediateField.extendScalars (bot_le : B ≤ QField m) ≤ _) hz)
        exact hle hx
      · exact sup_le (fun z hz => (le_sup_left : F ≤ M) hz) (fun z hz =>
          (le_sup_right : QField m ≤ M) hz)
    unfold IsUnramRat
    change IsUnramifiedOutside 3 B (IntermediateField.extendScalars (bot_le : B ≤ M))
    rw [heq]; exact unram_sup 3 B hunr (unram_QField m)
  obtain ⟨φ, hφinj⟩ := gal_sup_embed (F₁ := F) (F₂ := QField m)
  have hQcomm : ∀ a b : Gal(QField m / ℚ), a * b = b * a := by
    obtain ⟨g, hg⟩ := (cyclic_QField m).exists_generator
    intro a b; rcases hg a with ⟨i, rfl⟩; rcases hg b with ⟨j, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  have hMcomm : ∀ a b : Gal(M/ℚ), a * b = b * a := fun a b =>
    hφinj (by
      simp only [map_mul]
      exact Prod.ext (hcomm _ _) (hQcomm _ _))
  have hpM : IsPGroup 3 Gal(M/ℚ) := fun g => by
    obtain ⟨k₁, hk₁⟩ := hpF (φ g).1
    obtain ⟨k₂, hk₂⟩ := pgroup_QField m (φ g).2
    refine ⟨max k₁ k₂, hφinj ?_⟩
    rw [map_pow, map_one]
    have h1 : ((φ g).1) ^ (3 ^ max k₁ k₂) = 1 := by
      rw [show max k₁ k₂ = k₁ + (max k₁ k₂ - k₁) by omega, pow_add, pow_mul, hk₁, one_pow]
    have h2 : ((φ g).2) ^ (3 ^ max k₁ k₂) = 1 := by
      rw [show max k₁ k₂ = k₂ + (max k₁ k₂ - k₂) by omega, pow_add, pow_mul, hk₂, one_pow]
    exact Prod.ext h1 h2
  rcases finite_ab_three_group_dichotomy hMcomm hpM with hcyc | ⟨N₁, N₂, hNne, hidx1, hidx2⟩
  · let subOf : ∀ (A : IntermediateField ℚ Qbar), A ≤ M → IntermediateField ℚ M := fun A hA =>
      { carrier := {y | y.1 ∈ A}
        add_mem' := fun ha hb => A.add_mem ha hb
        zero_mem' := A.zero_mem
        mul_mem' := fun ha hb => A.mul_mem ha hb
        one_mem' := A.one_mem
        inv_mem' := fun {_} ha => A.inv_mem ha
        algebraMap_mem' := fun q => A.algebraMap_mem q }
    let F0 := subOf F le_sup_left
    let Q0 := subOf (QField m) le_sup_right
    have hfr_sub : ∀ (A : IntermediateField ℚ Qbar) [FiniteDimensional ℚ A] (hA : A ≤ M),
        Module.finrank ℚ (subOf A hA) = Module.finrank ℚ A := fun A _ hA => by
      let e : subOf A hA ≃ₐ[ℚ] A :=
        { toFun := fun y => ⟨y.1, y.2⟩
          invFun := fun y => ⟨⟨y.1, hA y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      exact LinearEquiv.finrank_eq e.toLinearEquiv
    have hcard_eq : Nat.card F0.fixingSubgroup = Nat.card Q0.fixingSubgroup := by
      have h1 := Module.finrank_mul_finrank ℚ F0 M
      have h2 := Module.finrank_mul_finrank ℚ Q0 M
      rw [hfr_sub F le_sup_left, hfrF, finrank_eq_card_fixing] at h1
      rw [hfr_sub (QField m) le_sup_right, finrank_QField m,
        finrank_eq_card_fixing] at h2
      have hpos : 0 < 3 ^ m := pow_pos (by norm_num) m
      exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
    have hfix_eq := cyclic_subgroup_eq_of_card_eq hcyc hcard_eq
    have hsub_eq : F0 = Q0 := by
      have : IsGalois ℚ M := isGalois_of_normal
      rw [← IsGalois.fixedField_fixingSubgroup F0, ← IsGalois.fixedField_fixingSubgroup Q0,
        hfix_eq]
    have hFQ : F = QField m := by
      ext x; constructor
      · intro hx
        have : (⟨x, (le_sup_left : F ≤ M) hx⟩ : M) ∈ Q0 :=
          hsub_eq ▸ (show (⟨x, (le_sup_left : F ≤ M) hx⟩ : M) ∈ F0 from hx)
        exact this
      · intro hx
        have : (⟨x, (le_sup_right : QField m ≤ M) hx⟩ : M) ∈ F0 :=
          hsub_eq.symm ▸ (show (⟨x, (le_sup_right : QField m ≤ M) hx⟩ : M) ∈ Q0 from hx)
        exact this
    rw [hFQ]; exact QField_le_ratCyc m
  · exfalso
    have mkE : ∀ N : Subgroup Gal(M/ℚ), N.index = 3 →
        (IntermediateField.fixedField N).map M.val = QField 1 := fun N hidx => by
      have hNn : N.Normal := ⟨fun g hg a => by rw [hMcomm a g, mul_inv_cancel_right]; exact hg⟩
      let E := (IntermediateField.fixedField N).map M.val
      have hEM : E ≤ M := fun _ ⟨y, _, hy⟩ => hy ▸ y.2
      have : FiniteDimensional ℚ E := fd_of_le hEM
      have : Normal ℚ E := @normal_fixedField_map M _ _ N hNn
      have hfrE : Module.finrank ℚ E = 3 := by
        have heq := (LinearEquiv.finrank_eq
          (IntermediateField.equivMap (IntermediateField.fixedField N) M.val).toLinearEquiv).symm
        refine heq.trans ?_
        have hm1 := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField N) M
        have : IsGalois ℚ M := isGalois_of_normal
        rw [IntermediateField.finrank_fixedField_eq_card, ← card_gal_rat M] at hm1
        have hm2 := Subgroup.card_mul_index N
        rw [hidx, mul_comm] at hm2
        have hcpos : 0 < Nat.card N := Nat.card_pos
        exact Nat.eq_of_mul_eq_mul_right hcpos (hm1.trans hm2.symm)
      exact unique_deg_three_unram_three E hfrE
        (unram_of_le 3 (⊥ : IntermediateField ℚ Qbar)
          (E₁ := IntermediateField.extendScalars (bot_le : ⊥ ≤ E))
          (E₂ := IntermediateField.extendScalars (bot_le : ⊥ ≤ M)) hEM hunrM)
    have he12 : (IntermediateField.fixedField N₁).map M.val =
        (IntermediateField.fixedField N₂).map M.val := (mkE N₁ hidx1).trans (mkE N₂ hidx2).symm
    have hff : IntermediateField.fixedField N₁ = IntermediateField.fixedField N₂ := by
      ext y; constructor
      · intro hy
        have : M.val y ∈ (IntermediateField.fixedField N₂).map M.val := he12 ▸ ⟨y, hy, rfl⟩
        rcases this with ⟨z, hz, hzy⟩
        exact M.val.injective hzy ▸ hz
      · intro hy
        have : M.val y ∈ (IntermediateField.fixedField N₁).map M.val := he12.symm ▸ ⟨y, hy, rfl⟩
        rcases this with ⟨z, hz, hzy⟩
        exact M.val.injective hzy ▸ hz
    apply hNne
    rw [← IntermediateField.fixingSubgroup_fixedField N₁,
      ← IntermediateField.fixingSubgroup_fixedField N₂, hff]

private def isGoodPro3Ext (E : IntermediateField cmK Qbar) : Prop :=
  IsUnramifiedOutside 3 cmK E ∧ FiniteDimensional cmK E ∧ Normal cmK E ∧
    IsPGroup 3 Gal(E/cmK)

private lemma isGoodPro3Ext_iff (E : IntermediateField cmK Qbar) :
    isGoodPro3Ext E ↔
      IsUnramifiedOutside 3 cmK E ∧ IsGalois cmK E ∧ IsPGroup 3 Gal(E/cmK) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ =>
    let _ : FiniteDimensional cmK E := h2
    let _ : Normal cmK E := h3
    ⟨h1, isGalois_of_normal, h4⟩,
   fun ⟨h1, h3, h4⟩ => ⟨h1, h1.1, h3.to_normal, h4⟩⟩

private lemma restrict_gal_cmK_of_le {E₁ E₂ : IntermediateField cmK Qbar}
    [FiniteDimensional cmK E₁] [Normal cmK E₁] (hle : E₁ ≤ E₂) :
    ∃ r : Gal(E₂/cmK) →* Gal(E₁/cmK), ∀ (g : Gal(E₂/cmK)) (y : E₁),
      ((r g y : E₁) : Qbar) = ((g ⟨y.1, hle y.2⟩ : E₂) : Qbar) := by
  let inc : E₁ →ₐ[cmK] E₂ :=
    { toRingHom :=
        { toFun := fun z => ⟨z.1, hle z.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      commutes' := fun _ => rfl }
  let _ : Algebra E₁ E₂ := inc.toRingHom.toAlgebra
  have : IsScalarTower cmK E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨AlgEquiv.restrictNormalHom E₁, fun g y =>
    congrArg Subtype.val (g.restrictNormal_commutes E₁ y)⟩

private lemma isGoodPro3Ext_sup {E₁ E₂ : IntermediateField cmK Qbar}
    (h1 : isGoodPro3Ext E₁) (h2 : isGoodPro3Ext E₂) : isGoodPro3Ext (E₁ ⊔ E₂) := by
  rcases h1 with ⟨hu1, hf1, hn1, hp1⟩
  rcases h2 with ⟨hu2, hf2, hn2, hp2⟩
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  let _ : FiniteDimensional cmK E₁ := hf1
  let _ : FiniteDimensional cmK E₂ := hf2
  let _ : Normal cmK E₁ := hn1
  let _ : Normal cmK E₂ := hn2
  refine ⟨unram_sup 3 cmK hu1 hu2, fd_sup E₁ E₂, normal_sup_of_normal E₁ E₂ hn1 hn2, ?_⟩
  obtain ⟨r1, hr1⟩ := restrict_gal_cmK_of_le (le_sup_left : E₁ ≤ E₁ ⊔ E₂)
  obtain ⟨r2, hr2⟩ := restrict_gal_cmK_of_le (le_sup_right : E₂ ≤ E₁ ⊔ E₂)
  let M := E₁ ⊔ E₂
  have hinj : Function.Injective (MonoidHom.prod r1 r2) := fun g₁ g₂ h => by
    have he1 : r1 g₁ = r1 g₂ := congrArg Prod.fst h
    have he2 : r2 g₁ = r2 g₂ := congrArg Prod.snd h
    have hle : M ≤
        { carrier := {z | ∃ hz : z ∈ M, g₁ ⟨z, hz⟩ = g₂ ⟨z, hz⟩}
          add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨M.add_mem ha hb, by
            change g₁ (⟨_, ha⟩ + ⟨_, hb⟩) = g₂ (⟨_, ha⟩ + ⟨_, hb⟩)
            rw [map_add, map_add, ea, eb]⟩
          zero_mem' := ⟨M.zero_mem, by change g₁ 0 = g₂ 0; simp⟩
          mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨M.mul_mem ha hb, by
            change g₁ (⟨_, ha⟩ * ⟨_, hb⟩) = g₂ (⟨_, ha⟩ * ⟨_, hb⟩)
            rw [map_mul, map_mul, ea, eb]⟩
          one_mem' := ⟨M.one_mem, by change g₁ 1 = g₂ 1; simp⟩
          inv_mem' := fun {a} ⟨ha, ea⟩ => ⟨M.inv_mem ha, by
            let u : M := ⟨a, ha⟩
            exact (map_inv₀ g₁ u).trans ((congrArg Inv.inv ea).trans (map_inv₀ g₂ u).symm)⟩
          algebraMap_mem' := fun q => ⟨M.algebraMap_mem q,
            (g₁.commutes q).trans (g₂.commutes q).symm⟩ } :=
      sup_le
        (fun x hx => ⟨(le_sup_left : E₁ ≤ M) hx, Subtype.ext (by
          rw [← hr1 g₁ ⟨x, hx⟩, ← hr1 g₂ ⟨x, hx⟩, he1])⟩)
        (fun x hx => ⟨(le_sup_right : E₂ ≤ M) hx, Subtype.ext (by
          rw [← hr2 g₁ ⟨x, hx⟩, ← hr2 g₂ ⟨x, hx⟩, he2])⟩)
    exact AlgEquiv.ext fun y => (hle y.2).2
  intro g
  obtain ⟨k₁, hk₁⟩ := hp1 (r1 g)
  obtain ⟨k₂, hk₂⟩ := hp2 (r2 g)
  refine ⟨max k₁ k₂, hinj ?_⟩
  simp only [map_pow, map_one, MonoidHom.prod_apply, Prod.pow_def]
  have h1 : (r1 g) ^ (3 ^ max k₁ k₂) = 1 := by
    rw [show max k₁ k₂ = k₁ + (max k₁ k₂ - k₁) by omega, pow_add, pow_mul, hk₁, one_pow]
  have h2 : (r2 g) ^ (3 ^ max k₁ k₂) = 1 := by
    rw [show max k₁ k₂ = k₂ + (max k₁ k₂ - k₂) by omega, pow_add, pow_mul, hk₂, one_pow]
  exact Prod.ext h1 h2

private lemma isGoodPro3Ext_bot : isGoodPro3Ext (⊥ : IntermediateField cmK Qbar) := by
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  refine ⟨unram_bot 3 cmK, inferInstance, inferInstance, fun g => ⟨0, ?_⟩⟩
  rw [pow_zero, pow_one]
  ext ⟨y, hy⟩
  rcases IntermediateField.mem_bot.mp hy with ⟨c, hc⟩
  have h1 : (⟨y, hy⟩ : (⊥ : IntermediateField cmK Qbar)) = algebraMap cmK _ c :=
    Subtype.ext hc.symm
  rw [h1, g.commutes]; rfl

private lemma qbar_aut_map_goodPro3 (f : Qbar →ₐ[ℚ] Qbar) {E : IntermediateField cmK Qbar}
    (hE : isGoodPro3Ext E) :
    ∃ Ef : IntermediateField cmK Qbar, (Ef : Set Qbar) = f '' (E : Set Qbar) ∧
      isGoodPro3Ext Ef := by
  rcases hE with ⟨huE, hfE, hnE, hpE⟩
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  let _ : FiniteDimensional cmK E := hfE
  let _ : Normal cmK E := hnE
  have hfK : ∀ x ∈ cmK, f x ∈ cmK := fun x hx => by
    have hft : (f theta) ^ 2 = -2 := by rw [← map_pow, theta_sq, map_neg, map_ofNat]
    have hpm : f theta = theta ∨ f theta = -theta :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (hft.trans theta_sq.symm)
    have hle : cmK ≤ cmK.comap f := by
      rw [cmK, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      change f theta ∈ cmK
      rcases hpm with h | h
      · rw [h]; exact IntermediateField.mem_adjoin_simple_self ℚ theta
      · rw [h]; exact cmK.neg_mem (IntermediateField.mem_adjoin_simple_self ℚ theta)
    exact hle hx
  let gK : cmK →ₐ[ℚ] cmK :=
    { toRingHom :=
        { toFun := fun x => ⟨f x.1, hfK x.1 x.2⟩
          map_one' := Subtype.ext f.map_one
          map_mul' := fun a b => Subtype.ext (f.map_mul a b)
          map_zero' := Subtype.ext f.map_zero
          map_add' := fun a b => Subtype.ext (f.map_add a b) }
      commutes' := fun q => Subtype.ext (f.commutes q) }
  have hgK_bij : Function.Bijective gK :=
    ⟨gK.injective, LinearMap.injective_iff_surjective.mp
      (show Function.Injective gK.toLinearMap from gK.injective)⟩
  let eK : cmK ≃+* cmK := RingEquiv.ofBijective gK.toRingHom hgK_bij
  let Ef : IntermediateField cmK Qbar :=
    { carrier := f '' (E : Set Qbar)
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, E.add_mem ha hb, f.map_add a b⟩
      zero_mem' := ⟨0, E.zero_mem, f.map_zero⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, E.mul_mem ha hb, f.map_mul a b⟩
      one_mem' := ⟨1, E.one_mem, f.map_one⟩
      inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, E.inv_mem ha, map_inv₀ f a⟩
      algebraMap_mem' := fun x => by
        obtain ⟨y, hy⟩ := hgK_bij.2 x
        exact ⟨y.1, E.algebraMap_mem y, congrArg Subtype.val hy⟩ }
  let eE : E ≃+* Ef :=
    { toFun := fun a => ⟨f a.1, ⟨a.1, a.2, rfl⟩⟩
      invFun := fun b => ⟨Classical.choose b.2, (Classical.choose_spec b.2).1⟩
      left_inv := fun a =>
        Subtype.ext (f.injective (Classical.choose_spec (⟨a.1, a.2, rfl⟩ : f a.1 ∈ f '' E)).2)
      right_inv := fun b => Subtype.ext (Classical.choose_spec b.2).2
      map_mul' := fun a b => Subtype.ext (f.map_mul a b)
      map_add' := fun a b => Subtype.ext (f.map_add a b) }
  have hcomp : ∀ (c : cmK) (a : E), eE (algebraMap cmK E c * a) =
    algebraMap cmK Ef (eK c) * eE a :=
    fun c a => Subtype.ext (f.map_mul c.1 a.1)
  have hcomm_alg : ∀ c : cmK, eE (algebraMap cmK E c) = algebraMap cmK Ef (eK c) :=
    fun c => Subtype.ext rfl
  have : FiniteDimensional ℚ E := Module.Finite.trans cmK E
  have hfdQ : FiniteDimensional ℚ Ef := by
    let eQ : E ≃ₐ[ℚ] Ef := { eE with commutes' := fun q => Subtype.ext (f.commutes q) }
    exact Module.Finite.equiv eQ.toLinearEquiv
  have hfdEf : FiniteDimensional cmK Ef := by
    let _ := hfdQ; exact FiniteDimensional.right ℚ cmK Ef
  let _ := hfdEf
  have hunrEf : IsUnramifiedOutside 3 cmK Ef := by
    have : FiniteDimensional ℚ (E.restrictScalars ℚ) := ‹FiniteDimensional ℚ E›
    have : FiniteDimensional ℚ (Ef.restrictScalars ℚ) := hfdQ
    exact unram_of_ringEquiv 3 cmK eK eE hcomm_alg huE
  have hnormEf : Normal cmK Ef := by
    refine Normal.mk fun y => ?_
    let x : E := eE.symm y
    have hsp : Polynomial.Splits ((minpoly cmK x).map (algebraMap cmK E)) := hnE.splits x
    let Qp : cmK[X] := (minpoly cmK x).map eK.toRingHom
    have hQm : Qp.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map eK.toRingHom
    have hQy : aeval y Qp = 0 := by
      rw [aeval_def, ← Polynomial.eval_map, Polynomial.map_map]
      have hc : (algebraMap cmK Ef).comp eK.toRingHom = eE.toRingHom.comp (algebraMap cmK E) :=
        RingHom.ext fun c => (hcomm_alg c).symm
      have hyx : y = eE x := (eE.apply_symm_apply y).symm
      rw [hc, ← Polynomial.map_map, hyx, Polynomial.eval_map]
      change eval₂ eE.toRingHom (eE.toRingHom x) _ = 0
      rw [Polynomial.eval₂_at_apply, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
    have hdvd : minpoly cmK y ∣ Qp := minpoly.dvd cmK y hQy
    have hQsp : Polynomial.Splits (Qp.map (algebraMap cmK Ef)) := by
      rw [Polynomial.map_map]
      have hc : (algebraMap cmK Ef).comp eK.toRingHom = eE.toRingHom.comp (algebraMap cmK E) :=
        RingHom.ext fun c => (hcomm_alg c).symm
      rw [hc, ← Polynomial.map_map]
      exact hsp.map eE.toRingHom
    exact Polynomial.Splits.of_dvd hQsp (Polynomial.map_ne_zero hQm.ne_zero)
      (Polynomial.map_dvd (algebraMap cmK Ef) hdvd)
  have hpEf : IsPGroup 3 Gal(Ef/cmK) := by
    let conjHom : Gal(Ef/cmK) →* Gal(E/cmK) :=
      { toFun := fun σ =>
          { eE.trans (σ.toRingEquiv.trans eE.symm) with
            commutes' := fun c => by
              change eE.symm (σ (eE (algebraMap cmK E c))) = algebraMap cmK E c
              rw [hcomm_alg, σ.commutes, ← hcomm_alg, eE.symm_apply_apply] }
        map_one' := AlgEquiv.ext fun a => eE.symm_apply_apply a
        map_mul' := fun σ₁ σ₂ => AlgEquiv.ext fun a => by
          change eE.symm (σ₁ (σ₂ (eE a))) = eE.symm (σ₁ (eE (eE.symm (σ₂ (eE a)))))
          rw [eE.apply_symm_apply] }
    have hinj : Function.Injective conjHom := fun σ₁ σ₂ h => AlgEquiv.ext fun b => by
      have := AlgEquiv.congr_fun h (eE.symm b)
      change eE.symm (σ₁ (eE (eE.symm b))) = eE.symm (σ₂ (eE (eE.symm b))) at this
      rw [eE.apply_symm_apply] at this
      exact eE.symm.injective this
    intro σ
    obtain ⟨k, hk⟩ := hpE (conjHom σ)
    exact ⟨k, hinj (by rw [map_pow, hk, map_one])⟩
  exact ⟨Ef, rfl, hunrEf, hfdEf, hnormEf, hpEf⟩

private lemma mem_KProP_iff (x : Qbar) :
    x ∈ maxProPUnramifiedOutside 3 cmK ↔
      ∃ E : IntermediateField cmK Qbar, isGoodPro3Ext E ∧ x ∈ E := by
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  constructor
  · intro hx
    let U : IntermediateField cmK Qbar :=
      { carrier := {z | ∃ E : IntermediateField cmK Qbar, isGoodPro3Ext E ∧ z ∈ E}
        add_mem' := fun ⟨E₁, h1, hx1⟩ ⟨E₂, h2, hx2⟩ =>
          ⟨E₁ ⊔ E₂, isGoodPro3Ext_sup h1 h2,
            (E₁ ⊔ E₂).add_mem ((le_sup_left : E₁ ≤ E₁ ⊔ E₂) hx1)
              ((le_sup_right : E₂ ≤ E₁ ⊔ E₂) hx2)⟩
        zero_mem' := ⟨⊥, isGoodPro3Ext_bot, (⊥ : IntermediateField cmK Qbar).zero_mem⟩
        mul_mem' := fun ⟨E₁, h1, hx1⟩ ⟨E₂, h2, hx2⟩ =>
          ⟨E₁ ⊔ E₂, isGoodPro3Ext_sup h1 h2,
            (E₁ ⊔ E₂).mul_mem ((le_sup_left : E₁ ≤ E₁ ⊔ E₂) hx1)
              ((le_sup_right : E₂ ≤ E₁ ⊔ E₂) hx2)⟩
        one_mem' := ⟨⊥, isGoodPro3Ext_bot, (⊥ : IntermediateField cmK Qbar).one_mem⟩
        inv_mem' := fun {_} ⟨E, hE, hx⟩ => ⟨E, hE, E.inv_mem hx⟩
        algebraMap_mem' := fun c =>
          ⟨⊥, isGoodPro3Ext_bot, (⊥ : IntermediateField cmK Qbar).algebraMap_mem c⟩ }
    have hle : sSup {E : IntermediateField cmK Qbar |
        IsUnramifiedOutside 3 cmK E ∧ IsGalois cmK E ∧ IsPGroup 3 Gal(E/cmK)} ≤ U :=
      sSup_le fun E hE z hz => ⟨E, (isGoodPro3Ext_iff E).mpr hE, hz⟩
    exact hle hx
  · rintro ⟨E, hE, hx⟩
    exact (le_sSup ((isGoodPro3Ext_iff E).mp hE) :
      E ≤ sSup {F : IntermediateField cmK Qbar |
        IsUnramifiedOutside 3 cmK F ∧ IsGalois cmK F ∧ IsPGroup 3 Gal(F/cmK)}) hx

private lemma normal_KProP : Normal ℚ (maxProPUnramifiedOutside 3 cmK) :=
  normal_of_qbar_stable _ fun f z hz => by
    rcases (mem_KProP_iff z).mp hz with ⟨E, hE, hzE⟩
    obtain ⟨Ef, hEf_set, hEf⟩ := qbar_aut_map_goodPro3 f hE
    refine (mem_KProP_iff (f z)).mpr ⟨Ef, hEf, ?_⟩
    change f z ∈ (Ef : Set Qbar)
    rw [hEf_set]; exact ⟨z, hzE, rfl⟩

private noncomputable def KLayer (n : ℕ) : IntermediateField ℚ Qbar :=
  cmK ⊔ QField n

private lemma KLayer_mono {m n : ℕ} (hmn : m ≤ n) : KLayer m ≤ KLayer n :=
  sup_le_sup_left (QField_mono hmn) cmK

private lemma normal_cmK : Normal ℚ cmK :=
  normal_of_qbar_stable cmK fun f z hz => by
    have hft : (f theta) ^ 2 = -2 := by rw [← map_pow, theta_sq, map_neg, map_ofNat]
    have hle : cmK ≤ cmK.comap f := by
      rw [cmK, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      change f theta ∈ cmK
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hft.trans theta_sq.symm) with h | h
      · rw [h]; exact IntermediateField.mem_adjoin_simple_self ℚ theta
      · rw [h]; exact cmK.neg_mem (IntermediateField.mem_adjoin_simple_self ℚ theta)
    exact hle hz

private lemma fd_KLayer (n : ℕ) : FiniteDimensional ℚ (KLayer n) := by
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  let _ : FiniteDimensional ℚ (QField n) := fd_QField n
  exact fd_sup cmK (QField n)

private lemma normal_KLayer (n : ℕ) : Normal ℚ (KLayer n) := by
  let _ : Normal ℚ cmK := normal_cmK
  let _ : Normal ℚ (QField n) := normal_QField n
  exact normal_sup_of_normal cmK (QField n) normal_cmK (normal_QField n)

private lemma finrank_KLayer (n : ℕ) : Module.finrank ℚ (KLayer n) = 2 * 3 ^ n := by
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  let _ : FiniteDimensional ℚ (QField n) := fd_QField n
  let _ : FiniteDimensional ℚ (KLayer n) := fd_KLayer n
  have hd2 : 2 ∣ Module.finrank ℚ (KLayer n) := by
    let E' := IntermediateField.extendScalars (le_sup_left : cmK ≤ KLayer n)
    have hm := Module.finrank_mul_finrank ℚ cmK E'
    rw [finrank_cmK] at hm; exact ⟨_, hm.symm⟩
  have hd3 : 3 ^ n ∣ Module.finrank ℚ (KLayer n) := by
    let E' := IntermediateField.extendScalars (le_sup_right : QField n ≤ KLayer n)
    have hm := Module.finrank_mul_finrank ℚ (QField n) E'
    rw [finrank_QField n] at hm; exact ⟨_, hm.symm⟩
  have hcop : Nat.Coprime 2 (3 ^ n) :=
    ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by omega)).pow_right n
  have hmul_dvd : 2 * 3 ^ n ∣ Module.finrank ℚ (KLayer n) := hcop.mul_dvd_of_dvd_of_dvd hd2 hd3
  have hle : Module.finrank ℚ (KLayer n) ≤ 2 * 3 ^ n := by
    let Kn_Q := IntermediateField.extendScalars (le_sup_right : QField n ≤ KLayer n)
    let _ : FiniteDimensional ℚ Kn_Q := fd_KLayer n
    let _ : FiniteDimensional (QField n) Kn_Q := FiniteDimensional.right ℚ (QField n) Kn_Q
    have heqQ : Kn_Q = IntermediateField.adjoin (QField n) ({theta} : Set Qbar) := le_antisymm
      (fun z hz => (show KLayer n ≤
        (IntermediateField.adjoin (QField n) ({theta} : Set Qbar)).restrictScalars ℚ from
        sup_le (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
            (IntermediateField.mem_adjoin_simple_self (QField n) theta)))
          (fun x hx => (IntermediateField.adjoin (QField n) _).algebraMap_mem ⟨x, hx⟩)) hz)
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        ((le_sup_left : cmK ≤ KLayer n) (IntermediateField.mem_adjoin_simple_self ℚ theta))))
    have hθev : aeval theta (X ^ 2 + C 2 : (QField n)[X]) = 0 := by
      rw [aeval_def, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_ofNat, theta_sq]; norm_num
    have hθI : IsIntegral (QField n) theta :=
      ⟨X ^ 2 + C 2, Polynomial.monic_X_pow_add_C 2 (by norm_num), hθev⟩
    have hdeg : (minpoly (QField n) theta).natDegree ≤ 2 := by
      have hdvd := minpoly.dvd (QField n) theta hθev
      calc (minpoly (QField n) theta).natDegree ≤ (X ^ 2 + C 2 : (QField n)[X]).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd (Polynomial.monic_X_pow_add_C 2 (by
              norm_num)).ne_zero
        _ = 2 := by compute_degree!
    have hfr2 : Module.finrank (QField n) Kn_Q ≤ 2 := by
      rw [heqQ, IntermediateField.adjoin.finrank hθI]; exact hdeg
    have hm := Module.finrank_mul_finrank ℚ (QField n) Kn_Q
    have hK' : Module.finrank ℚ Kn_Q = Module.finrank ℚ (KLayer n) := rfl
    rw [finrank_QField n, hK'] at hm
    calc Module.finrank ℚ (KLayer n) = 3 ^ n * Module.finrank (QField n) Kn_Q := hm.symm
      _ ≤ 3 ^ n * 2 := Nat.mul_le_mul_left _ hfr2
      _ = 2 * 3 ^ n := by ring
  exact Nat.le_antisymm hle (Nat.le_of_dvd Module.finrank_pos hmul_dvd)

private lemma isGoodPro3Ext_KLayer (n : ℕ) :
    isGoodPro3Ext (IntermediateField.extendScalars (le_sup_left : cmK ≤ KLayer n)) := by
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  let _ : FiniteDimensional ℚ (QField n) := fd_QField n
  let _ : Normal ℚ (QField n) := normal_QField n
  let _ : FiniteDimensional ℚ (KLayer n) := fd_KLayer n
  let _ : Normal ℚ (KLayer n) := normal_KLayer n
  let Kn := IntermediateField.extendScalars (le_sup_left : cmK ≤ KLayer n)
  let _ : FiniteDimensional ℚ Kn := fd_KLayer n
  let _ : Normal ℚ Kn := normal_KLayer n
  have hfd : FiniteDimensional cmK Kn := FiniteDimensional.right ℚ cmK Kn
  have hnorm : Normal cmK Kn := Normal.tower_top_of_normal ℚ cmK Kn
  have hunr : IsUnramifiedOutside 3 cmK Kn := by
    refine ⟨hfd, fun Q hQp hQ0 h3Q => ?_⟩
    let Kn_Q := IntermediateField.extendScalars (le_sup_right : QField n ≤ KLayer n)
    let _ : FiniteDimensional ℚ Kn_Q := fd_KLayer n
    let _ : Normal ℚ Kn_Q := normal_KLayer n
    let _ : FiniteDimensional (QField n) Kn_Q := FiniteDimensional.right ℚ (QField n) Kn_Q
    let Q2 : Ideal (NumberField.RingOfIntegers Kn_Q) :=
      { carrier := {x | (⟨⟨x.1.1, x.1.2⟩, x.2⟩ : NumberField.RingOfIntegers Kn) ∈ Q}
        add_mem' := fun ha hb => Q.add_mem ha hb
        zero_mem' := Q.zero_mem
        smul_mem' := fun a _ hx => Q.mul_mem_left ⟨⟨a.1.1, a.1.2⟩, a.2⟩ hx }
    have : NumberField cmK := {}
    have : NumberField (QField n) := {}
    have : NumberField Kn := {}
    have : NumberField Kn_Q := {}
    have hQ2p : Q2.IsPrime := ⟨fun ht => hQp.ne_top
        ((Ideal.eq_top_iff_one Q).mpr ((Ideal.eq_top_iff_one Q2).mp ht)),
      fun hxy => hQp.mem_or_mem hxy⟩
    have hQ20 : Q2 ≠ ⊥ := fun hb => hQ0 ((Submodule.eq_bot_iff Q).mpr fun x hx =>
      Subtype.ext (Subtype.ext (congrArg (fun z : NumberField.RingOfIntegers Kn_Q => z.1.1)
        ((Submodule.eq_bot_iff Q2).mp hb ⟨⟨x.1.1, x.1.2⟩, x.2⟩ hx))))
    let P_Qn : Ideal (NumberField.RingOfIntegers (QField n)) := Q2.under _
    have hPQnp : P_Qn.IsPrime := Ideal.comap_isPrime _ Q2
    have hPQn0 : P_Qn ≠ ⊥ := under_ne_bot Q2 hQ2p hQ20
    have heQn1 : P_Qn.ramificationIdx (NumberField.RingOfIntegers ℚ) = 1 := by
      rw [← ramif_over_bot_eq_rat (QField n) P_Qn hPQnp hPQn0]
      exact (unram_QField n).2 P_Qn hPQnp hPQn0 (fun h3 => h3Q h3)
    let _ := hfd
    have ht1 := ramif_tower_fields ℚ cmK Kn Q hQp hQ0
    have ht2 := ramif_tower_fields ℚ (QField n) Kn_Q Q2 hQ2p hQ20
    rw [heQn1, one_mul] at ht2
    have : Normal (QField n) Kn_Q := Normal.tower_top_of_normal ℚ (QField n) Kn_Q
    have : IsGalois (QField n) Kn_Q := isGalois_of_normal
    have hfr2 : Module.finrank (QField n) Kn_Q = 2 := by
      have hm := Module.finrank_mul_finrank ℚ (QField n) Kn_Q
      have hK : Module.finrank ℚ Kn_Q = 2 * 3 ^ n := finrank_KLayer n
      rw [finrank_QField n, hK] at hm
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 <
        3) n) (hm.trans (mul_comm 2 (3 ^ n)))
    have hd2 : Q2.ramificationIdx
        (NumberField.RingOfIntegers (QField n)) ∣ 2 :=
      hfr2 ▸ ramif_dvd_finrank_gal (QField n) Kn_Q Q2 hQ2p hQ20
    let _ := hfd; let _ := hnorm
    have : IsGalois cmK Kn := isGalois_of_normal
    have hfr3n : Module.finrank cmK Kn = 3 ^ n := by
      have hm := Module.finrank_mul_finrank ℚ cmK Kn
      have hK : Module.finrank ℚ Kn = 2 * 3 ^ n := finrank_KLayer n
      rw [finrank_cmK, hK] at hm; omega
    have hd3n : Q.ramificationIdx (NumberField.RingOfIntegers cmK) ∣ 3 ^ n :=
      hfr3n ▸ ramif_dvd_finrank_gal cmK Kn Q hQp hQ0
    have hsame : Q.ramificationIdx (NumberField.RingOfIntegers ℚ) =
        Q2.ramificationIdx
          (NumberField.RingOfIntegers ℚ) := rfl
    have hd2' : Q.ramificationIdx (NumberField.RingOfIntegers cmK) ∣ 2 :=
      dvd_trans ⟨_, (ht2.symm.trans (hsame.symm.trans ht1)).trans (mul_comm _ _)⟩ hd2
    have hcop : Nat.Coprime 2 (3 ^ n) :=
      ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by omega)).pow_right n
    exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd2' hd3n)
  have hp : IsPGroup 3 Gal(Kn/cmK) := by
    let _ := hfd; let _ := hnorm
    refine IsPGroup.iff_card.mpr ⟨n, ?_⟩
    have : IsGalois cmK Kn := isGalois_of_normal; rw [IsGalois.card_aut_eq_finrank]
    have hm := Module.finrank_mul_finrank ℚ cmK Kn
    have : Module.finrank ℚ Kn = 2 * 3 ^ n := finrank_KLayer n
    rw [finrank_cmK, this] at hm; omega
  exact ⟨hunr, hfd, hnorm, hp⟩

private lemma Kinf_eq_iSup_KLayer : cyclotomicZp 3 cmK = ⨆ n : ℕ, KLayer n := by
  apply le_antisymm
  · refine sup_le (le_trans (le_sup_left : cmK ≤ KLayer 0) (le_iSup KLayer 0)) ?_
    rw [ratCyc_eq_iSup_QField]
    exact iSup_le fun n => le_trans (le_sup_right : QField n ≤ KLayer n) (le_iSup KLayer n)
  · exact iSup_le fun n => sup_le le_sup_left ((QField_le_ratCyc n).trans le_sup_right)

private lemma Kinf_le_KProP : cyclotomicZp 3 cmK ≤ maxProPUnramifiedOutside 3 cmK := by
  rw [Kinf_eq_iSup_KLayer]
  exact iSup_le fun n x hx =>
    (mem_KProP_iff x).mpr
      ⟨IntermediateField.extendScalars (le_sup_left : cmK ≤ KLayer n), isGoodPro3Ext_KLayer n, hx⟩

private lemma theta_not_mem_ratCyc : theta ∉ ratCyclotomicZp 3 := by
  intro hmem
  have hle : cmK ≤ ⨆ n : ℕ, QField n := by
    rw [← ratCyc_eq_iSup_QField, cmK, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact hmem
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  obtain ⟨n, hn⟩ := directed_union_mem_of_fd QField
    (fun i j => ⟨max i j, QField_mono (le_max_left i j), QField_mono (le_max_right i j)⟩) hle
  let _ : FiniteDimensional ℚ (QField n) := fd_QField n
  let E' := IntermediateField.extendScalars hn
  have hm := Module.finrank_mul_finrank ℚ cmK E'
  have : Module.finrank ℚ E' = 3 ^ n := finrank_QField n
  rw [finrank_cmK, this] at hm
  have hd2 : 2 ∣ 3 ^ n := ⟨_, hm.symm⟩
  exact absurd (Nat.prime_two.dvd_of_dvd_pow hd2) (by omega)

private lemma exists_qbar_aut_over_field (L : IntermediateField ℚ Qbar)
    (σ : L →ₐ[ℚ] Qbar) : ∃ f : Qbar →ₐ[ℚ] Qbar, ∀ y : L, f y.1 = σ y := by
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have halg : Algebra.IsAlgebraic L Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) L
  let algσ : Algebra L Qbar := σ.toRingHom.toAlgebra
  have htf : @Module.IsTorsionFree L Qbar _ _ algσ.toModule :=
    @Module.IsTorsionFree.mk L Qbar _ _ algσ.toModule fun a ha x y hxy => by
      have ha0 : a ≠ 0 := ha.ne_zero
      have hxy' : σ a * x = σ a * y := hxy
      have h0 : σ a * (x - y) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hxy'
      have hσa : σ a ≠ 0 := fun h => ha0 (σ.injective (h.trans σ.map_zero.symm))
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hσa)
  let e : @AlgHom L Qbar Qbar _ _ _ L.instAlgebraSubtypeMem algσ :=
    @IsAlgClosed.lift Qbar _ _ L _ _ Qbar _ _ L.instAlgebraSubtypeMem algσ inferInstance htf halg
  have he : ∀ y : L,
      (@AlgHom.toRingHom L Qbar Qbar _ _ _ L.instAlgebraSubtypeMem algσ e) y.1 = σ y :=
    fun y => @AlgHom.commutes L Qbar Qbar _ _ _ L.instAlgebraSubtypeMem algσ e y
  exact ⟨{ toRingHom := @AlgHom.toRingHom L Qbar Qbar _ _ _ L.instAlgebraSubtypeMem algσ e
           commutes' := fun q => (he (algebraMap ℚ L q)).trans (σ.commutes q) }, he⟩

private lemma exists_cmLift_KProP :
    ∃ (fc : Qbar →ₐ[ℚ] Qbar) (c : Gal(maxProPUnramifiedOutside 3 cmK / ℚ)),
      (∀ z : maxProPUnramifiedOutside 3 cmK, (c z : Qbar) = fc z.1) ∧
      fc theta = -theta ∧
      IsCMLift 3 cmK cmKplus (maxProPUnramifiedOutside 3 cmK) c := by
  let Qinf := ratCyclotomicZp 3
  let E : IntermediateField Qinf Qbar := IntermediateField.adjoin Qinf ({theta} : Set Qbar)
  have hP_irr : Irreducible (X ^ 2 + C 2 : Qinf[X]) := by
    have hPm : (X ^ 2 + C 2 : Qinf[X]).Monic := Polynomial.monic_X_pow_add_C 2 (by norm_num)
    have hd : (X ^ 2 + C 2 : Qinf[X]).natDegree = 2 := by compute_degree!
    refine ⟨fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
      fun a b hab => ?_⟩
    have ha0 : a ≠ 0 := fun h => by simp [h] at hab; exact hPm.ne_zero hab
    have hb0 : b ≠ 0 := fun h => by simp [h] at hab; exact hPm.ne_zero hab
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd]
    by_cases h0 : a.natDegree = 0 ∨ b.natDegree = 0
    · rcases h0 with h | h
      · left
        rcases Polynomial.natDegree_eq_zero.mp h with ⟨u, rfl⟩
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hu => ha0 (by simp [hu]))
      · right
        rcases Polynomial.natDegree_eq_zero.mp h with ⟨u, rfl⟩
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hu => hb0 (by simp [hu]))
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have hlc : a.coeff 1 ≠ 0 := by rw [← ha1]; exact mt Polynomial.leadingCoeff_eq_zero.mp ha0
      have haeq : a = C (a.coeff 1) * X + C (a.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le
      let r : Qinf := -a.coeff 0 / a.coeff 1
      have hr0 : (X ^ 2 + C 2 : Qinf[X]).eval r = 0 := by
        rw [hab, eval_mul]
        have haev : a.eval r = 0 := by
          have := congrArg (eval r) haeq
          rw [eval_add, eval_mul, eval_X, eval_C, eval_C] at this
          rw [this]; dsimp only [r]; field_simp; ring
        rw [haev, zero_mul]
      rw [eval_add, eval_pow, eval_X, eval_C] at hr0
      have hr0' : (r.1 : Qbar) ^ 2 + 2 = 0 := congrArg Subtype.val hr0
      have hrsq : (r.1 : Qbar) ^ 2 = theta ^ 2 := by
        rw [theta_sq]; exact eq_neg_of_add_eq_zero_left hr0'
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrsq with h | h
      · exact theta_not_mem_ratCyc (h ▸ r.2)
      · have h' : theta = -r.1 := by linear_combination h
        exact theta_not_mem_ratCyc (h' ▸ Qinf.neg_mem r.2)
  have hPm : (X ^ 2 + C 2 : Qinf[X]).Monic := Polynomial.monic_X_pow_add_C 2 (by norm_num)
  have hθ0 : aeval theta (X ^ 2 + C 2 : Qinf[X]) = 0 := by
    rw [aeval_def, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_ofNat, theta_sq]; norm_num
  have hnθ0 : aeval (-theta) (X ^ 2 + C 2 : Qinf[X]) = 0 := by
    simp only [map_add, map_pow, aeval_X, map_ofNat, neg_sq, theta_sq]; norm_num
  have hθI : IsIntegral Qinf theta := ⟨X ^ 2 + C 2, hPm, hθ0⟩
  have hnθI : IsIntegral Qinf (-theta) := ⟨X ^ 2 + C 2, hPm, hnθ0⟩
  have hm1 : minpoly Qinf theta = X ^ 2 + C 2 :=
    (minpoly.eq_of_irreducible_of_monic hP_irr hθ0 hPm).symm
  have hm2 : minpoly Qinf (-theta) = X ^ 2 + C 2 :=
    (minpoly.eq_of_irreducible_of_monic hP_irr hnθ0 hPm).symm
  let pb1 := IntermediateField.adjoin.powerBasis hθI
  let pb2 := IntermediateField.adjoin.powerBasis hnθI
  have hmp_eq : minpoly Qinf pb1.gen = minpoly Qinf pb2.gen := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen]
    have e1 := minpoly.algHom_eq E.val E.val.injective (IntermediateField.AdjoinSimple.gen Qinf
      theta)
    have e2 := minpoly.algHom_eq
      (IntermediateField.adjoin Qinf ({-theta} : Set Qbar)).val
      (IntermediateField.adjoin Qinf ({-theta} : Set Qbar)).val.injective
      (IntermediateField.AdjoinSimple.gen Qinf (-theta))
    exact e1.symm.trans ((hm1.trans hm2.symm).trans e2)
  let σE : E →ₐ[Qinf] Qbar :=
    (IntermediateField.adjoin Qinf ({-theta} : Set Qbar)).val.comp (pb1.equivOfMinpoly pb2
      hmp_eq).toAlgHom
  let σQ : (E.restrictScalars ℚ) →ₐ[ℚ] Qbar :=
    { toRingHom := σE.toRingHom
      commutes' := fun q => σE.commutes (algebraMap ℚ Qinf q) }
  obtain ⟨fc, hfc⟩ := exists_qbar_aut_over_field (E.restrictScalars ℚ) σQ
  have hfc_theta : fc theta = -theta := by
    have h1 := hfc ⟨theta, IntermediateField.mem_adjoin_simple_self Qinf theta⟩
    have h2 := congrArg Subtype.val (pb1.equivOfMinpoly_gen pb2 hmp_eq)
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen] at h2
    exact h1.trans h2
  have hfc_Qinf : ∀ z ∈ Qinf, fc z = z := fun z hz => by
    have h1 := hfc (algebraMap Qinf E ⟨z, hz⟩)
    exact h1.trans (σE.commutes ⟨z, hz⟩)
  let M := maxProPUnramifiedOutside 3 cmK
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have hfc_M : ∀ z ∈ M, fc z ∈ M := fun z hz => by
    rcases (mem_KProP_iff z).mp hz with ⟨F, hF, hzF⟩
    obtain ⟨Ff, hFf_set, hFf⟩ := qbar_aut_map_goodPro3 fc hF
    exact (mem_KProP_iff (fc z)).mpr ⟨Ff, hFf, show fc z ∈ (Ff : Set Qbar) by
      rw [hFf_set]; exact ⟨z, hzF, rfl⟩⟩
  let cHom : M →ₐ[ℚ] M :=
    { toRingHom :=
        { toFun := fun z => ⟨fc z.1, hfc_M z.1 z.2⟩
          map_one' := Subtype.ext fc.map_one
          map_mul' := fun a b => Subtype.ext (fc.map_mul a b)
          map_zero' := Subtype.ext fc.map_zero
          map_add' := fun a b => Subtype.ext (fc.map_add a b) }
      commutes' := fun q => Subtype.ext (fc.commutes q) }
  have : Algebra.IsAlgebraic ℚ M := Algebra.IsAlgebraic.of_injective M.val M.val.injective
  let c : Gal(M/ℚ) := AlgEquiv.ofBijective cHom
    ⟨cHom.injective, Algebra.IsAlgebraic.algHom_bijective cHom |>.2⟩
  have hc_val : ∀ z : M, (c z : Qbar) = fc z.1 := fun _ => rfl
  refine ⟨fc, c, hc_val, hfc_theta, ?_, ?_, ?_⟩
  · intro x hx
    have hxQ : x.1 ∈ Qinf := by
      have : cyclotomicZp 3 cmKplus = Qinf := by
        change (⊥ : IntermediateField ℚ Qbar) ⊔ Qinf = Qinf; exact bot_sup_eq Qinf
      rwa [this] at hx
    exact Subtype.ext (hfc_Qinf x.1 hxQ)
  · have hθM : theta ∈ M :=
      Kinf_le_KProP ((le_sup_left : cmK ≤ cyclotomicZp 3 cmK)
        (IntermediateField.mem_adjoin_simple_self ℚ theta))
    refine ⟨⟨theta, hθM⟩, IntermediateField.mem_adjoin_simple_self ℚ theta, fun heq => ?_⟩
    have : -theta = theta := hfc_theta.symm.trans (congrArg Subtype.val heq)
    have h0 : theta = 0 := by linear_combination -this / 2
    have := theta_sq; rw [h0] at this; norm_num at this
  ·
    have hKinf_stab : ∀ z ∈ cyclotomicZp 3 cmK, fc z ∈ cyclotomicZp 3 cmK := fun z hz => by
      have hle : cyclotomicZp 3 cmK ≤ (cyclotomicZp 3 cmK).comap fc := sup_le
        (by
          rw [cmK, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          change fc theta ∈ cyclotomicZp 3 cmK
          rw [hfc_theta]
          exact (cyclotomicZp 3 cmK).neg_mem
            ((le_sup_left : cmK ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ theta)))
        (fun w hw => by
          change fc w ∈ cyclotomicZp 3 cmK
          rw [hfc_Qinf w hw]; exact (le_sup_right : Qinf ≤ _) hw)
      exact hle hz
    have hfc2_Kinf : ∀ z ∈ cyclotomicZp 3 cmK, fc (fc z) = z := fun z hz => by
      have hle : cyclotomicZp 3 cmK ≤
          { carrier := {w | fc (fc w) = w}
            add_mem' := fun ha hb => by change fc (fc (_ + _)) = _; rw [map_add, map_add, ha, hb]
            zero_mem' := by change fc (fc 0) = 0; simp
            mul_mem' := fun ha hb => by change fc (fc (_ * _)) = _; rw [map_mul, map_mul, ha, hb]
            one_mem' := by change fc (fc 1) = 1; simp
            inv_mem' := fun {_} ha => by change fc (fc _⁻¹) = _; rw [map_inv₀, map_inv₀, ha]
            algebraMap_mem' := fun q => by change fc (fc _) = _; rw [fc.commutes, fc.commutes] } :=
        sup_le
          (by
            rw [cmK, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
            change fc (fc theta) = theta
            rw [hfc_theta, map_neg, hfc_theta, neg_neg])
          (fun w hw => by
            change fc (fc w) = w; rw [hfc_Qinf w hw, hfc_Qinf w hw])
      exact hle hz
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · intro hg y hy
      have hcy : (c⁻¹ y).1 ∈ cyclotomicZp 3 cmK := by
        have h1 : (c y).1 ∈ cyclotomicZp 3 cmK := hKinf_stab y.1 hy
        have h2 : c (c y) = y := Subtype.ext (hfc2_Kinf y.1 hy)
        have h3 : c⁻¹ y = c y := by
          apply c.injective; change (c * c⁻¹) y = c (c y); rw [mul_inv_cancel, h2]; rfl
        rw [h3]; exact h1
      change c (g (c⁻¹ y)) = y
      rw [hg (c⁻¹ y) hcy]; change (c * c⁻¹) y = y; rw [mul_inv_cancel]; rfl
    · intro hg y hy
      have hcy : (c y).1 ∈ cyclotomicZp 3 cmK := hKinf_stab y.1 hy
      have h1 : (c * g * c⁻¹) (c y) = c y := hg (c y) hcy
      change c (g ((c⁻¹ * c) y)) = c y at h1
      rw [inv_mul_cancel] at h1
      exact c.injective h1

private lemma fixed_point_p_group_zmod3_hom {P B : Type*} [Group P] [Finite P]
    [CommGroup B] [Finite B] (hpP : IsPGroup 3 P) (hpB : IsPGroup 3 B) (hntB : Nontrivial B)
    (act : P →* MulAut B) :
    ∃ ψ : B →* Multiplicative (ZMod 3), ψ ≠ 1 ∧ ∀ p : P, ∀ b : B, ψ (act p b) = ψ b := by
  classical
  let V := B →* Multiplicative (ZMod 3)
  have _ := Fintype.ofFinite B
  have _ : Finite V := Finite.of_injective (fun ψ : V => (ψ : B → Multiplicative (ZMod 3)))
    fun _ _ h => DFunLike.ext' h
  have _ := Fintype.ofFinite V
  have hV3 : ∀ ψ : V, ψ ^ 3 = 1 := fun ψ => DFunLike.ext _ _ fun b => by
    change (ψ b) ^ 3 = 1
    have h1 : (ψ b) ^ Fintype.card (Multiplicative (ZMod 3)) = 1 := pow_card_eq_one
    have hc : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
      rw [Fintype.card_multiplicative, ZMod.card 3]
    rwa [hc] at h1
  have hpV : IsPGroup 3 V := fun ψ => ⟨1, by simpa using hV3 ψ⟩
  obtain ⟨ψ₀, hψ₀⟩ := exists_nontrivial_zmod3_hom hpB hntB
  have hntV : Nontrivial V := ⟨⟨ψ₀, 1, hψ₀⟩⟩
  obtain ⟨kV, hkV⟩ := IsPGroup.iff_card.mp hpV
  have hkVpos : 0 < kV := by
    rcases Nat.eq_zero_or_pos kV with rfl | h
    · exfalso; exact not_subsingleton V (Finite.card_le_one_iff_subsingleton.mp (by omega))
    · exact h
  let mact : MulAction P V :=
    { smul := fun p ψ => ψ.comp (act p⁻¹).toMonoidHom
      one_smul := fun ψ => DFunLike.ext _ _ fun b => by
        change ψ (act (1 : P)⁻¹ b) = ψ b; rw [inv_one, map_one]; rfl
      mul_smul := fun p₁ p₂ ψ => DFunLike.ext _ _ fun b => by
        change ψ (act (p₁ * p₂)⁻¹ b) = ψ (act p₂⁻¹ (act p₁⁻¹ b))
        rw [mul_inv_rev, map_mul]; rfl }
  let _ := mact
  have hmod := IsPGroup.card_modEq_card_fixedPoints hpP V
  have h3dvdV : 3 ∣ Nat.card V := by
    rw [hkV]; exact ⟨3 ^ (kV - 1), by cases kV with | zero => omega | succ r => simp [pow_succ']⟩
  have h3dvdF : 3 ∣ Nat.card (MulAction.fixedPoints P V) :=
    (Nat.ModEq.dvd_iff hmod (dvd_refl 3)).mp h3dvdV
  have h1fix : (1 : V) ∈ MulAction.fixedPoints P V := fun p => DFunLike.ext _ _ fun _ => rfl
  have hposF : 0 < Nat.card (MulAction.fixedPoints P V) :=
    @Nat.card_pos _ ⟨⟨1, h1fix⟩⟩ _
  have hgt1 : 1 < Nat.card (MulAction.fixedPoints P V) := by
    rcases h3dvdF with ⟨c, hc⟩; omega
  have hntF : Nontrivial (MulAction.fixedPoints P V) :=
    Finite.one_lt_card_iff_nontrivial.mp hgt1
  obtain ⟨⟨ψ, hψfix⟩, hne⟩ := exists_ne (⟨1, h1fix⟩ : MulAction.fixedPoints P V)
  refine ⟨ψ, fun h1 => hne (Subtype.ext h1), fun p b => ?_⟩
  have := DFunLike.congr_fun (hψfix p⁻¹) b
  change ψ (act (p⁻¹)⁻¹ b) = ψ b at this
  rwa [inv_inv] at this

private lemma extend_relGal_from_disjoint_layer
    (En : IntermediateField ℚ Qbar) [hEnFD : FiniteDimensional ℚ En] [hEnN : Normal ℚ En]
    (n : ℕ) (hKn_le : KLayer n ≤ En) (hEn_le : En ≤ maxProPUnramifiedOutside 3 cmK)
    (hdisj : En ⊓ cyclotomicZp 3 cmK = KLayer n)
    (u : Gal(En/ℚ)) (hu : ∀ y : KLayer n, u ⟨y.1, hKn_le y.2⟩ = ⟨y.1, hKn_le y.2⟩) :
    ∃ g : relGal (cyclotomicZp 3 cmK) (maxProPUnramifiedOutside 3 cmK),
      ∀ y : En, (g.1 ⟨y.1, hEn_le y.2⟩ : Qbar) = (u y : Qbar) := by
  let _ : FiniteDimensional ℚ (KLayer n) := fd_KLayer n
  let _ : Normal ℚ (KLayer n) := normal_KLayer n
  have hstep : ∀ m : ℕ, n ≤ m →
      ∃! um : Gal(↥(En ⊔ KLayer m) / ℚ),
        (∀ y : En, (um ⟨y.1, (le_sup_left : En ≤ _) y.2⟩ : Qbar) = (u y : Qbar)) ∧
        (∀ z : KLayer m, (um ⟨z.1, (le_sup_right : KLayer m ≤ _) z.2⟩ : Qbar) = z.1) := by
    intro m hnm
    let _ : FiniteDimensional ℚ (KLayer m) := fd_KLayer m
    let _ : Normal ℚ (KLayer m) := normal_KLayer m
    let Mm : IntermediateField ℚ Qbar := En ⊔ KLayer m
    have : FiniteDimensional ℚ Mm := fd_sup En (KLayer m)
    let _ : FiniteDimensional ℚ En := hEnFD; let _ : Normal ℚ En := hEnN
    have : Normal ℚ Mm := normal_sup_of_normal En (KLayer m) hEnN (normal_KLayer m)
    have huniq : ∀ g₁ g₂ : Gal(Mm/ℚ),
        (∀ y : En, (g₁ ⟨y.1, (le_sup_left : En ≤ Mm) y.2⟩ : Qbar) =
          (g₂ ⟨y.1, (le_sup_left : En ≤ Mm) y.2⟩ : Qbar)) →
        (∀ z : KLayer m, (g₁ ⟨z.1, (le_sup_right : KLayer m ≤ Mm) z.2⟩ : Qbar) =
          (g₂ ⟨z.1, (le_sup_right : KLayer m ≤ Mm) z.2⟩ : Qbar)) → g₁ = g₂ := by
      intro g₁ g₂ h1 h2
      have hle : Mm ≤
          { carrier := {w | ∃ hw : w ∈ Mm, g₁ ⟨w, hw⟩ = g₂ ⟨w, hw⟩}
            add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨Mm.add_mem ha hb, by
              change g₁ (⟨_, ha⟩ + ⟨_, hb⟩) = g₂ (⟨_, ha⟩ + ⟨_, hb⟩)
              rw [map_add, map_add, ea, eb]⟩
            zero_mem' := ⟨Mm.zero_mem, by change g₁ 0 = g₂ 0; simp⟩
            mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨Mm.mul_mem ha hb, by
              change g₁ (⟨_, ha⟩ * ⟨_, hb⟩) = g₂ (⟨_, ha⟩ * ⟨_, hb⟩)
              rw [map_mul, map_mul, ea, eb]⟩
            one_mem' := ⟨Mm.one_mem, by change g₁ 1 = g₂ 1; simp⟩
            inv_mem' := fun {a} ⟨ha, ea⟩ => ⟨Mm.inv_mem ha, by
              let v : Mm := ⟨a, ha⟩
              exact (map_inv₀ g₁ v).trans ((congrArg Inv.inv ea).trans (map_inv₀ g₂ v).symm)⟩
            algebraMap_mem' := fun q => ⟨Mm.algebraMap_mem q,
              (g₁.commutes q).trans (g₂.commutes q).symm⟩ } :=
        sup_le (fun y hy => ⟨(le_sup_left : En ≤ Mm) hy, Subtype.ext (h1 ⟨y, hy⟩)⟩)
          (fun z hz => ⟨(le_sup_right : KLayer m ≤ Mm) hz, Subtype.ext (h2 ⟨z, hz⟩)⟩)
      exact AlgEquiv.ext fun w => (hle w.2).2
    let _ : FiniteDimensional ℚ En := hEnFD; let _ : Normal ℚ En := hEnN
    obtain ⟨rE, hrE⟩ := restrict_gal_of_le (le_sup_left : En ≤ Mm)
    obtain ⟨rKm, hrKm⟩ := restrict_gal_of_le (le_sup_right : KLayer m ≤ Mm)
    let subOf : ∀ (A : IntermediateField ℚ Qbar), A ≤ Mm → IntermediateField ℚ Mm := fun A hA =>
      { carrier := {w | w.1 ∈ A}
        add_mem' := fun ha hb => A.add_mem ha hb
        zero_mem' := A.zero_mem
        mul_mem' := fun ha hb => A.mul_mem ha hb
        one_mem' := A.one_mem
        inv_mem' := fun {_} ha => A.inv_mem ha
        algebraMap_mem' := fun q => A.algebraMap_mem q }
    let HE := (subOf En le_sup_left).fixingSubgroup
    let HKm := (subOf (KLayer m) le_sup_right).fixingSubgroup
    let HKn := (subOf (KLayer n) (hKn_le.trans le_sup_left)).fixingSubgroup
    have hinf_triv : HE ⊓ HKm = ⊥ := eq_bot_iff.mpr fun g ⟨hgE, hgKm⟩ =>
      huniq g 1 (fun y => congrArg Subtype.val (hgE ⟨⟨y.1, (le_sup_left : En ≤ _) y.2⟩, y.2⟩))
        (fun z => congrArg Subtype.val (hgKm ⟨⟨z.1, (le_sup_right : KLayer m ≤ Mm) z.2⟩, z.2⟩))
    have hsup_eq : HE ⊔ HKm = HKn := by
      have hff : IntermediateField.fixedField (HE ⊔ HKm) =
          subOf (KLayer n) (hKn_le.trans le_sup_left) := by
        ext w; constructor
        · intro hw
          have hwE : w.1 ∈ En := by
            have : IsGalois ℚ Mm := isGalois_of_normal
            have hw1 : w ∈ IntermediateField.fixedField HE :=
              fun ⟨g, hg⟩ => hw ⟨g, Subgroup.mem_sup_left hg⟩
            rwa [IsGalois.fixedField_fixingSubgroup] at hw1
          have hwKm : w.1 ∈ KLayer m := by
            have : IsGalois ℚ Mm := isGalois_of_normal
            have hw2 : w ∈ IntermediateField.fixedField HKm :=
              fun ⟨g, hg⟩ => hw ⟨g, Subgroup.mem_sup_right hg⟩
            rwa [IsGalois.fixedField_fixingSubgroup] at hw2
          have hwKinf : w.1 ∈ cyclotomicZp 3 cmK := by
            rw [Kinf_eq_iSup_KLayer]; exact (le_iSup KLayer m) hwKm
          have : w.1 ∈ En ⊓ cyclotomicZp 3 cmK := ⟨hwE, hwKinf⟩
          rwa [hdisj] at this
        · intro hw ⟨g, hg⟩
          change g w = w
          have hsub : HE ⊔ HKm ≤ HKn := sup_le
            (fun a ha ⟨v, hv⟩ => ha ⟨v, hKn_le hv⟩)
            (fun a ha ⟨v, hv⟩ => ha ⟨v, KLayer_mono hnm hv⟩)
          exact hsub hg ⟨w, hw⟩
      rw [← IntermediateField.fixingSubgroup_fixedField (HE ⊔ HKm), hff]
    have hHEn : HE.Normal := by
      have : HE = rE.ker := by
        ext g; rw [MonoidHom.mem_ker]; constructor
        · intro hg; refine AlgEquiv.ext fun y => Subtype.ext ?_
          rw [hrE]; exact congrArg Subtype.val (hg ⟨⟨y.1, (le_sup_left : En ≤ _) y.2⟩, y.2⟩)
        · intro hg ⟨w, hw⟩; apply Subtype.ext
          change (g ⟨w.1, w.2⟩ : Qbar) = w.1
          have h1 := congrArg Subtype.val (AlgEquiv.congr_fun hg ⟨w.1, hw⟩)
          rw [hrE] at h1; exact h1
      rw [this]; infer_instance
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Gal(Mm/ℚ), rE g₀ = u := by
      let inc : En →ₐ[ℚ] Mm :=
        { toRingHom :=
            { toFun := fun y => ⟨y.1, (le_sup_left : En ≤ _) y.2⟩
              map_one' := rfl, map_mul' := fun _ _ => rfl
              map_zero' := rfl, map_add' := fun _ _ => rfl }
          commutes' := fun _ => rfl }
      let _ : Algebra En Mm := inc.toRingHom.toAlgebra
      have : IsScalarTower ℚ En Mm := IsScalarTower.of_algebraMap_eq fun _ => rfl
      obtain ⟨g₀, hg₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := En) Mm u
      refine ⟨g₀, AlgEquiv.ext fun y => Subtype.ext ?_⟩
      rw [hrE]
      have := congrArg Subtype.val (g₀.restrictNormal_commutes En y)
      rw [show g₀.restrictNormal En = u from hg₀] at this
      exact this.symm
    have hg₀Kn : g₀ ∈ HKn := fun ⟨w, hw⟩ => Subtype.ext (by
      change (g₀ ⟨w.1, (le_sup_left : En ≤ Mm) (hKn_le hw)⟩ : Qbar) = w.1
      rw [← hrE g₀ ⟨w.1, hKn_le hw⟩, hg₀]; exact congrArg Subtype.val (hu ⟨w.1, hw⟩))
    have hg₀_sup : g₀ ∈ HE ⊔ HKm := hsup_eq.symm ▸ hg₀Kn
    rcases mem_mul_of_mem_sup_normal hHEn hg₀_sup with ⟨gE, hgE, gKm, hgKm, hmul⟩
    refine ⟨gKm, ⟨fun y => ?_, fun z => ?_⟩, fun g' ⟨h1, h2⟩ => ?_⟩
    · have : rE gKm = u := by
        have hE1 : rE gE = 1 := by
          refine AlgEquiv.ext fun v => Subtype.ext ?_; rw [hrE]
          exact congrArg Subtype.val (hgE ⟨⟨v.1, (le_sup_left : En ≤ Mm) v.2⟩, v.2⟩)
        rw [← hg₀, ← hmul, map_mul, hE1, one_mul]
      rw [← hrE gKm y, this]
    · exact congrArg Subtype.val (hgKm ⟨⟨z.1, (le_sup_right : KLayer m ≤ Mm) z.2⟩, z.2⟩)
    · exact huniq g' gKm
        (fun y => (h1 y).trans (by
          have hE1 : rE gE = 1 := by
            refine AlgEquiv.ext fun v => Subtype.ext ?_; rw [hrE]
            exact congrArg Subtype.val (hgE ⟨⟨v.1, (le_sup_left : En ≤ Mm) v.2⟩, v.2⟩)
          have hru : rE gKm = u := by rw [← hg₀, ← hmul, map_mul, hE1, one_mul]
          rw [← hrE gKm y, hru]))
        (fun z => (h2 z).trans
          (congrArg Subtype.val (hgKm ⟨⟨z.1, (le_sup_right : KLayer m ≤ Mm) z.2⟩, z.2⟩)).symm)
  let um : ∀ m : ℕ, Gal(↥(En ⊔ KLayer (n + m)) / ℚ) :=
    fun m => Classical.choose (hstep (n + m) (Nat.le_add_right n m))
  have hum_spec : ∀ m : ℕ,
      (∀ y : En, (um m ⟨y.1, (le_sup_left : En ≤ _) y.2⟩ : Qbar) = (u y : Qbar)) ∧
      (∀ z : KLayer (n + m), (um m ⟨z.1, (le_sup_right : KLayer (n + m) ≤ _) z.2⟩ : Qbar) = z.1) :=
    fun m => (Classical.choose_spec (hstep (n + m) (Nat.le_add_right n m))).1
  have hum_compat : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : Qbar)
      (hx1 : x ∈ En ⊔ KLayer (n + m₁)),
      (um m₂ ⟨x, (sup_le_sup_left (KLayer_mono (by omega)) En) hx1⟩ : Qbar) =
        (um m₁ ⟨x, hx1⟩ : Qbar) := by
    intro m₁ m₂ h x hx1
    let _ : FiniteDimensional ℚ (KLayer (n + m₁)) := fd_KLayer _
    let _ : Normal ℚ (KLayer (n + m₁)) := normal_KLayer _
    let _ : FiniteDimensional ℚ En := hEnFD; let _ : Normal ℚ En := hEnN
    have : Normal ℚ ↥(En ⊔ KLayer (n + m₁)) :=
      normal_sup_of_normal En (KLayer (n + m₁)) hEnN (normal_KLayer _)
    have : FiniteDimensional ℚ ↥(En ⊔ KLayer (n + m₁)) := fd_sup En (KLayer (n + m₁))
    have hle12 : En ⊔ KLayer (n + m₁) ≤ En ⊔ KLayer (n + m₂) :=
      sup_le_sup_left (KLayer_mono (by omega)) En
    let _ : FiniteDimensional ℚ En := hEnFD; let _ : Normal ℚ En := hEnN
    obtain ⟨r12, hr12⟩ := restrict_gal_of_le hle12
    have heq : r12 (um m₂) = um m₁ :=
      (Classical.choose_spec (hstep (n + m₁) (Nat.le_add_right n m₁))).2 (r12 (um m₂))
        ⟨fun y => (hr12 (um m₂) ⟨y.1, (le_sup_left : En ≤ _) y.2⟩).trans ((hum_spec m₂).1 y),
         fun z => (hr12 (um m₂) ⟨z.1, (le_sup_right : KLayer (n + m₁) ≤
           En ⊔ KLayer (n + m₁)) z.2⟩).trans
           ((hum_spec m₂).2 ⟨z.1, KLayer_mono (show n + m₁ ≤ n + m₂ by omega) z.2⟩)⟩
    rw [← hr12 (um m₂) ⟨x, hx1⟩, heq]
  let U : IntermediateField ℚ Qbar := En ⊔ cyclotomicZp 3 cmK
  have hmemU : ∀ x ∈ U, ∃ m : ℕ, x ∈ En ⊔ KLayer (n + m) := fun x hx => by
    let U' : IntermediateField ℚ Qbar :=
      { carrier := {w | ∃ m : ℕ, w ∈ En ⊔ KLayer (n + m)}
        add_mem' := fun ⟨m₁, h1⟩ ⟨m₂, h2⟩ => ⟨max m₁ m₂, (En ⊔ KLayer _).add_mem
          (sup_le_sup_left (KLayer_mono (by omega)) En h1)
          (sup_le_sup_left (KLayer_mono (by omega)) En h2)⟩
        zero_mem' := ⟨0, (En ⊔ KLayer _).zero_mem⟩
        mul_mem' := fun ⟨m₁, h1⟩ ⟨m₂, h2⟩ => ⟨max m₁ m₂, (En ⊔ KLayer _).mul_mem
          (sup_le_sup_left (KLayer_mono (by omega)) En h1)
          (sup_le_sup_left (KLayer_mono (by omega)) En h2)⟩
        one_mem' := ⟨0, (En ⊔ KLayer _).one_mem⟩
        inv_mem' := fun {_} ⟨m, hm⟩ => ⟨m, (En ⊔ KLayer _).inv_mem hm⟩
        algebraMap_mem' := fun q => ⟨0, (En ⊔ KLayer _).algebraMap_mem q⟩ }
    have hle : U ≤ U' := sup_le
      (fun w hw => ⟨0, (le_sup_left : En ≤ _) hw⟩)
      (by
        rw [Kinf_eq_iSup_KLayer]
        exact iSup_le fun k w hw => ⟨k, (le_sup_right : KLayer (n + k) ≤ _)
          (KLayer_mono (Nat.le_add_left k n) hw)⟩)
    exact hle hx
  let fn : U → Qbar := fun x =>
    let m := Classical.choose (hmemU x.1 x.2)
    (um m ⟨x.1, Classical.choose_spec (hmemU x.1 x.2)⟩ : Qbar)
  have hfn_eq : ∀ (x : U) (m : ℕ) (hx : x.1 ∈ En ⊔ KLayer (n + m)),
      fn x = (um m ⟨x.1, hx⟩ : Qbar) := fun x m hx => by
    let m₀ := Classical.choose (hmemU x.1 x.2)
    have hx₀ := Classical.choose_spec (hmemU x.1 x.2)
    change (um m₀ ⟨x.1, hx₀⟩ : Qbar) = (um m ⟨x.1, hx⟩ : Qbar)
    exact (hum_compat (le_max_left m₀ m) x.1 hx₀).symm.trans
      (hum_compat (le_max_right m₀ m) x.1 hx)
  let σU : U →ₐ[ℚ] Qbar :=
    { toRingHom :=
        { toFun := fn
          map_one' :=
            (hfn_eq 1 0 (En ⊔ KLayer _).one_mem).trans (congrArg Subtype.val (map_one (um 0)))
          map_mul' := fun a b => by
            obtain ⟨m₁, h1⟩ := hmemU a.1 a.2
            obtain ⟨m₂, h2⟩ := hmemU b.1 b.2
            let m := max m₁ m₂
            have ha' : a.1 ∈ En ⊔ KLayer (n + m) := sup_le_sup_left (KLayer_mono (by omega)) En h1
            have hb' : b.1 ∈ En ⊔ KLayer (n + m) := sup_le_sup_left (KLayer_mono (by omega)) En h2
            rw [hfn_eq a m ha', hfn_eq b m hb',
              hfn_eq (a * b) m ((En ⊔ KLayer _).mul_mem ha' hb')]
            exact congrArg Subtype.val (map_mul (um m) ⟨a.1, ha'⟩ ⟨b.1, hb'⟩)
          map_zero' :=
            (hfn_eq 0 0 (En ⊔ KLayer _).zero_mem).trans (congrArg Subtype.val (map_zero (um 0)))
          map_add' := fun a b => by
            obtain ⟨m₁, h1⟩ := hmemU a.1 a.2
            obtain ⟨m₂, h2⟩ := hmemU b.1 b.2
            let m := max m₁ m₂
            have ha' : a.1 ∈ En ⊔ KLayer (n + m) := sup_le_sup_left (KLayer_mono (by omega)) En h1
            have hb' : b.1 ∈ En ⊔ KLayer (n + m) := sup_le_sup_left (KLayer_mono (by omega)) En h2
            rw [hfn_eq a m ha', hfn_eq b m hb',
              hfn_eq (a + b) m ((En ⊔ KLayer _).add_mem ha' hb')]
            exact congrArg Subtype.val (map_add (um m) ⟨a.1, ha'⟩ ⟨b.1, hb'⟩) }
      commutes' := fun q => (hfn_eq (algebraMap ℚ U q) 0 ((En ⊔ KLayer _).algebraMap_mem q)).trans
        (congrArg Subtype.val ((um 0).commutes q)) }
  obtain ⟨f, hf⟩ := exists_qbar_aut_over_field U σU
  let M := maxProPUnramifiedOutside 3 cmK
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic ℚ M := Algebra.IsAlgebraic.of_injective M.val M.val.injective
  have hfM : ∀ z ∈ M, f z ∈ M := fun z hz => by
    rcases (mem_KProP_iff z).mp hz with ⟨F, hF, hzF⟩
    obtain ⟨Ff, hFf_set, hFf⟩ := qbar_aut_map_goodPro3 f hF
    exact (mem_KProP_iff (f z)).mpr ⟨Ff, hFf, show f z ∈ (Ff : Set Qbar) by
      rw [hFf_set]; exact ⟨z, hzF, rfl⟩⟩
  let gHom : M →ₐ[ℚ] M :=
    { toRingHom :=
        { toFun := fun z => ⟨f z.1, hfM z.1 z.2⟩
          map_one' := Subtype.ext f.map_one, map_mul' := fun a b => Subtype.ext (f.map_mul a b)
          map_zero' := Subtype.ext f.map_zero, map_add' := fun a b => Subtype.ext (f.map_add a b) }
      commutes' := fun q => Subtype.ext (f.commutes q) }
  let g : Gal(M/ℚ) := AlgEquiv.ofBijective gHom
    ⟨gHom.injective, (Algebra.IsAlgebraic.algHom_bijective gHom).2⟩
  have hgKinf : g ∈ relGal (cyclotomicZp 3 cmK) M := fun z hz => Subtype.ext (by
    change f z.1 = z.1
    rw [hf ⟨z.1, (le_sup_right : cyclotomicZp 3 cmK ≤ U) hz⟩]
    change fn ⟨z.1, _⟩ = z.1
    have hsup : z.1 ∈ ⨆ k : ℕ, KLayer k := Kinf_eq_iSup_KLayer ▸ hz
    obtain ⟨k, hk⟩ : ∃ k : ℕ, z.1 ∈ KLayer k := by
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({z.1} : Set Qbar)) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z.1)
      obtain ⟨k, hk⟩ := directed_union_mem_of_fd KLayer
        (fun i j => ⟨max i j, KLayer_mono (le_max_left i j), KLayer_mono (le_max_right i j)⟩)
        (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hsup))
      exact ⟨k, hk (IntermediateField.mem_adjoin_simple_self ℚ z.1)⟩
    have hkn : z.1 ∈ KLayer (n + k) := KLayer_mono (Nat.le_add_left k n) hk
    rw [hfn_eq _ k ((le_sup_right : KLayer (n + k) ≤ _) hkn)]
    exact (hum_spec k).2 ⟨z.1, hkn⟩)
  refine ⟨⟨g, hgKinf⟩, fun y => ?_⟩
  change f y.1 = (u y : Qbar)
  rw [hf ⟨y.1, (le_sup_left : En ≤ U) y.2⟩]
  change fn ⟨y.1, _⟩ = (u y : Qbar)
  rw [hfn_eq _ 0 ((le_sup_left : En ≤ _) y.2)]
  exact (hum_spec 0).1 y

private lemma exists_gal_invariant_zmod3_hom {G : Type*} [Group G] [Finite G]
    (P G0 : Subgroup G) [hG0n : G0.Normal]
    (hpP : IsPGroup 3 P) (hG0_le_P : G0 ≤ P)
    (cbar : G) (hcbar_sq : cbar ^ 2 ∈ G0)
    (hcover : ∀ h : G, h ∈ P ∨ cbar⁻¹ * h ∈ P)
    (hcomm_quot : ∀ h₁ h₂ : G, h₁ * h₂ * h₁⁻¹ * h₂⁻¹ ∈ G0)
    (g0 : G0) (hg0_ab : Abelianization.of g0 ≠ 1)
    (hg0_plus : Abelianization.of (⟨cbar * g0.1 * cbar⁻¹, hG0n.conj_mem g0.1 g0.2 cbar⟩ : G0) =
      Abelianization.of g0) :
    ∃ Φ : G0 →* Multiplicative (ZMod 3), Function.Surjective Φ ∧
      ∀ (h : G) (u : G0), Φ ⟨h * u.1 * h⁻¹, hG0n.conj_mem u.1 u.2 h⟩ = Φ u := by
  classical
  let A := Abelianization G0
  let conjG0 : G → (G0 →* G0) := fun h =>
    { toFun := fun u => ⟨h * u.1 * h⁻¹, hG0n.conj_mem u.1 u.2 h⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun u₁ u₂ => Subtype.ext (by
        change h * (u₁.1 * u₂.1) * h⁻¹ = (h * u₁.1 * h⁻¹) * (h * u₂.1 * h⁻¹); group) }
  let conjA_hom : G → (A →* A) :=
    fun h => Abelianization.lift ((Abelianization.of (G := G0)).comp (conjG0 h))
  have hconjA_one : conjA_hom 1 = MonoidHom.id A :=
    Abelianization.hom_ext _ _ (MonoidHom.ext fun u => by
      change Abelianization.of (conjG0 1 u) = Abelianization.of u
      congr 1; exact Subtype.ext (by change 1 * u.1 * 1⁻¹ = u.1; group))
  have hconjA_mul : ∀ h₁ h₂ : G, conjA_hom (h₁ * h₂) = (conjA_hom h₁).comp (conjA_hom h₂) :=
    fun h₁ h₂ => Abelianization.hom_ext _ _ (MonoidHom.ext fun u => by
      change Abelianization.of (conjG0 (h₁ * h₂) u) = Abelianization.of (conjG0 h₁ (conjG0 h₂ u))
      congr 1; exact Subtype.ext (by
        change (h₁ * h₂) * u.1 * (h₁ * h₂)⁻¹ = h₁ * (h₂ * u.1 * h₂⁻¹) * h₁⁻¹; group))
  have hconjA_triv : ∀ h ∈ G0, conjA_hom h = MonoidHom.id A := fun h hh =>
    Abelianization.hom_ext _ _ (MonoidHom.ext fun u => by
      change Abelianization.of (⟨h, hh⟩ * u * ⟨h, hh⟩⁻¹ : G0) = Abelianization.of u
      rw [map_mul, map_mul, map_inv, mul_comm (Abelianization.of (⟨h, hh⟩ : G0)),
        mul_inv_cancel_right])
  let conjAut : G →* MulAut A :=
    { toFun := fun h =>
        { toFun := conjA_hom h
          invFun := conjA_hom h⁻¹
          left_inv := fun a => by
            change ((conjA_hom h⁻¹).comp (conjA_hom h)) a = a
            rw [← hconjA_mul, inv_mul_cancel, hconjA_one]; rfl
          right_inv := fun a => by
            change ((conjA_hom h).comp (conjA_hom h⁻¹)) a = a
            rw [← hconjA_mul, mul_inv_cancel, hconjA_one]; rfl
          map_mul' := (conjA_hom h).map_mul }
      map_one' := MulEquiv.ext fun a => by change (conjA_hom 1) a = a; rw [hconjA_one]; rfl
      map_mul' := fun h₁ h₂ => MulEquiv.ext fun a => by
        change (conjA_hom (h₁ * h₂)) a = ((conjA_hom h₁).comp (conjA_hom h₂)) a
        rw [hconjA_mul] }
  have hconjAut_comm : ∀ (h₁ h₂ : G) (a : A),
      conjAut h₁ (conjAut h₂ a) = conjAut h₂ (conjAut h₁ a) := fun h₁ h₂ a => by
    have hid := DFunLike.congr_fun (hconjA_triv _ (hcomm_quot h₁ h₂)) (conjAut h₂ (conjAut h₁ a))
    change conjAut (h₁ * h₂ * h₁⁻¹ * h₂⁻¹) (conjAut h₂ (conjAut h₁ a)) = _ at hid
    have hsimp : (h₁ * h₂ * h₁⁻¹ * h₂⁻¹) * (h₂ * h₁) = h₁ * h₂ := by group
    have hlhs : conjAut (h₁ * h₂ * h₁⁻¹ * h₂⁻¹) (conjAut h₂ (conjAut h₁ a)) =
        conjAut h₁ (conjAut h₂ a) := by
      have h1 : conjAut ((h₁ * h₂ * h₁⁻¹ * h₂⁻¹) * (h₂ * h₁)) = conjAut (h₁ * h₂) :=
        congrArg conjAut hsimp
      have h2 : conjAut (h₁ * h₂ * h₁⁻¹ * h₂⁻¹) * (conjAut h₂ * conjAut h₁) =
          conjAut h₁ * conjAut h₂ := by
        rw [← map_mul, ← map_mul, hsimp, map_mul]
      exact MulEquiv.congr_fun h2 a
    exact hlhs.symm.trans hid
  have hcbar_inv : ∀ a : A, conjAut cbar (conjAut cbar a) = a := fun a => by
    have h1 : conjAut (cbar ^ 2) = 1 := MulEquiv.ext fun x =>
      DFunLike.congr_fun (hconjA_triv _ hcbar_sq) x
    rw [sq, map_mul] at h1
    exact MulEquiv.congr_fun h1 a
  have hpG0 : IsPGroup 3 G0 := fun u => by
    obtain ⟨k, hk⟩ := hpP ⟨u.1, hG0_le_P u.2⟩
    have hk' : u.1 ^ (3 ^ k) = 1 := congrArg Subtype.val hk
    exact ⟨k, Subtype.ext hk'⟩
  have hpA : IsPGroup 3 A := fun a => by
    obtain ⟨u, rfl⟩ : ∃ u : G0, Abelianization.of u = a := QuotientGroup.mk_surjective a
    obtain ⟨k, hk⟩ := hpG0 u
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  let B : Subgroup A :=
    { carrier := {a | conjAut cbar a = a}
      one_mem' := map_one _
      mul_mem' := fun ha hb => by change conjAut cbar (_ * _) = _; rw [map_mul, ha, hb]
      inv_mem' := fun ha => by change conjAut cbar _⁻¹ = _; rw [map_inv, ha] }
  have hpB : IsPGroup 3 B := fun b => by
    obtain ⟨k, hk⟩ := hpA b.1; exact ⟨k, Subtype.ext hk⟩
  have hntB : Nontrivial B := ⟨⟨⟨Abelianization.of g0, hg0_plus⟩, 1,
    fun h => hg0_ab (congrArg Subtype.val h)⟩⟩
  let actPB : P →* MulAut B :=
    { toFun := fun p =>
        { toFun := fun b => ⟨conjAut p.1 b.1, (hconjAut_comm cbar p.1 b.1).trans
            (congrArg (conjAut p.1) b.2)⟩
          invFun := fun b => ⟨conjAut p.1⁻¹ b.1, (hconjAut_comm cbar p.1⁻¹ b.1).trans
            (congrArg (conjAut p.1⁻¹) b.2)⟩
          left_inv := fun b => Subtype.ext (by
            have h1 : conjAut (p.1⁻¹ * p.1) = 1 := by rw [inv_mul_cancel, map_one]
            rw [map_mul] at h1; exact MulEquiv.congr_fun h1 b.1)
          right_inv := fun b => Subtype.ext (by
            have h1 : conjAut (p.1 * p.1⁻¹) = 1 := by rw [mul_inv_cancel, map_one]
            rw [map_mul] at h1; exact MulEquiv.congr_fun h1 b.1)
          map_mul' := fun b₁ b₂ => Subtype.ext (map_mul (conjAut p.1) b₁.1 b₂.1) }
      map_one' := MulEquiv.ext fun b => Subtype.ext (by
        change conjAut 1 b.1 = b.1; rw [map_one]; rfl)
      map_mul' := fun p₁ p₂ => MulEquiv.ext fun b => Subtype.ext (by
        change conjAut (p₁.1 * p₂.1) b.1 = _; rw [map_mul]; rfl) }
  have : Finite A := Finite.of_surjective (Abelianization.of (G := G0)) QuotientGroup.mk_surjective
  obtain ⟨ψ, hψ1, hψP⟩ := fixed_point_p_group_zmod3_hom hpP hpB hntB actPB
  have hnorm_in_B : ∀ a : A, a * conjAut cbar a ∈ B := fun a => by
    change conjAut cbar (a * conjAut cbar a) = a * conjAut cbar a
    rw [map_mul, hcbar_inv, mul_comm]
  have hzmod3_cube : ∀ z : Multiplicative (ZMod 3), z ^ 3 = 1 := fun z => by
    have h := pow_natCard z
    rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 3] at h
  let ψt : A →* Multiplicative (ZMod 3) :=
    { toFun := fun a => (ψ ⟨a * conjAut cbar a, hnorm_in_B a⟩) ^ 2
      map_one' := by
        have h1 : (⟨1 * conjAut cbar 1, hnorm_in_B 1⟩ : B) = 1 :=
          Subtype.ext (by change (1 : A) * conjAut cbar 1 = 1; rw [map_one, one_mul])
        rw [h1, map_one, one_pow]
      map_mul' := fun a₁ a₂ => by
        have heq : (⟨a₁ * a₂ * conjAut cbar (a₁ * a₂), hnorm_in_B (a₁ * a₂)⟩ : B) =
            ⟨a₁ * conjAut cbar a₁, hnorm_in_B a₁⟩ * ⟨a₂ * conjAut cbar a₂, hnorm_in_B a₂⟩ :=
          Subtype.ext (by
            change a₁ * a₂ * conjAut cbar (a₁ * a₂) =
              a₁ * conjAut cbar a₁ * (a₂ * conjAut cbar a₂)
            rw [map_mul, mul_mul_mul_comm])
        rw [heq, map_mul, mul_pow] }
  have hψt_ne : ψt ≠ 1 := fun h1 => hψ1 (DFunLike.ext _ _ fun b => by
    have hb : ψt b.1 = 1 := by rw [h1]; rfl
    change (ψ ⟨b.1 * conjAut cbar b.1, _⟩) ^ 2 = 1 at hb
    have hbeq : (⟨b.1 * conjAut cbar b.1, hnorm_in_B b.1⟩ : B) = b ^ 2 :=
      Subtype.ext (by change b.1 * conjAut cbar b.1 = b.1 ^ 2; rw [b.2, sq])
    rw [hbeq, map_pow, ← pow_mul] at hb
    calc ψ b = (ψ b) ^ 3 * ψ b := by rw [hzmod3_cube (ψ b), one_mul]
      _ = (ψ b) ^ 4 := by rw [← pow_succ]
      _ = 1 := hb)
  have hPinv : ∀ (p : P) (x : A), ψt (conjAut p.1 x) = ψt x := fun p x => by
    dsimp only [ψt, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    have heq : (⟨conjAut p.1 x * conjAut cbar (conjAut p.1 x), hnorm_in_B _⟩ : B) =
        actPB p ⟨x * conjAut cbar x, hnorm_in_B x⟩ := Subtype.ext (by
      change conjAut p.1 x * conjAut cbar (conjAut p.1 x) =
        conjAut p.1 (x * conjAut cbar x)
      rw [map_mul, hconjAut_comm cbar p.1 x])
    rw [heq]; exact hψP p _
  have hcbar_ψt : ∀ x : A, ψt (conjAut cbar x) = ψt x := fun x => by
    dsimp only [ψt, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1; congr 1; exact Subtype.ext (by
      change conjAut cbar x * conjAut cbar (conjAut cbar x) = x * conjAut cbar x
      rw [hcbar_inv, mul_comm])
  have hψt_inv : ∀ (h : G) (a : A), ψt (conjAut h a) = ψt a := fun h a => by
    rcases hcover h with hhP | hchP
    · exact hPinv ⟨h, hhP⟩ a
    · have hdec : h = cbar * (cbar⁻¹ * h) := (mul_inv_cancel_left cbar h).symm
      have hsp : conjAut h a = conjAut cbar (conjAut (cbar⁻¹ * h) a) := by
        have h1 := congrArg conjAut hdec; rw [map_mul] at h1; exact MulEquiv.congr_fun h1 a
      calc ψt (conjAut h a) = ψt (conjAut cbar (conjAut (cbar⁻¹ * h) a)) := by rw [hsp]
        _ = ψt (conjAut (cbar⁻¹ * h) a) := hcbar_ψt _
        _ = ψt a := hPinv ⟨cbar⁻¹ * h, hchP⟩ a
  let Φ : G0 →* Multiplicative (ZMod 3) := ψt.comp Abelianization.of
  have hΦ_surj : Function.Surjective Φ := by
    obtain ⟨a, ha⟩ : ∃ a : A, ψt a ≠ 1 := by
      by_contra hall
      exact hψt_ne (DFunLike.ext _ _ fun a => not_not.mp fun h => hall ⟨a, h⟩)
    obtain ⟨u, rfl⟩ : ∃ u : G0, Abelianization.of u = a := QuotientGroup.mk_surjective a
    have hord : orderOf (Φ u) = 3 := orderOf_eq_prime (hzmod3_cube (Φ u)) ha
    have hcardZ : Nat.card (Multiplicative (ZMod 3)) = 3 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 3]
    have htop : Subgroup.zpowers (Φ u) = (⊤ : Subgroup (Multiplicative (ZMod 3))) :=
      Subgroup.eq_top_of_card_eq (Subgroup.zpowers (Φ u))
        (by rw [Nat.card_zpowers, hord, hcardZ])
    intro z
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top z)
    exact ⟨u ^ k, map_zpow Φ u k⟩
  exact ⟨Φ, hΦ_surj, fun h u => hψt_inv h (Abelianization.of u)⟩

private lemma sup_eq_of_coprime_finrank (A B L : IntermediateField ℚ Qbar)
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ B] [FiniteDimensional ℚ L]
    {a b : ℕ} (ha : Module.finrank ℚ A = a) (hb : Module.finrank ℚ B = b)
    (hL : Module.finrank ℚ L = a * b) (hcop : Nat.Coprime a b)
    (hAL : A ≤ L) (hBL : B ≤ L) : A ⊔ B = L := by
  let M : IntermediateField ℚ Qbar := A ⊔ B
  have hML : M ≤ L := sup_le hAL hBL
  have hMFD : FiniteDimensional ℚ M := fd_sup A B
  have hda : a ∣ Module.finrank ℚ M := by
    let M' := IntermediateField.extendScalars (le_sup_left : A ≤ M)
    let _ : FiniteDimensional ℚ M' := hMFD
    have hm := Module.finrank_mul_finrank ℚ A M'
    rw [ha] at hm; exact ⟨_, hm.symm⟩
  have hdb : b ∣ Module.finrank ℚ M := by
    let M' := IntermediateField.extendScalars (le_sup_right : B ≤ M)
    let _ : FiniteDimensional ℚ M' := hMFD
    have hm := Module.finrank_mul_finrank ℚ B M'
    rw [hb] at hm; exact ⟨_, hm.symm⟩
  have hge : a * b ≤ Module.finrank ℚ M :=
    Nat.le_of_dvd Module.finrank_pos (hcop.mul_dvd_of_dvd_of_dvd hda hdb)
  have hle : Module.finrank ℚ M ≤ a * b := hL ▸ finrank_le_of_le hML
  have hsub := Submodule.eq_of_le_of_finrank_eq
    (S₁ := M.toSubmodule) (S₂ := L.toSubmodule) hML ((le_antisymm hle hge).trans hL.symm)
  ext x; exact SetLike.ext_iff.mp hsub x

private lemma unram_of_sub_unram_cmK (En F : IntermediateField ℚ Qbar)
    [hEnFD : FiniteDimensional ℚ En] [FiniteDimensional ℚ F] [Normal ℚ F]
    {m : ℕ} (hfrF : Module.finrank ℚ F = 3 ^ m)
    (hK_le : cmK ≤ En) (hF_le : F ≤ En)
    (hunrEn : IsUnramifiedOutside 3 cmK (IntermediateField.extendScalars hK_le)) :
    IsUnramRat F := by
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  let _ : Normal ℚ cmK := normal_cmK
  let B : IntermediateField ℚ Qbar := ⊥
  let F_B := IntermediateField.extendScalars (bot_le : B ≤ F)
  let _ : FiniteDimensional ℚ F_B := ‹FiniteDimensional ℚ F›
  refine ⟨FiniteDimensional.right ℚ B F_B, fun QF hQFp hQF0 h3QF => ?_⟩
  refine (ramif_over_bot_eq_rat F (QF : Ideal (NumberField.RingOfIntegers F)) hQFp hQF0).trans ?_
  let EnF := IntermediateField.extendScalars hF_le
  let EnK := IntermediateField.extendScalars hK_le
  let _ : FiniteDimensional ℚ EnF := hEnFD
  let _ : FiniteDimensional ℚ EnK := hEnFD
  let _ : FiniteDimensional F EnF := FiniteDimensional.right ℚ F EnF
  let _ : FiniteDimensional cmK EnK := FiniteDimensional.right ℚ cmK EnK
  have : NumberField F := {}
  have : NumberField cmK := {}
  have : NumberField EnF := {}
  have : NumberField EnK := {}
  let QF' : Ideal (NumberField.RingOfIntegers F) := QF
  obtain ⟨QE, hQEp, hQE0, hQElies⟩ :=
    exists_prime_over (S := NumberField.RingOfIntegers EnF) QF' hQFp hQF0
  have hQEover : QF' = QE.under (NumberField.RingOfIntegers F) := hQElies.over
  let QE2 : Ideal (NumberField.RingOfIntegers EnK) :=
    { carrier := {x | (⟨⟨x.1.1, x.1.2⟩, x.2⟩ : NumberField.RingOfIntegers EnF) ∈ QE}
      add_mem' := fun ha hb => QE.add_mem ha hb
      zero_mem' := QE.zero_mem
      smul_mem' := fun a _ hx => QE.mul_mem_left ⟨⟨a.1.1, a.1.2⟩, a.2⟩ hx }
  have hQE2p : QE2.IsPrime := ⟨fun ht => hQEp.ne_top
      ((Ideal.eq_top_iff_one QE).mpr ((Ideal.eq_top_iff_one QE2).mp ht)),
    fun hxy => hQEp.mem_or_mem hxy⟩
  have hQE20 : QE2 ≠ ⊥ := fun hb => hQE0 ((Submodule.eq_bot_iff QE).mpr fun x hx =>
    Subtype.ext (Subtype.ext (congrArg (fun z : NumberField.RingOfIntegers EnK => z.1.1)
      ((Submodule.eq_bot_iff QE2).mp hb ⟨⟨x.1.1, x.1.2⟩, x.2⟩ hx))))
  have h3QE : (3 : NumberField.RingOfIntegers EnK) ∉ QE2 := fun h3 => by
    have h3' : (3 : NumberField.RingOfIntegers F) ∈ QF' := hQEover ▸ h3
    exact h3QF h3'
  have heEnK : QE2.ramificationIdx (NumberField.RingOfIntegers cmK) = 1 :=
    hunrEn.2 QE2 hQE2p hQE20 h3QE
  have ht1 := ramif_tower_fields ℚ F EnF QE hQEp hQE0
  have ht2 := ramif_tower_fields ℚ cmK EnK QE2 hQE2p hQE20
  rw [heEnK, mul_one] at ht2
  rw [← hQEover] at ht1
  let QK : Ideal (NumberField.RingOfIntegers cmK) := QE2.under (NumberField.RingOfIntegers cmK)
  have hQKp : QK.IsPrime := Ideal.comap_isPrime _ QE2
  have hQK0 : QK ≠ ⊥ := under_ne_bot QE2 hQE2p hQE20
  have : IsGalois ℚ cmK := isGalois_of_normal
  have : IsGalois ℚ F := isGalois_of_normal
  have hd2 : QK.ramificationIdx (NumberField.RingOfIntegers ℚ) ∣ 2 :=
    finrank_cmK ▸ ramif_dvd_finrank_gal ℚ cmK QK hQKp hQK0
  have hd3 : QF'.ramificationIdx (NumberField.RingOfIntegers ℚ) ∣ 3 ^ m :=
    hfrF ▸ ramif_dvd_finrank_gal ℚ F QF' hQFp hQF0
  have hsame : QE.ramificationIdx (NumberField.RingOfIntegers ℚ) =
      QE2.ramificationIdx (NumberField.RingOfIntegers ℚ) := rfl
  have hd2' : QF'.ramificationIdx (NumberField.RingOfIntegers ℚ) ∣ 2 :=
    dvd_trans ⟨QE.ramificationIdx (NumberField.RingOfIntegers F),
      ht2.symm.trans (hsame.symm.trans ht1)⟩ hd2
  have hcop : Nat.Coprime 2 (3 ^ m) :=
    ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by omega)).pow_right m
  exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd2' hd3)

private lemma finite_layer_descent_contradiction
    (En : IntermediateField ℚ Qbar) [hEnFD : FiniteDimensional ℚ En] [hEnN : Normal ℚ En]
    (n : ℕ) (hKn_le : KLayer n ≤ En) (hdisj : En ⊓ cyclotomicZp 3 cmK = KLayer n)
    (hunrEn : IsUnramifiedOutside 3 cmK
      (IntermediateField.extendScalars ((le_sup_left : cmK ≤ KLayer n).trans hKn_le)))
    (hpP : IsPGroup 3
      Gal(↥(IntermediateField.extendScalars ((le_sup_left : cmK ≤ KLayer n).trans hKn_le)) / cmK))
    (cbar : Gal(En/ℚ))
    (hcbar_theta :
      (cbar ⟨theta, hKn_le ((le_sup_left : cmK ≤ KLayer n)
        (IntermediateField.mem_adjoin_simple_self ℚ theta))⟩ : Qbar) = -theta)
    (hcbar_Qn : ∀ z : QField n,
      (cbar ⟨z.1, hKn_le ((le_sup_right : QField n ≤ KLayer n) z.2)⟩ : Qbar) = z.1)
    (G0 : Subgroup Gal(En/ℚ))
    (hG0 : ∀ h : Gal(En/ℚ), h ∈ G0 ↔ ∀ y : KLayer n, h ⟨y.1, hKn_le y.2⟩ = ⟨y.1, hKn_le y.2⟩)
    (hG0n : G0.Normal)
    (g0 : G0) (hg0_ab : Abelianization.of g0 ≠ 1)
    (hg0_plus : Abelianization.of (⟨cbar * g0.1 * cbar⁻¹, hG0n.conj_mem g0.1 g0.2 cbar⟩ : G0) =
      Abelianization.of g0) : False := by
  classical
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  let _ : Normal ℚ cmK := normal_cmK
  let _ : FiniteDimensional ℚ (QField n) := fd_QField n
  let _ : Normal ℚ (QField n) := normal_QField n
  let _ : FiniteDimensional ℚ (KLayer n) := fd_KLayer n
  let _ : Normal ℚ (KLayer n) := normal_KLayer n
  have hKn_cyc : IsCyclic Gal(KLayer n / ℚ) := by
    obtain ⟨φ, hφinj⟩ := gal_sup_embed (F₁ := cmK) (F₂ := QField n)
    have hc1 : Nat.card Gal(cmK/ℚ) = 2 :=
      (card_gal_rat cmK).trans finrank_cmK
    have hc2 : Nat.card Gal(QField n / ℚ) = 3 ^ n :=
      (card_gal_rat (QField n)).trans (finrank_QField n)
    have hcKn : Nat.card Gal(↥(cmK ⊔ QField n) / ℚ) = 2 * 3 ^ n :=
      (card_gal_rat (KLayer n)).trans (finrank_KLayer n)
    have hbij : Function.Bijective φ :=
      bij_of_inj_of_natCard hφinj (by rw [hcKn, Nat.card_prod, hc1, hc2])
    let eqv := MulEquiv.ofBijective φ hbij
    have hnt1 : Nontrivial Gal(cmK/ℚ) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u₁, hu₁⟩ := exists_ne (1 : Gal(cmK/ℚ))
    have hu1_sq : u₁ ^ 2 = 1 := by rw [← hc1]; exact pow_natCard _
    have hu1_ord : orderOf u₁ = 2 := orderOf_eq_prime hu1_sq hu₁
    obtain ⟨u₂, hu₂⟩ := (cyclic_QField n).exists_generator
    have hu2_ord : orderOf u₂ = 3 ^ n := by
      rw [← Nat.card_zpowers, show Subgroup.zpowers u₂ = ⊤ from eq_top_iff.mpr fun x _ => hu₂ x,
        Subgroup.card_top, hc2]
    let gen : Gal(cmK/ℚ) × Gal(QField n / ℚ) := (u₁, u₂)
    have hgen_ord : orderOf gen = 2 * 3 ^ n := by
      have hcop : Nat.Coprime (orderOf u₁) (orderOf u₂) := by
        rw [hu1_ord, hu2_ord]
        exact ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by omega)).pow_right n
      have hpow : gen ^ (2 * 3 ^ n) = 1 := Prod.ext
        (by change u₁ ^ (2 * 3 ^ n) = 1; rw [pow_mul, hu1_sq, one_pow])
        (by change u₂ ^ (2 * 3 ^ n) = 1; rw [mul_comm, pow_mul, ← hu2_ord, pow_orderOf_eq_one,
          one_pow])
      have hd1 : 2 ∣ orderOf gen := hu1_ord ▸ orderOf_dvd_of_pow_eq_one
        (congrArg Prod.fst (pow_orderOf_eq_one gen))
      have hd2 : 3 ^ n ∣ orderOf gen := hu2_ord ▸ orderOf_dvd_of_pow_eq_one
        (congrArg Prod.snd (pow_orderOf_eq_one gen))
      have hcop' : Nat.Coprime 2 (3 ^ n) := by rwa [hu1_ord, hu2_ord] at hcop
      exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow)
        (hcop'.mul_dvd_of_dvd_of_dvd hd1 hd2)
    have htop : Subgroup.zpowers (eqv.symm gen) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, MulEquiv.orderOf_eq eqv.symm gen, hgen_ord, hcKn]
    exact ⟨⟨eqv.symm gen, fun x => Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top x)⟩⟩
  have hKn_comm : ∀ a b : Gal(KLayer n / ℚ), a * b = b * a := by
    obtain ⟨γ, hγ⟩ := hKn_cyc.exists_generator
    intro a b; rcases hγ a with ⟨i, rfl⟩; rcases hγ b with ⟨j, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  let _ : FiniteDimensional ℚ En := hEnFD
  let _ : Normal ℚ En := hEnN
  obtain ⟨rKn, hrKn⟩ := restrict_gal_of_le hKn_le
  have hcomm_quot : ∀ h₁ h₂ : Gal(En/ℚ), h₁ * h₂ * h₁⁻¹ * h₂⁻¹ ∈ G0 := fun h₁ h₂ =>
    (hG0 _).mpr fun y => Subtype.ext (by
      rw [← hrKn _ y, map_mul, map_mul, map_mul, map_inv, map_inv,
        hKn_comm (rKn h₁) (rKn h₂), mul_inv_cancel_right, mul_inv_cancel]; rfl)
  have hcbar_sq_G0 : cbar ^ 2 ∈ G0 := (hG0 _).mpr fun y => by
    have hle : KLayer n ≤
        { carrier := {w | ∃ hw : w ∈ En, (cbar ^ 2) ⟨w, hw⟩ = ⟨w, hw⟩}
          add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨En.add_mem ha hb, by
            change (cbar ^ 2) (⟨_, ha⟩ + ⟨_, hb⟩) = _; rw [map_add, ea, eb]; rfl⟩
          zero_mem' := ⟨En.zero_mem, map_zero (cbar ^ 2)⟩
          mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨En.mul_mem ha hb, by
            change (cbar ^ 2) (⟨_, ha⟩ * ⟨_, hb⟩) = _; rw [map_mul, ea, eb]; rfl⟩
          one_mem' := ⟨En.one_mem, map_one (cbar ^ 2)⟩
          inv_mem' := fun {a} ⟨ha, ea⟩ => ⟨En.inv_mem ha,
            (map_inv₀ (cbar ^ 2) (⟨a, ha⟩ : En)).trans (congrArg Inv.inv ea)⟩
          algebraMap_mem' := fun q => ⟨En.algebraMap_mem q, (cbar ^ 2).commutes q⟩ } :=
      sup_le
        (by
          rw [cmK, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          let θE : En := ⟨theta, hKn_le ((le_sup_left : cmK ≤ KLayer n)
            (IntermediateField.mem_adjoin_simple_self ℚ theta))⟩
          have hcθ : cbar θE = -θE := Subtype.ext hcbar_theta
          exact ⟨θE.2, by rw [sq]; change cbar (cbar θE) = θE; rw [hcθ, map_neg, hcθ, neg_neg]⟩)
        (fun w hw => ⟨hKn_le ((le_sup_right : QField n ≤ KLayer n) hw), by
          let wE : En := ⟨w, hKn_le ((le_sup_right : QField n ≤ KLayer n) hw)⟩
          have hcw : cbar wE = wE := Subtype.ext (hcbar_Qn ⟨w, hw⟩)
          rw [sq]; change cbar (cbar wE) = wE; rw [hcw, hcw]⟩)
    exact (hle y.2).2
  let hK_le : cmK ≤ En := (le_sup_left : cmK ≤ KLayer n).trans hKn_le
  let Psub : Subgroup Gal(En/ℚ) :=
    { carrier := {h | ∀ x : cmK, h ⟨x.1, hK_le x.2⟩ = ⟨x.1, hK_le x.2⟩}
      one_mem' := fun _ => rfl
      mul_mem' := fun {h₁ h₂} ha hb x => by change h₁ (h₂ _) = _; rw [hb x, ha x]
      inv_mem' := fun {h} ha x => h.injective (by
        change (h * h⁻¹) _ = _; rw [mul_inv_cancel, ha x]; rfl) }
  have hpPsub : IsPGroup 3 Psub := by
    let EnK := IntermediateField.extendScalars hK_le
    let toGalK : Psub →* Gal(EnK/cmK) :=
      { toFun := fun ⟨h, hh⟩ => { h.toRingEquiv with commutes' := fun x => hh x }
        map_one' := AlgEquiv.ext fun _ => rfl
        map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
    have hinj : Function.Injective toGalK := fun h₁ h₂ heq =>
      Subtype.ext (AlgEquiv.ext fun y => AlgEquiv.congr_fun heq y)
    intro p; obtain ⟨k, hk⟩ := hpP (toGalK p)
    exact ⟨k, hinj (by rw [map_pow, hk, map_one])⟩
  have hcover : ∀ h : Gal(En/ℚ), h ∈ Psub ∨ cbar⁻¹ * h ∈ Psub := fun h => by
    let θE : En := ⟨theta, hK_le (IntermediateField.mem_adjoin_simple_self ℚ theta)⟩
    have hhθ2 : (h θE) ^ 2 = θE ^ 2 := by
      have hθ2 : θE ^ 2 = -2 := Subtype.ext theta_sq
      rw [← map_pow, hθ2, map_neg, map_ofNat]
    have hmemP : ∀ g : Gal(En/ℚ), g θE = θE → g ∈ Psub := fun g hg x => by
      have hle : cmK ≤
          { carrier := {w | ∃ hw : w ∈ En, g ⟨w, hw⟩ = ⟨w, hw⟩}
            add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨En.add_mem ha hb, by
              change g (⟨_, ha⟩ + ⟨_, hb⟩) = _; rw [map_add, ea, eb]; rfl⟩
            zero_mem' := ⟨En.zero_mem, map_zero g⟩
            mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨En.mul_mem ha hb, by
              change g (⟨_, ha⟩ * ⟨_, hb⟩) = _; rw [map_mul, ea, eb]; rfl⟩
            one_mem' := ⟨En.one_mem, map_one g⟩
            inv_mem' := fun {w} ⟨ha, ea⟩ => ⟨En.inv_mem ha,
              (map_inv₀ g (⟨w, ha⟩ : En)).trans (congrArg Inv.inv ea)⟩
            algebraMap_mem' := fun q => ⟨En.algebraMap_mem q, g.commutes q⟩ } :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨θE.2, hg⟩)
      exact (hle x.2).2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hhθ2 with hpos | hneg
    · exact Or.inl (hmemP h hpos)
    · refine Or.inr (hmemP (cbar⁻¹ * h) ?_)
      change cbar⁻¹ (h θE) = θE; rw [hneg, map_neg]
      apply cbar.injective; rw [map_neg]
      have : cbar (cbar⁻¹ θE) = θE := by change (cbar * cbar⁻¹) θE = θE; rw [mul_inv_cancel]; rfl
      rw [this]; exact (Subtype.ext hcbar_theta).symm
  let _ : G0.Normal := hG0n
  obtain ⟨Φ, hΦ_surj, hΦ_conj⟩ := exists_gal_invariant_zmod3_hom Psub G0 hpPsub
    (fun u hu x => (hG0 u).mp hu ⟨x.1, (le_sup_left : cmK ≤ KLayer n) x.2⟩)
    cbar hcbar_sq_G0 hcover hcomm_quot g0 hg0_ab hg0_plus
  let N' : Subgroup Gal(En/ℚ) :=
    { carrier := {g | ∃ hg : g ∈ G0, Φ ⟨g, hg⟩ = 1}
      one_mem' := ⟨G0.one_mem, Φ.map_one⟩
      mul_mem' := fun ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨G0.mul_mem h1 h2, by
        change Φ (⟨_, h1⟩ * ⟨_, h2⟩) = 1; rw [map_mul, e1, e2, one_mul]⟩
      inv_mem' := fun ⟨h1, e1⟩ => ⟨G0.inv_mem h1, by
        change Φ (⟨_, h1⟩⁻¹) = 1; rw [map_inv, e1, inv_one]⟩ }
  have hN'n : N'.Normal := ⟨fun g ⟨hg, eg⟩ h =>
    ⟨hG0n.conj_mem g hg h, (hΦ_conj h ⟨g, hg⟩).trans eg⟩⟩
  have hcardG0_N' : Nat.card G0 = 3 * Nat.card N' := by
    have heqN : Nat.card Φ.ker = Nat.card N' := Nat.card_congr
      { toFun := fun ⟨u, hu⟩ => ⟨u.1, u.2, hu⟩
        invFun := fun g => ⟨⟨g.1, g.2.choose⟩, g.2.choose_spec⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hidx : Φ.ker.index = 3 := by
      rw [Subgroup.index_ker, show Φ.range = ⊤ from MonoidHom.range_eq_top.mpr hΦ_surj,
        Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 3]
    have hm := Subgroup.card_mul_index Φ.ker
    rw [heqN, hidx, mul_comm] at hm; exact hm.symm
  let L : IntermediateField ℚ Qbar := (IntermediateField.fixedField N').map En.val
  have hL_le_En : L ≤ En := fun _ ⟨y, _, hy⟩ => hy ▸ y.2
  have hKn_le_L : KLayer n ≤ L := fun x hx =>
    ⟨⟨x, hKn_le hx⟩, fun ⟨g, hg, _⟩ => (hG0 g).mp hg ⟨x, hx⟩, rfl⟩
  have : FiniteDimensional ℚ L := fd_of_le hL_le_En
  have : Normal ℚ L := @normal_fixedField_map En _ _ N' hN'n
  have hfrL : Module.finrank ℚ L = 2 * 3 ^ (n + 1) := by
    have hfrL_mul : Module.finrank ℚ L * Nat.card N' = Module.finrank ℚ En := by
      have heqL : Module.finrank ℚ L = Module.finrank ℚ (IntermediateField.fixedField N') :=
        (LinearEquiv.finrank_eq
          (IntermediateField.equivMap (IntermediateField.fixedField N') En.val).toLinearEquiv).symm
      have hm1 := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField N') En
      rw [IntermediateField.finrank_fixedField_eq_card N'] at hm1
      exact (congrArg (· * Nat.card N') heqL).trans hm1
    have hfrKn_mul : Module.finrank ℚ (KLayer n) * Nat.card G0 = Module.finrank ℚ En := by
      let Kn0 : IntermediateField ℚ En :=
        { carrier := {y | y.1 ∈ KLayer n}
          add_mem' := fun ha hb => (KLayer n).add_mem ha hb
          zero_mem' := (KLayer n).zero_mem
          mul_mem' := fun ha hb => (KLayer n).mul_mem ha hb
          one_mem' := (KLayer n).one_mem
          inv_mem' := fun {_} ha => (KLayer n).inv_mem ha
          algebraMap_mem' := fun q => (KLayer n).algebraMap_mem q }
      have hG0eq : G0 = Kn0.fixingSubgroup := by
        ext h; rw [hG0]; constructor
        · intro hh ⟨y, hy⟩; exact hh ⟨y.1, hy⟩
        · intro hh y; exact hh ⟨⟨y.1, hKn_le y.2⟩, y.2⟩
      have hfrKn0 : Module.finrank ℚ Kn0 = Module.finrank ℚ (KLayer n) := by
        let e : Kn0 ≃ₐ[ℚ] KLayer n :=
          { toFun := fun y => ⟨y.1, y.2⟩, invFun := fun y => ⟨⟨y.1, hKn_le y.2⟩, y.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
        exact LinearEquiv.finrank_eq e.toLinearEquiv
      rw [← hfrKn0, hG0eq, ← finrank_eq_card_fixing,
        Module.finrank_mul_finrank ℚ Kn0 En]
    rw [finrank_KLayer n, hcardG0_N'] at hfrKn_mul
    have hpos : 0 < Nat.card N' := Nat.card_pos
    refine Nat.eq_of_mul_eq_mul_right hpos (hfrL_mul.trans (hfrKn_mul.symm.trans ?_))
    ring
  obtain ⟨rL, hrL⟩ := restrict_gal_of_le hL_le_En
  have hrL_surj : Function.Surjective rL := by
    let inc : L →ₐ[ℚ] En :=
      { toRingHom :=
          { toFun := fun y => ⟨y.1, hL_le_En y.2⟩
            map_one' := rfl, map_mul' := fun _ _ => rfl
            map_zero' := rfl, map_add' := fun _ _ => rfl }
        commutes' := fun _ => rfl }
    let _ : Algebra L En := inc.toRingHom.toAlgebra
    have : IsScalarTower ℚ L En := IsScalarTower.of_algebraMap_eq fun _ => rfl
    intro a
    obtain ⟨h, hh⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L) En a
    refine ⟨h, AlgEquiv.ext fun y => Subtype.ext ?_⟩
    rw [hrL]
    have := congrArg Subtype.val (h.restrictNormal_commutes L y)
    rw [show h.restrictNormal L = a from hh] at this; exact this.symm
  have hrL_ker : ∀ g : Gal(En/ℚ), g ∈ N' → rL g = 1 := fun g hg => by
    ext ⟨x, hx⟩; rw [hrL]
    rcases hx with ⟨y, hy, rfl⟩
    exact congrArg Subtype.val (hy ⟨g, hg⟩)
  obtain ⟨rLKn, hrLKn⟩ := restrict_gal_of_le hKn_le_L
  have hZ_central : ∀ z h : Gal(L/ℚ), z ∈ rLKn.ker → h * z = z * h := fun z h hz => by
    obtain ⟨z', rfl⟩ := hrL_surj z
    obtain ⟨h', rfl⟩ := hrL_surj h
    have hz'G0 : z' ∈ G0 := (hG0 z').mpr fun y => Subtype.ext (by
      change (z' ⟨y.1, hL_le_En (hKn_le_L y.2)⟩ : Qbar) = y.1
      rw [← hrL z' ⟨y.1, hKn_le_L y.2⟩, ← hrLKn (rL z') y, MonoidHom.mem_ker.mp hz]; rfl)
    have hcmG0 : h' * z' * h'⁻¹ * z'⁻¹ ∈ G0 :=
      G0.mul_mem (hG0n.conj_mem z' hz'G0 h') (G0.inv_mem hz'G0)
    have hcmN : h' * z' * h'⁻¹ * z'⁻¹ ∈ N' := ⟨hcmG0, by
      change Φ (⟨h' * z' * h'⁻¹, hG0n.conj_mem z' hz'G0 h'⟩ * ⟨z', hz'G0⟩⁻¹) = 1
      rw [map_mul, map_inv, show Φ ⟨h' * z' * h'⁻¹, _⟩ = Φ ⟨z', hz'G0⟩ from
        hΦ_conj h' ⟨z', hz'G0⟩, mul_inv_cancel]⟩
    have h1 : rL (h' * z' * h'⁻¹ * z'⁻¹) = 1 := hrL_ker _ hcmN
    simp only [map_mul, map_inv] at h1
    exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h1)
  have hL_comm : ∀ a b : Gal(L/ℚ), a * b = b * a := by
    obtain ⟨γKn, hγKn⟩ := hKn_cyc.exists_generator
    have hrLKn_surj : Function.Surjective rLKn := by
      let inc : KLayer n →ₐ[ℚ] L :=
        { toRingHom :=
            { toFun := fun y => ⟨y.1, hKn_le_L y.2⟩
              map_one' := rfl, map_mul' := fun _ _ => rfl
              map_zero' := rfl, map_add' := fun _ _ => rfl }
          commutes' := fun _ => rfl }
      let _ : Algebra (KLayer n) L := inc.toRingHom.toAlgebra
      have : IsScalarTower ℚ (KLayer n) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
      intro u
      obtain ⟨h, hh⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := KLayer n) L u
      refine ⟨h, AlgEquiv.ext fun y => Subtype.ext ?_⟩
      rw [hrLKn]
      have := congrArg Subtype.val (h.restrictNormal_commutes (KLayer n) y)
      rw [show h.restrictNormal (KLayer n) = u from hh] at this; exact this.symm
    obtain ⟨γ, hγ⟩ := hrLKn_surj γKn
    have hdecomp : ∀ x : Gal(L/ℚ), ∃ (k : ℤ) (z : Gal(L/ℚ)), z ∈ rLKn.ker ∧ x = γ ^ k * z :=
      fun x => by
        rcases hγKn (rLKn x) with ⟨k, hk⟩
        refine ⟨k, (γ ^ k)⁻¹ * x, ?_, (mul_inv_cancel_left _ _).symm⟩
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hγ, show rLKn x = γKn ^ k from
          hk.symm, inv_mul_cancel]
    intro a b
    obtain ⟨i, z₁, hz₁, rfl⟩ := hdecomp a
    obtain ⟨j, z₂, hz₂, rfl⟩ := hdecomp b
    calc γ ^ i * z₁ * (γ ^ j * z₂)
        = γ ^ i * (z₁ * γ ^ j) * z₂ := by simp [mul_assoc]
      _ = γ ^ i * (γ ^ j * z₁) * z₂ := by rw [← hZ_central z₁ (γ ^ j) hz₁]
      _ = (γ ^ i * γ ^ j) * (z₁ * z₂) := by simp [mul_assoc]
      _ = (γ ^ j * γ ^ i) * (z₂ * z₁) := by
          rw [← zpow_add, ← zpow_add, add_comm, hZ_central z₂ z₁ hz₂]
      _ = γ ^ j * (γ ^ i * z₂) * z₁ := by simp [mul_assoc]
      _ = γ ^ j * (z₂ * γ ^ i) * z₁ := by rw [hZ_central z₂ (γ ^ i) hz₂]
      _ = γ ^ j * z₂ * (γ ^ i * z₁) := by simp [mul_assoc]
  let cL : Gal(L/ℚ) := rL cbar
  let t₀ : Gal(L/ℚ) := cL ^ (3 ^ (n + 1))
  have hθL : theta ∈ L :=
    hKn_le_L ((le_sup_left : cmK ≤ KLayer n) (IntermediateField.mem_adjoin_simple_self ℚ theta))
  have hcL_θ : cL ⟨theta, hθL⟩ = -⟨theta, hθL⟩ := Subtype.ext (by
    rw [hrL]; exact hcbar_theta)
  have ht0_θ : t₀ ⟨theta, hθL⟩ = -⟨theta, hθL⟩ := by
    have hodd : ∃ m : ℕ, 3 ^ (n + 1) = 2 * m + 1 :=
      (show Odd 3 from ⟨1, by ring⟩).pow
    rcases hodd with ⟨m, hm⟩
    change (cL ^ (3 ^ (n + 1))) ⟨theta, hθL⟩ = _
    rw [hm]; clear hm
    induction m with
    | zero => simpa using hcL_θ
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, pow_two]
      change (cL ^ (2 * m + 1)) (cL (cL ⟨theta, hθL⟩)) = _
      rw [hcL_θ, map_neg, hcL_θ, neg_neg, ih]
  have ht0_ne : t₀ ≠ 1 := fun h => by
    have h1 : -theta = theta := (congrArg Subtype.val ht0_θ).symm.trans
      (by rw [h]; rfl)
    have h0 : theta = 0 := by linear_combination -h1 / 2
    have := theta_sq; rw [h0] at this; norm_num at this
  have ht0_sq : t₀ ^ 2 = 1 := by
    have : t₀ ^ 2 = (cL ^ (2 * 3 ^ (n + 1))) := by
      simp only [t₀, ← pow_mul, mul_comm _ 2]
    rw [this, ← hfrL, ← card_gal_rat L]
    exact pow_natCard _
  let T₀ : Subgroup Gal(L/ℚ) := Subgroup.zpowers t₀
  have hT0n : T₀.Normal := ⟨fun g hg a => by rw [hL_comm a g, mul_inv_cancel_right]; exact hg⟩
  have hcT0 : Nat.card T₀ = 2 :=
    (Nat.card_zpowers t₀).trans (orderOf_eq_prime ht0_sq ht0_ne)
  let F : IntermediateField ℚ Qbar := (IntermediateField.fixedField T₀).map L.val
  have hF_le_L : F ≤ L := fun _ ⟨y, _, hy⟩ => hy ▸ y.2
  have : FiniteDimensional ℚ F := fd_of_le hF_le_L
  have : Normal ℚ F := @normal_fixedField_map L _ _ T₀ hT0n
  have hfrF : Module.finrank ℚ F = 3 ^ (n + 1) := by
    have hm := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField T₀) L
    have heqF : Module.finrank ℚ (IntermediateField.fixedField T₀) = Module.finrank ℚ F :=
      LinearEquiv.finrank_eq
        (IntermediateField.equivMap (IntermediateField.fixedField T₀) L.val).toLinearEquiv
    rw [heqF, IntermediateField.finrank_fixedField_eq_card, hcT0, hfrL] at hm
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ((mul_comm 2 _).trans hm)
  have hpF : IsPGroup 3 Gal(F/ℚ) :=
    IsPGroup.iff_card.mpr ⟨n + 1, (card_gal_rat F).trans hfrF⟩
  have hF_comm : ∀ a b : Gal(F/ℚ), a * b = b * a := by
    obtain ⟨e⟩ := @gal_fixedField_map_equiv L _ _ T₀ hT0n
    intro a b; apply e.injective
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e a)
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (e b)
    rw [map_mul, map_mul, ← hx, ← hy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hL_comm]
  have hunrF : IsUnramRat F :=
    unram_of_sub_unram_cmK En F hfrF hK_le (hF_le_L.trans hL_le_En) hunrEn
  have hF_ratCyc : F ≤ ratCyclotomicZp 3 := ab_three_unram_le_ratCyc F hF_comm hpF hunrF
  have hKF_eq_L : cmK ⊔ F = L :=
    sup_eq_of_coprime_finrank cmK F L finrank_cmK hfrF hfrL
      (((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by omega)).pow_right (n + 1))
      ((le_sup_left : cmK ≤ KLayer n).trans hKn_le_L) hF_le_L
  have hL_le_Kinf : L ≤ cyclotomicZp 3 cmK := by
    rw [← hKF_eq_L]; exact sup_le le_sup_left (hF_ratCyc.trans le_sup_right)
  have hL_le_Kn : L ≤ KLayer n := by
    rw [← hdisj]; exact le_inf hL_le_En hL_le_Kinf
  have hfr_le : Module.finrank ℚ L ≤ Module.finrank ℚ (KLayer n) :=
    finrank_le_of_le hL_le_Kn
  rw [hfrL, finrank_KLayer n, pow_succ] at hfr_le
  have : 0 < 3 ^ n := pow_pos (by norm_num) n
  nlinarith

private lemma trivial_galAbPlus (x : galAbPlus 3 cmK cmKplus) : x = 1 := by
  classical
  by_contra hx1
  let M := maxProPUnramifiedOutside 3 cmK
  let Kinf := cyclotomicZp 3 cmK
  let G := relGal Kinf M
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  let _ : Normal ℚ cmK := normal_cmK
  let _ : (commutator G).topologicalClosure.Normal :=
    Subgroup.is_normal_topologicalClosure (commutator G)
  obtain ⟨fc, c, hfc_c, hfc_theta, hcCM⟩ := exists_cmLift_KProP
  have hxc : conjGalAb c hcCM.2.2 x.1 = x.1 := by
    have hmem := x.2
    dsimp only [galAbPlus] at hmem
    rw [Subgroup.mem_iInf] at hmem
    have h1 := hmem c
    rw [Subgroup.mem_iInf] at h1
    exact h1 hcCM
  obtain ⟨g, hg_mk⟩ := QuotientGroup.mk_surjective x.1.val
  have hg_not_cl : g ∉ (commutator G).topologicalClosure := fun hcl => hx1 (Subtype.ext (by
    have : x.1.val = 1 := by rw [← hg_mk]; exact (QuotientGroup.eq_one_iff g).mpr hcl
    rcases x with ⟨⟨xv⟩, hxmem⟩; change (⟨xv⟩ : GalAb Kinf M) = ⟨1⟩; exact congrArg GalAb.mk this))
  have hg_plus_cl : g⁻¹ * conjRelGal c hcCM.2.2 g ∈ (commutator G).topologicalClosure := by
    have hv : (conjGalAb c hcCM.2.2 ⟨QuotientGroup.mk g⟩).val = QuotientGroup.mk g := by
      have h1 := congrArg GalAb.val hxc
      have hxe : x.1 = ⟨QuotientGroup.mk g⟩ := by
        cases x1 : x.1 with | mk xv => rw [x1] at hg_mk; exact congrArg GalAb.mk hg_mk.symm
      rwa [hxe] at h1
    have hv' : (QuotientGroup.mk (conjRelGal c hcCM.2.2 g) :
        G ⧸ (commutator G).topologicalClosure) = QuotientGroup.mk g := hv
    exact QuotientGroup.eq.mp hv'.symm
  have hopen : IsOpen ((commutator G).topologicalClosure : Set G)ᶜ :=
    (commutator G).isClosed_topologicalClosure.isOpen_compl
  have hnhds : ((commutator G).topologicalClosure : Set G)ᶜ ∈ nhds g :=
    hopen.mem_nhds hg_not_cl
  have hnhds1 : (fun h : G => g * h) ⁻¹' ((commutator G).topologicalClosure : Set G)ᶜ ∈
      nhds (1 : G) := by
    have hcont : Continuous (fun h : G => g * h) := continuous_const.mul continuous_id
    have hca : ContinuousAt (fun h : G => g * h) 1 := hcont.continuousAt
    exact hca.preimage_mem_nhds (by rwa [mul_one])
  rw [nhds_induced, Filter.mem_comap] at hnhds1
  rcases hnhds1 with ⟨U, hU, hUsub⟩
  have hKrull : ∃ F₀ : IntermediateField ℚ M, FiniteDimensional ℚ F₀ ∧
      (F₀.fixingSubgroup : Set Gal(M/ℚ)) ⊆ U := by
    have hU' : U ∈ (galGroupBasis ℚ M).toFilterBasis.filter := by
      rwa [← GroupFilterBasis.nhds_one_eq (galGroupBasis ℚ M)]
    rcases (FilterBasis.mem_filter_iff (galGroupBasis ℚ M).toFilterBasis).mp hU' with ⟨V, hVb, hVU⟩
    obtain ⟨H, ⟨K, hKfin, hHK⟩, hVH⟩ := hVb
    refine ⟨K, hKfin, fun σ hσ => hVU ?_⟩
    rw [← hVH, ← hHK]; exact hσ
  rcases hKrull with ⟨F₀, hfd₀, hF₀U⟩
  let _ : FiniteDimensional ℚ F₀ := hfd₀
  have hsep : ∀ w ∈ commutator G, ¬ (∀ y : F₀, w.1 y.1 = g.1 y.1) := fun w hw hall => by
    have hfix : g.1⁻¹ * w.1 ∈ F₀.fixingSubgroup := fun y => by
      change g.1⁻¹ (w.1 y.1) = y.1
      rw [hall y]; change (g.1⁻¹ * g.1) y.1 = y.1; rw [inv_mul_cancel]; rfl
    have hmem : g⁻¹ * w ∈ (fun h : G => g * h) ⁻¹' ((commutator G).topologicalClosure : Set G)ᶜ :=
      hUsub (hF₀U hfix)
    simp only [Set.mem_preimage, Set.mem_compl_iff, mul_inv_cancel_left] at hmem
    exact hmem (Subgroup.le_topologicalClosure (commutator G) hw)
  let bF := Module.finBasis ℚ F₀
  have hcov : ∀ s : Finset (Fin (Module.finrank ℚ F₀)),
      ∃ E : IntermediateField cmK Qbar, isGoodPro3Ext E ∧
        ∀ i ∈ s, ((bF i : F₀).1 : Qbar) ∈ E := by
    intro s
    refine Finset.induction_on s ⟨⊥, isGoodPro3Ext_bot, fun _ h => absurd h (by simp)⟩ ?_
    intro i s _ ih
    rcases ih with ⟨E₁, h1, hi1⟩
    rcases (mem_KProP_iff ((bF i : F₀).1 : Qbar)).mp (bF i : F₀).1.2 with ⟨E₂, h2, hi2⟩
    refine ⟨E₁ ⊔ E₂, isGoodPro3Ext_sup h1 h2, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact (le_sup_right : E₂ ≤ E₁ ⊔ E₂) hi2
    · exact (le_sup_left : E₁ ≤ E₁ ⊔ E₂) (hi1 j hjs)
  obtain ⟨E₀, hE₀, hbE₀⟩ := hcov Finset.univ
  have hF₀_le_E₀ : ∀ y : F₀, (y.1 : Qbar) ∈ E₀ := fun y => by
    have hrep := bF.sum_repr y
    have hval : (y.1 : Qbar) = ∑ i,
        algebraMap ℚ Qbar ((bF.repr y) i) * ((bF i : F₀).1 : Qbar) := by
      have := congrArg (fun z : F₀ => (z.1 : Qbar)) hrep.symm
      simpa [Algebra.smul_def] using this
    rw [hval]
    exact E₀.sum_mem fun i _ =>
      E₀.mul_mem (E₀.algebraMap_mem (algebraMap ℚ cmK _)) (hbE₀ i (Finset.mem_univ i))
  obtain ⟨E₀c, hE₀c_set, hE₀c⟩ := qbar_aut_map_goodPro3 fc hE₀
  let E' : IntermediateField cmK Qbar := E₀ ⊔ E₀c
  have hE' : isGoodPro3Ext E' := isGoodPro3Ext_sup hE₀ hE₀c
  have hfdE'K : FiniteDimensional cmK E' := hE'.2.1
  have hfdE'Q : FiniteDimensional ℚ (E'.restrictScalars ℚ) := by
    let _ : FiniteDimensional ℚ cmK := fd_cmK
    let _ : FiniteDimensional cmK E' := hfdE'K
    have : FiniteDimensional ℚ E' := Module.Finite.trans cmK E'
    exact this
  let _ := hfdE'K; let _ := hfdE'Q
  have hfc_fix_cmK : ∀ (f : Qbar →ₐ[ℚ] Qbar), f theta = theta →
      ∀ (F : IntermediateField cmK Qbar), Normal cmK F → ∀ z ∈ F, f z ∈ F := by
    intro f hft F hFn z hz
    have hfK : ∀ x : cmK, f x.1 = x.1 := fun x => by
      have hle : cmK ≤
          { carrier := {w | f w = w}
            add_mem' := fun ha hb => by change f (_ + _) = _; rw [map_add, ha, hb]
            zero_mem' := f.map_zero
            mul_mem' := fun ha hb => by change f (_ * _) = _; rw [map_mul, ha, hb]
            one_mem' := f.map_one
            inv_mem' := fun {_} ha => by change f _⁻¹ = _; rw [map_inv₀, ha]
            algebraMap_mem' := f.commutes } :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hft)
      exact hle x.2
    let fK : Qbar →ₐ[cmK] Qbar := { f.toRingHom with commutes' := hfK }
    let _ : Normal cmK F := hFn
    let _ : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ

    let r' : F →ₐ[cmK] F := fK.restrictNormal' F
    have hcomm : (r' ⟨z, hz⟩ : Qbar) = f z := fK.restrictNormal_commutes F ⟨z, hz⟩
    rw [← hcomm]; exact (r' ⟨z, hz⟩).2
  have hfc_stab_E' : ∀ z ∈ E', fc z ∈ E' := fun z hz => by
    have hle : E' ≤
        { carrier := {w | fc w ∈ E'}
          add_mem' := fun ha hb => by change fc (_ + _) ∈ E'; rw [map_add]; exact E'.add_mem ha hb
          zero_mem' := by change fc 0 ∈ E'; rw [map_zero]; exact E'.zero_mem
          mul_mem' := fun ha hb => by change fc (_ * _) ∈ E'; rw [map_mul]; exact E'.mul_mem ha hb
          one_mem' := by change fc 1 ∈ E'; rw [map_one]; exact E'.one_mem
          inv_mem' := fun {_} ha => by change fc _⁻¹ ∈ E'; rw [map_inv₀]; exact E'.inv_mem ha
          algebraMap_mem' := fun x => by
            change fc x.1 ∈ E'
            have hleK : cmK ≤ cmK.comap fc := by
              rw [cmK, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
              change fc theta ∈ cmK; rw [hfc_theta]
              exact cmK.neg_mem (IntermediateField.mem_adjoin_simple_self ℚ theta)
            exact E'.algebraMap_mem ⟨fc x.1, hleK x.2⟩ } :=
      sup_le
        (fun w hw => (le_sup_right : E₀c ≤ E') (show fc w ∈ (E₀c : Set Qbar) from
          hE₀c_set.symm ▸ ⟨w, hw, rfl⟩))
        (fun w hw => by
          have hw' : w ∈ fc '' (E₀ : Set Qbar) := hE₀c_set ▸ hw
          rcases hw' with ⟨v, hv, rfl⟩
          have h2 : (fc.comp fc) theta = theta := by
            change fc (fc theta) = theta; rw [hfc_theta, map_neg, hfc_theta, neg_neg]
          exact (le_sup_left : E₀ ≤ E') (hfc_fix_cmK (fc.comp fc) h2 E₀ hE₀.2.2.1 v hv))
    exact hle hz
  have hnormE'Q : Normal ℚ (E'.restrictScalars ℚ) :=
    normal_of_qbar_stable (E'.restrictScalars ℚ) fun f z hz => by
      have hft2 : (f theta) ^ 2 = theta ^ 2 := by
        rw [← map_pow, theta_sq, map_neg, map_ofNat]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hft2 with hpos | hneg
      · exact hfc_fix_cmK f hpos E' hE'.2.2.1 z hz
      · let fcE' : (E'.restrictScalars ℚ) →ₐ[ℚ] (E'.restrictScalars ℚ) :=
          { toRingHom :=
              { toFun := fun w => ⟨fc w.1, hfc_stab_E' w.1 w.2⟩
                map_one' := Subtype.ext fc.map_one, map_mul' := fun a b =>
                  Subtype.ext (fc.map_mul a b)
                map_zero' := Subtype.ext fc.map_zero, map_add' := fun a b =>
                  Subtype.ext (fc.map_add a b) }
            commutes' := fun q => Subtype.ext (fc.commutes q) }
        have hsurj : Function.Surjective fcE' :=
          LinearMap.injective_iff_surjective.mp (show Function.Injective fcE'.toLinearMap from
            fcE'.injective)
        obtain ⟨w, hw⟩ := hsurj ⟨z, hz⟩
        have hzw : fc w.1 = z := congrArg Subtype.val hw
        rw [← hzw]
        have hcompθ : (f.comp fc) theta = theta := by
          change f (fc theta) = theta; rw [hfc_theta, map_neg, hneg, neg_neg]
        exact hfc_fix_cmK (f.comp fc) hcompθ E' hE'.2.2.1 w.1 w.2
  let I' : IntermediateField ℚ Qbar := (E'.restrictScalars ℚ) ⊓ Kinf
  have : FiniteDimensional ℚ I' := fd_of_le inf_le_left
  obtain ⟨n, hn⟩ := directed_union_mem_of_fd KLayer
    (fun i j => ⟨max i j, KLayer_mono (le_max_left i j), KLayer_mono (le_max_right i j)⟩)
    (inf_le_right.trans Kinf_eq_iSup_KLayer.le : I' ≤ ⨆ k, KLayer k)
  let _ : Normal ℚ (E'.restrictScalars ℚ) := hnormE'Q
  let _ : FiniteDimensional ℚ (KLayer n) := fd_KLayer n
  let _ : Normal ℚ (KLayer n) := normal_KLayer n
  let En : IntermediateField ℚ Qbar := (E'.restrictScalars ℚ) ⊔ KLayer n
  have : FiniteDimensional ℚ En := fd_sup (E'.restrictScalars ℚ) (KLayer n)
  have : Normal ℚ En :=
    normal_sup_of_normal (E'.restrictScalars ℚ) (KLayer n) hnormE'Q (normal_KLayer n)
  have hKn_le : KLayer n ≤ En := le_sup_right
  have hEn_good : isGoodPro3Ext
      (IntermediateField.extendScalars ((le_sup_left : cmK ≤ KLayer n).trans hKn_le)) := by
    let E'' := E' ⊔ IntermediateField.extendScalars (le_sup_left : cmK ≤ KLayer n)
    have hgood : isGoodPro3Ext E'' := isGoodPro3Ext_sup hE' (isGoodPro3Ext_KLayer n)
    have heq : IntermediateField.extendScalars ((le_sup_left : cmK ≤ KLayer n).trans hKn_le) =
        E'' := by
      apply le_antisymm
      · intro z hz
        have hle : En ≤ E''.restrictScalars ℚ := sup_le
          (le_sup_left : E' ≤ E'')
          (le_sup_right : IntermediateField.extendScalars (le_sup_left : cmK ≤ KLayer n) ≤ E'')
        exact hle hz
      · exact sup_le (fun z hz => (le_sup_left : E'.restrictScalars ℚ ≤ En) hz)
          (fun z hz => (le_sup_right : KLayer n ≤ En) hz)
    rwa [heq]
  have hEn_le : En ≤ M := fun z hz =>
    (mem_KProP_iff z).mpr ⟨_, hEn_good, hz⟩
  have hKinf_eq : Kinf = ⨆ k, KLayer k := Kinf_eq_iSup_KLayer
  have hKn_le_Kinf : ∀ k : ℕ, KLayer k ≤ Kinf := fun k => by
    rw [hKinf_eq]; exact le_iSup KLayer k
  have hdisj : En ⊓ Kinf = KLayer n := by
    refine le_antisymm ?_ (le_inf hKn_le (hKn_le_Kinf n))
    intro x ⟨hxEn, hxKinf⟩
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, x ∈ KLayer m₀ := by
      have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({x} : Set Qbar)) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
      have hxsup : x ∈ ⨆ k, KLayer k := by rwa [← hKinf_eq]
      obtain ⟨k, hk⟩ := directed_union_mem_of_fd KLayer
        (fun i j => ⟨max i j, KLayer_mono (le_max_left i j), KLayer_mono (le_max_right i j)⟩)
        (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxsup))
      exact ⟨k, hk (IntermediateField.mem_adjoin_simple_self ℚ x)⟩
    let m := max n m₀
    have hnm : n ≤ m := le_max_left n m₀
    have hxKm : x ∈ KLayer m := KLayer_mono (le_max_right n m₀) hm₀
    let _ : FiniteDimensional ℚ (KLayer m) := fd_KLayer m
    let _ : Normal ℚ (KLayer m) := normal_KLayer m
    let W : IntermediateField ℚ Qbar := (E'.restrictScalars ℚ) ⊔ KLayer m
    have : FiniteDimensional ℚ W := fd_sup (E'.restrictScalars ℚ) (KLayer m)
    have : Normal ℚ W :=
      normal_sup_of_normal (E'.restrictScalars ℚ) (KLayer m) hnormE'Q (normal_KLayer m)
    have hEn_W : En ≤ W := sup_le le_sup_left ((KLayer_mono hnm).trans le_sup_right)
    let subW : ∀ (A : IntermediateField ℚ Qbar), A ≤ W → IntermediateField ℚ W := fun A hA =>
      { carrier := {w | w.1 ∈ A}
        add_mem' := fun ha hb => A.add_mem ha hb, zero_mem' := A.zero_mem
        mul_mem' := fun ha hb => A.mul_mem ha hb, one_mem' := A.one_mem
        inv_mem' := fun {_} ha => A.inv_mem ha, algebraMap_mem' := fun q => A.algebraMap_mem q }
    let HE' := (subW (E'.restrictScalars ℚ) le_sup_left).fixingSubgroup
    let HKn := (subW (KLayer n) ((KLayer_mono hnm).trans le_sup_right)).fixingSubgroup
    let HKm := (subW (KLayer m) le_sup_right).fixingSubgroup
    have hHKm_le : HKm ≤ HKn := fun g hg ⟨w, hw⟩ => hg ⟨w, KLayer_mono hnm hw⟩
    have hHKn_le_sup : HKn ≤ HE' ⊔ HKm := by
      have hff : IntermediateField.fixedField (HE' ⊔ HKm) ≤
          subW (KLayer n) ((KLayer_mono hnm).trans le_sup_right) := fun w hw => by
        have : IsGalois ℚ W := isGalois_of_normal
        have hw1 : w.1 ∈ E'.restrictScalars ℚ := by
          have h1 : w ∈ IntermediateField.fixedField HE' :=
            fun ⟨g, hg⟩ => hw ⟨g, Subgroup.mem_sup_left hg⟩
          rwa [IsGalois.fixedField_fixingSubgroup] at h1
        have hw2 : w.1 ∈ KLayer m := by
          have h2 : w ∈ IntermediateField.fixedField HKm :=
            fun ⟨g, hg⟩ => hw ⟨g, Subgroup.mem_sup_right hg⟩
          rwa [IsGalois.fixedField_fixingSubgroup] at h2
        exact hn ⟨hw1, hKn_le_Kinf m hw2⟩
      intro g hg
      have : g ∈ (IntermediateField.fixedField (HE' ⊔ HKm)).fixingSubgroup :=
        fun ⟨w, hw⟩ => hg ⟨w, hff hw⟩
      rwa [IntermediateField.fixingSubgroup_fixedField] at this
    have hxfix : (⟨x, hEn_W hxEn⟩ : W) ∈ IntermediateField.fixedField HKn := fun ⟨g, hg⟩ => by
      have hmod : (HE' ⊓ HKn) ⊔ HKm = HKn := by
        refine le_antisymm (sup_le inf_le_right hHKm_le) fun a ha => ?_
        have hasup : a ∈ HE' ⊔ HKm := hHKn_le_sup ha
        have hHE'n : HE'.Normal := by
          obtain ⟨r, hr⟩ := restrict_gal_of_le (le_sup_left : E'.restrictScalars ℚ ≤ W)
          have : HE' = r.ker := by
            ext u; rw [MonoidHom.mem_ker]; constructor
            · intro hu; ext y; rw [hr]
              exact congrArg Subtype.val (hu ⟨⟨y.1, (le_sup_left : E'.restrictScalars ℚ ≤ W) y.2⟩,
                y.2⟩)
            · intro hu ⟨v, hv⟩; apply Subtype.ext
              change (u ⟨v.1, v.2⟩ : Qbar) = v.1
              have h1 := congrArg Subtype.val (AlgEquiv.congr_fun hu ⟨v.1, hv⟩)
              rw [hr] at h1; exact h1
          rw [this]; infer_instance
        rcases mem_mul_of_mem_sup_normal hHE'n hasup with ⟨u, hu, v, hv, rfl⟩
        have huKn : u ∈ HKn := by
          have : u = (u * v) * v⁻¹ := by group
          rw [this]; exact HKn.mul_mem ha (HKn.inv_mem (hHKm_le hv))
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨hu, huKn⟩) (Subgroup.mem_sup_right hv)
      rw [← hmod] at hg
      have hx_sub : (⟨x, hEn_W hxEn⟩ : W) ∈ IntermediateField.fixedField ((HE' ⊓ HKn) ⊔ HKm) := by
        rintro ⟨a, ha⟩
        change a ⟨x, hEn_W hxEn⟩ = ⟨x, hEn_W hxEn⟩
        have hsub : (HE' ⊓ HKn) ⊔ HKm ≤
            { carrier := {b : Gal(W/ℚ) | b ⟨x, hEn_W hxEn⟩ = ⟨x, hEn_W hxEn⟩}
              one_mem' := rfl
              mul_mem' := fun {b₁ b₂} h1 h2 => by change b₁ (b₂ _) = _; rw [h2, h1]
              inv_mem' := fun {b} h1 => b.injective (by
                change (b * b⁻¹) _ = _; rw [mul_inv_cancel, h1]; rfl) } :=
          sup_le
            (fun b ⟨hb1, hb2⟩ => by
              have hfixEn : En ≤
                  { carrier := {w | ∃ hw : w ∈ W, b ⟨w, hw⟩ = ⟨w, hw⟩}
                    add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨W.add_mem ha hb, by
                      change b (⟨_, ha⟩ + ⟨_, hb⟩) = _; rw [map_add, ea, eb]; rfl⟩
                    zero_mem' := ⟨W.zero_mem, by change b 0 = 0; simp⟩
                    mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨W.mul_mem ha hb, by
                      change b (⟨_, ha⟩ * ⟨_, hb⟩) = _; rw [map_mul, ea, eb]; rfl⟩
                    one_mem' := ⟨W.one_mem, by change b 1 = 1; simp⟩
                    inv_mem' := fun {z} ⟨ha, ea⟩ => ⟨W.inv_mem ha, by
                      let v : W := ⟨z, ha⟩; exact (map_inv₀ b v).trans (congrArg Inv.inv ea)⟩
                    algebraMap_mem' := fun q => ⟨W.algebraMap_mem q, b.commutes q⟩ } :=
                sup_le
                  (fun z hz =>
                    ⟨(le_sup_left : E'.restrictScalars ℚ ≤ W) hz, hb1 ⟨⟨z,
                    (le_sup_left : E'.restrictScalars ℚ ≤ W) hz⟩, hz⟩⟩)
                  (fun z hz => ⟨((KLayer_mono hnm).trans (le_sup_right : KLayer m ≤ W)) hz,
                    hb2 ⟨⟨z, _⟩, hz⟩⟩)
              exact (hfixEn hxEn).2)
            (fun b hb => hb ⟨⟨x, hEn_W hxEn⟩, hxKm⟩)
        exact hsub ha
      exact hx_sub ⟨g, hg⟩
    have : IsGalois ℚ W := isGalois_of_normal; rwa [IsGalois.fixedField_fixingSubgroup] at hxfix
  obtain ⟨rEn, hrEn⟩ := restrict_gal_of_le hEn_le
  let G0 : Subgroup Gal(En/ℚ) :=
    { carrier := {h | ∀ y : KLayer n, h ⟨y.1, hKn_le y.2⟩ = ⟨y.1, hKn_le y.2⟩}
      one_mem' := fun _ => rfl
      mul_mem' := fun {h₁ h₂} ha hb y => by change h₁ (h₂ _) = _; rw [hb y, ha y]
      inv_mem' := fun {h} ha y => h.injective (by
        change (h * h⁻¹) _ = _; rw [mul_inv_cancel, ha y]; rfl) }
  have hG0n : G0.Normal := by
    obtain ⟨rKn, hrKn⟩ := restrict_gal_of_le hKn_le
    have : G0 = rKn.ker := by
      ext h; rw [MonoidHom.mem_ker]; constructor
      · intro hh; ext y; rw [hrKn]; exact congrArg Subtype.val (hh y)
      · intro hh y; apply Subtype.ext
        change (h ⟨y.1, hKn_le y.2⟩ : Qbar) = y.1
        have h1 := congrArg Subtype.val (AlgEquiv.congr_fun hh y)
        rw [hrKn] at h1; exact h1
    rw [this]; infer_instance
  let res : G →* G0 :=
    { toFun := fun σ => ⟨rEn σ.1, fun y => Subtype.ext (by
        rw [hrEn]
        exact congrArg Subtype.val (σ.2 ⟨y.1, hEn_le (hKn_le y.2)⟩
          (hKn_le_Kinf n y.2)))⟩
      map_one' := Subtype.ext (map_one rEn)
      map_mul' := fun σ₁ σ₂ => Subtype.ext (map_mul rEn σ₁.1 σ₂.1) }
  have hres_surj : Function.Surjective res := fun u => by
    obtain ⟨σ, hσ⟩ := extend_relGal_from_disjoint_layer En n hKn_le hEn_le hdisj u.1 u.2
    exact ⟨σ, Subtype.ext (AlgEquiv.ext fun y => Subtype.ext ((hrEn σ.1 y).trans (hσ y)))⟩
  let π : G →* Abelianization G0 := (Abelianization.of (G := G0)).comp res
  have hker_cl : (commutator G).topologicalClosure ≤ π.ker := by
    have hker_open : IsOpen (π.ker : Set G) := by
      let EnM : IntermediateField ℚ M :=
        { carrier := {z | z.1 ∈ En}
          add_mem' := fun ha hb => En.add_mem ha hb, zero_mem' := En.zero_mem
          mul_mem' := fun ha hb => En.mul_mem ha hb, one_mem' := En.one_mem
          inv_mem' := fun {_} ha => En.inv_mem ha, algebraMap_mem' := fun q =>
            En.algebraMap_mem q }
      have : FiniteDimensional ℚ EnM := by
        let e : En ≃ₐ[ℚ] EnM :=
          { toFun := fun y => ⟨⟨y.1, hEn_le y.2⟩, y.2⟩, invFun := fun y => ⟨y.1, y.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
        exact Module.Finite.equiv e.toLinearEquiv
      have hHo : IsOpen (EnM.fixingSubgroup : Set Gal(M/ℚ)) :=
        EnM.fixingSubgroup_isOpen
      rw [isOpen_iff_mem_nhds]
      intro σ hσ
      have hsub : (fun τ : G => τ.1) ⁻¹' ((fun a =>
        σ.1⁻¹ * a) ⁻¹' (EnM.fixingSubgroup : Set Gal(M/ℚ))) ⊆
          (π.ker : Set G) := fun τ hτ => by
        have hreq : res τ = res σ := Subtype.ext (AlgEquiv.ext fun y => Subtype.ext (by
          change ((rEn τ.1) y : Qbar) = ((rEn σ.1) y : Qbar)
          rw [hrEn, hrEn]
          have hf := hτ ⟨⟨y.1, hEn_le y.2⟩, y.2⟩
          change σ.1⁻¹ (τ.1 ⟨y.1, hEn_le y.2⟩) = ⟨y.1, hEn_le y.2⟩ at hf
          have h1 := congrArg σ.1 hf
          change (σ.1 * σ.1⁻¹) (τ.1 ⟨y.1, hEn_le y.2⟩) = σ.1 ⟨y.1, hEn_le y.2⟩ at h1
          rw [mul_inv_cancel] at h1
          exact congrArg Subtype.val h1))
        change Abelianization.of (res τ) = 1
        rw [hreq]; exact hσ
      exact Filter.mem_of_superset
        (((continuous_const.mul continuous_id).isOpen_preimage _ hHo).preimage
          continuous_subtype_val |>.mem_nhds (fun _ => by
            change (σ.1⁻¹ * σ.1) _ = _; rw [inv_mul_cancel]; rfl))
        hsub
    have hker_cl' : IsClosed (π.ker : Set G) := π.ker.isClosed_of_isOpen hker_open
    exact hker_cl'.closure_subset_iff.mpr fun w hw =>
      Abelianization.commutator_subset_ker π hw
  have hπg_ne : Abelianization.of (res g) ≠ 1 := fun h1 => by
    have hcomm0 : res g ∈ commutator G0 := by
      rwa [← Abelianization.ker_of (G := G0), MonoidHom.mem_ker]
    have hmap_comm : (commutator G).map res = commutator G0 := by
      have : Subgroup.map res (⊤ : Subgroup G) = ⊤ :=
        eq_top_iff.mpr fun u _ => by obtain ⟨σ, rfl⟩ := hres_surj u; exact ⟨σ, trivial, rfl⟩
      rw [commutator_def, commutator_def, Subgroup.map_commutator, this]
    rw [← hmap_comm] at hcomm0
    rcases hcomm0 with ⟨w, hw, hwg⟩
    refine hsep w hw fun y => Subtype.ext ?_
    have hyEn : (y.1 : Qbar) ∈ En :=
      (le_sup_left : E'.restrictScalars ℚ ≤ En) ((le_sup_left : E₀ ≤ E') (hF₀_le_E₀ y))
    have := congrArg Subtype.val (AlgEquiv.congr_fun (congrArg Subtype.val hwg) ⟨(y.1 : Qbar),
      hyEn⟩)
    change ((rEn w.1) ⟨(y.1 : Qbar), hyEn⟩ : Qbar) = ((rEn g.1) ⟨(y.1 : Qbar),
      hyEn⟩ : Qbar) at this
    rw [hrEn, hrEn] at this; exact this
  let cbar : Gal(En/ℚ) := rEn c
  have hπg_plus : Abelianization.of
      (⟨cbar * (res g).1 * cbar⁻¹, hG0n.conj_mem (res g).1 (res g).2 cbar⟩ : G0) =
      Abelianization.of (res g) := by
    have heq : (⟨cbar * (res g).1 * cbar⁻¹, hG0n.conj_mem (res g).1 (res g).2 cbar⟩ : G0) =
        res (conjRelGal c hcCM.2.2 g) := Subtype.ext (by
      change rEn c * rEn g.1 * (rEn c)⁻¹ = rEn (c * g.1 * c⁻¹)
      rw [map_mul, map_mul, map_inv])
    rw [heq]
    have hk : π (g⁻¹ * conjRelGal c hcCM.2.2 g) = 1 := hker_cl hg_plus_cl
    rw [map_mul, map_inv] at hk
    exact (inv_mul_eq_one.mp hk).symm
  exact finite_layer_descent_contradiction En n hKn_le hdisj hEn_good.1 hEn_good.2.2.2 cbar
    (by rw [hrEn, hfc_c]; exact hfc_theta)
    (fun z => by
      rw [hrEn]
      have hzQ : z.1 ∈ cyclotomicZp 3 cmKplus := by
        change z.1 ∈ (⊥ : IntermediateField ℚ Qbar) ⊔ ratCyclotomicZp 3
        rw [bot_sup_eq (ratCyclotomicZp 3)]; exact QField_le_ratCyc n z.2
      exact congrArg Subtype.val (hcCM.1 ⟨z.1, hEn_le (hKn_le ((le_sup_right : QField n ≤
        KLayer n) z.2))⟩ hzQ))
    G0 (fun _ => Iff.rfl) hG0n (res g) hπg_ne hπg_plus

private lemma trivial_rhs (φ : tateTwistNegOne 3 (galAbPlus 3 cmK cmKplus)) : φ = 1 :=
  Subtype.ext (funext fun t => trivial_galAbPlus (φ.1 t))

private lemma disproof_main : ¬ (∀ p : ℕ, p.Prime → 2 < p →
    ∀ (K Kplus : IntermediateField ℚ Qbar)
      [FiniteDimensional ℚ K] [FiniteDimensional ℚ Kplus],
      IsCMFieldPair K Kplus →
      Nonempty
        (pontryaginDual (galoisH1Minus p K Kplus) ≃ₜ*
          tateTwistNegOne p (galAbPlus p K Kplus))) := by
  intro hmain
  let _ : FiniteDimensional ℚ cmK := fd_cmK
  obtain ⟨e⟩ := hmain 3 Nat.prime_three (by norm_num) cmK cmKplus cm_pair_holds
  obtain ⟨φ₁, φ₂, hne⟩ := nontrivial_dual_H1Minus
  exact hne (e.injective ((trivial_rhs (e φ₁)).trans (trivial_rhs (e φ₂)).symm))

end OMA.P_mo_496781

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496781.main) :=
  OMA.P_mo_496781.disproof_main
