import OMAStatements.S_mo_130401

/-!
# Simplicity of automorphism groups of algebraically closed field extensions

The field-theoretic step extracts a common slope from algebraically dependent
pairs. The remaining normal-generation arguments use stationary independence
in countable relative transcendence degree and an uncountable back-and-forth.

The problem is from https://mathoverflow.net/questions/130401. Background is
Lascar (https://doi.org/10.1017/CBO9780511629174.006), Evans, Ghadernezhad and
Tent (https://arxiv.org/abs/1312.3430), and Blossier, Chatzidakis, Hardouin
and Martin-Pizarro (https://doi.org/10.2140/pjm.2025.335.287).
-/

namespace OMA.R_mo_130401_R1

open Function Set Cardinal

/-- Any prescribed bijection between two transcendence bases extends to an automorphism. -/
theorem extend_basis_bijection {k K ι : Type} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] {x y : ι → K} (hx : IsTranscendenceBasis k x)
    (hy : IsTranscendenceBasis k y) : ∃ g : K ≃ₐ[k] K, ∀ i, g (x i) = y i := by
  let X := IntermediateField.adjoin k (range x)
  let Y := IntermediateField.adjoin k (range y)
  let e : X ≃ₐ[k] Y := hx.1.aevalEquivField.symm.trans hy.1.aevalEquivField
  have : Module.IsTorsionFree X K := .of_smul_eq_zero fun r a h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr => (algebraMap X K).injective (by simpa using hr)) id
  have : Module.IsTorsionFree Y K := .of_smul_eq_zero fun r a h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr => (algebraMap Y K).injective (by simpa using hr)) id
  have : IsAlgClosure X K := ⟨inferInstance, hx.isAlgebraic_field⟩
  have : IsAlgClosure Y K := ⟨inferInstance, hy.isAlgebraic_field⟩
  let f : K ≃+* K := IsAlgClosure.equivOfEquiv K K e.toRingEquiv
  let g : K ≃ₐ[k] K :=
    { f with
      commutes' := fun a => by
        change f (algebraMap X K (algebraMap k X a)) = algebraMap Y K (algebraMap k Y a)
        dsimp only [f]
        rw [IsAlgClosure.equivOfEquiv_algebraMap]
        exact congrArg (algebraMap Y K) (e.commutes a) }
  refine ⟨g, fun i => ?_⟩
  let z := algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (MvPolynomial.X i)
  have hxz : ((hx.1.aevalEquivField z : X) : K) = x i := by
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  have hyz : ((hy.1.aevalEquivField z : Y) : K) = y i := by
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  rw [← hxz, ← hyz]
  change f (algebraMap X K (hx.1.aevalEquivField z)) =
    algebraMap Y K (hy.1.aevalEquivField z)
  dsimp only [f]
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  change algebraMap Y K (hy.1.aevalEquivField
    (hx.1.aevalEquivField.symm (hx.1.aevalEquivField z))) =
      algebraMap Y K (hy.1.aevalEquivField z)
  rw [AlgEquiv.symm_apply_apply]

/-- The automorphism group is transitive on elements transcendental over the base. -/
theorem exists_algEquiv_apply_of_transcendental {k K : Type} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] {a b : K} (ha : Transcendental k a)
    (hb : Transcendental k b) : ∃ g : K ≃ₐ[k] K, g a = b := by
  classical
  have hs : AlgebraicIndepOn k id ({a} : Set K) :=
    (algebraicIndependent_singleton_iff (R := k) (x := fun x : ({a} : Set K) => (x : K)) ⟨a, rfl⟩).2 ha
  have ht : AlgebraicIndepOn k id ({b} : Set K) :=
    (algebraicIndependent_singleton_iff (R := k) (x := fun x : ({b} : Set K) => (x : K)) ⟨b, rfl⟩).2 hb
  obtain ⟨S, hS, hSb⟩ := exists_isTranscendenceBasis_superset hs
  obtain ⟨T, hT, hTb⟩ := exists_isTranscendenceBasis_superset ht
  let aS : S := ⟨a, hS (mem_singleton a)⟩
  let bT : T := ⟨b, hT (mem_singleton b)⟩
  have hc : #S = #T := hSb.cardinalMk_eq_trdeg.trans hTb.cardinalMk_eq_trdeg.symm
  let e : S ≃ T := Cardinal.eq.mp hc |>.some
  let e' := e.trans (Equiv.swap (e aS) bT)
  obtain ⟨g, hg⟩ := extend_basis_bijection hSb (hTb.comp_equiv e')
  refine ⟨g, (hg aS).trans ?_⟩
  change ((Equiv.swap (e aS) bT (e aS) : T) : K) = b
  simp [bT]

/-- Even positive transcendence degree suffices for the nontriviality condition in simplicity. -/
theorem automorphism_nontrivial_of_trdeg_pos {k K : Type} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] (h : 0 < Algebra.trdeg k K) :
    Nontrivial (K ≃ₐ[k] K) := by
  have := trdeg_ne_zero_iff.mp h.ne'
  obtain ⟨a, ha⟩ := Algebra.Transcendental.transcendental (R := k) (A := K)
  have hb : Transcendental k (a + 1) := by
    intro hAlg
    exact ha (by simpa using ((isAlgebraic_iff_isIntegral.mp hAlg).sub
      (isIntegral_one : IsIntegral k (1 : K))).isAlgebraic)
  obtain ⟨g, hg⟩ := exists_algEquiv_apply_of_transcendental ha hb
  refine ⟨⟨g, 1, fun he => ?_⟩⟩
  have : a + 1 = a := hg.symm.trans (congrArg (fun f : K ≃ₐ[k] K => f a) he)
  exact (one_ne_zero : (1 : K) ≠ 0) (add_left_cancel (this.trans (add_zero a).symm))



/-- An extension of infinite transcendence degree stays transcendental after adjoining
finitely many elements to the base. -/
private theorem infinite_trdeg_over_adjoin {D K : Type} [Field D] [Field K] [Algebra D K]
    (h : ℵ₀ ≤ Algebra.trdeg D K) (s : Finset K) :
    ℵ₀ ≤ Algebra.trdeg (IntermediateField.adjoin D (s : Set K)) K := by
  let E := IntermediateField.adjoin D (s : Set K)
  have hE : Algebra.EssFiniteType D E :=
    IntermediateField.essFiniteType_iff.mpr ⟨s, rfl⟩
  have hsmall : Algebra.trdeg D E < ℵ₀ := (finTrdeg_iff_trdeg (K := D) (L := E)).mp inferInstance
  by_contra! hafter
  rw [← trdeg_add_eq (A := K) D E] at h
  exact (Cardinal.add_lt_aleph0 hsmall hafter).not_ge h

/-- A field automorphism which agrees with one slope modulo an intermediate field on
transcendental elements is the identity when the remaining transcendence degree is infinite. -/
theorem eq_one_of_affine_on_generics {k K : Type} [Field k] [Field K] [Algebra k K]
    (D : IntermediateField k K) (hD : ℵ₀ ≤ Algebra.trdeg D K) (g : K ≃ₐ[k] K)
    (m : D) (h : ∀ a : K, Transcendental D a → g a - (m : K) * a ∈ D) : g = 1 := by
  classical
  have pick (a : K) : ∃ x : K, Transcendental (IntermediateField.adjoin D {a}) x := by
    have hd : ℵ₀ ≤ Algebra.trdeg (IntermediateField.adjoin D {a}) K := by
      have hp := infinite_trdeg_over_adjoin hD ({a} : Finset K)
      rw [show (({a} : Finset K) : Set K) = {a} from Finset.coe_singleton a] at hp
      exact hp
    have := trdeg_ne_zero_iff.mp (Cardinal.aleph0_pos.trans_le hd).ne'
    exact Algebra.Transcendental.transcendental
  have all (a : K) : g a - (m : K) * a ∈ D := by
    let E := IntermediateField.adjoin D {a}
    obtain ⟨x, hx⟩ := pick a
    have haE : a ∈ E := IntermediateField.mem_adjoin_of_mem _ (mem_singleton a)
    have hy : Transcendental E (x + a) := by
      intro hy
      have ha' : IsAlgebraic E a := isAlgebraic_algebraMap (A := K) (⟨a, haE⟩ : E)
      exact hx (by simpa using (hy.isIntegral.sub ha'.isIntegral).isAlgebraic)
    have hm := D.sub_mem (h (x + a) (hy.of_tower_top D)) (h x (hx.of_tower_top D))
    convert hm using 1
    rw [map_add]
    ring
  have hm : (m : K) ≠ 0 := by
    obtain ⟨x, hx⟩ := pick 0
    intro hm
    have hg : x ∈ D := by simpa [hm] using all (g.symm x)
    exact hx.of_tower_top D (isAlgebraic_algebraMap (A := K) (⟨x, hg⟩ : D))
  ext a
  change g a = a
  by_contra hne
  let E := IntermediateField.adjoin D {a}
  obtain ⟨x, hx⟩ := pick a
  have hincl : ∀ {z : K}, z ∈ D → z ∈ E := fun {z} hz =>
    E.algebraMap_mem (⟨z, hz⟩ : D)
  have haE : a ∈ E := IntermediateField.mem_adjoin_of_mem _ (mem_singleton a)
  have hmE : (m : K) ∈ E := hincl m.property
  have hgE : g a ∈ E := by
    simpa using E.add_mem (hincl (all a)) (E.mul_mem hmE haE)
  have hcoeff : (m : K) * (g a - a) ∈ E := E.mul_mem hmE (E.sub_mem hgE haE)
  have hprod : (m : K) * (g a - a) * x ∈ E := by
    have hh := E.sub_mem (hincl (all (a * x))) (E.mul_mem hgE (hincl (all x)))
    convert hh using 1
    rw [map_mul]
    ring
  have hxE : x ∈ E := by
    have heq : (m : K) * (g a - a) ≠ 0 := mul_ne_zero hm (sub_ne_zero.mpr hne)
    simpa [heq] using E.div_mem hprod hcoeff
  exact hx (isAlgebraic_algebraMap (A := K) (⟨x, hxE⟩ : E))

/-- The field-geometric step. Dependence of every pair forces one affine slope
on the transcendental points, with intercepts in the intermediate field. -/
def H1 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K]
    (D : IntermediateField k K), IsAlgClosed D → ℵ₀ ≤ Algebra.trdeg D K →
    ∀ g : K ≃ₐ[k] K, (∀ a : K, ¬ AlgebraicIndependent D ![a, g a]) →
      ∃ m : D, ∀ a : K, Transcendental D a → g a - (m : K) * a ∈ D

/-- Normal generation in countable relative transcendence degree. The base field
may have arbitrary cardinality. -/
def H2 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K],
    Algebra.trdeg k K = ℵ₀ → ∀ g : K ≃ₐ[k] K, (∀ D : IntermediateField k K, IsAlgClosed D → ℵ₀ ≤ Algebra.trdeg D K →
      ∃ a : K, AlgebraicIndependent D ![a, g a]) →
      Subgroup.normalClosure ({g} : Set (K ≃ₐ[k] K)) = ⊤

/-- Normal generation in uncountable relative transcendence degree. -/
def H3 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K],
    ℵ₀ < Algebra.trdeg k K → ∀ g : K ≃ₐ[k] K, (∀ D : IntermediateField k K, IsAlgClosed D → ℵ₀ ≤ Algebra.trdeg D K →
      ∃ a : K, AlgebraicIndependent D ![a, g a]) →
      Subgroup.normalClosure ({g} : Set (K ≃ₐ[k] K)) = ⊤

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_130401.main := by
  intro h1 h2 h3 k K _ _ _ _ _ h
  have := automorphism_nontrivial_of_trdeg_pos (Cardinal.aleph0_pos.trans_le h)
  constructor
  intro N hN
  classical
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨g, hgN, hg1⟩ : ∃ g, g ∈ N ∧ g ≠ 1 := by
    by_contra! hn
    apply hbot
    rwa [Subgroup.eq_bot_iff_forall]
  have hmove : ∀ D : IntermediateField k K, IsAlgClosed D → ℵ₀ ≤ Algebra.trdeg D K →
      ∃ a : K, AlgebraicIndependent D ![a, g a] := by
    intro D hDc hD
    by_contra! hb
    obtain ⟨m, hm⟩ := h1 k K D hDc hD g hb
    exact hg1 (eq_one_of_affine_on_generics D hD g m hm)
  have hgen : Subgroup.normalClosure ({g} : Set (K ≃ₐ[k] K)) = ⊤ := by
    rcases h.eq_or_lt with heq | hlt
    · exact h2 k K heq.symm g hmove
    · exact h3 k K hlt g hmove
  exact top_le_iff.mp (hgen ▸ Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hgN))

end OMA.R_mo_130401_R1
