import OMAStatements.S_arxiv_2206_05572

-- Credit: @dynamicwebpaige
-- Reduction arxiv-2206.05572.R1 of Bezerra, Gondim, Ilardi, and Zappala, Conjecture 2.6
-- (minimality of Perazzo Hilbert vectors in Macaulay inverse systems).
--
-- Unconditional universe descent from Type u to Type 0:
--   For any field K in Type u of characteristic 0 and any polynomial F in MvPolynomial (Fin r) K,
--   we construct a finitely generated field L in Type 0 (the fraction field of the quotient of
--   Z[X_1, ..., X_s] by the kernel of evaluation at the nonzero coefficients of F) together with
--   a ring homomorphism psi : L ->+* K and a polynomial F0 over L with MvPolynomial.map psi F0 = F.
--   We prove that every derivative rank is invariant under field extension via a left-inverse
--   matrix argument, transferring all hypotheses and conclusions to L in Type 0.
--
-- Case split over Type 0 along the generalized Perazzo condition:
--   H1: forms F admitting N = (m + d - 2).choose (d - 1) variables in which all second partial
--       derivatives vanish (covering all Perazzo forms sum u_a M_a(x) + Q(x));
--   H2: forms F admitting no such set of N variables (the non-Perazzo open core).

namespace OMA.R_arxiv_2206_05572_R1

section UniverseDescent

universe u v

private lemma foldl_pderiv_map {L : Type u} {K : Type v} [CommSemiring L] [CommSemiring K]
    {r : ℕ} (ψ : L →+* K) (F₀ : MvPolynomial (Fin r) L) (indices : List (Fin r)) :
    indices.foldl (fun f j => MvPolynomial.pderiv j f) (MvPolynomial.map ψ F₀) =
      MvPolynomial.map ψ (indices.foldl (fun f j => MvPolynomial.pderiv j f) F₀) := by
  induction indices generalizing F₀ with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons, MvPolynomial.pderiv_map, ih]

private lemma map_mem_span_image {L : Type u} {K : Type v} [Field L] [Field K] {r : ℕ}
    (ψ : L →+* K) (A : Set (MvPolynomial (Fin r) L)) {x : MvPolynomial (Fin r) L}
    (hx : x ∈ Submodule.span L A) :
    MvPolynomial.map ψ x ∈ Submodule.span K ((MvPolynomial.map ψ) '' A) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    have hsmul : MvPolynomial.map ψ (c • y) = ψ c • MvPolynomial.map ψ y := by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul]
    rw [hsmul]
    exact Submodule.smul_mem _ (ψ c) hy

private lemma linearIndependent_map_of_linearIndependent {L : Type u} {K : Type v}
    [Field L] [Field K] {r n : ℕ} (ψ : L →+* K) (v : Fin n → MvPolynomial (Fin r) L)
    (hv : LinearIndependent L v) :
    LinearIndependent K (fun k => MvPolynomial.map ψ (v k)) := by
  classical
  let M : Finset (Fin r →₀ ℕ) := Finset.univ.biUnion (fun k => (v k).support)
  let ev : (Fin n → L) →ₗ[L] (M → L) :=
    { toFun := fun c μ => ∑ k : Fin n, c k * (v k).coeff μ.1
      map_add' := fun c₁ c₂ => by
        ext μ
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext μ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker ev = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hlin : ∑ k : Fin n, c k • v k = 0 := by
      ext s
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero]
      simp_rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hs : s ∈ M
      · exact congr_fun hc ⟨s, hs⟩
      · apply Finset.sum_eq_zero
        intro k _
        have hns : s ∉ (v k).support := fun h =>
          hs (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h⟩)
        rw [MvPolynomial.mem_support_iff, not_not] at hns
        rw [hns, mul_zero]
    ext k
    exact Fintype.linearIndependent_iff.mp hv c hlin k
  obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective ev hker
  let A : Fin n → M → L := fun j μ => ret (Pi.single μ 1) j
  have hkron : ∀ j k : Fin n,
      ∑ μ : M, A j μ * (v k).coeff μ.1 = if j = k then 1 else 0 := by
    intro j k
    have hev_single : ev (Pi.single k 1) = ∑ μ : M, (v k).coeff μ.1 • Pi.single μ (1 : L) := by
      ext μ
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hret_k : ret (ev (Pi.single k 1)) = Pi.single k 1 :=
      LinearMap.congr_fun hret (Pi.single k 1)
    have hret_eval : ret (ev (Pi.single k 1)) j = ∑ μ : M, (v k).coeff μ.1 * A j μ := by
      rw [hev_single, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A]
    have hjk : (∑ μ : M, (v k).coeff μ.1 * A j μ) = if j = k then 1 else 0 := by
      rw [← hret_eval, hret_k, Pi.single_apply]
    simpa only [mul_comm] using hjk
  rw [Fintype.linearIndependent_iff]
  intro d hd j
  have hμ : ∀ μ : M, ∑ k : Fin n, d k * ψ ((v k).coeff μ.1) = 0 := by
    intro μ
    have h := congr_arg (MvPolynomial.coeff μ.1) hd
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at h
    simpa only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_map] using h
  have hcalc : (0 : K) = d j := by
    calc (0 : K)
        = ∑ μ : M, ψ (A j μ) * (∑ k : Fin n, d k * ψ ((v k).coeff μ.1)) := by
            symm
            apply Finset.sum_eq_zero
            intro μ _
            rw [hμ μ, mul_zero]
      _ = ∑ μ : M, ∑ k : Fin n, d k * (ψ (A j μ) * ψ ((v k).coeff μ.1)) := by
            apply Finset.sum_congr rfl
            intro μ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = ∑ k : Fin n, ∑ μ : M, d k * (ψ (A j μ) * ψ ((v k).coeff μ.1)) :=
            Finset.sum_comm
      _ = ∑ k : Fin n, d k * ψ (∑ μ : M, A j μ * (v k).coeff μ.1) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [← Finset.mul_sum, map_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro μ _
            rw [map_mul]
      _ = ∑ k : Fin n, d k * ψ (if j = k then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [hkron j k]
      _ = ∑ k : Fin n, if j = k then d k else 0 := by
            apply Finset.sum_congr rfl
            intro k _
            split_ifs <;> simp
      _ = d j := by simp
  exact hcalc.symm

private lemma finrank_span_map_eq {L : Type u} {K : Type v} [Field L] [Field K] {r : ℕ}
    (ψ : L →+* K) (S₀ : Set (MvPolynomial (Fin r) L)) (hfin : S₀.Finite) :
    Module.finrank K (Submodule.span K ((MvPolynomial.map ψ) '' S₀)) =
      Module.finrank L (Submodule.span L S₀) := by
  have : FiniteDimensional L (Submodule.span L S₀) := FiniteDimensional.span_of_finite L hfin
  let b := Module.finBasis L (Submodule.span L S₀)
  let v : Fin (Module.finrank L (Submodule.span L S₀)) → MvPolynomial (Fin r) L := fun k => (b k).1
  have hv_indep : LinearIndependent L v :=
    b.linearIndependent.map' (Submodule.span L S₀).subtype (Submodule.ker_subtype _)
  have hw_indep : LinearIndependent K (fun k => MvPolynomial.map ψ (v k)) :=
    linearIndependent_map_of_linearIndependent ψ v hv_indep
  have hspan_v : Submodule.span L (Set.range v) = Submodule.span L S₀ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (b k).2
    · intro x hx
      have hmem : (⟨x, hx⟩ : Submodule.span L S₀) ∈ Submodule.span L (Set.range b) := by
        rw [b.span_eq]
        exact Submodule.mem_top
      have hmap := Submodule.apply_mem_span_image_of_mem_span (Submodule.span L S₀).subtype hmem
      have himg : (Submodule.span L S₀).subtype '' Set.range b = Set.range v := by
        ext y
        simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype, v]
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩
          exact ⟨b k, ⟨k, rfl⟩, rfl⟩
      rw [himg] at hmap
      exact hmap
  have hspan_eq :
      Submodule.span K ((MvPolynomial.map ψ) '' S₀) =
        Submodule.span K (Set.range (fun k => MvPolynomial.map ψ (v k))) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Submodule.span L (Set.range v) := by
        rw [hspan_v]
        exact Submodule.subset_span hx
      have hmem := map_mem_span_image ψ (Set.range v) hx'
      have himg : (MvPolynomial.map ψ) '' Set.range v =
          Set.range (fun k => MvPolynomial.map ψ (v k)) := by
        ext y
        simp only [Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩
          exact ⟨v k, ⟨k, rfl⟩, rfl⟩
      rw [himg] at hmem
      exact hmem
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact map_mem_span_image ψ S₀ (b k).2
  rw [hspan_eq, finrank_span_eq_card hw_indep, Fintype.card_fin]

private lemma derivative_set_finite {L : Type u} [CommSemiring L] {r : ℕ}
    (F₀ : MvPolynomial (Fin r) L) (i : ℕ) :
    ({P : MvPolynomial (Fin r) L |
      ∃ indices : List (Fin r), indices.length = i ∧
        P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F₀}).Finite := by
  refine (Set.finite_range (fun f : Fin i → Fin r =>
    (List.ofFn f).foldl (fun p j => MvPolynomial.pderiv j p) F₀)).subset ?_
  rintro P ⟨indices, hlen, rfl⟩
  refine ⟨fun k => indices.get (k.cast hlen.symm), ?_⟩
  have hof : List.ofFn (fun k : Fin i => indices.get (k.cast hlen.symm)) = indices := by
    apply List.ext_get
    · simp [hlen]
    · intro n hn₁ hn₂
      simp
  dsimp only
  rw [hof]

private lemma derivativeRank_map_eq {L : Type u} {K : Type v} [Field L] [Field K] {r : ℕ}
    (ψ : L →+* K) (F₀ : MvPolynomial (Fin r) L) (i : ℕ) :
    Module.finrank K (Submodule.span K
      {P : MvPolynomial (Fin r) K |
        ∃ indices : List (Fin r), indices.length = i ∧
          P = indices.foldl (fun f j => MvPolynomial.pderiv j f) (MvPolynomial.map ψ F₀)}) =
    Module.finrank L (Submodule.span L
      {P : MvPolynomial (Fin r) L |
        ∃ indices : List (Fin r), indices.length = i ∧
          P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F₀}) := by
  have himg :
      {P : MvPolynomial (Fin r) K |
        ∃ indices : List (Fin r), indices.length = i ∧
          P = indices.foldl (fun f j => MvPolynomial.pderiv j f) (MvPolynomial.map ψ F₀)} =
      (MvPolynomial.map ψ) ''
      {P : MvPolynomial (Fin r) L |
        ∃ indices : List (Fin r), indices.length = i ∧
          P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F₀} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨indices, hlen, rfl⟩
      exact ⟨indices.foldl (fun f j => MvPolynomial.pderiv j f) F₀, ⟨indices, hlen, rfl⟩,
        (foldl_pderiv_map ψ F₀ indices).symm⟩
    · rintro ⟨Q, ⟨indices, hlen, rfl⟩, rfl⟩
      exact ⟨indices, hlen, (foldl_pderiv_map ψ F₀ indices).symm⟩
  rw [himg]
  exact finrank_span_map_eq ψ _ (derivative_set_finite F₀ i)

private lemma isHomogeneous_of_map {L : Type u} {K : Type v} [Field L] [Field K] {r d : ℕ}
    (ψ : L →+* K) (F₀ : MvPolynomial (Fin r) L)
    (h : (MvPolynomial.map ψ F₀).IsHomogeneous d) :
    F₀.IsHomogeneous d := by
  intro s hs
  apply h
  rw [MvPolynomial.coeff_map]
  exact (map_ne_zero ψ).mpr hs

private lemma exists_small_field_model {K : Type u} [Field K] [CharZero K] {r : ℕ}
    (F : MvPolynomial (Fin r) K) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (ψ : L →+* K) (F₀ : MvPolynomial (Fin r) L),
      MvPolynomial.map ψ F₀ = F := by
  classical
  let s : Finset K := F.support.image F.coeff
  let n : ℕ := Fintype.card s
  let e : s ≃ Fin n := Fintype.equivFin s
  let ev : MvPolynomial (Fin n) ℤ →+* K :=
    MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => (e.symm i).1)
  let I : Ideal (MvPolynomial (Fin n) ℤ) := RingHom.ker ev
  have : I.IsPrime := RingHom.ker_isPrime ev
  let A : Type := MvPolynomial (Fin n) ℤ ⧸ I
  let L : Type := FractionRing A
  let ψ : L →+* K := IsFractionRing.lift (RingHom.kerLift_injective ev)
  have : CharZero L := (RingHom.charZero_iff ψ.injective).mpr inferInstance
  let liftCoeff : (Fin r →₀ ℕ) → L := fun m =>
    if hm : m ∈ F.support then
      algebraMap A L (Ideal.Quotient.mk I
        (MvPolynomial.X (e ⟨F.coeff m, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩)))
    else 0
  let F₀ : MvPolynomial (Fin r) L :=
    ∑ m ∈ F.support, MvPolynomial.monomial m (liftCoeff m)
  refine ⟨L, inferInstance, inferInstance, ψ, F₀, ?_⟩
  ext m
  rw [MvPolynomial.coeff_map]
  have hcoeff : F₀.coeff m = liftCoeff m := by
    simp only [F₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ F.support
    · simp [hm]
    · simp only [liftCoeff, dif_neg hm]
      apply Finset.sum_eq_zero
      intro m' hm'
      have hne : m' ≠ m := fun h => hm (h ▸ hm')
      simp [hne]
  rw [hcoeff]
  by_cases hm : m ∈ F.support
  · dsimp only [liftCoeff, ψ]
    rw [dif_pos hm, IsFractionRing.lift_algebraMap, RingHom.kerLift_mk]
    simp [ev]
  · simp only [liftCoeff, dif_neg hm, map_zero]
    exact (MvPolynomial.notMem_support_iff.mp hm).symm

end UniverseDescent

def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    ∀ m d : ℕ, 3 ≤ m → 4 ≤ d →
      let r := m + (m + d - 2).choose (d - 1)
      let rank : MvPolynomial (Fin r) K → ℕ → ℕ := fun F i =>
        Module.finrank K (Submodule.span K
          {P : MvPolynomial (Fin r) K |
            ∃ indices : List (Fin r), indices.length = i ∧
              P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F})
      let entry : ℕ → ℕ := fun i =>
        (m + i - 1).choose i + (m + (d - i) - 1).choose (d - i)
      ∀ F : MvPolynomial (Fin r) K, F ≠ 0 → F.IsHomogeneous d →
        rank F 1 = r →
        (∀ i : ℕ, 2 ≤ i → i ≤ d - 2 → rank F i ≤ entry i) →
        (∃ S : Finset (Fin r), S.card = (m + d - 2).choose (d - 1) ∧
          ∀ a ∈ S, ∀ b ∈ S, MvPolynomial.pderiv a (MvPolynomial.pderiv b F) = 0) →
        ∀ i : ℕ, 2 ≤ i → i ≤ d - 2 → rank F i = entry i

def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    ∀ m d : ℕ, 3 ≤ m → 4 ≤ d →
      let r := m + (m + d - 2).choose (d - 1)
      let rank : MvPolynomial (Fin r) K → ℕ → ℕ := fun F i =>
        Module.finrank K (Submodule.span K
          {P : MvPolynomial (Fin r) K |
            ∃ indices : List (Fin r), indices.length = i ∧
              P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F})
      let entry : ℕ → ℕ := fun i =>
        (m + i - 1).choose i + (m + (d - i) - 1).choose (d - i)
      ∀ F : MvPolynomial (Fin r) K, F ≠ 0 → F.IsHomogeneous d →
        rank F 1 = r →
        (∀ i : ℕ, 2 ≤ i → i ≤ d - 2 → rank F i ≤ entry i) →
        ¬ (∃ S : Finset (Fin r), S.card = (m + d - 2).choose (d - 1) ∧
          ∀ a ∈ S, ∀ b ∈ S, MvPolynomial.pderiv a (MvPolynomial.pderiv b F) = 0) →
        ∀ i : ℕ, 2 ≤ i → i ≤ d - 2 → rank F i = entry i

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2206_05572.main := by
  intro h1 h2 K _ _ m d hm hd r F hF0 hFhom hV1 hle i hi1 hi2
  obtain ⟨L, _, _, ψ, F₀, hFmap⟩ := exists_small_field_model F
  have hF0' : F₀ ≠ 0 := by
    intro h0
    apply hF0
    rw [← hFmap, h0, map_zero]
  have hFhom' : F₀.IsHomogeneous d := isHomogeneous_of_map ψ F₀ (hFmap.symm ▸ hFhom)
  have hrank : ∀ k : ℕ,
      Module.finrank K (Submodule.span K
        {P : MvPolynomial (Fin (m + (m + d - 2).choose (d - 1))) K |
          ∃ indices : List (Fin (m + (m + d - 2).choose (d - 1))), indices.length = k ∧
            P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F}) =
      Module.finrank L (Submodule.span L
        {P : MvPolynomial (Fin (m + (m + d - 2).choose (d - 1))) L |
          ∃ indices : List (Fin (m + (m + d - 2).choose (d - 1))), indices.length = k ∧
            P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F₀}) := by
    intro k
    rw [← hFmap]
    exact derivativeRank_map_eq ψ F₀ k
  have hV1' : Module.finrank L (Submodule.span L
      {P : MvPolynomial (Fin (m + (m + d - 2).choose (d - 1))) L |
        ∃ indices : List (Fin (m + (m + d - 2).choose (d - 1))), indices.length = 1 ∧
          P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F₀}) =
      m + (m + d - 2).choose (d - 1) := by
    rw [← hrank 1]
    exact hV1
  have hle' : ∀ k : ℕ, 2 ≤ k → k ≤ d - 2 →
      Module.finrank L (Submodule.span L
        {P : MvPolynomial (Fin (m + (m + d - 2).choose (d - 1))) L |
          ∃ indices : List (Fin (m + (m + d - 2).choose (d - 1))), indices.length = k ∧
            P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F₀}) ≤
        (m + k - 1).choose k + (m + (d - k) - 1).choose (d - k) := by
    intro k hk1 hk2
    rw [← hrank k]
    exact hle k hk1 hk2
  have hres :
      Module.finrank L (Submodule.span L
        {P : MvPolynomial (Fin (m + (m + d - 2).choose (d - 1))) L |
          ∃ indices : List (Fin (m + (m + d - 2).choose (d - 1))), indices.length = i ∧
            P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F₀}) =
        (m + i - 1).choose i + (m + (d - i) - 1).choose (d - i) := by
    by_cases hPer : ∃ S : Finset (Fin (m + (m + d - 2).choose (d - 1))),
        S.card = (m + d - 2).choose (d - 1) ∧
        ∀ a ∈ S, ∀ b ∈ S, MvPolynomial.pderiv a (MvPolynomial.pderiv b F₀) = 0
    · exact h1 L m d hm hd F₀ hF0' hFhom' hV1' hle' hPer i hi1 hi2
    · exact h2 L m d hm hd F₀ hF0' hFhom' hV1' hle' hPer i hi1 hi2
  exact (hrank i).trans hres

end OMA.R_arxiv_2206_05572_R1
