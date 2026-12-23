import OMAStatements.S_mo_293489

/-!
# Proof for mo-293489: Ind-scheme / ind-variety structure on an infinite disjoint union of number field spectra

We show:
1. `CyclotomicField (2 ^ (n + 2)) ℚ` forms a tower of number fields of degrees `2 ^ (n + 1)` over `ℚ`.
2. For any tower `K : ℕ → Type` of number fields over `ℚ`, the infinite coproduct `X = ∐ n, Spec (K n)`
   is locally of finite type over `Spec ℚ`, is not quasi-compact, and is canonically the filtered
   colimit of the finite partial disjoint unions `X_N = ∐_{i ≤ N} Spec (K i)` along closed (and open)
   immersions, with `Hom_ℚ(S, X) ≅ colim_N Hom_ℚ(S, X_N)` for every quasi-compact `ℚ`-scheme `S`.
-/

namespace OMA.P_mo_293489

open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_293489

section TowerWitness

private noncomputable def cycStep (n : ℕ) :
    CyclotomicField (2 ^ (n + 2)) ℚ →ₐ[ℚ] CyclotomicField (2 ^ (n + 3)) ℚ := by
  have : NeZero (2 ^ (n + 3)) := ⟨by positivity⟩
  have : NeZero ((2 ^ (n + 3) : ℕ) : ℚ) := ⟨by positivity⟩
  have : IsCyclotomicExtension {2 ^ (n + 3)} ℚ (CyclotomicField (2 ^ (n + 3)) ℚ) :=
    CyclotomicField.isCyclotomicExtension (2 ^ (n + 3)) ℚ
  have hsplits_big :
      Polynomial.Splits ((Polynomial.X ^ (2 ^ (n + 3)) - 1 : Polynomial ℚ).map
        (algebraMap ℚ (CyclotomicField (2 ^ (n + 3)) ℚ))) :=
    IsCyclotomicExtension.splits_X_pow_sub_one ℚ (CyclotomicField (2 ^ (n + 3)) ℚ)
      (Set.mem_singleton _)
  have hdvd1 : Polynomial.cyclotomic (2 ^ (n + 2)) ℚ ∣
      Polynomial.X ^ (2 ^ (n + 2)) - 1 :=
    Polynomial.cyclotomic.dvd_X_pow_sub_one _ _
  have hdvd2 : (Polynomial.X ^ (2 ^ (n + 2)) - 1 : Polynomial ℚ) ∣
      Polynomial.X ^ (2 ^ (n + 3)) - 1 := by
    refine ⟨Polynomial.X ^ (2 ^ (n + 2)) + 1, ?_⟩
    have h2 : 2 ^ (n + 3) = 2 ^ (n + 2) + 2 ^ (n + 2) := by ring
    rw [h2, pow_add]
    ring
  have hdvd_map :
      ((Polynomial.cyclotomic (2 ^ (n + 2)) ℚ).map
        (algebraMap ℚ (CyclotomicField (2 ^ (n + 3)) ℚ))) ∣
      ((Polynomial.X ^ (2 ^ (n + 3)) - 1 : Polynomial ℚ).map
        (algebraMap ℚ (CyclotomicField (2 ^ (n + 3)) ℚ))) :=
    Polynomial.map_dvd _ (hdvd1.trans hdvd2)
  have hne : ((Polynomial.X ^ (2 ^ (n + 3)) - 1 : Polynomial ℚ).map
      (algebraMap ℚ (CyclotomicField (2 ^ (n + 3)) ℚ))) ≠ 0 :=
    Polynomial.map_ne_zero (Polynomial.X_pow_sub_C_ne_zero (by positivity) 1)
  exact Polynomial.SplittingField.lift (Polynomial.cyclotomic (2 ^ (n + 2)) ℚ)
    (hsplits_big.of_dvd hne hdvd_map)

private lemma cycFinrank (n : ℕ) :
    Module.finrank ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) = 2 ^ (n + 1) := by
  have : NeZero (2 ^ (n + 2)) := ⟨by positivity⟩
  have : NeZero ((2 ^ (n + 2) : ℕ) : ℚ) := ⟨by positivity⟩
  have : IsCyclotomicExtension {2 ^ (n + 2)} ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) :=
    CyclotomicField.isCyclotomicExtension (2 ^ (n + 2)) ℚ
  have hirr : Irreducible (Polynomial.cyclotomic (2 ^ (n + 2)) ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by positivity)
  rw [IsCyclotomicExtension.finrank (CyclotomicField (2 ^ (n + 2)) ℚ) hirr,
    Nat.totient_prime_pow Nat.prime_two (by positivity)]
  simp

private lemma cycTower_exists :
    ∃ (K₀ : ℕ → Type) (_ : ∀ n, Field (K₀ n)) (_ : ∀ n, Algebra ℚ (K₀ n))
      (_ : ∀ n, NumberField (K₀ n)),
      Nonempty (∀ n, K₀ n →ₐ[ℚ] K₀ (n + 1)) ∧
        ∀ n, Module.finrank ℚ (K₀ n) = 2 ^ (n + 1) :=
  ⟨fun n => CyclotomicField (2 ^ (n + 2)) ℚ, inferInstance, inferInstance,
    fun _ => inferInstance, ⟨cycStep⟩, cycFinrank⟩

end TowerWitness

section Geometry

section LocallyOfFiniteType

variable (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra ℚ (K n)] [∀ n, NumberField (K n)]

private lemma specKHom_locallyOfFiniteType (n : ℕ) : LocallyOfFiniteType (specKHom K n) := by
  have hfin : (algebraMap ℚ (K n)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℚ (K n))
  exact HasRingHomProperty.Spec_iff.mpr hfin

private lemma structHom_locallyOfFiniteType : LocallyOfFiniteType (structHom K) := by
  have : ∀ i : (sigmaOpenCover (specK K)).I₀, IsAffine ((sigmaOpenCover (specK K)).X i) :=
    fun i => by change IsAffine (specK K i); infer_instance
  refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType)
    (sigmaOpenCover (specK K)) fun n => ?_
  have hcomp : (sigmaOpenCover (specK K)).f n ≫ structHom K = specKHom K n :=
    Sigma.ι_desc (specKHom K) n
  rw [hcomp]
  exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
    (specKHom_locallyOfFiniteType K n)

private lemma stageHom_locallyOfFiniteType (N : ℕ) : LocallyOfFiniteType (stageHom K N) := by
  have : ∀ i : (sigmaOpenCover (fun j : Fin (N + 1) => specK K j.1)).I₀,
      IsAffine ((sigmaOpenCover (fun j : Fin (N + 1) => specK K j.1)).X i) :=
    fun i => by change IsAffine (specK K i.1); infer_instance
  refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType)
    (sigmaOpenCover (fun i : Fin (N + 1) => specK K i.1)) fun i => ?_
  have hcomp : (sigmaOpenCover (fun i : Fin (N + 1) => specK K i.1)).f i ≫ stageHom K N =
      specKHom K i.1 :=
    Sigma.ι_desc (fun j : Fin (N + 1) => specKHom K j.1) i
  rw [hcomp]
  exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
    (specKHom_locallyOfFiniteType K i.1)

end LocallyOfFiniteType

variable (K : ℕ → Type) [∀ n, Field (K n)]

private lemma stageScheme_isAffine (N : ℕ) : IsAffine (stageScheme K N) := by
  let R : Fin (N + 1) → CommRingCat.{0} := fun i => CommRingCat.of (K i.1)
  have : IsIso (sigmaSpec R) := inferInstance
  exact IsAffine.of_isIso (sigmaSpec R)

private lemma stageScheme_compactSpace (N : ℕ) : CompactSpace (stageScheme K N) := by
  let R : Fin (N + 1) → CommRingCat.{0} := fun i => CommRingCat.of (K i.1)
  have : IsIso (sigmaSpec R) := inferInstance
  let h : stageScheme K N ≃ₜ Spec (.of <| Π i : Fin (N + 1), R i) :=
    TopCat.homeoOfIso (asIso (sigmaSpec R).base)
  exact h.symm.compactSpace

private lemma disjScheme_not_compactSpace : ¬ CompactSpace (disjScheme K) := by
  intro hc
  have hcov : (⋃ n : ℕ, Set.range (Sigma.ι (specK K) n)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨⟨n, y⟩, rfl⟩ := (sigmaMk (specK K)).surjective x
    exact ⟨n, y, (sigmaMk_mk (specK K) n y).symm⟩
  have hopen : ∀ n : ℕ, IsOpen (Set.range (Sigma.ι (specK K) n)) := fun n =>
    (Sigma.ι (specK K) n).isOpenEmbedding.isOpen_range
  obtain ⟨s, hs⟩ := hc.isCompact_univ.elim_finite_subcover
    (fun n => Set.range (Sigma.ι (specK K) n)) hopen (le_of_eq hcov.symm)
  let m : ℕ := s.sup id + 1
  have hm_not : m ∉ s := fun hm => by
    have hle : m ≤ s.sup id := Finset.le_sup (f := id) hm
    omega
  have : Nonempty (specK K m) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  let x : specK K m := Classical.arbitrary _
  have hmem : (Sigma.ι (specK K) m) x ∈ ⋃ n ∈ s, Set.range (Sigma.ι (specK K) n) :=
    hs trivial
  rcases Set.mem_iUnion₂.mp hmem with ⟨n, hn_mem, y, hy⟩
  have hmn : n = m := congrArg Sigma.fst ((sigmaι_eq_iff (specK K) n m y x).mp hy)
  subst hmn
  exact hm_not hn_mem

section OverQ

variable [∀ n, Algebra ℚ (K n)]

private lemma stageHom_quasiCompact (N : ℕ) : QuasiCompact (stageHom K N) := by
  have : CompactSpace (stageScheme K N) := stageScheme_compactSpace K N
  constructor
  intro U _ _
  by_cases hU : U = ∅
  · subst hU
    simp
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hU
    have hsub : Subsingleton (Spec (.of ℚ)) := ⟨fun p q =>
      PrimeSpectrum.ext
        (((Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top).trans
          ((Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top).symm)⟩
    have hU_univ : (stageHom K N) ⁻¹' U = Set.univ := by
      ext z
      simp [Subsingleton.elim ((stageHom K N) z) x, hx]
    rw [hU_univ]
    exact CompactSpace.isCompact_univ

private lemma structHom_not_quasiCompact : ¬ QuasiCompact (structHom K) := by
  intro hqc
  have : QuasiCompact (structHom K) := hqc
  exact disjScheme_not_compactSpace K (QuasiCompact.compactSpace_of_compactSpace (structHom K))

private lemma stageMap_open_and_closed {m n : ℕ} (h : m ≤ n) :
    IsClosedImmersion ((stageDiagram K).map (homOfLE h)).left ∧
    IsOpenImmersion ((stageDiagram K).map (homOfLE h)).left := by
  have hopen : IsOpenImmersion ((stageDiagram K).map (homOfLE h)).left := by
    dsimp [stageDiagram, stageMap]
    refine isOpenImmersion_sigmaDesc _ _ fun i₁ i₂ hij =>
      Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases hz₁ with ⟨w₁, rfl⟩
    rcases hz₂ with ⟨w₂, hw₂⟩
    have heq := (sigmaι_eq_iff (fun j : Fin (n + 1) => specK K j.1)
      ⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 (Nat.succ_le_succ h)⟩
      ⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 (Nat.succ_le_succ h)⟩ w₂ w₁).mp hw₂
    exact hij (Fin.ext (congrArg (fun p => p.1.1) heq).symm)
  have hclosed_range : IsClosed (Set.range ((stageDiagram K).map (homOfLE h)).left) := by
    rw [← isOpen_compl_iff]
    have hcompl : (Set.range ((stageDiagram K).map (homOfLE h)).left)ᶜ =
        ⋃ j : { j : Fin (n + 1) // m < j.1 },
          Set.range (Sigma.ι (fun k : Fin (n + 1) => specK K k.1) j.1) := by
      dsimp only [stageDiagram, Over.mk_left]
      ext x
      simp only [Set.mem_range, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨⟨j, y⟩, rfl⟩ :=
          (sigmaMk (fun k : Fin (n + 1) => specK K k.1)).surjective x
        rw [sigmaMk_mk] at hx ⊢
        have hj : m < j.1 := by
          by_contra hle
          have hj_lt : j.1 < m + 1 := by omega
          refine hx ⟨Sigma.ι (fun i : Fin (m + 1) => specK K i.1) ⟨j.1, hj_lt⟩ y, ?_⟩
          exact (Scheme.Hom.comp_apply _ _ y).symm.trans
            (congrArg (fun φ => φ y)
              (Sigma.ι_desc
                (fun i : Fin (m + 1) =>
                  Sigma.ι (fun k : Fin (n + 1) => specK K k.1)
                    ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ h)⟩)
                ⟨j.1, hj_lt⟩))
        exact ⟨⟨j, hj⟩, y, rfl⟩
      · rintro ⟨⟨j, hj⟩, y, hy⟩ ⟨z, hz⟩
        obtain ⟨⟨i, w⟩, rfl⟩ :=
          (sigmaMk (fun k : Fin (m + 1) => specK K k.1)).surjective z
        rw [sigmaMk_mk] at hz
        have hcomp : ((stageDiagram K).map (homOfLE h)).left
            ((Sigma.ι (fun i : Fin (m + 1) => specK K i.1) i) w) =
            (Sigma.ι (fun k : Fin (n + 1) => specK K k.1)
              ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ h)⟩) w :=
          (Scheme.Hom.comp_apply _ _ w).symm.trans
            (congrArg (fun φ => φ w)
              (Sigma.ι_desc
                (fun i : Fin (m + 1) =>
                  Sigma.ι (fun k : Fin (n + 1) => specK K k.1)
                    ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ h)⟩)
                i))
        erw [hcomp, ← hy] at hz
        have heq := (sigmaι_eq_iff (fun k : Fin (n + 1) => specK K k.1)
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ h)⟩ j w y).mp hz
        have hval : i.1 = j.1 := congrArg (fun p => p.1.1) heq
        omega
    rw [hcompl]
    exact isOpen_iUnion fun j =>
      (Sigma.ι (fun k : Fin (n + 1) => specK K k.1) j.1).isOpenEmbedding.isOpen_range
  have : IsOpenImmersion ((stageDiagram K).map (homOfLE h)).left := hopen
  exact ⟨IsClosedImmersion.of_isPreimmersion _ hclosed_range, hopen⟩

private lemma disjCocone_ι_open_and_closed (N : ℕ) :
    IsClosedImmersion ((disjCocone K).ι.app N).left ∧
    IsOpenImmersion ((disjCocone K).ι.app N).left := by
  have hopen : IsOpenImmersion ((disjCocone K).ι.app N).left := by
    dsimp [disjCocone]
    refine isOpenImmersion_sigmaDesc _ _ fun i₁ i₂ hij =>
      Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases hz₁ with ⟨w₁, rfl⟩
    rcases hz₂ with ⟨w₂, hw₂⟩
    have heq := (sigmaι_eq_iff (specK K) i₂.1 i₁.1 w₂ w₁).mp hw₂
    exact hij (Fin.ext (congrArg Sigma.fst heq).symm)
  have hclosed_range : IsClosed (Set.range ((disjCocone K).ι.app N).left) := by
    rw [← isOpen_compl_iff]
    have hcompl : (Set.range ((disjCocone K).ι.app N).left)ᶜ =
        ⋃ j : { j : ℕ // N < j }, Set.range (Sigma.ι (specK K) j.1) := by
      dsimp only [disjCocone, stageDiagram, Over.mk_left, Functor.const_obj_obj]
      ext x
      simp only [Set.mem_range, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨⟨j, y⟩, rfl⟩ := (sigmaMk (specK K)).surjective x
        rw [sigmaMk_mk] at hx ⊢
        have hj : N < j := by
          by_contra hle
          have hj_lt : j < N + 1 := by omega
          refine hx ⟨Sigma.ι (fun i : Fin (N + 1) => specK K i.1) ⟨j, hj_lt⟩ y, ?_⟩
          exact (Scheme.Hom.comp_apply _ _ y).symm.trans
            (congrArg (fun φ => φ y)
              (Sigma.ι_desc (fun i : Fin (N + 1) => Sigma.ι (specK K) i.1) ⟨j, hj_lt⟩))
        exact ⟨⟨j, hj⟩, y, rfl⟩
      · rintro ⟨⟨j, hj⟩, y, hy⟩ ⟨z, hz⟩
        obtain ⟨⟨i, w⟩, rfl⟩ :=
          (sigmaMk (fun k : Fin (N + 1) => specK K k.1)).surjective z
        rw [sigmaMk_mk] at hz
        have hcomp : ((disjCocone K).ι.app N).left
            ((Sigma.ι (fun k : Fin (N + 1) => specK K k.1) i) w) =
            (Sigma.ι (specK K) i.1) w :=
          (Scheme.Hom.comp_apply _ _ w).symm.trans
            (congrArg (fun φ => φ w)
              (Sigma.ι_desc (fun k : Fin (N + 1) => Sigma.ι (specK K) k.1) i))
        erw [hcomp, ← hy] at hz
        have heq := (sigmaι_eq_iff (specK K) i.1 j w y).mp hz
        have hval : i.1 = j := congrArg Sigma.fst heq
        omega
    rw [hcompl]
    exact isOpen_iUnion fun j => (Sigma.ι (specK K) j.1).isOpenEmbedding.isOpen_range
  have : IsOpenImmersion ((disjCocone K).ι.app N).left := hopen
  exact ⟨IsClosedImmersion.of_isPreimmersion _ hclosed_range, hopen⟩

private noncomputable def disjCoconeForgetIsColimit :
    IsColimit ((Over.forget (Spec (.of ℚ))).mapCocone (disjCocone K)) where
  desc s :=
    Sigma.desc fun n : ℕ =>
      Sigma.ι (fun i : Fin (n + 1) => specK K i.1) ⟨n, Nat.lt_succ_self n⟩ ≫ s.ι.app n
  fac s N := by
    apply Sigma.hom_ext
    intro i
    have hi : i.1 ≤ N := Nat.lt_succ_iff.mp i.2
    have hw := s.w (homOfLE hi)
    calc
      Sigma.ι (fun j : Fin (N + 1) => specK K j.1) i ≫
          (((Over.forget (Spec (.of ℚ))).mapCocone (disjCocone K)).ι.app N ≫
            Sigma.desc fun n : ℕ =>
              Sigma.ι (fun i : Fin (n + 1) => specK K i.1) ⟨n, Nat.lt_succ_self n⟩ ≫
                s.ι.app n)
          = Sigma.ι (specK K) i.1 ≫
              Sigma.desc (fun n : ℕ =>
                Sigma.ι (fun i : Fin (n + 1) => specK K i.1) ⟨n, Nat.lt_succ_self n⟩ ≫
                  s.ι.app n) :=
            (Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (Sigma.ι_desc (fun j : Fin (N + 1) => Sigma.ι (specK K) j.1) i))
      _ = Sigma.ι (fun j : Fin (i.1 + 1) => specK K j.1) ⟨i.1, Nat.lt_succ_self i.1⟩ ≫
            s.ι.app i.1 := Sigma.ι_desc _ i.1
      _ = Sigma.ι (fun j : Fin (i.1 + 1) => specK K j.1) ⟨i.1, Nat.lt_succ_self i.1⟩ ≫
            (((stageDiagram K).map (homOfLE hi)).left ≫ s.ι.app N) :=
          congrArg (Sigma.ι (fun j : Fin (i.1 + 1) => specK K j.1) ⟨i.1, Nat.lt_succ_self i.1⟩ ≫ ·)
            hw.symm
      _ = Sigma.ι (fun j : Fin (N + 1) => specK K j.1) i ≫ s.ι.app N :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ s.ι.app N)
              (Sigma.ι_desc
                (fun j : Fin (i.1 + 1) =>
                  Sigma.ι (fun k : Fin (N + 1) => specK K k.1)
                    ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ hi)⟩)
                ⟨i.1, Nat.lt_succ_self i.1⟩))
  uniq s m hm := by
    apply Sigma.hom_ext
    intro n
    rw [Sigma.ι_desc]
    calc
      Sigma.ι (specK K) n ≫ m
          = (Sigma.ι (fun i : Fin (n + 1) => specK K i.1) ⟨n, Nat.lt_succ_self n⟩ ≫
              ((Over.forget (Spec (.of ℚ))).mapCocone (disjCocone K)).ι.app n) ≫ m :=
            congrArg (· ≫ m)
              (Sigma.ι_desc (fun i : Fin (n + 1) => Sigma.ι (specK K) i.1)
                ⟨n, Nat.lt_succ_self n⟩).symm
      _ = Sigma.ι (fun i : Fin (n + 1) => specK K i.1) ⟨n, Nat.lt_succ_self n⟩ ≫
            (((Over.forget (Spec (.of ℚ))).mapCocone (disjCocone K)).ι.app n ≫ m) :=
          Category.assoc _ _ _
      _ = Sigma.ι (fun i : Fin (n + 1) => specK K i.1) ⟨n, Nat.lt_succ_self n⟩ ≫ s.ι.app n :=
          congrArg _ (hm n)

private noncomputable def disjCoconeIsColimit : IsColimit (disjCocone K) where
  desc s :=
    let f : ∀ n : ℕ, specK K n ⟶ s.pt.left := fun n =>
      Sigma.ι (fun i : Fin (n + 1) => specK K i.1) ⟨n, Nat.lt_succ_self n⟩ ≫ (s.ι.app n).left
    Over.homMk
      (Sigma.desc f)
      (by
        apply Sigma.hom_ext
        intro n
        dsimp [disjCocone, structHom]
        rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
        have hw := Over.w (s.ι.app n)
        dsimp [stageDiagram, stageHom] at hw
        calc
          f n ≫ s.pt.hom
              = Sigma.ι (fun i : Fin (n + 1) => specK K i.1) ⟨n, Nat.lt_succ_self n⟩ ≫
                  ((s.ι.app n).left ≫ s.pt.hom) := Category.assoc _ _ _
          _ = Sigma.ι (fun i : Fin (n + 1) => specK K i.1) ⟨n, Nat.lt_succ_self n⟩ ≫
                (Sigma.desc fun i : Fin (n + 1) => specKHom K i.1) := by
              rw [hw]
          _ = specKHom K n := Sigma.ι_desc _ _)
  fac s N := by
    ext1
    exact (disjCoconeForgetIsColimit K).fac ((Over.forget (Spec (.of ℚ))).mapCocone s) N
  uniq s m hm := by
    ext1
    exact (disjCoconeForgetIsColimit K).uniq ((Over.forget (Spec (.of ℚ))).mapCocone s) m.left
      (fun N => congrArg Over.Hom.left (hm N))

private lemma exists_stage_lift {S : Over (Spec (.of ℚ))} (hS : CompactSpace S.left)
    (g : S ⟶ (disjCocone K).pt) :
    ∃ (N : ℕ) (gN : S ⟶ (stageDiagram K).obj N), gN ≫ (disjCocone K).ι.app N = g := by
  have hcov : (⋃ n : ℕ, Set.range (Sigma.ι (specK K) n)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨⟨n, y⟩, rfl⟩ := (sigmaMk (specK K)).surjective x
    exact ⟨n, y, (sigmaMk_mk (specK K) n y).symm⟩
  have hcomp_range : IsCompact (Set.range g.left) := by
    rw [← Set.image_univ]
    exact hS.isCompact_univ.image g.left.continuous
  obtain ⟨s, hs⟩ := hcomp_range.elim_finite_subcover
    (fun n : ℕ => Set.range (Sigma.ι (specK K) n))
    (fun n => (Sigma.ι (specK K) n).isOpenEmbedding.isOpen_range)
    (by dsimp [disjCocone]; rw [hcov]; exact Set.subset_univ _)
  let N : ℕ := s.sup id
  have hsub : Set.range g.left ⊆ Set.range ((disjCocone K).ι.app N).left := by
    intro y hy
    rcases Set.mem_iUnion₂.mp (hs hy) with ⟨n, hn_mem, z, hz⟩
    have hn_le : n ≤ N := Finset.le_sup (f := id) hn_mem
    have hn_lt : n < N + 1 := Nat.lt_succ_of_le hn_le
    refine ⟨Sigma.ι (fun i : Fin (N + 1) => specK K i.1) ⟨n, hn_lt⟩ z, ?_⟩
    have hcomp : ((disjCocone K).ι.app N).left
        (Sigma.ι (fun i : Fin (N + 1) => specK K i.1) ⟨n, hn_lt⟩ z) =
        (Sigma.ι (specK K) n) z :=
      (Scheme.Hom.comp_apply
        (Sigma.ι (fun i : Fin (N + 1) => specK K i.1) ⟨n, hn_lt⟩)
        ((disjCocone K).ι.app N).left z).symm.trans
        (congrArg (fun φ => φ z)
          (Sigma.ι_desc (fun i : Fin (N + 1) => Sigma.ι (specK K) i.1) ⟨n, hn_lt⟩))
    exact hcomp.trans hz
  have : IsOpenImmersion ((disjCocone K).ι.app N).left := (disjCocone_ι_open_and_closed K N).2
  let gN_left : S.left ⟶ ((stageDiagram K).obj N).left :=
    IsOpenImmersion.lift ((disjCocone K).ι.app N).left g.left hsub
  have hfac : gN_left ≫ ((disjCocone K).ι.app N).left = g.left :=
    IsOpenImmersion.lift_fac _ _ _
  have hw : gN_left ≫ ((stageDiagram K).obj N).hom = S.hom := by
    have hw0 := Over.w ((disjCocone K).ι.app N)
    dsimp only [Functor.const_obj_obj] at hw0
    calc
      gN_left ≫ ((stageDiagram K).obj N).hom
          = gN_left ≫ (((disjCocone K).ι.app N).left ≫ (disjCocone K).pt.hom) := by
            rw [hw0]
      _ = (gN_left ≫ ((disjCocone K).ι.app N).left) ≫ (disjCocone K).pt.hom := by
          rw [Category.assoc]
      _ = g.left ≫ (disjCocone K).pt.hom := by rw [hfac]
      _ = S.hom := Over.w g
  refine ⟨N, Over.homMk gN_left hw, ?_⟩
  ext1
  exact hfac

private lemma stage_lift_compatible {S : Over (Spec (.of ℚ))} {M N : ℕ}
    (gM : S ⟶ (stageDiagram K).obj M) (gN : S ⟶ (stageDiagram K).obj N)
    (heq : gM ≫ (disjCocone K).ι.app M = gN ≫ (disjCocone K).ι.app N) :
    gM ≫ (stageDiagram K).map (homOfLE (le_max_left M N)) =
      gN ≫ (stageDiagram K).map (homOfLE (le_max_right M N)) := by
  let L := max M N
  have : IsOpenImmersion ((disjCocone K).ι.app L).left := (disjCocone_ι_open_and_closed K L).2
  have hmono : Mono ((disjCocone K).ι.app L) := by
    refine ⟨fun {Z} f₁ f₂ hf => ?_⟩
    ext1
    have hf_left : f₁.left ≫ ((disjCocone K).ι.app L).left =
        f₂.left ≫ ((disjCocone K).ι.app L).left := congrArg Over.Hom.left hf
    exact (cancel_mono ((disjCocone K).ι.app L).left).mp hf_left
  apply (cancel_mono ((disjCocone K).ι.app L)).mp
  rw [Category.assoc, Category.assoc, (disjCocone K).w (homOfLE (le_max_left M N)),
    (disjCocone K).w (homOfLE (le_max_right M N))]
  exact heq

private noncomputable def coyonedaDisjCoconeIsColimit (S : Over (Spec (.of ℚ)))
    (hS : CompactSpace S.left) :
    IsColimit ((coyoneda.obj (Opposite.op S)).mapCocone (disjCocone K)) := by
  classical
  refine
    { desc := fun t => TypeCat.ofHom fun g =>
        let N := (exists_stage_lift K hS g).choose
        let gN := (exists_stage_lift K hS g).choose_spec.choose
        t.ι.app N gN
      fac := fun t N => by
        ext gN
        dsimp
        let M := (exists_stage_lift K hS (gN ≫ (disjCocone K).ι.app N)).choose
        let gM := (exists_stage_lift K hS (gN ≫ (disjCocone K).ι.app N)).choose_spec.choose
        have hgM : gM ≫ (disjCocone K).ι.app M = gN ≫ (disjCocone K).ι.app N :=
          (exists_stage_lift K hS (gN ≫ (disjCocone K).ι.app N)).choose_spec.choose_spec
        have hcomp := stage_lift_compatible K gM gN hgM
        have hw1 :
            t.ι.app (max M N) (gM ≫ (stageDiagram K).map (homOfLE (le_max_left M N))) =
              t.ι.app M gM := by
          simpa using ConcreteCategory.congr_hom (t.w (homOfLE (le_max_left M N))) gM
        have hw2 :
            t.ι.app (max M N) (gN ≫ (stageDiagram K).map (homOfLE (le_max_right M N))) =
              t.ι.app N gN := by
          simpa using ConcreteCategory.congr_hom (t.w (homOfLE (le_max_right M N))) gN
        calc
          t.ι.app M gM = t.ι.app (max M N) (gM ≫ (stageDiagram K).map (homOfLE (le_max_left M N))) :=
            hw1.symm
          _ = t.ι.app (max M N) (gN ≫ (stageDiagram K).map (homOfLE (le_max_right M N))) := by
            rw [hcomp]
          _ = t.ι.app N gN := hw2
      uniq := fun t m hm => by
        ext g
        dsimp
        obtain ⟨N, gN, hgN⟩ := exists_stage_lift K hS g
        have hmN : m (gN ≫ (disjCocone K).ι.app N) = t.ι.app N gN := by
          simpa using ConcreteCategory.congr_hom (hm N) gN
        let M := (exists_stage_lift K hS g).choose
        let gM := (exists_stage_lift K hS g).choose_spec.choose
        have hgM : gM ≫ (disjCocone K).ι.app M = g :=
          (exists_stage_lift K hS g).choose_spec.choose_spec
        have hcomp := stage_lift_compatible K gN gM (hgN.trans hgM.symm)
        have hw1 :
            t.ι.app (max N M) (gN ≫ (stageDiagram K).map (homOfLE (le_max_left N M))) =
              t.ι.app N gN := by
          simpa using ConcreteCategory.congr_hom (t.w (homOfLE (le_max_left N M))) gN
        have hw2 :
            t.ι.app (max N M) (gM ≫ (stageDiagram K).map (homOfLE (le_max_right N M))) =
              t.ι.app M gM := by
          simpa using ConcreteCategory.congr_hom (t.w (homOfLE (le_max_right N M))) gM
        calc
          m g = m (gN ≫ (disjCocone K).ι.app N) := by rw [hgN]
          _ = t.ι.app N gN := hmN
          _ = t.ι.app (max N M) (gN ≫ (stageDiagram K).map (homOfLE (le_max_left N M))) :=
            hw1.symm
          _ = t.ι.app (max N M) (gM ≫ (stageDiagram K).map (homOfLE (le_max_right N M))) := by
            rw [hcomp]
          _ = t.ι.app M gM := hw2 }

end OverQ

end Geometry

end OMA.P_mo_293489

open OMA.S_mo_293489 OMA.P_mo_293489

theorem OMA.solution : type_of% @OMA.S_mo_293489.main := by
  refine ⟨cycTower_exists, ?_⟩
  intro K _ _ _ _ _
  refine ⟨structHom_locallyOfFiniteType K, structHom_not_quasiCompact K,
    disjScheme_not_compactSpace K, ?_, ?_, ?_, ⟨disjCoconeIsColimit K⟩,
    ⟨disjCoconeForgetIsColimit K⟩, ?_⟩
  · intro N
    exact ⟨stageScheme_isAffine K N, stageScheme_compactSpace K N,
      stageHom_quasiCompact K N, stageHom_locallyOfFiniteType K N⟩
  · intro m n h
    exact stageMap_open_and_closed K h
  · intro N
    exact disjCocone_ι_open_and_closed K N
  · intro S hS
    exact ⟨coyonedaDisjCoconeIsColimit K S hS⟩
