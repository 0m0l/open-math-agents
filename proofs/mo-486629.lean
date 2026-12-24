import OMAStatements.S_mo_486629
open Finite renaming wellFounded_of_trans_of_irrefl → 𝓗
open Finset renaming univ → 𝒢,mem_filter → 𝒥,mem_univ → 𝒩,orderEmbOfFin_mem → 𝒬,sum_congr → 𝒱,card_univ → 𝒵,range_orderEmbOfFin → 𝒷,mem_image → 𝒸,card_image_of_injective → 𝒹,mem_coe → 𝒻,card_map → 𝒿,sum_coe_sort → 𝓀,image → 𝓂,sum_bij → 𝓃,mem_sdiff → 𝓅,orderEmbOfFin_unique' → 𝓆,sum_eq_zero → 𝓉,inter_univ → 𝓌,card_sdiff → 𝓍,sum_apply → 𝓐,sum_comm → 𝓑,smul_sum → 𝓒,mem_map → 𝓓,add_sum_erase → 𝓔,card_filter_add_card_filter_not → 𝓖,card_le_univ → 𝓘,card_le_card → 𝓙,eq_of_subset_of_card_le → 𝓛,subset_biUnion_of_mem → 𝓣,card_le_card_of_injOn → 𝓥,ssubset_univ_iff → 𝓧,mem_image_of_mem → 𝓨,ne_of_mem_erase → 𝓩,prod_eq_single → 𝓪,card_lt_card → 𝓬,Ioi → 𝓭,mem_subtype → 𝓯,mem_erase → 𝓱,min'_mem → 𝓲,min'_le → 𝓳,mem_Iio → 𝓴,mem_Iic → 𝓵,ext_iff → 𝓶,min' → 𝓷,ext → 𝓸,Iio → 𝓹,Iic → 𝓺,sum_neg_distrib → 𝔄,sum_fiberwise_of_maps_to → 𝔅,sum_eq_single → 𝔇,sum_const → 𝔈,sum_add_distrib → 𝔉,not_nonempty_iff_eq_empty → 𝔊,notMem_empty → 𝔍,nonempty_iff_ne_empty → 𝔎,mem_of_mem_erase → 𝔏,mem_Ioi → 𝔐,filter_true_of_mem → 𝔑,filter → 𝔒,coe_inj → 𝔓,card_subtype → 𝔔,card_pos → 𝔖
open Fintype renaming bijective_iff_injective_and_card → 𝒰,card_fin → 𝒳,sum_prod_type → 𝔁,card_perm → 𝔂,card → 𝔃
open Function renaming update_of_ne → 𝒜,update → 𝒞,update_self → 𝒪,comp_apply → 𝒲,Injective → 𝒴,update_apply → 𝒶,update_eq_self → 𝓎,not_injective_iff → 𝓢,update_idem → 𝓽,update_comm → 𝓾,const_apply → 𝓿,Surjective → 𝔀
open Int renaming cast_mul → 𝓜,cast_smul_eq_zsmul → 𝓫,cast_one → 𝓻
open Nat renaming lt_of_succ_lt → 𝒯,add_sub_of_le → 𝓇,le_of_not_lt → 𝓈,add_comm → 𝓋,le_succ → 𝓏,zero_le → 𝓚,le_of_succ_le → 𝓠,le_add_right → 𝓦,factorial_ne_zero → 𝓮,add_lt_add_left → 𝓰
open Set renaming range → 𝒾,mem_range_self → 𝓊
open Set.powersetCard renaming card_eq → 𝒦,ofFinEmbEquiv_symm_apply → 𝒽,mem_iff → 𝓁


/-!
# Proof for MO-486629: Equivalence of ABW Schur modules and Young symmetrizer images

We prove the natural isomorphism in characteristic zero between the Akin–Buchsbaum–Weyman
quotient Schur functor `ABWSchurModule` and the Fulton–Harris Young symmetrizer image
`YoungSchurModule` for every Young diagram `μ`.

Main steps:
1. Construct the functorial embedding `abwEmbed : ABWTensor k V μ →ₗ[k] YoungTensor k V μ`
   by antisymmetrizing each column (`exteriorPower.toTensorPower`) and flattening onto `↥μ.cells`,
   showing `range abwEmbed = range (colAntisymmetrizer k V μ)` and naturality.
2. Show `abwRel k V μ ≤ ker (rowSymmetrizer k V μ ∘ₗ abwEmbed)` using the shuffle-coset
   factorization `Shuffle(p, t) × S_p × S_t ≃ S_{p+t}` and row transposition skew-symmetry.
3. Prove by strong induction on `i` that all Garnir elements lie in `abwRel k V μ`, and
   deduce by well-founded column-lex straightening that semistandard basis elements span
   `ABWSchurModule k V μ`.
4. Prove linear independence of the images of semistandard basis elements in
   `YoungTensor k V μ` via row-lexicographic triangularity and positive diagonal coefficients
   in characteristic zero, yielding the natural equivalence `ABWSchurModule ≃ₗ[k] YoungSchurModule`.
-/

namespace OMA.S_mo_486629

open scoped TensorProduct

section PermHelpers

/-- A block permutation of `Fin (p + t)` acting independently on `Fin p` and `Fin t`. -/
private def blockPerm {p t : ℕ} (τ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin t)) :
    Equiv.Perm (Fin (p + t)) :=
  Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr τ ρ)

private lemma blockPerm_castAdd {p t : ℕ} (τ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin t))
    (u : Fin p) :
    blockPerm τ ρ (Fin.castAdd t u) = Fin.castAdd t (τ u) := by
  dsimp [blockPerm]
  change finSumFinEquiv (Equiv.Perm.sumCongr τ ρ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl u)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private lemma blockPerm_natAdd {p t : ℕ} (τ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin t))
    (v : Fin t) :
    blockPerm τ ρ (Fin.natAdd p v) = Fin.natAdd p (ρ v) := by
  dsimp [blockPerm]
  change finSumFinEquiv (Equiv.Perm.sumCongr τ ρ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr v)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private lemma sign_blockPerm {p t : ℕ} (τ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin t)) :
    Equiv.Perm.sign (blockPerm τ ρ) = Equiv.Perm.sign τ * Equiv.Perm.sign ρ := by
  dsimp [blockPerm]
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

/-- Every element of `Fin (p + t)` is either `Fin.castAdd t u` or `Fin.natAdd p v`. -/
private lemma eq_castAdd_or_natAdd {p t : ℕ} (a : Fin (p + t)) :
    (∃ u : Fin p, a = Fin.castAdd t u) ∨ (∃ v : Fin t, a = Fin.natAdd p v) := by
  cases h : finSumFinEquiv.symm a with
  | inl u =>
    left
    refine ⟨u, ?_⟩
    calc a = finSumFinEquiv (finSumFinEquiv.symm a) := (finSumFinEquiv.apply_symm_apply a).symm
      _ = finSumFinEquiv (Sum.inl u) := by rw [h]
      _ = Fin.castAdd t u := rfl
  | inr v =>
    right
    refine ⟨v, ?_⟩
    calc a = finSumFinEquiv (finSumFinEquiv.symm a) := (finSumFinEquiv.apply_symm_apply a).symm
      _ = finSumFinEquiv (Sum.inr v) := by rw [h]
      _ = Fin.natAdd p v := rfl

private lemma castAdd_ne_natAdd' {p t : ℕ} (u : Fin p) (v : Fin t) :
    Fin.castAdd t u ≠ Fin.natAdd p v := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  have hu := u.isLt
  omega

/-- Bijection between `{ σ // IsShuffle p t σ }` and `p`-element subsets of `Fin (p + t)`. -/
private noncomputable def shuffleEquivSubset (p t : ℕ) :
    { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ } ≃
      { I : Finset (Fin (p + t)) // I.card = p } := by
  classical
  refine
    { toFun := fun ⟨σ, _⟩ =>
        ⟨𝓂            (fun u : Fin p => σ (Fin.castAdd t u)) 𝒢          , by
          have hinj : 𝒴                  (fun u : Fin p => σ (Fin.castAdd t u)) :=
            σ.injective.comp (Fin.castAdd_injective p t)
          rw [𝒹                              _ hinj, 𝒵               , 𝒳               ]⟩
      invFun := fun ⟨I, hI⟩ =>
        let hIc : (𝒢           \ I : Finset (Fin (p + t))).card = t := by
          rw [𝓍                , 𝓌                , 𝒵               , 𝒳               , hI]
          omega
        let e1 := I.orderEmbOfFin hI
        let e2 := (𝒢           \ I).orderEmbOfFin hIc
        let f : Fin (p + t) → Fin (p + t) := Fin.addCases (fun u => e1 u) (fun v => e2 v)
        have hf_inj : 𝒴                  f := by
          intro a b hab
          induction a using Fin.addCases with
          | left u =>
            induction b using Fin.addCases with
            | left u' =>
              simp only [f, Fin.addCases_left] at hab
              exact congrArg (Fin.castAdd t) (e1.injective hab)
            | right v' =>
              simp only [f, Fin.addCases_left, Fin.addCases_right] at hab
              have h1 : e1 u ∈ I := 𝒬                        I hI u
              have h2 : e2 v' ∈ 𝒢           \ I :=
                𝒬                        (𝒢           \ I) hIc v'
              rw [← hab] at h2
              exact absurd h1 (𝓅.mp                h2).2
          | right v =>
            induction b using Fin.addCases with
            | left u' =>
              simp only [f, Fin.addCases_left, Fin.addCases_right] at hab
              have h1 : e1 u' ∈ I := 𝒬                        I hI u'
              have h2 : e2 v ∈ 𝒢           \ I :=
                𝒬                        (𝒢           \ I) hIc v
              rw [hab] at h2
              exact absurd h1 (𝓅.mp                h2).2
            | right v' =>
              simp only [f, Fin.addCases_right] at hab
              exact congrArg (Fin.natAdd p) (e2.injective hab)
        let σ := Equiv.ofBijective f ((𝒰                                        f).mpr ⟨hf_inj, rfl⟩)
        ⟨σ, ⟨fun a b hab => by
            simp only [σ, Equiv.ofBijective_apply, f, Fin.addCases_left]
            exact e1.strictMono hab,
          fun a b hab => by
            simp only [σ, Equiv.ofBijective_apply, f, Fin.addCases_right]
            exact e2.strictMono hab⟩⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        ext a
        let I := 𝓂            (fun u : Fin p => σ (Fin.castAdd t u)) 𝒢          
        have hI : I.card = p := by
          have hinj : 𝒴                  (fun u : Fin p => σ (Fin.castAdd t u)) :=
            σ.injective.comp (Fin.castAdd_injective p t)
          rw [𝒹                              _ hinj, 𝒵               , 𝒳               ]
        have hIc : (𝒢           \ I : Finset (Fin (p + t))).card = t := by
          rw [𝓍                , 𝓌                , 𝒵               , 𝒳               , hI]
          omega
        let g1 : Fin p ↪o Fin (p + t) :=
          ⟨⟨fun u => σ (Fin.castAdd t u), σ.injective.comp (Fin.castAdd_injective p t)⟩,
            fun {a b} => ⟨fun h => by
              by_contra hle
              have hlt : b < a := not_le.mp hle
              exact absurd (hσ.1 b a hlt) (not_lt.mpr h),
            fun h => by
              rcases eq_or_lt_of_le h with rfl | hlt
              · exact le_rfl
              · exact (hσ.1 a b hlt).le⟩⟩
        let g2 : Fin t ↪o Fin (p + t) :=
          ⟨⟨fun v => σ (Fin.natAdd p v), σ.injective.comp (Fin.natAdd_injective t p)⟩,
            fun {a b} => ⟨fun h => by
              by_contra hle
              have hlt : b < a := not_le.mp hle
              exact absurd (hσ.2 b a hlt) (not_lt.mpr h),
            fun h => by
              rcases eq_or_lt_of_le h with rfl | hlt
              · exact le_rfl
              · exact (hσ.2 a b hlt).le⟩⟩
        induction a using Fin.addCases with
        | left u =>
          simp only [Equiv.ofBijective_apply, Fin.addCases_left]
          have huniq : g1 = I.orderEmbOfFin hI :=
            𝓆                            hI fun a => 𝒸.mpr                ⟨a, 𝒩               _, rfl⟩
          exact congrArg Fin.val (congrFun (congrArg DFunLike.coe huniq.symm) u)
        | right v =>
          simp only [Equiv.ofBijective_apply, Fin.addCases_right]
          have huniq : g2 = (𝒢           \ I).orderEmbOfFin hIc :=
            𝓆                            hIc fun w => 𝓅.mpr                ⟨𝒩               _, by
              simp only [I, 𝒸               , 𝒩              , true_and, not_exists]
              intro u hu
              exact absurd (σ.injective hu) (castAdd_ne_natAdd' u w)⟩
          exact congrArg Fin.val (congrFun (congrArg DFunLike.coe huniq.symm) v)
      right_inv := fun ⟨I, hI⟩ => by
        ext x
        simp only [𝒸               , 𝒩              , true_and, Equiv.ofBijective_apply,
          Fin.addCases_left]
        constructor
        · rintro ⟨u, rfl⟩
          exact 𝒬                        I hI u
        · intro hx
          have hmem : x ∈ 𝒾         (I.orderEmbOfFin hI) := by
            rw [𝒷                         ]; exact hx
          exact hmem }

/-- Factorization `Shuffle(p, t) × S_p × S_t ≃ S_{p+t}`. -/
private noncomputable def shufflePermEquiv (p t : ℕ) :
    { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ } ×
      Equiv.Perm (Fin p) × Equiv.Perm (Fin t) ≃
      Equiv.Perm (Fin (p + t)) :=
  Equiv.ofBijective
    (fun q : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ } ×
        Equiv.Perm (Fin p) × Equiv.Perm (Fin t) => q.1.1 * blockPerm q.2.1 q.2.2) <| by
  classical
  let fwd : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ } ×
      Equiv.Perm (Fin p) × Equiv.Perm (Fin t) → Equiv.Perm (Fin (p + t)) :=
    fun ⟨⟨σ, _⟩, τ, ρ⟩ => σ * blockPerm τ ρ
  have hinj : 𝒴                  fwd := by
    rintro ⟨⟨σ₁, hσ₁⟩, τ₁, ρ₁⟩ ⟨⟨σ₂, hσ₂⟩, τ₂, ρ₂⟩ h
    dsimp [fwd] at h
    have hI : 𝓂            (fun u : Fin p => σ₁ (Fin.castAdd t u)) 𝒢           =
        𝓂            (fun u : Fin p => σ₂ (Fin.castAdd t u)) 𝒢           := by
      ext y
      simp only [𝒸               , 𝒩              , true_and]
      constructor
      · rintro ⟨u, rfl⟩
        have hy := Equiv.Perm.congr_fun h (Fin.castAdd t (τ₁.symm u))
        simp only [Equiv.Perm.coe_mul, 𝒲                  , blockPerm_castAdd,
          Equiv.apply_symm_apply] at hy
        exact ⟨τ₂ (τ₁.symm u), hy.symm⟩
      · rintro ⟨u, rfl⟩
        have hy := Equiv.Perm.congr_fun h (Fin.castAdd t (τ₂.symm u))
        simp only [Equiv.Perm.coe_mul, 𝒲                  , blockPerm_castAdd,
          Equiv.apply_symm_apply] at hy
        exact ⟨τ₁ (τ₂.symm u), hy⟩
    have hsub : (⟨σ₁, hσ₁⟩ : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ }) = ⟨σ₂, hσ₂⟩ := by
      apply (shuffleEquivSubset p t).injective
      ext y
      exact 𝓶.mp              hI y
    cases hsub
    have hbp : blockPerm τ₁ ρ₁ = blockPerm τ₂ ρ₂ := mul_left_cancel h
    have hτ : τ₁ = τ₂ := by
      ext u
      have := Equiv.Perm.congr_fun hbp (Fin.castAdd t u)
      rw [blockPerm_castAdd, blockPerm_castAdd] at this
      exact congrArg Fin.val (Fin.castAdd_injective p t this)
    have hρ : ρ₁ = ρ₂ := by
      ext v
      have := Equiv.Perm.congr_fun hbp (Fin.natAdd p v)
      rw [blockPerm_natAdd, blockPerm_natAdd] at this
      exact congrArg Fin.val (Fin.natAdd_injective t p this)
    rw [hτ, hρ]
  have hsurj : 𝔀                   fwd := by
    intro π
    let I : Finset (Fin (p + t)) :=
      𝓂            (fun u : Fin p => π (Fin.castAdd t u)) 𝒢          
    have hI : I.card = p := by
      have hinj : 𝒴                  (fun u : Fin p => π (Fin.castAdd t u)) :=
        π.injective.comp (Fin.castAdd_injective p t)
      rw [𝒹                              _ hinj, 𝒵               , 𝒳               ]
    let σ₀ := (shuffleEquivSubset p t).symm ⟨I, hI⟩
    have hleft : ∀ u : Fin p, ∃ u' : Fin p,
        (σ₀.1.symm * π) (Fin.castAdd t u) = Fin.castAdd t u' := by
      intro u
      have hmem : π (Fin.castAdd t u) ∈ I := 𝓨                       _ (𝒩               u)
      have hrng : π (Fin.castAdd t u) ∈ 𝒾         (fun a : Fin p => σ₀.1 (Fin.castAdd t a)) := by
        have := (shuffleEquivSubset p t).apply_symm_apply ⟨I, hI⟩
        have hmem' : π (Fin.castAdd t u) ∈ ((shuffleEquivSubset p t σ₀).1 : Finset (Fin (p + t))) := by
          rw [this]; exact hmem
        simpa [shuffleEquivSubset] using hmem'
      rcases hrng with ⟨u', hu'⟩
      refine ⟨u', ?_⟩
      simp only [Equiv.Perm.coe_mul, 𝒲                  ]
      rw [← hu', Equiv.symm_apply_apply]
    have hright : ∀ v : Fin t, ∃ v' : Fin t,
        (σ₀.1.symm * π) (Fin.natAdd p v) = Fin.natAdd p v' := by
      intro v
      have hnmem : π (Fin.natAdd p v) ∉ I := by
        simp only [I, 𝒸               , 𝒩              , true_and, not_exists]
        intro u hu
        exact absurd (π.injective hu) (castAdd_ne_natAdd' u v)
      rcases eq_castAdd_or_natAdd ((σ₀.1.symm * π) (Fin.natAdd p v)) with ⟨u', hu'⟩ | ⟨v', hv'⟩
      · exfalso
        have h1 : π (Fin.natAdd p v) = σ₀.1 (Fin.castAdd t u') := by
          calc π (Fin.natAdd p v) = σ₀.1 ((σ₀.1.symm * π) (Fin.natAdd p v)) := by simp
            _ = σ₀.1 (Fin.castAdd t u') := by rw [hu']
        have hmem : σ₀.1 (Fin.castAdd t u') ∈ ((shuffleEquivSubset p t σ₀).1 : Finset (Fin (p + t))) := by
          simp [shuffleEquivSubset]
        rw [(shuffleEquivSubset p t).apply_symm_apply ⟨I, hI⟩, ← h1] at hmem
        exact hnmem hmem
      · exact ⟨v', hv'⟩
    choose τfun hτfun using hleft
    choose ρfun hρfun using hright
    have hτinj : 𝒴                  τfun := fun u₁ u₂ hu => by
      have h12 : (σ₀.1.symm * π) (Fin.castAdd t u₁) = (σ₀.1.symm * π) (Fin.castAdd t u₂) := by
        rw [hτfun u₁, hτfun u₂, hu]
      exact Fin.castAdd_injective p t ((σ₀.1.symm * π).injective h12)
    have hρinj : 𝒴                  ρfun := fun v₁ v₂ hv => by
      have h12 : (σ₀.1.symm * π) (Fin.natAdd p v₁) = (σ₀.1.symm * π) (Fin.natAdd p v₂) := by
        rw [hρfun v₁, hρfun v₂, hv]
      exact Fin.natAdd_injective t p ((σ₀.1.symm * π).injective h12)
    let τ : Equiv.Perm (Fin p) :=
      Equiv.ofBijective τfun ((𝒰                                        τfun).mpr ⟨hτinj, rfl⟩)
    let ρ : Equiv.Perm (Fin t) :=
      Equiv.ofBijective ρfun ((𝒰                                        ρfun).mpr ⟨hρinj, rfl⟩)
    refine ⟨⟨σ₀, τ, ρ⟩, ?_⟩
    dsimp [fwd]
    apply Equiv.ext
    intro a
    induction a using Fin.addCases with
    | left u =>
      simp only [Equiv.Perm.coe_mul, 𝒲                  , blockPerm_castAdd]
      change σ₀.1 (Fin.castAdd t (τfun u)) = π (Fin.castAdd t u)
      rw [← hτfun u]
      simp
    | right v =>
      simp only [Equiv.Perm.coe_mul, 𝒲                  , blockPerm_natAdd]
      change σ₀.1 (Fin.natAdd p (ρfun v)) = π (Fin.natAdd p v)
      rw [← hρfun v]
      simp
  exact ⟨hinj, hsurj⟩

private lemma shufflePermEquiv_apply (p t : ℕ)
    (q : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ } ×
      Equiv.Perm (Fin p) × Equiv.Perm (Fin t)) :
    shufflePermEquiv p t q = q.1.1 * blockPerm q.2.1 q.2.2 := rfl

/-- Block permutation over `Σ j : Fin n, κ j` acting on each fiber independently. -/
private def sigmaPerm {n : ℕ} {κ : Fin n → Type*} (φ : ∀ j : Fin n, Equiv.Perm (κ j)) :
    Equiv.Perm (Σ j : Fin n, κ j) where
  toFun p := ⟨p.1, φ p.1 p.2⟩
  invFun p := ⟨p.1, (φ p.1).symm p.2⟩
  left_inv p := by rcases p with ⟨j, r⟩; simp
  right_inv p := by rcases p with ⟨j, r⟩; simp

private def sigmaSumEquiv {n : ℕ} (κ : Fin (n + 1) → Type*) :
    κ 0 ⊕ (Σ j : Fin n, κ j.succ) ≃ Σ j : Fin (n + 1), κ j where
  toFun := Sum.elim (fun r => ⟨0, r⟩) (fun ⟨j, r⟩ => ⟨j.succ, r⟩)
  invFun p := Fin.cases (fun r => Sum.inl r) (fun j r => Sum.inr ⟨j, r⟩) p.1 p.2
  left_inv x := by rcases x with r | ⟨j, r⟩ <;> rfl
  right_inv p := by rcases p with ⟨j, r⟩; cases j using Fin.cases <;> rfl

private lemma sign_sigmaPerm :
    ∀ {n : ℕ} {κ : Fin n → Type 0} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
      (φ : ∀ j : Fin n, Equiv.Perm (κ j)),
      Equiv.Perm.sign (sigmaPerm φ) = ∏ j : Fin n, Equiv.Perm.sign (φ j)
  | 0, κ, _, _, φ => by
    have hempty : IsEmpty (Σ j : Fin 0, κ j) := ⟨fun p => Fin.elim0 p.1⟩
    rw [Fin.prod_univ_zero, Subsingleton.elim (sigmaPerm φ) 1, Equiv.Perm.sign_one]
  | n + 1, κ, _, _, φ => by
    have heq : sigmaPerm φ =
        Equiv.permCongr (sigmaSumEquiv κ)
          (Equiv.Perm.sumCongr (φ 0) (sigmaPerm fun j => φ j.succ)) := by
      ext ⟨j, r⟩
      · cases j using Fin.cases with
        | zero => rfl
        | succ j₀ => rfl
      · cases j using Fin.cases with
        | zero => rfl
        | succ j₀ => rfl
    rw [heq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
      sign_sigmaPerm (fun j => φ j.succ), Fin.prod_univ_succ]

end PermHelpers

section Embedding

/-- Join two `PiTensorProduct` factors into a single `PiTensorProduct` over `α ⊕ β`. -/
private noncomputable def piTensorJoin (k V α β : Type*) [CommRing k]
    [AddCommGroup V] [Module k V] :
    (⨂[k] _ : α, V) →ₗ[k] (⨂[k] _ : β, V) →ₗ[k] (⨂[k] _ : α ⊕ β, V) :=
  PiTensorProduct.lift
    { toFun := fun f =>
        PiTensorProduct.lift
          { toFun := fun g => PiTensorProduct.tprod k (Sum.elim f g)
            map_update_add' := fun g b y₁ y₂ => by
              classical
              have h1 : Sum.elim f (𝒞               g b (y₁ + y₂)) =
                  𝒞               (Sum.elim f g) (Sum.inr b) (y₁ + y₂) := by
                ext x; rcases x with a | b' <;> simp [𝒶                    ]
              have h2 : Sum.elim f (𝒞               g b y₁) =
                  𝒞               (Sum.elim f g) (Sum.inr b) y₁ := by
                ext x; rcases x with a | b' <;> simp [𝒶                    ]
              have h3 : Sum.elim f (𝒞               g b y₂) =
                  𝒞               (Sum.elim f g) (Sum.inr b) y₂ := by
                ext x; rcases x with a | b' <;> simp [𝒶                    ]
              rw [h1, h2, h3, MultilinearMap.map_update_add]
            map_update_smul' := fun g b c y => by
              classical
              have h1 : Sum.elim f (𝒞               g b (c • y)) =
                  𝒞               (Sum.elim f g) (Sum.inr b) (c • y) := by
                ext x; rcases x with a | b' <;> simp [𝒶                    ]
              have h2 : Sum.elim f (𝒞               g b y) =
                  𝒞               (Sum.elim f g) (Sum.inr b) y := by
                ext x; rcases x with a | b' <;> simp [𝒶                    ]
              rw [h1, h2, MultilinearMap.map_update_smul] }
      map_update_add' := fun f a x₁ x₂ => by
        classical
        apply PiTensorProduct.ext
        ext g
        simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.coe_mk, LinearMap.add_apply,
          PiTensorProduct.lift.tprod]
        have h1 : Sum.elim (𝒞               f a (x₁ + x₂)) g =
            𝒞               (Sum.elim f g) (Sum.inl a) (x₁ + x₂) := by
          ext x; rcases x with a' | b <;> simp [𝒶                    ]
        have h2 : Sum.elim (𝒞               f a x₁) g =
            𝒞               (Sum.elim f g) (Sum.inl a) x₁ := by
          ext x; rcases x with a' | b <;> simp [𝒶                    ]
        have h3 : Sum.elim (𝒞               f a x₂) g =
            𝒞               (Sum.elim f g) (Sum.inl a) x₂ := by
          ext x; rcases x with a' | b <;> simp [𝒶                    ]
        rw [h1, h2, h3, MultilinearMap.map_update_add]
      map_update_smul' := fun f a c x => by
        classical
        apply PiTensorProduct.ext
        ext g
        simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.coe_mk, LinearMap.smul_apply,
          PiTensorProduct.lift.tprod]
        have h1 : Sum.elim (𝒞               f a (c • x)) g =
            𝒞               (Sum.elim f g) (Sum.inl a) (c • x) := by
          ext x'; rcases x' with a' | b <;> simp [𝒶                    ]
        have h2 : Sum.elim (𝒞               f a x) g =
            𝒞               (Sum.elim f g) (Sum.inl a) x := by
          ext x'; rcases x' with a' | b <;> simp [𝒶                    ]
        rw [h1, h2, MultilinearMap.map_update_smul] }

@[simp]
private lemma piTensorJoin_tprod (k V α β : Type*) [CommRing k]
    [AddCommGroup V] [Module k V] (f : α → V) (g : β → V) :
    piTensorJoin k V α β (PiTensorProduct.tprod k f) (PiTensorProduct.tprod k g) =
      PiTensorProduct.tprod k (Sum.elim f g) := by
  dsimp [piTensorJoin]
  rw [PiTensorProduct.lift.tprod]
  simp only [MultilinearMap.coe_mk, PiTensorProduct.lift.tprod]

private lemma piTensorJoin_naturality {k V W α β : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (x : ⨂[k] _ : α, V) (y : ⨂[k] _ : β, V) :
    piTensorJoin k W α β ((PiTensorProduct.map fun _ => f) x)
        ((PiTensorProduct.map fun _ => f) y) =
      (PiTensorProduct.map fun _ => f) (piTensorJoin k V α β x y) := by
  have h1 : ((LinearMap.llcomp k (⨂[k] _ : β, V) (⨂[k] _ : β, W) (⨂[k] _ : α ⊕ β, W)).flip
        (PiTensorProduct.map fun _ => f)).comp
        ((piTensorJoin k W α β).comp (PiTensorProduct.map fun _ => f)) =
      (LinearMap.llcomp k (⨂[k] _ : β, V) (⨂[k] _ : α ⊕ β, V) (⨂[k] _ : α ⊕ β, W)
        (PiTensorProduct.map fun _ => f)).comp (piTensorJoin k V α β) := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro u
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.llcomp_apply, PiTensorProduct.map_tprod, piTensorJoin_tprod]
    apply congrArg (PiTensorProduct.tprod k)
    ext a; rcases a with a | b <;> rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun h1 x) y

/-- Flatten a `PiTensorProduct` over `Fin n` of `PiTensorProduct`s of `V`. -/
private noncomputable def piTensorFlattenFin (k V : Type*) [CommRing k]
    [AddCommGroup V] [Module k V] :
    ∀ (n : ℕ) (κ : Fin n → Type 0),
      (⨂[k] j : Fin n, ⨂[k] _ : κ j, V) →ₗ[k] (⨂[k] _ : (Σ j : Fin n, κ j), V)
  | 0, κ =>
    PiTensorProduct.lift <| MultilinearMap.constOfIsEmpty k _ <|
      PiTensorProduct.tprod k fun p => Fin.elim0 p.1
  | n + 1, κ =>
    PiTensorProduct.lift
      { toFun := fun f =>
          (PiTensorProduct.reindex k (fun _ => V) (sigmaSumEquiv κ)).toLinearMap
            (piTensorJoin k V (κ 0) (Σ j : Fin n, κ j.succ) (f 0)
              (piTensorFlattenFin k V n (fun j => κ j.succ)
                (PiTensorProduct.tprod k fun j => f j.succ)))
        map_update_add' := fun f j x y => by
          cases j using Fin.cases with
          | zero =>
            simp only [𝒪                   , 𝒜                     (Fin.succ_ne_zero _),
              map_add, LinearMap.add_apply]
          | succ j₀ =>
            have h0 : 𝒞               f j₀.succ (x + y) 0 = f 0 :=
              𝒜                     (Fin.succ_ne_zero j₀).symm _ _
            have h0x : 𝒞               f j₀.succ x 0 = f 0 :=
              𝒜                     (Fin.succ_ne_zero j₀).symm _ _
            have h0y : 𝒞               f j₀.succ y 0 = f 0 :=
              𝒜                     (Fin.succ_ne_zero j₀).symm _ _
            have h1 : (fun j : Fin n => 𝒞               f j₀.succ (x + y) j.succ) =
                𝒞               (fun j : Fin n => f j.succ) j₀ (x + y) := by
              ext j; by_cases hj : j = j₀
              · subst hj; rw [𝒪                   , 𝒪                   ]
              · rw [𝒜                     (fun h => hj (Fin.succ_inj.mp h)), 𝒜                     hj]
            have h2 : (fun j : Fin n => 𝒞               f j₀.succ x j.succ) =
                𝒞               (fun j : Fin n => f j.succ) j₀ x := by
              ext j; by_cases hj : j = j₀
              · subst hj; rw [𝒪                   , 𝒪                   ]
              · rw [𝒜                     (fun h => hj (Fin.succ_inj.mp h)), 𝒜                     hj]
            have h3 : (fun j : Fin n => 𝒞               f j₀.succ y j.succ) =
                𝒞               (fun j : Fin n => f j.succ) j₀ y := by
              ext j; by_cases hj : j = j₀
              · subst hj; rw [𝒪                   , 𝒪                   ]
              · rw [𝒜                     (fun h => hj (Fin.succ_inj.mp h)), 𝒜                     hj]
            rw [h0, h0x, h0y, h1, h2, h3, MultilinearMap.map_update_add, map_add, map_add, map_add]
        map_update_smul' := fun f j c x => by
          cases j using Fin.cases with
          | zero =>
            simp only [𝒪                   , 𝒜                     (Fin.succ_ne_zero _),
              map_smul, LinearMap.smul_apply]
          | succ j₀ =>
            have h0 : 𝒞               f j₀.succ (c • x) 0 = f 0 :=
              𝒜                     (Fin.succ_ne_zero j₀).symm _ _
            have h0x : 𝒞               f j₀.succ x 0 = f 0 :=
              𝒜                     (Fin.succ_ne_zero j₀).symm _ _
            have h1 : (fun j : Fin n => 𝒞               f j₀.succ (c • x) j.succ) =
                𝒞               (fun j : Fin n => f j.succ) j₀ (c • x) := by
              ext j; by_cases hj : j = j₀
              · subst hj; rw [𝒪                   , 𝒪                   ]
              · rw [𝒜                     (fun h => hj (Fin.succ_inj.mp h)), 𝒜                     hj]
            have h2 : (fun j : Fin n => 𝒞               f j₀.succ x j.succ) =
                𝒞               (fun j : Fin n => f j.succ) j₀ x := by
              ext j; by_cases hj : j = j₀
              · subst hj; rw [𝒪                   , 𝒪                   ]
              · rw [𝒜                     (fun h => hj (Fin.succ_inj.mp h)), 𝒜                     hj]
            rw [h0, h0x, h1, h2, MultilinearMap.map_update_smul, map_smul, map_smul, map_smul] }

@[simp]
private lemma piTensorFlattenFin_tprod (k V : Type*) [CommRing k]
    [AddCommGroup V] [Module k V] :
    ∀ (n : ℕ) (κ : Fin n → Type 0) (v : ∀ j : Fin n, κ j → V),
      piTensorFlattenFin k V n κ (PiTensorProduct.tprod k fun j => PiTensorProduct.tprod k (v j)) =
        PiTensorProduct.tprod k fun p => v p.1 p.2
  | 0, κ, v => by
    dsimp [piTensorFlattenFin]
    rw [PiTensorProduct.lift.tprod]
    apply congrArg (PiTensorProduct.tprod k)
    ext ⟨j, _⟩
    exact Fin.elim0 j
  | n + 1, κ, v => by
    dsimp [piTensorFlattenFin]
    rw [PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.coe_mk]
    rw [piTensorFlattenFin_tprod k V n (fun j => κ j.succ) (fun j => v j.succ)]
    rw [piTensorJoin_tprod, PiTensorProduct.reindex_tprod]
    congr 1
    ext ⟨j, r⟩
    cases j using Fin.cases <;> rfl

private lemma piTensorFlattenFin_naturality {k V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) :
    ∀ (n : ℕ) (κ : Fin n → Type 0),
      (piTensorFlattenFin k W n κ).comp
          (PiTensorProduct.map fun j => PiTensorProduct.map fun (_ : κ j) => f) =
        (PiTensorProduct.map fun (_ : Σ j : Fin n, κ j) => f).comp
          (piTensorFlattenFin k V n κ)
  | 0, κ => by
    apply PiTensorProduct.ext; ext x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, piTensorFlattenFin, PiTensorProduct.lift.tprod,
      MultilinearMap.constOfIsEmpty_apply, 𝓿                   ]
    apply congrArg (PiTensorProduct.tprod k); ext ⟨j, _⟩; exact Fin.elim0 j
  | n + 1, κ => by
    apply PiTensorProduct.ext; ext x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod]
    dsimp [piTensorFlattenFin]
    rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.coe_mk]
    have htail :
        piTensorFlattenFin k W n (fun j => κ j.succ)
            (PiTensorProduct.tprod k fun j =>
              (PiTensorProduct.map fun _ => f) (x j.succ)) =
          (PiTensorProduct.map fun _ => f)
            (piTensorFlattenFin k V n (fun j => κ j.succ)
              (PiTensorProduct.tprod k fun j => x j.succ)) := by
      have hnat := LinearMap.congr_fun
        (piTensorFlattenFin_naturality f n (fun j => κ j.succ))
        (PiTensorProduct.tprod k fun j => x j.succ)
      simpa only [LinearMap.comp_apply, PiTensorProduct.map_tprod] using hnat
    rw [htail, piTensorJoin_naturality]
    have hreindex :
        (PiTensorProduct.reindex k (fun _ => W) (sigmaSumEquiv κ)).toLinearMap.comp
            (PiTensorProduct.map fun (_ : κ 0 ⊕ Σ j : Fin n, κ j.succ) => f) =
          (PiTensorProduct.map fun (_ : Σ j : Fin (n + 1), κ j) => f).comp
            (PiTensorProduct.reindex k (fun _ => V) (sigmaSumEquiv κ)).toLinearMap := by
      apply PiTensorProduct.ext; ext z
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        PiTensorProduct.map_tprod, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
    exact LinearMap.congr_fun hreindex _

/-- Bijection between column-indexed cells `Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j)`
and the cells `↥μ.cells` of a Young diagram `μ`. -/
private def colCellEquiv (μ : YoungDiagram) :
    (Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j)) ≃ ↥μ.cells where
  toFun p := ⟨(p.2.1, p.1.1), μ.mem_iff_lt_colLen.mpr p.2.isLt⟩
  invFun c :=
    ⟨⟨c.1.2, μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (𝓚           c.1.1) le_rfl c.2)⟩,
     ⟨c.1.1, μ.mem_iff_lt_colLen.mp c.2⟩⟩
  left_inv p := by rcases p with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩; rfl
  right_inv c := by rcases c with ⟨⟨i, j⟩, hc⟩; rfl

private noncomputable def abwToPi (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) :
    ABWTensor k V μ →ₗ[k] ⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def abwTprod {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {μ : YoungDiagram} (f : ∀ j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) :
    ABWTensor k V μ :=
  PiTensorProduct.tprod k f

@[simp]
private lemma abwToPi_abwTprod {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {μ : YoungDiagram} (f : ∀ j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) :
    abwToPi k V μ (abwTprod f) = PiTensorProduct.tprod k f :=
  rfl

private lemma abwTprod_update_add {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {μ : YoungDiagram} (f : ∀ c : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen c) V)
    (c₀ : Fin (μ.rowLen 0)) (w₁ w₂ : ⋀[k]^(μ.colLen c₀) V) :
    (abwTprod (𝒞               f c₀ (w₁ + w₂)) : ABWTensor k V μ) =
      abwTprod (𝒞               f c₀ w₁) + abwTprod (𝒞               f c₀ w₂) :=
  (PiTensorProduct.tprod k).map_update_add f c₀ w₁ w₂

private lemma abwTprod_update_smul {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {μ : YoungDiagram} (f : ∀ c : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen c) V)
    (c₀ : Fin (μ.rowLen 0)) (r : k) (w : ⋀[k]^(μ.colLen c₀) V) :
    (abwTprod (𝒞               f c₀ (r • w)) : ABWTensor k V μ) =
      r • abwTprod (𝒞               f c₀ w) :=
  (PiTensorProduct.tprod k).map_update_smul f c₀ r w

private lemma abwTprod_update_zero {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {μ : YoungDiagram} (f : ∀ c : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen c) V)
    (c₀ : Fin (μ.rowLen 0)) :
    (abwTprod (𝒞               f c₀ 0) : ABWTensor k V μ) = 0 :=
  (PiTensorProduct.tprod k).map_update_zero f c₀

/-- Column antisymmetrization embedding `ABWTensor k V μ →ₗ[k] YoungTensor k V μ`. -/
private noncomputable def abwEmbed (k V : Type*) [CommRing k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) :
    ABWTensor k V μ →ₗ[k] YoungTensor k V μ :=
  ((PiTensorProduct.reindex k (fun _ => V) (colCellEquiv μ)).toLinearMap.comp
    ((piTensorFlattenFin k V (μ.rowLen 0) (fun j => Fin (μ.colLen j))).comp
      (PiTensorProduct.map fun j => exteriorPower.toTensorPower k V (μ.colLen j)))).comp
    (abwToPi k V μ)

/-- Subgroup of column-preserving permutations of `↥μ.cells` identified with `∀ j, Perm (Fin (μ.colLen j))`. -/
private noncomputable def colPermEquiv (μ : YoungDiagram) :
    { τ : Equiv.Perm ↥μ.cells // ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2 } ≃
      ∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j)) := by
  classical
  refine
    { toFun := fun ⟨τ, hτ⟩ j =>
        let f : Fin (μ.colLen j) → Fin (μ.colLen j) := fun r =>
          ⟨((τ (colCellEquiv μ ⟨j, r⟩)).1.1), μ.mem_iff_lt_colLen.mp (by
            have hcol : (τ (colCellEquiv μ ⟨j, r⟩)).1.2 = j.1 := hτ _
            have hmem : (τ (colCellEquiv μ ⟨j, r⟩)).1 ∈ μ := (τ (colCellEquiv μ ⟨j, r⟩)).2
            rw [← hcol]; exact hmem)⟩
        have hinj : 𝒴                  f := fun r₁ r₂ hr => by
          have h12 : τ (colCellEquiv μ ⟨j, r₁⟩) = τ (colCellEquiv μ ⟨j, r₂⟩) := by
            apply Subtype.ext
            apply Prod.ext
            · exact congrArg Fin.val hr
            · exact (hτ (colCellEquiv μ ⟨j, r₁⟩)).trans (hτ (colCellEquiv μ ⟨j, r₂⟩)).symm
          have h3 : (⟨j, r₁⟩ : Σ j' : Fin (μ.rowLen 0), Fin (μ.colLen j')) = ⟨j, r₂⟩ :=
            (colCellEquiv μ).injective (τ.injective h12)
          cases (eq_of_heq (Sigma.mk.inj_iff.mp h3).2)
          rfl
        Equiv.ofBijective f ((𝒰                                        f).mpr ⟨hinj, rfl⟩)
      invFun := fun φ =>
        ⟨Equiv.permCongr (colCellEquiv μ) (sigmaPerm φ), fun c => by
          rcases c with ⟨⟨i, j⟩, hc⟩
          simp [colCellEquiv, sigmaPerm]⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        ext c
        · rcases c with ⟨⟨i, j⟩, hc⟩
          simp [Equiv.permCongr_apply, colCellEquiv, sigmaPerm]
        · rcases c with ⟨⟨i, j⟩, hc⟩
          simp only [Equiv.permCongr_apply, colCellEquiv, sigmaPerm]
          exact (hτ ⟨(i, j), hc⟩).symm
      right_inv := fun φ => by
        ext j r
        simp [colCellEquiv, sigmaPerm] }

private lemma colPermEquiv_sign (μ : YoungDiagram)
    (τ : { τ : Equiv.Perm ↥μ.cells // ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2 }) :
    Equiv.Perm.sign τ.1 = ∏ j : Fin (μ.rowLen 0), Equiv.Perm.sign (colPermEquiv μ τ j) := by
  have heq : τ.1 = Equiv.permCongr (colCellEquiv μ) (sigmaPerm (colPermEquiv μ τ)) := by
    have h := (colPermEquiv μ).left_inv τ
    exact congrArg Subtype.val h.symm
  conv_lhs => rw [heq]
  rw [Equiv.Perm.sign_permCongr, sign_sigmaPerm]

private lemma colPermEquiv_apply (μ : YoungDiagram)
    (τ : { τ : Equiv.Perm ↥μ.cells // ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2 })
    (p : Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j)) :
    (colCellEquiv μ).symm (τ.1 (colCellEquiv μ p)) = ⟨p.1, colPermEquiv μ τ p.1 p.2⟩ := by
  have heq : τ.1 = Equiv.permCongr (colCellEquiv μ) (sigmaPerm (colPermEquiv μ τ)) :=
    congrArg Subtype.val ((colPermEquiv μ).left_inv τ).symm
  rw [heq]
  simp [Equiv.permCongr_apply, sigmaPerm]

private lemma tprod_smul_univ {ι k V : Type*} [Fintype ι] [DecidableEq ι] [CommRing k]
    [AddCommGroup V] [Module k V] (c : ι → k) (v : ι → V) :
    PiTensorProduct.tprod k (fun i => c i • v i) = (∏ i, c i) • PiTensorProduct.tprod k v :=
  (PiTensorProduct.tprod k).map_smul_univ c v

private lemma colAntisymmetrizer_tprod (k V : Type*) [CommRing k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) (x : ↥μ.cells → V) :
    colAntisymmetrizer k V μ (PiTensorProduct.tprod k x) =
      letI := Classical.decPred fun τ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2
      ∑ τ ∈ 𝒢.filter           fun τ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2,
        ((Equiv.Perm.sign τ : ℤ) : k) • PiTensorProduct.tprod k (fun c => x (τ c)) := by
  classical
  dsimp [colAntisymmetrizer, permAct]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod]
  refine 𝓃              (fun τ _ => τ.symm) ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [𝒥                , 𝒩              , true_and] at hτ ⊢
    intro c
    have h := hτ (τ.symm c)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  · intro τ₁ _ τ₂ _ h
    exact Equiv.symm_bijective.injective h
  · intro τ hτ
    refine ⟨τ.symm, ?_, by simp⟩
    simp only [𝒥                , 𝒩              , true_and] at hτ ⊢
    intro c
    have h := hτ (τ.symm c)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  · intro τ _
    simp

private lemma abwEmbed_abwTprod (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (v : ∀ j : Fin (μ.rowLen 0), Fin (μ.colLen j) → V) :
    abwEmbed k V μ (abwTprod fun j => exteriorPower.ιMulti k (μ.colLen j) (v j)) =
      colAntisymmetrizer k V μ
        (PiTensorProduct.tprod k fun c => v ((colCellEquiv μ).symm c).1 ((colCellEquiv μ).symm c).2) := by
  classical
  dsimp only [abwEmbed]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, abwToPi_abwTprod]
  simp only [PiTensorProduct.map_tprod, exteriorPower.toTensorPower_apply_ιMulti]
  rw [(PiTensorProduct.tprod k).map_sum]
  simp only [map_sum]
  have heval : ∀ φ : ∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j)),
      (PiTensorProduct.reindex k (fun _ => V) (colCellEquiv μ))
          (piTensorFlattenFin k V (μ.rowLen 0) (fun j => Fin (μ.colLen j))
            (PiTensorProduct.tprod k fun j =>
              Equiv.Perm.sign (φ j) • PiTensorProduct.tprod k fun r => v j (φ j r))) =
        (((∏ j : Fin (μ.rowLen 0), Equiv.Perm.sign (φ j) : ℤˣ) : ℤ) : k) •
          PiTensorProduct.tprod k fun c =>
            v ((colCellEquiv μ).symm c).1 (φ ((colCellEquiv μ).symm c).1 ((colCellEquiv μ).symm c).2) := by
    intro φ
    have hsm : (PiTensorProduct.tprod k fun j =>
          (Equiv.Perm.sign (φ j) • PiTensorProduct.tprod k fun r => v j (φ j r))) =
        (∏ j : Fin (μ.rowLen 0), ((Equiv.Perm.sign (φ j) : ℤ) : k)) •
          (PiTensorProduct.tprod k fun j => PiTensorProduct.tprod k fun r => v j (φ j r)) := by
      have h1 : (fun j : Fin (μ.rowLen 0) =>
            Equiv.Perm.sign (φ j) • PiTensorProduct.tprod k fun r => v j (φ j r)) =
          fun j => ((Equiv.Perm.sign (φ j) : ℤ) : k) • PiTensorProduct.tprod k fun r => v j (φ j r) := by
        funext j; rw [Units.smul_def, 𝓫                     ]
      rw [h1, (PiTensorProduct.tprod k).map_smul_univ
        (fun j => ((Equiv.Perm.sign (φ j) : ℤ) : k))
        (fun j => PiTensorProduct.tprod k fun r => v j (φ j r))]
    rw [hsm, LinearMap.map_smul, LinearEquiv.map_smul, piTensorFlattenFin_tprod,
      PiTensorProduct.reindex_tprod]
    congr 1
    simp [Units.coe_prod, Int.cast_prod]
  simp_rw [LinearEquiv.coe_coe, heval]
  rw [colAntisymmetrizer_tprod]
  let S := @𝔒             (Equiv.Perm ↥μ.cells)
    (fun τ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2)
    (Classical.decPred _) 𝒢          
  change _ = ∑ τ ∈ S, _
  rw [← 𝓀                   S]
  refine 𝓃              (fun φ _ => ⟨((colPermEquiv μ).symm φ).1, by
      simp only [S, 𝒥                , 𝒩              , true_and]
      exact ((colPermEquiv μ).symm φ).2⟩) ?_ ?_ ?_ ?_
  · intro φ _; exact 𝒩               _
  · intro φ₁ _ φ₂ _ h
    exact (colPermEquiv μ).symm.injective
      (Subtype.ext (congrArg (Subtype.val : ↥S → Equiv.Perm ↥μ.cells) h))
  · rintro ⟨τ, hτ⟩ _
    have hmem : ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2 := by
      simpa only [S, 𝒥                , 𝒩              , true_and] using hτ
    refine ⟨colPermEquiv μ ⟨τ, hmem⟩, 𝒩               _, ?_⟩
    apply Subtype.ext
    exact congrArg (fun x : { τ : Equiv.Perm ↥μ.cells // ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2 } => x.1)
      ((colPermEquiv μ).symm_apply_apply ⟨τ, hmem⟩)
  · intro φ _
    have hsign := colPermEquiv_sign μ ((colPermEquiv μ).symm φ)
    rw [(colPermEquiv μ).apply_symm_apply] at hsign
    rw [hsign]
    congr 2

private lemma abwEmbed_tprod (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (v : ∀ j : Fin (μ.rowLen 0), Fin (μ.colLen j) → V) :
    abwEmbed k V μ (PiTensorProduct.tprod k fun j => exteriorPower.ιMulti k (μ.colLen j) (v j)) =
      colAntisymmetrizer k V μ
        (PiTensorProduct.tprod k fun c => v ((colCellEquiv μ).symm c).1 ((colCellEquiv μ).symm c).2) :=
  abwEmbed_abwTprod k V μ v

private lemma abwEmbed_col_tprod (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (x : ↥μ.cells → V) :
    colAntisymmetrizer k V μ (PiTensorProduct.tprod k x) =
      abwEmbed k V μ
        (PiTensorProduct.tprod k fun j =>
          exteriorPower.ιMulti k (μ.colLen j) fun r => x (colCellEquiv μ ⟨j, r⟩)) := by
  rw [abwEmbed_tprod]
  congr 2

private lemma abwTensor_ιMulti_span_eq_top (k V : Type*) [CommRing k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) :
    Submodule.span k { z : ABWTensor k V μ |
      ∃ v : ∀ j : Fin (μ.rowLen 0), Fin (μ.colLen j) → V,
        z = PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) =>
          exteriorPower.ιMulti k (μ.colLen j) (v j) } = ⊤ := by
  let S : Submodule k (ABWTensor k V μ) := Submodule.span k { z : ABWTensor k V μ |
    ∃ v : ∀ j : Fin (μ.rowLen 0), Fin (μ.colLen j) → V,
      z = PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) =>
        exteriorPower.ιMulti k (μ.colLen j) (v j) }
  have hstep : ∀ (m : ℕ) (hm : m ≤ μ.rowLen 0) (f : ∀ j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V),
      (∀ j : Fin (μ.rowLen 0), m ≤ j.1 → ∃ u : Fin (μ.colLen j) → V,
        f j = exteriorPower.ιMulti k (μ.colLen j) u) →
      (PiTensorProduct.tprod k f : ABWTensor k V μ) ∈ S := by
    intro m hm
    induction m with
    | zero =>
      intro f hf
      choose u hu using fun j => hf j (𝓚           j.1)
      exact Submodule.subset_span ⟨u, by congr 1; exact funext hu⟩
    | succ m ih =>
      intro f hf
      let j₀ : Fin (μ.rowLen 0) := ⟨m, hm⟩
      have hmem : f j₀ ∈ Submodule.span k (𝒾         (exteriorPower.ιMulti k (μ.colLen j₀))) := by
        rw [exteriorPower.ιMulti_span]; trivial
      have hupd : ∀ w : ⋀[k]^(μ.colLen j₀) V,
          w ∈ Submodule.span k (𝒾         (exteriorPower.ιMulti k (μ.colLen j₀))) →
          (PiTensorProduct.tprod k (𝒞               f j₀ w) : ABWTensor k V μ) ∈ S := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨u₀, rfl⟩
          refine ih (𝓠                 hm) (𝒞               f j₀ (exteriorPower.ιMulti k _ u₀)) ?_
          intro j hj
          by_cases hjj : j = j₀
          · subst hjj; exact ⟨u₀, by simp⟩
          · rw [𝒜                     hjj]
            apply hf j
            have hne : j.1 ≠ m := fun heq => hjj (Fin.ext heq)
            omega
        | zero =>
          have h0 : (PiTensorProduct.tprod k (𝒞               f j₀ 0) : ABWTensor k V μ) = 0 :=
            (PiTensorProduct.tprod k).map_update_zero f j₀
          rw [h0]
          exact S.zero_mem
        | add x y _ _ h1 h2 =>
          have hadd : (PiTensorProduct.tprod k (𝒞               f j₀ (x + y)) : ABWTensor k V μ) =
              (PiTensorProduct.tprod k (𝒞               f j₀ x) : ABWTensor k V μ) +
              (PiTensorProduct.tprod k (𝒞               f j₀ y) : ABWTensor k V μ) :=
            (PiTensorProduct.tprod k).map_update_add f j₀ x y
          rw [hadd]
          exact S.add_mem h1 h2
        | smul c x _ h1 =>
          have hsmul : (PiTensorProduct.tprod k (𝒞               f j₀ (c • x)) : ABWTensor k V μ) =
              c • (PiTensorProduct.tprod k (𝒞               f j₀ x) : ABWTensor k V μ) :=
            (PiTensorProduct.tprod k).map_update_smul f j₀ c x
          rw [hsmul]
          exact S.smul_mem c h1
      simpa only [𝓎                      ] using hupd (f j₀) hmem
  let S' : Submodule k (⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) :=
    { carrier := S.carrier
      add_mem' := S.add_mem'
      zero_mem' := S.zero_mem'
      smul_mem' := S.smul_mem' }
  have htop : (⊤ : Submodule k (⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V)) ≤ S' := by
    rw [← PiTensorProduct.span_tprod_eq_top (R := k), Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact hstep (μ.rowLen 0) le_rfl g fun j hj => absurd j.isLt (not_lt.mpr hj)
  change S = ⊤
  rw [eq_top_iff]
  intro z _
  exact htop (trivial : z ∈ (⊤ : Submodule k (⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V)))

private lemma range_abwEmbed (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) :
    LinearMap.range (abwEmbed k V μ) = LinearMap.range (colAntisymmetrizer k V μ) := by
  apply le_antisymm
  · rw [LinearMap.range_le_iff_comap, ← top_le_iff,
      ← abwTensor_ιMulti_span_eq_top k V μ, Submodule.span_le]
    rintro z ⟨v, hz⟩
    have hmem : z ∈ Submodule.comap (abwEmbed k V μ) (LinearMap.range (colAntisymmetrizer k V μ)) := by
      rw [Submodule.mem_comap]
      have heq : abwEmbed k V μ z =
          colAntisymmetrizer k V μ
            (PiTensorProduct.tprod k fun c => v ((colCellEquiv μ).symm c).1 ((colCellEquiv μ).symm c).2) := by
        rw [← abwEmbed_tprod k V μ v]
        exact congrArg (abwEmbed k V μ) hz
      rw [heq]
      exact LinearMap.mem_range_self _ _
    exact hmem
  · rw [LinearMap.range_le_iff_comap, ← top_le_iff,
      ← PiTensorProduct.span_tprod_eq_top (R := k), Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, abwEmbed_col_tprod]
    exact LinearMap.mem_range_self _ _

private lemma toTensorPower_naturality {k V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (d : ℕ) :
    (exteriorPower.toTensorPower k W d).comp (exteriorPower.map d f) =
      (PiTensorProduct.map fun (_ : Fin d) => f).comp (exteriorPower.toTensorPower k V d) := by
  apply LinearMap.ext_on (exteriorPower.ιMulti_span k d V)
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.toTensorPower_apply_ιMulti, map_sum, LinearMap.map_smul_of_tower,
    PiTensorProduct.map_tprod, 𝒲                  ]

private lemma abwEmbed_naturality {k V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (μ : YoungDiagram) (f : V →ₗ[k] W) :
    (abwEmbed k W μ).comp (abwMap k μ f) =
      (youngTensorMap k μ f).comp (abwEmbed k V μ) := by
  apply LinearMap.ext_on (abwTensor_ιMulti_span_eq_top k V μ)
  rintro z ⟨v, hz⟩
  have hz' : z = abwTprod fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen j) (v j) := hz
  have habwMap_tprod : ∀ u : ∀ j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V,
      abwMap k μ f (abwTprod u) = abwTprod fun j => exteriorPower.map (μ.colLen j) f (u j) :=
    fun u => PiTensorProduct.map_tprod _ u
  have hmap1 :
      (PiTensorProduct.map fun j : Fin (μ.rowLen 0) => exteriorPower.toTensorPower k W (μ.colLen j)).comp
          (PiTensorProduct.map fun j : Fin (μ.rowLen 0) => exteriorPower.map (μ.colLen j) f) =
        (PiTensorProduct.map fun j : Fin (μ.rowLen 0) =>
            (PiTensorProduct.map fun (_ : Fin (μ.colLen j)) => f)).comp
          (PiTensorProduct.map fun j : Fin (μ.rowLen 0) => exteriorPower.toTensorPower k V (μ.colLen j)) := by
    apply PiTensorProduct.ext; ext g
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod]
    congr 1; ext j
    exact LinearMap.congr_fun (toTensorPower_naturality f (μ.colLen j)) (g j)
  have hflat := piTensorFlattenFin_naturality f (μ.rowLen 0) (fun j => Fin (μ.colLen j))
  have hreindex :
      (PiTensorProduct.reindex k (fun _ => W) (colCellEquiv μ)).toLinearMap.comp
          (PiTensorProduct.map fun (_ : Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j)) => f) =
        (PiTensorProduct.map fun (_ : ↥μ.cells) => f).comp
          (PiTensorProduct.reindex k (fun _ => V) (colCellEquiv μ)).toLinearMap := by
    apply PiTensorProduct.ext; ext x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  have hstep1 :
      (PiTensorProduct.map fun j : Fin (μ.rowLen 0) => exteriorPower.toTensorPower k W (μ.colLen j))
        (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) =>
          exteriorPower.map (μ.colLen j) f (exteriorPower.ιMulti k (μ.colLen j) (v j))) =
      (PiTensorProduct.map fun j : Fin (μ.rowLen 0) => PiTensorProduct.map fun (_ : Fin (μ.colLen j)) => f)
        ((PiTensorProduct.map fun j : Fin (μ.rowLen 0) => exteriorPower.toTensorPower k V (μ.colLen j))
          (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen j) (v j))) := by
    have h := LinearMap.congr_fun hmap1
      (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen j) (v j))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod] at h
    exact h
  have hstep2 :
      piTensorFlattenFin k W (μ.rowLen 0) (fun j => Fin (μ.colLen j))
        ((PiTensorProduct.map fun j : Fin (μ.rowLen 0) => PiTensorProduct.map fun (_ : Fin (μ.colLen j)) => f)
          ((PiTensorProduct.map fun j : Fin (μ.rowLen 0) => exteriorPower.toTensorPower k V (μ.colLen j))
            (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen j) (v j)))) =
      (PiTensorProduct.map fun (_ : Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j)) => f)
        (piTensorFlattenFin k V (μ.rowLen 0) (fun j => Fin (μ.colLen j))
          ((PiTensorProduct.map fun j : Fin (μ.rowLen 0) => exteriorPower.toTensorPower k V (μ.colLen j))
            (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen j) (v j)))) := by
    have h := LinearMap.congr_fun hflat
      ((PiTensorProduct.map fun j : Fin (μ.rowLen 0) => exteriorPower.toTensorPower k V (μ.colLen j))
        (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen j) (v j)))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
    exact h
  have hstep3 :
      (PiTensorProduct.reindex k (fun _ => W) (colCellEquiv μ)).toLinearMap
        ((PiTensorProduct.map fun (_ : Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j)) => f)
          (piTensorFlattenFin k V (μ.rowLen 0) (fun j => Fin (μ.colLen j))
            ((PiTensorProduct.map fun j : Fin (μ.rowLen 0) => exteriorPower.toTensorPower k V (μ.colLen j))
              (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen j) (v j))))) =
      (PiTensorProduct.map fun (_ : ↥μ.cells) => f)
        ((PiTensorProduct.reindex k (fun _ => V) (colCellEquiv μ)).toLinearMap
          (piTensorFlattenFin k V (μ.rowLen 0) (fun j => Fin (μ.colLen j))
            ((PiTensorProduct.map fun j : Fin (μ.rowLen 0) => exteriorPower.toTensorPower k V (μ.colLen j))
              (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen j) (v j))))) := by
    have h := LinearMap.congr_fun hreindex
      (piTensorFlattenFin k V (μ.rowLen 0) (fun j => Fin (μ.colLen j))
        ((PiTensorProduct.map fun j : Fin (μ.rowLen 0) => exteriorPower.toTensorPower k V (μ.colLen j))
          (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen j) (v j))))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
    exact h
  rw [hz', LinearMap.comp_apply, LinearMap.comp_apply, habwMap_tprod]
  dsimp only [abwEmbed, youngTensorMap]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, abwToPi_abwTprod,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, abwToPi_abwTprod,
    hstep1, hstep2, hstep3]

private lemma permAct_naturality {k V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (μ : YoungDiagram) (σ : Equiv.Perm ↥μ.cells) (f : V →ₗ[k] W) :
    (permAct k W μ σ).comp (youngTensorMap k μ f) =
      (youngTensorMap k μ f).comp (permAct k V μ σ) := by
  apply PiTensorProduct.ext; ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    youngTensorMap, permAct, PiTensorProduct.map_tprod, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod]

private lemma rowSymmetrizer_naturality {k V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (μ : YoungDiagram) (f : V →ₗ[k] W) :
    (rowSymmetrizer k W μ).comp (youngTensorMap k μ f) =
      (youngTensorMap k μ f).comp (rowSymmetrizer k V μ) := by
  classical
  apply LinearMap.ext; intro x
  dsimp [rowSymmetrizer]
  simp only [LinearMap.sum_apply, map_sum]
  refine 𝒱                rfl fun σ _ => ?_
  exact LinearMap.congr_fun (permAct_naturality μ σ f) x

end Embedding

section AbwRelInKer

private lemma permAct_mul (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (σ₁ σ₂ : Equiv.Perm ↥μ.cells) (z : YoungTensor k V μ) :
    permAct k V μ σ₁ (permAct k V μ σ₂ z) = permAct k V μ (σ₁ * σ₂) z := by
  dsimp [permAct]
  exact PiTensorProduct.reindex_reindex σ₂ σ₁ z

private lemma rowSymmetrizer_permAct (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (s : Equiv.Perm ↥μ.cells) (hs : ∀ c : ↥μ.cells, (s c).1.1 = c.1.1)
    (z : YoungTensor k V μ) :
    rowSymmetrizer k V μ (permAct k V μ s z) = rowSymmetrizer k V μ z := by
  classical
  dsimp [rowSymmetrizer]
  simp only [LinearMap.sum_apply, permAct_mul]
  let S := 𝒢.filter           fun σ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (σ c).1.1 = c.1.1
  refine 𝓃              (fun σ _ => σ * s) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [𝒥                , 𝒩              , true_and] at hσ ⊢
    intro c
    exact (hσ (s c)).trans (hs c)
  · intro σ₁ _ σ₂ _ h
    exact mul_right_cancel h
  · intro σ hσ
    simp only [𝒥                , 𝒩              , true_and] at hσ
    refine ⟨σ * s.symm, ?_, by apply Equiv.ext; intro c; simp⟩
    simp only [𝒥                , 𝒩              , true_and]
    intro c
    have hs_inv : (s.symm c).1.1 = c.1.1 := by
      have h := hs (s.symm c)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    exact (hσ (s.symm c)).trans hs_inv
  · intro σ _; rfl

private noncomputable def liftColJ0 (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    (α : Equiv.Perm (Fin (μ.colLen j))) : Equiv.Perm ↥μ.cells := by
  let j₀ : Fin (μ.rowLen 0) := ⟨j, 𝒯                 hj⟩
  exact ((colPermEquiv μ).symm (𝒞               (fun _ => 1) j₀ α)).1

private lemma liftColJ0_col (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    (α : Equiv.Perm (Fin (μ.colLen j))) (c : ↥μ.cells) :
    (liftColJ0 μ hj α c).1.2 = c.1.2 :=
  ((colPermEquiv μ).symm _).2 c

private lemma liftColJ0_sign (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    (α : Equiv.Perm (Fin (μ.colLen j))) :
    Equiv.Perm.sign (liftColJ0 μ hj α) = Equiv.Perm.sign α := by
  let j₀ : Fin (μ.rowLen 0) := ⟨j, 𝒯                 hj⟩
  have h := colPermEquiv_sign μ ((colPermEquiv μ).symm (𝒞               (fun _ => 1) j₀ α))
  rw [(colPermEquiv μ).apply_symm_apply] at h
  change Equiv.Perm.sign (liftColJ0 μ hj α) = _ at h
  rw [h, 𝓪                     j₀]
  · simp [j₀]
  · intro c _ hc; simp [𝒜                     hc]
  · intro hmem; exact absurd (𝒩               j₀) hmem

private noncomputable def liftColJ1 (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    {t : ℕ} (htq : t ≤ μ.colLen (j + 1)) (ρ : Equiv.Perm (Fin t)) : Equiv.Perm ↥μ.cells :=
  let j₁ : Fin (μ.rowLen 0) := ⟨j + 1, hj⟩
  let ρext : Equiv.Perm (Fin (μ.colLen (j + 1))) :=
    Equiv.permCongr (finCongr (𝓇                 htq)) (blockPerm ρ 1)
  ((colPermEquiv μ).symm (𝒞               (fun _ => 1) j₁ ρext)).1

private lemma liftColJ1_col (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    {t : ℕ} (htq : t ≤ μ.colLen (j + 1)) (ρ : Equiv.Perm (Fin t)) (c : ↥μ.cells) :
    (liftColJ1 μ hj htq ρ c).1.2 = c.1.2 :=
  ((colPermEquiv μ).symm _).2 c

private lemma liftColJ1_sign (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    {t : ℕ} (htq : t ≤ μ.colLen (j + 1)) (ρ : Equiv.Perm (Fin t)) :
    Equiv.Perm.sign (liftColJ1 μ hj htq ρ) = Equiv.Perm.sign ρ := by
  let j₁ : Fin (μ.rowLen 0) := ⟨j + 1, hj⟩
  let ρext : Equiv.Perm (Fin (μ.colLen (j + 1))) :=
    Equiv.permCongr (finCongr (𝓇                 htq)) (blockPerm ρ 1)
  dsimp [liftColJ1]
  have h := colPermEquiv_sign μ ((colPermEquiv μ).symm (𝒞               (fun _ => 1) j₁ ρext))
  rw [(colPermEquiv μ).apply_symm_apply] at h
  rw [h, 𝓪                     j₁]
  · simp only [𝒪                   , ρext, Equiv.Perm.sign_permCongr, sign_blockPerm,
      Equiv.Perm.sign_one, mul_one]
  · intro c _ hc; simp [𝒜                     hc]
  · intro hmem; exact absurd (𝒩               j₁) hmem

private lemma liftColJ0_apply_j (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    (α : Equiv.Perm (Fin (μ.colLen j))) (c : ↥μ.cells) (hc : c.1.2 = j) :
    liftColJ0 μ hj α c =
      ⟨((α ⟨c.1.1, by rw [← hc]; exact μ.mem_iff_lt_colLen.mp c.2⟩).1, j),
        μ.mem_iff_lt_colLen.mpr (α ⟨c.1.1, by rw [← hc]; exact μ.mem_iff_lt_colLen.mp c.2⟩).isLt⟩ := by
  let j₀ : Fin (μ.rowLen 0) := ⟨j, 𝒯                 hj⟩
  dsimp [liftColJ0]
  have hci : c.1.1 < μ.colLen j := by rw [← hc]; exact μ.mem_iff_lt_colLen.mp c.2
  have hmem : c = colCellEquiv μ ⟨j₀, ⟨c.1.1, hci⟩⟩ := by
    apply Subtype.ext; exact Prod.ext rfl hc
  conv_lhs => rw [hmem]
  have heq := colPermEquiv_apply μ ((colPermEquiv μ).symm (𝒞               (fun _ => 1) j₀ α))
    ⟨j₀, ⟨c.1.1, hci⟩⟩
  rw [(colPermEquiv μ).apply_symm_apply, 𝒪                   ] at heq
  have heq' := congrArg (colCellEquiv μ) heq
  rw [(colCellEquiv μ).apply_symm_apply] at heq'
  exact heq'

private lemma liftColJ0_apply_ne (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    (α : Equiv.Perm (Fin (μ.colLen j))) (c : ↥μ.cells) (hc : c.1.2 ≠ j) :
    liftColJ0 μ hj α c = c := by
  let j₀ : Fin (μ.rowLen 0) := ⟨j, 𝒯                 hj⟩
  dsimp [liftColJ0]
  let p := (colCellEquiv μ).symm c
  have hp : p.1 ≠ j₀ := fun h => hc (by
    have : p.1.1 = c.1.2 := rfl
    rw [← this, h])
  have heq := colPermEquiv_apply μ ((colPermEquiv μ).symm (𝒞               (fun _ => 1) j₀ α)) p
  rw [(colPermEquiv μ).apply_symm_apply, 𝒜                     hp] at heq
  have heq' := congrArg (colCellEquiv μ) heq
  rw [(colCellEquiv μ).apply_symm_apply] at heq'
  simpa [p] using heq'

private lemma liftColJ1_apply_j1 (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    {t : ℕ} (htq : t ≤ μ.colLen (j + 1)) (ρ : Equiv.Perm (Fin t)) (c : ↥μ.cells)
    (hc : c.1.2 = j + 1) :
    liftColJ1 μ hj htq ρ c =
      ⟨(if hw : c.1.1 < t then (ρ ⟨c.1.1, hw⟩).1 else c.1.1, j + 1),
        μ.mem_iff_lt_colLen.mpr (by
          split_ifs with hw
          · exact (ρ ⟨c.1.1, hw⟩).isLt.trans_le htq
          · rw [← hc]; exact μ.mem_iff_lt_colLen.mp c.2)⟩ := by
  let j₁ : Fin (μ.rowLen 0) := ⟨j + 1, hj⟩
  let ρext : Equiv.Perm (Fin (μ.colLen (j + 1))) :=
    Equiv.permCongr (finCongr (𝓇                 htq)) (blockPerm ρ 1)
  dsimp [liftColJ1]
  have hci : c.1.1 < μ.colLen (j + 1) := by rw [← hc]; exact μ.mem_iff_lt_colLen.mp c.2
  have hmem : c = colCellEquiv μ ⟨j₁, ⟨c.1.1, hci⟩⟩ := by
    apply Subtype.ext; exact Prod.ext rfl hc
  conv_lhs => rw [hmem]
  have heq := colPermEquiv_apply μ ((colPermEquiv μ).symm (𝒞               (fun _ => 1) j₁ ρext))
    ⟨j₁, ⟨c.1.1, hci⟩⟩
  rw [(colPermEquiv μ).apply_symm_apply, 𝒪                   ] at heq
  have heq' := congrArg (colCellEquiv μ) heq
  rw [(colCellEquiv μ).apply_symm_apply] at heq'
  rw [heq']
  dsimp only [colCellEquiv, Equiv.coe_fn_mk, j₁]
  apply Subtype.ext; dsimp only; refine Prod.ext ?_ rfl
  simp only [ρext, Equiv.permCongr_apply]
  by_cases hw : c.1.1 < t
  · rw [dif_pos hw]
    have hcast : (finCongr (𝓇                 htq)).symm ⟨c.1.1, hci⟩ =
        Fin.castAdd (μ.colLen (j + 1) - t) ⟨c.1.1, hw⟩ := by ext; rfl
    rw [hcast, blockPerm_castAdd]
    rfl
  · rw [dif_neg hw]
    have hcast : (finCongr (𝓇                 htq)).symm ⟨c.1.1, hci⟩ =
        Fin.natAdd t ⟨c.1.1 - t, by omega⟩ := by ext; simp; omega
    rw [hcast, blockPerm_natAdd, Equiv.Perm.one_apply]
    simp; omega

private lemma liftColJ1_apply_ne (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    {t : ℕ} (htq : t ≤ μ.colLen (j + 1)) (ρ : Equiv.Perm (Fin t)) (c : ↥μ.cells)
    (hc : c.1.2 ≠ j + 1) :
    liftColJ1 μ hj htq ρ c = c := by
  let j₁ : Fin (μ.rowLen 0) := ⟨j + 1, hj⟩
  let ρext : Equiv.Perm (Fin (μ.colLen (j + 1))) :=
    Equiv.permCongr (finCongr (𝓇                 htq)) (blockPerm ρ 1)
  dsimp [liftColJ1]
  let p := (colCellEquiv μ).symm c
  have hp : p.1 ≠ j₁ := fun h => hc (by
    have : p.1.1 = c.1.2 := rfl
    rw [← this, h])
  have heq := colPermEquiv_apply μ ((colPermEquiv μ).symm (𝒞               (fun _ => 1) j₁ ρext)) p
  rw [(colPermEquiv μ).apply_symm_apply, 𝒜                     hp] at heq
  have heq' := congrArg (colCellEquiv μ) heq
  rw [(colCellEquiv μ).apply_symm_apply] at heq'
  simpa [p] using heq'

private lemma abwBoxElement_eq_sum (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (j : ℕ) (hj : j + 1 < μ.rowLen 0)
    (t : ℕ) (ht1 : 1 ≤ t) (htq : t ≤ μ.colLen (j + 1))
    (x : Fin (μ.colLen j + t) → V) (y : Fin (μ.colLen (j + 1) - t) → V)
    (rest : ∀ c : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen c) V) :
    abwBoxElement k V μ j hj t ht1 htq x y rest =
      letI := Classical.decPred (IsShuffle (μ.colLen j) t)
      ∑ σ ∈ 𝒢.filter           (IsShuffle (μ.colLen j) t),
        ((Equiv.Perm.sign σ : ℤ) : k) •
          abwTprod
            (𝒞              
              (𝒞               rest ⟨j, 𝒯                 hj⟩
                (exteriorPower.ιMulti k (μ.colLen j) fun r => x (σ (Fin.castAdd t r))))
              ⟨j + 1, hj⟩
              (exteriorPower.ιMulti k (μ.colLen (j + 1)) fun w =>
                if hw : (w : ℕ) < t then x (σ (Fin.natAdd (μ.colLen j) ⟨w, hw⟩))
                else y ⟨w - t, by have := w.isLt; omega⟩)) :=
  rfl

private noncomputable def abwBoxCellSlot {V : Type*} (μ : YoungDiagram) (j t : ℕ)
    (x : Fin (μ.colLen j + t) → V) (y : Fin (μ.colLen (j + 1) - t) → V)
    (z : ∀ c : Fin (μ.rowLen 0), Fin (μ.colLen c) → V)
    (π : Equiv.Perm (Fin (μ.colLen j + t))) (τ : Equiv.Perm ↥μ.cells)
    (cell : ↥μ.cells) : V :=
  let cτ := τ cell
  if h0 : cτ.1.2 = j then
    x (π (Fin.castAdd t ⟨cτ.1.1, by have hlt := μ.mem_iff_lt_colLen.mp cτ.2; rwa [h0] at hlt⟩))
  else if h1 : cτ.1.2 = j + 1 then
    if hwt : cτ.1.1 < t then x (π (Fin.natAdd (μ.colLen j) ⟨cτ.1.1, hwt⟩))
    else y ⟨cτ.1.1 - t, by
      have hwq : cτ.1.1 < μ.colLen (j + 1) := by
        have hmem := μ.mem_iff_lt_colLen.mp cτ.2
        rwa [h1] at hmem
      exact Nat.sub_lt_sub_right (𝓈                hwt) hwq⟩
  else
    let col := (colCellEquiv μ).symm cτ
    z col.1 col.2

private noncomputable def abwBoxCellTerm (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (j t : ℕ)
    (x : Fin (μ.colLen j + t) → V) (y : Fin (μ.colLen (j + 1) - t) → V)
    (z : ∀ c : Fin (μ.rowLen 0), Fin (μ.colLen c) → V)
    (π : Equiv.Perm (Fin (μ.colLen j + t))) (τ : Equiv.Perm ↥μ.cells) : YoungTensor k V μ :=
  rowSymmetrizer k V μ (PiTensorProduct.tprod k (abwBoxCellSlot μ j t x y z π τ))

private lemma abwBoxCell_shift (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    {t : ℕ} (htq : t ≤ μ.colLen (j + 1))
    (x : Fin (μ.colLen j + t) → V) (y : Fin (μ.colLen (j + 1) - t) → V)
    (z : ∀ c : Fin (μ.rowLen 0), Fin (μ.colLen c) → V)
    (S_col : Finset (Equiv.Perm ↥μ.cells))
    (hS_col : ∀ τ, τ ∈ S_col ↔ ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2)
    (α : Equiv.Perm (Fin (μ.colLen j))) (ρ : Equiv.Perm (Fin t))
    (σ : { σ : Equiv.Perm (Fin (μ.colLen j + t)) // IsShuffle (μ.colLen j) t σ }) :
    (∑ τ ∈ S_col, (((Equiv.Perm.sign σ.1 * Equiv.Perm.sign τ : ℤ) : k)) •
      abwBoxCellTerm k V μ j t x y z σ.1 τ) =
    ∑ τ ∈ S_col,
      (((Equiv.Perm.sign (σ.1 * blockPerm α ρ) * Equiv.Perm.sign τ : ℤ) : k)) •
        abwBoxCellTerm k V μ j t x y z (σ.1 * blockPerm α ρ) τ := by
  let L : Equiv.Perm ↥μ.cells := liftColJ0 μ hj α.symm * liftColJ1 μ hj htq ρ.symm
  have hL_col : ∀ c : ↥μ.cells, (L c).1.2 = c.1.2 := fun c =>
    (liftColJ0_col μ hj α.symm _).trans (liftColJ1_col μ hj htq ρ.symm c)
  refine 𝓃              (fun τ _ => L * τ) ?_ ?_ ?_ ?_
  · intro τ hτ
    refine (hS_col _).mpr fun c => ?_
    exact (hL_col (τ c)).trans ((hS_col τ).mp hτ c)
  · intro τ₁ _ τ₂ _ h
    exact mul_left_cancel h
  · intro τ hτ
    refine ⟨L.symm * τ, (hS_col _).mpr fun c => ?_, Equiv.ext fun c => by simp⟩
    have hL_inv : ∀ d : ↥μ.cells, (L.symm d).1.2 = d.1.2 := fun d => by
      have := hL_col (L.symm d); rw [Equiv.apply_symm_apply] at this; exact this.symm
    exact (hL_inv (τ c)).trans ((hS_col τ).mp hτ c)
  · intro τ _
    have hsq : ∀ u : ℤˣ, u * u = 1 := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
    have hsign : Equiv.Perm.sign σ.1 * Equiv.Perm.sign τ =
        Equiv.Perm.sign (σ.1 * blockPerm α ρ) * Equiv.Perm.sign (L * τ) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, sign_blockPerm,
        Equiv.Perm.sign_mul, liftColJ0_sign, liftColJ1_sign]
      change _ = (Equiv.Perm.sign σ.1 * (Equiv.Perm.sign α * Equiv.Perm.sign ρ)) *
        ((Equiv.Perm.sign α⁻¹ * Equiv.Perm.sign ρ⁻¹) * Equiv.Perm.sign τ)
      rw [Equiv.Perm.sign_inv, Equiv.Perm.sign_inv]
      have hu := hsq (Equiv.Perm.sign α * Equiv.Perm.sign ρ)
      calc Equiv.Perm.sign σ.1 * Equiv.Perm.sign τ
          = Equiv.Perm.sign σ.1 * 1 * Equiv.Perm.sign τ := by rw [mul_one]
        _ = Equiv.Perm.sign σ.1 * ((Equiv.Perm.sign α * Equiv.Perm.sign ρ) *
              (Equiv.Perm.sign α * Equiv.Perm.sign ρ)) * Equiv.Perm.sign τ := by rw [hu]
        _ = (Equiv.Perm.sign σ.1 * (Equiv.Perm.sign α * Equiv.Perm.sign ρ)) *
              ((Equiv.Perm.sign α * Equiv.Perm.sign ρ) * Equiv.Perm.sign τ) := by ac_rfl
    rw [← Units.val_mul, hsign, Units.val_mul]
    congr 1
    dsimp only [abwBoxCellTerm]
    congr 2
    ext cell
    dsimp only [abwBoxCellSlot]
    have hd_col : ((L * τ) cell).1.2 = (τ cell).1.2 := hL_col (τ cell)
    by_cases h0 : (τ cell).1.2 = j
    · have hd0 : ((L * τ) cell).1.2 = j := hd_col.trans h0
      rw [dif_pos h0, dif_pos hd0]
      have h1c : liftColJ1 μ hj htq ρ.symm (τ cell) = τ cell :=
        liftColJ1_apply_ne μ hj htq ρ.symm (τ cell) (by omega)
      have hd_eq : (L * τ) cell = liftColJ0 μ hj α.symm (τ cell) := by
        rw [Equiv.Perm.mul_apply]; dsimp only [L]; rw [Equiv.Perm.mul_apply, h1c]
      rw [Equiv.Perm.coe_mul, 𝒲                  , blockPerm_castAdd]
      apply congrArg x; apply congrArg σ.1; apply congrArg (Fin.castAdd t)
      have hd_val : ((L * τ) cell).1.1 =
          (α.symm ⟨(τ cell).1.1, by have hlt := μ.mem_iff_lt_colLen.mp (τ cell).2; rwa [h0] at hlt⟩).1 := by
        rw [hd_eq, liftColJ0_apply_j μ hj α.symm (τ cell) h0]
      have hd_sub : ∀ hlt',
          (⟨((L * τ) cell).1.1, hlt'⟩ : Fin (μ.colLen j)) =
          α.symm ⟨(τ cell).1.1, by have hlt := μ.mem_iff_lt_colLen.mp (τ cell).2; rwa [h0] at hlt⟩ :=
        fun _ => Fin.ext hd_val
      refine Fin.ext ?_
      rw [hd_sub, Equiv.apply_symm_apply]
    · have hd0 : ((L * τ) cell).1.2 ≠ j := by rw [hd_col]; exact h0
      by_cases h1 : (τ cell).1.2 = j + 1
      · have hd1 : ((L * τ) cell).1.2 = j + 1 := hd_col.trans h1
        rw [dif_neg h0, dif_pos h1, dif_neg hd0, dif_pos hd1]
        have hd_eq : (L * τ) cell = liftColJ1 μ hj htq ρ.symm (τ cell) := by
          rw [Equiv.Perm.mul_apply]; dsimp only [L]; rw [Equiv.Perm.mul_apply]
          exact liftColJ0_apply_ne μ hj α.symm _ (by rw [liftColJ1_col, h1]; omega)
        by_cases hwt : (τ cell).1.1 < t
        · have hd_val : ((L * τ) cell).1.1 = (ρ.symm ⟨(τ cell).1.1, hwt⟩).1 := by
            rw [hd_eq, liftColJ1_apply_j1 μ hj htq ρ.symm (τ cell) h1]
            dsimp only
            rw [dif_pos hwt]
          have hd_wt : ((L * τ) cell).1.1 < t := by rw [hd_val]; exact (ρ.symm _).isLt
          rw [dif_pos hwt, dif_pos hd_wt, Equiv.Perm.coe_mul, 𝒲                  ,
            blockPerm_natAdd]
          apply congrArg x; apply congrArg σ.1; apply congrArg (Fin.natAdd (μ.colLen j))
          have hd_sub : ∀ hwt', (⟨((L * τ) cell).1.1, hwt'⟩ : Fin t) = ρ.symm ⟨(τ cell).1.1, hwt⟩ :=
            fun _ => Fin.ext hd_val
          refine Fin.ext ?_
          rw [hd_sub, Equiv.apply_symm_apply]
        · have hd_val : ((L * τ) cell).1.1 = (τ cell).1.1 := by
            rw [hd_eq, liftColJ1_apply_j1 μ hj htq ρ.symm (τ cell) h1]
            dsimp only
            rw [dif_neg hwt]
          have hd_wt : ¬ ((L * τ) cell).1.1 < t := by rw [hd_val]; exact hwt
          rw [dif_neg hwt, dif_neg hd_wt]
          congr 1; ext
          change (τ cell).1.1 - t = ((L * τ) cell).1.1 - t
          rw [hd_val]
      · have hd1 : ((L * τ) cell).1.2 ≠ j + 1 := by rw [hd_col]; exact h1
        rw [dif_neg h0, dif_neg h1, dif_neg hd0, dif_neg hd1]
        have hd_eq : (L * τ) cell = τ cell := by
          rw [Equiv.Perm.mul_apply]; dsimp only [L]; rw [Equiv.Perm.mul_apply,
            liftColJ1_apply_ne μ hj htq ρ.symm (τ cell) h1,
            liftColJ0_apply_ne μ hj α.symm (τ cell) h0]
        exact congrArg (fun u => let col := (colCellEquiv μ).symm u; z col.1 col.2) hd_eq.symm

private lemma abwBox_hexp (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) {j : ℕ} (hj : j + 1 < μ.rowLen 0)
    {t : ℕ} (htq : t ≤ μ.colLen (j + 1))
    (x : Fin (μ.colLen j + t) → V) (y : Fin (μ.colLen (j + 1) - t) → V)
    (z : ∀ c : Fin (μ.rowLen 0), Fin (μ.colLen c) → V)
    (S_col : Finset (Equiv.Perm ↥μ.cells))
    (hS_col : ∀ τ, τ ∈ S_col ↔ ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2)
    [_instS : Fintype { σ : Equiv.Perm (Fin (μ.colLen j + t)) // IsShuffle (μ.colLen j) t σ }] :
    (((μ.colLen j).factorial * t.factorial : ℕ) : k) •
        (∑ σ : { σ : Equiv.Perm (Fin (μ.colLen j + t)) // IsShuffle (μ.colLen j) t σ },
          ∑ τ ∈ S_col, (((Equiv.Perm.sign σ.1 * Equiv.Perm.sign τ : ℤ) : k)) •
            abwBoxCellTerm k V μ j t x y z σ.1 τ) =
      ∑ τ ∈ S_col, ((Equiv.Perm.sign τ : ℤ) : k) •
        ∑ π : Equiv.Perm (Fin (μ.colLen j + t)),
          ((Equiv.Perm.sign π : ℤ) : k) • abwBoxCellTerm k V μ j t x y z π τ := by
  let p := μ.colLen j
  have hcard : 𝔃            (Equiv.Perm (Fin p) × Equiv.Perm (Fin t)) =
      p.factorial * t.factorial := by
    simp [𝔂                ]
  change ((p.factorial * t.factorial : ℕ) : k) • _ = _
  rw [← hcard, ← 𝒵               , Nat.cast_smul_eq_nsmul, ← 𝔈               ]
  have h1 :
      (∑ _ap : Equiv.Perm (Fin p) × Equiv.Perm (Fin t),
        ∑ σ : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ },
          ∑ τ ∈ S_col, (((Equiv.Perm.sign σ.1 * Equiv.Perm.sign τ : ℤ) : k)) •
            abwBoxCellTerm k V μ j t x y z σ.1 τ) =
      ∑ ap : Equiv.Perm (Fin p) × Equiv.Perm (Fin t),
        ∑ σ : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ },
          ∑ τ ∈ S_col,
            (((Equiv.Perm.sign (σ.1 * blockPerm ap.1 ap.2) * Equiv.Perm.sign τ : ℤ) : k)) •
              abwBoxCellTerm k V μ j t x y z (σ.1 * blockPerm ap.1 ap.2) τ :=
    𝒱                rfl fun ap _ => 𝒱                rfl fun σ _ =>
      abwBoxCell_shift k V μ hj htq x y z S_col hS_col ap.1 ap.2 σ
  rw [h1]
  have h2 :
      (∑ ap : Equiv.Perm (Fin p) × Equiv.Perm (Fin t),
        ∑ σ : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ },
          ∑ τ ∈ S_col,
            (((Equiv.Perm.sign (σ.1 * blockPerm ap.1 ap.2) * Equiv.Perm.sign τ : ℤ) : k)) •
              abwBoxCellTerm k V μ j t x y z (σ.1 * blockPerm ap.1 ap.2) τ) =
      ∑ τ ∈ S_col,
        ∑ σ : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ },
          ∑ ap : Equiv.Perm (Fin p) × Equiv.Perm (Fin t),
            (((Equiv.Perm.sign (σ.1 * blockPerm ap.1 ap.2) * Equiv.Perm.sign τ : ℤ) : k)) •
              abwBoxCellTerm k V μ j t x y z (σ.1 * blockPerm ap.1 ap.2) τ := by
    rw [𝒱                rfl fun _ _ => 𝓑              , 𝓑              ]
    refine 𝒱                rfl fun τ _ => 𝓑              
  rw [h2]
  refine 𝒱                rfl fun τ _ => ?_
  rw [𝓒              , ← Equiv.sum_comp (shufflePermEquiv p t), 𝔁                    ]
  refine 𝒱                rfl fun σ _ => 𝒱                rfl fun ap _ => ?_
  rw [shufflePermEquiv_apply, smul_smul, mul_comm ((Equiv.Perm.sign τ : ℤ) : k),
    ← 𝓜           , ← Units.val_mul]

private lemma abwBoxCell_sum_pi_zero (k V : Type*) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) {j : ℕ} (_hj : j + 1 < μ.rowLen 0)
    {t : ℕ} (ht1 : 1 ≤ t) (htq : t ≤ μ.colLen (j + 1))
    (x : Fin (μ.colLen j + t) → V) (y : Fin (μ.colLen (j + 1) - t) → V)
    (z : ∀ c : Fin (μ.rowLen 0), Fin (μ.colLen c) → V)
    (τ : Equiv.Perm ↥μ.cells) (hτ_col : ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2) :
    ∑ π : Equiv.Perm (Fin (μ.colLen j + t)),
      ((Equiv.Perm.sign π : ℤ) : k) • abwBoxCellTerm k V μ j t x y z π τ = 0 := by
  let p := μ.colLen j
  let q := μ.colLen (j + 1)
  have hqp : q ≤ p := μ.colLen_anti j (j + 1) (𝓏           j)
  let c01 : ↥μ.cells := ⟨(0, j + 1), μ.mem_iff_lt_colLen.mpr (by omega)⟩
  let cell_j1 : ↥μ.cells := τ.symm c01
  have hc1_eq : τ cell_j1 = c01 := τ.apply_symm_apply c01
  have hr0_col : cell_j1.1.2 = j + 1 := by
    have := (hτ_col cell_j1).symm
    rw [hc1_eq] at this; exact this
  let r₀ : ℕ := cell_j1.1.1
  have hr0_q : r₀ < q := by
    have := μ.mem_iff_lt_colLen.mp cell_j1.2
    rw [hr0_col] at this; exact this
  have hr0_p : r₀ < p := hr0_q.trans_le hqp
  let cell_j : ↥μ.cells := ⟨(r₀, j), μ.mem_iff_lt_colLen.mpr hr0_p⟩
  have hc0_col : (τ cell_j).1.2 = j := hτ_col cell_j
  let u₀ : Fin p := ⟨(τ cell_j).1.1, by have hlt := μ.mem_iff_lt_colLen.mp (τ cell_j).2; rwa [hc0_col] at hlt⟩
  let s_idx : Equiv.Perm (Fin (p + t)) := Equiv.swap (Fin.castAdd t u₀) (Fin.natAdd p ⟨0, ht1⟩)
  let s_cell : Equiv.Perm ↥μ.cells := Equiv.swap cell_j cell_j1
  have hs_row : ∀ c : ↥μ.cells, (s_cell c).1.1 = c.1.1 := fun c => by
    dsimp [s_cell]
    by_cases h1 : c = cell_j
    · subst h1; simp [cell_j, r₀]
    · by_cases h2 : c = cell_j1
      · subst h2; simp [Equiv.swap_apply_right, cell_j, r₀]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  let S_π : YoungTensor k V μ :=
    ∑ π : Equiv.Perm (Fin (p + t)),
      ((Equiv.Perm.sign π : ℤ) : k) • abwBoxCellTerm k V μ j t x y z π τ
  change S_π = 0
  have hS_neg : S_π = -S_π := by
    conv_lhs =>
      dsimp only [S_π]
      rw [← Equiv.sum_comp (Equiv.mulRight s_idx) (fun π =>
        ((Equiv.Perm.sign π : ℤ) : k) • abwBoxCellTerm k V μ j t x y z π τ)]
    rw [← 𝔄                     ]
    refine 𝒱                rfl fun π _ => ?_
    have hswap : Equiv.Perm.sign (π * s_idx) = - Equiv.Perm.sign π := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (castAdd_ne_natAdd' u₀ ⟨0, ht1⟩)]
      simp
    have hslot : PiTensorProduct.tprod k (abwBoxCellSlot μ j t x y z (π * s_idx) τ) =
        permAct k V μ s_cell (PiTensorProduct.tprod k (abwBoxCellSlot μ j t x y z π τ)) := by
      dsimp only [permAct]
      rw [LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
      congr 1; ext cell
      have hss : s_cell.symm cell = s_cell cell := Equiv.symm_swap cell_j cell_j1 ▸ rfl
      rw [hss]
      by_cases hjc : cell = cell_j
      · subst hjc
        rw [Equiv.swap_apply_left]
        dsimp only [abwBoxCellSlot]
        rw [dif_pos hc0_col, dif_neg (by rw [hc1_eq]; change (0, j + 1).2 ≠ j; omega),
          dif_pos (by rw [hc1_eq]), dif_pos (by rw [hc1_eq]; exact ht1)]
        have hu₀_eq : (⟨(τ cell_j).1.1, by have hlt := μ.mem_iff_lt_colLen.mp (τ cell_j).2; rwa [hc0_col] at hlt⟩ : Fin p) = u₀ := rfl
        have hc1_val : (τ cell_j1).1.1 = 0 := by rw [hc1_eq]
        rw [Equiv.Perm.coe_mul, 𝒲                  , hu₀_eq]
        dsimp only [s_idx]
        rw [Equiv.swap_apply_left]
        exact congrArg (fun idx => x (π idx)) (Fin.ext (by simp [p, hc1_val]))
      · by_cases hj1c : cell = cell_j1
        · subst hj1c
          rw [Equiv.swap_apply_right]
          dsimp only [abwBoxCellSlot]
          rw [dif_pos hc0_col, dif_neg (by rw [hc1_eq]; change (0, j + 1).2 ≠ j; omega),
            dif_pos (by rw [hc1_eq]), dif_pos (by rw [hc1_eq]; exact ht1)]
          have hc1_nat : (⟨(τ cell_j1).1.1, by rw [hc1_eq]; exact ht1⟩ : Fin t) = ⟨0, ht1⟩ :=
            Fin.ext (by dsimp only; rw [hc1_eq])
          rw [Equiv.Perm.coe_mul, 𝒲                  , hc1_nat]
          dsimp only [s_idx]
          rw [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hjc hj1c]
          dsimp only [abwBoxCellSlot]
          by_cases h0 : (τ cell).1.2 = j
          · simp only [dif_pos h0]
            have hcell_lt : (τ cell).1.1 < μ.colLen j := by
              have hlt := μ.mem_iff_lt_colLen.mp (τ cell).2; rwa [h0] at hlt
            have hne1 : (⟨(τ cell).1.1, hcell_lt⟩ : Fin p) ≠ u₀ := by
              intro heq; apply hjc; apply τ.injective; apply Subtype.ext; apply Prod.ext
              · exact congrArg Fin.val heq
              · exact h0.trans hc0_col.symm
            have hne2 : Fin.castAdd t (⟨(τ cell).1.1, hcell_lt⟩ : Fin (μ.colLen j)) ≠ Fin.castAdd t u₀ :=
              fun h => hne1 (Fin.castAdd_injective p t h)
            have hne3 : Fin.castAdd t (⟨(τ cell).1.1, hcell_lt⟩ : Fin (μ.colLen j)) ≠
                Fin.natAdd (μ.colLen j) ⟨0, ht1⟩ :=
              castAdd_ne_natAdd' (⟨(τ cell).1.1, hcell_lt⟩ : Fin (μ.colLen j)) ⟨0, ht1⟩
            rw [Equiv.Perm.coe_mul, 𝒲                  ]
            dsimp only [s_idx, p]
            rw [Equiv.swap_apply_of_ne_of_ne hne2 hne3]
          · by_cases h1 : (τ cell).1.2 = j + 1
            · simp only [dif_neg h0, dif_pos h1]
              by_cases hwt : (τ cell).1.1 < t
              · simp only [dif_pos hwt]
                have hne1 : (⟨(τ cell).1.1, hwt⟩ : Fin t) ≠ ⟨0, ht1⟩ := by
                  intro heq; apply hj1c; apply τ.injective
                  rw [hc1_eq]; apply Subtype.ext; apply Prod.ext
                  · exact congrArg Fin.val heq
                  · exact h1
                have hne2 : Fin.natAdd (μ.colLen j) ⟨(τ cell).1.1, hwt⟩ ≠ Fin.castAdd t u₀ :=
                  (castAdd_ne_natAdd' _ _).symm
                have hne3 : Fin.natAdd (μ.colLen j) ⟨(τ cell).1.1, hwt⟩ ≠ Fin.natAdd (μ.colLen j) ⟨0, ht1⟩ :=
                  fun h => hne1 (Fin.natAdd_injective t (μ.colLen j) h)
                rw [Equiv.Perm.coe_mul, 𝒲                  ]
                dsimp only [s_idx, p]
                rw [Equiv.swap_apply_of_ne_of_ne hne2 hne3]
              · simp only [dif_neg hwt]
            · simp only [dif_neg h0, dif_neg h1]
    change ((Equiv.Perm.sign (π * s_idx) : ℤ) : k) • abwBoxCellTerm k V μ j t x y z (π * s_idx) τ = _
    dsimp only [abwBoxCellTerm]
    rw [hslot, rowSymmetrizer_permAct k V μ s_cell hs_row, hswap]
    simp [Int.cast_neg, neg_smul]
  have h2 : (2 : k) • S_π = 0 := by
    calc (2 : k) • S_π = S_π + S_π := two_smul k S_π
      _ = (-S_π) + S_π := by nth_rw 1 [hS_neg]
      _ = 0 := neg_add_cancel S_π
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma abwBoxElement_in_ker_pure {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram)
    (j : ℕ) (hj : j + 1 < μ.rowLen 0) (t : ℕ) (ht1 : 1 ≤ t) (htq : t ≤ μ.colLen (j + 1))
    (x : Fin (μ.colLen j + t) → V) (y : Fin (μ.colLen (j + 1) - t) → V)
    (z : ∀ c : Fin (μ.rowLen 0), Fin (μ.colLen c) → V) :
    rowSymmetrizer k V μ
      (abwEmbed k V μ (abwBoxElement k V μ j hj t ht1 htq x y
        (fun c => exteriorPower.ιMulti k (μ.colLen c) (z c)))) = 0 := by
  classical
  let p := μ.colLen j
  let q := μ.colLen (j + 1)
  have hqp : q ≤ p := μ.colLen_anti j (j + 1) (𝓏           j)
  let j₀ : Fin (μ.rowLen 0) := ⟨j, 𝒯                 hj⟩
  let j₁ : Fin (μ.rowLen 0) := ⟨j + 1, hj⟩
  have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  let base : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ } → ↥μ.cells → V := fun σ cell =>
    if h0 : cell.1.2 = j then
      x (σ.1 (Fin.castAdd t ⟨cell.1.1, by dsimp [p]; rw [← h0]; exact μ.mem_iff_lt_colLen.mp cell.2⟩))
    else if h1 : cell.1.2 = j + 1 then
      let w : ℕ := cell.1.1
      have hwq : w < q := by dsimp [q]; rw [← h1]; exact μ.mem_iff_lt_colLen.mp cell.2
      if hwt : w < t then x (σ.1 (Fin.natAdd p ⟨w, hwt⟩))
      else y ⟨w - t, by omega⟩
    else
      let col := (colCellEquiv μ).symm cell
      z col.1 col.2
  let S_col := 𝒢.filter           fun τ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2
  let S_shuf := 𝒢.filter           (IsShuffle p t)
  have hembed : ∀ (σ : Equiv.Perm (Fin (p + t))) (hσ : σ ∈ S_shuf),
      abwEmbed k V μ
          (abwTprod
            (𝒞              
              (𝒞               (fun c : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen c) (z c))
                j₀ (exteriorPower.ιMulti k p fun r => x (σ (Fin.castAdd t r))))
              j₁ (exteriorPower.ιMulti k q fun w =>
                if hw : (w : ℕ) < t then x (σ (Fin.natAdd p ⟨w, hw⟩))
                else y ⟨w - t, by have := w.isLt; omega⟩))) =
        ∑ τ ∈ S_col, ((Equiv.Perm.sign τ : ℤ) : k) •
          PiTensorProduct.tprod k (fun cell => base ⟨σ, (𝒥.mp                 hσ).2⟩ (τ cell)) := by
    intro σ hσ
    let v : ∀ c : Fin (μ.rowLen 0), Fin (μ.colLen c) → V := fun c r =>
      base ⟨σ, (𝒥.mp                 hσ).2⟩ (colCellEquiv μ ⟨c, r⟩)
    have hv :
        𝒞              
            (𝒞               (fun c : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen c) (z c))
              j₀ (exteriorPower.ιMulti k p fun r => x (σ (Fin.castAdd t r))))
            j₁ (exteriorPower.ιMulti k q fun w =>
              if hw : (w : ℕ) < t then x (σ (Fin.natAdd p ⟨w, hw⟩))
              else y ⟨w - t, by have := w.isLt; omega⟩) =
          fun c : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen c) (v c) := by
      funext c
      by_cases h1 : c = j₁
      · subst h1; rw [𝒪                   ]; dsimp only [j₁, q]
        refine congrArg (exteriorPower.ιMulti k _) (funext fun w => ?_)
        dsimp [v, base, colCellEquiv]
        have hne : j₁.1 ≠ j := by simp [j₁]
        rw [dif_neg hne, dif_pos rfl]
      · rw [𝒜                     h1]
        by_cases h0 : c = j₀
        · subst h0; rw [𝒪                   ]; dsimp only [j₀, p]
          refine congrArg (exteriorPower.ιMulti k _) (funext fun r => ?_)
          dsimp [v, base, colCellEquiv]
          rw [dif_pos rfl]
          rfl
        · rw [𝒜                     h0]
          refine congrArg (exteriorPower.ιMulti k _) (funext fun r => ?_)
          dsimp [v, base, colCellEquiv]
          have hc0 : c.1 ≠ j := fun h => h0 (Fin.ext h)
          have hc1 : c.1 ≠ j + 1 := fun h => h1 (Fin.ext h)
          rw [dif_neg hc0, dif_neg hc1]
    have harg :
        abwTprod
          (𝒞              
            (𝒞               (fun c : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen c) (z c))
              j₀ (exteriorPower.ιMulti k p fun r => x (σ (Fin.castAdd t r))))
            j₁ (exteriorPower.ιMulti k q fun w =>
              if hw : (w : ℕ) < t then x (σ (Fin.natAdd p ⟨w, hw⟩))
              else y ⟨w - t, by have := w.isLt; omega⟩)) =
          abwTprod fun c : Fin (μ.rowLen 0) =>
            exteriorPower.ιMulti k (μ.colLen c) (v c) :=
      congrArg abwTprod hv
    rw [harg, abwEmbed_abwTprod, colAntisymmetrizer_tprod]
    refine 𝒱                (by ext τ; simp [S_col]) fun τ _ => ?_
    congr 2
  rw [abwBoxElement_eq_sum]
  rw [map_sum, map_sum]
  have hsum :
      (∑ σ ∈ S_shuf, ((Equiv.Perm.sign σ : ℤ) : k) • rowSymmetrizer k V μ
          (abwEmbed k V μ
            (abwTprod
              (𝒞              
                (𝒞               (fun c : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen c) (z c))
                  j₀ (exteriorPower.ιMulti k p fun r => x (σ (Fin.castAdd t r))))
                j₁ (exteriorPower.ιMulti k q fun w =>
                  if hw : (w : ℕ) < t then x (σ (Fin.natAdd p ⟨w, hw⟩))
                  else y ⟨w - t, by have := w.isLt; omega⟩))))) =
        ∑ σ : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ },
          ∑ τ ∈ S_col,
            (((Equiv.Perm.sign σ.1 * Equiv.Perm.sign τ : ℤ) : k)) •
              rowSymmetrizer k V μ (PiTensorProduct.tprod k fun cell => base σ (τ cell)) := by
    rw [← 𝓀                   S_shuf]
    refine 𝓃              (fun σ _ => ⟨σ.1, (𝒥.mp                 σ.2).2⟩)
      (fun _ _ => 𝒩               _)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ } => x.1) h))
      (fun σ _ => ⟨⟨σ.1, 𝒥.mpr                 ⟨𝒩               _, σ.2⟩⟩, 𝒩               _, rfl⟩)
      fun σ _ => ?_
    rw [hembed σ.1 σ.2, map_sum, 𝓒              ]
    refine 𝒱                rfl fun τ _ => ?_
    rw [LinearMap.map_smul_of_tower, smul_smul, ← 𝓜           , ← Units.val_mul]
  have hlhs :
      (∑ σ ∈ S_shuf, ((Equiv.Perm.sign σ : ℤ) : k) • rowSymmetrizer k V μ
          (abwEmbed k V μ
            (abwTprod
              (𝒞              
                (𝒞               (fun c : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen c) (z c))
                  j₀ (exteriorPower.ιMulti k p fun r => x (σ (Fin.castAdd t r))))
                j₁ (exteriorPower.ιMulti k q fun w =>
                  if hw : (w : ℕ) < t then x (σ (Fin.natAdd p ⟨w, hw⟩))
                  else y ⟨w - t, by have := w.isLt; omega⟩))))) =
      ∑ σ ∈ 𝒢.filter           (IsShuffle (μ.colLen j) t),
        (rowSymmetrizer k V μ)
          ((abwEmbed k V μ)
            (((Equiv.Perm.sign σ : ℤ) : k) •
              abwTprod
                (𝒞              
                  (𝒞               (fun c : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen c) (z c))
                    ⟨j, 𝒯                 hj⟩
                    (exteriorPower.ιMulti k (μ.colLen j) fun r => x (σ (Fin.castAdd t r))))
                  ⟨j + 1, hj⟩
                  (exteriorPower.ιMulti k (μ.colLen (j + 1)) fun w =>
                    if hw : (w : ℕ) < t then x (σ (Fin.natAdd (μ.colLen j) ⟨w, hw⟩))
                    else y ⟨w - t, by have := w.isLt; omega⟩)))) := by
    refine 𝒱                rfl fun σ _ => ?_
    rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  have hgoal_eq :
      (∑ σ ∈ 𝒢.filter           (IsShuffle (μ.colLen j) t),
        (rowSymmetrizer k V μ)
          ((abwEmbed k V μ)
            (((Equiv.Perm.sign σ : ℤ) : k) •
              abwTprod
                (𝒞              
                  (𝒞               (fun c : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen c) (z c))
                    ⟨j, 𝒯                 hj⟩
                    (exteriorPower.ιMulti k (μ.colLen j) fun r => x (σ (Fin.castAdd t r))))
                  ⟨j + 1, hj⟩
                  (exteriorPower.ιMulti k (μ.colLen (j + 1)) fun w =>
                    if hw : (w : ℕ) < t then x (σ (Fin.natAdd (μ.colLen j) ⟨w, hw⟩))
                    else y ⟨w - t, by have := w.isLt; omega⟩))))) =
      ∑ σ : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ },
        ∑ τ ∈ S_col,
          (((Equiv.Perm.sign σ.1 * Equiv.Perm.sign τ : ℤ) : k)) •
            rowSymmetrizer k V μ (PiTensorProduct.tprod k fun cell => base σ (τ cell)) :=
    hlhs.symm.trans hsum
  rw [hgoal_eq]
  have hscale : ((p.factorial * t.factorial : ℕ) : k) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (𝓮                     p) (𝓮                     t)
  refine (smul_eq_zero.mp ?_).resolve_left hscale
  have hbase_term : ∀ (σ : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ }) (τ : Equiv.Perm ↥μ.cells),
      rowSymmetrizer k V μ (PiTensorProduct.tprod k fun cell => base σ (τ cell)) =
        abwBoxCellTerm k V μ j t x y z σ.1 τ := fun _ _ => rfl
  simp_rw [hbase_term]
  have hS_col : ∀ τ, τ ∈ S_col ↔ ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2 := fun τ => by
    simp [S_col]
  rw [abwBox_hexp k V μ hj htq x y z S_col hS_col]
  refine 𝓉                  fun τ hτ => ?_
  rw [abwBoxCell_sum_pi_zero k V μ hj ht1 htq x y z τ ((hS_col τ).mp hτ), smul_zero]

private lemma abwBoxElement_in_ker {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram)
    (j : ℕ) (hj : j + 1 < μ.rowLen 0) (t : ℕ) (ht1 : 1 ≤ t) (htq : t ≤ μ.colLen (j + 1))
    (x : Fin (μ.colLen j + t) → V) (y : Fin (μ.colLen (j + 1) - t) → V)
    (rest : ∀ c : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen c) V) :
    rowSymmetrizer k V μ
      (abwEmbed k V μ (abwBoxElement k V μ j hj t ht1 htq x y rest)) = 0 := by
  classical
  let j₀ : Fin (μ.rowLen 0) := ⟨j, 𝒯                 hj⟩
  let j₁ : Fin (μ.rowLen 0) := ⟨j + 1, hj⟩
  have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hstep : ∀ (m : ℕ) (hm : m ≤ μ.rowLen 0)
      (g : ∀ c : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen c) V),
      (∀ c : Fin (μ.rowLen 0), m ≤ c.1 → ∃ u : Fin (μ.colLen c) → V,
        g c = exteriorPower.ιMulti k (μ.colLen c) u) →
      rowSymmetrizer k V μ
        (abwEmbed k V μ (abwBoxElement k V μ j hj t ht1 htq x y g)) = 0 := by
    intro m hm
    induction m with
    | zero =>
      intro g hg
      choose u hu using fun c => hg c (𝓚           c.1)
      have hg_eq : g = fun c : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen c) (u c) :=
        funext hu
      rw [hg_eq]
      exact abwBoxElement_in_ker_pure μ j hj t ht1 htq x y u
    | succ m ih =>
      intro g hg
      let c₀ : Fin (μ.rowLen 0) := ⟨m, hm⟩
      by_cases hc : c₀ = j₀ ∨ c₀ = j₁
      · -- `abwBoxElement` overwrites `j₀` and `j₁`, so `g c₀` can be replaced by `ιMulti 0`!
        let g' := 𝒞               g c₀ (exteriorPower.ιMulti k (μ.colLen c₀) 0)
        have heq : abwBoxElement k V μ j hj t ht1 htq x y g =
            abwBoxElement k V μ j hj t ht1 htq x y g' := by
          dsimp [abwBoxElement]
          refine 𝒱                rfl fun σ _ => ?_
          congr 2; ext c
          rcases hc with hcj0 | hcj1
          · by_cases h1 : c = ⟨j + 1, hj⟩
            · rw [h1, 𝒪                   , 𝒪                   ]
            · rw [𝒜                     h1, 𝒜                     h1]
              by_cases h0 : c = ⟨j, 𝒯                 hj⟩
              · rw [h0, 𝒪                   , 𝒪                   ]
              · rw [𝒜                     h0, 𝒜                     h0]
                have hcc0 : c ≠ c₀ := fun heq => h0 (heq.trans hcj0)
                dsimp [g']
                rw [𝒜                     hcc0]
          · by_cases h1 : c = ⟨j + 1, hj⟩
            · rw [h1, 𝒪                   , 𝒪                   ]
            · rw [𝒜                     h1, 𝒜                     h1]
              by_cases h0 : c = ⟨j, 𝒯                 hj⟩
              · rw [h0, 𝒪                   , 𝒪                   ]
              · rw [𝒜                     h0, 𝒜                     h0]
                have hcc0 : c ≠ c₀ := fun heq => h1 (heq.trans hcj1)
                dsimp [g']
                rw [𝒜                     hcc0]
        rw [heq]
        refine ih (𝓠                 hm) g' ?_
        intro c hc1
        by_cases hcc : c = c₀
        · subst hcc; exact ⟨0, by simp [g']⟩
        · rw [show g' c = g c from 𝒜                     hcc _ _]
          apply hg c
          have hne : c.1 ≠ m := fun heq => hcc (Fin.ext heq)
          omega
      · rw [not_or] at hc
        let L_inner : ⋀[k]^(μ.colLen c₀) V →ₗ[k] ABWTensor k V μ :=
          { toFun := fun w => abwBoxElement k V μ j hj t ht1 htq x y (𝒞               g c₀ w)
            map_add' := fun w₁ w₂ => by
              rw [abwBoxElement_eq_sum, abwBoxElement_eq_sum, abwBoxElement_eq_sum,
                ← 𝔉                     ]
              refine 𝒱                rfl fun σ _ => ?_
              have hupd : ∀ (v₀ : ⋀[k]^(μ.colLen j₀) V) (v₁ : ⋀[k]^(μ.colLen j₁) V)
                  (w : ⋀[k]^(μ.colLen c₀) V),
                  𝒞               (𝒞               (𝒞               g c₀ w) j₀ v₀) j₁ v₁ =
                  𝒞               (𝒞               (𝒞               g j₀ v₀) j₁ v₁) c₀ w := by
                intro v₀ v₁ w
                ext c
                by_cases h1 : c = j₁
                · subst h1; simp [𝒜                     (Ne.symm hc.2)]
                · rw [𝒜                     h1]
                  by_cases h0 : c = j₀
                  · subst h0; simp [𝒜                     (Ne.symm hc.1), 𝒜                     hj01]
                  · rw [𝒜                     h0]
                    by_cases hcc : c = c₀
                    · subst hcc; simp [𝒪                   ]
                    · simp [𝒜                     hcc, 𝒜                     h1, 𝒜                     h0]
              rw [hupd _ _ (w₁ + w₂), hupd _ _ w₁, hupd _ _ w₂, abwTprod_update_add, smul_add]
            map_smul' := fun r w => by
              rw [abwBoxElement_eq_sum, abwBoxElement_eq_sum, 𝓒              ]
              refine 𝒱                rfl fun σ _ => ?_
              have hupd : ∀ (v₀ : ⋀[k]^(μ.colLen j₀) V) (v₁ : ⋀[k]^(μ.colLen j₁) V)
                  (w' : ⋀[k]^(μ.colLen c₀) V),
                  𝒞               (𝒞               (𝒞               g c₀ w') j₀ v₀) j₁ v₁ =
                  𝒞               (𝒞               (𝒞               g j₀ v₀) j₁ v₁) c₀ w' := by
                intro v₀ v₁ w'; ext c
                by_cases h1 : c = j₁
                · subst h1; simp [𝒜                     (Ne.symm hc.2)]
                · rw [𝒜                     h1]
                  by_cases h0 : c = j₀
                  · subst h0; simp [𝒜                     (Ne.symm hc.1), 𝒜                     hj01]
                  · rw [𝒜                     h0]
                    by_cases hcc : c = c₀
                    · subst hcc; simp [𝒪                   ]
                    · simp [𝒜                     hcc, 𝒜                     h1, 𝒜                     h0]
              rw [hupd _ _ (r • w), hupd _ _ w, abwTprod_update_smul, smul_comm]; rfl }
        let L : ⋀[k]^(μ.colLen c₀) V →ₗ[k] YoungTensor k V μ :=
          ((rowSymmetrizer k V μ).comp (abwEmbed k V μ)).comp L_inner
        have hzero : L (g c₀) = 0 := by
          have hgen : ∀ w : ⋀[k]^(μ.colLen c₀) V,
              w ∈ Submodule.span k (𝒾         (exteriorPower.ιMulti k (μ.colLen c₀))) → L w = 0 := by
            intro w hw
            induction hw using Submodule.span_induction with
            | mem _ hy =>
              rcases hy with ⟨u₀, rfl⟩
              refine ih (𝓠                 hm) (𝒞               g c₀ (exteriorPower.ιMulti k _ u₀)) ?_
              intro c hc1
              by_cases hcc : c = c₀
              · subst hcc; exact ⟨u₀, by simp⟩
              · rw [𝒜                     hcc]
                apply hg c
                have hne : c.1 ≠ m := fun heq => hcc (Fin.ext heq)
                omega
            | zero => exact L.map_zero
            | add _ _ _ _ h1 h2 => rw [L.map_add, h1, h2, add_zero]
            | smul r _ _ h1 => rw [L.map_smul, h1, smul_zero]
          exact hgen (g c₀) (by rw [exteriorPower.ιMulti_span]; trivial)
        simpa [L, L_inner, 𝓎                      ] using hzero
  exact hstep (μ.rowLen 0) le_rfl rest fun c hc => absurd c.isLt (not_lt.mpr hc)

private lemma abwRel_le_ker {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) :
    abwRel k V μ ≤ LinearMap.ker ((rowSymmetrizer k V μ).comp (abwEmbed k V μ)) := by
  rw [abwRel, Submodule.span_le]
  rintro _ ⟨j, hj, t, ht1, htq, x, y, rest, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
  exact abwBoxElement_in_ker μ j hj t ht1 htq x y rest

end AbwRelInKer

section GarnirAndStraightening

/-- Block swap on `Fin (a + b)` exchanging the first `a` elements and last `b` elements. -/
private def blockSwap (a b : ℕ) : Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin a) (Fin b)).trans
    (finSumFinEquiv.trans (finCongr (𝓋            b a))))

private lemma blockSwap_castAdd (a b : ℕ) (u : Fin a) :
    blockSwap a b (Fin.castAdd b u) = (Fin.natAdd b u).cast (𝓋            b a) := by
  ext; simp [blockSwap]

private lemma blockSwap_natAdd (a b : ℕ) (v : Fin b) :
    blockSwap a b (Fin.natAdd a v) = (Fin.castAdd a v).cast (𝓋            b a) := by
  ext; simp [blockSwap]

/-- Helper: `ιMulti` applied to `v ∘ emb` when `emb` is an order embedding equals `ιMulti` on
`v` sorted, and for ANY permutation `π`, `ιMulti k d (v ∘ π) = Perm.sign π • ιMulti k d v`. -/
private lemma ιMulti_comp_perm {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {d : ℕ} (v : Fin d → V) (π : Equiv.Perm (Fin d)) :
    exteriorPower.ιMulti k d (fun r => v (π r)) =
      ((Equiv.Perm.sign π : ℤ) : k) • exteriorPower.ιMulti k d v := by
  rw [show (fun r => v (π r)) = v ∘ π from rfl,
    (exteriorPower.ιMulti k d).map_perm v π, Units.smul_def, ← 𝓫                      k]

/-- The Garnir element at adjacent columns `(j, j + 1)` fixing the top `i` rows of column `j`
and bottom `q - (i + 1)` rows of column `j + 1`, shuffling `(p - i) + (i + 1) = p + 1` vectors `z`. -/
private noncomputable def garnirElement (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (j : ℕ) (hj : j + 1 < μ.rowLen 0)
    (i : ℕ) (hiq : i < μ.colLen (j + 1))
    (xTop : Fin i → V) (z : Fin (μ.colLen j + 1) → V)
    (yBot : Fin (μ.colLen (j + 1) - (i + 1)) → V)
    (rest : ∀ c : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen c) V) : ABWTensor k V μ :=
  letI := Classical.decPred (IsShuffle (μ.colLen j - i) (i + 1))
  let p := μ.colLen j
  let q := μ.colLen (j + 1)
  have hqp : q ≤ p := μ.colLen_anti j (j + 1) (𝓏           j)
  have hpi : p - i + (i + 1) = p + 1 := by omega
  ∑ τ ∈ 𝒢.filter           (IsShuffle (p - i) (i + 1)),
    ((Equiv.Perm.sign τ : ℤ) : k) •
      abwTprod
        (𝒞              
          (𝒞               rest ⟨j, 𝒯                 hj⟩
            (exteriorPower.ιMulti k p fun r =>
              if hr : (r : ℕ) < i then xTop ⟨r, hr⟩
              else z (Fin.cast hpi (τ (Fin.castAdd (i + 1) ⟨r - i, by have := r.isLt; omega⟩)))))
          ⟨j + 1, hj⟩
          (exteriorPower.ιMulti k q fun w =>
            if hw : (w : ℕ) < i + 1 then
              z (Fin.cast hpi (τ (Fin.natAdd (p - i) ⟨w, hw⟩)))
            else yBot ⟨w - (i + 1), by have := w.isLt; omega⟩))

/-- Every `garnirElement` lies in `abwRel k V μ`, proved by strong induction on `i`. -/
private lemma garnir_mem_abwRel {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (j : ℕ) (hj : j + 1 < μ.rowLen 0) :
    ∀ (i : ℕ) (hiq : i < μ.colLen (j + 1))
      (xTop : Fin i → V) (z : Fin (μ.colLen j + 1) → V)
      (yBot : Fin (μ.colLen (j + 1) - (i + 1)) → V)
      (rest : ∀ c : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen c) V),
      garnirElement k V μ j hj i hiq xTop z yBot rest ∈ abwRel k V μ := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hiq xTop z yBot rest
    let p := μ.colLen j
    let q := μ.colLen (j + 1)
    have hqp : q ≤ p := μ.colLen_anti j (j + 1) (𝓏           j)
    let t := i + 1
    have ht1 : 1 ≤ t := by omega
    have htq : t ≤ q := by omega
    let xConcat : Fin (p + t) → V := fun a =>
      if ha : a.1 < i then xTop ⟨a.1, ha⟩
      else z ⟨a.1 - i, by have := a.isLt; omega⟩
    have hbox : abwBoxElement k V μ j hj t ht1 htq xConcat yBot rest ∈ abwRel k V μ :=
      Submodule.subset_span ⟨j, hj, t, ht1, htq, xConcat, yBot, rest, rfl⟩
    -- Partition `Shuffle(p, t)` by the subset `V ⊆ Fin i` of `xTop` indices landing in col `j`
    let Vof : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ } → Finset (Fin i) := fun σ =>
      𝒢.filter           fun u : Fin i =>
        (⟨u.1, by omega⟩ : Fin (p + t)) ∈ (shuffleEquivSubset p t σ).1
    let term : { σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ } → ABWTensor k V μ := fun σ =>
      ((Equiv.Perm.sign σ.1 : ℤ) : k) •
        abwTprod
          (𝒞              
            (𝒞               rest ⟨j, 𝒯                 hj⟩
              (exteriorPower.ιMulti k p fun r => xConcat (σ.1 (Fin.castAdd t r))))
            ⟨j + 1, hj⟩
            (exteriorPower.ιMulti k q fun w =>
              if hw : (w : ℕ) < t then xConcat (σ.1 (Fin.natAdd p ⟨w, hw⟩))
              else yBot ⟨w - t, by have := w.isLt; omega⟩))
    have hbox_eq : abwBoxElement k V μ j hj t ht1 htq xConcat yBot rest =
        ∑ U : Finset (Fin i),
          ∑ σ ∈ 𝒢.filter           (fun σ => Vof σ = U), term σ := by
      symm
      rw [𝔅                               (s := 𝒢          )
        (t := (𝒢           : Finset (Finset (Fin i)))) (g := Vof)
        (fun _ _ => 𝒩               _) term]
      rw [abwBoxElement_eq_sum]
      rw [← 𝓀                   (𝒢.filter           (IsShuffle p t))]
      refine 𝓃              (fun σ _ => ⟨σ.1, 𝒥.mpr                 ⟨𝒩               _, σ.2⟩⟩)
        (fun _ _ => 𝒩               _)
        (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun τ _ => ⟨⟨τ.1, (𝒥.mp                 τ.2).2⟩, 𝒩               _, rfl⟩)
        (fun _ _ => rfl)
    have hfiber : ∀ U : Finset (Fin i),
        (∑ σ ∈ 𝒢.filter           (fun σ => Vof σ = U), term σ) =
          if hU : U = 𝒢           then
            garnirElement k V μ j hj i hiq xTop z yBot rest
          else
            let r := U.card
            have hr_lt : r < i := by
              have hss : U ⊂ 𝒢           := 𝓧.mpr                       hU
              simpa [𝒵               , 𝒳               ] using 𝓬                   hss
            let embV := U.orderEmbOfFin rfl
            let hVc : (𝒢           \ U : Finset (Fin i)).card = i - r := by
              rw [𝓍                , 𝓌                , 𝒵               , 𝒳               ]
            let embVc := (𝒢           \ U).orderEmbOfFin hVc
            let xTop' : Fin r → V := fun u => xTop (embV u)
            let yBot' : Fin (q - (r + 1)) → V := fun w =>
              if hw : w.1 < i - r then xTop (embVc ⟨w.1, hw⟩)
              else yBot ⟨w.1 - (i - r), by have := w.isLt; omega⟩
            let πV : Equiv.Perm (Fin i) :=
              (finCongr (by omega : i = r + (i - r))).trans
                (Equiv.ofBijective (Fin.addCases (fun u => embV u) (fun v => embVc v) :
                  Fin (r + (i - r)) → Fin i)
                  ((𝒰                                        _).mpr ⟨by
                    intro a b hab
                    induction a using Fin.addCases with
                    | left u =>
                      induction b using Fin.addCases with
                      | left u' =>
                        simp only [Fin.addCases_left] at hab
                        exact congrArg (Fin.castAdd (i - r)) (embV.injective hab)
                      | right v' =>
                        simp only [Fin.addCases_left, Fin.addCases_right] at hab
                        have h1 : embV u ∈ U := 𝒬                        U rfl u
                        have h2 : embVc v' ∈ 𝒢           \ U :=
                          𝒬                        (𝒢           \ U) hVc v'
                        rw [← hab] at h2
                        exact absurd h1 (𝓅.mp                h2).2
                    | right v =>
                      induction b using Fin.addCases with
                      | left u' =>
                        simp only [Fin.addCases_left, Fin.addCases_right] at hab
                        have h1 : embV u' ∈ U := 𝒬                        U rfl u'
                        have h2 : embVc v ∈ 𝒢           \ U :=
                          𝒬                        (𝒢           \ U) hVc v
                        rw [hab] at h2
                        exact absurd h1 (𝓅.mp                h2).2
                      | right v' =>
                        simp only [Fin.addCases_right] at hab
                        exact congrArg (Fin.natAdd r) (embVc.injective hab), by
                    simp [𝒳               ]; omega⟩))
            let swapMid : Equiv.Perm (Fin (p + t)) :=
              Equiv.permCongr (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t))
                (blockPerm
                  (blockPerm (1 : Equiv.Perm (Fin r)) (blockSwap (p - r) (i - r)))
                  (1 : Equiv.Perm (Fin (r + 1))))
            let swapCol : Equiv.Perm (Fin q) :=
              Equiv.permCongr (finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q))
                (blockPerm (blockSwap (r + 1) (i - r)) (1 : Equiv.Perm (Fin (q - (i + 1)))))
            (((Equiv.Perm.sign πV * Equiv.Perm.sign swapMid * Equiv.Perm.sign swapCol : ℤ) : k)) •
              garnirElement k V μ j hj r (by omega) xTop' z yBot' rest := by
      intro U
      let r := U.card
      have hr_le : r ≤ i := by simpa [r] using 𝓘                   U
      have hpi_all : p - r + (r + 1) = p + 1 := by omega
      let embV := U.orderEmbOfFin rfl
      have hVc : (𝒢           \ U : Finset (Fin i)).card = i - r := by
        rw [𝓍                , 𝓌                , 𝒵               , 𝒳               ]
      let embVc := (𝒢           \ U).orderEmbOfFin hVc
      let πV : Equiv.Perm (Fin i) :=
        (finCongr (by omega : i = r + (i - r))).trans
          (Equiv.ofBijective (Fin.addCases (fun u => embV u) (fun v => embVc v) :
            Fin (r + (i - r)) → Fin i)
            ((𝒰                                        _).mpr ⟨by
              intro a b hab
              induction a using Fin.addCases with
              | left u =>
                induction b using Fin.addCases with
                | left u' =>
                  simp only [Fin.addCases_left] at hab
                  exact congrArg (Fin.castAdd (i - r)) (embV.injective hab)
                | right v' =>
                  simp only [Fin.addCases_left, Fin.addCases_right] at hab
                  have h1 : embV u ∈ U := 𝒬                        U rfl u
                  have h2 : embVc v' ∈ 𝒢           \ U :=
                    𝒬                        (𝒢           \ U) hVc v'
                  rw [← hab] at h2
                  exact absurd h1 (𝓅.mp                h2).2
              | right v =>
                induction b using Fin.addCases with
                | left u' =>
                  simp only [Fin.addCases_left, Fin.addCases_right] at hab
                  have h1 : embV u' ∈ U := 𝒬                        U rfl u'
                  have h2 : embVc v ∈ 𝒢           \ U :=
                    𝒬                        (𝒢           \ U) hVc v
                  rw [hab] at h2
                  exact absurd h1 (𝓅.mp                h2).2
                | right v' =>
                  simp only [Fin.addCases_right] at hab
                  exact congrArg (Fin.natAdd r) (embVc.injective hab), by
              simp [𝒳               ]; omega⟩))
      let swapMid : Equiv.Perm (Fin (p + t)) :=
        Equiv.permCongr (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t))
          (blockPerm
            (blockPerm (1 : Equiv.Perm (Fin r)) (blockSwap (p - r) (i - r)))
            (1 : Equiv.Perm (Fin (r + 1))))
      let swapCol : Equiv.Perm (Fin q) :=
        Equiv.permCongr (finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q))
          (blockPerm (blockSwap (r + 1) (i - r)) (1 : Equiv.Perm (Fin (q - (i + 1)))))
      let permOfTau : Equiv.Perm (Fin (p - r + (r + 1))) → Equiv.Perm (Fin (p + t)) := fun τ =>
        (Equiv.permCongr (finCongr (by omega : i + (p - r + (r + 1)) = p + t))
          (blockPerm πV τ)) * swapMid
      have hpermOfTau_sign : ∀ τ : Equiv.Perm (Fin (p - r + (r + 1))),
          Equiv.Perm.sign (permOfTau τ) =
            Equiv.Perm.sign πV * Equiv.Perm.sign swapMid * Equiv.Perm.sign τ := by
        intro τ
        dsimp [permOfTau]
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, sign_blockPerm]
        exact mul_right_comm _ _ _
      have hpermOfTau_inj : 𝒴                  permOfTau := fun τ₁ τ₂ h => by
        dsimp [permOfTau] at h
        have h1 := Equiv.permCongr (finCongr (by omega : i + (p - r + (r + 1)) = p + t))
          |>.injective (mul_right_cancel h)
        ext w
        have := Equiv.Perm.congr_fun h1 (Fin.natAdd i w)
        rw [blockPerm_natAdd, blockPerm_natAdd] at this
        exact congrArg Fin.val (Fin.natAdd_injective _ _ this)
      have hpermOfTau_cast : ∀ (τ : Equiv.Perm (Fin (p - r + (r + 1)))) (a : Fin p),
          permOfTau τ (Fin.castAdd t a) =
            if ha : a.1 < r then ⟨(embV ⟨a.1, ha⟩).1, by omega⟩
            else ⟨i + (τ (Fin.castAdd (r + 1) ⟨a.1 - r, by have := a.isLt; omega⟩)).1, by
              have := (τ (Fin.castAdd (r + 1) ⟨a.1 - r, by have := a.isLt; omega⟩)).isLt
              rw [show t = i + 1 from rfl]; omega⟩ := by
        intro τ a
        dsimp only [permOfTau, swapMid]
        simp only [Equiv.Perm.coe_mul, 𝒲                  , Equiv.permCongr_apply]
        by_cases ha : a.1 < r
        · rw [dif_pos ha]
          have h1 : (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)).symm
              (Fin.castAdd t a) = Fin.castAdd (r + 1) (Fin.castAdd ((p - r) + (i - r)) ⟨a.1, ha⟩) := by
            ext; rfl
          rw [h1, blockPerm_castAdd, blockPerm_castAdd, Equiv.Perm.one_apply]
          have h2 : (finCongr (by omega : i + (p - r + (r + 1)) = p + t)).symm
              (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)
                (Fin.castAdd (r + 1) (Fin.castAdd ((p - r) + (i - r)) ⟨a.1, ha⟩))) =
              Fin.castAdd (p - r + (r + 1)) ⟨a.1, by omega⟩ := by ext; simp
          rw [h2, blockPerm_castAdd]
          ext
          change (πV ⟨a.1, ha.trans_le hr_le⟩).1 = _
          simp only [πV, Equiv.trans_apply, Equiv.ofBijective_apply]
          have h3 : finCongr (by omega : i = r + (i - r))
              ⟨a.1, ha.trans_le hr_le⟩ =
              Fin.castAdd (i - r) ⟨a.1, ha⟩ := by
            ext; rfl
          rw [h3, Fin.addCases_left]
        · rw [dif_neg ha]
          have ha_pos : r ≤ a.1 := 𝓈                ha
          have h1 : (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)).symm
              (Fin.castAdd t a) =
              Fin.castAdd (r + 1) (Fin.natAdd r (Fin.castAdd (i - r) ⟨a.1 - r, by have := a.isLt; omega⟩)) := by
            ext; simp; omega
          rw [h1, blockPerm_castAdd, blockPerm_natAdd, blockSwap_castAdd]
          have h2' : (finCongr (by omega : i + (p - r + (r + 1)) = p + t)).symm
              (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)
                (Fin.castAdd (r + 1) (Fin.natAdd r (Fin.cast (𝓋            (i - r) (p - r))
                  (Fin.natAdd (i - r) ⟨a.1 - r, by have := a.isLt; omega⟩))))) =
              Fin.natAdd i (Fin.castAdd (r + 1) ⟨a.1 - r, by have := a.isLt; omega⟩) := by
            ext; simp; omega
          rw [h2', blockPerm_natAdd]
          ext; simp
      have hpermOfTau_nat : ∀ (τ : Equiv.Perm (Fin (p - r + (r + 1)))) (v : Fin t),
          permOfTau τ (Fin.natAdd p v) =
            if hv : v.1 < i - r then ⟨(embVc ⟨v.1, hv⟩).1, by omega⟩
            else ⟨i + (τ (Fin.natAdd (p - r) ⟨v.1 - (i - r), by have := v.isLt; omega⟩)).1, by
              have := (τ (Fin.natAdd (p - r) ⟨v.1 - (i - r), by have := v.isLt; omega⟩)).isLt
              have ht_eq : t = i + 1 := rfl
              omega⟩ := by
        intro τ v
        dsimp only [permOfTau, swapMid]
        simp only [Equiv.Perm.coe_mul, 𝒲                  , Equiv.permCongr_apply]
        by_cases hv : v.1 < i - r
        · rw [dif_pos hv]
          have hrp : r ≤ p := hr_le.trans (by have ht_eq : t = i + 1 := rfl; omega)
          have h1 : (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)).symm
              (Fin.natAdd p v) =
              Fin.castAdd (r + 1) (Fin.natAdd r (Fin.natAdd (p - r) ⟨v.1, hv⟩)) := by
            ext; simp; omega
          rw [h1, blockPerm_castAdd, blockPerm_natAdd, blockSwap_natAdd]
          have h2 : (finCongr (by omega : i + (p - r + (r + 1)) = p + t)).symm
              (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)
                (Fin.castAdd (r + 1) (Fin.natAdd r (Fin.cast (𝓋            (i - r) (p - r))
                  (Fin.castAdd (p - r) ⟨v.1, hv⟩))))) =
              Fin.castAdd (p - r + (r + 1)) ⟨r + v.1, by omega⟩ := by
            ext; simp
          rw [h2, blockPerm_castAdd]
          ext
          simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, πV, Equiv.trans_apply,
            Equiv.ofBijective_apply]
          have h3 : Fin.cast (by omega : i = r + (i - r)) ⟨r + v.1, by omega⟩ =
              Fin.natAdd r ⟨v.1, hv⟩ := by
            ext; simp
          rw [h3, Fin.addCases_right]
        · rw [dif_neg hv]
          have h1 : (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)).symm
              (Fin.natAdd p v) = Fin.natAdd (r + ((p - r) + (i - r))) ⟨v.1 - (i - r), by
                have := v.isLt; omega⟩ := by
            ext; simp; omega
          rw [h1, blockPerm_natAdd, Equiv.Perm.one_apply]
          have h2 : (finCongr (by omega : i + (p - r + (r + 1)) = p + t)).symm
              (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)
                (Fin.natAdd (r + ((p - r) + (i - r))) ⟨v.1 - (i - r), by
                  have := v.isLt; omega⟩)) =
              Fin.natAdd i (Fin.natAdd (p - r) ⟨v.1 - (i - r), by have := v.isLt; omega⟩) := by
            ext; simp; omega
          rw [h2, blockPerm_natAdd]
          have hτ_lt := (τ (Fin.natAdd (p - r) ⟨v.1 - (i - r), by have := v.isLt; omega⟩)).isLt
          dsimp [Fin.natAdd]
      have hshuf : ∀ (τ : Equiv.Perm (Fin (p - r + (r + 1)))),
          IsShuffle (p - r) (r + 1) τ → IsShuffle p t (permOfTau τ) := by
        intro τ hτ
        constructor
        · intro a b hab
          rw [hpermOfTau_cast τ a, hpermOfTau_cast τ b]
          by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
          · simp only [dif_pos ha, dif_pos hb, Fin.mk_lt_mk]
            exact embV.strictMono (Fin.mk_lt_mk.mpr (Fin.mk_lt_mk.mp hab))
          · simp only [dif_pos ha, dif_neg hb, Fin.mk_lt_mk]
            exact (embV ⟨a.1, ha⟩).isLt.trans_le (𝓦                i _)
          · exfalso; exact ha ((Fin.mk_lt_mk.mp hab).trans hb)
          · simp only [dif_neg ha, dif_neg hb, Fin.mk_lt_mk]
            have hlt : (⟨a.1 - r, by have := a.isLt; omega⟩ : Fin (p - r)) <
                ⟨b.1 - r, by have := b.isLt; omega⟩ := by
              change a.1 - r < b.1 - r
              have hab' := Fin.mk_lt_mk.mp hab
              omega
            exact 𝓰                   (Fin.mk_lt_mk.mp (hτ.1 _ _ hlt)) i
        · intro u v huv
          rw [hpermOfTau_nat τ u, hpermOfTau_nat τ v]
          by_cases hu : u.1 < i - r <;> by_cases hv : v.1 < i - r
          · simp only [dif_pos hu, dif_pos hv, Fin.mk_lt_mk]
            exact embVc.strictMono (Fin.mk_lt_mk.mpr (Fin.mk_lt_mk.mp huv))
          · simp only [dif_pos hu, dif_neg hv, Fin.mk_lt_mk]
            exact (embVc ⟨u.1, hu⟩).isLt.trans_le (𝓦                i _)
          · exfalso; exact hu ((Fin.mk_lt_mk.mp huv).trans hv)
          · simp only [dif_neg hu, dif_neg hv, Fin.mk_lt_mk]
            have hlt : (⟨u.1 - (i - r), by have := u.isLt; omega⟩ : Fin (r + 1)) <
                ⟨v.1 - (i - r), by have := v.isLt; omega⟩ := by
              change u.1 - (i - r) < v.1 - (i - r)
              have huv' := Fin.mk_lt_mk.mp huv
              omega
            exact 𝓰                   (Fin.mk_lt_mk.mp (hτ.2 _ _ hlt)) i
      have hVof_eq : ∀ (τ : Equiv.Perm (Fin (p - r + (r + 1)))) (hτ : IsShuffle (p - r) (r + 1) τ),
          Vof ⟨permOfTau τ, hshuf τ hτ⟩ = U := by
        intro τ hτ
        ext u
        simp only [Vof, 𝒥                , 𝒩              , true_and, shuffleEquivSubset,
          Equiv.coe_fn_mk, 𝒸               ]
        constructor
        · rintro ⟨a, ha⟩
          rw [hpermOfTau_cast τ a] at ha
          by_cases har : a.1 < r
          · rw [dif_pos har] at ha
            have hua : embV ⟨a.1, har⟩ = u := Fin.ext (by simpa using congrArg Fin.val ha)
            rw [← hua]
            exact 𝒬                        U rfl _
          · rw [dif_neg har] at ha
            have hval := congrArg Fin.val ha
            simp only at hval
            have hu_lt := u.isLt
            omega
        · intro hu
          have hmem : u ∈ 𝒾         embV := by rw [𝒷                         ]; exact hu
          rcases hmem with ⟨a₀, ha₀⟩
          have har : a₀.1 < r := a₀.isLt
          have hap : a₀.1 < p := har.trans_le (by
            have hV_le : r ≤ i := by simpa [r] using 𝓘                   U
            omega)
          refine ⟨⟨a₀.1, hap⟩, ?_⟩
          rw [hpermOfTau_cast τ ⟨a₀.1, hap⟩, dif_pos har]
          apply Fin.ext
          simpa using congrArg Fin.val ha₀
      have hgeneral :
          (∑ σ ∈ 𝒢.filter           (fun σ => Vof σ = U), term σ) =
            let xTop' : Fin r → V := fun u => xTop (embV u)
            let yBot' : Fin (q - (r + 1)) → V := fun w =>
              if hw : w.1 < i - r then xTop (embVc ⟨w.1, hw⟩)
              else yBot ⟨w.1 - (i - r), by have := w.isLt; omega⟩
            (((Equiv.Perm.sign πV * Equiv.Perm.sign swapMid * Equiv.Perm.sign swapCol : ℤ) : k)) •
              garnirElement k V μ j hj r (by omega) xTop' z yBot' rest := by
        let Sτ := 𝒢.filter           (IsShuffle (p - r) (r + 1))
        rw [← 𝓀                   (𝒢.filter           (fun σ => Vof σ = U))]
        dsimp [garnirElement]
        rw [𝓒              , ← 𝓀                   Sτ]
        symm
        refine 𝓃              (fun τ _ =>
          ⟨⟨permOfTau τ.1, hshuf τ.1 (𝒥.mp                 τ.2).2⟩, by
            simp only [𝒥                , 𝒩              , true_and]
            exact hVof_eq τ.1 (𝒥.mp                 τ.2).2⟩) ?_ ?_ ?_ ?_
        · intro τ _; exact 𝒩               _
        · intro τ₁ _ τ₂ _ h
          exact Subtype.ext (hpermOfTau_inj (congrArg (fun x => x.1.1) h))
        · rintro ⟨⟨σ, hσ⟩, hσV⟩ _
          simp only [𝒥                , 𝒩              , true_and] at hσV
          let I := (shuffleEquivSubset p t ⟨σ, hσ⟩).1
          let W : Finset (Fin (p - r + (r + 1))) :=
            𝒢.filter           fun w => (⟨i + w.1, by have := w.isLt; omega⟩ : Fin (p + t)) ∈ I
          have hI_split : I.card =
              (I.filter (fun a : Fin (p + t) => a.1 < i)).card +
              (I.filter (fun a : Fin (p + t) => ¬ a.1 < i)).card :=
            (𝓖                                      (fun a : Fin (p + t) => a.1 < i)).symm
          have hI_lo : (I.filter (fun a : Fin (p + t) => a.1 < i)).card = r := by
            let embU : Fin i ↪ Fin (p + t) :=
              ⟨fun u => ⟨u.1, by have := u.isLt; have : t = i + 1 := rfl; omega⟩,
                fun a b h => Fin.ext (congrArg (Fin.val : Fin (p + t) → ℕ) h)⟩
            have hbij : (I.filter (fun a : Fin (p + t) => a.1 < i)) = U.map embU := by
              ext a
              simp only [𝒥                , 𝓓             ]
              constructor
              · rintro ⟨haI, hai⟩
                refine ⟨⟨a.1, hai⟩, ?_, Fin.ext rfl⟩
                rw [← hσV]
                simpa [Vof, I] using haI
              · rintro ⟨u, huV, rfl⟩
                rw [← hσV] at huV
                simp only [Vof, 𝒥                , 𝒩              , true_and] at huV
                exact ⟨huV, u.isLt⟩
            rw [hbij, 𝒿              ]
          have hI_hi : (I.filter (fun a : Fin (p + t) => ¬ a.1 < i)).card = W.card := by
            have ht_eq : t = i + 1 := rfl
            let embW : Fin (p - r + (r + 1)) ↪ Fin (p + t) :=
              ⟨fun w => ⟨i + w.1, by have := w.isLt; have hrp : r ≤ p := hr_le.trans (by omega); omega⟩,
                fun a b h => Fin.ext (by have hv := congrArg (Fin.val : Fin (p + t) → ℕ) h; simp only at hv; omega)⟩
            have hbij : (I.filter (fun a : Fin (p + t) => ¬ a.1 < i)) = W.map embW := by
              ext a
              simp only [𝒥                , 𝓓             ]
              constructor
              · rintro ⟨haI, hai⟩
                have ha_ge : i ≤ a.1 := 𝓈                hai
                refine ⟨⟨a.1 - i, by have := a.isLt; omega⟩, ?_,
                  Fin.ext (by change i + (a.1 - i) = a.1; omega)⟩
                simpa [W, show i + (a.1 - i) = a.1 by omega] using haI
              · rintro ⟨w, hwW, rfl⟩
                exact ⟨(𝒥.mp                 hwW).2, by change ¬ (i + w.1 < i); omega⟩
            rw [hbij, 𝒿              ]
          have hI_card : I.card = p := (shuffleEquivSubset p t ⟨σ, hσ⟩).2
          have hW_card : W.card = p - r := by omega
          let τ := (shuffleEquivSubset (p - r) (r + 1)).symm ⟨W, hW_card⟩
          refine ⟨⟨τ.1, 𝒥.mpr                 ⟨𝒩               _, τ.2⟩⟩, 𝒩               _, ?_⟩
          apply Subtype.ext
          apply (shuffleEquivSubset p t).injective
          ext a
          have hW_rng : ∀ w : Fin (p - r + (r + 1)),
              w ∈ (shuffleEquivSubset (p - r) (r + 1) τ).1 ↔ w ∈ W := by
            intro w; rw [(shuffleEquivSubset (p - r) (r + 1)).apply_symm_apply ⟨W, hW_card⟩]
          change a ∈ (shuffleEquivSubset p t ⟨permOfTau τ.1, hshuf τ.1 τ.2⟩).1 ↔ a ∈ I
          simp only [shuffleEquivSubset, Equiv.coe_fn_mk, 𝒸               , 𝒩              ,
            true_and]
          constructor
          · rintro ⟨b, rfl⟩
            rw [hpermOfTau_cast τ.1 b]
            by_cases hb : b.1 < r
            · rw [dif_pos hb]
              have hmem : embV ⟨b.1, hb⟩ ∈ U := 𝒬                        U rfl _
              have hmem' : embV ⟨b.1, hb⟩ ∈ Vof ⟨σ, hσ⟩ := by rw [hσV]; exact hmem
              simpa [Vof, I] using hmem'
            · rw [dif_neg hb]
              have hw : τ.1 (Fin.castAdd (r + 1) ⟨b.1 - r, by have := b.isLt; omega⟩) ∈
                  (shuffleEquivSubset (p - r) (r + 1) τ).1 := by
                simp only [shuffleEquivSubset, Equiv.coe_fn_mk, 𝒸               ,
                  𝒩              , true_and]
                exact ⟨⟨b.1 - r, by have := b.isLt; omega⟩, rfl⟩
              rw [hW_rng] at hw
              simpa [W] using hw
          · intro haI
            by_cases hai : a.1 < i
            · have haV : ⟨a.1, hai⟩ ∈ U := by
                rw [← hσV]
                simpa [Vof, I] using haI
              have hrng : ⟨a.1, hai⟩ ∈ 𝒾         embV := by
                rw [𝒷                         ]; exact haV
              rcases hrng with ⟨u, hu⟩
              have hup : u.1 < p := u.isLt.trans_le (by
                have hV_le : r ≤ i := by simpa [r] using 𝓘                   U
                omega)
              refine ⟨⟨u.1, hup⟩, ?_⟩
              rw [hpermOfTau_cast τ.1 ⟨u.1, hup⟩, dif_pos u.isLt]
              have hu_val := congrArg (Fin.val : Fin i → ℕ) hu
              simp only at hu_val
              ext; exact hu_val
            · have hai_ge : i ≤ a.1 := 𝓈                hai
              let w₀ : Fin (p - r + (r + 1)) := ⟨a.1 - i, by have := a.isLt; omega⟩
              have hw₀ : w₀ ∈ W := by
                simpa [W, w₀, show i + (a.1 - i) = a.1 by omega] using haI
              rw [← hW_rng w₀] at hw₀
              simp only [shuffleEquivSubset, Equiv.coe_fn_mk, 𝒸               ,
                𝒩              , true_and] at hw₀
              rcases hw₀ with ⟨b₀, hb₀⟩
              have hbp : r + b₀.1 < p := by have := b₀.isLt; omega
              refine ⟨⟨r + b₀.1, hbp⟩, ?_⟩
              rw [hpermOfTau_cast τ.1 ⟨r + b₀.1, hbp⟩, dif_neg (Nat.not_lt.mpr (𝓦                r b₀.1))]
              have hb_eq : (⟨(⟨r + b₀.1, hbp⟩ : Fin p).1 - r, by omega⟩ : Fin (p - r)) = b₀ := by
                ext; simp
              ext; simp only [hb_eq, hb₀, w₀]; omega
        · intro τ _
          dsimp only [term]
          rw [hpermOfTau_sign]
          have hcolj :
              (exteriorPower.ιMulti k p fun r0 => xConcat (permOfTau τ.1 (Fin.castAdd t r0))) =
                exteriorPower.ιMulti k p fun r0 =>
                  if hr : (r0 : ℕ) < r then xTop (embV ⟨r0, hr⟩)
                  else z (Fin.cast hpi_all (τ.1 (Fin.castAdd (r + 1)
                    ⟨r0 - r, by have := r0.isLt; omega⟩))) := by
            congr 1; ext r0
            rw [hpermOfTau_cast τ.1 r0]
            by_cases hr0 : r0.1 < r
            · rw [dif_pos hr0, dif_pos hr0]
              have hlt : (embV ⟨r0.1, hr0⟩).1 < i := (embV ⟨r0.1, hr0⟩).isLt
              dsimp only [xConcat]; rw [dif_pos hlt]
            · rw [dif_neg hr0, dif_neg hr0]
              dsimp only [xConcat]
              rw [dif_neg (by omega)]
              congr 1; ext; simp
          let v_target : Fin q → V := fun w =>
            if hw : (w : ℕ) < r + 1 then
              z (Fin.cast hpi_all (τ.1 (Fin.natAdd (p - r) ⟨w, hw⟩)))
            else if hw' : (w : ℕ) - (r + 1) < i - r then
              xTop (embVc ⟨(w : ℕ) - (r + 1), hw'⟩)
            else yBot ⟨(w : ℕ) - (r + 1) - (i - r), by have := w.isLt; omega⟩
          let v_raw : Fin q → V := fun w =>
            if hw : (w : ℕ) < t then xConcat (permOfTau τ.1 (Fin.natAdd p ⟨w, hw⟩))
            else yBot ⟨w - t, by have := w.isLt; omega⟩
          have hsw : ∀ w : Fin q, v_raw (swapCol w) = v_target w := by
            intro w
            dsimp only [swapCol, Equiv.permCongr_apply]
            by_cases hw1 : w.1 < r + 1
            · have hcast : (finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q)).symm w =
                  Fin.castAdd (q - (i + 1)) (Fin.castAdd (i - r) ⟨w.1, hw1⟩) := by ext; rfl
              rw [hcast, blockPerm_castAdd, blockSwap_castAdd]
              dsimp only [v_raw, v_target]
              have hlt_t : (i - r) + w.1 < t := by simp [t]; omega
              rw [dif_pos (by simp; exact hlt_t), dif_pos hw1]
              have harg_w1 :
                  (⟨(finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q)
                    (Fin.castAdd (q - (i + 1)) (Fin.cast (𝓋            (i - r) (r + 1))
                      (Fin.natAdd (i - r) ⟨w.1, hw1⟩)))).1, by simp; exact hlt_t⟩ : Fin t) =
                    ⟨(i - r) + w.1, hlt_t⟩ := by ext; simp
              have hperm := hpermOfTau_nat τ.1 ⟨(i - r) + w.1, hlt_t⟩
              rw [harg_w1, hperm, dif_neg (by simp)]
              dsimp only [xConcat]
              rw [dif_neg (by simp)]
              congr 1; ext; simp
            · by_cases hw2 : w.1 - (r + 1) < i - r
              · have hcast : (finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q)).symm w =
                    Fin.castAdd (q - (i + 1)) (Fin.natAdd (r + 1)
                      ⟨w.1 - (r + 1), hw2⟩) := by ext; simp; omega
                rw [hcast, blockPerm_castAdd, blockSwap_natAdd]
                dsimp only [v_raw, v_target]
                have hlt_t : w.1 - (r + 1) < t := by simp [t]; omega
                rw [dif_pos (by simp; exact hlt_t), dif_neg hw1, dif_pos hw2]
                have harg_w2 :
                    (⟨(finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q)
                      (Fin.castAdd (q - (i + 1)) (Fin.cast (𝓋            (i - r) (r + 1))
                        (Fin.castAdd (r + 1) ⟨w.1 - (r + 1), hw2⟩)))).1, by simp; exact hlt_t⟩ : Fin t) =
                      ⟨w.1 - (r + 1), hlt_t⟩ := by ext; simp
                have hperm := hpermOfTau_nat τ.1 ⟨w.1 - (r + 1), hlt_t⟩
                rw [harg_w2, hperm, dif_pos hw2]
                dsimp only [xConcat]
                have hlt_i : (embVc ⟨w.1 - (r + 1), hw2⟩).1 < i := (embVc _).isLt
                rw [dif_pos hlt_i]
              · have hcast : (finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q)).symm w =
                    Fin.natAdd ((r + 1) + (i - r)) ⟨w.1 - (i + 1), by
                      have := w.isLt; omega⟩ := by ext; simp; omega
                rw [hcast, blockPerm_natAdd, Equiv.Perm.one_apply]
                dsimp only [v_raw, v_target]
                rw [dif_neg (by simp [t]; omega), dif_neg hw1, dif_neg hw2]
                congr 1; ext; simp [t]; omega
          have hcolj1_eq : v_raw = fun r => v_target (swapCol.symm r) := by
            ext w; calc v_raw w = v_raw (swapCol (swapCol.symm w)) := by simp
              _ = v_target (swapCol.symm w) := hsw _
          have hcolj1 :
              exteriorPower.ιMulti k q v_raw =
                ((Equiv.Perm.sign swapCol : ℤ) : k) • exteriorPower.ιMulti k q v_target := by
            rw [hcolj1_eq, ιMulti_comp_perm v_target swapCol.symm]
            change ((Equiv.Perm.sign swapCol⁻¹ : ℤ) : k) • _ = _
            rw [Equiv.Perm.sign_inv]
          rw [hcolj, hcolj1, abwTprod_update_smul, smul_smul, smul_smul]
          have hsign_eq :
              ((Equiv.Perm.sign πV * Equiv.Perm.sign swapMid * Equiv.Perm.sign τ.1 : ℤ) : k) *
                  ((Equiv.Perm.sign swapCol : ℤ) : k) =
                ((Equiv.Perm.sign πV * Equiv.Perm.sign swapMid * Equiv.Perm.sign swapCol : ℤ) : k) *
                  ((Equiv.Perm.sign τ.1 : ℤ) : k) := by
            simp only [𝓜           ]
            ring
          rw [← hsign_eq]
          apply congrArg (_ • ·)
          apply congrArg abwTprod
          funext c
          by_cases hc1 : c = ⟨j + 1, hj⟩
          · subst hc1
            simp only [𝒪                   ]
            apply congrArg (exteriorPower.ιMulti k q); funext w
            dsimp only [v_target]
            by_cases hw1 : w.1 < r + 1
            · rw [dif_pos hw1, dif_pos hw1]
              exact congrArg z (Fin.ext (by simp only [Fin.val_cast]; exact congrArg Fin.val (congrArg τ.1 (Fin.ext rfl))))
            · rw [dif_neg hw1, dif_neg hw1]
          · simp only [𝒜                     hc1]
            by_cases hc0 : c = ⟨j, 𝒯                 hj⟩
            · subst hc0
              simp only [𝒪                   ]
              apply congrArg (exteriorPower.ιMulti k p); funext r0
              by_cases hr : r0.1 < r
              · rw [dif_pos hr, dif_pos hr]
              · rw [dif_neg hr, dif_neg hr]
                exact congrArg z (Fin.ext (by simp only [Fin.val_cast]; exact congrArg Fin.val (congrArg τ.1 (Fin.ext rfl))))
            · simp only [𝒜                     hc0]
      by_cases hU : U = 𝒢          
      · rw [dif_pos hU, hgeneral]
        subst hU
        have hr_eq : (𝒢           : Finset (Fin i)).card = i := 𝒳                i
        have hr_i : r = i := hr_eq
        have hembV : ∀ u : Fin (𝒢           : Finset (Fin i)).card,
            ((𝒢           : Finset (Fin i)).orderEmbOfFin rfl u).1 = u.1 := by
          have huniq :
              (⟨⟨fun (u : Fin (𝒢           : Finset (Fin i)).card) =>
                  ⟨u.1, by have := u.isLt; omega⟩,
                fun a b h => Fin.ext (congrArg (Fin.val : Fin i → ℕ) h)⟩,
                fun {_ _} => Iff.rfl⟩ : Fin (𝒢           : Finset (Fin i)).card ↪o Fin i) =
              (𝒢           : Finset (Fin i)).orderEmbOfFin rfl :=
            𝓆                            rfl fun _ => 𝒩               _
          intro u; rw [← huniq]; rfl
        have hπV1 : πV = 1 := by
          ext u
          simp only [πV, Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.Perm.one_apply]
          have hlt : u.1 < (𝒢           : Finset (Fin i)).card := by rw [hr_eq]; exact u.isLt
          have hcast : finCongr (by omega : i = r + (i - r)) u =
              Fin.castAdd (i - r) ⟨u.1, hlt⟩ := by
            ext; rfl
          rw [hcast, Fin.addCases_left]
          exact hembV ⟨u.1, hlt⟩
        have hir : i - r = 0 := by omega
        have hswapMid1 : swapMid = 1 := by
          apply Equiv.ext
          intro a
          rw [Equiv.Perm.one_apply]
          dsimp only [swapMid]
          rw [Equiv.permCongr_apply]
          have heq :
              blockPerm
                (blockPerm (1 : Equiv.Perm (Fin r)) (blockSwap (p - r) (i - r)))
                (1 : Equiv.Perm (Fin (r + 1)))
                ((finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)).symm a) =
              (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)).symm a := by
            ext
            by_cases ha1 : a.1 < r
            · have hc : (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)).symm a =
                  Fin.castAdd (r + 1) (Fin.castAdd ((p - r) + (i - r)) ⟨a.1, ha1⟩) := by
                ext; rfl
              rw [hc, blockPerm_castAdd, blockPerm_castAdd, Equiv.Perm.one_apply]
            · by_cases ha2 : a.1 < p
              · have hc : (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)).symm a =
                    Fin.castAdd (r + 1) (Fin.natAdd r (Fin.castAdd (i - r)
                      ⟨a.1 - r, by omega⟩)) := by ext; simp; omega
                rw [hc, blockPerm_castAdd, blockPerm_natAdd, blockSwap_castAdd]
                simp [hir]
              · have hc : (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)).symm a =
                    Fin.natAdd (r + ((p - r) + (i - r))) ⟨a.1 - p, by
                      have := a.isLt; omega⟩ := by ext; simp; omega
                rw [hc, blockPerm_natAdd]
                simp
          exact (congrArg (finCongr (by omega : r + ((p - r) + (i - r)) + (r + 1) = p + t)) heq).trans
            ((finCongr _).apply_symm_apply a)
        have hswapCol1 : swapCol = 1 := by
          apply Equiv.ext
          intro w
          rw [Equiv.Perm.one_apply]
          dsimp only [swapCol]
          rw [Equiv.permCongr_apply]
          have heq :
              blockPerm (blockSwap (r + 1) (i - r)) (1 : Equiv.Perm (Fin (q - (i + 1))))
                ((finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q)).symm w) =
              (finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q)).symm w := by
            ext
            by_cases hw1 : w.1 < r + 1
            · have hc : (finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q)).symm w =
                  Fin.castAdd (q - (i + 1)) (Fin.castAdd (i - r) ⟨w.1, hw1⟩) := by ext; rfl
              rw [hc, blockPerm_castAdd, blockSwap_castAdd]
              simp [hir]
            · have hc : (finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q)).symm w =
                  Fin.natAdd ((r + 1) + (i - r)) ⟨w.1 - (i + 1), by
                    have := w.isLt; omega⟩ := by ext; simp; omega
              rw [hc, blockPerm_natAdd]
              simp
          exact (congrArg (finCongr (by omega : ((r + 1) + (i - r)) + (q - (i + 1)) = q)) heq).trans
            ((finCongr _).apply_symm_apply w)
        simp only [hπV1, hswapMid1, hswapCol1, Equiv.Perm.sign_one, mul_one, Units.val_one,
          𝓻           , one_smul]
        -- Note `r = i`, so `garnirElement` with `r = (Finset.univ : Finset (Fin i)).card` matches `i`!
        dsimp [garnirElement]
        rw [← 𝓀                   (𝒢.filter           (IsShuffle (p - r) (r + 1)))]
        rw [← 𝓀                   (𝒢.filter           (IsShuffle (p - i) (i + 1)))]
        refine 𝓃              (fun τ _ =>
          ⟨Equiv.permCongr (finCongr (by omega : p - r + (r + 1) = p - i + (i + 1))) τ.1, by
            have hτ := (𝒥.mp                 τ.2).2
            refine 𝒥.mpr                 ⟨𝒩               _, ?_⟩
            constructor
            · intro a b hab
              have ha_eq : (finCongr (by omega : p - r + (r + 1) = p - i + (i + 1))).symm
                  (Fin.castAdd (i + 1) a) = Fin.castAdd (r + 1) ⟨a.1, by omega⟩ := Fin.ext rfl
              have hb_eq : (finCongr (by omega : p - r + (r + 1) = p - i + (i + 1))).symm
                  (Fin.castAdd (i + 1) b) = Fin.castAdd (r + 1) ⟨b.1, by omega⟩ := Fin.ext rfl
              rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Fin.lt_def,
                finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast, ha_eq, hb_eq]
              exact hτ.1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
            · intro a b hab
              have ha_eq : (finCongr (by omega : p - r + (r + 1) = p - i + (i + 1))).symm
                  (Fin.natAdd (p - i) a) = Fin.natAdd (p - r) ⟨a.1, by omega⟩ := Fin.ext (by simp; omega)
              have hb_eq : (finCongr (by omega : p - r + (r + 1) = p - i + (i + 1))).symm
                  (Fin.natAdd (p - i) b) = Fin.natAdd (p - r) ⟨b.1, by omega⟩ := Fin.ext (by simp; omega)
              rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Fin.lt_def,
                finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast, ha_eq, hb_eq]
              exact hτ.2 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab⟩) ?_ ?_ ?_ ?_
        · intro τ _; exact 𝒩               _
        · intro τ₁ _ τ₂ _ h
          exact Subtype.ext ((Equiv.permCongr (finCongr (by omega : p - r + (r + 1) = p - i + (i + 1)))).injective
            (congrArg Subtype.val h))
        · rintro ⟨τ, hτ⟩ _
          have hτs := (𝒥.mp                 hτ).2
          let τ' : Equiv.Perm (Fin (p - r + (r + 1))) :=
            Equiv.permCongr (finCongr (by omega : p - i + (i + 1) = p - r + (r + 1))) τ
          refine ⟨⟨τ', 𝒥.mpr                 ⟨𝒩               _, ⟨fun a b hab => by
            have ha_eq : (finCongr (by omega : p - i + (i + 1) = p - r + (r + 1))).symm
                (Fin.castAdd (r + 1) a) = Fin.castAdd (i + 1) ⟨a.1, by omega⟩ := Fin.ext rfl
            have hb_eq : (finCongr (by omega : p - i + (i + 1) = p - r + (r + 1))).symm
                (Fin.castAdd (r + 1) b) = Fin.castAdd (i + 1) ⟨b.1, by omega⟩ := Fin.ext rfl
            rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Fin.lt_def,
              finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast, ha_eq, hb_eq]
            exact hτs.1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab,
            fun a b hab => by
            have ha_eq : (finCongr (by omega : p - i + (i + 1) = p - r + (r + 1))).symm
                (Fin.natAdd (p - r) a) = Fin.natAdd (p - i) ⟨a.1, by omega⟩ := Fin.ext (by simp; omega)
            have hb_eq : (finCongr (by omega : p - i + (i + 1) = p - r + (r + 1))).symm
                (Fin.natAdd (p - r) b) = Fin.natAdd (p - i) ⟨b.1, by omega⟩ := Fin.ext (by simp; omega)
            rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Fin.lt_def,
              finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast, ha_eq, hb_eq]
            exact hτs.2 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab⟩⟩⟩,
            𝒩               _, ?_⟩
          ext a; simp [τ']
        · intro τ _
          rw [Equiv.Perm.sign_permCongr]
          apply congrArg (_ • ·)
          apply congrArg abwTprod
          funext c
          by_cases hc1 : c = ⟨j + 1, hj⟩
          · subst hc1
            simp only [𝒪                   ]
            apply congrArg (exteriorPower.ιMulti k q); funext w
            by_cases hw1 : w.1 < r + 1
            · rw [dif_pos hw1, dif_pos (by omega : w.1 < i + 1)]
              congr 1; ext; simp; congr 2; ext; simp [hr_i]
            · rw [dif_neg hw1, dif_neg (by omega : ¬ w.1 < i + 1)]
              rw [dif_neg (by omega : ¬ w.1 - (r + 1) < i - r)]
              congr 1; ext; simp; omega
          · rw [𝒜                     hc1, 𝒜                     hc1]
            by_cases hc0 : c = ⟨j, 𝒯                 hj⟩
            · subst hc0
              simp only [𝒪                   ]
              apply congrArg (exteriorPower.ιMulti k p); funext r0
              by_cases hr0 : r0.1 < r
              · rw [dif_pos hr0, dif_pos (by omega : r0.1 < i)]
                congr 1; ext; exact hembV ⟨r0.1, hr0⟩
              · rw [dif_neg hr0, dif_neg (by omega : ¬ r0.1 < i)]
                congr 1; ext; simp; congr 2; ext; simp [hr_i]
            · rw [𝒜                     hc0, 𝒜                     hc0]
      · rw [dif_neg hU]
        exact hgeneral
    have hsplit : abwBoxElement k V μ j hj t ht1 htq xConcat yBot rest =
        garnirElement k V μ j hj i hiq xTop z yBot rest +
          ∑ U ∈ 𝒢.erase           𝒢          ,
            ∑ σ ∈ 𝒢.filter           (fun σ => Vof σ = U), term σ := by
      rw [hbox_eq, ← 𝓔                    𝒢           _ (𝒩               (𝒢           : Finset (Fin i)))]
      rw [hfiber 𝒢          , dif_pos rfl]
    have hrest_mem :
        (∑ U ∈ 𝒢.erase           𝒢          ,
          ∑ σ ∈ 𝒢.filter           (fun σ => Vof σ = U), term σ) ∈ abwRel k V μ := by
      refine Submodule.sum_mem _ fun U hU => ?_
      have hne : U ≠ 𝒢           := 𝓩                      hU
      rw [hfiber U, dif_neg hne]
      refine Submodule.smul_mem _ _ ?_
      have hUi_lt : U.card < i := by
        have hss : U ⊂ 𝒢           := 𝓧.mpr                       hne
        simpa [𝒵               , 𝒳               ] using 𝓬                   hss
      exact ih U.card hUi_lt (by omega) _ z _ rest
    have hcomb : garnirElement k V μ j hj i hiq xTop z yBot rest =
        abwBoxElement k V μ j hj t ht1 htq xConcat yBot rest -
          ∑ U ∈ 𝒢.erase           𝒢          ,
            ∑ σ ∈ 𝒢.filter           (fun σ => Vof σ = U), term σ :=
      eq_sub_of_add_eq hsplit.symm
    rw [hcomb]
    exact (abwRel k V μ).sub_mem hbox hrest_mem

/-- Sorting an injective `Fin d → I` into `Set.powersetCard I d`. -/
private noncomputable def sortInj {I : Type*} [LinearOrder I] {d : ℕ} (u : Fin d → I)
    (hu : 𝒴                  u) :
    Σ (s : Set.powersetCard I d), { ρ : Equiv.Perm (Fin d) //
      u = (s.val.orderEmbOfFin s.prop) ∘ ρ } := by
  classical
  let s : Set.powersetCard I d :=
    ⟨𝓂            u 𝒢          , 𝓁.mpr                        (by
      rw [𝒹                              _ hu, 𝒵               , 𝒳               ])⟩
  let e := s.val.orderEmbOfFin (𝒦                        s)
  have hrng : ∀ r : Fin d, ∃ a : Fin d, u r = e a := by
    intro r
    have hmem : u r ∈ 𝒾         e := by
      dsimp [e]
      rw [𝒷                         ]
      exact 𝓨                       u (𝒩               r)
    rcases hmem with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  choose f hf using hrng
  have hfinj : 𝒴                  f := fun r₁ r₂ h =>
    hu (by rw [hf r₁, hf r₂, h])
  let ρ : Equiv.Perm (Fin d) :=
    Equiv.ofBijective f ((𝒰                                        f).mpr ⟨hfinj, rfl⟩)
  exact ⟨s, ⟨ρ, funext fun r => hf r⟩⟩

/-- Column-lexicographic strict order on `Π j : Fin n, Set.powersetCard I (len j)`. -/
private def ColLex {n : ℕ} {len : Fin n → ℕ} {I : Type*} [LinearOrder I]
    (s t : ∀ j : Fin n, Set.powersetCard I (len j)) : Prop :=
  ∃ j : Fin n, (∀ j' < j, s j' = t j') ∧
    ∃ r : Fin (len j),
      (∀ r' < r, (s j).val.orderEmbOfFin (s j).prop r' = (t j).val.orderEmbOfFin (t j).prop r') ∧
      (s j).val.orderEmbOfFin (s j).prop r < (t j).val.orderEmbOfFin (t j).prop r

private lemma colLex_irrefl {n : ℕ} {len : Fin n → ℕ} {I : Type*} [LinearOrder I]
    (s : ∀ j : Fin n, Set.powersetCard I (len j)) : ¬ ColLex s s := by
  rintro ⟨j, _, r, _, hr⟩
  exact lt_irrefl _ hr

private lemma colLex_trans {n : ℕ} {len : Fin n → ℕ} {I : Type*} [LinearOrder I]
    {s t u : ∀ j : Fin n, Set.powersetCard I (len j)} (hst : ColLex s t) (htu : ColLex t u) :
    ColLex s u := by
  rcases hst with ⟨j₁, hj₁, r₁, hr₁, hlt₁⟩
  rcases htu with ⟨j₂, hj₂, r₂, hr₂, hlt₂⟩
  rcases lt_trichotomy j₁ j₂ with h12 | rfl | h21
  · refine ⟨j₁, fun j' hj' => (hj₁ j' hj').trans (hj₂ j' (hj'.trans h12)), r₁, ?_, ?_⟩
    · have heq := congrArg (fun x : Set.powersetCard I (len j₁) => x.val.orderEmbOfFin x.prop)
        (hj₂ j₁ h12)
      intro r' hr'; rw [hr₁ r' hr']; exact congrFun (congrArg DFunLike.coe heq) r'
    · have heq := congrArg (fun x : Set.powersetCard I (len j₁) => x.val.orderEmbOfFin x.prop)
        (hj₂ j₁ h12)
      have := congrFun (congrArg DFunLike.coe heq) r₁
      rw [← this]; exact hlt₁
  · refine ⟨j₁, fun j' hj' => (hj₁ j' hj').trans (hj₂ j' hj'), ?_⟩
    rcases lt_trichotomy r₁ r₂ with r12 | rfl | r21
    · refine ⟨r₁, fun r' hr' => (hr₁ r' hr').trans (hr₂ r' (hr'.trans r12)), ?_⟩
      rw [← hr₂ r₁ r12]; exact hlt₁
    · exact ⟨r₁, fun r' hr' => (hr₁ r' hr').trans (hr₂ r' hr'), hlt₁.trans hlt₂⟩
    · refine ⟨r₂, fun r' hr' => (hr₁ r' (hr'.trans r21)).trans (hr₂ r' hr'), ?_⟩
      rw [hr₁ r₂ r21]; exact hlt₂
  · refine ⟨j₂, fun j' hj' => (hj₁ j' (hj'.trans h21)).trans (hj₂ j' hj'), r₂, ?_, ?_⟩
    · have heq := congrArg (fun x : Set.powersetCard I (len j₂) => x.val.orderEmbOfFin x.prop)
        (hj₁ j₂ h21)
      intro r' hr'; rw [← hr₂ r' hr']; exact congrFun (congrArg DFunLike.coe heq) r'
    · have heq := congrArg (fun x : Set.powersetCard I (len j₂) => x.val.orderEmbOfFin x.prop)
        (hj₁ j₂ h21)
      have := congrFun (congrArg DFunLike.coe heq) r₂
      rw [this]; exact hlt₂

/-- Column-lex decrease when replacing upper entries by strictly smaller ones from column `j + 1`. -/
private lemma col_strict_lt_of_replace {I : Type*} [LinearOrder I] {p i : ℕ} (hip : i < p)
    (emb emb' : Fin p ↪o I)
    (h_fix : ∀ r : Fin p, r.1 < i → emb r ∈ 𝒾         emb')
    (h_bound : ∀ x ∈ 𝒾         emb', emb ⟨i, hip⟩ ≤ x → x ∈ 𝒾         emb)
    (h_extra : ∃ x ∈ 𝒾         emb', x < emb ⟨i, hip⟩ ∧ ∀ r : Fin p, r.1 < i → x ≠ emb r) :
    ∃ r : Fin p, (∀ r' < r, emb' r' = emb r') ∧ emb' r < emb r := by
  classical
  have hle : ∀ r : Fin p, emb' r ≤ emb r := by
    intro r
    by_contra hgt
    have hlt : emb r < emb' r := lt_of_not_ge hgt
    have hsub : 𝒢.filter           (fun a : Fin p => emb' a ≤ emb r) ⊆ 𝓹          r := by
      intro a ha
      rw [𝓴             ]
      by_contra har
      have hge : r ≤ a := le_of_not_gt har
      have h1 := (𝒥.mp                 ha).2
      exact absurd (lt_of_lt_of_le hlt (emb'.monotone hge)) (not_lt.mpr h1)
    have hcard_lt : (𝒢.filter           (fun a : Fin p => emb' a ≤ emb r)).card < r.1 + 1 := by
      have h1 := 𝓙                   hsub
      rw [Fin.card_Iio] at h1
      omega
    have hcard_ge : r.1 + 1 ≤ (𝒢.filter           (fun a : Fin p => emb' a ≤ emb r)).card := by
      by_cases hri : r.1 < i
      · let S := 𝓺          r
        have hS_card : S.card = r.1 + 1 := by simp [S, Fin.card_Iic]
        have hS_inj : ∀ r' ∈ S, ∃ a : Fin p, emb' a = emb r' ∧ emb' a ≤ emb r := by
          intro r' hr'
          have hr'le : r' ≤ r := 𝓵.mp              hr'
          rcases h_fix r' (lt_of_le_of_lt hr'le hri) with ⟨a, ha⟩
          exact ⟨a, ha, ha.symm ▸ emb.monotone hr'le⟩
        refine hS_card ▸ 𝓥                           
          (fun r' => if hr' : r' ∈ S then Classical.choose (hS_inj r' hr') else ⟨0, Nat.zero_lt_of_lt hip⟩)
          (fun r' hr' => by
            dsimp only
            rw [dif_pos (𝒻.mp              hr')]
            exact 𝒻.mpr              (𝒥.mpr                 ⟨𝒩               _,
              (Classical.choose_spec (hS_inj r' hr')).2⟩))
          (fun r₁ hr₁ r₂ hr₂ h => by
            dsimp only at h
            rw [dif_pos (𝒻.mp              hr₁), dif_pos (𝒻.mp              hr₂)] at h
            have h1 := (Classical.choose_spec (hS_inj r₁ hr₁)).1
            have h2 := (Classical.choose_spec (hS_inj r₂ hr₂)).1
            exact emb.injective (by rw [← h1, ← h2, h]))
      · have hri_ge : i ≤ r.1 := 𝓈                hri
        have hle_i : emb ⟨i, hip⟩ ≤ emb r := emb.monotone (Fin.mk_le_mk.mpr hri_ge)
        let A := 𝒢.filter           (fun a : Fin p => emb r < emb' a)
        have hA_exists : ∀ a ∈ A, ∃ r' ∈ 𝓭          r, emb r' = emb' a := by
          intro a ha
          have hlt' : emb r < emb' a := (𝒥.mp                 ha).2
          rcases h_bound (emb' a) (𝓊                  a) (le_trans hle_i hlt'.le) with ⟨r', hr'⟩
          refine ⟨r', 𝔐.mpr              ?_, hr'⟩
          by_contra hr'_le
          have hr'r : r' ≤ r := le_of_not_gt hr'_le
          exact absurd (lt_of_lt_of_le hlt' (hr' ▸ emb.monotone hr'r)) (lt_irrefl _)
        have hA_card : A.card ≤ (𝓭          r).card := by
          refine 𝓥                           
            (fun a => if ha : a ∈ A then Classical.choose (hA_exists a ha) else r)
            (fun a ha => by
              dsimp only
              rw [dif_pos (𝒻.mp              ha)]
              exact 𝒻.mpr              (Classical.choose_spec (hA_exists a ha)).1)
            (fun a₁ ha₁ a₂ ha₂ heq => by
              dsimp only at heq
              rw [dif_pos (𝒻.mp              ha₁), dif_pos (𝒻.mp              ha₂)] at heq
              have h1 := (Classical.choose_spec (hA_exists a₁ ha₁)).2
              have h2 := (Classical.choose_spec (hA_exists a₂ ha₂)).2
              exact emb'.injective (by rw [← h1, ← h2, heq]))
        have hIoi : (𝓭          r).card = p - (r.1 + 1) := by simp [Fin.card_Ioi]; omega
        have hsplit := 𝓖                                      (s := (𝒢           : Finset (Fin p)))
          (p := fun a => emb' a ≤ emb r)
        have hnot : (𝒢.filter           (fun a : Fin p => ¬ emb' a ≤ emb r)) = A := by
          ext a; simp [A, not_le]
        rw [hnot, 𝒵               , 𝒳               ] at hsplit
        omega
    omega
  -- Now show `emb' ≠ emb` using `h_extra`!
  have hne : emb' ≠ emb := by
    intro heq
    rcases h_extra with ⟨x, ⟨a, rfl⟩, hxlt, hxne⟩
    rw [heq] at hxlt
    by_cases hai : a.1 < i
    · exact hxne a hai (congrArg (fun f => f a) heq)
    · exact absurd (emb.monotone (Fin.mk_le_mk.mpr (𝓈                hai))) (not_le.mpr hxlt)
  have hex : ∃ r : Fin p, emb' r ≠ emb r := by
    by_contra hall
    push Not at hall
    exact hne (RelEmbedding.ext hall)
  let r₀ := 𝓷           (𝒢.filter           fun r : Fin p => emb' r ≠ emb r)
    (let ⟨r, hr⟩ := hex; ⟨r, 𝒥.mpr                 ⟨𝒩               r, hr⟩⟩)
  have hr₀_mem := 𝓲               (𝒢.filter           fun r : Fin p => emb' r ≠ emb r)
    (let ⟨r, hr⟩ := hex; ⟨r, 𝒥.mpr                 ⟨𝒩               r, hr⟩⟩)
  have hr₀_ne : emb' r₀ ≠ emb r₀ := (𝒥.mp                 hr₀_mem).2
  refine ⟨r₀, ?_, lt_of_le_of_ne (hle r₀) hr₀_ne⟩
  intro r' hr'
  by_contra hne'
  have hmem' : r' ∈ 𝒢.filter           (fun r : Fin p => emb' r ≠ emb r) :=
    𝒥.mpr                 ⟨𝒩               r', hne'⟩
  have hle' := 𝓳              _ r' hmem'
  exact absurd hr' (not_lt.mpr hle')

/-- Predicate characterizing semistandard index tuples in `Π j, Set.powersetCard I (μ.colLen j)`. -/
private def IsSSYTIdx (μ : YoungDiagram) {I : Type*} [LinearOrder I]
    (s : ∀ j : Fin (μ.rowLen 0), Set.powersetCard I (μ.colLen j)) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 < μ.rowLen 0) (i : ℕ) (hi : i < μ.colLen (j + 1)),
    (s ⟨j, 𝒯                 hj⟩).val.orderEmbOfFin (s _).prop
      ⟨i, hi.trans_le (μ.colLen_anti _ _ (𝓏           j))⟩ ≤
    (s ⟨j + 1, hj⟩).val.orderEmbOfFin (s _).prop ⟨i, hi⟩

/-- Straightening modulo `abwRel`: semistandard basis vectors span `ABWTensor` modulo `abwRel`. -/
private lemma abw_span_ssyt {k V I : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [LinearOrder I] (μ : YoungDiagram) (b : Module.Basis I k V) :
    ∀ w : ABWTensor k V μ,
      w ∈ Submodule.span k { z : ABWTensor k V μ |
        ∃ s : ∀ j : Fin (μ.rowLen 0), Set.powersetCard I (μ.colLen j),
          IsSSYTIdx μ s ∧
          z = PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) =>
            (b.exteriorPower (μ.colLen j)) (s j) } ⊔ abwRel k V μ := by
  classical
  let B := Basis.piTensorProduct (R := k) fun j : Fin (μ.rowLen 0) => b.exteriorPower (μ.colLen j)
  let B_abw : (∀ j : Fin (μ.rowLen 0), Set.powersetCard I (μ.colLen j)) → ABWTensor k V μ :=
    fun s => B s
  let Target : Submodule k (ABWTensor k V μ) := Submodule.span k { z : ABWTensor k V μ |
    ∃ s : ∀ j : Fin (μ.rowLen 0), Set.powersetCard I (μ.colLen j),
      IsSSYTIdx μ s ∧
      z = PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) =>
        (b.exteriorPower (μ.colLen j)) (s j) } ⊔ abwRel k V μ
  have hB : ∀ s : ∀ j : Fin (μ.rowLen 0), Set.powersetCard I (μ.colLen j),
      B_abw s ∈ Target := by
    intro s₀
    let E : Finset I := 𝒢.biUnion           fun j => (s₀ j).val
    let liftE : (∀ j : Fin (μ.rowLen 0), Set.powersetCard ↥E (μ.colLen j)) →
        (∀ j : Fin (μ.rowLen 0), Set.powersetCard I (μ.colLen j)) := fun t j =>
      ⟨(t j).val.map ⟨Subtype.val, Subtype.val_injective⟩,
        𝓁.mpr                        (by rw [𝒿              ]; exact 𝒦                        (t j))⟩
    have : IsTrans (∀ j : Fin (μ.rowLen 0), Set.powersetCard ↥E (μ.colLen j)) ColLex :=
      ⟨fun _ _ _ => colLex_trans⟩
    have : Std.Irrefl (ColLex : (∀ j : Fin (μ.rowLen 0), Set.powersetCard ↥E (μ.colLen j)) →
        (∀ j : Fin (μ.rowLen 0), Set.powersetCard ↥E (μ.colLen j)) → Prop) :=
      ⟨fun _ => colLex_irrefl _⟩
    have hwf : WellFounded (ColLex : (∀ j : Fin (μ.rowLen 0), Set.powersetCard ↥E (μ.colLen j)) →
        (∀ j : Fin (μ.rowLen 0), Set.powersetCard ↥E (μ.colLen j)) → Prop) :=
      𝓗                                     _
    have hE : ∀ t : ∀ j : Fin (μ.rowLen 0), Set.powersetCard ↥E (μ.colLen j),
        B_abw (liftE t) ∈ Target := by
      intro t
      induction t using hwf.induction with
      | h t ih =>
        by_cases hss : IsSSYTIdx μ (liftE t)
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨liftE t, hss,
            show B (liftE t) = _ from Basis.piTensorProduct_apply _ _⟩)
        · -- Pick a violation `(j, i)` where row `i` of col `j` > row `i` of col `j + 1`
          dsimp [IsSSYTIdx] at hss
          push Not at hss
          rcases hss with ⟨j, hj, i, hi, hviol⟩
          let p := μ.colLen j
          let q := μ.colLen (j + 1)
          have hqp : q ≤ p := μ.colLen_anti j (j + 1) (𝓏           j)
          have hip : i < p := hi.trans_le hqp
          let j₀ : Fin (μ.rowLen 0) := ⟨j, 𝒯                 hj⟩
          let j₁ : Fin (μ.rowLen 0) := ⟨j + 1, hj⟩
          have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
          let emb0 := (t j₀).val.orderEmbOfFin (𝒦                        (t j₀))
          let emb1 := (t j₁).val.orderEmbOfFin (𝒦                        (t j₁))
          have hemb_lift_any : ∀ {d : ℕ} (s_c : Set.powersetCard ↥E d) (r : Fin d),
              ((s_c.val.map ⟨Subtype.val, Subtype.val_injective⟩).orderEmbOfFin
                (by rw [𝒿              ]; exact 𝒦                        s_c) r) =
                (s_c.val.orderEmbOfFin (𝒦                        s_c) r).1 := by
            intro d s_c r
            let g : Fin d ↪o I :=
              ⟨⟨fun a => (s_c.val.orderEmbOfFin (𝒦                        s_c) a).1,
                Subtype.val_injective.comp
                  (s_c.val.orderEmbOfFin (𝒦                        s_c)).injective⟩,
                fun {_ _} => (s_c.val.orderEmbOfFin (𝒦                        s_c)).le_iff_le⟩
            have huniq : (s_c.val.map ⟨Subtype.val, Subtype.val_injective⟩).orderEmbOfFin
                (by rw [𝒿              ]; exact 𝒦                        s_c) = g :=
              (𝓆                           
                (by rw [𝒿              ]; exact 𝒦                        s_c)
                fun a => 𝓓.mpr              ⟨_, 𝒬                        s_c.val
                  (𝒦                        s_c) a, rfl⟩).symm
            exact congrFun (congrArg DFunLike.coe huniq) r
          have hemb_lift : ∀ (u : ∀ c : Fin (μ.rowLen 0), Set.powersetCard ↥E (μ.colLen c))
              (c : Fin (μ.rowLen 0)) (r : Fin (μ.colLen c)),
              ((liftE u c).val.orderEmbOfFin (𝒦                        (liftE u c)) r) =
                ((u c).val.orderEmbOfFin (𝒦                        (u c)) r).1 :=
            fun u c r => hemb_lift_any (u c) r
          have hviolE : emb1 ⟨i, by dsimp [j₁]; exact hi⟩ < emb0 ⟨i, by dsimp [j₀]; exact hip⟩ := by
            change (emb1 ⟨i, _⟩).1 < (emb0 ⟨i, _⟩).1
            have hviol' := hviol
            rw [hemb_lift t ⟨j + 1, hj⟩ ⟨i, hi⟩,
              hemb_lift t ⟨j, 𝒯                 hj⟩ ⟨i, hip⟩] at hviol'
            exact hviol'
          let xTop : Fin i → V := fun r => b (emb0 ⟨r.1, by dsimp [j₀]; omega⟩).1
          let zIdx : Fin (p + 1) → ↥E := fun a =>
            if ha : a.1 < p - i then emb0 ⟨i + a.1, by dsimp [j₀]; omega⟩
            else emb1 ⟨a.1 - (p - i), by have := a.isLt; dsimp [j₁]; omega⟩
          let z : Fin (p + 1) → V := fun a => b (zIdx a).1
          let yBot : Fin (q - (i + 1)) → V := fun w =>
            b (emb1 ⟨i + 1 + w.1, by have := w.isLt; dsimp [j₁]; omega⟩).1
          let rest : ∀ c : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen c) V := fun c =>
            (b.exteriorPower (μ.colLen c)) (liftE t c)
          have hgarnir : garnirElement k V μ j hj i hi xTop z yBot rest ∈ Target :=
            Submodule.mem_sup_right (garnir_mem_abwRel μ j hj i hi xTop z yBot rest)
          have hpi : p - i + (i + 1) = p + 1 := by omega
          let Sτ := 𝒢.filter           (IsShuffle (p - i) (i + 1))
          have h1_mem : (1 : Equiv.Perm (Fin (p - i + (i + 1)))) ∈ Sτ := by
            refine 𝒥.mpr                 ⟨𝒩               _, ⟨fun a b hab => ?_, fun a b hab => ?_⟩⟩
            · simpa only [Equiv.Perm.one_apply, Fin.lt_def, Fin.val_castAdd] using hab
            · simpa only [Equiv.Perm.one_apply, Fin.lt_def, Fin.val_natAdd,
                add_lt_add_iff_left] using hab
          let gterm : Equiv.Perm (Fin (p - i + (i + 1))) → ABWTensor k V μ := fun τ =>
            ((Equiv.Perm.sign τ : ℤ) : k) •
              abwTprod
                (𝒞              
                  (𝒞               rest j₀
                    (exteriorPower.ιMulti k p fun r =>
                      if hr : (r : ℕ) < i then xTop ⟨r, hr⟩
                      else z (Fin.cast hpi (τ (Fin.castAdd (i + 1) ⟨r - i, by have := r.isLt; omega⟩)))))
                  j₁
                  (exteriorPower.ιMulti k q fun w =>
                    if hw : (w : ℕ) < i + 1 then
                      z (Fin.cast hpi (τ (Fin.natAdd (p - i) ⟨w, hw⟩)))
                    else yBot ⟨w - (i + 1), by have := w.isLt; omega⟩))
          have ht1_eq : gterm 1 = B_abw (liftE t) := by
            dsimp [gterm]
            rw [Equiv.Perm.sign_one, Units.val_one, 𝓻           , one_smul]
            have hB_eq : B_abw (liftE t) =
                abwTprod fun j => (b.exteriorPower (μ.colLen j)) (liftE t j) :=
              Basis.piTensorProduct_apply _ _
            rw [hB_eq]
            apply congrArg abwTprod; funext c
            have hcol_eq : ∀ (c' : Fin (μ.rowLen 0)),
                (b.exteriorPower (μ.colLen c')) (liftE t c') =
                  exteriorPower.ιMulti k (μ.colLen c') fun r =>
                    b ((t c').val.orderEmbOfFin (𝒦                        (t c')) r).1 := by
              intro c'
              rw [exteriorPower.basis_apply]
              dsimp [exteriorPower.ιMulti_family]
              apply congrArg (exteriorPower.ιMulti k _); funext r
              rw [𝒽                                        ]
              exact congrArg b (hemb_lift t c' r)
            by_cases hc1 : c = j₁
            · subst hc1
              rw [𝒪                   , hcol_eq j₁]
              dsimp only [j₁, q]
              refine congrArg (exteriorPower.ιMulti k _) (funext fun w => ?_)
              by_cases hw : w.1 < i + 1
              · rw [dif_pos hw]; dsimp [z, zIdx]
                rw [dif_neg (by simp)]
                dsimp only [emb1, j₁]
                apply congrArg b; apply congrArg Subtype.val
                apply congrArg ((t ⟨j + 1, hj⟩).val.orderEmbOfFin _)
                apply Fin.ext; dsimp only
                omega
              · rw [dif_neg hw]; dsimp only [yBot, emb1, j₁]
                apply congrArg b; apply congrArg Subtype.val
                apply congrArg ((t ⟨j + 1, hj⟩).val.orderEmbOfFin _)
                apply Fin.ext
                dsimp only
                omega
            · rw [𝒜                     hc1]
              by_cases hc0 : c = j₀
              · subst hc0
                rw [𝒪                   , hcol_eq j₀]
                dsimp only [j₀, p]
                refine congrArg (exteriorPower.ιMulti k _) (funext fun r => ?_)
                by_cases hr : r.1 < i
                · rw [dif_pos hr]
                · rw [dif_neg hr]; dsimp [z, zIdx]
                  rw [dif_pos (by have := r.isLt; omega)]
                  dsimp only [emb0, j₀]
                  apply congrArg b; apply congrArg Subtype.val
                  apply congrArg ((t ⟨j, 𝒯                 hj⟩).val.orderEmbOfFin _)
                  apply Fin.ext; dsimp only
                  omega
              · rw [𝒜                     hc0]
          have hother : ∀ τ ∈ Sτ.erase 1, gterm τ ∈ Target := by
            intro τ hτ
            have hτne : τ ≠ 1 := (𝓱.mp                hτ).1
            have hτsh : IsShuffle (p - i) (i + 1) τ := (𝒥.mp                 (𝓱.mp                hτ).2).2
            let u₀ : Fin p → ↥E := fun r =>
              if hr : r.1 < i then emb0 ⟨r.1, by dsimp [j₀]; omega⟩
              else zIdx (Fin.cast hpi (τ (Fin.castAdd (i + 1) ⟨r.1 - i, by have := r.isLt; omega⟩)))
            let u₁ : Fin q → ↥E := fun w =>
              if hw : w.1 < i + 1 then zIdx (Fin.cast hpi (τ (Fin.natAdd (p - i) ⟨w.1, hw⟩)))
              else emb1 ⟨i + 1 + (w.1 - (i + 1)), by have := w.isLt; dsimp [j₁]; omega⟩
            by_cases hu0 : 𝒴                  u₀
            · by_cases hu1 : 𝒴                  u₁
              · rcases sortInj u₀ hu0 with ⟨s₀', ρ₀, hu₀_eq⟩
                rcases sortInj u₁ hu1 with ⟨s₁', ρ₁, hu₁_eq⟩
                let t' := 𝒞               (𝒞               t j₀ s₀') j₁ s₁'
                have ht'0 : t' j₀ = s₀' := by
                  dsimp [t']; rw [𝒜                     hj01, 𝒪                   ]
                have ht'1 : t' j₁ = s₁' := by
                  dsimp [t']; rw [𝒪                   ]
                have hcol_lt : ColLex t' t := by
                  refine ⟨j₀, ?_, ?_⟩
                  · intro c hc
                    have hne1 : c ≠ j₁ := fun h => by
                      have := Fin.lt_def.mp hc; rw [h] at this; exact absurd this (by simp [j₀, j₁])
                    have hne0 : c ≠ j₀ := ne_of_lt hc
                    simp [t', 𝒜                     hne1, 𝒜                     hne0]
                  have ht'0_range :
                      𝒾         ((t' j₀).val.orderEmbOfFin (𝒦                        (t' j₀))) =
                        𝒾         (s₀'.val.orderEmbOfFin (𝒦                        s₀')) := by
                    rw [𝒷                         , ht'0, 𝒷                         ]
                  refine col_strict_lt_of_replace (by dsimp [j₀]; exact hip) emb0
                      ((t' j₀).val.orderEmbOfFin (𝒦                        (t' j₀))) ?_ ?_ ?_
                  · intro r hr
                    have hmem : u₀ r ∈ 𝒾         (s₀'.val.orderEmbOfFin (𝒦                        s₀')) := by
                      rw [hu₀_eq]; exact 𝓊                  _
                    have hmem' : u₀ r ∈ 𝒾         ((t' j₀).val.orderEmbOfFin (𝒦                        (t' j₀))) := by
                      rwa [ht'0_range]
                    simpa [u₀, dif_pos hr] using hmem'
                  · intro x hx hxle
                    have hx' : x ∈ 𝒾         (s₀'.val.orderEmbOfFin (𝒦                        s₀')) := by
                      rwa [← ht'0_range]
                    have hmem : x ∈ 𝒾         u₀ := by
                      rcases hx' with ⟨a, rfl⟩
                      rw [hu₀_eq]; exact ⟨ρ₀.symm a, by simp⟩
                    rcases hmem with ⟨r, rfl⟩
                    by_cases hr : r.1 < i
                    · dsimp [u₀]; rw [dif_pos hr]; exact 𝓊                  _
                    · dsimp only [u₀, zIdx]; rw [dif_neg hr]
                      by_cases hlt : (Fin.cast hpi (τ (Fin.castAdd (i + 1) ⟨r.1 - i, by have := r.isLt; omega⟩))).1 < p - i
                      · rw [dif_pos hlt]; exact 𝓊                  _
                      · rw [dif_neg hlt]
                        exfalso
                        dsimp only [u₀, zIdx] at hxle
                        rw [dif_neg hr, dif_neg hlt] at hxle
                        refine absurd (lt_of_le_of_lt (le_trans hxle
                          (emb1.monotone (Fin.mk_le_mk.mpr ?_))) hviolE) (lt_irrefl _)
                        have hlt2 := (τ (Fin.castAdd (i + 1) ⟨r.1 - i, by have := r.isLt; omega⟩)).isLt
                        simp only [Fin.val_cast]; omega
                  · have hex_v : ∃ v : Fin (p - i),
                          ¬ (τ (Fin.castAdd (i + 1) v)).1 < p - i := by
                        by_contra hnone
                        push Not at hnone
                        have hsub : 𝓂            (fun v : Fin (p - i) => τ (Fin.castAdd (i + 1) v)) 𝒢           =
                            𝒢.filter           (fun x : Fin (p - i + (i + 1)) => x.1 < p - i) := by
                          apply 𝓛                             
                          · intro x hx
                            rcases 𝒸.mp                hx with ⟨v, _, rfl⟩
                            exact 𝒥.mpr                 ⟨𝒩               _, hnone v⟩
                          · rw [show (fun v : Fin (p - i) => τ (Fin.castAdd (i + 1) v)) =
                                ⇑τ ∘ Fin.castAdd (i + 1) from rfl,
                              𝒹                              _ (τ.injective.comp (Fin.castAdd_injective _ _)),
                              𝒵               , 𝒳               ]
                            have hfc : (𝒢.filter           (fun x : Fin (p - i + (i + 1)) => x.1 < p - i)).card = p - i := by
                              have hbij : 𝒢.filter           (fun x : Fin (p - i + (i + 1)) => x.1 < p - i) =
                                  𝓂            (Fin.castAdd (i + 1)) 𝒢           := by
                                ext x; simp only [𝒥                , 𝒩              , true_and,
                                  𝒸               ]
                                constructor
                                · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
                                · rintro ⟨v, rfl⟩; exact v.isLt
                              rw [hbij, 𝒹                              _ (Fin.castAdd_injective _ _),
                                𝒵               , 𝒳               ]
                            exact hfc.le
                        let oneShuf : { σ : Equiv.Perm (Fin (p - i + (i + 1))) // IsShuffle (p - i) (i + 1) σ } :=
                          ⟨1, (𝒥.mp                 h1_mem).2⟩
                        have h1 : (⟨τ, hτsh⟩ : { σ // IsShuffle (p - i) (i + 1) σ }) = oneShuf := by
                          apply (shuffleEquivSubset (p - i) (i + 1)).injective
                          ext x
                          change x ∈ 𝓂            (fun v => τ (Fin.castAdd (i + 1) v)) 𝒢           ↔
                            x ∈ 𝓂            (Fin.castAdd (i + 1)) 𝒢          
                          rw [hsub]
                          simp only [𝒥                , 𝒸               ,
                            𝒩              , true_and]
                          constructor
                          · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
                          · rintro ⟨v, rfl⟩; exact v.isLt
                        exact hτne (congrArg Subtype.val h1)
                    rcases hex_v with ⟨v, hv⟩
                    have hrv : i + v.1 < p := by have := v.isLt; omega
                    refine ⟨u₀ ⟨i + v.1, hrv⟩, ?_, ?_, ?_⟩
                    · have hmem : u₀ ⟨i + v.1, hrv⟩ ∈
                          𝒾         (s₀'.val.orderEmbOfFin (𝒦                        s₀')) := by
                        rw [hu₀_eq]; exact 𝓊                  _
                      rwa [ht'0_range]
                    · dsimp only [u₀]; rw [dif_neg (by omega)]
                      have hv' : ¬ ((Fin.cast hpi (τ (Fin.castAdd (i + 1)
                          ⟨i + v.1 - i, by have := hrv; omega⟩))).1 < p - i) := by
                        simp only [Fin.val_cast]
                        have heq_v : (⟨i + v.1 - i, by have := hrv; omega⟩ : Fin (p - i)) = v := by
                          ext; dsimp only; omega
                        rwa [heq_v]
                      dsimp only [zIdx]; rw [dif_neg hv']
                      refine lt_of_le_of_lt (emb1.monotone (Fin.mk_le_mk.mpr ?_)) hviolE
                      simp only [Fin.val_cast]
                      have hlt2 := (τ (Fin.castAdd (i + 1)
                        ⟨i + v.1 - i, by have := hrv; omega⟩)).isLt
                      omega
                    · intro r hr hEq
                      have hEq' : u₀ ⟨i + v.1, hrv⟩ = u₀ r := by
                        simpa only [u₀, dif_pos hr] using hEq
                      have hinj := hu0 hEq'
                      have hval := congrArg Fin.val hinj
                      simp at hval
                      omega
                have hgt_eq : gterm τ =
                    ((Equiv.Perm.sign τ * Equiv.Perm.sign ρ₀ * Equiv.Perm.sign ρ₁ : ℤ) : k) •
                      B_abw (liftE t') := by
                  dsimp only [gterm]
                  have hι0 : (exteriorPower.ιMulti k p fun r =>
                      if hr : r.1 < i then xTop ⟨r.1, hr⟩
                      else z (Fin.cast hpi (τ (Fin.castAdd (i + 1) ⟨r.1 - i, by have := r.isLt; omega⟩)))) =
                      ((Equiv.Perm.sign ρ₀ : ℤ) : k) • (b.exteriorPower p) (liftE t' j₀) := by
                    have hfn : (fun r : Fin p => if hr : r.1 < i then xTop ⟨r.1, hr⟩
                        else z (Fin.cast hpi (τ (Fin.castAdd (i + 1) ⟨r.1 - i, by have := r.isLt; omega⟩)))) =
                        fun r => b (u₀ r).1 := by
                      ext r; by_cases hr : r.1 < i <;> simp [u₀, hr, xTop, z]
                    rw [hfn, hu₀_eq]
                    have hperm : exteriorPower.ιMulti k p (fun r =>
                        b ((s₀'.val.orderEmbOfFin (𝒦                        s₀')) (ρ₀ r)).1) =
                        ((Equiv.Perm.sign ρ₀ : ℤ) : k) • exteriorPower.ιMulti k p fun r =>
                          b ((s₀'.val.orderEmbOfFin (𝒦                        s₀')) r).1 :=
                      ιMulti_comp_perm (fun a =>
                        b ((s₀'.val.orderEmbOfFin (𝒦                        s₀')) a).1) ρ₀
                    change exteriorPower.ιMulti k p (fun r =>
                      b ((s₀'.val.orderEmbOfFin (𝒦                        s₀')) (ρ₀ r)).1) = _
                    rw [hperm]
                    congr 1
                    have ht0_map : liftE t' j₀ =
                        ⟨s₀'.val.map ⟨Subtype.val, Subtype.val_injective⟩,
                          𝓁.mpr                       
                            (by rw [𝒿              ]; exact 𝒦                        s₀')⟩ := by
                      apply Subtype.ext; dsimp [liftE]; rw [ht'0]
                    rw [ht0_map, exteriorPower.basis_apply]
                    dsimp [exteriorPower.ιMulti_family]
                    apply congrArg (exteriorPower.ιMulti k p); funext r
                    rw [𝒽                                        ]
                    exact congrArg b (hemb_lift_any s₀' r).symm
                  have hι1 : (exteriorPower.ιMulti k q fun w =>
                      if hw : w.1 < i + 1 then z (Fin.cast hpi (τ (Fin.natAdd (p - i) ⟨w.1, hw⟩)))
                      else yBot ⟨w.1 - (i + 1), by have := w.isLt; omega⟩) =
                      ((Equiv.Perm.sign ρ₁ : ℤ) : k) • (b.exteriorPower q) (liftE t' j₁) := by
                    have hfn : (fun w : Fin q => if hw : w.1 < i + 1 then
                        z (Fin.cast hpi (τ (Fin.natAdd (p - i) ⟨w.1, hw⟩)))
                        else yBot ⟨w.1 - (i + 1), by have := w.isLt; omega⟩) =
                        fun w => b (u₁ w).1 := by
                      ext w
                      by_cases hw : w.1 < i + 1
                      · dsimp only [u₁, z]; rw [dif_pos hw, dif_pos hw]
                      · dsimp only [u₁, yBot]; rw [dif_neg hw, dif_neg hw]
                    rw [hfn, hu₁_eq]
                    have hperm : exteriorPower.ιMulti k q (fun w =>
                        b ((s₁'.val.orderEmbOfFin (𝒦                        s₁')) (ρ₁ w)).1) =
                        ((Equiv.Perm.sign ρ₁ : ℤ) : k) • exteriorPower.ιMulti k q fun w =>
                          b ((s₁'.val.orderEmbOfFin (𝒦                        s₁')) w).1 :=
                      ιMulti_comp_perm (fun a =>
                        b ((s₁'.val.orderEmbOfFin (𝒦                        s₁')) a).1) ρ₁
                    change exteriorPower.ιMulti k q (fun w =>
                      b ((s₁'.val.orderEmbOfFin (𝒦                        s₁')) (ρ₁ w)).1) = _
                    rw [hperm]
                    congr 1
                    have ht1_map : liftE t' j₁ =
                        ⟨s₁'.val.map ⟨Subtype.val, Subtype.val_injective⟩,
                          𝓁.mpr                       
                            (by rw [𝒿              ]; exact 𝒦                        s₁')⟩ := by
                      apply Subtype.ext; dsimp [liftE]; rw [ht'1]
                    rw [ht1_map, exteriorPower.basis_apply]
                    dsimp [exteriorPower.ιMulti_family]
                    apply congrArg (exteriorPower.ιMulti k q); funext w
                    rw [𝒽                                        ]
                    exact congrArg b (hemb_lift_any s₁' w).symm
                  rw [hι0, hι1, abwTprod_update_smul, smul_smul]
                  have hswap_upd :
                      abwTprod
                        (𝒞              
                          (𝒞               rest j₀ (((Equiv.Perm.sign ρ₀ : ℤ) : k) •
                            (b.exteriorPower p) (liftE t' j₀)))
                          j₁ ((b.exteriorPower q) (liftE t' j₁))) =
                        ((Equiv.Perm.sign ρ₀ : ℤ) : k) • B_abw (liftE t') := by
                    have heq1 :
                        𝒞              
                          (𝒞               rest j₀ (((Equiv.Perm.sign ρ₀ : ℤ) : k) •
                            (b.exteriorPower p) (liftE t' j₀)))
                          j₁ ((b.exteriorPower q) (liftE t' j₁)) =
                        𝒞              
                          (𝒞               (fun c : Fin (μ.rowLen 0) => (b.exteriorPower (μ.colLen c)) (liftE t' c)) j₀
                            (((Equiv.Perm.sign ρ₀ : ℤ) : k) • (b.exteriorPower p) (liftE t' j₀)))
                          j₀ (((Equiv.Perm.sign ρ₀ : ℤ) : k) • (b.exteriorPower p) (liftE t' j₀)) := by
                      funext c
                      by_cases hc1 : c = j₁
                      · subst hc1
                        rw [𝒪                   , 𝒜                     hj01.symm, 𝒜                     hj01.symm]
                      · by_cases hc0 : c = j₀
                        · subst hc0
                          rw [𝒜                     hc1, 𝒪                   , 𝒪                   ]
                        · rw [𝒜                     hc1, 𝒜                     hc0,
                            𝒜                     hc0, 𝒜                     hc0]
                          have hle : liftE t' c = liftE t c := by
                            simp only [liftE, t', 𝒜                     hc1, 𝒜                     hc0]
                          dsimp only [rest]; rw [hle]
                    rw [heq1, 𝓽                   ]
                    have heq2 : (fun c : Fin (μ.rowLen 0) => (b.exteriorPower (μ.colLen c)) (liftE t' c)) =
                        𝒞               (fun c : Fin (μ.rowLen 0) => (b.exteriorPower (μ.colLen c)) (liftE t' c)) j₀
                          ((b.exteriorPower p) (liftE t' j₀)) := (𝓎                       j₀ _).symm
                    rw [abwTprod_update_smul, ← heq2]
                    exact congrArg (((Equiv.Perm.sign ρ₀ : ℤ) : k) • ·)
                      (Basis.piTensorProduct_apply _ _).symm
                  rw [hswap_upd, smul_smul]
                  congr 1
                  simp only [𝓜           ]
                  ring
                rw [hgt_eq]
                exact Target.smul_mem _ (ih t' hcol_lt)
              · obtain ⟨w₁, w₂, hw_eq, hw_ne⟩ := 𝓢.mp                          hu1
                have hzero : (exteriorPower.ιMulti k q fun w =>
                    if hw : w.1 < i + 1 then z (Fin.cast hpi (τ (Fin.natAdd (p - i) ⟨w.1, hw⟩)))
                    else yBot ⟨w.1 - (i + 1), by have := w.isLt; omega⟩) = 0 := by
                  refine AlternatingMap.map_eq_zero_of_eq _ _ (i := w₁) (j := w₂) ?_ hw_ne
                  have he1 : (if hw : w₁.1 < i + 1 then z (Fin.cast hpi (τ (Fin.natAdd (p - i) ⟨w₁.1, hw⟩)))
                      else yBot ⟨w₁.1 - (i + 1), by have := w₁.isLt; omega⟩) = b (u₁ w₁).1 := by
                    by_cases hw : w₁.1 < i + 1
                    · dsimp only [u₁, z]; rw [dif_pos hw, dif_pos hw]
                    · dsimp only [u₁, yBot]; rw [dif_neg hw, dif_neg hw]
                  have he2 : (if hw : w₂.1 < i + 1 then z (Fin.cast hpi (τ (Fin.natAdd (p - i) ⟨w₂.1, hw⟩)))
                      else yBot ⟨w₂.1 - (i + 1), by have := w₂.isLt; omega⟩) = b (u₁ w₂).1 := by
                    by_cases hw : w₂.1 < i + 1
                    · dsimp only [u₁, z]; rw [dif_pos hw, dif_pos hw]
                    · dsimp only [u₁, yBot]; rw [dif_neg hw, dif_neg hw]
                  rw [he1, he2, hw_eq]
                dsimp only [gterm]
                rw [hzero, abwTprod_update_zero, smul_zero]
                exact Target.zero_mem
            · obtain ⟨r₁, r₂, hr_eq, hr_ne⟩ := 𝓢.mp                          hu0
              have hzero : (exteriorPower.ιMulti k p fun r =>
                  if hr : r.1 < i then xTop ⟨r.1, hr⟩
                  else z (Fin.cast hpi (τ (Fin.castAdd (i + 1) ⟨r.1 - i, by have := r.isLt; omega⟩)))) = 0 := by
                refine AlternatingMap.map_eq_zero_of_eq _ _ (i := r₁) (j := r₂) ?_ hr_ne
                have he1 : (if hr : r₁.1 < i then xTop ⟨r₁.1, hr⟩
                    else z (Fin.cast hpi (τ (Fin.castAdd (i + 1) ⟨r₁.1 - i, by have := r₁.isLt; omega⟩)))) =
                    b (u₀ r₁).1 := by
                  by_cases hr : r₁.1 < i
                  · dsimp only [u₀, xTop]; rw [dif_pos hr, dif_pos hr]
                  · dsimp only [u₀, z]; rw [dif_neg hr, dif_neg hr]
                have he2 : (if hr : r₂.1 < i then xTop ⟨r₂.1, hr⟩
                    else z (Fin.cast hpi (τ (Fin.castAdd (i + 1) ⟨r₂.1 - i, by have := r₂.isLt; omega⟩)))) =
                    b (u₀ r₂).1 := by
                  by_cases hr : r₂.1 < i
                  · dsimp only [u₀, xTop]; rw [dif_pos hr, dif_pos hr]
                  · dsimp only [u₀, z]; rw [dif_neg hr, dif_neg hr]
                rw [he1, he2, hr_eq]
              dsimp only [gterm]
              rw [hzero, 𝓾                    hj01, abwTprod_update_zero, smul_zero]
              exact Target.zero_mem
          have hgarnir_eq : garnirElement k V μ j hj i hi xTop z yBot rest =
              B_abw (liftE t) + ∑ τ ∈ Sτ.erase 1, gterm τ := by
            change ∑ τ ∈ Sτ, gterm τ = _
            rw [← 𝓔                    Sτ gterm h1_mem, ht1_eq]
          have hsum_mem : (∑ τ ∈ Sτ.erase 1, gterm τ) ∈ Target :=
            Submodule.sum_mem _ fun τ hτ => hother τ hτ
          have hcomb : B_abw (liftE t) =
              garnirElement k V μ j hj i hi xTop z yBot rest - ∑ τ ∈ Sτ.erase 1, gterm τ :=
            eq_sub_of_add_eq hgarnir_eq.symm
          rw [hcomb]
          exact Target.sub_mem hgarnir hsum_mem
    let t₀ : ∀ j : Fin (μ.rowLen 0), Set.powersetCard ↥E (μ.colLen j) := fun j =>
      ⟨(s₀ j).val.subtype (· ∈ E), 𝓁.mpr                        (by
        rw [𝔔                  ]
        have hsub : (s₀ j).val ⊆ E := 𝓣                            (fun j => (s₀ j).val) (𝒩               j)
        rw [𝔑                         fun x hx => hsub hx]
        exact 𝒦                        (s₀ j))⟩
    have hs₀_eq : liftE t₀ = s₀ := by
      funext j
      apply Subtype.ext
      apply 𝓸         
      intro x
      dsimp only [liftE, t₀]
      rw [𝓓             ]
      constructor
      · rintro ⟨⟨y, hyE⟩, hy, rfl⟩
        exact 𝓯.mp                  hy
      · intro hx
        have hxE : x ∈ E :=
          𝓣                            (fun j => (s₀ j).val) (𝒩               j) hx
        exact ⟨⟨x, hxE⟩, 𝓯.mpr                  hx, rfl⟩
    rw [← hs₀_eq]
    exact hE t₀
  let Target' : Submodule k (⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) :=
    { carrier := Target.carrier
      add_mem' := Target.add_mem'
      zero_mem' := Target.zero_mem'
      smul_mem' := Target.smul_mem' }
  have htop : (⊤ : Submodule k (⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V)) ≤ Target' := by
    rw [← B.span_eq, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact hB s
  intro w
  exact htop (trivial : w ∈ (⊤ : Submodule k (⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V)))

end GarnirAndStraightening

section RowLexIndependence

/-- Map a column-strict basis index tuple `s` to its filling `↥μ.cells → I`. -/
private noncomputable def tabOfIdx (μ : YoungDiagram) {I : Type*} [LinearOrder I]
    (s : ∀ j : Fin (μ.rowLen 0), Set.powersetCard I (μ.colLen j)) (c : ↥μ.cells) : I :=
  let p := (colCellEquiv μ).symm c
  (s p.1).val.orderEmbOfFin (s p.1).prop p.2

private lemma tabOfIdx_col_strict (μ : YoungDiagram) {I : Type*} [LinearOrder I]
    (s : ∀ j : Fin (μ.rowLen 0), Set.powersetCard I (μ.colLen j))
    {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ) (h₂ : (i₂, j) ∈ μ) (hi : i₁ < i₂) :
    tabOfIdx μ s ⟨(i₁, j), h₁⟩ < tabOfIdx μ s ⟨(i₂, j), h₂⟩ := by
  dsimp [tabOfIdx, colCellEquiv]
  exact ((s _).val.orderEmbOfFin (s _).prop).strictMono hi

private lemma tabOfIdx_row_weak (μ : YoungDiagram) {I : Type*} [LinearOrder I]
    (s : ∀ j : Fin (μ.rowLen 0), Set.powersetCard I (μ.colLen j))
    (hs : IsSSYTIdx μ s) {i j₁ j₂ : ℕ} (h₁ : (i, j₁) ∈ μ) (h₂ : (i, j₂) ∈ μ)
    (hj : j₁ ≤ j₂) :
    tabOfIdx μ s ⟨(i, j₁), h₁⟩ ≤ tabOfIdx μ s ⟨(i, j₂), h₂⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simp
  | succ d ih =>
    have hmid : (i, j₁ + d) ∈ μ := μ.up_left_mem le_rfl (by omega) h₂
    have h1 := ih hmid (by omega)
    have hj_row : j₁ + d + 1 < μ.rowLen 0 :=
      μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (𝓚           i) le_rfl h₂)
    have hi_col : i < μ.colLen (j₁ + d + 1) := μ.mem_iff_lt_colLen.mp h₂
    have h2 : tabOfIdx μ s ⟨(i, j₁ + d), hmid⟩ ≤ tabOfIdx μ s ⟨(i, j₁ + d + 1), h₂⟩ :=
      hs (j₁ + d) hj_row i hi_col
    exact h1.trans h2

/-- Row-lexicographic strict order on fillings `↥μ.cells → I`. -/
private def RowLex (μ : YoungDiagram) {I : Type*} [LinearOrder I] (U T : ↥μ.cells → I) : Prop :=
  ∃ (i j : ℕ) (hij : (i, j) ∈ μ),
    (∀ i' < i, ∀ j' (h' : (i', j') ∈ μ), U ⟨(i', j'), h'⟩ = T ⟨(i', j'), h'⟩) ∧
    (∀ j' < j, ∀ (h' : (i, j') ∈ μ), U ⟨(i, j'), h'⟩ = T ⟨(i, j'), h'⟩) ∧
    U ⟨(i, j), hij⟩ < T ⟨(i, j), hij⟩

private lemma rowLex_irrefl (μ : YoungDiagram) {I : Type*} [LinearOrder I] (U : ↥μ.cells → I) :
    ¬ RowLex μ U U := by
  rintro ⟨_, _, _, _, _, h⟩
  exact lt_irrefl _ h

private lemma rowLex_trans (μ : YoungDiagram) {I : Type*} [LinearOrder I]
    {U T W : ↥μ.cells → I} (hUT : RowLex μ U T) (hTW : RowLex μ T W) : RowLex μ U W := by
  rcases hUT with ⟨i₁, j₁, hij₁, hrow₁, hcol₁, hlt₁⟩
  rcases hTW with ⟨i₂, j₂, hij₂, hrow₂, hcol₂, hlt₂⟩
  rcases lt_trichotomy i₁ i₂ with hi12 | rfl | hi21
  · refine ⟨i₁, j₁, hij₁, fun i' hi' j' h' => (hrow₁ i' hi' j' h').trans (hrow₂ i' (hi'.trans hi12) j' h'),
      fun j' hj' h' => (hcol₁ j' hj' h').trans (hrow₂ i₁ hi12 j' h'),
      lt_of_lt_of_eq hlt₁ (hrow₂ i₁ hi12 j₁ hij₁)⟩
  · refine ⟨i₁, min j₁ j₂, ?_, fun i' hi' j' h' => (hrow₁ i' hi' j' h').trans (hrow₂ i' hi' j' h'), ?_⟩
    · rcases le_total j₁ j₂ with h | h
      · simpa [min_eq_left h] using hij₁
      · simpa [min_eq_right h] using hij₂
    · rcases lt_trichotomy j₁ j₂ with hj12 | rfl | hj21
      · simp only [min_eq_left hj12.le]
        exact ⟨fun j' hj' h' => (hcol₁ j' hj' h').trans (hcol₂ j' (hj'.trans hj12) h'),
          lt_of_lt_of_eq hlt₁ (hcol₂ j₁ hj12 hij₁)⟩
      · simp only [min_self]
        exact ⟨fun j' hj' h' => (hcol₁ j' hj' h').trans (hcol₂ j' hj' h'), hlt₁.trans hlt₂⟩
      · simp only [min_eq_right hj21.le]
        exact ⟨fun j' hj' h' => (hcol₁ j' (hj'.trans hj21) h').trans (hcol₂ j' hj' h'),
          lt_of_eq_of_lt (hcol₁ j₂ hj21 hij₂) hlt₂⟩
  · refine ⟨i₂, j₂, hij₂, fun i' hi' j' h' => (hrow₁ i' (hi'.trans hi21) j' h').trans (hrow₂ i' hi' j' h'),
      fun j' hj' h' => (hrow₁ i₂ hi21 j' h').trans (hcol₂ j' hj' h'),
      lt_of_eq_of_lt (hrow₁ i₂ hi21 j₂ hij₂) hlt₂⟩

/-- If `U` and `T` are semistandard and `σ ∈ R(μ)`, `τ ∈ C(μ)` satisfy `∀ c, U (τ (σ c)) = T c`,
then either `RowLex μ U T` or `U = T ∧ τ = 1`. -/
private lemma ssyt_rowLex_triangular (μ : YoungDiagram) {I : Type*} [LinearOrder I]
    {sU sT : ∀ j : Fin (μ.rowLen 0), Set.powersetCard I (μ.colLen j)}
    (hsU : IsSSYTIdx μ sU) (hsT : IsSSYTIdx μ sT)
    (σ τ : Equiv.Perm ↥μ.cells)
    (hσ : ∀ c : ↥μ.cells, (σ c).1.1 = c.1.1) (hτ : ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2)
    (heq : ∀ c : ↥μ.cells, tabOfIdx μ sU (τ (σ c)) = tabOfIdx μ sT c) :
    RowLex μ (tabOfIdx μ sU) (tabOfIdx μ sT) ∨ (tabOfIdx μ sU = tabOfIdx μ sT ∧ τ = 1) := by
  let U := tabOfIdx μ sU
  let T := tabOfIdx μ sT
  have hrow_ind : ∀ m : ℕ,
      RowLex μ U T ∨
        (∀ i' < m, ∀ j' (h' : (i', j') ∈ μ),
          U ⟨(i', j'), h'⟩ = T ⟨(i', j'), h'⟩ ∧ τ ⟨(i', j'), h'⟩ = ⟨(i', j'), h'⟩) := by
    intro m
    induction m with
    | zero => exact Or.inr fun _ hi => absurd hi (Nat.not_lt_zero _)
    | succ i ih =>
      rcases ih with hlex | hprev
      · exact Or.inl hlex
      · let r := μ.rowLen i
        let f : Fin r → I := fun j => U ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩
        let g : Fin r → I := fun j => T ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩
        let h : Fin r → I := fun j => U (τ ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩)
        have hf_mono : Monotone f := fun j₁ j₂ hj =>
          tabOfIdx_row_weak μ sU hsU _ _ hj
        have hg_mono : Monotone g := fun j₁ j₂ hj =>
          tabOfIdx_row_weak μ sT hsT _ _ hj
        have hτ_ge : ∀ j : Fin r, i ≤ (τ ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩).1.1 := by
          intro j
          by_contra hlt
          have hlt' : (τ ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩).1.1 < i := Nat.not_le.mp hlt
          let c' := τ ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩
          have hfix := (hprev c'.1.1 hlt' c'.1.2 c'.2).2
          have hinj := τ.injective hfix
          have hrow := congrArg (fun x : ↥μ.cells => x.1.1) hinj
          simp [c'] at hrow
          omega
        have hf_le_h : ∀ j : Fin r, f j ≤ h j := fun j => by
          let c : ↥μ.cells := ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩
          have hcol : (τ c).1.2 = j.1 := hτ c
          rcases eq_or_lt_of_le (hτ_ge j) with heqi | hlti
          · have hce : τ c = c := Subtype.ext (Prod.ext heqi.symm hcol)
            simp only [f, h, c, hce, le_rfl]
          · have hc' : τ c = ⟨((τ c).1.1, j.1), by rw [← hcol]; exact (τ c).2⟩ :=
              Subtype.ext (Prod.ext rfl hcol)
            dsimp only [f, h]
            rw [hc']
            exact le_of_lt (tabOfIdx_col_strict μ sU c.2 _ hlti)
        let σr : Equiv.Perm (Fin r) :=
          let fn : Fin r → Fin r := fun j =>
            ⟨(σ ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩).1.2,
              μ.mem_iff_lt_rowLen.mp (by
                have hrow : (σ ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩).1.1 = i :=
                  hσ ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩
                have hcell := (σ ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩).2
                rwa [← Prod.mk.eta (p := (σ ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩).1),
                  hrow] at hcell)⟩
          have hinj : 𝒴                  fn := fun j₁ j₂ hj => by
            apply Fin.ext
            have h12 : σ ⟨(i, j₁.1), μ.mem_iff_lt_rowLen.mpr j₁.isLt⟩ =
                σ ⟨(i, j₂.1), μ.mem_iff_lt_rowLen.mpr j₂.isLt⟩ := by
              apply Subtype.ext; apply Prod.ext
              · exact (hσ ⟨(i, j₁.1), μ.mem_iff_lt_rowLen.mpr j₁.isLt⟩).trans
                  (hσ ⟨(i, j₂.1), μ.mem_iff_lt_rowLen.mpr j₂.isLt⟩).symm
              · exact congrArg Fin.val hj
            exact congrArg (fun x : ↥μ.cells => x.1.2) (σ.injective h12)
          Equiv.ofBijective fn ((𝒰                                        fn).mpr ⟨hinj, rfl⟩)
        have h_eq_g : ∀ j : Fin r, h (σr j) = g j := fun j => by
          have hc : (⟨(i, (σr j).1), μ.mem_iff_lt_rowLen.mpr (σr j).isLt⟩ : ↥μ.cells) =
              σ ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩ := by
            apply Subtype.ext; apply Prod.ext
            · exact (hσ ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩).symm
            · rfl
          dsimp only [h, g]
          rw [hc]
          exact heq ⟨(i, j.1), μ.mem_iff_lt_rowLen.mpr j.isLt⟩
        have hf_le_g : ∀ j : Fin r, f j ≤ g j := by
          intro j
          by_contra hgt
          have hlt : g j < f j := lt_of_not_ge hgt
          have hcard1 : j.1 + 1 ≤ (𝒢.filter           fun a : Fin r => g a ≤ g j).card := by
            have hsub2 : 𝓺          j ⊆ 𝒢.filter           fun a : Fin r => g a ≤ g j := fun a ha =>
              𝒥.mpr                 ⟨𝒩               a, hg_mono (𝓵.mp              ha)⟩
            simpa [Fin.card_Iic] using 𝓙                   hsub2
          have hcard2 : (𝒢.filter           fun a : Fin r => h a ≤ g j).card ≤ j.1 := by
            have hsub3 : 𝒢.filter           (fun a : Fin r => h a ≤ g j) ⊆ 𝓹          j := by
              intro a ha
              rw [𝓴             ]
              by_contra haj
              have hjle : j ≤ a := le_of_not_gt haj
              have ha1 := (𝒥.mp                 ha).2
              exact absurd (lt_of_lt_of_le hlt ((hf_mono hjle).trans (hf_le_h a))) (not_lt.mpr ha1)
            simpa [Fin.card_Iio] using 𝓙                   hsub3
          have hperm_card : (𝒢.filter           fun a : Fin r => h (σr a) ≤ g j).card =
              (𝒢.filter           fun a : Fin r => h a ≤ g j).card := by
            rw [← 𝒿               σr.toEmbedding]
            congr 1; ext b; simp
          have hcard_eq : (𝒢.filter           fun a : Fin r => g a ≤ g j).card =
              (𝒢.filter           fun a : Fin r => h a ≤ g j).card := by
            rw [← hperm_card]; congr 1; ext a; simp [h_eq_g]
          omega
        by_cases hfg : ∃ j : Fin r, f j < g j
        · left
          let j₀ := 𝓷           (𝒢.filter           fun j : Fin r => f j < g j)
            (let ⟨j, hj⟩ := hfg; ⟨j, 𝒥.mpr                 ⟨𝒩               j, hj⟩⟩)
          have hj₀_mem := 𝓲               (𝒢.filter           fun j : Fin r => f j < g j)
            (let ⟨j, hj⟩ := hfg; ⟨j, 𝒥.mpr                 ⟨𝒩               j, hj⟩⟩)
          have hj₀_lt : f j₀ < g j₀ := (𝒥.mp                 hj₀_mem).2
          refine ⟨i, j₀.1, μ.mem_iff_lt_rowLen.mpr j₀.isLt,
            fun i' hi' j' h' => (hprev i' hi' j' h').1, ?_, hj₀_lt⟩
          intro j' hj' h'
          have hj'r : j' < r := μ.mem_iff_lt_rowLen.mp h'
          by_contra hne
          have hlt' : f ⟨j', hj'r⟩ < g ⟨j', hj'r⟩ := lt_of_le_of_ne (hf_le_g ⟨j', hj'r⟩) hne
          have hle' := 𝓳              (𝒢.filter           fun j : Fin r => f j < g j)
            (⟨j', hj'r⟩ : Fin r)
            (𝒥.mpr                 ⟨𝒩               (⟨j', hj'r⟩ : Fin r), hlt'⟩)
          exact absurd hj' (not_lt.mpr hle')
        · push Not at hfg
          right
          have hfg_eq : ∀ j : Fin r, f j = g j := fun j => le_antisymm (hf_le_g j) (hfg j)
          have hfh_eq : ∀ j : Fin r, f j = h j := by
            intro j
            by_contra hne
            have hlt : f j < h j := lt_of_le_of_ne (hf_le_h j) hne
            let S₁ := 𝒢.filter           (fun a : Fin r => f a ≤ f j)
            let S₂ := 𝒢.filter           (fun a : Fin r => h a ≤ f j)
            have hsub : S₂ ⊆ S₁ := fun a ha =>
              𝒥.mpr                 ⟨𝒩               a, (hf_le_h a).trans (𝒥.mp                 ha).2⟩
            have hcard_eq : S₁.card = S₂.card := by
              have hS1 : S₁ = 𝒢.filter           (fun a : Fin r => g a ≤ f j) := by
                ext a; simp [S₁, hfg_eq]
              have hS2 : S₂.card = (𝒢.filter           fun a : Fin r => h (σr a) ≤ f j).card := by
                symm
                rw [← 𝒿               σr.toEmbedding]
                congr 1; ext b; simp [S₂]
              rw [hS1, hS2]
              congr 1; ext a; simp [h_eq_g]
            have heq_set : S₂ = S₁ := 𝓛                              hsub hcard_eq.le
            have hj1 : j ∈ S₁ := 𝒥.mpr                 ⟨𝒩               j, le_rfl⟩
            rw [← heq_set] at hj1
            exact absurd (lt_of_lt_of_le hlt (𝒥.mp                 hj1).2) (lt_irrefl _)
          intro i' hi' j' h'
          by_cases hi'' : i' < i
          · exact hprev i' hi'' j' h'
          · have hi_eq : i' = i := by omega
            subst hi_eq
            have hj'r : j' < r := μ.mem_iff_lt_rowLen.mp h'
            refine ⟨hfg_eq ⟨j', hj'r⟩, ?_⟩
            have h1 := hfh_eq ⟨j', hj'r⟩
            have hτge := hτ_ge ⟨j', hj'r⟩
            rcases eq_or_lt_of_le hτge with heqrow | hltrow
            · exact Subtype.ext (Prod.ext heqrow.symm (hτ _))
            · exfalso
              let c : ↥μ.cells := ⟨(i', j'), h'⟩
              have hcol : (τ c).1.2 = j' := hτ c
              have hc' : τ c = ⟨((τ c).1.1, j'), by rw [← hcol]; exact (τ c).2⟩ :=
                Subtype.ext (Prod.ext rfl hcol)
              have hst : U c < U (τ c) := by rw [hc']; exact tabOfIdx_col_strict μ sU c.2 _ hltrow
              dsimp only [f, h] at h1
              rw [h1] at hst
              exact lt_irrefl _ hst
  rcases hrow_ind (μ.colLen 0 + 1) with hlex | hrest
  · exact Or.inl hlex
  · right
    have hlt_all : ∀ c : ↥μ.cells, c.1.1 < μ.colLen 0 + 1 := fun c =>
      (μ.mem_iff_lt_colLen.mp c.2).trans_le (μ.colLen_anti 0 c.1.2 (𝓚           _)) |>.trans (Nat.lt_succ_self _)
    refine ⟨funext fun c => (hrest c.1.1 (hlt_all c) c.1.2 c.2).1, ?_⟩
    ext c
    · exact congrArg (fun x : ↥μ.cells => x.1.1) (hrest c.1.1 (hlt_all c) c.1.2 c.2).2
    · exact congrArg (fun x : ↥μ.cells => x.1.2) (hrest c.1.1 (hlt_all c) c.1.2 c.2).2

/-- Linear independence of the images of semistandard basis elements under `c_μ`. -/
private lemma ssyt_lin_indep {k V I : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [LinearOrder I] (μ : YoungDiagram) (b : Module.Basis I k V) :
    LinearIndependent k (fun s : { s // IsSSYTIdx μ s } =>
      (rowSymmetrizer k V μ).comp (abwEmbed k V μ)
        (abwTprod fun j : Fin (μ.rowLen 0) =>
          (b.exteriorPower (μ.colLen j)) (s.1 j))) := by
  classical
  let BY := Basis.piTensorProduct (R := k) fun (_ : ↥μ.cells) => b
  let S_row := 𝒢.filter           fun σ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (σ c).1.1 = c.1.1
  let S_col := 𝒢.filter           fun τ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2
  have himage : ∀ s : ∀ j : Fin (μ.rowLen 0), Set.powersetCard I (μ.colLen j),
      (rowSymmetrizer k V μ).comp (abwEmbed k V μ)
          (abwTprod fun j : Fin (μ.rowLen 0) =>
            (b.exteriorPower (μ.colLen j)) (s j)) =
        ∑ σ ∈ S_row, ∑ τ ∈ S_col, ((Equiv.Perm.sign τ : ℤ) : k) •
          BY (fun c => tabOfIdx μ s (τ (σ.symm c))) := by
    intro s
    have hcol : (fun j : Fin (μ.rowLen 0) => (b.exteriorPower (μ.colLen j)) (s j)) =
        fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen j) fun r =>
          b ((s j).val.orderEmbOfFin (𝒦                        (s j)) r) := by
      ext j
      rw [exteriorPower.basis_apply]
      dsimp [exteriorPower.ιMulti_family]
      rw [𝒽                                        ]
      rfl
    change rowSymmetrizer k V μ (abwEmbed k V μ (abwTprod fun j : Fin (μ.rowLen 0) =>
      (b.exteriorPower (μ.colLen j)) (s j))) = _
    rw [hcol, abwEmbed_abwTprod, colAntisymmetrizer_tprod]
    dsimp [rowSymmetrizer, permAct]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul_of_tower, LinearEquiv.coe_coe,
      PiTensorProduct.reindex_tprod]
    rw [𝓑              ]
    refine 𝒱                (by ext σ; simp [S_row]) fun σ _ =>
      𝒱                (by ext τ; simp [S_col]) fun τ _ => ?_
    congr 1
    rw [Basis.piTensorProduct_apply]
    rfl
  rw [linearIndependent_iff']
  intro t f hsum
  by_cases hne : ∀ s ∈ t, f s = 0
  · exact hne
  have hsupp_ne : (t.filter fun s => f s ≠ 0).Nonempty := by
    by_contra h
    rw [𝔊                               ] at h
    apply hne
    intro s hs
    by_contra hfs
    have : s ∈ t.filter fun s => f s ≠ 0 := 𝒥.mpr                 ⟨hs, hfs⟩
    rw [h] at this
    exact 𝔍                   s this
  let Tset := t.filter fun s => f s ≠ 0
  have : Nonempty ↥Tset := ⟨⟨hsupp_ne.choose, hsupp_ne.choose_spec⟩⟩
  have : IsTrans (↥Tset) (fun a b => RowLex μ (tabOfIdx μ a.1.1) (tabOfIdx μ b.1.1)) :=
    ⟨fun _ _ _ => rowLex_trans μ⟩
  have : Std.Irrefl (fun a b : ↥Tset => RowLex μ (tabOfIdx μ a.1.1) (tabOfIdx μ b.1.1)) :=
    ⟨fun _ => rowLex_irrefl μ _⟩
  have hwf : WellFounded (fun a b : ↥Tset => RowLex μ (tabOfIdx μ a.1.1) (tabOfIdx μ b.1.1)) :=
    𝓗                                     _
  obtain ⟨s₀, -, hs₀_min⟩ := hwf.has_min Set.univ Set.univ_nonempty
  have hcoeff := congrArg (fun v => BY.repr v (tabOfIdx μ s₀.1.1)) hsum
  rw [map_zero, Finsupp.zero_apply, map_sum, Finsupp.coe_finsetSum, 𝓐               ] at hcoeff
  have hterm : ∀ s ∈ t, s ≠ s₀.1 →
      BY.repr (f s • ((rowSymmetrizer k V μ).comp (abwEmbed k V μ)
        (abwTprod fun j : Fin (μ.rowLen 0) =>
          (b.exteriorPower (μ.colLen j)) (s.1 j))))
        (tabOfIdx μ s₀.1.1) = 0 := by
    intro s hs hne_s
    by_cases hfs : f s = 0
    · simp [hfs]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, himage s.1, map_sum,
        Finsupp.coe_finsetSum, 𝓐               , 𝓉                 , mul_zero]
      intro σ hσ
      rw [map_sum, Finsupp.coe_finsetSum, 𝓐               , 𝓉                 ]
      intro τ hτ
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases heq_tab : (fun c => tabOfIdx μ s.1 (τ (σ.symm c))) = tabOfIdx μ s₀.1.1
      · exfalso
        have hσ' := (𝒥.mp                 hσ).2
        have hσ_inv : ∀ c : ↥μ.cells, (σ.symm c).1.1 = c.1.1 := fun c => by
          have := hσ' (σ.symm c); rw [Equiv.apply_symm_apply] at this; exact this.symm
        have hτ' := (𝒥.mp                 hτ).2
        rcases ssyt_rowLex_triangular μ s.2 s₀.1.2 σ.symm τ hσ_inv hτ' (fun c =>
          congrFun heq_tab c) with hlex | ⟨htab_eq, _⟩
        · exact hs₀_min ⟨s, 𝒥.mpr                 ⟨hs, hfs⟩⟩ (Set.mem_univ _) hlex
        · apply hne_s
          apply Subtype.ext; funext j; apply Subtype.ext; apply 𝓸         ; intro x
          have hemb : (s.1 j).val.orderEmbOfFin (𝒦                        (s.1 j)) =
              (s₀.1.1 j).val.orderEmbOfFin (𝒦                        (s₀.1.1 j)) := by
            ext r
            exact congrFun htab_eq (colCellEquiv μ ⟨j, r⟩)
          have h2 : ((s.1 j).val : Set I) = ((s₀.1.1 j).val : Set I) := by
            rw [← 𝒷                          (s.1 j).val (𝒦                        (s.1 j)),
              ← 𝒷                          (s₀.1.1 j).val (𝒦                        (s₀.1.1 j)), hemb]
          exact 𝓶.mp              (𝔓.mp              h2) x
      · simp [heq_tab]
  have hdiag :
      BY.repr (((rowSymmetrizer k V μ).comp (abwEmbed k V μ)
        (abwTprod fun j : Fin (μ.rowLen 0) =>
          (b.exteriorPower (μ.colLen j)) (s₀.1.1 j))))
        (tabOfIdx μ s₀.1.1) ≠ 0 := by
    rw [himage s₀.1.1, map_sum]
    simp_rw [map_sum, map_smul, Finsupp.coe_finsetSum, 𝓐               ,
      Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    let cnt := (S_row.filter fun σ : Equiv.Perm ↥μ.cells =>
      (fun c => tabOfIdx μ s₀.1.1 (σ.symm c)) = tabOfIdx μ s₀.1.1).card
    have hpos : 0 < cnt := by
      refine 𝔖.mpr               ⟨1, 𝒥.mpr                 ⟨𝒥.mpr                
        ⟨𝒩               _, fun _ => rfl⟩, by ext c; rfl⟩⟩
    have hval : (∑ σ ∈ S_row, ∑ τ ∈ S_col,
        ((Equiv.Perm.sign τ : ℤ) : k) •
          if (fun c => tabOfIdx μ s₀.1.1 (τ (σ.symm c))) = tabOfIdx μ s₀.1.1 then (1 : k) else 0) =
        (cnt : k) := by
      calc _ = ∑ σ ∈ S_row,
            if (fun c => tabOfIdx μ s₀.1.1 (σ.symm c)) = tabOfIdx μ s₀.1.1 then (1 : k) else 0 := by
            refine 𝒱                rfl fun σ hσ => ?_
            by_cases hσeq : (fun c => tabOfIdx μ s₀.1.1 (σ.symm c)) = tabOfIdx μ s₀.1.1
            · rw [if_pos hσeq]
              have h1mem : (1 : Equiv.Perm ↥μ.cells) ∈ S_col :=
                𝒥.mpr                 ⟨𝒩               _, fun _ => rfl⟩
              rw [𝔇                    1]
              · simp [hσeq]
              · intro τ hτ hτ1
                by_cases hτeq : (fun c => tabOfIdx μ s₀.1.1 (τ (σ.symm c))) = tabOfIdx μ s₀.1.1
                · exfalso
                  have hσ_inv : ∀ c : ↥μ.cells, (σ.symm c).1.1 = c.1.1 := fun c => by
                    have := (𝒥.mp                 hσ).2 (σ.symm c)
                    rw [Equiv.apply_symm_apply] at this; exact this.symm
                  rcases ssyt_rowLex_triangular μ s₀.1.2 s₀.1.2 σ.symm τ hσ_inv
                    (𝒥.mp                 hτ).2 (fun c => congrFun hτeq c) with hlex | ⟨_, rfl⟩
                  · exact rowLex_irrefl μ _ hlex
                  · exact hτ1 rfl
                · simp [hτeq]
              · intro hnot; exact absurd h1mem hnot
            · rw [if_neg hσeq]
              refine 𝓉                  fun τ hτ => ?_
              by_cases hτeq : (fun c => tabOfIdx μ s₀.1.1 (τ (σ.symm c))) = tabOfIdx μ s₀.1.1
              · exfalso
                have hσ_inv : ∀ c : ↥μ.cells, (σ.symm c).1.1 = c.1.1 := fun c => by
                  have := (𝒥.mp                 hσ).2 (σ.symm c)
                  rw [Equiv.apply_symm_apply] at this; exact this.symm
                rcases ssyt_rowLex_triangular μ s₀.1.2 s₀.1.2 σ.symm τ hσ_inv
                  (𝒥.mp                 hτ).2 (fun c => congrFun hτeq c) with hlex | ⟨_, rfl⟩
                · exact rowLex_irrefl μ _ hlex
                · exact hσeq hτeq
              · simp [hτeq]
        _ = (cnt : k) := by simp [cnt]
    rw [hval]
    exact_mod_cast hpos.ne'
  have hs0_t : s₀.1 ∈ t := (𝒥.mp                 s₀.2).1
  have hs0_ne : f s₀.1 ≠ 0 := (𝒥.mp                 s₀.2).2
  rw [← 𝓔                    t _ hs0_t, 𝓉                  (fun s hs =>
    hterm s (𝔏                       hs) (𝓩                      hs)), add_zero,
    map_smul, Finsupp.smul_apply, smul_eq_mul] at hcoeff
  rcases mul_eq_zero.mp hcoeff with h1 | h2
  · exact absurd h1 hs0_ne
  · exact absurd h2 hdiag

end RowLexIndependence

section MainTheorem

private noncomputable def abwToYoungMap (k V : Type*) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) :
    ABWSchurModule k V μ →ₗ[k] YoungSchurModule k V μ :=
  (abwRel k V μ).liftQ
    (LinearMap.codRestrict (LinearMap.range (youngSymmetrizer k V μ))
      ((rowSymmetrizer k V μ).comp (abwEmbed k V μ)) fun x => by
        have hmem : abwEmbed k V μ x ∈ LinearMap.range (abwEmbed k V μ) :=
          LinearMap.mem_range_self _ _
        rw [range_abwEmbed] at hmem
        rcases hmem with ⟨y, hy⟩
        refine ⟨y, ?_⟩
        change (rowSymmetrizer k V μ) (colAntisymmetrizer k V μ y) =
          rowSymmetrizer k V μ (abwEmbed k V μ x)
        rw [hy])
    (by
      intro x hx
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      exact (abwRel_le_ker μ) hx)

private noncomputable def abwToYoungEquiv (k V : Type*) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) :
    ABWSchurModule k V μ ≃ₗ[k] YoungSchurModule k V μ :=
  LinearEquiv.ofBijective (abwToYoungMap k V μ)
    ⟨by
      classical
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro q hq
      induction q using Submodule.Quotient.induction_on with | _ w =>
      rw [LinearMap.mem_ker] at hq
      have hΦw : (rowSymmetrizer k V μ).comp (abwEmbed k V μ) w = 0 := congrArg Subtype.val hq
      let b := Module.Basis.ofVectorSpace k V
      let : DecidableRel (WellOrderingRel : Module.Basis.ofVectorSpaceIndex k V →
          Module.Basis.ofVectorSpaceIndex k V → Prop) := Classical.decRel _
      let instLO : LinearOrder (Module.Basis.ofVectorSpaceIndex k V) :=
        linearOrderOfSTO WellOrderingRel
      have hsp := @abw_span_ssyt k V _ _ _ _ instLO μ b w
      rcases Submodule.mem_sup.mp hsp with ⟨u, hu, r, hr, hwr⟩
      have hΦr : (rowSymmetrizer k V μ).comp (abwEmbed k V μ) r = 0 := (abwRel_le_ker μ) hr
      have hΦu : (rowSymmetrizer k V μ).comp (abwEmbed k V μ) u = 0 := by
        calc (rowSymmetrizer k V μ).comp (abwEmbed k V μ) u
            = (rowSymmetrizer k V μ).comp (abwEmbed k V μ) (w - r) := by rw [← hwr]; simp
          _ = 0 - 0 := by rw [map_sub, hΦw, hΦr]
          _ = 0 := sub_zero 0
      rw [Submodule.mem_span_set] at hu
      rcases hu with ⟨c, hc, hcu⟩
      have hchoose : ∀ z : ABWTensor k V μ, z ∈ c.support →
          ∃ s : { s // @IsSSYTIdx μ _ instLO s },
            z = abwTprod fun j : Fin (μ.rowLen 0) =>
              (b.exteriorPower (μ.colLen j)) (s.1 j) := by
        intro z hz
        rcases hc (𝒻.mp              hz) with ⟨s, hs, rfl⟩
        exact ⟨⟨s, hs⟩, rfl⟩
      have hu0 : u = 0 := by
        by_cases hemp : c.support = ∅
        · have hc0 : c = 0 := Finsupp.support_eq_empty.mp hemp
          rw [← hcu, hc0, Finsupp.sum_zero_index]
        · obtain ⟨z₀, hz₀⟩ := 𝔎.mpr                            hemp
          let s_def := Classical.choose (hchoose z₀ hz₀)
          let mapFn : ABWTensor k V μ → { s // @IsSSYTIdx μ _ instLO s } := fun z =>
            if hz : z ∈ c.support then Classical.choose (hchoose z hz) else s_def
          let c' : { s // @IsSSYTIdx μ _ instLO s } →₀ k := c.mapDomain mapFn
          have hinj_on : Set.InjOn mapFn c.support := by
            intro z₁ hz₁ z₂ hz₂ h12
            dsimp [mapFn] at h12
            rw [dif_pos (𝒻.mp              hz₁), dif_pos (𝒻.mp              hz₂)] at h12
            rw [Classical.choose_spec (hchoose z₁ hz₁), Classical.choose_spec (hchoose z₂ hz₂), h12]
          have hc'_sum : (c'.sum fun s a => a • (rowSymmetrizer k V μ).comp (abwEmbed k V μ)
              (abwTprod fun j : Fin (μ.rowLen 0) =>
                (b.exteriorPower (μ.colLen j)) (s.1 j))) = 0 := by
            dsimp [c']
            rw [Finsupp.sum_mapDomain_index (by intro _; exact zero_smul k _)
              (by intro _ a₁ a₂; exact add_smul a₁ a₂ _)]
            rw [← hΦu, ← hcu, Finsupp.sum, Finsupp.sum, map_sum]
            refine 𝒱                rfl fun z hz => ?_
            dsimp [mapFn]
            rw [dif_pos hz, ← Classical.choose_spec (hchoose z hz)]
            simp only [LinearMap.map_smul]
          have hc'_zero : c' = 0 :=
            (linearIndependent_iff.mp (@ssyt_lin_indep k V _ _ _ _ _ instLO μ b)) c' hc'_sum
          have hc_zero : c = 0 := by
            ext z
            by_cases hz : z ∈ c.support
            · have hmap := congrFun (congrArg DFunLike.coe hc'_zero) (mapFn z)
              dsimp [c'] at hmap
              rw [Finsupp.mapDomain_apply' (c.support : Set (ABWTensor k V μ)) c Set.Subset.rfl hinj_on
                (𝒻.mpr              hz)] at hmap
              exact hmap
            · exact Finsupp.notMem_support_iff.mp hz
          rw [← hcu, hc_zero, Finsupp.sum_zero_index]
      rw [hu0, zero_add] at hwr
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, ← hwr]
      exact hr,
    by
      rintro ⟨y, z, rfl⟩
      have hmem : colAntisymmetrizer k V μ z ∈ LinearMap.range (abwEmbed k V μ) := by
        rw [range_abwEmbed]; exact LinearMap.mem_range_self _ _
      rcases hmem with ⟨w, hw⟩
      refine ⟨(abwRel k V μ).mkQ w, ?_⟩
      apply Subtype.ext
      change rowSymmetrizer k V μ (abwEmbed k V μ w) = youngSymmetrizer k V μ z
      rw [hw]; rfl⟩

private theorem solved :
    ∀ {k : Type u} [Field k] [CharZero k] (μ : YoungDiagram),
      ∃ (φ : ∀ (V : Type v) [AddCommGroup V] [Module k V],
        ABWSchurModule k V μ ≃ₗ[k] YoungSchurModule k V μ),
        ∀ {V W : Type v} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
          (f : V →ₗ[k] W) (x : ABWTensor k V μ),
          (φ W ((abwRel k W μ).mkQ (abwMap k μ f x))).1 =
            youngTensorMap k μ f (φ V ((abwRel k V μ).mkQ x)).1 := by
  intro k _ _ μ
  refine ⟨fun V _ _ => abwToYoungEquiv k V μ, ?_⟩
  intro V W _ _ _ _ f x
  change rowSymmetrizer k W μ (abwEmbed k W μ (abwMap k μ f x)) =
    youngTensorMap k μ f (rowSymmetrizer k V μ (abwEmbed k V μ x))
  calc (rowSymmetrizer k W μ ∘ₗ abwEmbed k W μ) (abwMap k μ f x)
      = rowSymmetrizer k W μ ((abwEmbed k W μ ∘ₗ abwMap k μ f) x) := rfl
    _ = rowSymmetrizer k W μ ((youngTensorMap k μ f ∘ₗ abwEmbed k V μ) x) := by
          rw [abwEmbed_naturality]
    _ = (rowSymmetrizer k W μ ∘ₗ youngTensorMap k μ f) (abwEmbed k V μ x) := rfl
    _ = (youngTensorMap k μ f ∘ₗ rowSymmetrizer k V μ) (abwEmbed k V μ x) := by
          rw [rowSymmetrizer_naturality]
    _ = youngTensorMap k μ f (rowSymmetrizer k V μ (abwEmbed k V μ x)) := rfl

end MainTheorem

end OMA.S_mo_486629

theorem OMA.solution : type_of% @OMA.S_mo_486629.main :=
  @OMA.S_mo_486629.solved





