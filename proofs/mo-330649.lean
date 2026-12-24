import OMAStatements.S_mo_330649
import Mathlib

open Polynomial IntermediateField OMA.S_mo_330649
namespace CMProof

section
variable {K L G : Type} [Field K] [Field L] [Algebra K L] [CommGroup G]
  {S : Set L} {act : G → S → S}

lemma agree {T : Set L} (a b : L →+* L)
    (hk : ∀ k : K, a (algebraMap K L k) = b (algebraMap K L k))
    (ht : ∀ x ∈ T, a x = b x) (x : L) (hx : x ∈ adjoin K T) : a x = b x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact ht x hx
  | algebraMap k => exact hk k
  | add x y _ _ h g => rw [map_add, map_add, h, g]
  | inv x _ h => rw [map_inv₀, map_inv₀, h]
  | mul x y _ _ h g => rw [map_mul, map_mul, h, g]

lemma shifts
    (ho : ∀ x, act 1 x = x)
    (hm : ∀ g h x, act (g * h) x = act g (act h x))
    (hu : ∀ x y, ∃! g, act g x = y)
    (hs : ∀ (σ : L ≃ₐ[K] L) (x : S), σ x.val ∈ S)
    (hc : ∀ (σ : L ≃ₐ[K] L) g (x : S), σ (act g x).val =
      (act g ⟨σ x.val, hs σ x⟩).val) (j : S) :
    ∃ f : (L ≃ₐ[K] L) →* G, ∀ σ (x : S), σ x.val = (act (f σ) x).val := by
  choose t ht using fun σ => (hu j ⟨σ j.val, hs σ j⟩).exists
  have he (σ : L ≃ₐ[K] L) (x : S) : σ x.val = (act (t σ) x).val := by
    obtain ⟨g, rfl⟩ := (hu j x).exists
    rw [hc, ← ht, ← hm, mul_comm, hm]
  have hinj : Function.Injective (fun g => act g j) := by
    intro g h e
    exact (hu j (act h j)).unique e rfl
  refine ⟨⟨⟨t, ?_⟩, ?_⟩, he⟩
  · apply hinj
    exact (ht 1).trans (ho j).symm
  · intro a b
    apply hinj
    change act (t (a * b)) j = act (t a * t b) j
    rw [hm, ht]
    apply Subtype.ext
    exact (congrArg a (he b j)).trans (he a (act (t b) j))

lemma descend {A B : Type} [Group A] [Group B] (r : A →* B) (f : A →* G)
    (hr : Function.Surjective r) (h : ∀ a b, r a = r b ↔ f a = f b) :
    ∃ g : B →* G, Function.Injective g := by
  choose s hs using hr
  have he (x : A) : f (s (r x)) = f x := (h _ _).mp (hs _)
  have ho : f (s 1) = 1 := by simpa using he 1
  have hm (x y : B) : f (s (x * y)) = f (s x) * f (s y) := by
    rw [← map_mul, ← h, hs, map_mul, hs, hs]
  refine ⟨⟨⟨fun x => f (s x), ho⟩, hm⟩, ?_⟩
  intro a b e
  exact (hs a).symm.trans (((h _ _).mpr e).trans (hs b))

end

lemma first (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (G : Type) [CommGroup G] (S : Set L) (act : G → S → S)
    (ho : ∀ x, act 1 x = x)
    (hm : ∀ g h x, act (g * h) x = act g (act h x))
    (hu : ∀ x y, ∃! g, act g x = y)
    (hs : ∀ (σ : L ≃ₐ[K] L) (x : S), σ x.val ∈ S)
    (hc : ∀ (σ : L ≃ₐ[K] L) g (x : S), σ (act g x).val =
      (act g ⟨σ x.val, hs σ x⟩).val) (j : S) :
    let M := K⟮j.val⟯
    M = adjoin K S ∧ IsGalois K M ∧
    (∃ f : (M ≃ₐ[K] M) →* G, Function.Injective f) ∧
    (∀ a b : M ≃ₐ[K] M, a * b = b * a) := by
  intro M
  obtain ⟨f, hf⟩ := shifts ho hm hu hs hc j
  have hj : j.val ∈ M := mem_adjoin_simple_self K _
  have he : M = adjoin K S := by
    refine le_antisymm (adjoin.mono K _ _ (Set.singleton_subset_iff.mpr j.property)) ?_
    rw [← IsGalois.fixedField_fixingSubgroup M, adjoin_le_iff]
    intro x hx
    apply (mem_fixedField_iff _ _).mpr
    intro σ hσ
    have e := (mem_fixingSubgroup_iff M σ).mp hσ _ hj
    have h1 : f σ = 1 := (hu j j).unique
      (Subtype.ext ((hf σ j).symm.trans e)) (ho j)
    exact (hf σ ⟨x, hx⟩).trans (by rw [h1, ho])
  have hn : Normal K M := by
    rw [he, normal_iff_forall_map_le']
    intro σ
    rw [adjoin_map]
    apply adjoin.mono
    rintro _ ⟨x, hx, rfl⟩
    exact hs σ ⟨x, hx⟩
  have hg : IsGalois K M := isGalois_iff.mpr ⟨inferInstance, hn⟩
  let r : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective L
  have heq (a b : L ≃ₐ[K] L) : r a = r b ↔ f a = f b := by
    have hv (σ : L ≃ₐ[K] L) (x : M) : (r σ x).val = σ x.val :=
      AlgEquiv.restrictNormalHom_apply M σ x
    constructor
    · intro e
      have h : a j.val = b j.val := by
        rw [← hv a ⟨_, hj⟩, ← hv b ⟨_, hj⟩, e]
      exact (hu j (act (f b) j)).unique
        (Subtype.ext ((hf a j).symm.trans (h.trans (hf b j)))) rfl
    · intro e
      ext x
      rw [hv, hv]
      apply agree a.toRingEquiv.toRingHom b.toRingEquiv.toRingHom
        (fun k : K => (a.commutes k).trans (b.commutes k).symm) _ x.val x.property
      rintro y (rfl : y = j.val)
      exact (hf a j).trans (by rw [e]; exact (hf b j).symm)
  obtain ⟨g, hg'⟩ := descend r f hr heq
  refine ⟨he, hg, ⟨g, hg'⟩, fun a b => hg' ?_⟩
  rw [map_mul, map_mul, mul_comm]

lemma second (F K L : Type) [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    [FiniteDimensional F L] [IsGalois F L] (G : Type) [CommGroup G]
    (S : Set L) (act : G → S → S)
    (ho : ∀ x, act 1 x = x)
    (hm : ∀ g h x, act (g * h) x = act g (act h x))
    (hu : ∀ x y, ∃! g, act g x = y)
    (hs : ∀ (σ : L ≃ₐ[K] L) (x : S), σ x.val ∈ S)
    (hc : ∀ (σ : L ≃ₐ[K] L) g (x : S), σ (act g x).val =
      (act g ⟨σ x.val, hs σ x⟩).val)
    (j : S) (τ : L ≃ₐ[F] L) (ht : ∀ x : S, τ x.val ∈ S)
    (hi : ∀ g (x : S), τ (act g x).val = (act g⁻¹ ⟨τ x.val, ht x⟩).val)
    (_ : τ * τ = 1) (hk : ∀ k : K, τ (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (hj : K⟮j.val⟯ = ⊤)
    (hall : ∀ ρ : L ≃ₐ[F] L, (∃ σ : L ≃ₐ[K] L, ρ = σ.restrictScalars F) ∨
      (∃ σ : L ≃ₐ[K] L, ρ = τ * σ.restrictScalars F)) :
    (∀ a b : L ≃ₐ[F] L, a * b = b * a) ↔ ∀ σ : L ≃ₐ[K] L, σ * σ = 1 := by
  obtain ⟨f, hf⟩ := shifts ho hm hu hs hc j
  let r : (L ≃ₐ[K] L) →* (L ≃ₐ[F] L) := AlgEquiv.restrictScalarsHom F
  have hr : Function.Injective r := AlgEquiv.restrictScalarsHom_injective F
  have he (a b : L ≃ₐ[F] L) (ek : ∀ k : K, a (algebraMap K L k) = b (algebraMap K L k))
      (ej : a j.val = b j.val) : a = b := by
    ext x
    exact agree (T := {j.val}) a.toRingEquiv.toRingHom b.toRingEquiv.toRingHom ek
      (by rintro y (rfl : y = j.val); exact ej) x (by rw [hj]; trivial)
  have hc' (a b : L ≃ₐ[K] L) : Commute (r a) (r b) := by
    change r a * r b = r b * r a
    rw [← map_mul, ← map_mul]
    apply he
    · intro k
      exact ((a * b).commutes k).trans ((b * a).commutes k).symm
    · change (a * b) j.val = (b * a) j.val
      rw [hf, hf, map_mul, map_mul, mul_comm (f a)]
  have conj (σ : L ≃ₐ[K] L) : τ * r σ = r σ⁻¹ * τ := by
    apply he
    · intro k
      change τ (σ (algebraMap K L k)) = σ⁻¹ (τ (algebraMap K L k))
      obtain ⟨y, hy⟩ := hk k
      rw [σ.commutes, ← hy, AlgEquiv.commutes]
    · change τ (σ j.val) = σ⁻¹ (τ j.val)
      rw [hf, hi, hf σ⁻¹ ⟨_, ht j⟩, map_inv]
  constructor
  · intro h σ
    have e : σ = σ⁻¹ := hr (mul_right_cancel ((h (r σ) τ).trans (conj σ)))
    exact (congrArg (fun x => σ * x) e).trans (mul_inv_cancel σ)
  · intro h
    have ht' (σ : L ≃ₐ[K] L) : Commute τ (r σ) := by
      have e : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (h σ)
      exact (conj σ).trans (by rw [e])
    intro a b
    rcases hall a with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> rcases hall b with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact hc' s t
    · exact (ht' s).symm.mul_right (hc' s t)
    · exact (ht' t).mul_left (hc' s t)
    · exact ((Commute.refl τ).mul_right (ht' t)).mul_left
        ((ht' s).symm.mul_right (hc' s t))

lemma reduceMod {p : ℤ[X]} (n : ℕ) [Fact n.Prime] (hm : p.Monic)
    (hd : p.natDegree ∈ Finset.Icc 1 3)
    (hi : ∀ x : ZMod n, ¬(p.map (Int.castRingHom (ZMod n))).IsRoot x) :
    Irreducible (p.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
    (hm.irreducible_of_irreducible_map _ _ (irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hm.natDegree_map]; exact hd) hi))

lemma irr23 : Irreducible hilbertPoly23 := by
  let p : ℤ[X] := X ^ 3 + C 3491750 * X ^ 2 - C 5151296875 * X + C 12771880859375
  have e : hilbertPoly23 = p.map (Int.castRingHom ℚ) := by
    norm_num [map_ofNat, p, hilbertPoly23]
  rw [e]
  apply reduceMod (p := p) 2 (by unfold p; monicity!)
  · rw [show p.natDegree = 3 by unfold p; compute_degree!]
    decide
  · simp only [p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C,
      Polynomial.IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    decide

lemma irr15 : Irreducible hilbertPoly15 := by
  let p : ℤ[X] := X ^ 2 + C 191025 * X - C 121287375
  have e : hilbertPoly15 = p.map (Int.castRingHom ℚ) := by
    norm_num [map_ofNat, p, hilbertPoly15]
  rw [e]
  apply reduceMod (p := p) 2 (by unfold p; monicity!)
  · rw [show p.natDegree = 2 by unfold p; compute_degree!]
    decide
  · simp only [p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C,
      Polynomial.IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    decide

lemma sq15 : Irreducible (X ^ 2 + C (15 : ℚ)) := by
  let p : ℤ[X] := X ^ 2 + C 15
  have e : (X ^ 2 + C (15 : ℚ)) = p.map (Int.castRingHom ℚ) := by
    norm_num [map_ofNat, p]
  rw [e]
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply reduceMod (p := p) 7 (by unfold p; monicity!)
  · rw [show p.natDegree = 2 by unfold p; compute_degree!]
    decide
  · simp only [p, Polynomial.map_add, Polynomial.map_pow, map_X, map_C,
      Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_C]
    decide

lemma sq23 : Irreducible (X ^ 2 + C (23 : ℚ)) := by
  let p : ℤ[X] := X ^ 2 + C 23
  have e : (X ^ 2 + C (23 : ℚ)) = p.map (Int.castRingHom ℚ) := by
    norm_num [map_ofNat, p]
  rw [e]
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply reduceMod (p := p) 5 (by unfold p; monicity!)
  · rw [show p.natDegree = 2 by unfold p; compute_degree!]
    decide
  · simp only [p, Polynomial.map_add, Polynomial.map_pow, map_X, map_C,
      Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_C]
    decide

lemma smallGal (p : ℚ[X]) (h : p.natDegree ≤ 2) : IsMulCommutative p.Gal := by
  let L := p.SplittingField
  have : Fact (p.map (algebraMap ℚ L)).Splits := ⟨SplittingField.splits p⟩
  have hcard : Nat.card (p.rootSet L) ≤ 2 :=
    (p.ncard_rootSet_le L).trans h
  have hc := Equiv.Perm.isMulCommutative_iff_card_le_two.mpr hcard
  rw [isMulCommutative_iff] at hc ⊢
  intro a b
  apply Gal.galActionHom_injective p L
  rw [map_mul, map_mul, hc]

lemma comm15 : IsMulCommutative cmPoly15.Gal := by
  let p := X ^ 2 + C (15 : ℚ)
  have : IsMulCommutative p.Gal := smallGal p (by unfold p; compute_degree!)
  have : IsMulCommutative hilbertPoly15.Gal :=
    smallGal _ (by unfold hilbertPoly15; compute_degree!)
  change IsMulCommutative (p * hilbertPoly15).Gal
  rw [isMulCommutative_iff]
  intro a b
  apply Gal.restrictProd_injective p hilbertPoly15
  rw [map_mul, map_mul]
  exact Prod.ext (isMulCommutative_iff.mp (by infer_instance : IsMulCommutative p.Gal) _ _)
    (isMulCommutative_iff.mp (by infer_instance : IsMulCommutative hilbertPoly15.Gal) _ _)

lemma delta : ∃ d : hilbertPoly23.SplittingField,
    d ^ 2 = algebraMap ℚ _ (-23) := by
  let P : Cubic ℚ := ⟨1, 3491750, -5151296875, 12771880859375⟩
  let L := hilbertPoly23.SplittingField
  let f := algebraMap ℚ L
  have he : P.toPoly = hilbertPoly23 := by
    simp [P, Cubic.toPoly, hilbertPoly23, sub_eq_add_neg]
  have ha : P.a ≠ 0 := one_ne_zero
  have hs : (P.toPoly.map f).Splits := by rw [he]; exact SplittingField.splits _
  obtain ⟨x, y, z, hr⟩ := (Cubic.splits_iff_roots_eq_three ha).mp hs
  have hd := Cubic.discr_eq_prod_three_roots ha hr
  have hn : P.discr = -23 * (8980616927734375 : ℚ) ^ 2 := by
    norm_num [P, Cubic.discr]
  refine ⟨(f P.a * f P.a * (x - y) * (x - z) * (y - z)) / f 8980616927734375, ?_⟩
  have hnz : f 8980616927734375 ≠ 0 := by
    rw [map_ne_zero_iff f f.injective]
    norm_num
  rw [div_pow, ← hd, hn, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hnz)]

open Module

lemma cubicGroup (p : ℚ[X]) (hi : Irreducible p) (hd : p.natDegree = 3)
    (he : 2 ∣ finrank ℚ p.SplittingField) :
    finrank ℚ p.SplittingField = 6 ∧ ∃ a b : p.Gal, a * b ≠ b * a := by
  let L := p.SplittingField
  let R := p.rootSet L
  have hs := SplittingField.splits p
  have : Fact (p.map (algebraMap ℚ L)).Splits := ⟨hs⟩
  have hr : Nat.card R = 3 := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree hi.separable hs).trans hd
  have hp : Nat.card (Equiv.Perm R) = 6 := by rw [Nat.card_perm, hr]; decide
  let f := Gal.galActionHom p L
  have hf : Function.Injective f := Gal.galActionHom_injective p L
  have hle : Nat.card p.Gal ≤ Nat.card (Equiv.Perm R) := Nat.card_le_card_of_injective f hf
  have ht := Gal.prime_degree_dvd_card hi (by rw [hd]; decide)
  rw [hd] at ht
  have hcard := Gal.card_of_separable hi.separable
  have hpos := Module.finrank_pos (R := ℚ) (M := p.SplittingField)
  have hc : Nat.card p.Gal = 6 := by omega
  refine ⟨hcard.symm.trans hc, ?_⟩
  have hsur := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf, hc.trans hp.symm⟩).surjective
  by_contra! h
  have hcomm : IsMulCommutative (Equiv.Perm R) := by
    rw [isMulCommutative_iff]
    intro a b
    obtain ⟨s, rfl⟩ := hsur a
    obtain ⟨t, rfl⟩ := hsur b
    rw [← map_mul, ← map_mul, h]
  have := Equiv.Perm.isMulCommutative_iff_card_le_two.mp hcomm
  omega

lemma galois (p : ℚ[X]) : IsGalois ℚ p.SplittingField :=
  isGalois_iff.mpr ⟨inferInstance, Normal.of_isSplittingField (hFEp := IsSplittingField.splittingField p) p⟩

lemma group23 (d : hilbertPoly23.SplittingField) (hd : d ^ 2 = algebraMap ℚ _ (-23)) :
    (∃ a b : hilbertPoly23.Gal, a * b ≠ b * a) ∧
    Nat.card (hilbertPoly23.SplittingField ≃ₐ[ℚ⟮d⟯] hilbertPoly23.SplittingField) = 3 := by
  let L := hilbertPoly23.SplittingField
  let K := ℚ⟮d⟯
  have : IsGalois ℚ L := galois _
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have hroot : aeval d (X ^ 2 + C (23 : ℚ)) = 0 := by
    rw [map_add, map_pow, aeval_X, aeval_C, hd, map_neg, neg_add_cancel]
  have hm : (X ^ 2 + C (23 : ℚ)).Monic := by monicity!
  have htwo : finrank ℚ K = 2 := by
    rw [IntermediateField.adjoin.finrank (IsGalois.integral ℚ d),
      ← minpoly.eq_of_irreducible_of_monic sq23 hroot hm]
    compute_degree!
  have ht := Module.finrank_mul_finrank ℚ K L
  rw [htwo] at ht
  obtain ⟨hc, hn⟩ := cubicGroup _ irr23 (by unfold hilbertPoly23; compute_degree!)
    ⟨_, ht.symm⟩
  refine ⟨hn, ?_⟩
  change Nat.card (L ≃ₐ[K] L) = 3
  rw [IsGalois.card_aut_eq_finrank]
  change finrank ℚ L = 6 at hc
  omega

end CMProof

open CMProof

theorem OMA.solution : type_of% @OMA.S_mo_330649.main := by
  refine ⟨first, second, ⟨irr23, galois _, ?_⟩,
    sq15, irr15, galois _, isMulCommutative_iff.mp comm15⟩
  obtain ⟨d, hd⟩ := delta
  obtain ⟨hn, hc⟩ := group23 d hd
  refine ⟨hn, d, hd, ?_⟩
  let H := hilbertPoly23.SplittingField ≃ₐ[ℚ⟮d⟯] hilbertPoly23.SplittingField
  change Nat.card H = 3 at hc
  have hcyc : IsCyclic H := isCyclic_of_prime_card hc
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by rw [hc]; decide)
  exact ⟨isMulCommutative_iff.mp hcyc.isMulCommutative, exists_ne (1 : H)⟩
