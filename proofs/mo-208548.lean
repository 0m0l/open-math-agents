import OMAStatements.S_mo_208548

open Polynomial IntermediateField
open scoped Padic

-- The quartic example is due to Keith Conrad.
local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev Base := ℚ_[5]
private abbrev Closure := PadicAlgCl 5

private theorem norm_five : ‖(5 : Base)‖ = (5 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 5))

private theorem norm_two : ‖(2 : Base)‖ = 1 := by
  simpa using (Padic.norm_natCast_eq_one_iff (p := 5) (n := 2)).2 (by decide)

private theorem base_norm_square_ne_five (x : Base) : ‖x‖ ^ 2 ≠ ‖(5 : Base)‖ := by
  by_cases hx : x = 0
  · simp [hx, norm_five]
  rw [Padic.norm_eq_zpow_neg_valuation hx, norm_five, ← zpow_neg_one,
    ← zpow_natCast, ← zpow_mul]
  intro h
  have hh := (zpow_right_injective₀ (a := (5 : ℝ)) (by norm_num) (by norm_num)) h
  omega

private theorem norm_square_sub_two (x : Base) (hx : ‖x‖ ≤ 1) : ‖x ^ 2 - 2‖ = 1 := by
  let u : ℤ_[5] := ⟨x, hx⟩
  let v : ℤ_[5] := u ^ 2 - 2
  change ‖(v : Base)‖ = 1
  rw [← PadicInt.norm_def]
  apply le_antisymm (PadicInt.norm_le_one v)
  apply le_of_not_gt
  intro h
  obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd v).1 h
  have he : PadicInt.toZMod v = 0 := by
    rw [hw, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have hn : ∀ a : ZMod 5, a ^ 2 - 2 ≠ 0 := by decide
  apply hn (PadicInt.toZMod u)
  change PadicInt.toZMod u ^ 2 - ((2 : ℕ) : ZMod 5) = 0
  simpa only [v, map_sub, map_pow, show (2 : ℤ_[5]) = (2 : ℕ) by rfl, map_natCast] using he

private theorem no_square_two (x : Base) : x ^ 2 ≠ 2 := by
  intro h
  have hn : ‖x‖ ^ 2 = 1 := by simpa [norm_pow, norm_two] using congrArg norm h
  have hx : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  simpa [h] using norm_square_sub_two x hx

private theorem primitive_four : ∃ i : Base, IsPrimitiveRoot i 4 := by
  let P : ℤ_[5][X] := X ^ 2 + 1
  have h : ‖P.aeval (2 : ℤ_[5])‖ < ‖P.derivative.aeval (2 : ℤ_[5])‖ ^ 2 := by
    have hP : P.aeval (2 : ℤ_[5]) = 5 := by norm_num [P]
    have hP' : P.derivative.aeval (2 : ℤ_[5]) = 4 := by norm_num [P, derivative_pow]
    have h4 : ‖(4 : ℤ_[5])‖ = 1 := by
      change ‖((4 : ℕ) : ℤ_[5])‖ = 1
      rw [PadicInt.norm_def, PadicInt.coe_natCast]
      exact (Padic.norm_natCast_eq_one_iff (p := 5) (n := 4)).2 (by decide)
    rw [hP, hP', h4]
    change ‖((5 : ℕ) : ℤ_[5])‖ < (1 : ℝ) ^ 2
    rw [PadicInt.norm_def, PadicInt.coe_natCast, Padic.norm_p]
    norm_num
  obtain ⟨u, hu, -⟩ := hensels_lemma h
  have hu' : u ^ 2 = -1 := by
    have : u ^ 2 + 1 = 0 := by simpa [P] using hu
    linear_combination this
  let i : Base := u
  have hi : i ^ 2 = -1 := by
    have hcoe := congrArg (fun z : ℤ_[5] => (z : Base)) hu'
    simpa only [PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one, i] using hcoe
  have hi4 : i ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hi]
    norm_num
  refine ⟨i, ?_⟩
  have hd := orderOf_dvd_of_pow_eq_one hi4
  have hnot : ¬ orderOf i ∣ 2 := by
    intro hdiv
    have hh := orderOf_dvd_iff_pow_eq_one.1 hdiv
    rw [hi] at hh
    norm_num at hh
  have horder : orderOf i = 4 := by
    have hs : ∀ n : ℕ, n ∣ 4 → n = 1 ∨ n = 2 ∨ n = 4 := by
      intro n hn
      have hb := Nat.le_of_dvd (by decide : 0 < 4) hn
      interval_cases n <;> first | decide | norm_num at hn
    rcases hs _ hd with hh | hh | hh
    · exact False.elim (hnot (hh ▸ (by decide : 1 ∣ 2)))
    · exact False.elim (hnot (hh ▸ (by decide : 2 ∣ 2)))
    · exact hh
  rw [← horder]
  exact IsPrimitiveRoot.orderOf i

-- Reduction modulo five prevents cancellation when both summands have the same norm.
private theorem padic_norm_linear {s : Closure} (hs : s ^ 2 = algebraMap Base Closure 2) (a b : Base) :
    ‖algebraMap Base Closure a + algebraMap Base Closure b * s‖ = max ‖a‖ ‖b‖ := by
  have norm_map : ∀ x : Base, ‖algebraMap Base Closure x‖ = ‖x‖ := PadicAlgCl.norm_extends 5
  have hs1 : ‖s‖ = 1 := by
    have h := congrArg norm hs
    rw [norm_pow, norm_map, norm_two] at h
    nlinarith [norm_nonneg s]
  by_cases hb : b = 0
  · simp [hb, norm_map, norm_nonneg]
  by_cases hne : ‖a‖ = ‖b‖
  · let t := a / b
    have ht : ‖t‖ = 1 := by
      rw [norm_div, hne, div_self (norm_ne_zero_iff.mpr hb)]
    have hplus : ‖algebraMap Base Closure t + s‖ ≤ 1 := by
      simpa [norm_map, ht, hs1] using
        (PadicAlgCl.isNonarchimedean 5) (algebraMap Base Closure t) s
    have hminus : ‖algebraMap Base Closure t - s‖ ≤ 1 := by
      simpa [norm_map, ht, hs1, sub_eq_add_neg] using
        (PadicAlgCl.isNonarchimedean 5) (algebraMap Base Closure t) (-s)
    have hproduct : (algebraMap Base Closure t + s) * (algebraMap Base Closure t - s) =
        algebraMap Base Closure (t ^ 2 - 2) := by
      rw [map_sub, map_pow, ← hs]
      ring
    have h := congrArg norm hproduct
    rw [norm_mul, norm_map, norm_square_sub_two t ht.le] at h
    have hplus_eq : ‖algebraMap Base Closure t + s‖ = 1 := by
      refine le_antisymm hplus ?_
      calc
        1 = ‖algebraMap Base Closure t + s‖ * ‖algebraMap Base Closure t - s‖ := h.symm
        _ ≤ ‖algebraMap Base Closure t + s‖ * 1 := mul_le_mul_of_nonneg_left hminus (norm_nonneg _)
        _ = _ := mul_one _
    have hfactor : algebraMap Base Closure a + algebraMap Base Closure b * s =
        algebraMap Base Closure b * (algebraMap Base Closure t + s) := by
      rw [mul_add, ← map_mul, show b * t = a by dsimp [t]; field_simp]
    rw [hfactor, norm_mul, norm_map, hplus_eq, mul_one, hne, max_self]
  · have h₀ : ‖algebraMap Base Closure a‖ ≠ ‖algebraMap Base Closure b * s‖ := by
      simpa [norm_mul, norm_map, hs1] using hne
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h₀
    simpa [norm_mul, norm_map, hs1] using h

private theorem quadratic_linear {B : Type*} [Field B] [Algebra Base B] {s : B}
    (hs : s ^ 2 = algebraMap Base B 2) {x : B} (hx : x ∈ Base⟮s⟯) :
    ∃ a b : Base, x = algebraMap Base B a + algebraMap Base B b * s := by
  let P : Base[X] := X ^ 2 - C 2
  have hP : P.Monic := monic_X_pow_sub_C 2 (by decide)
  have hPd : P.natDegree = 2 := natDegree_X_pow_sub_C
  have hP1 : P ≠ 1 := by
    intro h
    simp [h] at hPd
  have hPs : aeval s P = 0 := by simp [P, hs]
  have hi : IsIntegral Base s := ⟨P, hP, hPs⟩
  have hx' : x ∈ (Base⟮s⟯).toSubalgebra := hx
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨q, rfl⟩ := hx'
  let r := q %ₘ P
  have hrd : r.natDegree ≤ 1 := by
    have h := natDegree_modByMonic_lt q hP hP1
    rw [hPd] at h
    exact Nat.le_of_lt_succ h
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  have he : aeval s r = aeval s q := aeval_modByMonic_eq_self_of_root hPs
  change aeval s q = _
  rw [← he, eq_X_add_C_of_natDegree_le_one hrd]
  simp [add_comm]

private theorem norm_in_quadratic_subfield {B : Type*} [Field B] [Algebra Base B]
    (f : B →ₐ[Base] Closure) {s x : B} (hs : s ^ 2 = algebraMap Base B 2) (hx : x ∈ Base⟮s⟯) :
    ∃ a : Base, ‖f x‖ = ‖a‖ := by
  obtain ⟨a, b, rfl⟩ := quadratic_linear hs hx
  have hs' : (f s) ^ 2 = algebraMap Base Closure 2 := by
    simpa only [map_pow, AlgHom.commutes] using congrArg f hs
  simp only [map_add, map_mul, AlgHom.commutes, padic_norm_linear hs']
  rcases le_total ‖a‖ ‖b‖ with h | h
  · exact ⟨b, max_eq_right h⟩
  · exact ⟨a, max_eq_left h⟩

private theorem rank_adjoin_quadratic {D B : Type*} [Field D] [Field B] [Algebra D B]
    {b : D} {t : B} (ht : t ^ 2 = algebraMap D B b) (hn : ∀ z : D, z ^ 2 ≠ b) :
    Module.finrank D D⟮t⟯ = 2 := by
  let P : D[X] := X ^ 2 - C b
  have hP : P.Monic := monic_X_pow_sub_C b (by decide)
  have hPt : aeval t P = 0 := by simp [P, ht]
  have hi : IsIntegral D t := ⟨P, hP, hPt⟩
  have hirr : Irreducible P := X_pow_sub_C_irreducible_of_prime Nat.prime_two hn
  rw [adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic hirr hPt hP]
  exact natDegree_X_pow_sub_C

private theorem rank_quartic {B : Type*} [Field B] [Algebra Base B] (f : B →ₐ[Base] Closure)
    {a : B} (ha : a ^ 4 = algebraMap Base B 50) (hgen : Base⟮a⟯ = ⊤) :
    let s := a ^ 2 / algebraMap Base B 5
    s ^ 2 = algebraMap Base B 2 ∧ Module.finrank Base Base⟮s⟯ = 2 ∧
      Module.finrank Base⟮s⟯ B = 2 := by
  dsimp only
  let s := a ^ 2 / algebraMap Base B 5
  change s ^ 2 = algebraMap Base B 2 ∧ Module.finrank Base Base⟮s⟯ = 2 ∧ Module.finrank Base⟮s⟯ B = 2
  have hs : s ^ 2 = algebraMap Base B 2 := by
    dsimp [s]
    rw [div_pow, ← pow_mul, show (2 * 2 : ℕ) = 4 by decide, ha, ← map_pow, ← map_div₀]
    congr 1
    norm_num
  refine ⟨hs, rank_adjoin_quadratic hs no_square_two, ?_⟩
  let C := Base⟮s⟯
  let t : C := AdjoinSimple.gen Base s
  have ht : a ^ 2 = algebraMap C B (algebraMap Base C 5 * t) := by
    rw [map_mul, ← IsScalarTower.algebraMap_apply, AdjoinSimple.algebraMap_gen, mul_comm]
    change a ^ 2 = (a ^ 2 / algebraMap Base B 5) * algebraMap Base B 5
    rw [div_mul_cancel₀]
    exact (map_ne_zero_iff (algebraMap Base B) (algebraMap Base B).injective).2 (by norm_num)
  have hns : ∀ x : C, x ^ 2 ≠ algebraMap Base C 5 * t := by
    intro x hx
    have hf := congrArg (f.comp C.val) hx
    have ht' : (f s) ^ 2 = algebraMap Base Closure 2 := by
      simpa only [map_pow, AlgHom.commutes] using congrArg f hs
    have hnormt : ‖f s‖ = 1 := by
      have he := congrArg norm ht'
      rw [norm_pow, PadicAlgCl.norm_extends, norm_two] at he
      nlinarith [norm_nonneg (f s)]
    have hn : ‖f x.val‖ ^ 2 = ‖(5 : Base)‖ := by
      have he : (f x.val) ^ 2 = algebraMap Base Closure 5 * f s := by
        calc
          (f x.val) ^ 2 = (f.comp C.val) (x ^ 2) := (map_pow (f.comp C.val) x 2).symm
          _ = (f.comp C.val) (algebraMap Base C 5 * t) := hf
          _ = _ := by rw [map_mul, AlgHom.commutes]; rfl
      have hne := congrArg norm he
      simpa only [norm_pow, norm_mul, PadicAlgCl.norm_extends, hnormt, mul_one] using hne
    obtain ⟨y, hy⟩ := norm_in_quadratic_subfield f hs x.property
    exact base_norm_square_ne_five y (by rwa [← hy])
  have htop : C⟮a⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top Base hgen
  have he := rank_adjoin_quadratic ht hns
  rwa [htop, finrank_top'] at he

private theorem spectral_norm_map {B : Type*} [Field B] [Algebra Base B] (f : B →ₐ[Base] Closure)
    (x : B) : spectralNorm Base B x = ‖f x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq]
  unfold spectralNorm
  rw [minpoly.algHom_eq f f.injective]

private theorem norm_eq_norm_pow {B : Type*} [Field B] [Algebra Base B]
    [FiniteDimensional Base B] [IsGalois Base B] (f : B →ₐ[Base] Closure) (x : B) :
    ‖Algebra.norm Base x‖ = ‖f x‖ ^ Module.finrank Base B := by
  classical
  have hnorm (σ : Gal(B/Base)) : ‖f (σ x)‖ = ‖f x‖ := by
    rw [← spectral_norm_map f, ← spectral_norm_map f]
    unfold spectralNorm
    rw [minpoly.algEquiv_eq σ]
  have h := congrArg (fun z : B => ‖f z‖) (Algebra.norm_eq_prod_automorphisms Base x)
  simpa only [AlgHom.commutes, PadicAlgCl.norm_extends, map_prod, norm_prod,
    hnorm, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank] using h

private theorem splits_quartic {B : Type*} [Field B] [Algebra Base B] {a : B}
    (ha : a ^ 4 = algebraMap Base B 50) (hgen : Base⟮a⟯ = ⊤) (i : Base)
    (hi : IsPrimitiveRoot i 4) : IsSplittingField Base B (X ^ 4 - C 50) := by
  constructor
  · rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot (hi.map_of_injective (algebraMap Base B).injective) ha
  · have hp : (X ^ 4 - C 50 : Base[X]) ≠ 0 := X_pow_sub_C_ne_zero (by decide) _
    have hr : a ∈ (X ^ 4 - C 50 : Base[X]).rootSet B := by
      rw [mem_rootSet_of_ne hp]
      simp [ha]
    have hi : IsIntegral Base a :=
      ⟨X ^ 4 - C 50, monic_X_pow_sub_C 50 (by decide), by simp [ha]⟩
    rw [eq_top_iff, ← (adjoin_simple_eq_top_iff_of_isAlgebraic hi.isAlgebraic).mp hgen]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hr)

private theorem irreducible_quartic {B : Type*} [Field B] [Algebra Base B] {a : B}
    (ha : a ^ 4 = algebraMap Base B 50) (hgen : Base⟮a⟯ = ⊤)
    (hd : Module.finrank Base B = 4) : Irreducible (X ^ 4 - C (50 : Base)) := by
  let P : Base[X] := X ^ 4 - C 50
  have hm : P.Monic := monic_X_pow_sub_C 50 (by decide)
  have ev : aeval a P = 0 := by simp [P, ha]
  have hi : IsIntegral Base a := ⟨P, hm, ev⟩
  have hmd := adjoin.finrank hi
  rw [hgen, finrank_top', hd] at hmd
  have heq : P = minpoly Base a := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm (minpoly.dvd Base a ev)
    rw [← hmd]
    exact le_of_eq natDegree_X_pow_sub_C
  rw [show X ^ 4 - C (50 : Base) = P from rfl, heq]
  exact minpoly.irreducible hi

private theorem quadratic_fields_cyclic_quartic {B : Type*} [Field B] [Algebra Base B]
    [FiniteDimensional Base B] [IsGalois Base B] [IsCyclic Gal(B/Base)]
    (hd : Module.finrank Base B = 4) (D₀ : IntermediateField Base B)
    (hd₀ : Module.finrank D₀ B = 2) (D : IntermediateField Base B) :
    D = ⊥ ∨ D = D₀ ∨ D = ⊤ := by
  have hdiv := Module.finrank_dvd_finrank_left Base D B
  rw [hd] at hdiv
  have hl : Module.finrank D B ≤ 4 := Nat.le_of_dvd (by decide) hdiv
  have hcases : Module.finrank D B = 1 ∨ Module.finrank D B = 2 ∨ Module.finrank D B = 4 := by
    interval_cases h : Module.finrank D B <;> first | decide | simp_all
  rcases hcases with h | h | h
  · exact Or.inr (Or.inr (finrank_eq_one_iff_eq_top.mp h))
  · right
    left
    let : CommGroup Gal(B/Base) := IsCyclic.commGroup
    let H := (powMonoidHom 2 : Gal(B/Base) →* Gal(B/Base)).ker
    have hH : Nat.card H = 2 := by
      dsimp [H]
      rw [IsCyclic.card_powMonoidHom_ker, IsGalois.card_aut_eq_finrank, hd]
      decide
    have fixing_eq (M : IntermediateField Base B) (hM : Module.finrank M B = 2) :
        M.fixingSubgroup = H := by
      have hc := IsGalois.card_fixingSubgroup_eq_finrank M
      rw [hM] at hc
      apply Subgroup.eq_of_le_of_card_ge _ (by rw [hH, hc])
      intro x hx
      change x ^ 2 = 1
      exact orderOf_dvd_iff_pow_eq_one.mp (hc ▸ M.fixingSubgroup.orderOf_dvd_natCard hx)
    have he : D.fixingSubgroup = D₀.fixingSubgroup := (fixing_eq D h).trans (fixing_eq D₀ hd₀).symm
    simpa only [IsGalois.fixedField_fixingSubgroup] using congrArg fixedField he
  · left
    have hm := Module.finrank_mul_finrank Base D B
    rw [hd, h] at hm
    exact finrank_eq_one_iff.mp (by omega)

private theorem uniformizer_five : OMA.S_mo_208548.IsUniformizer 5 (5 : Base) := by
  have hspec (x : Base) : spectralNorm Base Base x = ‖x‖ := by
    simpa using (spectralNorm_extends (K := Base) (L := Base) x)
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [hspec, norm_five]
    norm_num
  · intro x hx
    rw [hspec] at hx
    rw [hspec x, hspec 5, norm_five]
    have h := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x (0 : ℤ)).mp (by simpa using hx)
    simpa using h

open OMA.S_mo_208548 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208548.main) := by
  intro conjecture
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap Base Closure 50) (n := 4) (by decide)
  let B := Base⟮α⟯
  let a : B := AdjoinSimple.gen Base α
  have ha : a ^ 4 = algebraMap Base B 50 := by
    apply B.val.injective
    change B.val (a ^ 4) = B.val (algebraMap Base B 50)
    rw [map_pow, AlgHom.commutes]
    exact hα
  have hgen : Base⟮a⟯ = ⊤ := by
    apply lift_injective B
    rw [lift_adjoin_simple, lift_top]
    rfl
  let s : B := a ^ 2 / algebraMap Base B 5
  let D := Base⟮s⟯
  obtain ⟨hs, hd₁, hd₂⟩ := rank_quartic B.val ha hgen
  change s ^ 2 = algebraMap Base B 2 at hs
  change Module.finrank Base D = 2 at hd₁
  change Module.finrank D B = 2 at hd₂
  have hd : Module.finrank Base B = 4 := by
    rw [← Module.finrank_mul_finrank Base D B, hd₁, hd₂]
  obtain ⟨i, hi⟩ := primitive_four
  let : IsSplittingField Base B (X ^ 4 - C 50) := splits_quartic ha hgen i hi
  let : FiniteDimensional Base B := IsSplittingField.finiteDimensional B (X ^ 4 - C 50)
  let : IsGalois Base B := IsGalois.of_separable_splitting_field
    (separable_X_pow_sub_C (n := 4) (50 : Base) (by norm_num) (by norm_num))
  let : IsCyclic (Gal(B/Base)) := isCyclic_of_isSplittingField_X_pow_sub_C
    ⟨i, (mem_primitiveRoots (by decide)).2 hi⟩ (irreducible_quartic ha hgen hd) B
  have hchoices (M : IntermediateField Base B) := quadratic_fields_cyclic_quartic hd D hd₂ M
  have hnonbase (y : Base) : ‖α‖ ≠ ‖y‖ := by
    have hαnorm := congrArg norm hα
    rw [norm_pow, PadicAlgCl.norm_extends, show (50 : Base) = 5 ^ 2 * 2 by norm_num,
      norm_mul, norm_pow, norm_two, mul_one] at hαnorm
    have hαsquare : ‖α‖ ^ 2 = ‖(5 : Base)‖ := by
      apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
      rwa [← pow_mul]
    intro h
    exact base_norm_square_ne_five y (by rw [← h, hαsquare])
  have hnormD (x : D) : Algebra.norm Base x ≠ 5 := by
    let : Algebra.IsQuadraticExtension Base D := { finrank_eq_two' := hd₁ }
    let : IsGalois Base D := inferInstance
    obtain ⟨y, hy⟩ := norm_in_quadratic_subfield B.val hs x.property
    have hn := norm_eq_norm_pow (B.val.comp D.val) x
    change ‖Algebra.norm Base x‖ = ‖B.val x.val‖ ^ Module.finrank Base D at hn
    rw [hy, hd₁] at hn
    intro h
    exact base_norm_square_ne_five y (by rw [← hn, h])
  have hnormM (M : IntermediateField Base B) (x : M) (hx : Algebra.norm Base x = 5) : M = ⊥ := by
    rcases hchoices M with h | h | h
    · exact h
    · subst M
      exact (hnormD x hx).elim
    · subst M
      let y : B := IntermediateField.topEquiv x
      have hy : Algebra.norm Base y = 5 := (Algebra.norm_eq_of_algEquiv topEquiv x).trans hx
      have hnorm : Algebra.norm Base (Algebra.norm D y) = 5 :=
        (Algebra.norm_norm (R := Base) (S := D) (a := y)).trans hy
      exact (hnormD (Algebra.norm D y) hnorm).elim
  -- Every subgroup passing the norm test fixes only the base field.
  have hF : artinFixedField Base B (5 : Base) = ⊥ := by
    unfold artinFixedField
    have h : artinCyclicSubgroup Base B (5 : Base) = ⊤ := by
      apply top_unique
      apply le_sInf
      intro H hH
      obtain ⟨x, hx⟩ := hH
      have he := fixingSubgroup_fixedField H
      rw [hnormM _ x hx, fixingSubgroup_bot] at he
      exact he.le
    rw [h, IsGalois.fixedField_top]
  -- The quadratic subfield has the base value group, while the quartic field does not.
  have hE : maximalUnramified 5 Base B = D := by
    apply le_antisymm
    · apply sSup_le
      intro M hM
      rcases hchoices M with h | h | h
      · rw [h]; exact bot_le
      · exact h.le
      · subst M
        obtain ⟨y, hy⟩ := hM ⟨a, mem_top⟩
        rw [spectral_norm_map B.val, spectralNorm_extends] at hy
        exact (hnonbase y hy).elim
    · apply le_sSup
      intro x
      obtain ⟨y, hy⟩ := norm_in_quadratic_subfield B.val hs x.property
      use y
      rw [spectral_norm_map B.val, spectralNorm_extends, hy]
  obtain ⟨he, -⟩ := conjecture 5 Base B 5 uniformizer_five
  rw [hE, hF, sup_bot_eq] at he
  rw [he, IntermediateField.finrank_top] at hd₂
  omega
