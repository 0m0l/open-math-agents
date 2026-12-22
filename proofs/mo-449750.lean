import OMAStatements.S_mo_449750

namespace OMA
open scoped TensorProduct
open AddMonoidAlgebra
open S_mo_449750
universe u v

abbrev Cyc := ZMod 4
abbrev D (R : Type*) [CommRing R] := AddMonoidAlgebra R Cyc
abbrev GF := HahnSeries ℚ (ULift.{u} (ZMod 2))
noncomputable abbrev vv := (HahnSeries.addVal ℚ (ULift.{u} (ZMod 2))).toValuation
noncomputable abbrev RR := ↥vv.{u}.valuationSubring
noncomputable abbrev JJ := IsLocalRing.maximalIdeal RR.{u}

lemma ch : (-1 : RR.{u}) = 1 := by
  apply Subtype.ext
  change (-1 : GF.{u}) = 1
  rw [← map_one (HahnSeries.C : ULift.{u} (ZMod 2) →+* GF.{u}), ← map_neg]
  congr 1

lemma factJ (x : RR.{u}) (h : x ∈ JJ) : ∃ a b : RR.{u}, a ∈ JJ ∧ b ∈ JJ ∧ x = a * b := by
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp, by simp, by simp [hx]⟩
  have hx' : (x : GF.{u}) ≠ 0 := fun hh => hx (Subtype.ext hh)
  let q : ℚ := (x : GF.{u}).order / 2
  have hq : 0 < q := by
    have hh : (0 : WithTop ℚ) < (x : GF.{u}).orderTop := (Valuation.mem_maximalIdeal_iff _ vv).mp h
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx'] at hh
    exact half_pos (by exact_mod_cast hh)
  let a : GF.{u} := HahnSeries.single q 1
  let b : GF.{u} := HahnSeries.single (-q) 1 * (x : GF.{u})
  have ao : a.orderTop = q := by simp [a, HahnSeries.orderTop_single]
  have bo : b.orderTop = q := by
    rw [show b = HahnSeries.single (-q) 1 * (x : GF.{u}) by rfl, HahnSeries.orderTop_mul, HahnSeries.orderTop_single, ← HahnSeries.order_eq_orderTop_of_ne_zero hx']
    · norm_num
      change (↑(-q + (x : GF.{u}).order) : WithTop ℚ) = ↑q
      congr 1
      dsimp [q]
      ring
    · exact one_ne_zero
  have ha : vv a < 1 := by change (0 : WithTop ℚ) < a.orderTop; rw [ao]; exact_mod_cast hq
  have hb : vv b < 1 := by change (0 : WithTop ℚ) < b.orderTop; rw [bo]; exact_mod_cast hq
  refine ⟨⟨a, ha.le⟩, ⟨b, hb.le⟩, (Valuation.mem_maximalIdeal_iff _ vv).mpr ha,
    (Valuation.mem_maximalIdeal_iff _ vv).mpr hb, Subtype.ext ?_⟩
  change (x : GF.{u}) = a * b
  dsimp [a, b]
  rw [← mul_assoc, HahnSeries.single_mul_single]
  simp

lemma nonzeroJ : ∃ x : RR.{u}, x ∈ JJ ∧ x ≠ 0 := by
  let x : GF.{u} := HahnSeries.single 1 1
  have hx : x.orderTop = (1 : ℚ) := by simp [x, HahnSeries.orderTop_single]
  have hxv : vv x < 1 := by
    change (0 : WithTop ℚ) < x.orderTop
    rw [hx]
    norm_num
  refine ⟨⟨x, hxv.le⟩, (Valuation.mem_maximalIdeal_iff _ vv).mpr hxv, ?_⟩
  intro h
  have hh : x = 0 := congrArg Subtype.val h
  simpa [hh] using hx

lemma smallD : Small.{v} (D RR.{u}) := by
  apply small_of_injective.{v} (f := fun x : D RR.{u} => fun j : Cyc => fun q : ℚ => ((x.coeff j).val.coeff q).down)
  intro a b h
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  apply Subtype.ext
  apply HahnSeries.ext
  funext q
  exact ULift.ext _ _ (congrFun (congrFun h j) q)

lemma sumS {R : Type*} [CommRing R] (a : D R) :
    ∑ j : Cyc, single j (a.coeff j) = a := by
  ext j
  simp [coeff_single]

lemma addOdd {i j : Cyc} (h : i + j ≠ 0) (h' : i + j ≠ 2) :
    (i ≠ 0 ∧ i ≠ 2) ∨ (j ≠ 0 ∧ j ≠ 2) := by
  by_contra! H
  rcases H with ⟨hi,hj⟩
  rcases (Classical.or_iff_not_imp_left.mpr hi) with rfl | rfl <;>
    rcases (Classical.or_iff_not_imp_left.mpr hj) with rfl | rfl <;> first | exact h (by decide) | exact h' (by decide)

noncomputable def coeffL (R : Type*) [CommRing R] (j : Cyc) : D R →ₗ[R] R :=
  (Finsupp.lapply j).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp] lemma coeffLS {R : Type*} [CommRing R] (i j : Cyc) (r : R) :
    coeffL R i (single j r) = if i = j then r else 0 := by
  change (single j r).coeff i = _
  rw [coeff_single, Finsupp.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

noncomputable def algS {R : Type*} [CommRing R] (J : Ideal R) : Subalgebra R (D R) where
  carrier := {a | ∀ j : Cyc, j ≠ 0 → j ≠ 2 → a.coeff j ∈ J}
  zero_mem' := by simp
  one_mem' := by
    intro j h0 h2
    change coeffL R j (single 0 1) ∈ J
    simp [h0]
  add_mem' := by
    intro a b ha hb j h0 h2
    exact J.add_mem (ha j h0 h2) (hb j h0 h2)
  algebraMap_mem' := by
    intro r j h0 h2
    change coeffL R j (single 0 r) ∈ J
    simp [h0]
  mul_mem' := by
    intro a b ha hb j h0 h2
    change coeffL R j (a * b) ∈ J
    rw [← sumS a, ← sumS b, Finset.sum_mul]
    simp only [Finset.mul_sum, single_mul_single, map_sum]
    apply J.sum_mem
    intro x hx
    apply J.sum_mem
    intro y hy
    by_cases he : x + y = j
    · rw [he, coeffLS, if_pos rfl]
      rcases addOdd (fun h => h0 (he ▸ h)) (fun h => h2 (he ▸ h)) with hh | hh
      · rw [mul_comm]
        exact J.mul_mem_left _ (ha x hh.1 hh.2)
      · exact J.mul_mem_left _ (hb y hh.1 hh.2)
    · simp [Ne.symm he]

noncomputable def sgl {R : Type*} [CommRing R] {J : Ideal R}
    (j : Cyc) (a : R) (h : j = 0 ∨ j = 2 ∨ a ∈ J) : algS J := by
  refine ⟨single j a, ?_⟩
  intro l h0 h2
  change coeffL R l (single j a) ∈ J
  by_cases hl : l = j
  · subst l
    simpa [h0, h2] using h
  · simp [hl]

set_option maxHeartbeats 1000000 in
lemma comulD {R : Type*} [CommRing R] (j : Cyc) (a b : R) :
    Bialgebra.comulAlgHom R (D R) (single j (a * b)) = single j a ⊗ₜ[R] single j b := by
  rw [Bialgebra.comulAlgHom_apply, comul_single, CommSemiring.comul_apply]
  have ht : (1 : R) ⊗ₜ[R] (a*b) = a ⊗ₜ[R] b := calc
    _ = (a • (1 : R)) ⊗ₜ[R] b := by rw [TensorProduct.smul_tmul, smul_eq_mul]
    _ = _ := by simp
  rw [ht]
  rfl

lemma counitD {R : Type*} [CommRing R] (j : Cyc) (a : R) :
    Bialgebra.counitAlgHom R (D R) (single j a) = a := by
  simp [Bialgebra.counitAlgHom_apply]

lemma rangeD {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (J : Ideal R) (hJ : ∀ a ∈ J, ∃ b c, b ∈ J ∧ c ∈ J ∧ a = b*c)
    (e : A ≃ₐ[R] algS J) :
    ∀ a, Bialgebra.comulAlgHom R (D R) (((algS J).val.comp e.toAlgHom) a) ∈
      (Algebra.TensorProduct.map ((algS J).val.comp e.toAlgHom) ((algS J).val.comp e.toAlgHom)).range := by
  intro a
  let i := (algS J).val.comp e.toAlgHom
  change Bialgebra.comulAlgHom R (D R) (e a).val ∈ (Algebra.TensorProduct.map i i).range
  generalize (e a) = x
  rw [← sumS x.val, map_sum]
  apply Subalgebra.sum_mem
  intro j hj
  have hh : ∃ b c : R, (j = 0 ∨ j = 2 ∨ b ∈ J) ∧ (j = 0 ∨ j = 2 ∨ c ∈ J) ∧ x.val.coeff j = b*c := by
    by_cases h0 : j = 0
    · exact ⟨_, 1, Or.inl h0, Or.inl h0, (mul_one _).symm⟩
    by_cases h2 : j = 2
    · exact ⟨_, 1, Or.inr (Or.inl h2), Or.inr (Or.inl h2), (mul_one _).symm⟩
    obtain ⟨b,c,hb,hc,hh⟩ := hJ _ (x.property j h0 h2)
    exact ⟨b,c,Or.inr (Or.inr hb),Or.inr (Or.inr hc),hh⟩
  obtain ⟨b,c,hb,hc,hh⟩ := hh
  refine ⟨e.symm (sgl j b hb) ⊗ₜ[R] e.symm (sgl j c hc), ?_⟩
  rw [hh, comulD]
  simp [i, sgl]

noncomputable def flipD (R : Type*) [CommRing R] : D R →ₐ[R] D R :=
  (AddMonoidAlgebra.domCongr R R (AddEquiv.neg Cyc)).toAlgHom

lemma flipS {R : Type*} [CommRing R] (J : Ideal R) (a : algS J) : flipD R a.val ∈ algS J := by
  intro j h0 h2
  change ((AddMonoidAlgebra.domCongr R R (AddEquiv.neg Cyc)) a.val).coeff j ∈ J
  simp only [AddMonoidAlgebra.coeff_domCongr]
  change a.val.coeff (-j) ∈ J
  apply a.property
  · simpa using h0
  · intro H
    have K := congrArg Neg.neg H
    rw [neg_neg, show -(2 : Cyc) = 2 by decide] at K
    exact h2 K

lemma flipD_antipode {R : Type*} [CommRing R] (a : D R) :
    flipD R a = HopfAlgebraStruct.antipode R a := by
  rw [← sumS a, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [flipD, AddMonoidAlgebra.domCongr_single, CommSemiring.antipode_eq_id]

lemma c4sum {M : Type*} [AddCommMonoid M] (f : Cyc → M) :
    ∑ j, f j = f 0 + (f 1 + (f 2 + f 3)) := by
  have H : (Finset.univ : Finset Cyc) = {0,1,2,3} := by decide
  rw [H, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

lemma charTwo {R : Type*} [CommRing R] (hc : (-1 : R) = 1) : (2 : R) = 0 := by
  rw [← one_add_one_eq_two]
  conv_lhs => arg 1; rw [← hc]
  exact neg_add_cancel _

lemma productD {R : Type*} [CommRing R] (hc : (-1 : R) = 1) (a b : D R) :
    coeffL R 2 (a*b) + (Bialgebra.counitAlgHom R (D R) a * coeffL R 2 b + coeffL R 2 a * Bialgebra.counitAlgHom R (D R) b) =
      coeffL R 1 a * (coeffL R 1 b + coeffL R 2 b) +
      (coeffL R 3 a * (coeffL R 3 b + coeffL R 2 b) + coeffL R 2 a * (coeffL R 1 b + coeffL R 3 b)) := by
  have he (a : D R) : Bialgebra.counitAlgHom R (D R) a = a.coeff 0 + (a.coeff 1 + (a.coeff 2 + a.coeff 3)) := by
    conv_lhs => rw [← sumS a, map_sum]
    simp_rw [counitD]
    exact c4sum _
  have hp : coeffL R 2 (a * b) = a.coeff 2 * b.coeff 0 + (a.coeff 1 * b.coeff 1 + (a.coeff 0 * b.coeff 2 + a.coeff 3 * b.coeff 3)) := by
    conv_lhs => rw [← sumS b, Finset.mul_sum, map_sum, c4sum]
    change (a * single 0 (b.coeff 0)).coeff 2 + ((a * single 1 (b.coeff 1)).coeff 2 +
      ((a * single 2 (b.coeff 2)).coeff 2 + (a * single 3 (b.coeff 3)).coeff 2)) = _
    simp only [coeff_mul_single_apply]
    rfl
  rw [he, he, hp]
  change _ + (_ * b.coeff 2 + a.coeff 2 * _) = a.coeff 1 * (b.coeff 1 + b.coeff 2) +
    (a.coeff 3 * (b.coeff 3 + b.coeff 2) + a.coeff 2 * (b.coeff 1 + b.coeff 3))
  simp only [add_mul, mul_add]
  abel_nf
  simp [charTwo hc]

lemma squareD {R : Type*} [CommRing R] (hc : (-1 : R) = 1) (b : R) :
    (single 1 b - single 0 b : D R)^2 = b^2 • (single 2 1 - single 0 1 : D R) := by
  have hneg : (-1 : D R) = 1 := calc
    _ = algebraMap R (D R) (-1) := by rw [map_neg, map_one]
    _ = 1 := by rw [hc, map_one]
  have hn (x : D R) : -x = x := by rw [← neg_one_mul, hneg, one_mul]
  rw [sub_sq, charTwo hneg, smul_sub]
  simp only [zero_mul, add_zero, pow_two, single_mul_single, smul_single, smul_eq_mul, mul_one, sub_eq_add_neg, hn]
  rfl

lemma pairInj {R A B C D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D] [Module.Flat R B] [Module.Flat R C]
    (f : A →ₐ[R] C) (g : B →ₐ[R] D) (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Algebra.TensorProduct.map f g) := by
  have h : TensorProduct.map f.toLinearMap g.toLinearMap = (g.toLinearMap.lTensor C).comp (f.toLinearMap.rTensor B) := by
    apply TensorProduct.ext'
    intro a b
    rfl
  change Function.Injective (TensorProduct.map f.toLinearMap g.toLinearMap)
  rw [h]
  exact (Module.Flat.lTensor_preserves_injective_linearMap g.toLinearMap hg).comp
    (Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf)

noncomputable def pullDelta {R A D : Type*} [CommRing R] [CommRing A] [CommRing D]
    [Algebra R A] [Bialgebra R D] [Module.Flat R A] [Module.Flat R D]
    (i : A →ₐ[R] D) (hi : Function.Injective i)
    (h : ∀ a, Bialgebra.comulAlgHom R D (i a) ∈ (Algebra.TensorProduct.map i i).range) : A →ₐ[R] A ⊗[R] A :=
  (AlgEquiv.ofInjective _ (pairInj i i hi hi)).symm.toAlgHom.comp
    (((Bialgebra.comulAlgHom R D).comp i).codRestrict _ h)

lemma pullDelta_eq {R A D : Type*} [CommRing R] [CommRing A] [CommRing D]
    [Algebra R A] [Bialgebra R D] [Module.Flat R A] [Module.Flat R D]
    (i : A →ₐ[R] D) (hi : Function.Injective i)
    (h : ∀ a, Bialgebra.comulAlgHom R D (i a) ∈ (Algebra.TensorProduct.map i i).range) :
    (Algebra.TensorProduct.map i i).comp (pullDelta i hi h) = (Bialgebra.comulAlgHom R D).comp i := by
  ext1 a
  exact congrArg Subtype.val ((AlgEquiv.ofInjective _ (pairInj i i hi hi)).apply_symm_apply ⟨_, h a⟩)

noncomputable abbrev pullBialg {R A D : Type*} [CommRing R] [CommRing A] [CommRing D]
    [Algebra R A] [Bialgebra R D] [Module.Flat R A] [Module.Flat R D]
    (i : A →ₐ[R] D) (hi : Function.Injective i)
    (d : A →ₐ[R] A ⊗[R] A)
    (hd : (Algebra.TensorProduct.map i i).comp d = (Bialgebra.comulAlgHom R D).comp i) :
    Bialgebra R A := by
  let m := Algebra.TensorProduct.map i i
  let Δ := Bialgebra.comulAlgHom R D
  let ε := Bialgebra.counitAlgHom R D
  have h1 : (Algebra.TensorProduct.map i m).comp (Algebra.TensorProduct.assoc R R R A A A).toAlgHom =
      (Algebra.TensorProduct.assoc R R R D D D).toAlgHom.comp (Algebra.TensorProduct.map m i) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' => simp [m]
    | add a a' h h' => simpa only [TensorProduct.add_tmul, map_add] using congrArg₂ (· + ·) h h'
  have h2 : (Algebra.TensorProduct.assoc R R R D D D).toAlgHom.comp ((Algebra.TensorProduct.map Δ (AlgHom.id R D)).comp Δ) =
      (Algebra.TensorProduct.map (AlgHom.id R D) Δ).comp Δ := by
    apply AlgHom.toLinearMap_injective
    exact Coalgebra.coassoc
  have h3 : (Algebra.TensorProduct.map ε (AlgHom.id R D)).comp Δ = (Algebra.TensorProduct.lid R D).symm.toAlgHom := by
    apply AlgHom.toLinearMap_injective
    exact Coalgebra.rTensor_counit_comp_comul
  have h4 : (Algebra.TensorProduct.map (AlgHom.id R D) ε).comp Δ = (Algebra.TensorProduct.rid R R D).symm.toAlgHom := by
    apply AlgHom.toLinearMap_injective
    exact Coalgebra.lTensor_counit_comp_comul
  have hd' : m.comp d = Δ.comp i := hd
  have copL : (Algebra.TensorProduct.map m i).comp (Algebra.TensorProduct.map d (AlgHom.id R A)) =
      (Algebra.TensorProduct.map Δ (AlgHom.id R D)).comp m := by
    dsimp only [m]
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp, hd]
  have copR : (Algebra.TensorProduct.map i m).comp (Algebra.TensorProduct.map (AlgHom.id R A) d) =
      (Algebra.TensorProduct.map (AlgHom.id R D) Δ).comp m := by
    dsimp only [m]
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp, hd]
  refine Bialgebra.ofAlgHom d (ε.comp i) ?_ ?_ ?_
  · apply AlgHom.ext
    intro a
    apply pairInj i m hi (pairInj i i hi hi)
    change (((Algebra.TensorProduct.map i m).comp ((Algebra.TensorProduct.assoc R R R A A A).toAlgHom.comp
      ((Algebra.TensorProduct.map d (AlgHom.id R A)).comp d))) a) =
      (((Algebra.TensorProduct.map i m).comp ((Algebra.TensorProduct.map (AlgHom.id R A) d).comp d)) a)
    congr 1
    rw [← AlgHom.comp_assoc, h1, AlgHom.comp_assoc _ (Algebra.TensorProduct.map m i), ← AlgHom.comp_assoc (Algebra.TensorProduct.map m i),
      copL, AlgHom.comp_assoc _ m, hd', ← AlgHom.comp_assoc _ Δ, ← AlgHom.comp_assoc _ _ i, h2,
      ← AlgHom.comp_assoc (Algebra.TensorProduct.map i m), copR, AlgHom.comp_assoc _ m, hd', AlgHom.comp_assoc]
  · apply AlgHom.ext
    intro a
    apply pairInj (AlgHom.id R R) i (fun _ _ h => h) hi
    have H : (Algebra.TensorProduct.map (AlgHom.id R R) i).comp ((Algebra.TensorProduct.map (ε.comp i) (AlgHom.id R A)).comp d) =
        (Algebra.TensorProduct.map (AlgHom.id R R) i).comp (Algebra.TensorProduct.lid R A).symm.toAlgHom := by
      have aux : (Algebra.TensorProduct.map (AlgHom.id R R) i).comp (Algebra.TensorProduct.map (ε.comp i) (AlgHom.id R A)) =
          (Algebra.TensorProduct.map ε (AlgHom.id R D)).comp m := by
        simp only [m, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
      rw [← AlgHom.comp_assoc, aux, AlgHom.comp_assoc, hd', ← AlgHom.comp_assoc _ Δ, h3]
      ext1 x
      simp
    exact DFunLike.congr_fun H a
  · apply AlgHom.ext
    intro a
    apply pairInj i (AlgHom.id R R) hi (fun _ _ h => h)
    have H : (Algebra.TensorProduct.map i (AlgHom.id R R)).comp ((Algebra.TensorProduct.map (AlgHom.id R A) (ε.comp i)).comp d) =
        (Algebra.TensorProduct.map i (AlgHom.id R R)).comp (Algebra.TensorProduct.rid R R A).symm.toAlgHom := by
      have aux : (Algebra.TensorProduct.map i (AlgHom.id R R)).comp (Algebra.TensorProduct.map (AlgHom.id R A) (ε.comp i)) =
          (Algebra.TensorProduct.map (AlgHom.id R D) ε).comp m := by
        simp only [m, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
      rw [← AlgHom.comp_assoc, aux, AlgHom.comp_assoc, hd', ← AlgHom.comp_assoc _ Δ, h4]
      ext1 x
      simp
    exact DFunLike.congr_fun H a

noncomputable abbrev pullHopf {R A D : Type*} [CommRing R] [CommRing A] [CommRing D]
    [Bialgebra R A] [HopfAlgebra R D]
    (i : A →ₐ[R] D) (hi : Function.Injective i)
    (hc : (Bialgebra.counitAlgHom R D).comp i = Bialgebra.counitAlgHom R A)
    (hd : (Algebra.TensorProduct.map i i).comp (Bialgebra.comulAlgHom R A) = (Bialgebra.comulAlgHom R D).comp i)
    (s : A →ₐ[R] A) (hs : ∀ a, i (s a) = (HopfAlgebraStruct.antipode R) (i a)) : HopfAlgebra R A := by
  let LA := Algebra.TensorProduct.lift s (AlgHom.id R A) (fun _ _ => Commute.all _ _)
  let LD := (LinearMap.mul' R D).comp (LinearMap.rTensor D (HopfAlgebraStruct.antipode R))
  have H : LA.comp (Bialgebra.comulAlgHom R A) = (Algebra.ofId R A).comp (Bialgebra.counitAlgHom R A) := by
    have hh : i.toLinearMap.comp LA.toLinearMap = LD.comp (Algebra.TensorProduct.map i i).toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      simp [LA, LD, hs]
    apply AlgHom.ext
    intro a
    apply hi
    have hh' := LinearMap.congr_fun hh (CoalgebraStruct.comul (R := R) a)
    have hdd := DFunLike.congr_fun hd a
    change (Algebra.TensorProduct.map i i) (CoalgebraStruct.comul a) = CoalgebraStruct.comul (i a) at hdd
    change i (LA (CoalgebraStruct.comul a)) = LD ((Algebra.TensorProduct.map i i) (CoalgebraStruct.comul a)) at hh'
    rw [hdd, show LD (CoalgebraStruct.comul (i a)) = _ from HopfAlgebra.mul_antipode_rTensor_comul_apply (i a)] at hh'
    simpa [← hc, Bialgebra.counitAlgHom_apply] using hh'
  let MA := Algebra.TensorProduct.lift (AlgHom.id R A) s (fun _ _ => Commute.all _ _)
  let MD := (LinearMap.mul' R D).comp (LinearMap.lTensor D (HopfAlgebraStruct.antipode R))
  have K : MA.comp (Bialgebra.comulAlgHom R A) = (Algebra.ofId R A).comp (Bialgebra.counitAlgHom R A) := by
    have hh : i.toLinearMap.comp MA.toLinearMap = MD.comp (Algebra.TensorProduct.map i i).toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      simp [MA, MD, hs]
    apply AlgHom.ext
    intro a
    apply hi
    have hh' := LinearMap.congr_fun hh (CoalgebraStruct.comul (R := R) a)
    have hdd := DFunLike.congr_fun hd a
    change (Algebra.TensorProduct.map i i) (CoalgebraStruct.comul a) = CoalgebraStruct.comul (i a) at hdd
    change i (MA (CoalgebraStruct.comul a)) = MD ((Algebra.TensorProduct.map i i) (CoalgebraStruct.comul a)) at hh'
    rw [hdd, show MD (CoalgebraStruct.comul (i a)) = _ from HopfAlgebra.mul_antipode_lTensor_comul_apply (i a)] at hh'
    simpa [← hc, Bialgebra.counitAlgHom_apply] using hh'
  exact HopfAlgebra.ofAlgHom s H K

abbrev RepS := S_mo_449750.Rep

noncomputable def exOp {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A]
    (f : A →ₗ[R] R) : M ⊗[R] A →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap.comp (TensorProduct.map LinearMap.id f)

@[simp] lemma exOp_tmul {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A]
    (f : A →ₗ[R] R) (x : M) (a : A) : exOp f (x ⊗ₜ[R] a) = f a • x := by
  simp [exOp]

lemma natD {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A] (μ : A →ₗ[R] R) :
    IsNatural (distributionAction μ) := by
  intro V W f h
  have hh : (exOp μ).comp (TensorProduct.map f LinearMap.id) = f.comp (exOp μ) := by
    apply TensorProduct.ext'
    intro v a
    simp
  have he := congrArg (fun z => (exOp μ).comp z) h
  change (exOp μ).comp ((TensorProduct.map f LinearMap.id).comp V.2.1) = _ at he
  rw [← LinearMap.comp_assoc, hh] at he
  change ((exOp μ).comp W.2.1).comp f = f.comp ((exOp μ).comp V.2.1)
  simpa only [LinearMap.comp_assoc] using he.symm

lemma idemD {R : Type*} [CommRing R] (j : Cyc) :
    (coeffL R j).comp ((exOp (coeffL R j)).comp CoalgebraStruct.comul) = coeffL R j := by
  apply LinearMap.ext
  intro a
  rw [← sumS a, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hh : CoalgebraStruct.comul (R := R) (single t (a.coeff t)) = single t (a.coeff t) ⊗ₜ[R] single t 1 := by
    simpa only [Bialgebra.comulAlgHom_apply, mul_one] using comulD t (a.coeff t) 1
  simp only [LinearMap.comp_apply, hh, exOp_tmul, map_smul, coeffLS, smul_eq_mul]
  split <;> simp

lemma idemLift {R A : Type*} [CommRing R] [CommRing A] [Bialgebra R A]
    (i : A →ₐ[R] D R) (hd : (Algebra.TensorProduct.map i i).comp (Bialgebra.comulAlgHom R A) = (Bialgebra.comulAlgHom R (D R)).comp i)
    (j : Cyc) : let f := (coeffL R j).comp i.toLinearMap; f.comp ((exOp f).comp CoalgebraStruct.comul) = f := by
  dsimp only
  let f := (coeffL R j).comp i.toLinearMap
  change f.comp ((exOp f).comp CoalgebraStruct.comul) = f
  have H : f.comp (exOp f) = ((coeffL R j).comp (exOp (coeffL R j))).comp (Algebra.TensorProduct.map i i).toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simp [f]
  rw [← LinearMap.comp_assoc, H, LinearMap.comp_assoc]
  have hdl := congrArg AlgHom.toLinearMap hd
  change (Algebra.TensorProduct.map i i).toLinearMap.comp CoalgebraStruct.comul = (CoalgebraStruct.comul (A := D R)).comp i.toLinearMap at hdl
  rw [hdl]
  simpa only [f, LinearMap.comp_assoc] using congrArg (fun F => F.comp i.toLinearMap) (idemD (R := R) j)

lemma projZero {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (f : A →ₗ[R] R) (J : Ideal R) (hJ : J ≤ (⊥ : Ideal R).jacobson) (h : ∀ a, f a ∈ J)
    (hf : f.comp ((exOp f).comp CoalgebraStruct.comul) = f)
    (V : RepS R A) : distributionAction f V = 0 := by
  let d := V.2.1
  let e : V.1 →ₗ[R] V.1 := (exOp f).comp d
  let L : ((V.1 ⊗[R] A) ⊗[R] A) →ₗ[R] (V.1 ⊗[R] A) := exOp f
  let L' : (V.1 ⊗[R] (A ⊗[R] A)) →ₗ[R] (V.1 ⊗[R] A) := TensorProduct.map LinearMap.id (exOp f)
  have hL : L'.comp (TensorProduct.assoc R V.1 A A).toLinearMap = L := by
    apply TensorProduct.ext'
    intro t a
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m b => simp [L, L', TensorProduct.tmul_smul]
    | add x y hx hy => simpa only [TensorProduct.add_tmul, map_add, LinearMap.comp_apply] using congrArg₂ (· + ·) hx hy
  have hL1 : L.comp (TensorProduct.map d LinearMap.id) = d.comp (exOp f) := by
    apply TensorProduct.ext'
    intro m a
    simp [L]
  have hL2 : (exOp f).comp (L'.comp (TensorProduct.map LinearMap.id CoalgebraStruct.comul)) = exOp f := by
    apply TensorProduct.ext'
    intro m a
    have ha : f (exOp f (CoalgebraStruct.comul a)) = f a := LinearMap.congr_fun hf a
    simp [L', ha]
  have he : e.comp e = e := by
    have H := congrArg (fun z => (exOp f).comp (L'.comp z)) V.2.2.2.2
    change (exOp f).comp (L'.comp ((TensorProduct.assoc R V.1 A A).toLinearMap.comp
      ((TensorProduct.map d LinearMap.id).comp d))) =
      (exOp f).comp (L'.comp ((TensorProduct.map LinearMap.id CoalgebraStruct.comul).comp d)) at H
    have K1 : L'.comp ((TensorProduct.assoc R V.1 A A).toLinearMap.comp ((TensorProduct.map d LinearMap.id).comp d)) =
        d.comp ((exOp f).comp d) := by
      rw [← LinearMap.comp_assoc, hL, ← LinearMap.comp_assoc, hL1, LinearMap.comp_assoc]
    have K2 : (exOp f).comp (L'.comp ((TensorProduct.map LinearMap.id CoalgebraStruct.comul).comp d)) = (exOp f).comp d := calc
      _ = ((exOp f).comp (L'.comp (TensorProduct.map LinearMap.id CoalgebraStruct.comul))).comp d := by simp only [LinearMap.comp_assoc]
      _ = _ := by rw [hL2]
    rw [K1, K2] at H
    simpa only [e, LinearMap.comp_assoc] using H
  letI := V.2.2.1
  have er : LinearMap.range e ≤ J • LinearMap.range e := by
    rintro _ ⟨m, rfl⟩
    have hm : e (e m) = e m := LinearMap.congr_fun he m
    rw [← hm]
    change e (exOp f (d m)) ∈ _
    generalize d m = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m a =>
      simp only [exOp_tmul, map_smul]
      exact Submodule.smul_mem_smul (h a) (LinearMap.mem_range_self e m)
    | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  have e_zero := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
    (I := J) (N := LinearMap.range e) (Submodule.fg_range e) er hJ
  exact LinearMap.range_eq_bot.mp e_zero

lemma sumTm {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A]
    (t : M ⊗[R] A) : ∃ (d : ℕ) (y : Fin d → M) (a : Fin d → A), t = ∑ j, y j ⊗ₜ[R] a j := by
  classical
  obtain ⟨s,h⟩ := TensorProduct.exists_finset t
  let e := s.equivFin
  refine ⟨s.card, fun i => (e.symm i).val.1, fun i => (e.symm i).val.2, ?_⟩
  rw [h, ← Finset.sum_coe_sort]
  exact Fintype.sum_equiv e _ _ (fun i => by simp)

lemma pset2 {M : Type*} [AddCommMonoid M] (f : Finset (Fin 2) → M) :
    ∑ S ∈ (Finset.univ : Finset (Fin 2)).powerset, f S = f ∅ + (f {0} + (f {1} + f {0,1})) := by
  rw [show (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0,1}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

lemma bins {R : Type*} [CommRing R] {M : Fin 2 → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    {d : Fin 2 → ℕ} (y : (i : Fin 2) → Fin (d i) → M i) (a b : (i : Fin 2) → Fin (d i) → R)
    (h : (∑ j, a 0 j • y 0 j) = 0 ∨ (∑ j, b 1 j • y 1 j) = 0) :
    (∑ p : (i : Fin 2) → Fin (d i), (a 0 (p 0) * b 1 (p 1)) • PiTensorProduct.tprod R (fun i => y i (p i))) = 0 := by
  classical
  let c (i : Fin 2) := if i = 0 then a i else b i
  have h' : ∀ p : (i : Fin 2) → Fin (d i),
      (a 0 (p 0) * b 1 (p 1)) • PiTensorProduct.tprod R (fun i => y i (p i)) =
        PiTensorProduct.tprod R (fun i => c i (p i) • y i (p i)) := by
    intro p
    rw [MultilinearMap.map_smul_univ, Fin.prod_univ_two]
    simp [c]
  simp_rw [h']
  rw [← (PiTensorProduct.tprod R).map_sum (fun i j => c i j • y i j)]
  rcases h with h | h
  · exact (PiTensorProduct.tprod R).map_coord_zero 0 (by simpa [c] using h)
  · exact (PiTensorProduct.tprod R).map_coord_zero 1 (by simpa [c] using h)

set_option maxHeartbeats 1000000 in
lemma alt2 {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A] (hchar : (-1 : R) = 1)
    (μ q r : A →ₗ[R] R) (hμ : μ 1 = 0)
    (hq : ∀ V, distributionAction q V = 0) (hr : ∀ V, distributionAction r V = 0)
    (hm : ∀ a b : A, μ (a*b) + (Bialgebra.counitAlgHom R A a * μ b + μ a * Bialgebra.counitAlgHom R A b) =
      q a * (q b + μ b) + (r a * (r b + μ b) + μ a * (q b + r b))) :
    VanishingAlternatingSum (distributionAction μ) 1 := by
  classical
  intro V ρ hρ
  apply PiTensorProduct.ext
  ext1 x
  choose d y a h using fun i => sumTm ((V i).2.1 (x i))
  let ε := Bialgebra.counitAlgHom R A
  have ha (f : A →ₗ[R] R) (i : Fin 2) : distributionAction f (V i) (x i) = ∑ j, f (a i j) • y i j := by
    change exOp f ((V i).2.1 (x i)) = _
    rw [h i]
    simp
  have hcalc (S : Finset (Fin 2)) : (distributionAction μ ⟨ModuleCat.of R (TensorModule V), ρ S⟩ : TensorModule V →ₗ[R] TensorModule V) (PiTensorProduct.tprod R x) =
    ∑ p : (i : Fin 2) → Fin (d i), μ ((if 0 ∈ S then a 0 (p 0) else algebraMap R A (ε (a 0 (p 0)))) *
      (if 1 ∈ S then a 1 (p 1) else algebraMap R A (ε (a 1 (p 1))))) • PiTensorProduct.tprod R (fun i => y i (p i)) := by
    change exOp μ ((ρ S).1 (PiTensorProduct.tprod R x)) = _
    rw [hρ S x d y a h]
    simp only [Nat.reduceAdd, Fin.prod_univ_two, map_sum, exOp_tmul, ε]
  let F (S : Finset (Fin 2)) : TensorModule V →ₗ[R] TensorModule V :=
    distributionAction μ ⟨ModuleCat.of R (TensorModule V), ρ S⟩
  change (∑ S ∈ (Finset.univ : Finset (Fin 2)).powerset, ((-1 : R) ^ (2-S.card)) • F S) (PiTensorProduct.tprod R x) = 0
  rw [pset2]
  simp only [hchar, one_pow, one_smul, LinearMap.add_apply]
  simp only [F, hcalc]
  have hh01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, hh01, Ne.symm hh01,
    if_true, if_false, or_true, true_or]
  have L (k : R) (a : A) : μ (algebraMap R A k * a) = k * μ a := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have P (k : R) : μ (algebraMap R A k) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hμ, smul_zero]
  have U (a b : A) : μ a * ε b + (ε a * μ b + μ (a*b)) =
      q a * (q b + μ b) + (r a * (r b + μ b) + μ a * (q b + r b)) := by
    rw [← hm]
    ac_rfl
  have L' (k : R) (a : A) : μ (a * algebraMap R A k) = μ a * k := by rw [mul_comm a, L, mul_comm]
  simp only [L, L', P, mul_zero, zero_smul, Finset.sum_const_zero, zero_add]
  simp_rw [← Finset.sum_add_distrib, ← add_smul, U, add_smul, Finset.sum_add_distrib]
  have Q (i : Fin 2) : ∑ j, q (a i j) • y i j = 0 := by rw [← ha, hq]; rfl
  have T (i : Fin 2) : ∑ j, r (a i j) • y i j = 0 := by rw [← ha, hr]; rfl
  rw [bins y (fun i j => q (a i j)) (fun i j => q (a i j) + μ (a i j)) (Or.inl (Q 0)),
    bins y (fun i j => r (a i j)) (fun i j => r (a i j) + μ (a i j)) (Or.inl (T 0)),
    bins y (fun i j => μ (a i j)) (fun i j => q (a i j) + r (a i j)) (Or.inr (by simp [add_smul, Finset.sum_add_distrib, Q, T]))]
  simp

noncomputable def lineRep {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (s : A) (h : CoalgebraStruct.counit (R := R) s = 1) (hs : CoalgebraStruct.comul s = s ⊗ₜ[R] s) : RepS R A := by
  refine ⟨ModuleCat.of R R, ⟨(TensorProduct.mk R R A).flip s, inferInstance, ?_, ?_⟩⟩
  · ext1
    simp [h]
  · ext1
    simp [hs]

lemma evalLine {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (s : A) (h : CoalgebraStruct.counit (R := R) s = 1) (hs : CoalgebraStruct.comul s = s ⊗ₜ[R] s) (f : A →ₗ[R] R) :
    distributionAction f (lineRep s h hs) (1 : R) = f s := by
  change exOp f ((1 : R) ⊗ₜ[R] s) = _
  simp

lemma contradictionG {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [HopfAlgebra R A]
    (μ : A →ₗ[R] R) (s z : A) (b : R) (hb : b ≠ 0)
    (hs : CoalgebraStruct.counit (R := R) s = 1) (hss : CoalgebraStruct.comul s = s ⊗ₜ[R] s)
    (hz : CoalgebraStruct.counit (R := R) z = b)
    (hm : (z - algebraMap R A b) ^ 2 = b ^ 2 • (s-1))
    (hμ1 : μ 1 = 0) (hμs : μ s = 1) :
    ¬ (∃ f : A →ₗ[R] R, (∀ a ∈ (RingHom.ker (Bialgebra.counitAlgHom R A).toRingHom) ^ (1 + 1), f a = 0) ∧
      (∀ V : RepS R A, distributionAction μ V = distributionAction f V)) := by
  rintro ⟨f, hf, hV⟩
  have h1 : f 1 = 0 := by
    have he := LinearMap.congr_fun (hV (lineRep 1 Bialgebra.counit_one (by simp [Algebra.TensorProduct.one_def]))) (1 : R)
    rw [evalLine, evalLine, hμ1] at he
    exact he.symm
  have h2 : f s = 1 := by
    have he := LinearMap.congr_fun (hV (lineRep s hs hss)) (1 : R)
    rw [evalLine, evalLine, hμs] at he
    exact he.symm
  have hk : z - algebraMap R A b ∈ RingHom.ker (Bialgebra.counitAlgHom R A).toRingHom := by
    change (Bialgebra.counitAlgHom R A) (z - algebraMap R A b) = 0
    simp [Bialgebra.counitAlgHom_apply, hz]
  have hh := hf ((z - algebraMap R A b)^2) (Ideal.pow_mem_pow hk 2)
  rw [hm, map_smul, map_sub, h1, h2, sub_zero, smul_eq_mul, mul_one] at hh
  exact (pow_ne_zero _ hb) hh

set_option maxHeartbeats 2500000 in
lemma counter (H : ∀ {R : Type u} {A : Type v} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (φ : EndFamily R A), IsNatural φ → VanishingAlternatingSum φ 1 →
    (∃ f : A →ₗ[R] R, (∀ a ∈ (RingHom.ker (Bialgebra.counitAlgHom R A).toRingHom) ^ (1 + 1), f a = 0) ∧
      (∀ V : RepS R A, φ V = distributionAction f V))) : False := by
  let R := RR.{u}
  let J : Ideal R := JJ
  letI : Small.{v} (D R) := smallD
  letI : Small.{v} (algS J) := small_of_injective.{v} (f := (algS J).val) Subtype.val_injective
  let A := Shrink.{v} (algS J)
  let e : A ≃ₐ[R] algS J := Shrink.algEquiv R (algS J)
  let i : A →ₐ[R] D R := (algS J).val.comp e.toAlgHom
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  letI : Module.Flat R (algS J) := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  letI : Module.Flat R A := Module.Flat.of_linearEquiv e.toLinearEquiv
  let d := pullDelta i hi (rangeD J factJ e)
  have hd := pullDelta_eq i hi (rangeD J factJ e)
  letI : Bialgebra R A := pullBialg i hi d hd
  let sA : A →ₐ[R] A := e.symm.toAlgHom.comp (((flipD R).comp i).codRestrict (algS J) (fun a => flipS J (e a)))
  have hsA (a : A) : i (sA a) = HopfAlgebraStruct.antipode R (i a) := by
    change ((e (e.symm ⟨flipD R (i a), flipS J (e a)⟩)).val : D R) = _
    rw [e.apply_symm_apply]
    apply flipD_antipode
  letI : HopfAlgebra R A := pullHopf i hi rfl hd sA hsA
  have hd' : (Algebra.TensorProduct.map i i).comp (Bialgebra.comulAlgHom R A) = (Bialgebra.comulAlgHom R (D R)).comp i := hd
  have hc' (a : A) : Bialgebra.counitAlgHom R A a = Bialgebra.counitAlgHom R (D R) (i a) := rfl
  let f (j : Cyc) : A →ₗ[R] R := (coeffL R j).comp i.toLinearMap
  have hm : f 2 1 = 0 := by
    rw [show f 2 1 = coeffL R 2 (i 1) by rfl, map_one]
    change coeffL R 2 (single 0 1) = _
    rw [coeffLS, if_neg (by decide)]
  have hvan (j : Cyc) (h0 : j ≠ 0) (h2 : j ≠ 2) : ∀ V, distributionAction (f j) V = 0 := by
    apply projZero (f j) J
    · change IsLocalRing.maximalIdeal R ≤ (⊥ : Ideal R).jacobson
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    · intro a
      exact (e a).property j h0 h2
    · exact idemLift i hd' j
  have alt : VanishingAlternatingSum (distributionAction (f 2)) 1 := by
    apply alt2 (R := R) (A := A) ch (f 2) (f 1) (f 3) hm (hvan 1 (by decide) (by decide)) (hvan 3 (by decide) (by decide))
    intro a b
    let ε := Bialgebra.counitAlgHom R (D R)
    change coeffL R 2 (i (a*b)) + (ε (i a) * coeffL R 2 (i b) + coeffL R 2 (i a) * ε (i b)) = _
    rw [map_mul]
    exact productD (R := R) ch (i a) (i b)
  obtain ⟨b,hb,hbn⟩ := nonzeroJ.{u}
  let s : A := e.symm (sgl 2 1 (Or.inr (Or.inl rfl)))
  let z : A := e.symm (sgl 1 b (Or.inr (Or.inr hb)))
  have hsi : i s = single 2 1 := by simp [i, s, sgl]
  have hzi : i z = single 1 b := by simp [i, z, sgl]
  refine contradictionG (f 2) s z b hbn ?_ ?_ ?_ ?_ hm ?_ (H (distributionAction (f 2)) (natD _) alt)
  · change Bialgebra.counitAlgHom R A s = 1
    rw [hc', hsi, counitD]
  · apply pairInj i i hi hi
    have hh := DFunLike.congr_fun hd' s
    change (Algebra.TensorProduct.map i i) (CoalgebraStruct.comul s) = Bialgebra.comulAlgHom R (D R) (i s) at hh
    rw [hh, Algebra.TensorProduct.map_tmul, hsi]
    simpa only [mul_one] using comulD (R := R) 2 1 1
  · change Bialgebra.counitAlgHom R A z = b
    rw [hc', hzi, counitD]
  · apply hi
    simp only [map_pow, map_sub, map_smul, map_one, hzi, hsi, AlgHom.commutes]
    exact squareD (R := R) ch b
  · change coeffL R 2 (i s) = 1
    rw [hsi, coeffLS, if_pos rfl]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449750.main) := by
  intro H
  exact OMA.counter (fun φ hn ha => (H 1 φ hn).mpr ha)