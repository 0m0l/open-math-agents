import OMAStatements.S_mo_415222

open scoped TensorProduct BigOperators
open OMA.S_mo_415222 MulOpposite

abbrev omaC (A : Type*) [Ring A] := ↥(Subring.center A)
abbrev omaE (A : Type*) [Ring A] := A ⊗[omaC A] Aᵐᵒᵖ
abbrev omaZ (k A : Type*) [CommRing k] [Ring A] [Algebra k A] := ↥(Subalgebra.center k A)

lemma omaMax {A : Type*} [Ring A] (N : TwoSidedIdeal A) (hN : N ≠ ⊤) :
    ∃ M, IsCoatom M ∧ N ≤ M := by
  let S : Set (TwoSidedIdeal A) := {J | N ≤ J ∧ J ≠ ⊤}
  have hb : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ J ∈ c, ∃ K ∈ S, ∀ I ∈ c, I ≤ K := by
    intro c hc hchain J hJ
    let U : Set A := {a | ∃ I ∈ c, a ∈ I}
    have h0 : (0 : A) ∈ U := ⟨J, hJ, J.zero_mem⟩
    have hadd {a b : A} (ha : a ∈ U) (hb : b ∈ U) : a + b ∈ U := by
      obtain ⟨I, hI, ha⟩ := ha
      obtain ⟨K, hK, hb⟩ := hb
      rcases hchain.total hI hK with H | H
      · exact ⟨K, hK, K.add_mem (H ha) hb⟩
      · exact ⟨I, hI, I.add_mem ha (H hb)⟩
    let K := TwoSidedIdeal.mk' U h0 hadd
      (fun {a} ⟨I, hI, ha⟩ => ⟨I, hI, I.neg_mem ha⟩)
      (fun {a b} ⟨I, hI, hb⟩ => ⟨I, hI, I.mul_mem_left _ _ hb⟩)
      (fun {a b} ⟨I, hI, ha⟩ => ⟨I, hI, I.mul_mem_right _ _ ha⟩)
    have hK (I : TwoSidedIdeal A) (hI : I ∈ c) : I ≤ K := by
      intro a ha
      simpa [K] using (show a ∈ U from ⟨I, hI, ha⟩)
    refine ⟨K, ⟨(hc hJ).1.trans (hK J hJ), ?_⟩, hK⟩
    intro ht
    have h1 : (1 : A) ∈ K := (TwoSidedIdeal.one_mem_iff _).mpr ht
    obtain ⟨I, hI, h1I⟩ : (1 : A) ∈ U := by simpa [K] using h1
    exact (hc hI).2 ((TwoSidedIdeal.one_mem_iff I).mp h1I)
  obtain ⟨M, hle, hM⟩ := zorn_le_nonempty₀ S hb N ⟨le_rfl, hN⟩
  refine ⟨M, ⟨hM.prop.2, ?_⟩, hle⟩
  intro K hk
  by_contra hne
  exact hk.not_ge (hM.le_of_ge ⟨hle.trans hk.le, hne⟩ hk.le)

lemma omaSimple {A : Type*} [Ring A] (M : TwoSidedIdeal A) (hM : IsCoatom M) :
    IsSimpleRing M.ringCon.Quotient := by
  let q := M.ringCon.mk'
  have hq : Function.Surjective q := M.ringCon.mk'_surjective
  have hker : TwoSidedIdeal.ker q = M := TwoSidedIdeal.ker_ringCon_mk' M
  have hn : (1 : M.ringCon.Quotient) ≠ 0 := by
    intro h
    apply hM.ne_top
    rw [← TwoSidedIdeal.one_mem_iff, ← hker, TwoSidedIdeal.mem_ker, map_one, h]
  letI : Nontrivial M.ringCon.Quotient := ⟨⟨1, 0, hn⟩⟩
  apply IsSimpleRing.mk
  apply IsSimpleOrder.of_forall_eq_top
  intro J hJ
  have hle : M ≤ J.comap q := by
    intro a ha
    have ha' : a ∈ TwoSidedIdeal.ker q := by rw [hker]; exact ha
    rw [TwoSidedIdeal.mem_comap, (TwoSidedIdeal.mem_ker q).mp ha']
    exact J.zero_mem
  rcases hM.le_iff.mp hle with H | H
  · rw [← TwoSidedIdeal.one_mem_iff] at H ⊢
    simpa [TwoSidedIdeal.mem_comap] using H
  · exfalso
    apply hJ
    apply le_antisymm _ bot_le
    intro b hb
    obtain ⟨a, rfl⟩ := hq b
    have ha : a ∈ J.comap q := hb
    rw [H, ← hker] at ha
    rw [TwoSidedIdeal.mem_bot]
    exact (TwoSidedIdeal.mem_ker q).mp ha

lemma omaSeparate {F B : Type*} [Field F] [Ring B] [Algebra F B] [IsSimpleRing B]
    (r : B →ₗ[F] F) (hr : r 1 = 1) (z : B) (hz : ∀ c d : B, r (c * z * d) = 0) : z = 0 := by
  by_contra hne
  have hI : TwoSidedIdeal.span ({z} : Set B) ≠ ⊥ := by
    intro hbot
    have hz' : z ∈ TwoSidedIdeal.span ({z} : Set B) := TwoSidedIdeal.subset_span (Set.mem_singleton z)
    rw [hbot, TwoSidedIdeal.mem_bot] at hz'
    exact hne hz'
  have hmem := IsSimpleRing.one_mem_of_ne_bot _ hI
  have H (w : B) (hw : w ∈ TwoSidedIdeal.span ({z} : Set B)) : ∀ c d : B, r (c * w * d) = 0 := by
    induction hw using TwoSidedIdeal.span_induction with
    | mem w hw => simpa only [Set.mem_singleton_iff.mp hw] using hz
    | zero => simp
    | add x y hx hy ihx ihy => intro c d; simp [mul_add, add_mul, ihx, ihy]
    | neg x hx ih => intro c d; simp [ih]
    | left_absorb a x hx ih => intro c d; simpa only [mul_assoc] using ih (c * a) d
    | right_absorb b x hx ih => intro c d; simpa only [mul_assoc] using ih c (b * d)
  have hh := H 1 hmem 1 1
  simp [hr] at hh

lemma omaNonvanish {F B : Type*} [Field F] [Ring B] [Algebra F B] [IsSimpleRing B]
    {n : ℕ} (x y : Fin n → B) (h1 : (∑ i, x i * y i) = 1)
    (r : B →ₗ[F] F) (hr : r 1 = 1)
    (h : ∀ c d : B, (∑ i, r (c * y i * d) • x i) = 0) : False := by
  classical
  let V := Submodule.span F (Set.range x)
  let x' (i : Fin n) : V := ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  letI : FiniteDimensional F V := FiniteDimensional.span_of_finite F (Set.finite_range x)
  let b := Module.finBasis F V
  have hx (i : Fin n) : (∑ j, b.coord j (x' i) • (b j : B)) = x i := by
    have hh := congrArg V.subtype (b.sum_repr (x' i))
    simpa only [map_sum, map_smul, Module.Basis.coord_apply, Submodule.subtype_apply] using hh
  have h' (c d : B) : (∑ i, r (c * y i * d) • x' i) = 0 := by
    apply Subtype.ext
    simpa [Submodule.coe_sum, x'] using h c d
  have hy (j : Fin (Module.finrank F V)) : (∑ i, b.coord j (x' i) • y i) = 0 := by
    apply omaSeparate r hr
    intro c d
    have he := congrArg (b.coord j) (h' c d)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at he
    simpa [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum,
      map_smul, smul_eq_mul, mul_comm] using he
  have H : (1 : B) = 0 := calc
    1 = ∑ i, x i * y i := h1.symm
    _ = ∑ i, ∑ j, b.coord j (x' i) • ((b j : B) * y i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hx i, Finset.sum_mul]
      simp only [smul_mul_assoc]
    _ = ∑ j, (b j : B) * ∑ i, b.coord j (x' i) • y i := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    _ = 0 := by simp only [hy, mul_zero, Finset.sum_const_zero]
  exact one_ne_zero H

section
variable {A : Type*} [Ring A]

def omaRho {n : ℕ} (x y : Fin n → A)
    (hc : ∀ b : A, (∑ i, x i * b * y i) ∈ Subring.center A) : A →ₗ[omaC A] omaC A where
  toFun b := ⟨∑ i, x i * b * y i, hc b⟩
  map_add' a b := by
    apply Subtype.ext
    simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z a := by
    apply Subtype.ext
    change (∑ i, x i * ((z : A) * a) * y i) = (z : A) * ∑ i, x i * a * y i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc (x i) (z : A), Subring.mem_center_iff.mp z.property (x i)]
    simp only [mul_assoc]

@[simp] lemma omaRho_coe {n : ℕ} (x y : Fin n → A) (hc) (a : A) :
    (omaRho x y hc a : A) = ∑ i, x i * a * y i := rfl

lemma omaRho_one {n : ℕ} {x y : Fin n → A} (hc) (h : (∑ i, x i * y i) = 1) :
    omaRho x y hc 1 = 1 := by
  apply Subtype.ext
  simpa only [omaRho_coe, mul_one, Subring.coe_one] using h

lemma omaMembership {n : ℕ} (x y : Fin n → A) (hc)
    (I : TwoSidedIdeal (omaE A)) (he : (∑ i, x i ⊗ₜ[omaC A] op (y i)) ∈ I)
    (c d : A) : ((∑ i, omaRho x y hc (c * y i * d) • x i) ⊗ₜ[omaC A] (1 : Aᵐᵒᵖ)) ∈ I := by
  let C := omaC A
  let t : omaE A := ∑ i, x i ⊗ₜ[C] op (y i)
  have hm : (∑ j, ((1 : A) ⊗ₜ[C] op (d * y j)) * t * ((1 : A) ⊗ₜ[C] op (x j * c))) ∈ I := by
    apply I.asIdeal.sum_mem
    intro j hj
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ he)
  convert hm using 1
  simp only [t, TensorProduct.sum_tmul, Finset.mul_sum, Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← op_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← TensorProduct.tmul_sum, TensorProduct.smul_tmul]
  congr 1
  rw [Algebra.smul_def, mul_one, MulOpposite.algebraMap_apply]
  change op (↑(omaRho x y hc (c * y i * d)) : A) = _
  rw [omaRho_coe]
  change (opAddEquiv : A ≃+ Aᵐᵒᵖ) (∑ j, x j * (c * y i * d) * y j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mul_assoc]
  rfl

lemma omaFull {n : ℕ} (x y : Fin n → A)
    (hc : ∀ b : A, (∑ i, x i * b * y i) ∈ Subring.center A)
    (h1 : (∑ i, x i * y i) = 1) :
    TwoSidedIdeal.span ({∑ i, x i ⊗ₜ[omaC A] op (y i)} : Set (omaE A)) = ⊤ := by
  classical
  let C := omaC A
  let e : omaE A := ∑ i, x i ⊗ₜ[C] op (y i)
  let I := TwoSidedIdeal.span ({e} : Set (omaE A))
  change I = ⊤
  by_contra hI
  let l : A →ₐ[C] omaE A := Algebra.TensorProduct.includeLeft
  let N := I.comap l
  have hN : N ≠ ⊤ := by
    intro hn
    apply hI
    apply (TwoSidedIdeal.one_mem_iff I).mp
    have hh : l 1 ∈ I := (TwoSidedIdeal.mem_comap l).mp ((TwoSidedIdeal.one_mem_iff N).mpr hn)
    simpa only [map_one] using hh
  obtain ⟨M, hM, hNM⟩ := omaMax N hN
  let B := M.ringCon.Quotient
  let q : A →+* B := M.ringCon.mk'
  have hq : Function.Surjective q := M.ringCon.mk'_surjective
  have hker : TwoSidedIdeal.ker q = M := TwoSidedIdeal.ker_ringCon_mk' M
  letI : IsSimpleRing B := omaSimple M hM
  let F := omaC B
  letI : Field F := (IsSimpleRing.isField_center B).toField
  let X (i : Fin n) := q (x i)
  let Y (i : Fin n) := q (y i)
  have hXY1 : (∑ i, X i * Y i) = 1 := by
    simpa only [map_sum, map_mul, map_one, X, Y] using congrArg q h1
  have hcB (b : B) : (∑ i, X i * b * Y i) ∈ Subring.center B := by
    obtain ⟨a, rfl⟩ := hq b
    have hf : (∑ i, X i * q a * Y i) = q (∑ i, x i * a * y i) := by simp [X,Y,map_sum]
    rw [hf, Subring.mem_center_iff]
    intro w
    obtain ⟨t, rfl⟩ := hq w
    simpa only [map_mul] using congrArg q (Subring.mem_center_iff.mp (hc a) t)
  let r : B →ₗ[F] F := omaRho X Y hcB
  have hr : r 1 = 1 := omaRho_one hcB hXY1
  apply omaNonvanish X Y hXY1 r hr
  intro c d
  obtain ⟨a, rfl⟩ := hq c
  obtain ⟨b, rfl⟩ := hq d
  have he : e ∈ I := TwoSidedIdeal.subset_span (Set.mem_singleton e)
  have hIN : (∑ i, omaRho x y hc (a * y i * b) • x i) ∈ N := by
    apply (TwoSidedIdeal.mem_comap l).mpr
    exact omaMembership x y hc I he a b
  have hm := hNM hIN
  have hzero : q (∑ i, omaRho x y hc (a * y i * b) • x i) = 0 := by
    apply (TwoSidedIdeal.mem_ker q).mp
    rw [hker]
    exact hm
  rw [map_sum] at hzero
  convert hzero using 1
  apply Finset.sum_congr rfl
  intro i hi
  change (∑ j, X j * (q a * Y i * q b) * Y j) * X i =
    q ((↑(omaRho x y hc (a * y i * b)) : A) * x i)
  simp only [omaRho_coe, map_mul, map_sum, X, Y]

lemma omaDual {n : ℕ} (x y : Fin n → A)
    (hc : ∀ b : A, (∑ i, x i * b * y i) ∈ Subring.center A)
    (hfull : TwoSidedIdeal.span ({∑ i, x i ⊗ₜ[omaC A] op (y i)} : Set (omaE A)) = ⊤) :
    ∃ (m : ℕ) (v : Fin m → A) (φ : Fin m → (A →ₗ[omaC A] omaC A)),
      ∀ a : A, (∑ j, φ j a • v j) = a := by
  let C := omaC A
  let E := omaE A
  let e : E := ∑ i, x i ⊗ₜ[C] op (y i)
  let P := AlgHom.mulLeftRight C A
  have hmem : (1 : E) ∈ TwoSidedIdeal.span ({e} : Set E) :=
    (TwoSidedIdeal.one_mem_iff _).mpr hfull
  have H (t : E) (ht : t ∈ TwoSidedIdeal.span ({e} : Set E)) :
      ∃ (m : ℕ) (v : Fin m → A) (φ : Fin m → (A →ₗ[C] C)),
        ∀ a : A, (∑ j, φ j a • v j) = P t a := by
    induction ht using TwoSidedIdeal.span_induction with
    | mem t ht =>
      rw [Set.mem_singleton_iff] at ht
      subst t
      refine ⟨1, fun _ => 1, fun _ => omaRho x y hc, ?_⟩
      intro a
      change (∑ j : Fin 1, omaRho x y hc a • (1 : A)) = P e a
      simp [P, e, Algebra.smul_def, AlgHom.mulLeftRight_apply, LinearMap.sum_apply]
      exact omaRho_coe x y hc a
    | zero =>
      exact ⟨0, Fin.elim0, Fin.elim0, fun a => by simp⟩
    | add t u ht hu iht ihu =>
      obtain ⟨m, v, f, hf⟩ := iht
      obtain ⟨l, w, g, hg⟩ := ihu
      refine ⟨m+l, Fin.addCases v w, Fin.addCases f g, ?_⟩
      intro a
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, hf, hg, map_add, LinearMap.add_apply]
    | neg t ht iht =>
      obtain ⟨m, v, f, hf⟩ := iht
      refine ⟨m, fun j => -v j, f, ?_⟩
      intro a
      simp only [smul_neg, Finset.sum_neg_distrib, hf, map_neg, LinearMap.neg_apply]
    | left_absorb u t ht iht =>
      obtain ⟨m, v, f, hf⟩ := iht
      refine ⟨m, fun j => P u (v j), f, ?_⟩
      intro a
      simpa only [map_sum, map_smul, map_mul, Module.End.mul_apply] using congrArg (P u) (hf a)
    | right_absorb u t ht iht =>
      obtain ⟨m, v, f, hf⟩ := iht
      refine ⟨m, v, fun j => (f j).comp (P u), ?_⟩
      intro a
      simpa only [LinearMap.comp_apply, map_mul, Module.End.mul_apply] using hf (P u a)
  obtain ⟨m,v,φ,hφ⟩ := H 1 hmem
  exact ⟨m,v,φ,fun a => by simpa using hφ a⟩
end

section
variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

lemma omaSplit {n : ℕ} {x y : Fin n → A}
    (h : IsSeparabilityIdempotent k A (∑ i, x i ⊗ₜ[k] op (y i))) :
    (∑ i, x i * y i) = 1 ∧
    ∀ a : A, (∑ i, (a * x i) ⊗ₜ[k] op (y i)) = ∑ i, x i ⊗ₜ[k] op (y i * a) := by
  constructor
  · simpa [map_sum, AlgHom.mulLeftRight_apply, LinearMap.sum_apply] using h.1
  · intro a
    simpa [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul] using h.2 a

lemma omaCentral {n : ℕ} {x y : Fin n → A}
    (h : ∀ a : A, (∑ i, (a * x i) ⊗ₜ[k] op (y i)) = ∑ i, x i ⊗ₜ[k] op (y i * a))
    (b : A) : (∑ i, x i * b * y i) ∈ Subalgebra.center k A := by
  rw [Subalgebra.mem_center_iff]
  intro a
  have h' := congrArg (fun t => AlgHom.mulLeftRight k A t b) (h a)
  simpa [map_sum, AlgHom.mulLeftRight_apply, LinearMap.sum_apply, Finset.mul_sum,
    Finset.sum_mul, mul_assoc] using h'

lemma omaOutput {n m : ℕ} {x y : Fin n → A}
    (h : ∀ a : A, (∑ i, (a * x i) ⊗ₜ[k] op (y i)) = ∑ i, x i ⊗ₜ[k] op (y i * a))
    (h1 : (∑ i, x i * y i) = 1) (r : A →ₗ[omaZ k A] omaZ k A) (hr : r 1 = 1)
    (v : Fin m → A) (φ : Fin m → (A →ₗ[omaZ k A] omaZ k A))
    (hv : ∀ a : A, (∑ j, φ j a • v j) = a) :
    IsSeparabilityIdempotent k (omaZ k A)
      (∑ i, ∑ j, φ j (x i) ⊗ₜ[k] op (r (v j * y i))) := by
  constructor
  · simp only [map_sum, LinearMap.sum_apply, AlgHom.mulLeftRight_apply, mul_one, unop_op]
    calc
      (∑ i, ∑ j, φ j (x i) * r (v j * y i)) = ∑ i, r (x i * y i) := by
        apply Finset.sum_congr rfl
        intro i hi
        conv_rhs => rw [← hv (x i), Finset.sum_mul, map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        change φ j (x i) • r (v j * y i) = r ((φ j (x i) • v j) * y i)
        rw [smul_mul_assoc, map_smul]
      _ = 1 := by rw [← map_sum, h1, hr]
  · intro z
    have hh (j : Fin m) :
        (∑ i, (z * φ j (x i)) ⊗ₜ[k] op (r (v j * y i))) =
          ∑ i, φ j (x i) ⊗ₜ[k] op (r (v j * y i) * z) := by
      let f := (φ j).restrictScalars k
      let g : A →ₗ[k] omaZ k A := (r.restrictScalars k).comp (LinearMap.mul k A (v j))
      let F := TensorProduct.map f ((opLinearEquiv k).toLinearMap.comp (g.comp (opLinearEquiv k).symm.toLinearMap))
      have h' := congrArg F (h (z : A))
      simp only [map_sum, F, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe] at h'
      have hf (a : A) : f ((z : A) * a) = z * φ j a := (φ j).map_smul z a
      have hp (a : A) : (opLinearEquiv k) (g ((opLinearEquiv k).symm (op a))) = op (r (v j * a)) := rfl
      have hg (a : A) : r (v j * (a * (z : A))) = r (v j * a) * z := by
        rw [Subalgebra.mem_center_iff.mp z.property a, ← mul_assoc,
          Subalgebra.mem_center_iff.mp z.property (v j), mul_assoc]
        exact ((r.map_smul z (v j * a))).trans (mul_comm _ _)
      simpa only [hf, hp, hg, f, LinearMap.restrictScalars_apply] using h'
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => hh j)
end

theorem OMA.solution : type_of% @OMA.S_mo_415222.main := by
  intro k A _ _ _ e he n x y hxy
  rw [hxy] at he
  obtain ⟨h1, h⟩ := omaSplit he
  have hc := omaCentral h
  have hc' : ∀ b : A, (∑ i, x i * b * y i) ∈ Subring.center A := hc
  obtain ⟨m, v, φ, hv⟩ := omaDual x y hc' (omaFull x y hc' h1)
  exact ⟨hc, m, v, φ, hv, omaOutput h h1 (omaRho x y hc') (omaRho_one hc' h1) v φ hv⟩