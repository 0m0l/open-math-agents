import OMAStatements.S_mo_324707

namespace OMA.S_mo_324707

open scoped TensorProduct DirectSum
open Coalgebra TensorProduct

variable {K A B C : Type*} [CommRing K]
variable [Ring A] [Algebra K A] [Coalgebra K A]
variable [Ring B] [Algebra K B] [Coalgebra K B]
variable [Ring C] [Algebra K C] [Coalgebra K C]
variable {G : ℕ → Submodule K A} {H : ℕ → Submodule K B} {J : ℕ → Submodule K C}
variable [GradedAlgebra G] [GradedAlgebra H] [GradedAlgebra J]

private def piece {A : Type*} [AddCommGroup A] [Module K A]
    (G : ℕ → Submodule K A) [DirectSum.Decomposition G] (n : ℕ) : A →ₗ[K] G n :=
  (DirectSum.component K ℕ (G ·) n).comp (DirectSum.decomposeLinearEquiv G).toLinearMap

omit [Coalgebra K A] in
private lemma piece_same (n : ℕ) (a : G n) : piece G n a = a := by
  simp [piece]

omit [Coalgebra K A] in
private lemma piece_other {j k : ℕ} (h : k ≠ j) (a : G k) :
    piece G j a = 0 := by
  simp [piece, h, DirectSum.component.of]

omit [Coalgebra K A] in
private lemma proj_same (n : ℕ) (a : G n) : GradedAlgebra.proj G n a = a := by
  exact DirectSum.decompose_of_mem_same G a.property

omit [Coalgebra K A] in
private lemma proj_other {j k : ℕ} (h : k ≠ j) (a : G k) :
    GradedAlgebra.proj G j a = 0 := by
  exact DirectSum.decompose_of_mem_ne G a.property h

private lemma counit_scalar (hA : ConnectedHopf G) (k : K) :
    counit (algebraMap K A k) = k := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hA.counit_one, smul_eq_mul, mul_one]

omit [GradedAlgebra H] [GradedAlgebra J] in
private lemma quotient_on_image (hA : ConnectedHopf G) (i : HopfHom G H)
    (p : HopfHom H J) (hq : IsQuotient i.toAlgHom p.toAlgHom) :
    p.toAlgHom.toLinearMap.comp i.toAlgHom.toLinearMap =
      (Algebra.linearMap K C).comp (counit (A := A)) := by
  ext a
  have hz : a - algebraMap K A (counit a) ∈ LinearMap.ker (counit (R := K)) := by
    simp [counit_scalar hA]
  have h : i.toAlgHom (a - algebraMap K A (counit a)) ∈
      LinearMap.ker p.toAlgHom.toLinearMap := by
    rw [hq]
    apply Submodule.subset_span
    exact ⟨_, 1, hz, by rw [mul_one]⟩
  change p.toAlgHom (i.toAlgHom a) = algebraMap K C (counit a)
  exact sub_eq_zero.mp (by
    simpa only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, AlgHom.commutes] using h)

omit [GradedAlgebra G] [GradedAlgebra H] [GradedAlgebra J] in
private lemma right_coaction_i (i : HopfHom G H) (p : HopfHom H J)
    (hq : p.toAlgHom.toLinearMap.comp i.toAlgHom.toLinearMap =
      (Algebra.linearMap K C).comp (counit (A := A))) (a : A) :
    rightCoaction p.toAlgHom (i.toAlgHom a) = i.toAlgHom a ⊗ₜ[K] (1 : C) := by
  rw [rightCoaction, LinearMap.comp_apply, i.comul_eq, LinearMap.lTensor_def, map_map,
    LinearMap.id_comp, hq]
  rw [show i.toAlgHom.toLinearMap =
      i.toAlgHom.toLinearMap.comp LinearMap.id from (LinearMap.comp_id _).symm,
    map_comp, LinearMap.comp_apply, ← LinearMap.lTensor_def, lTensor_counit_comul]
  simp

omit [GradedAlgebra G] [GradedAlgebra H] [GradedAlgebra J] in
private lemma left_coaction_i (i : HopfHom G H) (p : HopfHom H J)
    (hq : p.toAlgHom.toLinearMap.comp i.toAlgHom.toLinearMap =
      (Algebra.linearMap K C).comp (counit (A := A))) (a : A) :
    leftCoaction p.toAlgHom (i.toAlgHom a) = (1 : C) ⊗ₜ[K] i.toAlgHom a := by
  rw [leftCoaction, LinearMap.comp_apply, i.comul_eq, LinearMap.rTensor_def, map_map,
    LinearMap.id_comp, hq]
  rw [show i.toAlgHom.toLinearMap =
      i.toAlgHom.toLinearMap.comp LinearMap.id from (LinearMap.comp_id _).symm,
    map_comp, LinearMap.comp_apply, ← LinearMap.rTensor_def, rTensor_counit_comul]
  simp

/-- Tensoring a graded algebra map with the identity preserves the signed multiplication. -/
private noncomputable def signedRight (p : HopfHom H J) :
    GradedTensorProduct K H H →ₐ[K] GradedTensorProduct K H J :=
  GradedTensorProduct.lift H H (GradedTensorProduct.includeLeft H J)
    ((GradedTensorProduct.includeRight H J).comp p.toAlgHom) (by
      intro j k a b
      let pb : J k := ⟨p.toAlgHom b, p.degree _ _ b.property⟩
      change (a : B) ᵍ⊗ₜ[K] (1 : C) * (1 : B) ᵍ⊗ₜ[K] (pb : C) =
        (-1 : ℤˣ) ^ (k * j) • ((1 : B) ᵍ⊗ₜ[K] (pb : C) * (a : B) ᵍ⊗ₜ[K] (1 : C))
      rw [GradedTensorProduct.tmul_one_mul_one_tmul, GradedTensorProduct.tmul_coe_mul_coe_tmul]
      simp only [one_mul, mul_one, smul_smul, Int.units_mul_self, one_smul])

private lemma signedRight_eq (p : HopfHom H J) (t : B ⊗[K] B) :
    signedRight p (GradedTensorProduct.of K H H t) =
      GradedTensorProduct.of K H J (p.toAlgHom.toLinearMap.lTensor B t) := by
  suffices (signedRight p).toLinearMap.comp (GradedTensorProduct.of K H H).toLinearMap =
      (GradedTensorProduct.of K H J).toLinearMap.comp (p.toAlgHom.toLinearMap.lTensor B) from
    LinearMap.congr_fun this t
  apply TensorProduct.ext'
  intro b b'
  change signedRight p (b ᵍ⊗ₜ[K] b') = b ᵍ⊗ₜ[K] p.toAlgHom b'
  rw [signedRight, GradedTensorProduct.lift_tmul]
  exact GradedTensorProduct.tmul_one_mul_one_tmul H J b (p.toAlgHom b')

omit [Coalgebra K B] [Coalgebra K C] in
private lemma signed_left_mul (b : B) (t : B ⊗[K] C) :
    (b ᵍ⊗ₜ[K] (1 : C)) * GradedTensorProduct.of K H J t =
      GradedTensorProduct.of K H J ((LinearMap.mulLeft K b).rTensor C t) := by
  let L := (LinearMap.mulLeft K (b ᵍ⊗ₜ[K] (1 : C))).comp
    (GradedTensorProduct.of K H J).toLinearMap
  let R := (GradedTensorProduct.of K H J).toLinearMap.comp ((LinearMap.mulLeft K b).rTensor C)
  suffices L = R from LinearMap.congr_fun this t
  apply TensorProduct.ext'
  intro b' c
  let F := (TensorProduct.mk K B C).flip c
  suffices L.comp F = R.comp F from LinearMap.congr_fun this b'
  apply DirectSum.decompose_lhom_ext H
  intro k
  ext a : 1
  exact GradedTensorProduct.tmul_one_mul_coe_tmul H J b a c

omit [GradedAlgebra G] in
private lemma right_coaction_mul (hB : ConnectedHopf H) (i : HopfHom G H) (p : HopfHom H J)
    (hi : ∀ a, rightCoaction p.toAlgHom (i.toAlgHom a) = i.toAlgHom a ⊗ₜ[K] (1 : C))
    (a : A) (b : B) :
    rightCoaction p.toAlgHom (i.toAlgHom a * b) =
      (LinearMap.mulLeft K (i.toAlgHom a)).rTensor C (rightCoaction p.toAlgHom b) := by
  apply (GradedTensorProduct.of K H J).injective
  change _ = GradedTensorProduct.of K H J _
  calc
    GradedTensorProduct.of K H J (rightCoaction p.toAlgHom (i.toAlgHom a * b)) =
        signedRight p (GradedTensorProduct.of K H H (comul (i.toAlgHom a * b))) :=
      (signedRight_eq p _).symm
    _ = GradedTensorProduct.of K H J (rightCoaction p.toAlgHom (i.toAlgHom a)) *
        GradedTensorProduct.of K H J (rightCoaction p.toAlgHom b) := by
      rw [hB.comul_mul, map_mul, signedRight_eq, signedRight_eq]
      rfl
    _ = _ := by rw [hi]; exact signed_left_mul (H := H) (J := J) _ _

private lemma coaction_piece_above (hB : ConnectedHopf H) (p : HopfHom H J)
    {j n : ℕ} (hj : n < j) (b : H n) :
    (piece J j).lTensor B (rightCoaction p.toAlgHom b) = 0 := by
  let F := (piece J j).lTensor B ∘ₗ p.toAlgHom.toLinearMap.lTensor B
  change F (comul (b : B)) = 0
  have hh : tensorDegree H n ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, v, huv, a, c, rfl⟩
    have hne : v ≠ j := by omega
    have hc : p.toAlgHom c ∈ J v := p.degree _ _ c.property
    have hp := piece_other hne (⟨p.toAlgHom c, hc⟩ : J v)
    change F ((a : B) ⊗ₜ[K] (c : B)) = 0
    simp only [F, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, hp, tmul_zero]
  exact hh (hB.comul_degree b)

private lemma coaction_piece_edge (hB : ConnectedHopf H) (p : HopfHom H J)
    (n : ℕ) (b : H n) :
    (piece J n).lTensor B (rightCoaction p.toAlgHom b) =
      (1 : B) ⊗ₜ[K] piece J n (p.toAlgHom b) := by
  let F := (piece J n).lTensor B ∘ₗ p.toAlgHom.toLinearMap.lTensor B
  let L := (Algebra.linearMap K B).comp (counit (R := K) (A := B))
  let F' := F ∘ₗ L.rTensor B
  have hh : tensorDegree H n ≤ LinearMap.ker (F - F') := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, v, huv, a, c, rfl⟩
    change F ((a : B) ⊗ₜ[K] (c : B)) - F' ((a : B) ⊗ₜ[K] (c : B)) = 0
    simp only [sub_eq_zero, F', F,
      LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    by_cases hv : v = n
    · have hu : u = 0 := by omega
      subst u
      rw [show L a = (a : B) from hB.degree_zero a]
    · have hc : p.toAlgHom c ∈ J v := p.degree _ _ c.property
      have hp := piece_other hv (⟨p.toAlgHom c, hc⟩ : J v)
      rw [show piece J n (p.toAlgHom c) = 0 from hp, tmul_zero, tmul_zero]
  have hh' : F (comul (b : B)) = F' (comul (b : B)) := sub_eq_zero.mp (hh (hB.comul_degree b))
  change F (comul (b : B)) = _
  rw [hh']
  have hL : L.rTensor B (comul (b : B)) = (1 : B) ⊗ₜ[K] (b : B) := by
    dsimp only [L]
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply, rTensor_counit_comul]
    simp
  change F (L.rTensor B (comul (b : B))) = _
  rw [hL]
  rfl


private def mulSection (i : A →ₐ[K] B) (s : C →ₗ[K] B) : A ⊗[K] C →ₗ[K] B :=
  (LinearMap.mul' K B).comp (TensorProduct.map i.toLinearMap s)

omit [Coalgebra K A] [Coalgebra K B] [Coalgebra K C] in
private lemma mulSection_tmul (i : A →ₐ[K] B) (s : C →ₗ[K] B) (a : A) (c : C) :
    mulSection i s (a ⊗ₜ[K] c) = i a * s c :=
  rfl

omit [Coalgebra K A] [Coalgebra K B] [Coalgebra K C] in
private lemma left_mul_mem_range (i : A →ₐ[K] B) (s : C →ₗ[K] B) (a : A) (b : B)
    (hb : b ∈ LinearMap.range (mulSection i s)) :
    i a * b ∈ LinearMap.range (mulSection i s) := by
  obtain ⟨t, rfl⟩ := hb
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a' c =>
    refine ⟨(a * a') ⊗ₜ[K] c, ?_⟩
    simp only [mulSection_tmul, map_mul, mul_assoc]
  | add t u ht hu =>
    rw [map_add, mul_add]
    exact Submodule.add_mem _ ht hu

/-- In degree `n`, the augmentation ideal is generated by positive-degree factors
multiplying elements of degrees strictly below `n`. -/
private lemma project_augmentation (hA : ConnectedHopf G) (i : HopfHom G H)
    (P : Submodule K B) (hP : ∀ a b, b ∈ P → i.toAlgHom a * b ∈ P)
    (n : ℕ) (lower : ∀ m < n, ∀ b ∈ H m, b ∈ P) {x : B}
    (hx : x ∈ rightAugIdeal i.toAlgHom) : GradedAlgebra.proj H n x ∈ P := by
  let e := LinearMap.id - (Algebra.linearMap K A).comp (counit (R := K))
  have hh : ∀ a : A, ∀ b : B, GradedAlgebra.proj H n (i.toAlgHom (e a) * b) ∈ P := by
    refine DirectSum.Decomposition.inductionOn G (motive := fun a =>
      ∀ b : B, GradedAlgebra.proj H n (i.toAlgHom (e a) * b) ∈ P) ?_ ?_ ?_
    · intro b
      simp
    · intro j a
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have he : e a = 0 := sub_eq_zero.mpr (hA.degree_zero a).symm
        intro b
        simp [he]
      · have he : e a = a := by
          change (a : A) - algebraMap K A (counit (a : A)) = a
          rw [hA.counit_positive hj a, map_zero, sub_zero]
        simp only [he]
        refine DirectSum.Decomposition.inductionOn H (motive := fun b =>
          GradedAlgebra.proj H n (i.toAlgHom a * b) ∈ P) ?_ ?_ ?_
        · simp
        · intro k b
          have hab : i.toAlgHom a * b ∈ H (j + k) :=
            SetLike.mul_mem_graded (i.degree _ _ a.property) b.property
          by_cases heq : j + k = n
          · rw [← heq, proj_same (j + k) ⟨_, hab⟩]
            exact hP _ _ (lower k (by omega) b b.property)
          · rw [show GradedAlgebra.proj H n (i.toAlgHom a * b) = 0 from
              proj_other heq ⟨_, hab⟩]
            exact P.zero_mem
        · intro b b' hb hb'
          rw [mul_add, map_add]
          exact P.add_mem hb hb'
    · intro a a' ha ha' b
      rw [map_add, map_add, add_mul, map_add]
      exact P.add_mem (ha b) (ha' b)
  have hle : rightAugIdeal i.toAlgHom ≤ P.comap (GradedAlgebra.proj H n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, ha, rfl⟩
    have he : e a = a := by
      change a - algebraMap K A (counit a) = a
      rw [ha, map_zero, sub_zero]
    change GradedAlgebra.proj H n (i.toAlgHom a * b) ∈ P
    simpa only [he] using hh a b
  exact hle hx

omit [GradedAlgebra J] in
private lemma mulSection_surjective (hA : ConnectedHopf G) (i : HopfHom G H)
    (p : HopfHom H J) (hq : IsQuotient i.toAlgHom p.toAlgHom)
    (s : C →ₗ[K] B) (hs : PreservesDegree J H s) (hps : Function.RightInverse s p.toAlgHom) :
    Function.Surjective (mulSection i.toAlgHom s) := by
  let P := LinearMap.range (mulSection i.toAlgHom s)
  have homogeneous : ∀ (n : ℕ) (b : H n), (b : B) ∈ P := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n lower =>
      intro b
      let c := p.toAlgHom b
      have hsc : s c ∈ H n := hs _ _ (p.degree _ _ b.property)
      have hh : (b : B) - s c ∈ H n := (H n).sub_mem b.property hsc
      have hker : (b : B) - s c ∈ rightAugIdeal i.toAlgHom := by
        rw [← hq]
        change p.toAlgHom ((b : B) - s c) = 0
        rw [map_sub, hps, sub_self]
      have hb : (b : B) - s c ∈ P := by
        have h := project_augmentation hA i P (left_mul_mem_range i.toAlgHom s) n
          (fun m hm b' hb' => lower m hm ⟨b', hb'⟩) hker
        rwa [proj_same n ⟨_, hh⟩] at h
      have hc : s c ∈ P := ⟨(1 : A) ⊗ₜ[K] c, by rw [mulSection_tmul, map_one, one_mul]⟩
      simpa only [sub_add_cancel] using P.add_mem hb hc
  exact DirectSum.Decomposition.inductionOn H P.zero_mem
    (fun b => homogeneous _ b) (fun _ _ hb hb' => P.add_mem hb hb')

/-- A maximal nonzero component of a finite sum survives any triangular family of
linear maps whose diagonal components are identities. -/
private lemma triangular_kernel {X : ℕ → Type*} [∀ j, AddCommGroup (X j)] [∀ j, Module K (X j)]
    {V : Type*} [AddCommGroup V] [Module K V]
    (M : (⨁ j, X j) →ₗ[K] V) (F : ∀ j, V →ₗ[K] X j)
    (edge : ∀ j (x : X j), F j (M (DirectSum.lof K ℕ X j x)) = x)
    (above : ∀ j k, k < j → ∀ x : X k, F j (M (DirectSum.lof K ℕ X k x)) = 0)
    (z : ⨁ j, X j) (hz : ∀ j, F j (M z) = 0) : z = 0 := by
  classical
  by_contra hne
  have hs : z.support.Nonempty := by
    by_contra hh
    apply hne
    apply DFinsupp.ext
    intro j
    exact DFinsupp.notMem_support_iff.mp (fun h => hh ⟨j, h⟩)
  let j := z.support.max' hs
  have hj : j ∈ z.support := Finset.max'_mem _ _
  have hlt (k : ℕ) (hk : k ∈ z.support) (hne : k ≠ j) : k < j :=
    lt_of_le_of_ne (Finset.le_max' _ _ hk) hne
  have expand : (∑ k ∈ z.support, DirectSum.lof K ℕ X k (z k)) = z := by
    simpa only [DirectSum.lof_eq_of] using DirectSum.sum_support_of z
  have hdiag : F j (M z) = z j := by
    conv_lhs => rw [← expand]
    simp only [map_sum]
    rw [Finset.sum_eq_single j (fun k hk hne => above j k (hlt k hk hne) (z k))
      (fun h => (h hj).elim), edge]
  exact (DFinsupp.mem_support_iff.mp hj) (hdiag.symm.trans (hz j))

/-- Project the right coaction onto degree `j` and retract its left factor. -/
private def coactionCoordinate (p : B →ₐ[K] C) (r : B →ₗ[K] A) (j : ℕ) :
    B →ₗ[K] A ⊗[K] J j :=
  (TensorProduct.map r (piece J j)).comp (rightCoaction p)

omit [GradedAlgebra G] in
private lemma coactionCoordinate_mul (hB : ConnectedHopf H) (i : HopfHom G H) (p : HopfHom H J)
    (hi : ∀ a, rightCoaction p.toAlgHom (i.toAlgHom a) = i.toAlgHom a ⊗ₜ[K] (1 : C))
    (r : B →ₗ[K] A) (j : ℕ) (a : A) (b : B) :
    coactionCoordinate (J := J) p.toAlgHom r j (i.toAlgHom a * b) =
      ((r.comp (LinearMap.mulLeft K (i.toAlgHom a))).rTensor (J j))
        ((piece J j).lTensor B (rightCoaction p.toAlgHom b)) := by
  simp only [coactionCoordinate, LinearMap.comp_apply, right_coaction_mul hB i p hi,
    LinearMap.lTensor_def, LinearMap.rTensor_def, map_map, LinearMap.comp_id, LinearMap.id_comp]

/-- A split retraction of the inclusion and the graded right coaction together
detect all elements of the middle algebra. -/
private lemma coaction_coordinates_separate (hA : ConnectedHopf G) (hB : ConnectedHopf H)
    (i : HopfHom G H) (p : HopfHom H J) (hq : IsQuotient i.toAlgHom p.toAlgHom)
    (r : B →ₗ[K] A) (hir : Function.LeftInverse r i.toAlgHom)
    (s : C →ₗ[K] B) (hs : PreservesDegree J H s) (hps : Function.RightInverse s p.toAlgHom)
    (b : B) (hb : ∀ j, coactionCoordinate (J := J) p.toAlgHom r j b = 0) : b = 0 := by
  let D : (A ⊗[K] C) ≃ₗ[K] (⨁ j, A ⊗[K] J j) :=
    (TensorProduct.congr (LinearEquiv.refl K A) (DirectSum.decomposeLinearEquiv J)).trans
      (TensorProduct.directSumRight K K A (fun j => ↥(J j)))
  let M := (mulSection i.toAlgHom s).comp D.symm.toLinearMap
  have hM : Function.Surjective M :=
    (mulSection_surjective hA i p hq s hs hps).comp D.symm.surjective
  obtain ⟨z, rfl⟩ := hM b
  let F := coactionCoordinate (J := J) p.toAlgHom r
  have hlof (j : ℕ) (a : A) (c : J j) :
      M (DirectSum.lof K ℕ (fun k => A ⊗[K] J k) j (a ⊗ₜ[K] c)) = i.toAlgHom a * s c := by
    change mulSection i.toAlgHom s (D.symm (DirectSum.lof K ℕ
      (fun k => A ⊗[K] J k) j (a ⊗ₜ[K] c))) = _
    simp [D, mulSection_tmul]
  have hact := right_coaction_i i p (quotient_on_image hA i p hq)
  have hzero : z = 0 := by
    apply triangular_kernel M F _ _ z hb
    · intro j
      suffices (F j).comp (M.comp (DirectSum.lof K ℕ _ j)) = LinearMap.id from
        LinearMap.congr_fun this
      apply TensorProduct.ext'
      intro a c
      change F j (M (DirectSum.lof K ℕ _ j (a ⊗ₜ[K] c))) = a ⊗ₜ[K] c
      rw [hlof]
      let sc : H j := ⟨s c, hs _ _ c.property⟩
      change coactionCoordinate p.toAlgHom r j (i.toAlgHom a * (sc : B)) = _
      rw [coactionCoordinate_mul hB i p hact, coaction_piece_edge hB p]
      simp only [sc, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one]
      rw [hir a, hps (c : C), piece_same]
    · intro j k hj
      suffices (F j).comp (M.comp (DirectSum.lof K ℕ _ k)) = 0 from
        LinearMap.congr_fun this
      apply TensorProduct.ext'
      intro a c
      change F j (M (DirectSum.lof K ℕ _ k (a ⊗ₜ[K] c))) = 0
      rw [hlof]
      let sc : H k := ⟨s c, hs _ _ c.property⟩
      change coactionCoordinate p.toAlgHom r j (i.toAlgHom a * (sc : B)) = _
      rw [coactionCoordinate_mul hB i p hact, coaction_piece_above hB p hj, map_zero]
  rw [hzero, map_zero]

private lemma cotensor_eq_range (hA : ConnectedHopf G) (hB : ConnectedHopf H)
    (i : HopfHom G H) (p : HopfHom H J) (hq : IsQuotient i.toAlgHom p.toAlgHom)
    (r : B →ₗ[K] A) (hir : Function.LeftInverse r i.toAlgHom)
    (s : C →ₗ[K] B) (hs : PreservesDegree J H s) (hps : Function.RightInverse s p.toAlgHom) :
    IsCotensor i.toAlgHom p.toAlgHom := by
  have hact := right_coaction_i i p (quotient_on_image hA i p hq)
  ext b
  change (∃ a, i.toAlgHom a = b) ↔ (rightCoaction p.toAlgHom b - b ⊗ₜ[K] (1 : C)) = 0
  rw [sub_eq_zero]
  constructor
  · rintro ⟨a, rfl⟩
    exact hact a
  · intro hb
    refine ⟨r b, Eq.symm (sub_eq_zero.mp ?_)⟩
    apply coaction_coordinates_separate hA hB i p hq r hir s hs hps
    intro j
    rw [map_sub, sub_eq_zero]
    simp only [coactionCoordinate, LinearMap.comp_apply, hb, hact, TensorProduct.map_tmul]
    rw [hir (r b)]

end OMA.S_mo_324707

open OMA.S_mo_324707

theorem OMA.solution : type_of% @OMA.S_mo_324707.main := by
  intro K A B C _ _ _ _ _ _ _ _ _ _ G H J _ _ _ hA hB _hC i p h
  obtain ⟨_, hq, hsplit⟩ := h
  have hsplit' := hsplit
  obtain ⟨⟨r, _, hir⟩, ⟨s, hs, hps⟩⟩ := hsplit'
  have hcot := cotensor_eq_range hA hB i p hq r hir s hs hps
  refine ⟨⟨hps.surjective, ?_⟩, hcot, hsplit⟩
  intro b hb
  rw [← hcot] at hb
  obtain ⟨a, rfl⟩ := hb
  exact left_coaction_i i p (quotient_on_image hA i p hq) a
