import OMAStatements.S_mo_284204

/-!
# Proof of isomorphism of twisted convolution algebras for a quasitriangular Hopf algebra

We construct the explicit algebra isomorphism `e : H^* ≃ₗ[k] H^*` given by
`e α h = α (h * u)`, where `u = ∑ S(R⁽²⁾) R⁽¹⁾` is the Drinfeld element of `(H, R)`.
Using `u * h = S²(h) * u`, `u` has left inverse `v = ∑ R⁽²⁾ S²(R⁽¹⁾)` (hence two-sided
inverse by finite dimensionality of `H` over `k`), `ε(u) = 1`, and `R * Δ(u) = R₂₁⁻¹ * (u ⊗ u)`.
-/

open scoped TensorProduct

namespace OMA.P_mo_284204

open OMA.S_mo_284204

section HopfPrelim

variable (k H : Type) [Field k] [Ring H] [HopfAlgebra k H]

private noncomputable abbrev S : H →ₗ[k] H :=
  HopfAlgebra.antipode k

private lemma comul_mul_eq (a b : H) :
    Coalgebra.comul (R := k) (a * b) =
      Coalgebra.comul (R := k) a * Coalgebra.comul (R := k) b :=
  (Bialgebra.comulAlgHom k H).map_mul a b

private lemma counit_mul_eq (a b : H) :
    Coalgebra.counit (R := k) (a * b) =
      Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) b :=
  (Bialgebra.counitAlgHom k H).map_mul a b

private lemma counit_one_eq :
    Coalgebra.counit (R := k) (1 : H) = 1 :=
  (Bialgebra.counitAlgHom k H).map_one

private lemma comul_one_eq :
    Coalgebra.comul (R := k) (1 : H) = 1 :=
  (Bialgebra.comulAlgHom k H).map_one

private lemma mul_S_lTensor_apply (h : H) :
    (LinearMap.mul' k H) (LinearMap.lTensor H (S k H) (Coalgebra.comul (R := k) h)) =
      Coalgebra.counit (R := k) h • (1 : H) := by
  have h1 := LinearMap.ext_iff.mp (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := H)) h
  simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] using h1

private lemma mul_S_rTensor_apply (h : H) :
    (LinearMap.mul' k H) (LinearMap.rTensor H (S k H) (Coalgebra.comul (R := k) h)) =
      Coalgebra.counit (R := k) h • (1 : H) := by
  have h1 := LinearMap.ext_iff.mp (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := H)) h
  simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] using h1

private lemma S_tensor_S_mul (x y : H ⊗[k] H) :
    TensorProduct.map (S k H) (S k H) (x * y) =
      TensorProduct.map (S k H) (S k H) y * TensorProduct.map (S k H) (S k H) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ b₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a₂ b₂ =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, HopfAlgebra.antipode_mul_antidistrib]
    | add p q hp hq => simp [mul_add, map_add, add_mul, hp, hq]
  | add p q hp hq => simp [add_mul, map_add, mul_add, hp, hq]

private lemma S_tensor_S_one :
    TensorProduct.map (S k H) (S k H) (1 : H ⊗[k] H) = 1 := by
  change TensorProduct.map (S k H) (S k H) (1 ⊗ₜ[k] 1) = 1 ⊗ₜ[k] 1
  simp [HopfAlgebra.antipode_one]

private noncomputable def conv2 (f g : H →ₗ[k] H ⊗[k] H) : H →ₗ[k] H ⊗[k] H :=
  (LinearMap.mul' k (H ⊗[k] H)).comp ((TensorProduct.map f g).comp (Coalgebra.comul (R := k)))

private noncomputable def unit2 : H →ₗ[k] H ⊗[k] H :=
  (Algebra.linearMap k (H ⊗[k] H)).comp (Coalgebra.counit (R := k))

private lemma mul'_assoc_tensor {A : Type} [Ring A] [Algebra k A] :
    (LinearMap.mul' k A).comp (LinearMap.lTensor A (LinearMap.mul' k A)) =
      ((LinearMap.mul' k A).comp (LinearMap.rTensor A (LinearMap.mul' k A))).comp
        (TensorProduct.assoc k A A A).symm.toLinearMap := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a bc =>
    induction bc using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [mul_assoc]
    | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma conv2_assoc (f g l : H →ₗ[k] H ⊗[k] H) :
    conv2 k H (conv2 k H f g) l = conv2 k H f (conv2 k H g l) := by
  unfold conv2
  have hco := Coalgebra.coassoc (R := k) (A := H)
  have hmap1 : TensorProduct.map ((LinearMap.mul' k (H ⊗[k] H)).comp (TensorProduct.map f g ∘ₗ Coalgebra.comul)) l =
      (LinearMap.rTensor (H ⊗[k] H) (LinearMap.mul' k (H ⊗[k] H))).comp
        ((TensorProduct.map (TensorProduct.map f g) l).comp
          (LinearMap.rTensor H (Coalgebra.comul (R := k)))) := by
    refine TensorProduct.ext' fun x y => ?_
    simp
  have hmap2 : TensorProduct.map f ((LinearMap.mul' k (H ⊗[k] H)).comp (TensorProduct.map g l ∘ₗ Coalgebra.comul)) =
      (LinearMap.lTensor (H ⊗[k] H) (LinearMap.mul' k (H ⊗[k] H))).comp
        ((TensorProduct.map f (TensorProduct.map g l)).comp
          (LinearMap.lTensor H (Coalgebra.comul (R := k)))) := by
    refine TensorProduct.ext' fun x y => ?_
    simp
  rw [hmap1, hmap2]
  have hassoc_map : (TensorProduct.assoc k (H ⊗[k] H) (H ⊗[k] H) (H ⊗[k] H)).toLinearMap.comp
      (TensorProduct.map (TensorProduct.map f g) l) =
      (TensorProduct.map f (TensorProduct.map g l)).comp
        (TensorProduct.assoc k H H H).toLinearMap := by
    refine TensorProduct.ext' fun xy z => ?_
    induction xy using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add a b ha hb => simp [TensorProduct.add_tmul, map_add, ha, hb]
  have hmul : (LinearMap.mul' k (H ⊗[k] H)).comp
      (LinearMap.lTensor (H ⊗[k] H) (LinearMap.mul' k (H ⊗[k] H))) =
      ((LinearMap.mul' k (H ⊗[k] H)).comp
        (LinearMap.rTensor (H ⊗[k] H) (LinearMap.mul' k (H ⊗[k] H)))).comp
        (TensorProduct.assoc k (H ⊗[k] H) (H ⊗[k] H) (H ⊗[k] H)).symm.toLinearMap :=
    mul'_assoc_tensor k
  calc
    (LinearMap.mul' k (H ⊗[k] H)).comp
        (((LinearMap.rTensor (H ⊗[k] H) (LinearMap.mul' k (H ⊗[k] H))).comp
          ((TensorProduct.map (TensorProduct.map f g) l).comp
            (LinearMap.rTensor H (Coalgebra.comul (R := k))))).comp (Coalgebra.comul (R := k)))
        = ((LinearMap.mul' k (H ⊗[k] H)).comp
            (LinearMap.rTensor (H ⊗[k] H) (LinearMap.mul' k (H ⊗[k] H)))).comp
            ((TensorProduct.map (TensorProduct.map f g) l).comp
              ((LinearMap.rTensor H (Coalgebra.comul (R := k))).comp (Coalgebra.comul (R := k)))) := by
          simp only [LinearMap.comp_assoc]
    _ = ((LinearMap.mul' k (H ⊗[k] H)).comp
            (LinearMap.lTensor (H ⊗[k] H) (LinearMap.mul' k (H ⊗[k] H)))).comp
            (((TensorProduct.assoc k (H ⊗[k] H) (H ⊗[k] H) (H ⊗[k] H)).toLinearMap.comp
              (TensorProduct.map (TensorProduct.map f g) l)).comp
              ((LinearMap.rTensor H (Coalgebra.comul (R := k))).comp (Coalgebra.comul (R := k)))) := by
          rw [hmul]
          ext h
          simp [LinearMap.comp_apply]
    _ = ((LinearMap.mul' k (H ⊗[k] H)).comp
            (LinearMap.lTensor (H ⊗[k] H) (LinearMap.mul' k (H ⊗[k] H)))).comp
            ((TensorProduct.map f (TensorProduct.map g l)).comp
              ((TensorProduct.assoc k H H H).toLinearMap.comp
                ((LinearMap.rTensor H (Coalgebra.comul (R := k))).comp (Coalgebra.comul (R := k))))) := by
          rw [hassoc_map]
          simp only [LinearMap.comp_assoc]
    _ = (LinearMap.mul' k (H ⊗[k] H)).comp
          (((LinearMap.lTensor (H ⊗[k] H) (LinearMap.mul' k (H ⊗[k] H))).comp
            ((TensorProduct.map f (TensorProduct.map g l)).comp
              (LinearMap.lTensor H (Coalgebra.comul (R := k))))).comp (Coalgebra.comul (R := k))) := by
          rw [hco]
          simp only [LinearMap.comp_assoc]

private lemma conv2_unit2_left (f : H →ₗ[k] H ⊗[k] H) :
    conv2 k H (unit2 k H) f = f := by
  ext h
  have hr : (LinearMap.rTensor H (Coalgebra.counit (R := k))) (Coalgebra.comul (R := k) h) = 1 ⊗ₜ[k] h :=
    Coalgebra.rTensor_counit_comul h
  have heq : conv2 k H (unit2 k H) f h =
      ((LinearMap.mul' k (H ⊗[k] H)).comp
        (TensorProduct.map (Algebra.linearMap k (H ⊗[k] H)) f))
          ((LinearMap.rTensor H (Coalgebra.counit (R := k))) (Coalgebra.comul (R := k) h)) := by
    unfold conv2 unit2
    simp only [LinearMap.comp_apply]
    congr 1
    induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [LinearMap.rTensor_tmul]
    | add x y hx hy =>
      simp only [map_add]
      rw [hx, hy]
  rw [heq, hr]
  simp [Algebra.algebraMap_eq_smul_one]

private lemma conv2_unit2_right (f : H →ₗ[k] H ⊗[k] H) :
    conv2 k H f (unit2 k H) = f := by
  ext h
  have hl : (LinearMap.lTensor H (Coalgebra.counit (R := k))) (Coalgebra.comul (R := k) h) = h ⊗ₜ[k] 1 :=
    Coalgebra.lTensor_counit_comul h
  have heq : conv2 k H f (unit2 k H) h =
      ((LinearMap.mul' k (H ⊗[k] H)).comp
        (TensorProduct.map f (Algebra.linearMap k (H ⊗[k] H))))
          ((LinearMap.lTensor H (Coalgebra.counit (R := k))) (Coalgebra.comul (R := k) h)) := by
    unfold conv2 unit2
    simp only [LinearMap.comp_apply]
    congr 1
    induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [LinearMap.lTensor_tmul]
    | add x y hx hy =>
      simp only [map_add]
      rw [hx, hy]
  rw [heq, hl]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Comultiplication interacts with antipode: `Δ(S h) = (S ⊗ S)(Δᵒᵖ h)`. -/
private lemma comul_antipode (h : H) :
    Coalgebra.comul (R := k) (S k H h) =
      TensorProduct.map (S k H) (S k H)
        (Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) h)) := by
  let c : H →ₗ[k] H ⊗[k] H := Coalgebra.comul (R := k)
  let k0 : H →ₗ[k] H ⊗[k] H := c.comp (S k H)
  let g : H →ₗ[k] H ⊗[k] H :=
    (TensorProduct.map (S k H) (S k H)).comp ((Algebra.TensorProduct.comm k H H).toLinearMap.comp c)
  have hck : conv2 k H c k0 = unit2 k H := by
    ext x
    have hmul_comp : conv2 k H c k0 x = c ((LinearMap.mul' k H) (LinearMap.lTensor H (S k H) (c x))) := by
      unfold conv2 k0
      simp only [LinearMap.comp_apply]
      induction c x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [c]
      | add p q hp hq => simp [map_add, hp, hq]
    rw [hmul_comp, mul_S_lTensor_apply]
    simp [c, unit2, Algebra.algebraMap_eq_smul_one]
  have hgc : conv2 k H g c = unit2 k H := by
    let mS : H ⊗[k] H →ₗ[k] H := (LinearMap.mul' k H).comp (LinearMap.rTensor H (S k H))
    let ϕ4 : (H ⊗[k] H) ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      ((TensorProduct.map mS mS).comp
        (TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap).comp
        (LinearMap.rTensor (H ⊗[k] H) (TensorProduct.comm k H H).toLinearMap)
    -- Reassociated form: H ⊗ ((H ⊗ H) ⊗ H) →ₗ[k] H ⊗ H sending a ⊗ ((b ⊗ c') ⊗ d) ↦ (S b * c') ⊗ (S a * d)
    let ψ4 : H ⊗[k] ((H ⊗[k] H) ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      (TensorProduct.comm k H H).toLinearMap.comp
        ((LinearMap.rTensor H mS).comp
          ((TensorProduct.assoc k H H H).symm.toLinearMap.comp
            ((LinearMap.lTensor H (TensorProduct.comm k H H).toLinearMap).comp
              (LinearMap.lTensor H (LinearMap.rTensor H mS)))))
    have hϕ_eq_ψ : ϕ4.comp ((TensorProduct.assoc k H H (H ⊗[k] H)).symm.toLinearMap.comp
        (LinearMap.lTensor H (TensorProduct.assoc k H H H).toLinearMap)) = ψ4 := by
      refine TensorProduct.ext' fun a bcd => ?_
      induction bcd using TensorProduct.induction_on with
      | zero => simp
      | tmul bc d =>
        induction bc using TensorProduct.induction_on with
        | zero => simp
        | tmul b c_ =>
          simp [ϕ4, ψ4, mS, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
        | add p q hp hq => simp [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hp, hq]
      | add p q hp hq => simp [TensorProduct.tmul_add, map_add, hp, hq]
    -- Show conv2 g c x = unit2 x
    ext x
    have hmul_phi : ∀ u v : H ⊗[k] H,
        (TensorProduct.map (S k H) (S k H) (TensorProduct.comm k H H u)) * v = ϕ4 (u ⊗ₜ[k] v) := by
      intro u v
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul c_ d =>
          simp [ϕ4, mS, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        | add p q hp hq =>
          simp only [TensorProduct.tmul_add, mul_add, map_add]
          rw [hp, hq]
      | add p q hp hq =>
        simp only [TensorProduct.add_tmul, map_add, add_mul]
        rw [hp, hq]
    have hconv_eq : conv2 k H g c x = ϕ4 ((TensorProduct.map c c) (c x)) := by
      unfold conv2 g
      simp only [LinearMap.comp_apply]
      induction c x using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        simpa [TensorProduct.map_tmul] using hmul_phi (c p) (c q)
      | add u v hu hv =>
        simp only [map_add]
        rw [hu, hv]
    have hreassoc1 : (TensorProduct.map c c) (c x) =
        (LinearMap.lTensor (H ⊗[k] H) c)
          ((TensorProduct.assoc k H H H).symm ((LinearMap.lTensor H c) (c x))) := by
      have hmap_r : (TensorProduct.map c c) (c x) =
          (LinearMap.lTensor (H ⊗[k] H) c) ((LinearMap.rTensor H c) (c x)) := by
        induction c x using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
        | add u v hu hv =>
          simp only [map_add]
          rw [hu, hv]
      rw [hmap_r]
      have hco := LinearMap.ext_iff.mp (Coalgebra.coassoc (R := k) (A := H)) x
      have hco' : (LinearMap.rTensor H c) (c x) =
          (TensorProduct.assoc k H H H).symm ((LinearMap.lTensor H c) (c x)) := by
        have hco0 : (TensorProduct.assoc k H H H) ((LinearMap.rTensor H c) (c x)) =
            (LinearMap.lTensor H c) (c x) := by
          simp [c, LinearMap.comp_apply] at hco ⊢
        rw [← hco0]
        exact (LinearEquiv.symm_apply_apply _ _).symm
      rw [hco']
    have hreassoc2 : (LinearMap.lTensor (H ⊗[k] H) c)
        ((TensorProduct.assoc k H H H).symm ((LinearMap.lTensor H c) (c x))) =
        (TensorProduct.assoc k H H (H ⊗[k] H)).symm
          ((LinearMap.lTensor H (TensorProduct.assoc k H H H).toLinearMap)
            ((LinearMap.lTensor H (LinearMap.rTensor H c)) ((LinearMap.lTensor H c) (c x)))) := by
      have hl : ∀ t : H ⊗[k] (H ⊗[k] H),
          (LinearMap.lTensor (H ⊗[k] H) c) ((TensorProduct.assoc k H H H).symm t) =
            (TensorProduct.assoc k H H (H ⊗[k] H)).symm
              ((LinearMap.lTensor H (LinearMap.lTensor H c)) t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a bc =>
          induction bc using TensorProduct.induction_on with
          | zero => simp
          | tmul b c_ =>
            simp only [TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul]
          | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
        | add u v hu hv =>
        simp only [map_add]
        rw [hu, hv]
      rw [hl]
      congr 1
      induction c x using TensorProduct.induction_on with
      | zero => simp
      | tmul a y =>
        simp only [LinearMap.lTensor_tmul]
        have hcy := LinearMap.ext_iff.mp (Coalgebra.coassoc (R := k) (A := H)) y
        simp only [LinearMap.comp_apply] at hcy
        rw [← hcy]
      | add u v hu hv =>
        simp only [map_add]
        rw [hu, hv]
    rw [hconv_eq, hreassoc1, hreassoc2]
    have hψ_eval := LinearMap.ext_iff.mp hϕ_eq_ψ
      ((LinearMap.lTensor H (LinearMap.rTensor H c)) ((LinearMap.lTensor H c) (c x)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hψ_eval
    rw [hψ_eval]
    -- Collapse inner mS (c y) = counit y • 1
    have hinner : (LinearMap.lTensor H (LinearMap.rTensor H mS))
        ((LinearMap.lTensor H (LinearMap.rTensor H c)) ((LinearMap.lTensor H c) (c x))) =
        (LinearMap.lTensor H (LinearMap.rTensor H (Algebra.linearMap k H ∘ₗ Coalgebra.counit (R := k))))
          ((LinearMap.lTensor H c) (c x)) := by
      have hc_id : mS.comp c = (Algebra.linearMap k H).comp (Coalgebra.counit (R := k)) := by
        ext y
        simp [mS, c, Algebra.algebraMap_eq_smul_one]
      have hsub : (LinearMap.lTensor H (LinearMap.rTensor H mS))
          ((LinearMap.lTensor H (LinearMap.rTensor H c)) ((LinearMap.lTensor H c) (c x))) =
          (LinearMap.lTensor H (LinearMap.rTensor H (mS.comp c))) ((LinearMap.lTensor H c) (c x)) := by
        simp [LinearMap.lTensor_comp, LinearMap.rTensor_comp]
      rw [hsub, hc_id]
    dsimp only [ψ4]
    simp only [LinearMap.comp_apply]
    rw [hinner]
    -- Collapse counit on first leg of c y
    have hinner2 : ∀ t : H ⊗[k] H,
        (LinearMap.lTensor H (LinearMap.rTensor H ((Algebra.linearMap k H).comp (Coalgebra.counit (R := k)))))
          ((LinearMap.lTensor H c) t) =
        (LinearMap.lTensor H (LinearMap.rTensor H (Algebra.linearMap k H)))
          ((LinearMap.lTensor H (LinearMap.rTensor H (Coalgebra.counit (R := k)))) ((LinearMap.lTensor H c) t)) := by
      intro t
      rw [LinearMap.rTensor_comp, LinearMap.lTensor_comp]
      rfl
    rw [hinner2 (c x)]
    -- Now (rTensor H counit) (c y) = 1 ⊗ₜ y
    have hc_y : ∀ t : H ⊗[k] H,
        (LinearMap.lTensor H (LinearMap.rTensor H (Coalgebra.counit (R := k)))) ((LinearMap.lTensor H c) t) =
          (LinearMap.lTensor H (TensorProduct.mk k k H 1)) t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a y =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.mk_apply]
        congr 1
        exact Coalgebra.rTensor_counit_comul y
      | add u v hu hv =>
        simp only [map_add]
        rw [hu, hv]
    rw [hc_y (c x)]
    have hsimp : ∀ t : H ⊗[k] H,
        (TensorProduct.comm k H H) ((LinearMap.rTensor H mS)
          ((TensorProduct.assoc k H H H).symm
            ((LinearMap.lTensor H (TensorProduct.comm k H H).toLinearMap)
              ((LinearMap.lTensor H (LinearMap.rTensor H (Algebra.linearMap k H)))
                ((LinearMap.lTensor H (TensorProduct.mk k k H 1)) t))))) =
          1 ⊗ₜ[k] mS t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [mS, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      | add u v hu hv =>
        simp only [map_add]
        rw [hu, hv, TensorProduct.tmul_add]
    have hsimp_cx :
        (TensorProduct.comm k H H).toLinearMap ((LinearMap.rTensor H mS)
          ((TensorProduct.assoc k H H H).symm.toLinearMap
            ((LinearMap.lTensor H (TensorProduct.comm k H H).toLinearMap)
              ((LinearMap.lTensor H (LinearMap.rTensor H (Algebra.linearMap k H)))
                ((LinearMap.lTensor H (TensorProduct.mk k k H 1)) (c x)))))) =
          1 ⊗ₜ[k] mS (c x) := hsimp (c x)
    rw [hsimp_cx]
    have hmsc : mS (c x) = Coalgebra.counit (R := k) x • (1 : H) := mul_S_rTensor_apply k H x
    rw [hmsc, TensorProduct.tmul_smul]
    simp [unit2, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
  have hfin : g = k0 := by
    calc g = conv2 k H g (unit2 k H) := (conv2_unit2_right k H g).symm
      _ = conv2 k H g (conv2 k H c k0) := by rw [hck]
      _ = conv2 k H (conv2 k H g c) k0 := (conv2_assoc k H g c k0).symm
      _ = conv2 k H (unit2 k H) k0 := by rw [hgc]
      _ = k0 := conv2_unit2_left k H k0
  exact LinearMap.ext_iff.mp hfin.symm h

end HopfPrelim

section MainProof

variable (k H : Type) [Field k] [Ring H] [HopfAlgebra k H]

private lemma dualDistrib_dualComul [Module.Finite k H] (α : Module.Dual k H) (x y : H) :
    TensorProduct.dualDistrib k H H (dualComul k H α) (x ⊗ₜ[k] y) = α (x * y) := by
  unfold dualComul
  change (TensorProduct.dualDistribEquiv k H H
    ((TensorProduct.dualDistribEquiv k H H).symm (LinearMap.dualMap (LinearMap.mul' k H) α)))
      (x ⊗ₜ[k] y) = α (x * y)
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Evaluation formula for `twistedMul Q α β`. -/
private lemma twistedMul_apply [Module.Finite k H]
    (Q : H ⊗[k] H) (α β : Module.Dual k H) (h : H) :
    twistedMul k H Q α β h =
      TensorProduct.dualDistrib k H H (α ⊗ₜ[k] β) (Q * Coalgebra.comul (R := k) h) := by
  let L_rhs : (Module.Dual k H ⊗[k] Module.Dual k H) →ₗ[k]
      (Module.Dual k H ⊗[k] Module.Dual k H) →ₗ[k] H ⊗[k] H →ₗ[k] H ⊗[k] H →ₗ[k] k :=
    { toFun := fun t₁ =>
        { toFun := fun t₂ =>
            let f₁ := TensorProduct.dualDistrib k H H t₁
            let f₂ := TensorProduct.dualDistrib k H H t₂
            LinearMap.compr₂ (TensorProduct.mk k (H ⊗[k] H) (H ⊗[k] H))
              ((TensorProduct.dualDistrib k (H ⊗[k] H) (H ⊗[k] H) (f₁ ⊗ₜ[k] f₂)).comp
                (TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap)
          map_add' := fun t₂ t₂' => by
            ext Q' C'
            simp [map_add, TensorProduct.tmul_add]
          map_smul' := fun r t₂ => by
            ext Q' C'
            simp [map_smul, TensorProduct.tmul_smul] }
      map_add' := fun t₁ t₁' => by
        ext t₂ Q' C'
        simp [map_add, TensorProduct.add_tmul]
      map_smul' := fun r t₁ => by
        ext t₂ Q' C'
        simp [map_smul, TensorProduct.smul_tmul] }
  have h1 : ∀ (t₁ t₂ : Module.Dual k H ⊗[k] Module.Dual k H) (Q' : H ⊗[k] H) (x : H),
      twistedMulAux k H Q' t₁ t₂ x = L_rhs t₁ t₂ Q' (Coalgebra.comul (R := k) x) := by
    intro t₁ t₂ Q' x
    induction t₁ using TensorProduct.induction_on with
    | zero => simp [twistedMulAux, convMulUncurried]
    | tmul α₁ α₂ =>
      induction t₂ using TensorProduct.induction_on with
      | zero => simp [twistedMulAux, convMulUncurried]
      | tmul β₁ β₂ =>
        induction Q' using TensorProduct.induction_on with
        | zero => simp [twistedMulAux, convMulUncurried]
        | tmul q₁ q₂ =>
          unfold twistedMulAux convMulUncurried
          simp only [LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul,
            TensorProduct.map_tmul, LinearMap.applyₗ_apply_apply, TensorProduct.lid_tmul,
            LinearMap.smul_apply, smul_eq_mul, LinearMap.dualMap_apply, L_rhs, LinearMap.coe_mk,
            AddHom.coe_mk]
          induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
          | zero => simp
          | tmul h₁ h₂ =>
            simp
            ring
          | add u v hu hv =>
            simp only [TensorProduct.tmul_add, map_add, mul_add, hu, hv]
        | add p q hp hq =>
          have hQ_add : twistedMulAux k H (p + q) (α₁ ⊗ₜ[k] α₂) (β₁ ⊗ₜ[k] β₂) x =
              twistedMulAux k H p (α₁ ⊗ₜ[k] α₂) (β₁ ⊗ₜ[k] β₂) x +
                twistedMulAux k H q (α₁ ⊗ₜ[k] α₂) (β₁ ⊗ₜ[k] β₂) x := by
            simp [twistedMulAux, convMulUncurried, map_add, LinearMap.add_comp, LinearMap.comp_add,
              TensorProduct.map_add_left]
          rw [hQ_add, hp, hq]
          simp only [L_rhs, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      | add u v hu hv =>
        simp only [map_add, LinearMap.add_apply, hu, hv]
    | add u v hu hv =>
      simp only [map_add, LinearMap.add_apply, hu, hv]
  have h2 : ∀ (Q' C' : H ⊗[k] H),
      L_rhs (dualComul k H α) (dualComul k H β) Q' C' =
        TensorProduct.dualDistrib k H H (α ⊗ₜ[k] β) (Q' * C') := by
    intro Q' C'
    induction Q' using TensorProduct.induction_on with
    | zero => simp
    | tmul q₁ q₂ =>
      induction C' using TensorProduct.induction_on with
      | zero => simp
      | tmul c₁ c₂ =>
        simp [L_rhs, Algebra.TensorProduct.tmul_mul_tmul, dualDistrib_dualComul]
      | add u v hu hv =>
        simp only [mul_add, map_add, hu, hv]
    | add u v hu hv =>
      simp only [add_mul, map_add, LinearMap.add_apply, hu, hv]
  unfold twistedMul
  rw [h1, h2]

/-- Left counit map `H ⊗[k] H →ₐ[k] H` sending `a ⊗ₜ b ↦ ε a • b`. -/
private noncomputable def counitLeft : H ⊗[k] H →ₐ[k] H :=
  Algebra.TensorProduct.lift
    ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H))
    (AlgHom.id k H)
    (fun a b => by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, Commute, SemiconjBy,
        Algebra.ofId_apply, Bialgebra.counitAlgHom_apply]
      exact Algebra.commutes (Coalgebra.counit (R := k) a) b)

/-- Right counit map `H ⊗[k] H →ₐ[k] H` sending `a ⊗ₜ b ↦ ε b • a`. -/
private noncomputable def counitRight : H ⊗[k] H →ₐ[k] H :=
  Algebra.TensorProduct.lift
    (AlgHom.id k H)
    ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H))
    (fun a b => by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, Commute, SemiconjBy,
        Algebra.ofId_apply, Bialgebra.counitAlgHom_apply]
      exact (Algebra.commutes (Coalgebra.counit (R := k) b) a).symm)

@[simp]
private lemma counitLeft_tmul (a b : H) :
    counitLeft k H (a ⊗ₜ[k] b) = Coalgebra.counit (R := k) a • b := by
  simp [counitLeft, Algebra.algebraMap_eq_smul_one]

@[simp]
private lemma counitRight_tmul (a b : H) :
    counitRight k H (a ⊗ₜ[k] b) = Coalgebra.counit (R := k) b • a := by
  simp [counitRight, Algebra.algebraMap_eq_smul_one]

private lemma counitLeft_R (q : Quasitriangular k H) : counitLeft k H q.R = 1 := by
  let f1 : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] H :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft.comp ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)))
      (AlgHom.id k (H ⊗[k] H))
      (fun a bc => by
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
          Algebra.TensorProduct.includeLeft_apply, Commute, SemiconjBy]
        exact Algebra.commutes (Coalgebra.counit (R := k) a) bc)
  have hf1_tmul (a b c : H) :
      f1 (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (Coalgebra.counit (R := k) a • b) ⊗ₜ[k] c := by
    simp [f1, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.smul_tmul]
  have hlhs : ∀ x : H ⊗[k] H,
      f1 ((Algebra.TensorProduct.assoc k k k H H H :
          (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H))
          ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)) x)) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.coe_id,
        id_eq]
      have ha : (LinearMap.rTensor H (Coalgebra.counit (R := k))) (Coalgebra.comul (R := k) a) =
          1 ⊗ₜ[k] a := Coalgebra.rTensor_counit_comul a
      have ha' : (TensorProduct.lid k H)
          ((LinearMap.rTensor H (Coalgebra.counit (R := k))) (Coalgebra.comul (R := k) a)) = a := by
        rw [ha]; simp
      have hstep : ∀ t : H ⊗[k] H,
          f1 ((Algebra.TensorProduct.assoc k k k H H H :
            (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H)) (t ⊗ₜ[k] b)) =
            ((TensorProduct.lid k H) ((LinearMap.rTensor H (Coalgebra.counit (R := k))) t)) ⊗ₜ[k] b := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a₁ a₂ =>
          simpa [LinearMap.rTensor_tmul, Algebra.TensorProduct.assoc_tmul] using hf1_tmul a₁ a₂ b
        | add u v hu hv =>
          simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
          rw [hu, hv]
      rw [hstep (Coalgebra.comul (R := k) a), ha']
    | add u v hu hv =>
      simp only [map_add]
      rw [hu, hv]
  have hrhs1 : ∀ x : H ⊗[k] H,
      f1 (ι₁₃ k H x) = Algebra.TensorProduct.includeRight (counitLeft k H x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [ι₁₃, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.includeRight_apply, hf1_tmul, counitLeft_tmul,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    | add u v hu hv => simp [map_add, hu, hv]
  have hrhs2 : ∀ x : H ⊗[k] H, f1 (ι₂₃ k H x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [ι₂₃, Algebra.TensorProduct.includeRight_apply, hf1_tmul]
    | add u v hu hv => simp [map_add, hu, hv]
  have h1 := congrArg f1 q.comul_left_R
  rw [hlhs, map_mul, hrhs1, hrhs2] at h1
  have h2 := congrArg (· * q.RInv) h1
  simp only [mul_assoc, q.R_mul_RInv, mul_one] at h2
  have h3 := congrArg (counitLeft k H) h2
  simp only [map_one] at h3
  have h4 : counitLeft k H (Algebra.TensorProduct.includeRight (counitLeft k H q.R)) =
      counitLeft k H q.R := by
    simp [Algebra.TensorProduct.includeRight_apply]
  rw [h4] at h3
  exact h3.symm

private lemma counitRight_R (q : Quasitriangular k H) : counitRight k H q.R = 1 := by
  let f3 : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] H :=
    Algebra.TensorProduct.map (AlgHom.id k H) (counitRight k H)
  have hf3_tmul (a b c : H) :
      f3 (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = a ⊗ₜ[k] (Coalgebra.counit (R := k) c • b) := by
    simp [f3]
  have hlhs : ∀ x : H ⊗[k] H,
      f3 ((Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Bialgebra.comulAlgHom_apply]
      have hb : (LinearMap.lTensor H (Coalgebra.counit (R := k))) (Coalgebra.comul (R := k) b) =
          b ⊗ₜ[k] 1 := Coalgebra.lTensor_counit_comul b
      have hb' : (TensorProduct.rid k H)
          ((LinearMap.lTensor H (Coalgebra.counit (R := k))) (Coalgebra.comul (R := k) b)) = b := by
        rw [hb]; simp
      have hstep : ∀ t : H ⊗[k] H,
          f3 (a ⊗ₜ[k] t) =
            a ⊗ₜ[k] ((TensorProduct.rid k H) ((LinearMap.lTensor H (Coalgebra.counit (R := k))) t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul b₁ b₂ =>
          simpa [LinearMap.lTensor_tmul] using hf3_tmul a b₁ b₂
        | add u v hu hv =>
          simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
          rw [hu, hv]
      rw [hstep (Coalgebra.comul (R := k) b), hb']
    | add u v hu hv => simp [map_add, hu, hv]
  have hrhs1 : ∀ x : H ⊗[k] H,
      f3 (ι₁₃ k H x) =
        (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) (counitRight k H x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [ι₁₃, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply, hf3_tmul,
        counitRight_tmul]
      exact (TensorProduct.smul_tmul (Coalgebra.counit (R := k) b) a 1).symm
    | add u v hu hv => simp [map_add, hu, hv]
  have hrhs2 : ∀ x : H ⊗[k] H, f3 (ι₁₂ k H x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [ι₁₂, Algebra.TensorProduct.includeLeft_apply, hf3_tmul]
    | add u v hu hv => simp [map_add, hu, hv]
  have h1 := congrArg f3 q.comul_right_R
  rw [hlhs, map_mul, hrhs1, hrhs2] at h1
  have h2 := congrArg (· * q.RInv) h1
  simp only [mul_assoc, q.R_mul_RInv, mul_one] at h2
  have h3 := congrArg (counitRight k H) h2
  simp only [map_one] at h3
  have h4 : counitRight k H
      ((Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) (counitRight k H q.R)) =
      counitRight k H q.R := by
    simp [Algebra.TensorProduct.includeLeft_apply]
  rw [h4] at h3
  exact h3.symm

private lemma counitLeft_RInv (q : Quasitriangular k H) : counitLeft k H q.RInv = 1 := by
  have h := congrArg (counitLeft k H) q.R_mul_RInv
  rw [map_mul, map_one, counitLeft_R, one_mul] at h
  exact h

private lemma counitRight_RInv (q : Quasitriangular k H) : counitRight k H q.RInv = 1 := by
  have h := congrArg (counitRight k H) q.R_mul_RInv
  rw [map_mul, map_one, counitRight_R, one_mul] at h
  exact h

private lemma S_lTensor_R (q : Quasitriangular k H) :
    TensorProduct.map (S k H) LinearMap.id q.R = q.RInv := by
  let mS12 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    (TensorProduct.map ((LinearMap.mul' k H).comp (LinearMap.rTensor H (S k H))) LinearMap.id).comp
      (TensorProduct.assoc k H H H).symm.toLinearMap
  have hmS_tmul (a b c : H) : mS12 (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (S k H a * b) ⊗ₜ[k] c := rfl
  have hlhs : ∀ x : H ⊗[k] H,
      mS12 ((Algebra.TensorProduct.assoc k k k H H H :
          (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H))
          ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)) x)) =
        1 ⊗ₜ[k] counitLeft k H x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.coe_id, id_eq]
      have hstep : ∀ t : H ⊗[k] H,
          mS12 ((Algebra.TensorProduct.assoc k k k H H H :
            (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H)) (t ⊗ₜ[k] b)) =
            ((LinearMap.mul' k H) (LinearMap.rTensor H (S k H) t)) ⊗ₜ[k] b := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a₁ a₂ =>
          simpa [LinearMap.rTensor_tmul, Algebra.TensorProduct.assoc_tmul] using hmS_tmul a₁ a₂ b
        | add u v hu hv =>
          simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
          rw [hu, hv]
      rw [hstep (Coalgebra.comul (R := k) a), mul_S_rTensor_apply, TensorProduct.smul_tmul,
        counitLeft_tmul, TensorProduct.tmul_smul]
    | add u v hu hv =>
      simp only [map_add, TensorProduct.tmul_add]
      rw [hu, hv]
  have hrhs : ∀ x y : H ⊗[k] H,
      mS12 (ι₁₃ k H x * ι₂₃ k H y) = (TensorProduct.map (S k H) LinearMap.id x) * y := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b₁ b₂ =>
        simp [ι₁₃, ι₂₃, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, hmS_tmul]
      | add u v hu hv => simp [mul_add, map_add, hu, hv]
    | add u v hu hv => simp [add_mul, map_add, hu, hv]
  have h1 := congrArg mS12 q.comul_left_R
  rw [hlhs, counitLeft_R, hrhs] at h1
  change (1 : H ⊗[k] H) = (TensorProduct.map (S k H) LinearMap.id q.R) * q.R at h1
  have h2 := congrArg (· * q.RInv) h1
  simp only [one_mul, mul_assoc, q.R_mul_RInv, mul_one] at h2
  exact h2.symm

private lemma S_rTensor_RInv (q : Quasitriangular k H) :
    TensorProduct.map LinearMap.id (S k H) q.RInv = q.R := by
  have hcomul_RInv :
      (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) q.RInv =
        ι₁₂ k H q.RInv * ι₁₃ k H q.RInv := by
    let F := Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)
    have hmul : F q.R * F q.RInv = 1 := by
      rw [← map_mul, q.R_mul_RInv, map_one]
    have hmul' : (ι₁₃ k H q.R * ι₁₂ k H q.R) * F q.RInv = 1 := by
      rw [← q.comul_right_R]; exact hmul
    have hcancel := congrArg ((ι₁₂ k H q.RInv * ι₁₃ k H q.RInv) * ·) hmul'
    have h12 : ι₁₂ k H q.RInv * ι₁₂ k H q.R = 1 := by
      rw [← map_mul, q.RInv_mul_R, map_one]
    have h13 : ι₁₃ k H q.RInv * ι₁₃ k H q.R = 1 := by
      rw [← map_mul, q.RInv_mul_R, map_one]
    calc F q.RInv
        = 1 * F q.RInv := (one_mul _).symm
      _ = (ι₁₂ k H q.RInv * (ι₁₃ k H q.RInv * ι₁₃ k H q.R) * ι₁₂ k H q.R) * F q.RInv := by
          rw [h13, mul_one, h12]
      _ = (ι₁₂ k H q.RInv * ι₁₃ k H q.RInv) * ((ι₁₃ k H q.R * ι₁₂ k H q.R) * F q.RInv) := by
          simp only [mul_assoc]
      _ = (ι₁₂ k H q.RInv * ι₁₃ k H q.RInv) * 1 := by rw [hmul']
      _ = ι₁₂ k H q.RInv * ι₁₃ k H q.RInv := mul_one _
  let mS23 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    TensorProduct.map LinearMap.id ((LinearMap.mul' k H).comp (LinearMap.lTensor H (S k H)))
  have hmS_tmul (a b c : H) : mS23 (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = a ⊗ₜ[k] (b * S k H c) := rfl
  have hlhs : ∀ x : H ⊗[k] H,
      mS23 ((Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) x) =
        counitRight k H x ⊗ₜ[k] 1 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Bialgebra.comulAlgHom_apply]
      have hstep : ∀ t : H ⊗[k] H,
          mS23 (a ⊗ₜ[k] t) = a ⊗ₜ[k] ((LinearMap.mul' k H) (LinearMap.lTensor H (S k H) t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul b₁ b₂ => simpa [LinearMap.lTensor_tmul] using hmS_tmul a b₁ b₂
        | add u v hu hv =>
          simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
          rw [hu, hv]
      rw [hstep (Coalgebra.comul (R := k) b), mul_S_lTensor_apply, counitRight_tmul]
      simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
    | add u v hu hv =>
      simp only [map_add, TensorProduct.add_tmul]
      rw [hu, hv]
  have hrhs : ∀ x y : H ⊗[k] H,
      mS23 (ι₁₂ k H x * ι₁₃ k H y) = x * TensorProduct.map LinearMap.id (S k H) y := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b₁ b₂ =>
        simp [ι₁₂, ι₁₃, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, hmS_tmul]
      | add u v hu hv => simp [mul_add, map_add, hu, hv]
    | add u v hu hv => simp [add_mul, map_add, hu, hv]
  have h1 := congrArg mS23 hcomul_RInv
  rw [hlhs, counitRight_RInv, hrhs] at h1
  change (1 : H ⊗[k] H) = q.RInv * TensorProduct.map LinearMap.id (S k H) q.RInv at h1
  have h2 := congrArg (q.R * ·) h1
  simp only [mul_one, ← mul_assoc, q.R_mul_RInv, one_mul] at h2
  exact h2.symm

private lemma S_tensor_S_R (q : Quasitriangular k H) :
    TensorProduct.map (S k H) (S k H) q.R = q.R := by
  have hcomp : TensorProduct.map (S k H) (S k H) =
      (TensorProduct.map LinearMap.id (S k H)).comp (TensorProduct.map (S k H) LinearMap.id) := by
    refine TensorProduct.ext' fun a b => rfl
  calc TensorProduct.map (S k H) (S k H) q.R
      = TensorProduct.map LinearMap.id (S k H) (TensorProduct.map (S k H) LinearMap.id q.R) :=
          congrArg (· q.R) hcomp
    _ = TensorProduct.map LinearMap.id (S k H) q.RInv := by rw [S_lTensor_R]
    _ = q.R := S_rTensor_RInv k H q

private lemma S_tensor_S_RInv (q : Quasitriangular k H) :
    TensorProduct.map (S k H) (S k H) q.RInv = q.RInv := by
  have h1 : q.R * TensorProduct.map (S k H) (S k H) q.RInv = 1 := by
    calc q.R * TensorProduct.map (S k H) (S k H) q.RInv
        = TensorProduct.map (S k H) (S k H) q.R * TensorProduct.map (S k H) (S k H) q.RInv := by
            rw [S_tensor_S_R]
      _ = TensorProduct.map (S k H) (S k H) (q.RInv * q.R) := (S_tensor_S_mul k H q.RInv q.R).symm
      _ = TensorProduct.map (S k H) (S k H) 1 := by rw [q.RInv_mul_R]
      _ = 1 := S_tensor_S_one k H
  have h2 := congrArg (q.RInv * ·) h1
  simp only [← mul_assoc, q.RInv_mul_R, one_mul, mul_one] at h2
  exact h2

private lemma R21Inv_eq (q : Quasitriangular k H) :
    Algebra.TensorProduct.comm k H H q.RInv =
      TensorProduct.map LinearMap.id (S k H) (Algebra.TensorProduct.comm k H H q.R) := by
  rw [← S_lTensor_R k H q]
  induction q.R using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add u v hu hv => simp [map_add, hu, hv]

private lemma intertwine_RInv (q : Quasitriangular k H) (h : H) :
    q.RInv * Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) h) =
      Coalgebra.comul (R := k) h * q.RInv := by
  have h0 := congrArg (fun z => q.RInv * z * q.RInv) (q.intertwine h)
  have hL : q.RInv * (q.R * Coalgebra.comul (R := k) h) * q.RInv =
      Coalgebra.comul (R := k) h * q.RInv := by
    simp only [← mul_assoc, q.RInv_mul_R, one_mul]
  have hR : q.RInv * (Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) h) * q.R) * q.RInv =
      q.RInv * Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) h) := by
    simp only [mul_assoc, q.R_mul_RInv, mul_one]
  rw [hL, hR] at h0
  exact h0.symm

private lemma intertwine_R21Inv (q : Quasitriangular k H) (h : H) :
    Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) h) *
        Algebra.TensorProduct.comm k H H q.RInv =
      Algebra.TensorProduct.comm k H H q.RInv * Coalgebra.comul (R := k) h := by
  have h0 := congrArg (Algebra.TensorProduct.comm k H H) (intertwine_RInv k H q h)
  simp only [map_mul] at h0
  have hcomm : ∀ z : H ⊗[k] H,
      Algebra.TensorProduct.comm k H H (Algebra.TensorProduct.comm k H H z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add u v hu hv => simp [map_add, hu, hv]
  rw [hcomm] at h0
  exact h0.symm

/-- The Drinfeld element `u = ∑ S(R⁽²⁾) R⁽¹⁾`. -/
private noncomputable def drinfeldU (q : Quasitriangular k H) : H :=
  ((LinearMap.mul' k H).comp (TensorProduct.map (S k H) LinearMap.id))
    (Algebra.TensorProduct.comm k H H q.R)

/-- Candidate inverse `v = ∑ R⁽²⁾ S²(R⁽¹⁾)` of the Drinfeld element `u`. -/
private noncomputable def drinfeldV (q : Quasitriangular k H) : H :=
  ((LinearMap.mul' k H).comp (TensorProduct.map LinearMap.id ((S k H).comp (S k H))))
    (Algebra.TensorProduct.comm k H H q.R)

private lemma counit_drinfeldU (q : Quasitriangular k H) :
    Coalgebra.counit (R := k) (drinfeldU k H q) = 1 := by
  have hmap : Coalgebra.counit (R := k) ∘ₗ
      ((LinearMap.mul' k H).comp (TensorProduct.map (S k H) LinearMap.id)) ∘ₗ
        (Algebra.TensorProduct.comm k H H).toLinearMap =
      (Coalgebra.counit (R := k)).comp (counitRight k H).toLinearMap := by
    refine TensorProduct.ext' fun a b => ?_
    simp [mul_comm]
  have h := LinearMap.ext_iff.mp hmap q.R
  change Coalgebra.counit (R := k) (drinfeldU k H q) = Coalgebra.counit (R := k) (counitRight k H q.R) at h
  rw [counitRight_R, counit_one_eq] at h
  exact h

private lemma drinfeldU_mul_eq (q : Quasitriangular k H) (h : H) :
    drinfeldU k H q * h = S k H (S k H h) * drinfeldU k H q := by
  let swapMul : H ⊗[k] H →ₗ[k] H :=
    (LinearMap.mul' k H).comp (TensorProduct.comm k H H).toLinearMap
  have hswapMul : ∀ a b : H, swapMul (a ⊗ₜ[k] b) = b * a := fun a b => rfl
  let F : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
    swapMul.comp
      ((LinearMap.lTensor H swapMul).comp
        ((TensorProduct.assoc k H H H).toLinearMap.comp
          (TensorProduct.map (TensorProduct.map LinearMap.id (S k H)) ((S k H).comp (S k H)))))
  have hF : ∀ a b c : H, F ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = S k H (S k H c) * S k H b * a := by
    intro a b c
    simp [F, swapMul, mul_assoc]
  let L₁ : H →ₗ[k] H ⊗[k] H := (LinearMap.mulLeft k q.R).comp (Coalgebra.comul (R := k))
  let L₂ : H →ₗ[k] H ⊗[k] H :=
    (LinearMap.mulRight k q.R).comp
      ((Algebra.TensorProduct.comm k H H).toLinearMap.comp (Coalgebra.comul (R := k)))
  have hL : L₁ = L₂ := LinearMap.ext fun x => q.intertwine x
  have h_eq :
      F (LinearMap.rTensor H L₁ (Coalgebra.comul (R := k) h)) =
        F (LinearMap.rTensor H L₂ (Coalgebra.comul (R := k) h)) := by
    rw [hL]
  -- Evaluate the LHS of `h_eq`: `F (rTensor H ((mulLeft r) ∘ comul) (comul h)) = u_r * h`
  let M_antipode : H ⊗[k] H →ₗ[k] H :=
    (S k H).comp ((LinearMap.mul' k H).comp (LinearMap.lTensor H (S k H)))
  have hM_antipode : ∀ y z : H, M_antipode (y ⊗ₜ[k] z) = S k H (S k H z) * S k H y := by
    intro y z
    simp [M_antipode, HopfAlgebra.antipode_mul_antidistrib]
  let G_lhs : H → H ⊗[k] (H ⊗[k] H) →ₗ[k] H := fun u₀ =>
    swapMul.comp ((LinearMap.lTensor H (LinearMap.mulRight k u₀)).comp (LinearMap.lTensor H M_antipode))
  have hG_lhs : ∀ (u₀ a b c : H),
      G_lhs u₀ (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (S k H (S k H c) * S k H b) * u₀ * a := by
    intro u₀ a b c
    simp [G_lhs, swapMul, hM_antipode, mul_assoc]
  have hlhs_factor : ∀ (r₁ r₂ : H) (x : (H ⊗[k] H) ⊗[k] H),
      F (LinearMap.rTensor H (LinearMap.mulLeft k (r₁ ⊗ₜ[k] r₂)) x) =
        G_lhs (S k H r₂ * r₁) ((TensorProduct.assoc k H H H) x) := by
    intro r₁ r₂ x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul ab c =>
      induction ab using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
          hF, hG_lhs, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
      | add u v hu hv =>
        simp only [TensorProduct.add_tmul, map_add]
        rw [hu, hv]
    | add u v hu hv =>
      simp only [map_add]
      rw [hu, hv]
  have hM_comul : M_antipode.comp (Coalgebra.comul (R := k)) =
      (Algebra.linearMap k H).comp (Coalgebra.counit (R := k)) := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply,
      Algebra.algebraMap_eq_smul_one]
    change S k H ((LinearMap.mul' k H) (LinearMap.lTensor H (S k H) (Coalgebra.comul (R := k) x))) =
      Coalgebra.counit (R := k) x • (1 : H)
    rw [mul_S_lTensor_apply]
    simp [map_smul, HopfAlgebra.antipode_one]
  have hG_coassoc : ∀ u₀ : H,
      G_lhs u₀ ((TensorProduct.assoc k H H H)
        (LinearMap.rTensor H (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k) h))) = u₀ * h := by
    intro u₀
    have hco : (TensorProduct.assoc k H H H)
        ((LinearMap.rTensor H (Coalgebra.comul (R := k))) (Coalgebra.comul (R := k) h)) =
        (LinearMap.lTensor H (Coalgebra.comul (R := k))) (Coalgebra.comul (R := k) h) := by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using
        LinearMap.ext_iff.mp (Coalgebra.coassoc (R := k) (A := H)) h
    rw [hco]
    change swapMul (LinearMap.lTensor H (LinearMap.mulRight k u₀)
      (LinearMap.lTensor H M_antipode (LinearMap.lTensor H (Coalgebra.comul (R := k))
        (Coalgebra.comul (R := k) h)))) = u₀ * h
    rw [← LinearMap.comp_apply (LinearMap.lTensor H M_antipode), ← LinearMap.lTensor_comp, hM_comul]
    have hlt : (LinearMap.lTensor H ((Algebra.linearMap k H).comp (Coalgebra.counit (R := k))))
        (Coalgebra.comul (R := k) h) = h ⊗ₜ[k] (1 : H) := by
      rw [LinearMap.lTensor_comp, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
      simp
    rw [hlt]
    simp [swapMul]
  have hlhs_r : ∀ r : H ⊗[k] H,
      F (LinearMap.rTensor H ((LinearMap.mulLeft k r).comp (Coalgebra.comul (R := k)))
        (Coalgebra.comul (R := k) h)) =
      ((LinearMap.mul' k H).comp (TensorProduct.map (S k H) LinearMap.id))
        (Algebra.TensorProduct.comm k H H r) * h := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul r₁ r₂ =>
      have hsub : LinearMap.rTensor H ((LinearMap.mulLeft k (r₁ ⊗ₜ[k] r₂)).comp (Coalgebra.comul (R := k)))
          (Coalgebra.comul (R := k) h) =
          LinearMap.rTensor H (LinearMap.mulLeft k (r₁ ⊗ₜ[k] r₂))
            (LinearMap.rTensor H (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k) h)) := by
        simp [LinearMap.rTensor_comp]
      rw [hsub, hlhs_factor, hG_coassoc]
      simp
    | add u v hu hv =>
      have hadd : LinearMap.mulLeft k (u + v) = LinearMap.mulLeft k u + LinearMap.mulLeft k v := by
        ext z; simp [add_mul]
      rw [hadd, LinearMap.add_comp, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
      rw [hu, hv]
      simp [map_add, add_mul]
  -- Evaluate the RHS of `h_eq`: `F (rTensor H ((mulRight r) ∘ comm ∘ comul) (comul h)) = S² h * u_r`
  let M_r_antipode : H ⊗[k] H →ₗ[k] H :=
    (LinearMap.mul' k H).comp (LinearMap.rTensor H (S k H))
  have hM_r_comul : M_r_antipode.comp (Coalgebra.comul (R := k)) =
      (Algebra.linearMap k H).comp (Coalgebra.counit (R := k)) := by
    ext x
    simp only [M_r_antipode, LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply,
      Algebra.algebraMap_eq_smul_one]
    exact mul_S_rTensor_apply k H x
  have hrhs_factor : ∀ (r₁ r₂ : H) (x : (H ⊗[k] H) ⊗[k] H),
      F (LinearMap.rTensor H ((LinearMap.mulRight k (r₁ ⊗ₜ[k] r₂)).comp
        (Algebra.TensorProduct.comm k H H).toLinearMap) x) =
      swapMul (TensorProduct.map (LinearMap.mulRight k r₁)
        ((LinearMap.mulRight k (S k H r₂)).comp ((S k H).comp (S k H)))
        (LinearMap.rTensor H M_r_antipode x)) := by
    intro r₁ r₂ x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul ab c =>
      induction ab using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp [LinearMap.rTensor_tmul, LinearMap.mulRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
          hF, swapMul, M_r_antipode, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
      | add u v hu hv =>
        simp only [TensorProduct.add_tmul, map_add]
        rw [hu, hv]
    | add u v hu hv =>
      simp only [map_add]
      rw [hu, hv]
  have hrhs_r : ∀ r : H ⊗[k] H,
      F (LinearMap.rTensor H ((LinearMap.mulRight k r).comp
        ((Algebra.TensorProduct.comm k H H).toLinearMap.comp (Coalgebra.comul (R := k))))
        (Coalgebra.comul (R := k) h)) =
      S k H (S k H h) *
        ((LinearMap.mul' k H).comp (TensorProduct.map (S k H) LinearMap.id))
          (Algebra.TensorProduct.comm k H H r) := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul r₁ r₂ =>
      have hsub : LinearMap.rTensor H ((LinearMap.mulRight k (r₁ ⊗ₜ[k] r₂)).comp
          ((Algebra.TensorProduct.comm k H H).toLinearMap.comp (Coalgebra.comul (R := k))))
          (Coalgebra.comul (R := k) h) =
          LinearMap.rTensor H ((LinearMap.mulRight k (r₁ ⊗ₜ[k] r₂)).comp
            (Algebra.TensorProduct.comm k H H).toLinearMap)
            (LinearMap.rTensor H (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k) h)) := by
        rw [← LinearMap.comp_assoc, LinearMap.rTensor_comp, LinearMap.comp_apply]
      have hsub2 : LinearMap.rTensor H M_r_antipode
          (LinearMap.rTensor H (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k) h)) =
          1 ⊗ₜ[k] h := by
        rw [← LinearMap.comp_apply (LinearMap.rTensor H M_r_antipode), ← LinearMap.rTensor_comp,
          hM_r_comul, LinearMap.rTensor_comp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
        simp
      rw [hsub, hrhs_factor, hsub2]
      simp [swapMul, mul_assoc]
    | add u v hu hv =>
      have hadd : LinearMap.mulRight k (u + v) = LinearMap.mulRight k u + LinearMap.mulRight k v := by
        ext z; simp [mul_add]
      rw [hadd, LinearMap.add_comp, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
      rw [hu, hv]
      simp [map_add, mul_add]
  have hL_eq : drinfeldU k H q * h =
      F (LinearMap.rTensor H L₁ (Coalgebra.comul (R := k) h)) :=
    (hlhs_r q.R).symm
  have hR_eq : S k H (S k H h) * drinfeldU k H q =
      F (LinearMap.rTensor H L₂ (Coalgebra.comul (R := k) h)) :=
    (hrhs_r q.R).symm
  rw [hL_eq, hR_eq, h_eq]

private lemma drinfeldV_mul_drinfeldU (q : Quasitriangular k H) :
    drinfeldV k H q * drinfeldU k H q = 1 := by
  let antiMul : H ⊗[k] H →ₗ[k] H :=
    ((LinearMap.mul' k H).comp (TensorProduct.map (S k H) LinearMap.id)).comp
      (Algebra.TensorProduct.comm k H H).toLinearMap
  have hantiMul_one : antiMul 1 = 1 := by
    change antiMul (1 ⊗ₜ[k] 1) = 1
    simp [antiMul, HopfAlgebra.antipode_one]
  have hantiMul_R : antiMul q.R = drinfeldU k H q := rfl
  have hstep : ∀ (p₁ p₂ : H),
      antiMul (q.R * (p₁ ⊗ₜ[k] p₂)) = (S k H p₂ * S k H (S k H p₁)) * drinfeldU k H q := by
    intro p₁ p₂
    have hr : ∀ r : H ⊗[k] H,
        antiMul (r * (p₁ ⊗ₜ[k] p₂)) = S k H p₂ * antiMul r * p₁ := by
      intro r
      induction r using TensorProduct.induction_on with
      | zero => simp
      | tmul r₁ r₂ =>
        simp [antiMul, Algebra.TensorProduct.tmul_mul_tmul, HopfAlgebra.antipode_mul_antidistrib,
          mul_assoc]
      | add u v hu hv =>
        simp [add_mul, map_add, mul_add, hu, hv]
    rw [hr q.R, hantiMul_R, mul_assoc, drinfeldU_mul_eq k H q p₁, mul_assoc]
  let psiV : H ⊗[k] H →ₗ[k] H :=
    (LinearMap.mulRight k (drinfeldU k H q)).comp
      (((LinearMap.mul' k H).comp (TensorProduct.map (S k H) ((S k H).comp (S k H)))).comp
        (Algebra.TensorProduct.comm k H H).toLinearMap)
  have hmap_eq : antiMul.comp (LinearMap.mulLeft k q.R) = psiV := by
    refine TensorProduct.ext' fun p₁ p₂ => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      hstep p₁ p₂, psiV, LinearMap.mulRight_apply]
    simp
  have h1 := LinearMap.ext_iff.mp hmap_eq q.RInv
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, q.R_mul_RInv,
    hantiMul_one] at h1
  have hpsi : psiV q.RInv = drinfeldV k H q * drinfeldU k H q := by
    have hcomp :
        ((LinearMap.mul' k H).comp (TensorProduct.map (S k H) ((S k H).comp (S k H)))).comp
          (Algebra.TensorProduct.comm k H H).toLinearMap =
        (((LinearMap.mul' k H).comp (TensorProduct.map LinearMap.id ((S k H).comp (S k H)))).comp
          (Algebra.TensorProduct.comm k H H).toLinearMap).comp
          (TensorProduct.map LinearMap.id (S k H)) := by
      refine TensorProduct.ext' fun a b => ?_
      simp
    have hpsi0 := congrArg (· q.RInv) hcomp
    simp only [LinearMap.coe_comp, Function.comp_apply, S_rTensor_RInv] at hpsi0
    have hpsi1 := congrArg (· * drinfeldU k H q) hpsi0
    exact hpsi1
  rw [hpsi] at h1
  exact h1.symm

private lemma drinfeldU_mul_drinfeldV (q : Quasitriangular k H) [Module.Finite k H] :
    drinfeldU k H q * drinfeldV k H q = 1 := by
  let u := drinfeldU k H q
  let v := drinfeldV k H q
  have hvu : v * u = 1 := drinfeldV_mul_drinfeldU k H q
  have hinj : Function.Injective (LinearMap.mulLeft k u) := by
    intro x y hxy
    have h1 := congrArg (v * ·) hxy
    simpa [u, v, ← mul_assoc, hvu] using h1
  have hsurj : Function.Surjective (LinearMap.mulLeft k u) :=
    LinearMap.surjective_of_injective hinj
  obtain ⟨w, hw⟩ := hsurj 1
  simp only [LinearMap.mulLeft_apply] at hw
  have hvw : v = w := by
    calc v = v * 1 := (mul_one v).symm
      _ = v * (u * w) := by rw [← hw]
      _ = (v * u) * w := (mul_assoc v u w).symm
      _ = w := by rw [hvu, one_mul]
  rw [← hvw] at hw
  exact hw

private lemma R_mul_comul_drinfeldU (q : Quasitriangular k H) :
    q.R * Coalgebra.comul (R := k) (drinfeldU k H q) =
      Algebra.TensorProduct.comm k H H q.RInv * (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) := by
  let u := drinfeldU k H q
  let swapS2 : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
    (TensorProduct.map (S k H) (S k H)).comp (Algebra.TensorProduct.comm k H H).toLinearMap
  have hswapS2_comul : ∀ x : H, swapS2 (Coalgebra.comul (R := k) x) =
      Coalgebra.comul (R := k) (S k H x) := fun x => (comul_antipode k H x).symm
  have hswapS2_mul : ∀ x y : H ⊗[k] H, swapS2 (x * y) = swapS2 y * swapS2 x := by
    intro x y
    change (TensorProduct.map (S k H) (S k H)) (Algebra.TensorProduct.comm k H H (x * y)) = _
    rw [map_mul, S_tensor_S_mul]
    rfl
  -- Step 1: Φ₁(x ⊗ (y ⊗ z)) = swapS2(comul z) * (x ⊗ y)
  let Phi1 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    ((LinearMap.mul' k (H ⊗[k] H)).comp (TensorProduct.comm k (H ⊗[k] H) (H ⊗[k] H)).toLinearMap).comp
      ((LinearMap.lTensor (H ⊗[k] H) (swapS2.comp (Coalgebra.comul (R := k)))).comp
        (TensorProduct.assoc k H H H).symm.toLinearMap)
  have hPhi1_tmul : ∀ x y z : H,
      Phi1 (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = Coalgebra.comul (R := k) (S k H z) * (x ⊗ₜ[k] y) := by
    intro x y z
    simp [Phi1, hswapS2_comul]
  have hPhi1_lhs :
      Phi1 ((Algebra.TensorProduct.assoc k k k H H H :
          (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H))
          ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)) q.R)) =
        Coalgebra.comul (R := k) u := by
    have hgen : ∀ r : H ⊗[k] H,
        Phi1 ((Algebra.TensorProduct.assoc k k k H H H :
            (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H))
            ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)) r)) =
          Coalgebra.comul (R := k)
            (((LinearMap.mul' k H).comp (TensorProduct.map (S k H) LinearMap.id))
              (Algebra.TensorProduct.comm k H H r)) := by
      intro r
      induction r using TensorProduct.induction_on with
      | zero => simp
      | tmul r₁ r₂ =>
        simp only [Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.coe_id,
          id_eq]
        have hstep : ∀ t : H ⊗[k] H,
            Phi1 ((Algebra.TensorProduct.assoc k k k H H H :
              (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H)) (t ⊗ₜ[k] r₂)) =
              Coalgebra.comul (R := k) (S k H r₂) * t := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            simpa [Algebra.TensorProduct.assoc_tmul] using hPhi1_tmul a b r₂
          | add x y hx hy =>
            simp only [TensorProduct.add_tmul, map_add, mul_add] at hx hy ⊢
            rw [hx, hy]
        rw [hstep (Coalgebra.comul (R := k) r₁), ← comul_mul_eq]
        simp
      | add x y hx hy =>
        simp only [map_add]
        rw [hx, hy]
    exact hgen q.R
  -- Define PsiA(a₁ ⊗ a₂) = swapS2(comul a₂) * (a₁ ⊗ 1)
  let PsiA : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
    (LinearMap.mul' k (H ⊗[k] H)).comp
      ((TensorProduct.map (swapS2.comp (Coalgebra.comul (R := k)))
          Algebra.TensorProduct.includeLeft.toLinearMap).comp
        (TensorProduct.comm k H H).toLinearMap)
  have hPsiA_tmul : ∀ a₁ a₂ : H,
      PsiA (a₁ ⊗ₜ[k] a₂) = Coalgebra.comul (R := k) (S k H a₂) * (a₁ ⊗ₜ[k] (1 : H)) := by
    intro a₁ a₂
    simp [PsiA, hswapS2_comul]
  -- Evaluate PsiA q.R = q.RInv * (u ⊗ 1) using q.comul_right_R
  let Xi1 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    (TensorProduct.map (LinearMap.mul' k H) LinearMap.id).comp
      ((TensorProduct.map (TensorProduct.map (S k H) LinearMap.id) (S k H)).comp
        ((TensorProduct.assoc k H H H).symm.toLinearMap.comp
          ((TensorProduct.comm k (H ⊗[k] H) H).toLinearMap.comp
            (TensorProduct.assoc k H H H).symm.toLinearMap)))
  have hXi1_tmul : ∀ x y z : H, Xi1 (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = (S k H z * x) ⊗ₜ[k] S k H y := by
    intro x y z
    simp [Xi1]
  have hXi1_lhs :
      Xi1 ((Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) q.R) = PsiA q.R := by
    have hgen : ∀ r : H ⊗[k] H,
        Xi1 ((Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) r) = PsiA r := by
      intro r
      induction r using TensorProduct.induction_on with
      | zero => simp
      | tmul r₁ r₂ =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Bialgebra.comulAlgHom_apply,
          hPsiA_tmul, ← hswapS2_comul]
        have hstep : ∀ t : H ⊗[k] H, Xi1 (r₁ ⊗ₜ[k] t) = swapS2 t * (r₁ ⊗ₜ[k] (1 : H)) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul y z =>
            simp [hXi1_tmul, swapS2, Algebra.TensorProduct.tmul_mul_tmul]
          | add a b ha hb =>
            simp only [TensorProduct.tmul_add, map_add, add_mul] at ha hb ⊢
            rw [ha, hb]
        exact hstep (Coalgebra.comul (R := k) r₂)
      | add x y hx hy => simp [map_add, hx, hy]
    exact hgen q.R
  have hXi1_rhs : Xi1 (ι₁₃ k H q.R * ι₁₂ k H q.R) = q.RInv * (u ⊗ₜ[k] (1 : H)) := by
    have hgen_c : ∀ (c : H ⊗[k] H) (d₁ d₂ : H),
        Xi1 (ι₁₃ k H c * ι₁₂ k H (d₁ ⊗ₜ[k] d₂)) =
          ((((LinearMap.mul' k H).comp (TensorProduct.map (S k H) LinearMap.id))
            (Algebra.TensorProduct.comm k H H c)) * d₁) ⊗ₜ[k] S k H d₂ := by
      intro c d₁ d₂
      induction c using TensorProduct.induction_on with
      | zero => simp
      | tmul c₁ c₂ =>
        simp [ι₁₃, ι₁₂, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, hXi1_tmul,
          mul_assoc]
      | add x y hx hy =>
        simp [map_add, add_mul, TensorProduct.add_tmul, hx, hy]
    have hgen_d : ∀ d : H ⊗[k] H,
        Xi1 (ι₁₃ k H q.R * ι₁₂ k H d) =
          (TensorProduct.map (S k H) (S k H) (TensorProduct.map (S k H) LinearMap.id d)) *
            (u ⊗ₜ[k] (1 : H)) := by
      intro d
      induction d using TensorProduct.induction_on with
      | zero => simp
      | tmul d₁ d₂ =>
        rw [hgen_c q.R d₁ d₂]
        change (u * d₁) ⊗ₜ[k] S k H d₂ = _
        rw [drinfeldU_mul_eq k H q d₁]
        simp [Algebra.TensorProduct.tmul_mul_tmul, u]
      | add x y hx hy =>
        simp [map_add, mul_add, add_mul, hx, hy]
    have hdone := hgen_d q.R
    rw [S_lTensor_R k H q, S_tensor_S_RInv k H q] at hdone
    exact hdone
  have hPsiA_R : PsiA q.R = q.RInv * (u ⊗ₜ[k] (1 : H)) := by
    rw [← hXi1_lhs, q.comul_right_R, hXi1_rhs]
  let PsiB : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
    ((LinearMap.mul' k (H ⊗[k] H)).comp
      ((TensorProduct.map (TensorProduct.map (S k H) (S k H))
          (LinearMap.mulLeft k (u ⊗ₜ[k] (1 : H)))).comp
        (TensorProduct.map (Coalgebra.comul (R := k)) Algebra.TensorProduct.includeRight.toLinearMap))).comp
      (TensorProduct.comm k H H).toLinearMap
  have hPsiB_tmul : ∀ b₁ b₂ : H,
      PsiB (b₁ ⊗ₜ[k] b₂) =
        TensorProduct.map (S k H) (S k H) (Coalgebra.comul (R := k) b₂) * (u ⊗ₜ[k] b₁) := by
    intro b₁ b₂
    simp [PsiB, Algebra.TensorProduct.tmul_mul_tmul]
  -- Step 2: Simplify Phi1(ι₁₃ R * ι₂₃ R) using PsiA R
  have hPhi1_rhs : ∀ b : H ⊗[k] H,
      Phi1 (ι₁₃ k H q.R * ι₂₃ k H b) = q.RInv * PsiB b := by
    intro b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ b₂ =>
      have hgen_a : ∀ a : H ⊗[k] H,
          Phi1 (ι₁₃ k H a * ι₂₃ k H (b₁ ⊗ₜ[k] b₂)) =
            Coalgebra.comul (R := k) (S k H b₂) * (PsiA a * ((1 : H) ⊗ₜ[k] b₁)) := by
        intro a
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a₁ a₂ =>
          simp only [ι₁₃, ι₂₃, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
            Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
            one_mul, mul_one, hPhi1_tmul, hPsiA_tmul, HopfAlgebra.antipode_mul_antidistrib,
            comul_mul_eq]
          simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        | add x y hx hy =>
          simp only [map_add, add_mul, mul_add]
          rw [hx, hy]
      rw [hgen_a q.R, hPsiA_R]
      have hinter : Coalgebra.comul (R := k) (S k H b₂) * q.RInv =
          q.RInv * (TensorProduct.map (S k H) (S k H) (Coalgebra.comul (R := k) b₂)) := by
        have hcomm : Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) (S k H b₂)) =
            TensorProduct.map (S k H) (S k H) (Coalgebra.comul (R := k) b₂) := by
          rw [← hswapS2_comul]
          induction Coalgebra.comul (R := k) b₂ using TensorProduct.induction_on with
          | zero => simp
          | tmul p q_ => simp [swapS2]
          | add x y hx hy => simp [map_add, hx, hy]
        rw [← hcomm]
        exact (intertwine_RInv k H q (S k H b₂)).symm
      rw [hPsiB_tmul]
      calc Coalgebra.comul (R := k) (S k H b₂) * (q.RInv * (u ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] b₁))
          = (Coalgebra.comul (R := k) (S k H b₂) * q.RInv) * ((u ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] b₁)) := by
              simp only [mul_assoc]
        _ = q.RInv * (TensorProduct.map (S k H) (S k H) (Coalgebra.comul (R := k) b₂) *
              (u ⊗ₜ[k] b₁)) := by
              rw [hinter]
              simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      simp only [map_add, mul_add]
      rw [hx, hy]
  let Xi2 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    (TensorProduct.map (LinearMap.mulRight k u)
        ((LinearMap.mul' k H).comp (TensorProduct.comm k H H).toLinearMap)).comp
      ((TensorProduct.comm k (H ⊗[k] H) H).toLinearMap.comp
        ((TensorProduct.assoc k H H H).symm.toLinearMap.comp
          ((TensorProduct.map LinearMap.id (TensorProduct.comm k H H).toLinearMap).comp
            (TensorProduct.map LinearMap.id (TensorProduct.map (S k H) (S k H))))))
  have hXi2_tmul : ∀ x y z : H,
      Xi2 (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = (S k H y * u) ⊗ₜ[k] (S k H z * x) := by
    intro x y z
    simp [Xi2]
  have hXi2_lhs :
      Xi2 ((Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) q.R) = PsiB q.R := by
    have hgen : ∀ r : H ⊗[k] H,
        Xi2 ((Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) r) = PsiB r := by
      intro r
      induction r using TensorProduct.induction_on with
      | zero => simp
      | tmul r₁ r₂ =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Bialgebra.comulAlgHom_apply,
          hPsiB_tmul]
        have hstep : ∀ t : H ⊗[k] H,
            Xi2 (r₁ ⊗ₜ[k] t) = TensorProduct.map (S k H) (S k H) t * (u ⊗ₜ[k] r₁) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul y z =>
            simp [hXi2_tmul, Algebra.TensorProduct.tmul_mul_tmul]
          | add a b ha hb =>
            simp only [TensorProduct.tmul_add, map_add, add_mul] at ha hb ⊢
            rw [ha, hb]
        exact hstep (Coalgebra.comul (R := k) r₂)
      | add x y hx hy => simp [map_add, hx, hy]
    exact hgen q.R
  have hXi2_rhs :
      Xi2 (ι₁₃ k H q.R * ι₁₂ k H q.R) =
        Algebra.TensorProduct.comm k H H q.RInv * (u ⊗ₜ[k] u) := by
    have hgen_e : ∀ (e : H ⊗[k] H) (f₁ f₂ : H),
        Xi2 (ι₁₃ k H e * ι₁₂ k H (f₁ ⊗ₜ[k] f₂)) =
          (S k H f₂ * u) ⊗ₜ[k]
            ((((LinearMap.mul' k H).comp (TensorProduct.map (S k H) LinearMap.id))
              (Algebra.TensorProduct.comm k H H e)) * f₁) := by
      intro e f₁ f₂
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul e₁ e₂ =>
        simp [ι₁₃, ι₁₂, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, hXi2_tmul,
          mul_assoc]
      | add x y hx hy =>
        simp [map_add, add_mul, TensorProduct.tmul_add, hx, hy]
    have hgen_f : ∀ f : H ⊗[k] H,
        Xi2 (ι₁₃ k H q.R * ι₁₂ k H f) =
          TensorProduct.map (S k H) (S k H)
            (Algebra.TensorProduct.comm k H H (TensorProduct.map (S k H) LinearMap.id f)) *
            (u ⊗ₜ[k] u) := by
      intro f
      induction f using TensorProduct.induction_on with
      | zero => simp
      | tmul f₁ f₂ =>
        rw [hgen_e q.R f₁ f₂]
        change (S k H f₂ * u) ⊗ₜ[k] (u * f₁) = _
        rw [drinfeldU_mul_eq k H q f₁]
        simp [u, Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy =>
        simp only [map_add, mul_add]
        rw [hx, hy, ← add_mul]
    have hdone := hgen_f q.R
    rw [S_lTensor_R k H q] at hdone
    have hcomm :
        TensorProduct.map (S k H) (S k H) (Algebra.TensorProduct.comm k H H q.RInv) =
          Algebra.TensorProduct.comm k H H q.RInv := by
      have hcomm0 : ∀ z : H ⊗[k] H,
          TensorProduct.map (S k H) (S k H) (Algebra.TensorProduct.comm k H H z) =
            Algebra.TensorProduct.comm k H H (TensorProduct.map (S k H) (S k H) z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp
        | add x y hx hy => simp [map_add, hx, hy]
      rw [hcomm0, S_tensor_S_RInv k H q]
    rw [hcomm] at hdone
    exact hdone
  have hPsiB_R : PsiB q.R = Algebra.TensorProduct.comm k H H q.RInv * (u ⊗ₜ[k] u) := by
    rw [← hXi2_lhs, q.comul_right_R, hXi2_rhs]
  have hcomul_u : Coalgebra.comul (R := k) u =
      q.RInv * (Algebra.TensorProduct.comm k H H q.RInv * (u ⊗ₜ[k] u)) := by
    calc Coalgebra.comul (R := k) u
        = Phi1 ((Algebra.TensorProduct.assoc k k k H H H :
            (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H))
            ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)) q.R)) :=
            hPhi1_lhs.symm
      _ = Phi1 (ι₁₃ k H q.R * ι₂₃ k H q.R) := by rw [q.comul_left_R]
      _ = q.RInv * PsiB q.R := hPhi1_rhs q.R
      _ = q.RInv * (Algebra.TensorProduct.comm k H H q.RInv * (u ⊗ₜ[k] u)) := by rw [hPsiB_R]
  rw [hcomul_u, ← mul_assoc, q.R_mul_RInv, one_mul]

end MainProof

end OMA.P_mo_284204

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_284204.main := by
  intro k H _ _ _ _ q
  dsimp only
  let u := OMA.P_mo_284204.drinfeldU k H q
  let v := OMA.P_mo_284204.drinfeldV k H q
  have hvu : v * u = 1 := OMA.P_mo_284204.drinfeldV_mul_drinfeldU k H q
  have huv : u * v = 1 := OMA.P_mo_284204.drinfeldU_mul_drinfeldV k H q
  let e : Module.Dual k H ≃ₗ[k] Module.Dual k H :=
    LinearEquiv.ofLinearMap (LinearMap.mulRight k u).dualMap (LinearMap.mulRight k v).dualMap
      (LinearMap.ext fun α => LinearMap.ext fun h => by
        simp [LinearMap.dualMap_apply, LinearMap.mulRight_apply, mul_assoc, huv])
      (LinearMap.ext fun α => LinearMap.ext fun h => by
        simp [LinearMap.dualMap_apply, LinearMap.mulRight_apply, mul_assoc, hvu])
  have he_apply : ∀ (α : Module.Dual k H) (h : H), e α h = α (h * u) := fun α h => rfl
  refine ⟨e, ?_, ?_⟩
  · ext h
    rw [he_apply, OMA.P_mo_284204.counit_mul_eq, OMA.P_mo_284204.counit_drinfeldU, mul_one]
  · intro α β
    ext h
    rw [he_apply, OMA.P_mo_284204.twistedMul_apply, OMA.P_mo_284204.twistedMul_apply,
      OMA.P_mo_284204.comul_mul_eq]
    have hdual_mul : ∀ z : H ⊗[k] H,
        TensorProduct.dualDistrib k H H (e α ⊗ₜ[k] e β) z =
          TensorProduct.dualDistrib k H H (α ⊗ₜ[k] β) (z * (u ⊗ₜ[k] u)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        simp [he_apply, Algebra.TensorProduct.tmul_mul_tmul]
      | add p q_ hp hq =>
        simp [add_mul, map_add, hp, hq]
    rw [hdual_mul]
    congr 1
    calc q.R * (Coalgebra.comul (R := k) h * Coalgebra.comul (R := k) u)
        = (q.R * Coalgebra.comul (R := k) h) * Coalgebra.comul (R := k) u := (mul_assoc _ _ _).symm
      _ = (Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) h) * q.R) *
            Coalgebra.comul (R := k) u := by rw [q.intertwine h]
      _ = Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) h) *
            (q.R * Coalgebra.comul (R := k) u) := mul_assoc _ _ _
      _ = Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) h) *
            (Algebra.TensorProduct.comm k H H q.RInv * (u ⊗ₜ[k] u)) := by
            rw [OMA.P_mo_284204.R_mul_comul_drinfeldU]
      _ = (Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) h) *
            Algebra.TensorProduct.comm k H H q.RInv) * (u ⊗ₜ[k] u) := (mul_assoc _ _ _).symm
      _ = (Algebra.TensorProduct.comm k H H q.RInv * Coalgebra.comul (R := k) h) *
            (u ⊗ₜ[k] u) := by rw [OMA.P_mo_284204.intertwine_R21Inv]



