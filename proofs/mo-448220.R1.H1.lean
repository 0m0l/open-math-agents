import OMAReductions.R_mo_448220_R1

/-!
# Proof of mo-448220.R1.H1

For a two-element group `G = ⟨g⟩` and a field `k` of characteristic `2`, both alternating
differentials (`norm` and `ρ(g) - 𝟙`) on `Rep.FiniteCyclicGroup.resolution k g hg` act on
every basis element `single h 1` by `single h 1 + single (g * h) 1`, and all Koszul signs
are trivial (`ε • x = x`). Hence the Alexander-Whitney formula in degree `n` defines a chain
map `Δ : P.complex ⟶ P.complex ⊗ P.complex` (whose `D₁` and `D₂` boundary sums cancel pairwise
in characteristic `2`) that is strictly coassociative by `G`-equivariance and reindexing the
double sum over triples `a + b + c = n`.
-/

open CategoryTheory MonoidalCategory HomologicalComplex
open scoped TensorProduct BigOperators

namespace OMA.Proof_mo_448220_R1_H1

section CharTwoHelpers

private lemma charTwo_add_self {k M : Type*} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
    (x : M) : x + x = 0 := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have h : (2 : k) • x = 0 := by rw [h2, zero_smul]
  rwa [two_smul] at h

private lemma charTwo_neg_eq {k M : Type*} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
    (x : M) : -x = x :=
  (eq_neg_of_add_eq_zero_left (charTwo_add_self (k := k) x)).symm

private lemma charTwo_sub_eq_add {k M : Type*} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
    (x y : M) : x - y = x + y := by
  rw [sub_eq_add_neg, charTwo_neg_eq (k := k)]

private lemma charTwo_units_zsmul {k M : Type*} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
    (ε : ℤˣ) (x : M) : ε • x = x := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact one_zsmul x
  · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, charTwo_neg_eq (k := k)]

end CharTwoHelpers

section GroupTwoHelpers

private lemma g_ne_one {G : Type} [CommGroup G] [Fintype G]
    (hcard : Fintype.card G = 2) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) : g ≠ 1 := by
  intro hg1
  have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨m, hm⟩ := hg x
  dsimp only at hm
  rw [hg1, one_zpow] at hm
  exact hx hm.symm

private lemma univ_eq_pair {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 2) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (Finset.univ : Finset G) = {1, g} := by
  have hne : (1 : G) ≠ g := (g_ne_one hcard g hg).symm
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_pair hne, Finset.card_univ, hcard]

private lemma leftRegular_rho_single {G k : Type} [Group G] [Field k] (x h : G) :
    (Rep.leftRegular k G).ρ x (MonoidAlgebra.single h (1 : k)) =
      MonoidAlgebra.single (x * h) (1 : k) := by
  change (Representation.leftRegular k G x) (MonoidAlgebra.single h (1 : k)) = _
  simp [Representation.leftRegular]

private noncomputable def dReg {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    Rep.leftRegular k G ⟶ Rep.leftRegular k G :=
  (Rep.FiniteCyclicGroup.resolution k g hg).complex.d (n + 1) n

private lemma dReg_eq {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    dReg k g hg n =
      if Even (n + 1) then (Rep.leftRegular k G).norm
      else Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G) := by
  dsimp only [dReg, Rep.FiniteCyclicGroup.resolution, Rep.FiniteCyclicGroup.chainComplexFunctor]
  rw [HomologicalComplex.alternatingConst_d]
  exact if_pos rfl

private lemma dReg_hom_single {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hcard : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) (h : G) :
    (dReg k g hg n).hom (MonoidAlgebra.single h (1 : k)) =
      MonoidAlgebra.single h (1 : k) + MonoidAlgebra.single (g * h) (1 : k) := by
  classical
  rw [dReg_eq]
  by_cases he : Even (n + 1)
  · rw [if_pos he]
    change (∑ γ : G, (Rep.leftRegular k G).ρ γ) (MonoidAlgebra.single h (1 : k)) = _
    rw [LinearMap.sum_apply, univ_eq_pair hcard g hg, Finset.sum_pair (g_ne_one hcard g hg).symm,
      leftRegular_rho_single, leftRegular_rho_single, one_mul]
  · rw [if_neg he]
    change (Rep.leftRegular k G).ρ g (MonoidAlgebra.single h (1 : k)) -
      MonoidAlgebra.single h (1 : k) = _
    rw [leftRegular_rho_single, charTwo_sub_eq_add (k := k), add_comm]

end GroupTwoHelpers

section Comultiplication

private lemma regular_ext {G k : Type} [Group G] [Field k]
    {A : Rep k G} {f f' : Rep.leftRegular k G ⟶ A}
    (h : f.hom (MonoidAlgebra.single 1 1) = f'.hom (MonoidAlgebra.single 1 1)) : f = f' :=
  (Rep.leftRegularHomEquiv A).injective h

private lemma hom_tensor_rho {G k : Type} [Group G] [Field k]
    {X Y : Rep k G} (γ : G) (x : X) (y : Y) :
    (X ⊗ Y).ρ γ (x ⊗ₜ[k] y) = (X.ρ γ x) ⊗ₜ[k] (Y.ρ γ y) := rfl

private lemma leftRegular_tensor_rho_single {G k : Type} [Group G] [Field k]
    (γ a b : G) :
    ((Rep.leftRegular k G) ⊗ (Rep.leftRegular k G)).ρ γ
      ((MonoidAlgebra.single a (1 : k)) ⊗ₜ[k] (MonoidAlgebra.single b (1 : k))) =
      (MonoidAlgebra.single (γ * a) (1 : k)) ⊗ₜ[k] (MonoidAlgebra.single (γ * b) (1 : k)) := by
  rw [hom_tensor_rho, leftRegular_rho_single, leftRegular_rho_single]

private lemma rep_hom_map_rho {G k : Type} [Group G] [Field k]
    {X Y : Rep k G} (f : X ⟶ Y) (γ : G) (x : X) :
    Y.ρ γ (f.hom x) = f.hom (X.ρ γ x) :=
  (Rep.hom_comm_apply f γ x).symm

private noncomputable def ιReg {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (a b n : ℕ) (h : a + b = n) :
    Rep.leftRegular k G ⊗ Rep.leftRegular k G ⟶
      ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        (Rep.FiniteCyclicGroup.resolution k g hg).complex).X n :=
  ιTensorObj (Rep.FiniteCyclicGroup.resolution k g hg).complex
    (Rep.FiniteCyclicGroup.resolution k g hg).complex a b n h

private noncomputable def ιReg12 {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (m c n : ℕ) (h : m + c = n) :
    ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
      (Rep.FiniteCyclicGroup.resolution k g hg).complex).X m ⊗ Rep.leftRegular k G ⟶
      (((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        (Rep.FiniteCyclicGroup.resolution k g hg).complex) ⊗
        (Rep.FiniteCyclicGroup.resolution k g hg).complex).X n :=
  ιTensorObj ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
    (Rep.FiniteCyclicGroup.resolution k g hg).complex)
    (Rep.FiniteCyclicGroup.resolution k g hg).complex m c n h

private noncomputable def ιReg2 {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (a m n : ℕ) (h : a + m = n) :
    Rep.leftRegular k G ⊗
      ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        (Rep.FiniteCyclicGroup.resolution k g hg).complex).X m ⟶
      ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
          (Rep.FiniteCyclicGroup.resolution k g hg).complex)).X n :=
  ιTensorObj (Rep.FiniteCyclicGroup.resolution k g hg).complex
    ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
      (Rep.FiniteCyclicGroup.resolution k g hg).complex) a m n h

private noncomputable def ιReg23 {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (a b c n : ℕ) (h : a + (b + c) = n) :
    Rep.leftRegular k G ⊗ (Rep.leftRegular k G ⊗ Rep.leftRegular k G) ⟶
      ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
          (Rep.FiniteCyclicGroup.resolution k g hg).complex)).X n :=
  (Rep.leftRegular k G ◁ ιReg k g hg b c (b + c) rfl) ≫ ιReg2 k g hg a (b + c) n h

private lemma ιReg_comp_d₁_succ {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (r s j : ℕ) (h : (r + 1) + s = j + 1) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    ιReg k g hg (r + 1) s (j + 1) h ≫
      mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (j + 1) j =
      (dReg k g hg r ▷ Rep.leftRegular k G) ≫ ιReg k g hg r s j (by omega) := by
  intro P
  change ιTensorObj P.complex P.complex (r + 1) s (j + 1) h ≫
      mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (j + 1) j =
    (P.complex.d (r + 1) r ▷ P.complex.X s) ≫ ιTensorObj P.complex P.complex r s j (by omega)
  rw [mapBifunctor.ι_D₁]
  rw [mapBifunctor.d₁_eq P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ)
    (i₁ := r + 1) (i₁' := r) rfl s j (by change r + s = j; omega)]
  exact charTwo_units_zsmul (k := k) _ _

private lemma ιReg_comp_d₁_zero {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (j : ℕ) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    ιReg k g hg 0 (j + 1) (j + 1) (zero_add (j + 1)) ≫
      mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (j + 1) j =
      0 := by
  intro P
  change ιTensorObj P.complex P.complex 0 (j + 1) (j + 1) (zero_add (j + 1)) ≫
      mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (j + 1) j = 0
  rw [mapBifunctor.ι_D₁]
  apply mapBifunctor.d₁_eq_zero
  simp

private lemma ιReg_comp_d₂_succ {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (r s j : ℕ) (h : r + (s + 1) = j + 1) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    ιReg k g hg r (s + 1) (j + 1) h ≫
      mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (j + 1) j =
      (Rep.leftRegular k G ◁ dReg k g hg s) ≫ ιReg k g hg r s j (by omega) := by
  intro P
  change ιTensorObj P.complex P.complex r (s + 1) (j + 1) h ≫
      mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (j + 1) j =
    (P.complex.X r ◁ P.complex.d (s + 1) s) ≫ ιTensorObj P.complex P.complex r s j (by omega)
  rw [mapBifunctor.ι_D₂]
  rw [mapBifunctor.d₂_eq P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ)
    r (i₂ := s + 1) (i₂' := s) rfl j (by change r + s = j; omega)]
  exact charTwo_units_zsmul (k := k) _ _

private lemma ιReg_comp_d₂_zero {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (j : ℕ) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    ιReg k g hg (j + 1) 0 (j + 1) (add_zero (j + 1)) ≫
      mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (j + 1) j =
      0 := by
  intro P
  change ιTensorObj P.complex P.complex (j + 1) 0 (j + 1) (add_zero (j + 1)) ≫
      mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (j + 1) j = 0
  rw [mapBifunctor.ι_D₂]
  apply mapBifunctor.d₂_eq_zero
  simp

private lemma ιReg_associator_hom {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (a b c n : ℕ) (h1 : a + b + c = n) (h2 : a + (b + c) = n) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    (ιReg k g hg a b (a + b) rfl ▷ Rep.leftRegular k G) ≫
      ιReg12 k g hg (a + b) c n h1 ≫
      ((α_ P.complex P.complex P.complex).hom.f n) =
      (α_ (Rep.leftRegular k G) (Rep.leftRegular k G) (Rep.leftRegular k G)).hom ≫
      ιReg23 k g hg a b c n h2 := by
  intro P
  have h12 := mapBifunctor₁₂.ι_eq (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
    P.complex P.complex P.complex (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    a b c (a + b) n rfl h1
  have h23 := mapBifunctor₂₃.ι_eq (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
    P.complex P.complex P.complex (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    a b c (b + c) n rfl h2
  have hassoc := ι_mapBifunctorAssociatorX_hom (curriedAssociatorNatIso (Rep k G))
    P.complex P.complex P.complex (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    a b c n h1
  have hcomb := (congrArg (· ≫ (mapBifunctorAssociatorX (curriedAssociatorNatIso (Rep k G))
    P.complex P.complex P.complex (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) n).hom) h12.symm).trans
    (hassoc.trans (congrArg ((((curriedAssociatorNatIso (Rep k G)).hom.app (P.complex.X a)).app
      (P.complex.X b)).app (P.complex.X c) ≫ ·) h23))
  exact (Category.assoc _ _ _).symm.trans hcomb

private lemma ιReg_congr {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) {a₁ a₂ b₁ b₂ n : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ + b₁ = n) (h₂ : a₂ + b₂ = n) :
    ιReg k g hg a₁ b₁ n h₁ = ιReg k g hg a₂ b₂ n h₂ := by
  subst ha
  subst hb
  rfl

private lemma ιReg12_assoc_apply {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (a b m c n : ℕ) (hm : a + b = m) (h1 : m + c = n) (h2 : a + (b + c) = n)
    (x y z : MonoidAlgebra k G) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    ((α_ P.complex P.complex P.complex).hom.f n).hom
      ((ιReg12 k g hg m c n h1).hom (((ιReg k g hg a b m hm).hom (x ⊗ₜ[k] y)) ⊗ₜ[k] z)) =
      (ιReg23 k g hg a b c n h2).hom (x ⊗ₜ[k] (y ⊗ₜ[k] z)) := by
  subst hm
  intro P
  change ((ιReg k g hg a b (a + b) rfl ▷ Rep.leftRegular k G) ≫
    ιReg12 k g hg (a + b) c n h1 ≫ (α_ P.complex P.complex P.complex).hom.f n).hom
    ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = _
  rw [ιReg_associator_hom k g hg a b c n h1 h2]
  rfl

private lemma ιReg2_apply_ιReg {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (a b c m n : ℕ) (hm : b + c = m) (h1 : a + m = n) (h2 : a + (b + c) = n)
    (x y z : MonoidAlgebra k G) :
    (ιReg2 k g hg a m n h1).hom (x ⊗ₜ[k] ((ιReg k g hg b c m hm).hom (y ⊗ₜ[k] z))) =
      (ιReg23 k g hg a b c n h2).hom (x ⊗ₜ[k] (y ⊗ₜ[k] z)) := by
  subst hm
  rfl

private noncomputable def awGen {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
      (Rep.FiniteCyclicGroup.resolution k g hg).complex).X n :=
  ∑ i : Fin (n + 1),
    (ιReg k g hg i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
      ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
        (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k)))

private noncomputable def awMap {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    Rep.leftRegular k G ⟶
      ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        (Rep.FiniteCyclicGroup.resolution k g hg).complex).X n :=
  Rep.leftRegularHom _ (awGen k g hg n)

private lemma awMap_single {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) (γ : G) :
    (awMap k g hg n).hom (MonoidAlgebra.single γ (1 : k)) =
      (((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        (Rep.FiniteCyclicGroup.resolution k g hg).complex).X n).ρ γ (awGen k g hg n) := by
  rw [awMap, Rep.leftRegularHom_hom_single, one_smul]

private lemma awMap_one {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    (awMap k g hg n).hom (MonoidAlgebra.single 1 (1 : k)) = awGen k g hg n := by
  rw [awMap_single, map_one]
  rfl

private lemma awMap_comm_rhs {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hcard : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (j : ℕ) :
    (dReg k g hg j ≫ awMap k g hg j).hom (MonoidAlgebra.single 1 (1 : k)) =
      ∑ r : Fin (j + 1),
        ((ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
            ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single (g ^ (r : ℕ)) (1 : k))) +
         (ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
            ((MonoidAlgebra.single g (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single (g ^ ((r : ℕ) + 1)) (1 : k)))) := by
  change (awMap k g hg j).hom ((dReg k g hg j).hom (MonoidAlgebra.single 1 (1 : k))) = _
  rw [dReg_hom_single k hcard g hg j 1, mul_one, map_add, awMap_one, awMap_single]
  dsimp only [awGen]
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  rw [rep_hom_map_rho]
  congr 1
  rw [leftRegular_tensor_rho_single, mul_one, pow_succ']

private lemma awMap_comm_d1 {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hcard : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (j : ℕ) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    (awMap k g hg (j + 1) ≫
      mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (j + 1) j).hom (MonoidAlgebra.single 1 (1 : k)) =
      ∑ r : Fin (j + 1),
        ((ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
            ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single (g ^ ((r : ℕ) + 1)) (1 : k))) +
         (ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
            ((MonoidAlgebra.single g (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single (g ^ ((r : ℕ) + 1)) (1 : k)))) := by
  intro P
  change (mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G))
    (ComplexShape.down ℕ) (j + 1) j).hom
    ((awMap k g hg (j + 1)).hom (MonoidAlgebra.single 1 (1 : k))) = _
  rw [awMap_one]
  dsimp only [awGen]
  rw [map_sum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  have h0 : (mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G))
      (ComplexShape.down ℕ) (j + 1) j).hom
      ((ιReg k g hg 0 (j + 1 - 0) (j + 1) (by omega)).hom
        ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k] (MonoidAlgebra.single (g ^ 0) (1 : k)))) = 0 := by
    change (ιReg k g hg 0 (j + 1) (j + 1) (zero_add (j + 1)) ≫
      mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (j + 1) j).hom _ = 0
    rw [ιReg_comp_d₁_zero]
    simp
  rw [h0, zero_add]
  apply Finset.sum_congr rfl
  intro r _
  have hcomp := ιReg_comp_d₁_succ k g hg r.val (j - r.val) j (by omega)
  have hstep : (mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G))
      (ComplexShape.down ℕ) (j + 1) j).hom
      ((ιReg k g hg (r.val + 1) (j + 1 - (r.val + 1)) (j + 1) (by omega)).hom
        ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
          (MonoidAlgebra.single (g ^ (r.val + 1)) (1 : k)))) =
      (ιReg k g hg r.val (j - r.val) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
        (((dReg k g hg r.val).hom (MonoidAlgebra.single 1 (1 : k))) ⊗ₜ[k]
          (MonoidAlgebra.single (g ^ (r.val + 1)) (1 : k))) := by
    rw [ιReg_congr k g hg rfl (Nat.succ_sub_succ j r.val) _ (by omega)]
    change (ιReg k g hg (r.val + 1) (j - r.val) (j + 1) (by omega) ≫
      mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (j + 1) j).hom _ = _
    rw [hcomp]
    rfl
  rw [hstep, dReg_hom_single k hcard g hg r.val 1, mul_one, TensorProduct.add_tmul, map_add]

private lemma awMap_comm_d2 {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hcard : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (j : ℕ) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    (awMap k g hg (j + 1) ≫
      mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (j + 1) j).hom (MonoidAlgebra.single 1 (1 : k)) =
      ∑ r : Fin (j + 1),
        ((ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
            ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single (g ^ (r : ℕ)) (1 : k))) +
         (ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
            ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single (g ^ ((r : ℕ) + 1)) (1 : k)))) := by
  intro P
  change (mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G))
    (ComplexShape.down ℕ) (j + 1) j).hom
    ((awMap k g hg (j + 1)).hom (MonoidAlgebra.single 1 (1 : k))) = _
  rw [awMap_one]
  dsimp only [awGen]
  rw [map_sum, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc]
  have hlast : (mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G))
      (ComplexShape.down ℕ) (j + 1) j).hom
      ((ιReg k g hg (j + 1) (j + 1 - (j + 1)) (j + 1) (by omega)).hom
        ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
          (MonoidAlgebra.single (g ^ (j + 1)) (1 : k)))) = 0 := by
    rw [ιReg_congr k g hg rfl (Nat.sub_self (j + 1)) _ (add_zero (j + 1))]
    change (ιReg k g hg (j + 1) 0 (j + 1) (add_zero (j + 1)) ≫
      mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (j + 1) j).hom _ = 0
    rw [ιReg_comp_d₂_zero]
    simp
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro r _
  have hsub : j + 1 - r.val = (j - r.val) + 1 := by omega
  have hcomp := ιReg_comp_d₂_succ k g hg r.val (j - r.val) j (by omega)
  have hstep : (mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G))
      (ComplexShape.down ℕ) (j + 1) j).hom
      ((ιReg k g hg r.val (j + 1 - r.val) (j + 1) (by omega)).hom
        ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
          (MonoidAlgebra.single (g ^ r.val) (1 : k)))) =
      (ιReg k g hg r.val (j - r.val) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
        ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
          ((dReg k g hg (j - r.val)).hom (MonoidAlgebra.single (g ^ r.val) (1 : k)))) := by
    rw [ιReg_congr k g hg rfl hsub _ (by omega)]
    change (ιReg k g hg r.val ((j - r.val) + 1) (j + 1) (by omega) ≫
      mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (j + 1) j).hom _ = _
    rw [hcomp]
    rfl
  rw [hstep, dReg_hom_single k hcard g hg (j - r.val) (g ^ r.val), pow_succ',
    TensorProduct.tmul_add, map_add]

private lemma awMap_comm {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hcard : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    (awMap k g hg i : P.complex.X i ⟶ (P.complex ⊗ P.complex).X i) ≫
      (P.complex ⊗ P.complex).d i j =
      P.complex.d i j ≫ (awMap k g hg j : P.complex.X j ⟶ (P.complex ⊗ P.complex).X j) := by
  intro P
  change j + 1 = i at hij
  subst hij
  change awMap k g hg (j + 1) ≫ (P.complex ⊗ P.complex).d (j + 1) j = dReg k g hg j ≫ awMap k g hg j
  apply regular_ext
  have hd_eq : (P.complex ⊗ P.complex).d (j + 1) j =
      mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (j + 1) j +
      mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (j + 1) j :=
    mapBifunctor.d_eq _ _ _ _ _ _
  have hLHS : (awMap k g hg (j + 1) ≫ (P.complex ⊗ P.complex).d (j + 1) j).hom
      (MonoidAlgebra.single 1 (1 : k)) =
      ∑ r : Fin (j + 1),
        ((ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
            ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single (g ^ (r : ℕ)) (1 : k))) +
         (ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
            ((MonoidAlgebra.single g (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single (g ^ ((r : ℕ) + 1)) (1 : k)))) := by
    rw [hd_eq, Preadditive.comp_add]
    change ((awMap k g hg (j + 1) ≫ mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (j + 1) j).hom (MonoidAlgebra.single 1 (1 : k))) +
      ((awMap k g hg (j + 1) ≫ mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (j + 1) j).hom (MonoidAlgebra.single 1 (1 : k))) = _
    rw [awMap_comm_d1 k hcard g hg j, awMap_comm_d2 k hcard g hg j, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have hcancel :
        (ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
            ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single (g ^ ((r : ℕ) + 1)) (1 : k))) +
        (ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
            ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
              (MonoidAlgebra.single (g ^ ((r : ℕ) + 1)) (1 : k))) = 0 :=
      charTwo_add_self (k := k) _
    calc
      _ = (ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
              ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
                (MonoidAlgebra.single (g ^ (r : ℕ)) (1 : k))) +
          (ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
              ((MonoidAlgebra.single g (1 : k)) ⊗ₜ[k]
                (MonoidAlgebra.single (g ^ ((r : ℕ) + 1)) (1 : k))) +
          ((ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
              ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
                (MonoidAlgebra.single (g ^ ((r : ℕ) + 1)) (1 : k))) +
           (ιReg k g hg r (j - r) j (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))).hom
              ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
                (MonoidAlgebra.single (g ^ ((r : ℕ) + 1)) (1 : k)))) := by abel
      _ = _ := by rw [hcancel, add_zero]
  exact hLHS.trans (awMap_comm_rhs k hcard g hg j).symm

private noncomputable def awHom {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hcard : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (Rep.FiniteCyclicGroup.resolution k g hg).complex ⟶
      (Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        (Rep.FiniteCyclicGroup.resolution k g hg).complex where
  f := awMap k g hg
  comm' i j hij := awMap_comm k hcard g hg i j hij

private noncomputable def coassocTerm {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n a b c : ℕ) (h : a + (b + c) = n) :
    ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
      ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        (Rep.FiniteCyclicGroup.resolution k g hg).complex)).X n :=
  (ιReg23 k g hg a b c n h).hom
    ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
      ((MonoidAlgebra.single (g ^ a) (1 : k)) ⊗ₜ[k]
        (MonoidAlgebra.single (g ^ (a + b)) (1 : k))))

private lemma coassocTerm_congr {G : Type} (k : Type) [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n a b c₁ c₂ : ℕ)
    (hc : c₁ = c₂) (h₁ : a + (b + c₁) = n) (h₂ : a + (b + c₂) = n) :
    coassocTerm k g hg n a b c₁ h₁ = coassocTerm k g hg n a b c₂ h₂ := by
  subst hc
  rfl

private lemma ιReg_comp_whiskerRight {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hcard : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (a b n : ℕ) (h : a + b = n) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    ιReg k g hg a b n h ≫ (awHom k hcard g hg ▷ P.complex).f n =
      (awMap k g hg a ▷ Rep.leftRegular k G) ≫ ιReg12 k g hg a b n h := by
  intro P
  have h0 := ι_mapBifunctorMap (awHom k hcard g hg) (𝟙 P.complex) (curriedTensor (Rep k G))
    (ComplexShape.down ℕ) a b n h
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp] at h0
  exact h0

private lemma ιReg_comp_whiskerLeft {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hcard : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (a b n : ℕ) (h : a + b = n) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    ιReg k g hg a b n h ≫ (P.complex ◁ awHom k hcard g hg).f n =
      (Rep.leftRegular k G ◁ awMap k g hg b) ≫ ιReg2 k g hg a b n h := by
  intro P
  have h0 := ι_mapBifunctorMap (𝟙 P.complex) (awHom k hcard g hg) (curriedTensor (Rep k G))
    (ComplexShape.down ℕ) a b n h
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h0
  exact h0

private lemma awHom_coassoc_lhs {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hcard : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    ((α_ P.complex P.complex P.complex).hom.f n).hom
      (((awHom k hcard g hg ▷ P.complex).f n).hom
        ((awMap k g hg n).hom (MonoidAlgebra.single 1 (1 : k)))) =
      ∑ m : Fin (n + 1), ∑ a : Fin (m.val + 1),
        coassocTerm k g hg n a.val (m.val - a.val) (n - m.val) (by omega) := by
  intro P
  rw [awMap_one]
  dsimp only [awGen]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hwh := ιReg_comp_whiskerRight k hcard g hg m.val (n - m.val) n
    (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))
  have hstep1 : ((awHom k hcard g hg ▷ P.complex).f n).hom
      ((ιReg k g hg m.val (n - m.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))).hom
        ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
          (MonoidAlgebra.single (g ^ m.val) (1 : k)))) =
      (ιReg12 k g hg m.val (n - m.val) n
        (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))).hom
        ((awGen k g hg m.val) ⊗ₜ[k] (MonoidAlgebra.single (g ^ m.val) (1 : k))) := by
    change (ιReg k g hg m.val (n - m.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)) ≫
      (awHom k hcard g hg ▷ P.complex).f n).hom _ = _
    rw [hwh]
    change (ιReg12 k g hg m.val (n - m.val) n _).hom
      (((awMap k g hg m.val).hom (MonoidAlgebra.single 1 (1 : k))) ⊗ₜ[k]
        (MonoidAlgebra.single (g ^ m.val) (1 : k))) = _
    rw [awMap_one]
  rw [hstep1]
  dsimp only [awGen]
  rw [TensorProduct.sum_tmul, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hma : a.val + (m.val - a.val) = m.val := Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)
  rw [ιReg12_assoc_apply k g hg a.val (m.val - a.val) m.val (n - m.val) n hma _ (by omega)]
  dsimp only [coassocTerm]
  rw [hma]

private lemma awHom_coassoc_rhs {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hcard : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    ((P.complex ◁ awHom k hcard g hg).f n).hom
      ((awMap k g hg n).hom (MonoidAlgebra.single 1 (1 : k))) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n - a.val + 1),
        coassocTerm k g hg n a.val b.val (n - a.val - b.val) (by omega) := by
  intro P
  rw [awMap_one]
  dsimp only [awGen]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hwh := ιReg_comp_whiskerLeft k hcard g hg a.val (n - a.val) n
    (Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt))
  have hstep1 : ((P.complex ◁ awHom k hcard g hg).f n).hom
      ((ιReg k g hg a.val (n - a.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt))).hom
        ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
          (MonoidAlgebra.single (g ^ a.val) (1 : k)))) =
      (ιReg2 k g hg a.val (n - a.val) n
        (Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt))).hom
        ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
          ((awMap k g hg (n - a.val)).hom (MonoidAlgebra.single (g ^ a.val) (1 : k)))) := by
    change (ιReg k g hg a.val (n - a.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)) ≫
      (P.complex ◁ awHom k hcard g hg).f n).hom _ = _
    rw [hwh]
    rfl
  have hga : (awMap k g hg (n - a.val)).hom (MonoidAlgebra.single (g ^ a.val) (1 : k)) =
      ∑ b : Fin (n - a.val + 1),
        (ιReg k g hg b.val (n - a.val - b.val) (n - a.val)
          (Nat.add_sub_of_le (Nat.le_of_lt_succ b.isLt))).hom
          ((MonoidAlgebra.single (g ^ a.val) (1 : k)) ⊗ₜ[k]
            (MonoidAlgebra.single (g ^ (a.val + b.val)) (1 : k))) := by
    rw [awMap_single]
    dsimp only [awGen]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [rep_hom_map_rho]
    congr 1
    rw [leftRegular_tensor_rho_single, mul_one, ← pow_add]
  rw [hstep1, hga, TensorProduct.tmul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hnb : b.val + (n - a.val - b.val) = n - a.val := Nat.add_sub_of_le (Nat.le_of_lt_succ b.isLt)
  exact ιReg2_apply_ιReg k g hg a.val b.val (n - a.val - b.val) (n - a.val) n hnb _ (by omega) _ _ _

private lemma awHom_coassoc {G : Type} (k : Type) [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hcard : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    let Δ := awHom k hcard g hg
    Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom = Δ ≫ P.complex ◁ Δ := by
  intro P Δ
  apply HomologicalComplex.hom_ext
  intro n
  change ((Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom).f n :
      Rep.leftRegular k G ⟶ _) =
    ((Δ ≫ P.complex ◁ Δ).f n : Rep.leftRegular k G ⟶ _)
  apply regular_ext
  have hbij :
      (∑ m : Fin (n + 1), ∑ a : Fin (m.val + 1),
        coassocTerm k g hg n a.val (m.val - a.val) (n - m.val) (by omega)) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n - a.val + 1),
        coassocTerm k g hg n a.val b.val (n - a.val - b.val) (by omega) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (x : Σ m : Fin (n + 1), Fin (m.val + 1)) _ =>
        (⟨⟨x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩,
          ⟨x.1.val - x.2.val, by dsimp only; have := x.1.isLt; have := x.2.isLt; omega⟩⟩ :
          Σ a : Fin (n + 1), Fin (n - a.val + 1)))
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · rintro ⟨m₁, a₁⟩ _ ⟨m₂, a₂⟩ _ heq
      have ha : a₁.val = a₂.val := congrArg (fun p => p.1.val) heq
      have hb : m₁.val - a₁.val = m₂.val - a₂.val := congrArg (fun p => p.2.val) heq
      have hm : m₁ = m₂ := Fin.ext (by have := a₁.isLt; have := a₂.isLt; omega)
      subst hm
      have ha' : a₁ = a₂ := Fin.ext ha
      subst ha'
      rfl
    · rintro ⟨a, b⟩ _
      refine ⟨⟨⟨a.val + b.val, by have := a.isLt; have := b.isLt; omega⟩,
        ⟨a.val, by dsimp only; omega⟩⟩, Finset.mem_univ _, ?_⟩
      apply Sigma.ext
      · exact Fin.ext rfl
      · exact heq_of_eq (Fin.ext (by dsimp only; omega))
    · rintro ⟨m, a⟩ _
      exact coassocTerm_congr k g hg n a.val (m.val - a.val) _ _
        (by dsimp only; have := m.isLt; have := a.isLt; omega) _ _
  exact (awHom_coassoc_lhs k hcard g hg n).trans (hbij.trans (awHom_coassoc_rhs k hcard g hg n).symm)

end Comultiplication

end OMA.Proof_mo_448220_R1_H1

theorem OMA.solution : OMA.R_mo_448220_R1.H1 := by
  intro G k _ _ _ _ hcard g hg
  exact ⟨OMA.Proof_mo_448220_R1_H1.awHom k hcard g hg, fun _ => rfl,
    OMA.Proof_mo_448220_R1_H1.awHom_coassoc k hcard g hg⟩
