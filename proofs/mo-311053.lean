import OMAStatements.S_mo_311053
import Mathlib

/-!
# Disproof of MO 311053 (Periodicity of cohomology)

Counterexample: let `G = Multiplicative (ZMod 2 × ZMod 2)` be the Klein four-group `V₄`,
let `I_G = ker (ε : ℤ[G] → ℤ)` be its augmentation ideal, and let `M = ℤ ⊕ I_G*` where
`I_G* = Hom_ℤ(I_G, ℤ)` carries the contragredient `G`-action.

1. Taking the direct sum of the augmentation short exact sequence `0 → I_G → ℤ[G] → ℤ → 0`
   and its `ℤ`-dual `0 → ℤ → ℤ[G] → I_G* → 0`, and using the explicit `G`-equivariant
   isomorphism `M' = Hom_ℤ(ℤ ⊕ I_G*, ℤ) ≅ I_G ⊕ ℤ`, we obtain a short exact sequence
   `0 → M' → ℤ[G]² → M → 0` with `F = Rep.free ℤ G Bool` free over `ℤ[G]`.
2. In degree `-1`, the element `(0, φ₀) ∈ M` where `φ₀(y) = y(1)` lies in `ker(N_M)`, and
   evaluating against `w = ∑_{g ∈ G} (g - 1) ∈ I_G` modulo `4` induces a homomorphism
   `Ĥ⁻¹(G, M) → ZMod 4` sending `2 • [(0, φ₀)]` to `2 ≠ 0`. Thus `Ĥ⁻¹(G, M)` is not `2`-torsion.
3. In degree `1`, `Ĥ¹(G, M) ≅ H¹(G, M)` is `2`-torsion: for every `1`-cocycle `c = (f₁, f₂)`,
   we have `f₁ = 0` and `2 • f₂ = d₀₁(ψ)` explicitly.
Hence `Ĥ¹(G, M) ≇ Ĥ⁻¹(G, M)`, refuting period-`2` periodicity of Tate cohomology.

Credit: @Andyi955
-/

namespace OMA.Mo311053Disproof

open CategoryTheory

/-- The Klein four-group `V₄ = Multiplicative (ZMod 2 × ZMod 2)`. -/
abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

lemma V4_mul_self (g : V4) : g * g = 1 := by
  decide +revert

lemma V4_inv_eq (g : V4) : g⁻¹ = g := by
  decide +revert

lemma V4_card : Fintype.card V4 = 4 := by
  decide

lemma coeff_zsmul (r : ℤ) (x : MonoidAlgebra ℤ V4) (h : V4) :
    (r • x).coeff h = r * x.coeff h := by
  rw [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

lemma coeff_sub_apply (x y : MonoidAlgebra ℤ V4) (h : V4) :
    (x - y).coeff h = x.coeff h - y.coeff h := by
  simp

lemma coeff_neg_apply (x : MonoidAlgebra ℤ V4) (h : V4) :
    (-x).coeff h = -x.coeff h := by
  simp

lemma coeff_sum_apply {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℤ V4) (h : V4) :
    (∑ i ∈ s, f i).coeff h = ∑ i ∈ s, (f i).coeff h := by
  simp [MonoidAlgebra.coeff_sum]

lemma coeff_single_apply (g h : V4) (r : ℤ) :
    (MonoidAlgebra.single g r).coeff h = if g = h then r else 0 := by
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma leftRegular_single_apply (g k : V4) (r : ℤ) :
    Representation.leftRegular ℤ V4 g (MonoidAlgebra.single k r) =
      MonoidAlgebra.single (g * k) r := by
  simp [Representation.leftRegular]

lemma leftRegular_apply_coeff (g h : V4) (x : MonoidAlgebra ℤ V4) :
    (Representation.leftRegular ℤ V4 g x).coeff h = x.coeff (g⁻¹ * h) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single k r =>
    rw [leftRegular_single_apply, coeff_single_apply, coeff_single_apply]
    by_cases hgh : g * k = h
    · have hk : k = g⁻¹ * h := by rw [← hgh, inv_mul_cancel_left]
      simp [hk]
    · have hk : k ≠ g⁻¹ * h := fun hc => hgh (by rw [hc, mul_inv_cancel_left])
      simp [hgh, hk]

/-- The augmentation map `ε : ℤ[V₄] → ℤ` summing all coefficients. -/
noncomputable def augMap : MonoidAlgebra ℤ V4 →ₗ[ℤ] ℤ where
  toFun x := ∑ g : V4, x.coeff g
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => coeff_zsmul r x g

lemma augMap_leftRegular (g : V4) (x : MonoidAlgebra ℤ V4) :
    augMap (Representation.leftRegular ℤ V4 g x) = augMap x := by
  simp only [augMap, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    ∑ h : V4, (Representation.leftRegular ℤ V4 g x).coeff h
      = ∑ h : V4, x.coeff (g⁻¹ * h) := by
          refine Finset.sum_congr rfl fun h _ => leftRegular_apply_coeff g h x
    _ = ∑ h : V4, x.coeff h :=
          Fintype.sum_bijective (g⁻¹ * ·) (Group.mulLeft_bijective g⁻¹) _ _ fun _ => rfl

/-- The augmentation ideal `I_G = ker ε ⊆ ℤ[V₄]`. -/
noncomputable def augKer : Submodule ℤ (MonoidAlgebra ℤ V4) :=
  LinearMap.ker augMap

/-- The `V₄`-representation on the augmentation ideal `I_G`. -/
noncomputable def augRep : Representation ℤ V4 augKer where
  toFun g :=
    { toFun := fun y => ⟨Representation.leftRegular ℤ V4 g y.1, by
        change augMap (Representation.leftRegular ℤ V4 g y.1) = 0
        rw [augMap_leftRegular]
        exact y.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul _ r x.1) }
  map_one' := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change Representation.leftRegular ℤ V4 1 y.1 = y.1
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change Representation.leftRegular ℤ V4 (g * h) y.1 =
      Representation.leftRegular ℤ V4 g (Representation.leftRegular ℤ V4 h y.1)
    simp

/-- The spanning elements `e_g = g - 1 ∈ I_G`. -/
noncomputable def eV (g : V4) : augKer :=
  ⟨MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single (1 : V4) (1 : ℤ), by
    change augMap (MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single (1 : V4) (1 : ℤ)) = 0
    simp [augMap, Finset.sum_sub_distrib]⟩

lemma augRep_eV_self (g : V4) : augRep g⁻¹ (eV g) = -eV g := by
  apply Subtype.ext
  change Representation.leftRegular ℤ V4 g⁻¹
      (MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single (1 : V4) (1 : ℤ)) =
    -(MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single (1 : V4) (1 : ℤ))
  rw [map_sub, leftRegular_single_apply, leftRegular_single_apply,
    inv_mul_cancel, mul_one, V4_inv_eq]
  abel

lemma augKer_eq_sum_eV (y : augKer) : y = ∑ g : V4, y.1.coeff g • eV g := by
  apply Subtype.ext
  apply MonoidAlgebra.ext
  ext h
  have hy : ∑ g : V4, y.1.coeff g = 0 := y.2
  rw [AddSubmonoidClass.coe_finsetSum, coeff_sum_apply]
  have hterm : ∀ g : V4, (y.1.coeff g • eV g).1.coeff h =
      (if g = h then y.1.coeff g else 0) - (if (1 : V4) = h then y.1.coeff g else 0) := fun g => by
    rw [SetLike.val_smul, coeff_zsmul]
    change y.1.coeff g *
        (MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single (1 : V4) (1 : ℤ)).coeff h = _
    rw [coeff_sub_apply, coeff_single_apply, coeff_single_apply]
    split_ifs <;> ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hh : (1 : V4) = h
  · simp [hh, hy]
  · simp [hh]

/-- The coordinate functional `y ↦ y.coeff g` on `I_G`. -/
noncomputable def coord (g : V4) : Module.Dual ℤ augKer where
  toFun y := y.1.coeff g
  map_add' x y := by simp
  map_smul' r x := by
    simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul]
    exact coeff_zsmul r x.1 g

lemma dual_eq_sum_coord (φ : Module.Dual ℤ augKer) :
    φ = ∑ g : V4, φ (eV g) • coord g := by
  apply LinearMap.ext
  intro y
  conv_lhs => rw [augKer_eq_sum_eV y]
  simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  change y.1.coeff g * φ (eV g) = φ (eV g) * y.1.coeff g
  ring

/-- The norm element `c • ∑_{g ∈ V₄} g ∈ ℤ[V₄]`. -/
noncomputable def normElem (c : ℤ) : MonoidAlgebra ℤ V4 :=
  ∑ h : V4, MonoidAlgebra.single h c

lemma normElem_coeff (c : ℤ) (h : V4) : (normElem c).coeff h = c := by
  simp [normElem]

lemma leftRegular_normElem (g : V4) (c : ℤ) :
    Representation.leftRegular ℤ V4 g (normElem c) = normElem c := by
  apply MonoidAlgebra.ext
  ext h
  rw [leftRegular_apply_coeff, normElem_coeff, normElem_coeff]

/-- The `G`-equivariant surjection `q : ℤ[V₄] → I_G*`, `q(x)(y) = ∑_{h ∈ V₄} x(h) y(h)`. -/
noncomputable def qMap : MonoidAlgebra ℤ V4 →ₗ[ℤ] Module.Dual ℤ augKer where
  toFun x :=
    { toFun := fun y => ∑ h : V4, x.coeff h * y.1.coeff h
      map_add' := fun y₁ y₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by rw [coeff_zsmul]; ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => by rw [coeff_zsmul]; ring

lemma qMap_leftRegular (g : V4) (x : MonoidAlgebra ℤ V4) :
    qMap (Representation.leftRegular ℤ V4 g x) = augRep.dual g (qMap x) := by
  apply LinearMap.ext
  intro y
  change ∑ h : V4, (Representation.leftRegular ℤ V4 g x).coeff h * y.1.coeff h =
    ∑ h : V4, x.coeff h * (Representation.leftRegular ℤ V4 g⁻¹ y.1).coeff h
  calc
    ∑ h : V4, (Representation.leftRegular ℤ V4 g x).coeff h * y.1.coeff h
      = ∑ h : V4, x.coeff (g⁻¹ * h) * y.1.coeff h := by
          refine Finset.sum_congr rfl fun h _ => by rw [leftRegular_apply_coeff]
    _ = ∑ h : V4, x.coeff h * y.1.coeff (g * h) := by
          refine Fintype.sum_bijective (g⁻¹ * ·) (Group.mulLeft_bijective g⁻¹) _ _ fun h => ?_
          simp
    _ = ∑ h : V4, x.coeff h * (Representation.leftRegular ℤ V4 g⁻¹ y.1).coeff h := by
          refine Finset.sum_congr rfl fun h _ => by
            rw [leftRegular_apply_coeff, inv_inv]

lemma qMap_normElem (c : ℤ) : qMap (normElem c) = 0 := by
  apply LinearMap.ext
  intro y
  change ∑ h : V4, (normElem c).coeff h * y.1.coeff h = 0
  have hy : ∑ h : V4, y.1.coeff h = 0 := y.2
  simp [normElem_coeff, ← Finset.mul_sum, hy]

lemma qMap_eq_zero_iff (x : MonoidAlgebra ℤ V4) :
    qMap x = 0 ↔ ∃ c : ℤ, x = normElem c := by
  constructor
  · intro hx
    refine ⟨x.coeff 1, ?_⟩
    apply MonoidAlgebra.ext
    ext g
    rw [normElem_coeff]
    have h0 : (qMap x) (eV g) = 0 := by rw [hx]; rfl
    change ∑ h : V4, x.coeff h *
        (MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single (1 : V4) (1 : ℤ)).coeff h = 0 at h0
    simp only [coeff_sub_apply, coeff_single_apply, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    linarith
  · rintro ⟨c, rfl⟩
    exact qMap_normElem c

lemma qMap_surjective : Function.Surjective qMap := by
  intro φ
  refine ⟨∑ h : V4, MonoidAlgebra.single h (φ (eV h)), ?_⟩
  apply LinearMap.ext
  intro y
  change ∑ h : V4, (∑ k : V4, MonoidAlgebra.single k (φ (eV k))).coeff h * y.1.coeff h = φ y
  conv_rhs => rw [augKer_eq_sum_eV y]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun h _ => by
    rw [coeff_sum_apply]
    simp only [coeff_single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- The counterexample module `M = ℤ × I_G*`. -/
abbrev MType : Type := ℤ × Module.Dual ℤ augKer

/-- The `V₄`-representation on `M = ℤ × I_G*`. -/
noncomputable def ρM : Representation ℤ V4 MType :=
  (Representation.trivial ℤ V4 ℤ).prod augRep.dual

/-- Bundled representation `M` in `Rep ℤ V₄`. -/
noncomputable abbrev MRep : Rep ℤ V4 := Rep.of ρM

/-- Bundled free `ℤ[V₄]`-module `F = ℤ[V₄]²` on basis `Bool`. -/
noncomputable abbrev FRep : Rep ℤ V4 := Rep.free ℤ V4 Bool

/-- The explicit `G`-equivariant linear map `Θ : I_G × ℤ →ₗ[ℤ] M*`. -/
noncomputable def thetaMap : (augKer × ℤ) →ₗ[ℤ] Module.Dual ℤ MType where
  toFun p :=
    { toFun := fun m => p.2 * m.1 + m.2 p.1
      map_add' := fun m₁ m₂ => by simp [mul_add]; ring
      map_smul' := fun r m => by simp; ring }
  map_add' p₁ p₂ := by
    apply LinearMap.ext
    intro m
    simp [add_mul]
    ring
  map_smul' r p := by
    apply LinearMap.ext
    intro m
    simp
    ring

/-- The inverse map `Θ⁻¹ : M* →ₗ[ℤ] I_G × ℤ`. -/
noncomputable def thetaInv : Module.Dual ℤ MType →ₗ[ℤ] (augKer × ℤ) where
  toFun α := (∑ g : V4, α (0, coord g) • eV g, α (1, 0))
  map_add' α β := by
    apply Prod.ext
    · simp [add_smul, Finset.sum_add_distrib]
    · simp
  map_smul' r α := by
    apply Prod.ext
    · simp [mul_smul, Finset.smul_sum]
    · simp

lemma thetaInv_thetaMap (p : augKer × ℤ) : thetaInv (thetaMap p) = p := by
  rcases p with ⟨y, c⟩
  apply Prod.ext
  · change ∑ g : V4, (c * 0 + coord g y) • eV g = y
    simp only [mul_zero, zero_add]
    exact (augKer_eq_sum_eV y).symm
  · change c * 1 + (0 : Module.Dual ℤ augKer) y = c
    simp

lemma thetaMap_thetaInv (α : Module.Dual ℤ MType) : thetaMap (thetaInv α) = α := by
  apply LinearMap.ext
  rintro ⟨a, φ⟩
  change α (1, 0) * a + φ (∑ g : V4, α (0, coord g) • eV g) = α (a, φ)
  have h1 : α (a, 0) = a * α (1, 0) := by
    have : (a, (0 : Module.Dual ℤ augKer)) = a • ((1 : ℤ), (0 : Module.Dual ℤ augKer)) := by
      apply Prod.ext <;> simp
    rw [this, map_smul, smul_eq_mul]
  have h2 : φ (∑ g : V4, α (0, coord g) • eV g) = α (0, φ) := by
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    conv_rhs => rw [dual_eq_sum_coord φ]
    have h0 : ((0 : ℤ), ∑ g : V4, φ (eV g) • coord g) =
        ∑ g : V4, φ (eV g) • ((0 : ℤ), coord g) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    rw [h0, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hsplit : (a, φ) = (a, (0 : Module.Dual ℤ augKer)) + (0, φ) := by
    apply Prod.ext <;> simp
  rw [hsplit, map_add, h1, h2]
  ring

lemma thetaMap_comm (g : V4) (p : augKer × ℤ) :
    thetaMap (augRep g p.1, p.2) = ρM.dual g (thetaMap p) := by
  apply LinearMap.ext
  rintro ⟨a, φ⟩
  change p.2 * a + φ (augRep g p.1) = p.2 * a + (augRep.dual g⁻¹ φ) p.1
  simp [Representation.dual_apply, Module.Dual.transpose_apply]

lemma thetaInv_comm (g : V4) (α : Module.Dual ℤ MType) :
    thetaInv (ρM.dual g α) = (augRep g (thetaInv α).1, (thetaInv α).2) := by
  have h := thetaMap_comm g (thetaInv α)
  rw [thetaMap_thetaInv] at h
  have := congrArg thetaInv h.symm
  rw [thetaInv_thetaMap] at this
  exact this

/-- The inclusion morphism `f : M' ⟶ F` in `Rep ℤ V₄`. -/
noncomputable def fHom : Rep.of ρM.dual ⟶ FRep :=
  Rep.ofHom
    { toFun := fun α =>
        Finsupp.single false (thetaInv α).1.1 + Finsupp.single true (normElem (thetaInv α).2)
      map_add' := fun α β => by
        simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, Finsupp.single_add]
        have hn : normElem ((thetaInv α).2 + (thetaInv β).2) =
            normElem (thetaInv α).2 + normElem (thetaInv β).2 := by
          apply MonoidAlgebra.ext; ext h; simp [normElem_coeff]
        rw [hn, Finsupp.single_add]
        abel
      map_smul' := fun r α => by
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply,
          Finsupp.smul_single, smul_add]
        have hn : normElem (r • (thetaInv α).2) = r • normElem (thetaInv α).2 := by
          apply MonoidAlgebra.ext; ext h; rw [coeff_zsmul, normElem_coeff, normElem_coeff]; rfl
        rw [hn]
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro α
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          thetaInv_comm, map_add, Representation.finsupp_single, leftRegular_normElem]
        rfl }

/-- The projection morphism `g : F ⟶ M` in `Rep ℤ V₄`. -/
noncomputable def gHom : FRep ⟶ MRep :=
  Rep.ofHom
    { toFun := fun u => (augMap (u false), qMap (u true))
      map_add' := fun u v => by
        apply Prod.ext <;> simp
      map_smul' := fun r u => by
        apply Prod.ext
        · change augMap ((r • u) false) = r • augMap (u false)
          rw [Finsupp.coe_smul, Pi.smul_apply, map_smul]
        · change qMap ((r • u) true) = r • qMap (u true)
          rw [Finsupp.coe_smul, Pi.smul_apply, map_smul]
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro u
        apply Prod.ext
        · change augMap ((Representation.free ℤ V4 Bool g u) false) = augMap (u false)
          induction u using Finsupp.induction_linear with
          | zero => simp
          | add x y hx hy => simp [hx, hy]
          | single b x =>
            cases b
            · simp [Representation.finsupp_single, augMap_leftRegular]
            · simp [Representation.finsupp_single]
        · change qMap ((Representation.free ℤ V4 Bool g u) true) =
            augRep.dual g (qMap (u true))
          induction u using Finsupp.induction_linear with
          | zero => simp
          | add x y hx hy => simp [hx, hy]
          | single b x =>
            cases b
            · simp [Representation.finsupp_single]
            · simp [Representation.finsupp_single, qMap_leftRegular] }

lemma fHom_comp_gHom : fHom ≫ gHom = 0 := by
  ext1
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun α => ?_)
  change (augMap ((Finsupp.single false (thetaInv α).1.1 +
      Finsupp.single true (normElem (thetaInv α).2)) false),
    qMap ((Finsupp.single false (thetaInv α).1.1 +
      Finsupp.single true (normElem (thetaInv α).2)) true)) = 0
  have h1 : augMap (thetaInv α).1.1 = 0 := (thetaInv α).1.2
  have h2 : qMap (normElem (thetaInv α).2) = 0 := qMap_normElem _
  apply Prod.ext
  · simp [h1]
  · simp [h2]

lemma fHom_injective : Function.Injective fHom.hom := by
  intro α β h
  have hfalse : (fHom.hom α) false = (fHom.hom β) false := congrFun (congrArg DFunLike.coe h) false
  have htrue : (fHom.hom α) true = (fHom.hom β) true := congrFun (congrArg DFunLike.coe h) true
  simp only [fHom, Rep.hom_ofHom, Representation.IntertwiningMap.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : true ≠ false),
    Finsupp.single_eq_of_ne (by decide : false ≠ true), add_zero, zero_add] at hfalse htrue
  have hc : (thetaInv α).2 = (thetaInv β).2 := by
    have := congrArg (fun x : MonoidAlgebra ℤ V4 => x.coeff (1 : V4)) htrue
    simpa [normElem_coeff] using this
  have hti : thetaInv α = thetaInv β := Prod.ext (Subtype.ext hfalse) hc
  have := congrArg thetaMap hti
  rwa [thetaMap_thetaInv, thetaMap_thetaInv] at this

lemma gHom_surjective : Function.Surjective gHom.hom := by
  rintro ⟨a, φ⟩
  rcases qMap_surjective φ with ⟨x, rfl⟩
  refine ⟨Finsupp.single false (MonoidAlgebra.single (1 : V4) a) + Finsupp.single true x, ?_⟩
  apply Prod.ext
  · change augMap ((Finsupp.single false (MonoidAlgebra.single (1 : V4) a) +
      Finsupp.single true x) false) = a
    simp [augMap]
  · change qMap ((Finsupp.single false (MonoidAlgebra.single (1 : V4) a) +
      Finsupp.single true x) true) = qMap x
    simp

lemma shortExact_seq : (ShortComplex.mk fHom gHom fHom_comp_gHom).ShortExact := by
  have : Mono fHom := (Rep.mono_iff_injective fHom).2 fHom_injective
  have : Epi gHom := (Rep.epi_iff_surjective gHom).2 gHom_surjective
  refine ShortComplex.ShortExact.mk ?_
  rw [← ShortComplex.exact_map_iff_of_faithful _ (Rep.RepToAction ℤ V4 ⋙ Action.forget (ModuleCat ℤ) V4)]
  rw [ShortComplex.moduleCat_exact_iff]
  intro (u : Bool →₀ MonoidAlgebra ℤ V4) hu
  have h1 : augMap (u false) = 0 := congrArg Prod.fst (hu : (augMap (u false), qMap (u true)) = 0)
  have h2 : qMap (u true) = 0 := congrArg Prod.snd (hu : (augMap (u false), qMap (u true)) = 0)
  rcases (qMap_eq_zero_iff (u true)).1 h2 with ⟨c, hc⟩
  refine ⟨thetaMap (⟨u false, h1⟩, c), ?_⟩
  change Finsupp.single false (thetaInv (thetaMap (⟨u false, h1⟩, c))).1.1 +
    Finsupp.single true (normElem (thetaInv (thetaMap (⟨u false, h1⟩, c))).2) = u
  rw [thetaInv_thetaMap]
  ext b
  cases b
  · simp
  · simp [hc]

/-! ### Part 1: `Ĥ⁻¹(V₄, M)` is not `2`-torsion -/

/-- The explicit short complex computing `Ĥ⁻¹(V₄, M)`. -/
noncomputable def scNeg1 : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (groupHomology.d₁₀ MRep) MRep.norm.toModuleCatHom (Rep.comp_eq_zero MRep)

/-- Isomorphism between `(tateComplex MRep).sc (-1)` and `scNeg1`. -/
noncomputable def isoScNeg1 : (tateComplex MRep).sc (-1) ≅ scNeg1 :=
  (tateComplex MRep).isoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    ShortComplex.isoMk
      ((TateCohomology.tateComplex.evalNeg 1).app MRep ≪≫ groupHomology.chainsIso₁ MRep)
      ((TateCohomology.tateComplex.evalNeg 0).app MRep ≪≫ groupHomology.chainsIso₀ MRep)
      ((TateCohomology.tateComplex.evalNonneg 0).app MRep ≪≫ groupCohomology.cochainsIso₀ MRep)
      (by
        dsimp [HomologicalComplex.sc', scNeg1, TateCohomology.tateComplex.evalNeg]
        change (groupHomology.chainsIso₁ MRep).hom ≫ groupHomology.d₁₀ MRep =
          (groupHomology.inhomogeneousChains MRep).d 1 0 ≫ (groupHomology.chainsIso₀ MRep).hom
        exact groupHomology.comp_d₁₀_eq MRep)
      (by
        dsimp [HomologicalComplex.sc', scNeg1, TateCohomology.tateComplex.evalNeg,
          TateCohomology.tateComplex.evalNonneg]
        change (groupHomology.chainsIso₀ MRep).hom ≫ MRep.norm.toModuleCatHom =
          MRep.tateNorm ≫ (groupCohomology.cochainsIso₀ MRep).hom
        simp [Rep.tateNorm])

/-- Isomorphism `Ĥ⁻¹(V₄, M) ≅ ker(N_M) ⧸ im(d₁₀)`. -/
noncomputable def isoTateNeg1 :
    tateCohomology MRep (-1) ≅ scNeg1.moduleCatLeftHomologyData.H :=
  ((tateComplex MRep).sc (-1)).leftHomologyIso.symm ≪≫
    ShortComplex.leftHomologyMapIso' isoScNeg1 _ scNeg1.moduleCatLeftHomologyData

/-- The element `w = ∑_{g ∈ V₄} (g - 1) ∈ I_G`. -/
noncomputable def wAug : augKer := ∑ g : V4, eV g

lemma augRep_wAug_sub (h : V4) :
    augRep h⁻¹ wAug - wAug = (4 : ℤ) • (-eV h⁻¹) := by
  apply Subtype.ext
  apply MonoidAlgebra.ext
  ext k
  have hw : ∀ g : V4, (eV g).1 =
      MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single (1 : V4) (1 : ℤ) := fun _ => rfl
  change (Representation.leftRegular ℤ V4 h⁻¹ (∑ g : V4, (eV g).1) - ∑ g : V4, (eV g).1).coeff k =
    ((4 : ℤ) • -(MonoidAlgebra.single h⁻¹ (1 : ℤ) - MonoidAlgebra.single (1 : V4) (1 : ℤ))).coeff k
  rw [map_sum, coeff_sub_apply, coeff_sum_apply, coeff_sum_apply, coeff_zsmul, coeff_neg_apply,
    coeff_sub_apply, coeff_single_apply, coeff_single_apply]
  have hL : ∀ g : V4,
      (Representation.leftRegular ℤ V4 h⁻¹ (eV g).1).coeff k =
        (if h⁻¹ * g = k then (1 : ℤ) else 0) - (if h⁻¹ = k then (1 : ℤ) else 0) := fun g => by
    rw [hw, map_sub, leftRegular_single_apply, leftRegular_single_apply, mul_one,
      coeff_sub_apply, coeff_single_apply, coeff_single_apply]
  have hR : ∀ g : V4,
      (eV g).1.coeff k =
        (if g = k then (1 : ℤ) else 0) - (if (1 : V4) = k then (1 : ℤ) else 0) := fun g => by
    rw [hw, coeff_sub_apply, coeff_single_apply, coeff_single_apply]
  simp_rw [hL, hR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, V4_card,
    nsmul_eq_mul, Nat.cast_ofNat]
  have hbij : (∑ g : V4, if h⁻¹ * g = k then (1 : ℤ) else 0) =
      ∑ g : V4, if g = k then (1 : ℤ) else 0 :=
    Fintype.sum_bijective (h⁻¹ * ·) (Group.mulLeft_bijective h⁻¹) _ _ fun _ => rfl
  rw [hbij]
  split_ifs <;> ring

lemma wAug_coeff_one : wAug.1.coeff 1 = -3 := by
  change (∑ g : V4, (MonoidAlgebra.single g (1 : ℤ) -
      MonoidAlgebra.single (1 : V4) (1 : ℤ))).coeff 1 = -3
  rw [coeff_sum_apply]
  simp only [coeff_sub_apply, coeff_single_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, V4_card]
  norm_num

/-- Functional `M →ₗ[ℤ] ZMod 4` sending `(a, φ) ↦ (φ w : ZMod 4)`, vanishing on `im(d₁₀)`. -/
noncomputable def detectMap : MType →ₗ[ℤ] ZMod 4 where
  toFun m := (m.2 wAug : ZMod 4)
  map_add' x y := by simp
  map_smul' r x := by simp

lemma detectMap_d10 (u : V4 →₀ MType) : detectMap (groupHomology.d₁₀ MRep u) = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, add_zero]
  | single g m =>
    rw [groupHomology.d₁₀_single]
    change (((augRep.dual g⁻¹ m.2 - m.2) wAug : ℤ) : ZMod 4) = 0
    have hsub : (augRep.dual g⁻¹ m.2 - m.2) wAug = m.2 (augRep g wAug - wAug) := by
      simp [Representation.dual_apply, Module.Dual.transpose_apply]
    have h4 : augRep g wAug - wAug = (4 : ℤ) • (-eV g) := by
      simpa [V4_inv_eq] using augRep_wAug_sub g
    rw [hsub, h4, map_smul, map_neg, smul_eq_mul, Int.cast_mul, Int.cast_neg]
    have h4z : ((4 : ℤ) : ZMod 4) = 0 := rfl
    rw [h4z, zero_mul]

lemma norm_zero_coord_one : scNeg1.g ((0 : ℤ), coord 1) = 0 := by
  apply Prod.ext
  · change ∑ g : V4, (0 : ℤ) = 0
    simp
  · apply LinearMap.ext
    intro y
    change ∑ g : V4, (augRep.dual g (coord 1)) y = 0
    have hsum : ∑ g : V4, (augRep.dual g (coord 1)) y = ∑ g : V4, y.1.coeff g := by
      refine Finset.sum_congr rfl fun g _ => ?_
      change (Representation.leftRegular ℤ V4 g⁻¹ y.1).coeff 1 = y.1.coeff g
      rw [leftRegular_apply_coeff, inv_inv, mul_one]
    rw [hsum]
    exact y.2

lemma exists_not_two_torsion_tateNeg1 :
    ∃ x : tateCohomology MRep (-1), (2 : ℤ) • x ≠ 0 := by
  let k0 : scNeg1.moduleCatLeftHomologyData.K :=
    ⟨((0 : ℤ), coord 1), norm_zero_coord_one⟩
  let h0 : scNeg1.moduleCatLeftHomologyData.H :=
    scNeg1.moduleCatLeftHomologyData.π k0
  let φK : scNeg1.moduleCatLeftHomologyData.K ⟶ ModuleCat.of ℤ (ZMod 4) :=
    ModuleCat.ofHom (detectMap.comp (LinearMap.ker scNeg1.g.hom).subtype)
  have hφK : scNeg1.moduleCatLeftHomologyData.f' ≫ φK = 0 := by
    ext u
    exact detectMap_d10 u
  let D : scNeg1.moduleCatLeftHomologyData.H ⟶ ModuleCat.of ℤ (ZMod 4) :=
    scNeg1.moduleCatLeftHomologyData.descH φK hφK
  refine ⟨isoTateNeg1.inv h0, ?_⟩
  intro hzero
  have hh0 : (2 : ℤ) • h0 = 0 := by
    have := congrArg isoTateNeg1.hom hzero
    simpa [map_zsmul] using this
  have hD0 : D ((2 : ℤ) • h0) = 0 := by rw [hh0, map_zero]
  have hDval : D ((2 : ℤ) • h0) = (2 : ZMod 4) := by
    rw [map_zsmul]
    have hDh0 : D h0 = φK k0 := by
      change (scNeg1.moduleCatLeftHomologyData.π ≫ D) k0 = φK k0
      rw [ShortComplex.LeftHomologyData.π_descH]
    rw [hDh0]
    change (2 : ℤ) • ((wAug.1.coeff 1 : ℤ) : ZMod 4) = (2 : ZMod 4)
    rw [wAug_coeff_one]
    decide
  rw [hDval] at hD0
  exact absurd hD0 (by decide)

/-! ### Part 2: `Ĥ¹(V₄, M)` is `2`-torsion -/

lemma two_torsion_H1 (y : groupCohomology.H1 MRep) : (2 : ℤ) • y = 0 := by
  induction y using groupCohomology.H1_induction_on with
  | h c =>
    have hsmul : (2 : ℤ) • groupCohomology.H1π MRep c =
        groupCohomology.H1π MRep ((2 : ℤ) • c) := (map_zsmul _ _ _).symm
    rw [hsmul, groupCohomology.H1π_eq_zero_iff]
    have hc : ∀ g h : V4, ρM g (c.1 h) - c.1 (g * h) + c.1 g = 0 := fun g h => by
      have hd : groupCohomology.d₁₂ MRep c.1 = 0 := c.2
      exact congrFun hd (g, h)
    let f1 : V4 → ℤ := fun g => (c.1 g).1
    let f2 : V4 → Module.Dual ℤ augKer := fun g => (c.1 g).2
    have hf1_mul : ∀ g h : V4, f1 (g * h) = f1 h + f1 g := fun g h => by
      have h0 := congrArg Prod.fst (hc g h)
      change f1 h - f1 (g * h) + f1 g = 0 at h0
      linarith
    have hf1_zero : ∀ g : V4, f1 g = 0 := fun g => by
      have h1 : f1 1 = 0 := by
        have := hf1_mul 1 1
        simp at this
        exact this
      have h2 := hf1_mul g g
      rw [V4_mul_self, h1] at h2
      linarith
    have hf2_mul : ∀ g h : V4, f2 (g * h) = augRep.dual g (f2 h) + f2 g := fun g h => by
      have h0 := congrArg Prod.snd (hc g h)
      change augRep.dual g (f2 h) - f2 (g * h) + f2 g = 0 at h0
      exact (sub_eq_zero.1 (by rwa [sub_add_eq_add_sub] at h0)).symm
    let S : Module.Dual ℤ augKer := ∑ h : V4, f2 h
    have hS_shift : ∀ g : V4, S = augRep.dual g S + (4 : ℤ) • f2 g := fun g => by
      calc
        S = ∑ h : V4, f2 (g * h) :=
            (Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ fun _ => rfl).symm
        _ = ∑ h : V4, (augRep.dual g (f2 h) + f2 g) :=
            Finset.sum_congr rfl fun h _ => hf2_mul g h
        _ = augRep.dual g S + (4 : ℤ) • f2 g := by
            rw [Finset.sum_add_distrib, ← map_sum (augRep.dual g), Finset.sum_const,
              Finset.card_univ, V4_card]
            rfl
    have hS_eV : ∀ g : V4, S (eV g) = 2 * f2 g (eV g) := fun g => by
      have h1 := congrArg (fun φ : Module.Dual ℤ augKer => φ (eV g)) (hS_shift g)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
        augRep_eV_self, map_neg] at h1
      linarith
    let ψ : Module.Dual ℤ augKer :=
      { toFun := fun y => -∑ g : V4, y.1.coeff g * f2 g (eV g)
        map_add' := fun y₁ y₂ => by
          simp [add_mul, Finset.sum_add_distrib]
          ring
        map_smul' := fun r y => by
          simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun g _ => by rw [coeff_zsmul]; ring }
    have h2ψ : (2 : ℤ) • ψ = -S := by
      apply LinearMap.ext
      intro y
      change 2 * (-∑ g : V4, y.1.coeff g * f2 g (eV g)) = -S y
      conv_rhs => rw [augKer_eq_sum_eV y]
      simp only [map_sum, map_smul, smul_eq_mul, hS_eV, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun g _ => by ring
    refine ⟨(0, ψ), ?_⟩
    funext g
    apply Prod.ext
    · change (0 : ℤ) - 0 = 2 * f1 g
      rw [hf1_zero g]
      ring
    · apply LinearMap.ext
      intro y
      change (augRep.dual g ψ - ψ) y = 2 * f2 g y
      have h2eq : 2 * (augRep.dual g ψ - ψ) y = 2 * (2 * f2 g y) := by
        have hstep : 2 * (augRep.dual g ψ - ψ) y =
            (augRep.dual g ((2 : ℤ) • ψ) - (2 : ℤ) • ψ) y := by
          simp
          ring
        rw [hstep, h2ψ]
        have hsh := congrArg (fun φ : Module.Dual ℤ augKer => φ y) (hS_shift g)
        simp only [LinearMap.sub_apply, map_neg, LinearMap.neg_apply,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hsh ⊢
        linarith
      linarith

lemma two_torsion_tate1 (y : tateCohomology MRep 1) : (2 : ℤ) • y = 0 := by
  let e : tateCohomology MRep 1 ≅ groupCohomology MRep 1 :=
    (TateCohomology.isoGroupCohomology (R := ℤ) (G := V4) 1).app MRep
  have h0 : (2 : ℤ) • e.hom y = 0 := two_torsion_H1 (e.hom y)
  have h1 := congrArg e.inv h0
  simpa [map_zsmul] using h1

end OMA.Mo311053Disproof

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311053.main) := by
  intro hmain
  have hper := hmain
    OMA.Mo311053Disproof.V4
    OMA.Mo311053Disproof.MType
    OMA.Mo311053Disproof.ρM
    Bool
    OMA.Mo311053Disproof.fHom
    OMA.Mo311053Disproof.gHom
    OMA.Mo311053Disproof.fHom_comp_gHom
    OMA.Mo311053Disproof.shortExact_seq
    (-1)
  rcases hper with ⟨e⟩
  rcases OMA.Mo311053Disproof.exists_not_two_torsion_tateNeg1 with ⟨x, hx⟩
  have h1 : (2 : ℤ) • e.inv x = 0 := OMA.Mo311053Disproof.two_torsion_tate1 (e.inv x)
  have h2 : (2 : ℤ) • x = 0 := by
    have := congrArg e.hom h1
    simpa [map_zsmul] using this
  exact hx h2
