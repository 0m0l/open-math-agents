import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1
import Mathlib

/-!
# Odd order: from two maximal subgroups to the field configuration

The field configuration of Bender and Glauberman, Appendix C, is cut in the way of Peterfalvi,
*Character Theory for the Odd Order Theorem*, Sections 13 and 14.

* `H1`: the pair of maximal subgroups `N(P) = P U W₁` and `N(Q) = Q V W₂` exists, with the orders
  of (14.4) and (14.6), and each other maximal subgroup is a Frobenius group. This is the rest of
  the local analysis and the character theory up to (14.6). It is deep.
* `H2`: a conjugate of `W₂` by an element of `Q` normalizes `U` and acts freely on it. This is the
  comparison of the maximal subgroups over `N(U)` and `N(V)`, (14.7) to (14.16).

The proof here gives the rest of (14.7) and all of the field: the congruences modulo `p` and `q`
find the order of `U` and the coprimality, the commuting algebra of `U` on `P` is a field with
`p ^ q` elements, and `U` is the group of elements of norm one.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1

/-- Index `true` is for `P`, `U`, `W₁` and `p`; index `false` is for `Q`, `V`, `W₂` and `q`.
`N(P) = P U W₁` and `N(Q) = Q V W₂` are maximal, `P` and `Q` are elementary abelian of orders
`p ^ q` and `q ^ p`, `U` and `V` are abelian and act freely on them, `W₁` of order `q` and `W₂` of
order `p` act freely on `U` and `V`, and each other maximal subgroup is a Frobenius group.

**The pair of maximal subgroups exists** in a minimal simple group of odd order that satisfies
the conclusion of the uniqueness theorem. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∃ (p : Bool → ℕ) (P U W : Bool → Subgroup S), p false < p true ∧
    (∀ i, (p i).Prime ∧ (∀ a ∈ P i, ∀ b ∈ P i, a * b = b * a) ∧ (∀ a ∈ P i, a ^ p i = 1) ∧
    Nat.card (P i) = p i ^ p !i ∧ (∀ a ∈ U i, ∀ b ∈ U i, a * b = b * a) ∧
    U i ≤ normalizer (P i : Set S) ∧ (∀ u ∈ U i, u ≠ 1 → ∀ x ∈ P i, u * x = x * u → x = 1) ∧
    Nat.card (W i) = p !i ∧ W i ≤ normalizer (U i : Set S) ∧
    (∀ a ∈ W i, a ≠ 1 → ∀ u ∈ U i, a * u = u * a → u = 1) ∧ W (!i) ≤ P i ∧
    IsCoatom (normalizer (P i : Set S)) ∧
    Nat.card (normalizer (P i : Set S)) = Nat.card (P i) * Nat.card (U i) * p !i ∧
    ¬ normalizer (U i : Set S) ≤ normalizer (P i : Set S) ∧
    ∀ g, g ∉ normalizer (P i : Set S) → ∀ x ∈ P i, g * x * g⁻¹ ∈ P i → x = 1) ∧
    (∀ a ∈ W true, ∀ b ∈ W false, a * b = b * a) ∧
    normalizer (P true : Set S) ⊓ normalizer (P false : Set S) = W true ⊔ W false ∧
    Nat.card (U false) = (p false ^ p true - 1) / (p false - 1) ∧
    (Nat.card (U true) = (p true ^ p false - 1) / (p true - 1) ∨ p false ∣ p true - 1 ∧
    Nat.card (U true) * p false = (p true ^ p false - 1) / (p true - 1)) ∧
    ∀ M : Subgroup S, IsCoatom M →
    (∃ i g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ normalizer (P i : Set S)) ∨
    ∃ K ≤ M, K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
      ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K

/-- **The conjugate of `W₂`**: in a minimal simple group of odd order with a pair of maximal
subgroups, a conjugate of `W₂` by an element of `Q` normalizes `U` and acts freely on it. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  ∀ (p : Bool → ℕ) (P U W : Bool → Subgroup S), p false < p true →
    ((∀ i, (p i).Prime ∧ (∀ a ∈ P i, ∀ b ∈ P i, a * b = b * a) ∧ (∀ a ∈ P i, a ^ p i = 1) ∧
    Nat.card (P i) = p i ^ p !i ∧ (∀ a ∈ U i, ∀ b ∈ U i, a * b = b * a) ∧
    U i ≤ normalizer (P i : Set S) ∧ (∀ u ∈ U i, u ≠ 1 → ∀ x ∈ P i, u * x = x * u → x = 1) ∧
    Nat.card (W i) = p !i ∧ W i ≤ normalizer (U i : Set S) ∧
    (∀ a ∈ W i, a ≠ 1 → ∀ u ∈ U i, a * u = u * a → u = 1) ∧ W (!i) ≤ P i ∧
    IsCoatom (normalizer (P i : Set S)) ∧
    Nat.card (normalizer (P i : Set S)) = Nat.card (P i) * Nat.card (U i) * p !i ∧
    ¬ normalizer (U i : Set S) ≤ normalizer (P i : Set S) ∧
    ∀ g, g ∉ normalizer (P i : Set S) → ∀ x ∈ P i, g * x * g⁻¹ ∈ P i → x = 1) ∧
    (∀ a ∈ W true, ∀ b ∈ W false, a * b = b * a) ∧
    normalizer (P true : Set S) ⊓ normalizer (P false : Set S) = W true ⊔ W false ∧
    Nat.card (U false) = (p false ^ p true - 1) / (p false - 1) ∧
    (Nat.card (U true) = (p true ^ p false - 1) / (p true - 1) ∨ p false ∣ p true - 1 ∧
    Nat.card (U true) * p false = (p true ^ p false - 1) / (p true - 1)) ∧
    ∀ M : Subgroup S, IsCoatom M →
    (∃ i g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ normalizer (P i : Set S)) ∨
    ∃ K ≤ M, K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
      ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) →
    ∃ y ∈ P false, (∀ w ∈ W false, y * w * y⁻¹ ∈ normalizer (U true : Set S)) ∧
      ∀ w ∈ W false, w ≠ 1 → ∀ u ∈ U true, y * w * y⁻¹ * u = u * (y * w * y⁻¹) → u = 1

theorem geom (p q : ℕ) (hp : 2 ≤ p) (hq : 0 < q) :
    p ^ (q - 1) ≤ (p ^ q - 1) / (p - 1) := by
  rw [← Nat.geomSum_eq hp]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

/-- A free linear action of an abelian group of order `(p ^ q - 1) / (p - 1)` on a space of order
`p ^ q` is the multiplication by units of the field with `p ^ q` elements. -/
theorem rep {p q : ℕ} [Fact p.Prime] (hq : q.Prime) {V U : Type} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] [Group U] [Finite U] (hUc : ∀ a b : U, a * b = b * a)
    (ρ : U →* Module.End (ZMod p) V) (hV : Nat.card V = p ^ q)
    (hU : Nat.card U = (p ^ q - 1) / (p - 1))
    (hfree : ∀ u v, ρ u v = v → v ≠ 0 → u = 1) (e : V) (he : e ≠ 0) :
    ∃ (φ : GaloisField p q ≃ₗ[ZMod p] V) (μ : U →* (GaloisField p q)ˣ), φ 1 = e ∧
      Function.Injective μ ∧ ∀ u x, φ ((μ u : (GaloisField p q)ˣ) * x) = ρ u (φ x) := by
  have hp := (Fact.out : p.Prime)
  have irr : ∀ W : Submodule (ZMod p) V, (∀ u, ∀ w ∈ W, ρ u w ∈ W) → ∀ w ∈ W, w ≠ 0 → W = ⊤ := by
    intro W hW w hw hw0
    by_contra hne
    have h1 : Nat.card W < p ^ q := by
      rw [← hV]
      have h := Submodule.finrank_lt hne
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := W),
        Module.natCard_eq_pow_finrank (K := ZMod p) (V := V), Nat.card_zmod]
      exact Nat.pow_lt_pow_right hp.one_lt h
    have h2 : Nat.card W ≤ p ^ (q - 1) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := W), Nat.card_zmod] at h1 ⊢
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp h1
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have h3 : Function.Injective (fun u : Option U =>
        (u.elim (0 : W) (fun u => ⟨ρ u w, hW u w hw⟩))) := by
      have hz : ∀ u, ρ u w ≠ 0 := fun u h => hw0 (by
        have : ρ (u⁻¹ * u) w = 0 := by rw [map_mul, Module.End.mul_apply, h, map_zero]
        simpa using this)
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (hz b)
      · exact absurd (congrArg Subtype.val h) (hz a)
      · have h' : ρ a w = ρ b w := congrArg Subtype.val h
        have : ρ (b⁻¹ * a) w = w := by
          rw [map_mul, Module.End.mul_apply, h', ← Module.End.mul_apply, ← map_mul]
          simp
        have := hfree _ _ this hw0
        rw [inv_mul_eq_one] at this
        rw [this]
    have h4 := Nat.card_le_card_of_injective _ h3
    rw [Finite.card_option, hU] at h4
    have := geom p q hp.two_le hq.pos
    omega
  have hcomm : ∀ a ∈ Set.range ρ, ∀ b ∈ Set.range ρ, a * b = b * a := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, hUc, map_mul]
  let K := Algebra.adjoin (ZMod p) (Set.range ρ)
  let _ : CommRing K := Algebra.adjoinCommRingOfComm (ZMod p) hcomm
  have hKc : ∀ a b : K, (a : Module.End (ZMod p) V) * b = b * a := fun a b =>
    congrArg Subtype.val (mul_comm a b)
  have hρ : ∀ u, ρ u ∈ K := fun u => Algebra.subset_adjoin ⟨u, rfl⟩
  let ev : K →ₗ[ZMod p] V :=
    { toFun := fun k => (k : Module.End (ZMod p) V) e
      map_add' := fun a b => rfl
      map_smul' := fun a b => rfl }
  have hsurj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    refine irr _ ?_ e ⟨1, rfl⟩ he
    rintro u _ ⟨k, rfl⟩
    exact ⟨⟨ρ u, hρ u⟩ * k, rfl⟩
  have hker : ∀ a b : K, ev b ≠ 0 → (a : Module.End (ZMod p) V) (ev b) = 0 → a = 0 := by
    intro a b hb hab
    have : LinearMap.ker (a : Module.End (ZMod p) V) = ⊤ := by
      refine irr _ ?_ (ev b) hab hb
      intro u w hw
      rw [LinearMap.mem_ker] at hw ⊢
      have := congrArg (fun f : Module.End (ZMod p) V => f w) (hKc a ⟨ρ u, hρ u⟩)
      simp only [Module.End.mul_apply] at this
      rw [this, hw, map_zero]
    exact Subtype.ext (LinearMap.ker_eq_top.mp this)
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact hker a 1 he ha
  have : Finite K := Finite.of_injective ev hinj
  have : Nontrivial K := ⟨⟨0, 1, fun h => he (by
    have := congrArg ev h
    simpa [ev] using this.symm)⟩⟩
  have : NoZeroDivisors K := ⟨by
    intro a b hab
    by_cases hb : ev b = 0
    · exact Or.inr (hinj (by rw [hb, map_zero]))
    · exact Or.inl (hker a b hb (by
        have := congrArg ev hab
        rw [map_zero] at this
        exact this))⟩
  have : IsDomain K := NoZeroDivisors.to_isDomain K
  let _ : Field K := (Finite.isField_of_domain K).toField
  have hK : Nat.card K = p ^ q := by
    rw [← hV]
    exact Nat.card_congr (Equiv.ofBijective ev ⟨hinj, hsurj⟩)
  let σ : K ≃ₐ[ZMod p] GaloisField p q := GaloisField.algEquivGaloisField p q hK
  let φ : GaloisField p q ≃ₗ[ZMod p] V :=
    σ.symm.toLinearEquiv.trans (LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩)
  let ρ' : U →* K :=
    { toFun := fun u => ⟨ρ u, hρ u⟩
      map_one' := Subtype.ext (map_one ρ)
      map_mul' := fun a b => Subtype.ext (map_mul ρ a b) }
  let μ : U →* (GaloisField p q)ˣ := ((σ : K →* GaloisField p q).comp ρ').toHomUnits
  have hφ : ∀ x, φ x = ev (σ.symm x) := fun _ => rfl
  have hμ : ∀ u, ((μ u : (GaloisField p q)ˣ) : GaloisField p q) = σ (ρ' u) := fun _ => rfl
  have h1 : φ 1 = e := by rw [hφ, map_one]; rfl
  have heq : ∀ u x, φ ((μ u : (GaloisField p q)ˣ) * x) = ρ u (φ x) := by
    intro u x
    rw [hφ, hφ, hμ, map_mul, AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨φ, μ, h1, ?_, heq⟩
  rw [injective_iff_map_eq_one]
  intro u hu
  refine hfree u e ?_ he
  have := heq u 1
  rw [hu, h1] at this
  simpa [h1] using this.symm

/-- The same for an additive action. -/
theorem rep' {p q : ℕ} [Fact p.Prime] (hq : q.Prime) {V U : Type} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] [Group U] [Finite U] (hUc : ∀ a b : U, a * b = b * a)
    (f : U → V → V) (hf1 : ∀ v, f 1 v = v) (hfm : ∀ a b v, f (a * b) v = f a (f b v))
    (hfa : ∀ a v w, f a (v + w) = f a v + f a w) (hV : Nat.card V = p ^ q)
    (hU : Nat.card U = (p ^ q - 1) / (p - 1))
    (hfree : ∀ u v, f u v = v → v ≠ 0 → u = 1) (e : V) (he : e ≠ 0) :
    ∃ (φ : GaloisField p q ≃+ V) (μ : U →* (GaloisField p q)ˣ), φ 1 = e ∧
      Function.Injective μ ∧ ∀ u x, φ ((μ u : (GaloisField p q)ˣ) * x) = f u (φ x) := by
  let ρ : U →* Module.End (ZMod p) V :=
    { toFun := fun u =>
        { toFun := f u
          map_add' := hfa u
          map_smul' := fun c v => ZMod.map_smul (AddMonoidHom.mk' (f u) (hfa u)) c v }
      map_one' := LinearMap.ext fun x => hf1 x
      map_mul' := fun a b => LinearMap.ext fun x => hfm a b x }
  obtain ⟨φ, μ, h1, hμ, h⟩ := rep hq hUc ρ hV hU hfree e he
  exact ⟨φ.toAddEquiv, μ, h1, hμ, h⟩

theorem range_eq {p q : ℕ} [Fact p.Prime] (hq : q.Prime) {U : Type} [Group U] [Finite U]
    (hU : Nat.card U = (p ^ q - 1) / (p - 1)) (μ : U →* (GaloisField p q)ˣ)
    (hμ : Function.Injective μ) :
    μ.range = (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker := by
  have hp := (Fact.out : p.Prime)
  have hN : (Nat.card (GaloisField p q) - 1) / (Nat.card (ZMod p) - 1) =
      (p ^ q - 1) / (p - 1) := by rw [GaloisField.card p q hq.ne_zero, Nat.card_zmod]
  have hker : ∀ x : (GaloisField p q)ˣ,
      x ∈ (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker ↔
        x ^ ((p ^ q - 1) / (p - 1)) = 1 := by
    intro x
    rw [MonoidHom.mem_ker, Units.ext_iff, Units.ext_iff, Units.coe_map,
      ← (algebraMap (ZMod p) (GaloisField p q)).injective.eq_iff, Units.val_pow_eq_pow_val]
    have := FiniteField.algebraMap_norm_eq_pow (K := ZMod p) (K' := GaloisField p q) (x := x)
    rw [hN] at this
    simp only [Units.val_one, map_one]
    exact this ▸ Iff.rfl
  have h0 : NeZero ((p ^ q - 1) / (p - 1)) :=
    ⟨(lt_of_lt_of_le (pow_pos hp.pos _) (geom p q hp.two_le hq.pos)).ne'⟩
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rw [hker, ← map_pow, ← hU, pow_card_eq_one', map_one]
  · have h1 : (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker ≤
        rootsOfUnity ((p ^ q - 1) / (p - 1)) (GaloisField p q) := fun x hx =>
      (mem_rootsOfUnity _ _).mpr ((hker x).mp hx)
    refine (Subgroup.card_le_of_le h1).trans ((card_rootsOfUnity _ _).trans ?_)
    rw [← hU]
    exact (Nat.card_congr (MonoidHom.ofInjective hμ).toEquiv).le

/-- The field model of `P ⋊ U` inside a finite group. -/
theorem field_model {S : Type} [Group S] [Finite S] {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (P U W : Subgroup S) (hPc : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hPe : ∀ a ∈ P, a ^ p = 1)
    (hP : Nat.card P = p ^ q) (hUc : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a)
    (hUP : U ≤ normalizer (P : Set S))
    (hfree : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1)
    (hU : Nat.card U = (p ^ q - 1) / (p - 1)) (hWP : W ≤ P) (hW : Nat.card W = p) :
    ∃ (α : Multiplicative (GaloisField p q) →* S)
      (β : (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker →* S),
      Function.Injective α ∧ Function.Injective β ∧
      (∀ u x, β u * α (Multiplicative.ofAdd x) * (β u)⁻¹ =
        α (Multiplicative.ofAdd ((u : (GaloisField p q)ˣ) * x))) ∧
      (∀ c : ZMod p, α (Multiplicative.ofAdd (algebraMap _ _ c)) ∈ W) ∧ β.range = U := by
  have hp := (Fact.out : p.Prime)
  let _ : CommGroup P :=
    { (inferInstance : Group P) with mul_comm := fun a b => Subtype.ext (hPc a a.2 b b.2) }
  let f : U → Additive P → Additive P := fun u x =>
    Additive.ofMul (normalizerMonoidHom P (Subgroup.inclusion hUP u) (Additive.toMul x))
  have hρ : ∀ (u : U) (x : Additive P),
      ((Additive.toMul (f u x) : P) : S) = u * (Additive.toMul x : P) * (u : S)⁻¹ :=
    fun _ _ => rfl
  obtain ⟨w, hw⟩ : ∃ w : W, w ≠ 1 := by
    have : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (hW ▸ hp.one_lt)
    exact exists_ne 1
  let _ : Module (ZMod p) (Additive P) := AddCommGroup.zmodModule
    (fun x => Additive.toMul.injective (Subtype.ext (hPe _ (Additive.toMul x).2)))
  obtain ⟨φ, μ, h1, hμ, heq⟩ := rep' (p := p) (V := Additive P) hq
    (fun a b : U => Subtype.ext (hUc a a.2 b b.2)) f
    (fun v => Additive.toMul.injective (Subtype.ext (by rw [hρ]; simp)))
    (fun a b v => Additive.toMul.injective (Subtype.ext (by
      rw [hρ, hρ, hρ, Subgroup.coe_mul]; group)))
    (fun a v w => Additive.toMul.injective (Subtype.ext (by
      rw [toMul_add, Subgroup.coe_mul, hρ, hρ, hρ, toMul_add, Subgroup.coe_mul]; group)))
    hP hU
    (by
      intro u v huv hv
      by_contra hu
      refine hv (Additive.toMul.injective (Subtype.ext (hfree u u.2
        (fun h => hu (Subtype.ext h)) _ (Additive.toMul v).2 ?_)))
      have := hρ u v
      rw [huv] at this
      exact (mul_inv_eq_iff_eq_mul.mp this.symm))
    (Additive.ofMul ⟨w, hWP w.2⟩) (fun h => hw (Subtype.ext (congrArg
      (fun z : Additive P => ((Additive.toMul z : P) : S)) h)))
  have hr := range_eq hq hU μ hμ
  let ε : U ≃* (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker :=
    (MonoidHom.ofInjective hμ).trans (MulEquiv.subgroupCongr hr)
  have hε : ∀ u, ((ε u : (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker) :
      (GaloisField p q)ˣ) = μ u := fun _ => rfl
  let α : Multiplicative (GaloisField p q) →* S :=
    { toFun := fun x => ((Additive.toMul (φ (Multiplicative.toAdd x)) : P) : S)
      map_one' := by simp
      map_mul' := fun a b => by simp }
  have hα : ∀ x, α (Multiplicative.ofAdd x) = ((Additive.toMul (φ x) : P) : S) := fun _ => rfl
  refine ⟨α, U.subtype.comp ε.symm.toMonoidHom, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    exact Multiplicative.toAdd.injective (φ.injective (Additive.toMul.injective (Subtype.ext h)))
  · exact U.subtype_injective.comp ε.symm.injective
  · intro u x
    obtain ⟨v, rfl⟩ := ε.surjective u
    have : (U.subtype.comp ε.symm.toMonoidHom) (ε v) = v := by simp
    rw [this, hα, hα, hε, heq, hρ]
  · intro c
    have : algebraMap (ZMod p) (GaloisField p q) c = c.val • 1 := by
      rw [nsmul_eq_mul, mul_one, ← map_natCast (algebraMap (ZMod p) (GaloisField p q)),
        ZMod.natCast_zmod_val]
    rw [hα, this, map_nsmul, h1]
    exact W.pow_mem w.2 _
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact (ε.symm u).2
    · intro hx
      exact ⟨ε ⟨x, hx⟩, by simp⟩

theorem free_card {S : Type} [Group S] [Finite S] {r : ℕ} (hr : r.Prime) (A U : Subgroup S) (y : S)
    (hA : Nat.card A = r) (hn : ∀ a ∈ A, y * a * y⁻¹ ∈ normalizer (U : Set S))
    (hf : ∀ a ∈ A, a ≠ 1 → ∀ u ∈ U, y * a * y⁻¹ * u = u * (y * a * y⁻¹) → u = 1) :
    Nat.card U ≡ 1 [MOD r] := by
  have : Fact r.Prime := ⟨hr⟩
  let f : A →* normalizer (U : Set S) :=
    { toFun := fun a => ⟨y * a * y⁻¹, hn a a.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  let _ : MulAction A U := MulAction.compHom U ((normalizerMonoidHom U).comp f)
  have hs : ∀ (a : A) (u : U), ((a • u : U) : S) = y * a * y⁻¹ * u * (y * a * y⁻¹)⁻¹ :=
    fun _ _ => rfl
  have h := (IsPGroup.of_card (n := 1) (by rw [hA, pow_one]) : IsPGroup r A).card_modEq_card_fixedPoints
    (α := U)
  have h1 : MulAction.fixedPoints A U = {1} := by
    ext u
    rw [Set.mem_singleton_iff, MulAction.mem_fixedPoints]
    constructor
    · intro hu
      have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (hA ▸ hr.one_lt)
      obtain ⟨a, ha⟩ := exists_ne (1 : A)
      refine Subtype.ext (hf a a.2 (fun h => ha (Subtype.ext h)) u u.2 ?_)
      have := hs a u
      rw [hu a] at this
      exact (mul_inv_eq_iff_eq_mul.mp this.symm)
    · rintro rfl a
      apply Subtype.ext
      rw [hs]
      simp
  rwa [h1, Nat.card_coe_set_eq, Set.ncard_singleton] at h

theorem geom_p {p q : ℕ} (hp : 2 ≤ p) (hq : 0 < q) : (p ^ q - 1) / (p - 1) ≡ 1 [MOD p] := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [← Nat.geomSum_eq hp, Finset.sum_range_succ', pow_zero]
  have h : p ∣ ∑ i ∈ Finset.range k, p ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self p i.succ_ne_zero
  exact ((Nat.modEq_zero_iff_dvd.mpr h).add_right 1)

theorem geom_d {p q d : ℕ} (hp : 2 ≤ p) (hd : d ∣ p - 1) : (p ^ q - 1) / (p - 1) ≡ q [MOD d] := by
  rw [← Nat.geomSum_eq hp]
  have h1 : p ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' (by omega)).mpr hd).symm
  have : ∀ n, ∑ i ∈ Finset.range n, p ^ i ≡ n [MOD d] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (by simpa using h1.pow n)
  exact this q

theorem main : H1 → H2 → OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1.H3 := by
  intro h1 h2 S _ _ _ hodd hsol hloc hx huniq
  obtain ⟨p, P, U, W, hqp, hpair⟩ := h1 S hodd hsol hloc hx huniq
  obtain ⟨y, hy, hyn, hyf⟩ := h2 S hodd hsol p P U W hqp hpair
  obtain ⟨hside, -, hinf, -, hU, -⟩ := hpair
  obtain ⟨hp, hPc, hPe, hP, hUc, hUP, hfree, hW1, hW1U, hW1f, hW2P, -⟩ := hside true
  obtain ⟨hq, hQc, -, hQ, -, -, -, hW2, -⟩ := hside false
  simp only [Bool.not_true, Bool.not_false] at hP hW1 hW2P hQ hW2
  have hUp : Nat.card (U true) ≡ 1 [MOD (p true)] := free_card hp (W false) (U true) y hW2 hyn hyf
  have hUq : Nat.card (U true) ≡ 1 [MOD (p false)] := free_card hq (W true) (U true) 1 hW1
    (fun a ha => by simpa using hW1U ha) (fun a ha hne u hu h => hW1f a ha hne u hu (by simpa using h))
  have hU' : Nat.card (U true) = ((p true) ^ (p false) - 1) / ((p true) - 1) := by
    rcases hU with hU | ⟨-, hU⟩
    · exact hU
    · exfalso
      have h3 : (p false) ≡ 1 [MOD (p true)] := by
        have h4 := (hUp.mul_right (p false)).symm.trans (hU ▸ geom_p hp.two_le hq.pos)
        rwa [one_mul] at h4
      have h5 : (p false) = 1 := h3.eq_of_lt_of_lt hqp hp.one_lt
      exact hq.one_lt.ne' h5
  have hqd : ¬ (p false) ∣ (p true) - 1 := by
    intro hd
    have h3 : (p false) ≡ 1 [MOD (p false)] := (geom_d hp.two_le hd).symm.trans (hU' ▸ hUq)
    have h4 : (p false) ∣ 1 := (Nat.modEq_zero_iff_dvd.mp (h3.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)))
    exact hq.one_lt.ne' (Nat.dvd_one.mp h4)
  have hcop : (((p true) ^ (p false) - 1) / ((p true) - 1)).Coprime ((p true) - 1) := by
    have h3 : ((p true) ^ (p false) - 1) / ((p true) - 1) ≡ (p false) [MOD (p true) - 1] := geom_d hp.two_le dvd_rfl
    unfold Nat.Coprime
    rw [h3.gcd_eq]
    exact (Nat.Prime.coprime_iff_not_dvd hq).mpr hqd
  have hF : Fact (p true).Prime := ⟨hp⟩
  obtain ⟨α, β, hα, hβ, hact, hαW, hβU⟩ :=
    field_model hq (P true) (U true) (W false) hPc hPe hP hUc hUP hfree hU' hW2P hW2
  refine ⟨(p true), (p false), hF, hq, hqp, hcop, α, β, (P false), y, hα, hβ, hact, hQc, ?_, hy, ?_, ?_⟩
  · rw [hQ]
    intro h
    exact hqp.ne' ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  · intro c
    have : (W false) ≤ normalizer ((P true) : Set S) ⊓ normalizer ((P false) : Set S) := hinf ▸ le_sup_right
    exact (this (hαW c)).2
  · intro c
    rw [hβU]
    exact hyn _ (hαW c)

end OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1
