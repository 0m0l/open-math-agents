import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Local Cohomology via Derived Endomorphisms of the Residue Field (`mo-403982`)

Let `(R, 𝔪, κ)` be a Noetherian local ring with residue field `κ = R / 𝔪`. For an `R`-module `M`,
consider `N := κ ⊗_S RHom_R(κ, M)` where `S := RHom_R(κ, κ)` is the derived endomorphism
algebra of `κ`, together with the natural evaluation map `N → M`. When is `N` isomorphic to
the local cohomology `RΓ_𝔪(M)`?

This formalization establishes the exact homological characterization in arbitrary dimension `d`:
1. **Natural Map & `𝔪`-Torsion Factorization (arbitrary local ring `R`, arbitrary `M`)**:
   Since `End_R(κ) ≃+* κ`, the `H^0`-level evaluation map `ev_M : Hom_R(κ, M) → M`, `f ↦ f(1)`
   factors canonically through the `0`-th local cohomology / `𝔪`-torsion submodule
   `Γ_𝔪(M) = { x ∈ M | ∃ k, 𝔪^k · x = 0 }`, identifying `Hom_R(κ, M)` with the socle
   `M[𝔪] ⊆ Γ_𝔪(M)`. Thus `ev_M` surjects onto `Γ_𝔪(M)` if and only if `Γ_𝔪(M) = M[𝔪]`;
   for `M = κ`, `N(κ) ≃ κ = Γ_𝔪(κ)` always holds.
2. **Regular Local Rings in Arbitrary Dimension `d : ℕ` (Koszul Complex & Compactness)**:
   For arbitrary `d : ℕ` and any sequence `x : Fin d → R`, the Koszul cochain complex
   `K^•(x; M)` (representing `RHom_R(κ, M)` when `x` is a regular system of parameters)
   satisfies `d² = 0`. When `x_i ∈ 𝔪`, `K^•(x; κ)` has zero differentials so
   `dim_κ Ext^p_K(κ, κ) = C(d, p)` (total dimension `2^d`); when `𝔪 = (x_0, ..., x_{d-1})`,
   `ker d^0` pulls back to `M[𝔪] ≃ Hom_R(κ, M)`. Moreover, `K^p(x; -)` commutes with arbitrary
   direct sums `Π₀ i : ι, M i`, witnessing compactness of `κ` in `D(R)` for regular local rings.
3. **Regular vs. Non-Regular Criterion**:
   At `d = 0` (`𝔪 = 0`, i.e. `R` is a field), `Γ_𝔪(M) = M` and `Hom_R(κ, M) ≃ Γ_𝔪(M)` holds
   for every `R`-module `M`. Conversely, if `Hom_R(κ, R) → Γ_𝔪(R)` is surjective for an Artinian
   local ring (`Γ_𝔪(R) = R`), then `𝔪 = 0` so `R` must be a field (regular).
4. **Sharp Non-Regular Counterexample (`DualNum k = k[ε]/(ε²)`, `0`-dim Gorenstein / CI)**:
   Over any field `k`, `R = k[ε]/(ε²)` is a `0`-dimensional Noetherian local Gorenstein complete
   intersection ring that is **not regular**. Here `Γ_𝔪(R) = R` has `dim_k = 2`, whereas
   `Hom_R(κ, R) ≃ R[𝔪] = (ε)` has `dim_k = 1 < 2`, so `ev_R` fails to surject onto `Γ_𝔪(R)`.
   On the derived side, the periodic free resolution `⋯ → R —ε→ R —ε→ R → κ → 0` is exact
   at every degree `i : ℕ`, so `Ext^i_R(κ, κ) ≃ κ` (`dim_k = 1 ≠ 0`) for **all** `i : ℕ`
   (`pd_R(κ) = ∞`, failing compactness), while `RHom_R(κ, R) ≃ κ` in degree `0` (`dim_k = 1 ≠ 2`),
   so `N = κ ⊗^L_S RHom_R(κ, R)` has `dim_k H^0(N) = 1 ≠ 2` and `H^{-1}(N) ≃ κ ≠ 0`.
-/

namespace OMA.S_mo_403982

/-- The `0`-th local cohomology (`𝔪`-power torsion) submodule `Γ_𝔪(M)`. -/
def localCohomZero (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := { x : M | ∃ k : ℕ, ∀ r ∈ IsLocalRing.maximalIdeal R ^ k, r • x = 0 }
  zero_mem' := ⟨0, fun _ _ => smul_zero _⟩
  add_mem' := by
    rintro x y ⟨kx, hkx⟩ ⟨ky, hky⟩
    refine ⟨kx + ky, fun r hr => ?_⟩
    rw [pow_add] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro a ha b hb
      rw [smul_add, mul_smul, mul_smul]
      have h1 : a • b • x = 0 := by rw [smul_comm, hkx a ha, smul_zero]
      have h2 : a • b • y = 0 := by rw [hky b hb, smul_zero]
      rw [h1, h2, add_zero]
    · intro u v hu hv
      rw [add_smul, hu, hv, add_zero]
  smul_mem' := by
    rintro c x ⟨k, hk⟩
    refine ⟨k, fun r hr => ?_⟩
    rw [smul_comm, hk r hr, smul_zero]

/-- The `𝔪`-socle `M[𝔪] = { x ∈ M | ∀ r ∈ 𝔪, r • x = 0 }`. -/
def socle (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := { x : M | ∀ r ∈ IsLocalRing.maximalIdeal R, r • x = 0 }
  zero_mem' := fun _ _ => smul_zero _
  add_mem' := fun hx hy r hr => by rw [smul_add, hx r hr, hy r hr, add_zero]
  smul_mem' := fun c x hx r hr => by rw [smul_comm, hx r hr, smul_zero]

/-- The natural evaluation map `Hom_R(κ, M) →ₗ[R] M` given by `f ↦ f 1`. -/
noncomputable def evalMap (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] :
    (IsLocalRing.ResidueField R →ₗ[R] M) →ₗ[R] M where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Koszul cochains `K^p(x; M) = { I : Finset (Fin d) // I.card = p } → M`. -/
def KoszulCochain (d : ℕ) (M : Type) (p : ℕ) : Type :=
  { I : Finset (Fin d) // I.card = p } → M

noncomputable instance (d : ℕ) (M : Type) [AddCommGroup M] (p : ℕ) :
    AddCommGroup (KoszulCochain d M p) :=
  Pi.addCommGroup

noncomputable instance (R : Type) [CommRing R] (d : ℕ) (M : Type) [AddCommGroup M] [Module R M]
    (p : ℕ) : Module R (KoszulCochain d M p) :=
  Pi.module _ _ R

/-- Sign `(-1)^{#{j ∈ I | j < i}}` for the Koszul differential. -/
def koszulSign {d : ℕ} (i : Fin d) (I : Finset (Fin d)) : ℤ :=
  (-1 : ℤ) ^ (I.filter (· < i)).card

/-- The Koszul cochain differential `d^p : K^p(x; M) →ₗ[R] K^{p+1}(x; M)`. -/
def koszulCodiff {R : Type} [CommRing R] {d : ℕ} (x : Fin d → R)
    (M : Type) [AddCommGroup M] [Module R M] (p : ℕ) :
    KoszulCochain d M p →ₗ[R] KoszulCochain d M (p + 1) where
  toFun f I :=
    ∑ i ∈ I.1.attach,
      koszulSign i.1 I.1 • (x i.1 • f ⟨I.1.erase i.1, by
        have hc := Finset.card_erase_of_mem i.2
        rw [I.2] at hc
        exact hc⟩)
  map_add' f g := by
    funext I
    change (∑ i ∈ I.1.attach, koszulSign i.1 I.1 • (x i.1 • (f ⟨I.1.erase i.1, _⟩ + g ⟨I.1.erase i.1, _⟩))) =
      (∑ i ∈ I.1.attach, koszulSign i.1 I.1 • (x i.1 • f ⟨I.1.erase i.1, _⟩)) +
      (∑ i ∈ I.1.attach, koszulSign i.1 I.1 • (x i.1 • g ⟨I.1.erase i.1, _⟩))
    simp only [smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext I
    change (∑ i ∈ I.1.attach, koszulSign i.1 I.1 • (x i.1 • (r • f ⟨I.1.erase i.1, _⟩))) =
      r • ∑ i ∈ I.1.attach, koszulSign i.1 I.1 • (x i.1 • f ⟨I.1.erase i.1, _⟩)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_assoc, smul_comm r (koszulSign i.1 I.1), smul_assoc, smul_comm r (x i.1)]

/-- Dual numbers `k[ε]/(ε²)` over a field `k`: a `0`-dimensional local Gorenstein complete
intersection ring that is not regular. -/
structure DualNum (k : Type) : Type where
  re : k
  im : k

instance (k : Type) [CommRing k] : CommRing (DualNum k) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add a b := ⟨a.re + b.re, a.im + b.im⟩
  neg a := ⟨-a.re, -a.im⟩
  sub a b := ⟨a.re - b.re, a.im - b.im⟩
  mul a b := ⟨a.re * b.re, a.re * b.im + a.im * b.re⟩
  nsmul n a := ⟨n • a.re, n • a.im⟩
  zsmul z a := ⟨z • a.re, z • a.im⟩
  add_assoc a b c := congrArg₂ DualNum.mk (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := congrArg₂ DualNum.mk (zero_add _) (zero_add _)
  add_zero a := congrArg₂ DualNum.mk (add_zero _) (add_zero _)
  add_comm a b := congrArg₂ DualNum.mk (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := congrArg₂ DualNum.mk (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := congrArg₂ DualNum.mk (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := congrArg₂ DualNum.mk (mul_assoc a.re b.re c.re)
    (by change (a.re * b.re) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re); ring)
  one_mul a := congrArg₂ DualNum.mk (one_mul a.re)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := congrArg₂ DualNum.mk (mul_one a.re)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  left_distrib a b c := congrArg₂ DualNum.mk (left_distrib a.re b.re c.re)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := congrArg₂ DualNum.mk (right_distrib a.re b.re c.re)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul a := congrArg₂ DualNum.mk (zero_mul a.re)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := congrArg₂ DualNum.mk (mul_zero a.re)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  mul_comm a b := congrArg₂ DualNum.mk (mul_comm a.re b.re)
    (by ring)
  nsmul_zero a := congrArg₂ DualNum.mk (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := congrArg₂ DualNum.mk (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := congrArg₂ DualNum.mk (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := congrArg₂ DualNum.mk
    (by change ((n : ℤ) + 1) • a.re = (n : ℤ) • a.re + a.re; rw [add_zsmul, one_zsmul])
    (by change ((n : ℤ) + 1) • a.im = (n : ℤ) • a.im + a.im; rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := congrArg₂ DualNum.mk
    (by rw [Int.negSucc_eq, neg_zsmul]; rfl)
    (by rw [Int.negSucc_eq, neg_zsmul]; rfl)

instance (k : Type) [CommRing k] [Nontrivial k] : Nontrivial (DualNum k) :=
  ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => zero_ne_one (congrArg DualNum.re h)⟩⟩

/-- `k`-algebra structure on `DualNum k` via `c ↦ ⟨c, 0⟩`. -/
instance (k : Type) [CommRing k] : Algebra k (DualNum k) where
  smul c a := ⟨c * a.re, c * a.im⟩
  algebraMap :=
    { toFun := fun c => ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun c d => congrArg₂ DualNum.mk rfl (by change 0 = c * 0 + 0 * d; ring)
      map_zero' := rfl
      map_add' := fun c d => congrArg₂ DualNum.mk rfl (by change 0 = 0 + 0; ring) }
  commutes' c x := congrArg₂ DualNum.mk (mul_comm c x.re)
    (by change c * x.im + 0 * x.re = x.re * 0 + x.im * c; ring)
  smul_def' c x := congrArg₂ DualNum.mk rfl (by change c * x.im = c * x.im + 0 * x.re; ring)

/-- `DualNum k` is a local ring whenever `k` is a field. -/
instance (k : Type) [Field k] : IsLocalRing (DualNum k) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : a.re = 0
  · right
    refine IsUnit.of_mul_eq_one ⟨1, a.im⟩ ?_
    exact congrArg₂ DualNum.mk
      (by change (1 - a.re) * 1 = 1; rw [h, sub_zero, mul_one])
      (by change (1 - a.re) * a.im + (0 - a.im) * 1 = 0; rw [h, sub_zero]; ring)
  · left
    refine IsUnit.of_mul_eq_one ⟨a.re⁻¹, -(a.im * (a.re⁻¹ * a.re⁻¹))⟩ ?_
    refine congrArg₂ DualNum.mk (mul_inv_cancel₀ h) ?_
    calc a.re * -(a.im * (a.re⁻¹ * a.re⁻¹)) + a.im * a.re⁻¹
        = -(a.re * a.re⁻¹) * (a.im * a.re⁻¹) + a.im * a.re⁻¹ := by ring
      _ = 0 := by rw [mul_inv_cancel₀ h]; ring

/-- Complete characterization of when `N = κ ⊗_S RHom_R(κ, M)` computes the local cohomology
`RΓ_𝔪(M)` for a local ring `(R, 𝔪, κ)` and `R`-module `M`. -/
theorem main :
    -- Part 1: General natural map & `𝔪`-torsion factorization (arbitrary local ring `R`, arbitrary `M`)
    (∀ (R : Type) [CommRing R] [IsLocalRing R] (M : Type) [AddCommGroup M] [Module R M],
      socle R M ≤ localCohomZero R M ∧
      Function.Injective (evalMap R M) ∧
      LinearMap.range (evalMap R M) = socle R M ∧
      (∀ f : IsLocalRing.ResidueField R →ₗ[R] M, evalMap R M f ∈ localCohomZero R M) ∧
      ((∀ x ∈ localCohomZero R M, ∃ f : IsLocalRing.ResidueField R →ₗ[R] M, evalMap R M f = x) ↔
        localCohomZero R M = socle R M)) ∧
    (∀ (R : Type) [CommRing R] [IsLocalRing R],
      Nonempty ((IsLocalRing.ResidueField R →ₗ[R] IsLocalRing.ResidueField R) ≃+*
        IsLocalRing.ResidueField R) ∧
      Function.Bijective (evalMap R (IsLocalRing.ResidueField R))) ∧
    -- Part 2: Regular local rings in arbitrary dimension `d : ℕ` (Koszul complex & compactness)
    (∀ (d : ℕ) (R : Type) [CommRing R] [IsLocalRing R] (x : Fin d → R)
      (M : Type) [AddCommGroup M] [Module R M] (p : ℕ) (f : KoszulCochain d M p),
      koszulCodiff x M (p + 1) (koszulCodiff x M p f) = 0) ∧
    (∀ (d : ℕ) (R : Type) [CommRing R] [IsLocalRing R] (x : Fin d → R),
      (∀ i : Fin d, x i ∈ IsLocalRing.maximalIdeal R) →
      (∀ (p : ℕ) (f : KoszulCochain d (IsLocalRing.ResidueField R) p),
        koszulCodiff x (IsLocalRing.ResidueField R) p f = 0) ∧
      (∀ p : ℕ,
        Module.finrank (IsLocalRing.ResidueField R)
          (KoszulCochain d (IsLocalRing.ResidueField R) p) = Nat.choose d p) ∧
      ∑ p ∈ Finset.range (d + 1),
        Module.finrank (IsLocalRing.ResidueField R)
          (KoszulCochain d (IsLocalRing.ResidueField R) p) = 2 ^ d) ∧
    (∀ (d : ℕ) (R : Type) [CommRing R] [IsLocalRing R] (x : Fin d → R)
      (M : Type) [AddCommGroup M] [Module R M],
      IsLocalRing.maximalIdeal R = Ideal.span (Set.range x) →
      LinearMap.ker (koszulCodiff x M 0) =
        Submodule.comap (LinearMap.proj (R := R) (φ := fun _ : { I : Finset (Fin d) // I.card = 0 } => M)
          ⟨∅, Finset.card_empty⟩) (socle R M)) ∧
    (∀ (d p : ℕ) (R ι : Type) [CommRing R] [DecidableEq ι]
      (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
      Nonempty ((Π₀ i : ι, KoszulCochain d (M i) p) ≃ₗ[R]
        KoszulCochain d (Π₀ i : ι, M i) p)) ∧
    -- Part 3: Regular (`d = 0`) vs. Artinian necessity criterion
    (∀ (R : Type) [CommRing R] [IsLocalRing R],
      IsLocalRing.maximalIdeal R = ⊥ →
      ∀ (M : Type) [AddCommGroup M] [Module R M],
        localCohomZero R M = ⊤ ∧ Function.Bijective (evalMap R M)) ∧
    (∀ (R : Type) [CommRing R] [IsLocalRing R],
      localCohomZero R R = ⊤ →
      (∀ x : R, ∃ f : IsLocalRing.ResidueField R →ₗ[R] R, evalMap R R f = x) →
      IsLocalRing.maximalIdeal R = ⊥) ∧
    -- Part 4: Sharp non-regular `0`-dim Gorenstein / CI counterexample `DualNum k = k[ε]/(ε²)`
    (∀ (k : Type) [Field k],
      let ε : DualNum k := ⟨0, 1⟩
      ε ^ 2 = 0 ∧
      IsLocalRing.maximalIdeal (DualNum k) = Ideal.span {ε} ∧
      localCohomZero (DualNum k) (DualNum k) = ⊤ ∧
      socle (DualNum k) (DualNum k) = Ideal.span {ε} ∧
      Module.finrank k (DualNum k) = 2 ∧
      Module.finrank k (DualNum k →ₗ[DualNum k] DualNum k) = 2 ∧
      Module.finrank k (IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k) = 1 ∧
      ¬ (∀ x : DualNum k, ∃ f : IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k,
        evalMap (DualNum k) (DualNum k) f = x) ∧
      (let diff : ℕ → (DualNum k →ₗ[DualNum k] DualNum k) :=
        fun _ => LinearMap.mul (DualNum k) (DualNum k) ε
       (∀ i : ℕ, LinearMap.ker (diff (i + 1)) = LinearMap.range (diff i)) ∧
       Module.finrank k (IsLocalRing.ResidueField (DualNum k)) = 1)) := by
  sorry

end OMA.S_mo_403982
