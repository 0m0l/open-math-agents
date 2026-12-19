import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Data.ZMod.Defs

/-!
# Galois Cohomology of the Ring of Integers `H^i(G_K, 𝒪)` (MathOverflow 407345)

Formalizes the core structural theorems for the continuous Galois cohomology of the ring
of algebraic integers `𝒪 = integralClosure ℤ (AlgebraicClosure ℚ)` under the absolute
Galois group `G_ℚ = Gal(ℚ̄/ℚ)`:
1. `H^0(G_ℚ, 𝒪) = ℤ`.
2. Additive Hilbert 90: `H^1_cont(G_ℚ, ℚ̄) = 0`.
3. Exact quotient description: `δ : (ℚ̄/𝒪)^{G_ℚ} →+ H^1_cont(G_ℚ, 𝒪)` is surjective
   with kernel `ℚ/ℤ`.
4. Every class in `H^1_cont(G_ℚ, 𝒪)` is torsion.
5. Inflation injectivity `H^1(Gal(L/ℚ), 𝒪_L) ↪ H^1_cont(G_ℚ, 𝒪)` for every finite
   Galois extension `L/ℚ`.
6. Non-vanishing of `H^1_cont(G_ℚ, 𝒪)` with explicit independent 2-torsion classes
   (from `i/2` and `√2/2`).
7. Tame vs. wild ramification dichotomy for `C₂`-cohomology (`tateH0` and `groupH1`):
   wildly ramified `ℤ[i]` has `Ĥ^0 ≅ H^1 ≅ ℤ/2ℤ`, whereas tamely ramified
   `ℤ[(1 + √5)/2]` is cohomologically trivial (`Ĥ^0 = H^1 = 0`).
-/

namespace OMA.S_mo_407345

/-- The algebraic (and separable) closure `ℚ̄` of `ℚ`. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-- The ring of algebraic integers `𝒪` inside `ℚ̄`. -/
abbrev OQbar : Type := integralClosure ℤ Qbar

/-- The absolute Galois group `G_ℚ = Gal(ℚ̄/ℚ)`. -/
abbrev GQ : Type := Qbar ≃ₐ[ℚ] Qbar

/-- Natural `G_ℚ`-action on the ring of algebraic integers `𝒪`. -/
noncomputable def gqAction (σ : GQ) (x : OQbar) : OQbar :=
  ⟨σ x.1, IsIntegral.map (σ.toAlgHom.restrictScalars ℤ) x.2⟩

/-- `H^0(G_ℚ, 𝒪) = 𝒪^{G_ℚ}`. -/
def H0O : AddSubgroup OQbar where
  carrier := {x | ∀ σ : GQ, gqAction σ x = x}
  add_mem' := by
    intro x y hx hy σ
    have hxσ : σ x.1 = x.1 := congrArg Subtype.val (hx σ)
    have hyσ : σ y.1 = y.1 := congrArg Subtype.val (hy σ)
    apply Subtype.ext
    change σ (x.1 + y.1) = x.1 + y.1
    rw [map_add, hxσ, hyσ]
  zero_mem' := by
    intro σ
    apply Subtype.ext
    change σ 0 = 0
    exact map_zero σ
  neg_mem' := by
    intro x hx σ
    have hxσ : σ x.1 = x.1 := congrArg Subtype.val (hx σ)
    apply Subtype.ext
    change σ (-x.1) = -x.1
    rw [map_neg, hxσ]

/-- Krull-continuous (locally constant) 1-cocycles `Z^1_cont(G_ℚ, 𝒪)`. -/
def Z1ContO : AddSubgroup (GQ → OQbar) where
  carrier := {c | (∀ σ τ : GQ, c (σ * τ) = c σ + gqAction σ (c τ)) ∧
    ∃ S : Set Qbar, S.Finite ∧ ∀ σ τ : GQ, (∀ a ∈ S, σ a = τ a) → c σ = c τ}
  add_mem' := by
    rintro c₁ c₂ ⟨hc₁, S₁, hS₁fin, hS₁⟩ ⟨hc₂, S₂, hS₂fin, hS₂⟩
    refine ⟨fun σ τ => ?_, S₁ ∪ S₂, hS₁fin.union hS₂fin, fun σ τ h => ?_⟩
    · simp only [Pi.add_apply, hc₁ σ τ, hc₂ σ τ]
      apply Subtype.ext
      change (c₁ σ).1 + σ (c₁ τ).1 + ((c₂ σ).1 + σ (c₂ τ).1) =
        (c₁ σ).1 + (c₂ σ).1 + σ ((c₁ τ).1 + (c₂ τ).1)
      rw [map_add]
      ring
    · simp only [Pi.add_apply]
      rw [hS₁ σ τ (fun a ha => h a (Or.inl ha)), hS₂ σ τ (fun a ha => h a (Or.inr ha))]
  zero_mem' := by
    refine ⟨fun σ τ => ?_, ∅, Set.finite_empty, fun _ _ _ => rfl⟩
    apply Subtype.ext
    change (0 : Qbar) = 0 + σ 0
    rw [map_zero, add_zero]
  neg_mem' := by
    rintro c ⟨hc, S, hSfin, hS⟩
    refine ⟨fun σ τ => ?_, S, hSfin, fun σ τ h => ?_⟩
    · simp only [Pi.neg_apply, hc σ τ]
      apply Subtype.ext
      change -((c σ).1 + σ (c τ).1) = -(c σ).1 + σ (-(c τ).1)
      rw [map_neg]
      ring
    · simp only [Pi.neg_apply, hS σ τ h]

/-- Coboundaries `B^1(G_ℚ, 𝒪)` inside `Z^1_cont(G_ℚ, 𝒪)`. -/
def B1O : AddSubgroup Z1ContO where
  carrier := {c | ∃ b : OQbar, ∀ σ : GQ, c.1 σ = gqAction σ b - b}
  add_mem' := by
    rintro c₁ c₂ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    refine ⟨b₁ + b₂, fun σ => ?_⟩
    change c₁.1 σ + c₂.1 σ = gqAction σ (b₁ + b₂) - (b₁ + b₂)
    rw [hb₁ σ, hb₂ σ]
    apply Subtype.ext
    change (σ b₁.1 - b₁.1) + (σ b₂.1 - b₂.1) = σ (b₁.1 + b₂.1) - (b₁.1 + b₂.1)
    rw [map_add]
    ring
  zero_mem' := by
    refine ⟨0, fun σ => ?_⟩
    apply Subtype.ext
    change (0 : Qbar) = σ 0 - 0
    rw [map_zero, sub_zero]
  neg_mem' := by
    rintro c ⟨b, hb⟩
    refine ⟨-b, fun σ => ?_⟩
    change -c.1 σ = gqAction σ (-b) - (-b)
    rw [hb σ]
    apply Subtype.ext
    change -(σ b.1 - b.1) = σ (-b.1) - (-b.1)
    rw [map_neg]
    ring

/-- Continuous Galois cohomology group `H^1_cont(G_ℚ, 𝒪) = Z^1_cont(G_ℚ, 𝒪) / B^1(G_ℚ, 𝒪)`. -/
abbrev H1ContO : Type := Z1ContO ⧸ B1O

/-- Krull-continuous (locally constant) 1-cocycles `Z^1_cont(G_ℚ, ℚ̄)`. -/
def Z1ContQbar : AddSubgroup (GQ → Qbar) where
  carrier := {c | (∀ σ τ : GQ, c (σ * τ) = c σ + σ (c τ)) ∧
    ∃ S : Set Qbar, S.Finite ∧ ∀ σ τ : GQ, (∀ a ∈ S, σ a = τ a) → c σ = c τ}
  add_mem' := by
    rintro c₁ c₂ ⟨hc₁, S₁, hS₁fin, hS₁⟩ ⟨hc₂, S₂, hS₂fin, hS₂⟩
    refine ⟨fun σ τ => ?_, S₁ ∪ S₂, hS₁fin.union hS₂fin, fun σ τ h => ?_⟩
    · simp only [Pi.add_apply, hc₁ σ τ, hc₂ σ τ, map_add]
      ring
    · simp only [Pi.add_apply]
      rw [hS₁ σ τ (fun a ha => h a (Or.inl ha)), hS₂ σ τ (fun a ha => h a (Or.inr ha))]
  zero_mem' := ⟨fun σ _ => by simp, ∅, Set.finite_empty, fun _ _ _ => rfl⟩
  neg_mem' := by
    rintro c ⟨hc, S, hSfin, hS⟩
    refine ⟨fun σ τ => ?_, S, hSfin, fun σ τ h => ?_⟩
    · simp only [Pi.neg_apply, hc σ τ, map_neg]
      ring
    · simp only [Pi.neg_apply, hS σ τ h]

/-- Coboundaries `B^1(G_ℚ, ℚ̄)` inside `Z^1_cont(G_ℚ, ℚ̄)`. -/
def B1Qbar : AddSubgroup Z1ContQbar where
  carrier := {c | ∃ b : Qbar, ∀ σ : GQ, c.1 σ = σ b - b}
  add_mem' := by
    rintro c₁ c₂ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    refine ⟨b₁ + b₂, fun σ => ?_⟩
    change c₁.1 σ + c₂.1 σ = σ (b₁ + b₂) - (b₁ + b₂)
    rw [hb₁ σ, hb₂ σ, map_add]
    ring
  zero_mem' := ⟨0, fun σ => by change (0 : Qbar) = σ 0 - 0; simp⟩
  neg_mem' := by
    rintro c ⟨b, hb⟩
    refine ⟨-b, fun σ => ?_⟩
    change -c.1 σ = σ (-b) - (-b)
    rw [hb σ, map_neg]
    ring

/-- Continuous Galois cohomology group `H^1_cont(G_ℚ, ℚ̄)`. -/
abbrev H1ContQbar : Type := Z1ContQbar ⧸ B1Qbar

/-- Elements of `ℚ̄` whose `G_ℚ`-coboundary lands in `𝒪`, representing `(ℚ̄/𝒪)^{G_ℚ}`. -/
def invModO : AddSubgroup Qbar where
  carrier := {x | ∀ σ : GQ, σ x - x ∈ integralClosure ℤ Qbar}
  add_mem' := by
    intro x y hx hy σ
    have h : σ (x + y) - (x + y) = (σ x - x) + (σ y - y) := by rw [map_add]; ring
    rw [h]
    exact add_mem (hx σ) (hy σ)
  zero_mem' := by
    intro σ
    rw [map_zero, sub_self]
    exact zero_mem _
  neg_mem' := by
    intro x hx σ
    have h : σ (-x) - (-x) = -(σ x - x) := by rw [map_neg]; ring
    rw [h]
    exact neg_mem (hx σ)

/-- Connecting homomorphism `δ : invModO →+ H^1_cont(G_ℚ, 𝒪)` sending `x` to `[σ ↦ σ x - x]`. -/
noncomputable def connectingHom : invModO →+ H1ContO where
  toFun x := QuotientAddGroup.mk ⟨fun σ => ⟨σ x.1 - x.1, x.2 σ⟩, by
    refine ⟨fun σ τ => ?_, {x.1}, Set.finite_singleton x.1, fun σ τ h => ?_⟩
    · apply Subtype.ext
      change σ (τ x.1) - x.1 = (σ x.1 - x.1) + σ (τ x.1 - x.1)
      rw [map_sub]
      ring
    · apply Subtype.ext
      have hx : σ x.1 = τ x.1 := h x.1 (Set.mem_singleton x.1)
      change σ x.1 - x.1 = τ x.1 - x.1
      rw [hx]⟩
  map_zero' := by
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨0, fun σ => ?_⟩
    apply Subtype.ext
    change σ 0 - 0 = σ 0 - 0
    rfl
  map_add' x y := by
    rw [← QuotientAddGroup.mk_add]
    congr 1
    apply Subtype.ext
    funext σ
    apply Subtype.ext
    change σ (x.1 + y.1) - (x.1 + y.1) = (σ x.1 - x.1) + (σ y.1 - y.1)
    rw [map_add]
    ring

/-- Inflation of a finite-level 1-cocycle `c : Gal(L/ℚ) → 𝒪_L` to `Z^1_cont(G_ℚ, 𝒪)`. -/
noncomputable def inflateCocycle (L : IntermediateField ℚ Qbar) [Normal ℚ L] [FiniteDimensional ℚ L]
    (c : (L ≃ₐ[ℚ] L) → integralClosure ℤ L)
    (hc : ∀ σ τ : L ≃ₐ[ℚ] L, c (σ * τ) = c σ +
      ⟨σ (c τ).1, IsIntegral.map (σ.toAlgHom.restrictScalars ℤ) (c τ).2⟩) :
    Z1ContO :=
  ⟨fun σ => ⟨((c (σ.restrictNormal L)).1 : Qbar),
      IsIntegral.map (L.val.restrictScalars ℤ) (c (σ.restrictNormal L)).2⟩, by
    refine ⟨fun σ τ => ?_, ?_⟩
    · apply Subtype.ext
      have hmul : (σ * τ).restrictNormal L = σ.restrictNormal L * τ.restrictNormal L :=
        map_mul (AlgEquiv.restrictNormalHom L) σ τ
      change ((c ((σ * τ).restrictNormal L)).1 : Qbar) =
        ((c (σ.restrictNormal L)).1 : Qbar) + σ ((c (τ.restrictNormal L)).1 : Qbar)
      rw [hmul, hc]
      change ((c (σ.restrictNormal L)).1 : Qbar) +
          algebraMap L Qbar (σ.restrictNormal L (c (τ.restrictNormal L)).1) =
        ((c (σ.restrictNormal L)).1 : Qbar) + σ ((c (τ.restrictNormal L)).1 : Qbar)
      rw [AlgEquiv.restrictNormal_commutes]
      rfl
    · let b := Module.finBasis ℚ L
      refine ⟨Set.range (fun i => (b i : Qbar)), Set.finite_range _, fun σ τ h => ?_⟩
      have hres : σ.restrictNormal L = τ.restrictNormal L := by
        apply AlgEquiv.ext
        intro x
        apply Subtype.ext
        change algebraMap L Qbar (σ.restrictNormal L x) = algebraMap L Qbar (τ.restrictNormal L x)
        rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes]
        have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
        conv_lhs => rw [hx]
        conv_rhs => rw [hx]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change σ (b.repr x i • (b i : Qbar)) = τ (b.repr x i • (b i : Qbar))
        rw [map_smul, map_smul]
        congr 1
        exact h (b i : Qbar) ⟨i, rfl⟩
      simp only [hres]⟩

/-- Fixed-point subgroup `M^{C₂}` for an additive group `M` with involution `σ`. -/
def fixedSubgroup (M : Type) [AddCommGroup M] (σ : M ≃+ M) : AddSubgroup M where
  carrier := {m | σ m = m}
  add_mem' := by
    intro a b ha hb
    change σ (a + b) = a + b
    rw [map_add, ha, hb]
  zero_mem' := map_zero σ
  neg_mem' := by
    intro a ha
    change σ (-a) = -a
    rw [map_neg, ha]

/-- Norm-kernel subgroup `ker(1 + σ)` for an additive group `M` with involution `σ`. -/
def kerNormSubgroup (M : Type) [AddCommGroup M] (σ : M ≃+ M) : AddSubgroup M where
  carrier := {m | m + σ m = 0}
  add_mem' := by
    intro a b ha hb
    change (a + b) + σ (a + b) = 0
    rw [map_add]
    calc a + b + (σ a + σ b) = (a + σ a) + (b + σ b) := by abel
      _ = 0 + 0 := by rw [ha, hb]
      _ = 0 := zero_add 0
  zero_mem' := by change (0 : M) + σ 0 = 0; rw [map_zero, add_zero]
  neg_mem' := by
    intro a ha
    change -a + σ (-a) = 0
    rw [map_neg]
    calc -a + -σ a = -(a + σ a) := by abel
      _ = -0 := by rw [ha]
      _ = 0 := neg_zero

/-- Norm map `m ↦ m + σ m` into `M^{C₂}`. -/
def normIntoFixed (M : Type) [AddCommGroup M] (σ : M ≃+ M) (hσ : ∀ m, σ (σ m) = m) :
    M →+ fixedSubgroup M σ where
  toFun m := ⟨m + σ m, by change σ (m + σ m) = m + σ m; rw [map_add, hσ, add_comm]⟩
  map_zero' := by apply Subtype.ext; change (0 : M) + σ 0 = 0; rw [map_zero, add_zero]
  map_add' a b := by
    apply Subtype.ext
    change (a + b) + σ (a + b) = (a + σ a) + (b + σ b)
    rw [map_add]
    abel

/-- Coboundary map `m ↦ σ m - m` into `ker(1 + σ)`. -/
def coboundaryIntoKer (M : Type) [AddCommGroup M] (σ : M ≃+ M) (hσ : ∀ m, σ (σ m) = m) :
    M →+ kerNormSubgroup M σ where
  toFun m := ⟨σ m - m, by change (σ m - m) + σ (σ m - m) = 0; rw [map_sub, hσ]; abel⟩
  map_zero' := by apply Subtype.ext; change σ 0 - (0 : M) = 0; rw [map_zero, sub_zero]
  map_add' a b := by
    apply Subtype.ext
    change σ (a + b) - (a + b) = (σ a - a) + (σ b - b)
    rw [map_add]
    abel

/-- Tate `Ĥ^0(C₂, M) = M^{C₂} / N(M)` for an additive group `M` with involution `σ`. -/
abbrev tateH0 (M : Type) [AddCommGroup M] (σ : M ≃+ M) (hσ : ∀ m, σ (σ m) = m) : Type :=
  fixedSubgroup M σ ⧸ AddMonoidHom.range (normIntoFixed M σ hσ)

/-- Group cohomology `H^1(C₂, M) = ker(N) / (σ - 1)M` for an additive group `M` with involution `σ`. -/
abbrev groupH1 (M : Type) [AddCommGroup M] (σ : M ≃+ M) (hσ : ∀ m, σ (σ m) = m) : Type :=
  kerNormSubgroup M σ ⧸ AddMonoidHom.range (coboundaryIntoKer M σ hσ)

/-- Galois conjugation on the Gaussian integers `ℤ[i] ≅ ℤ × ℤ`, `(a, b) ↦ (a, -b)`. -/
def gaussConj : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by
    ext
    · rfl
    · dsimp; omega

/-- Galois conjugation on `𝒪_{ℚ(√5)} = ℤ[(1 + √5)/2] ≅ ℤ × ℤ`, `(a, b) ↦ (a + b, -b)`. -/
def goldenConj : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (p.1 + p.2, -p.2)
  invFun p := (p.1 + p.2, -p.2)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega
  map_add' p q := by ext <;> (dsimp; omega)

theorem main :
    (∀ x : OQbar, x ∈ H0O ↔ ∃ n : ℤ, (n : OQbar) = x) ∧
    Subsingleton H1ContQbar ∧
    (Function.Surjective connectingHom ∧
      ∀ x : invModO, connectingHom x = 0 ↔
        ∃ (q : ℚ) (b : OQbar), x.1 = algebraMap ℚ Qbar q + b.1) ∧
    (∀ c : H1ContO, ∃ d : ℕ, 0 < d ∧ d • c = 0) ∧
    (∀ (L : IntermediateField ℚ Qbar) [Normal ℚ L] [FiniteDimensional ℚ L]
      (c : (L ≃ₐ[ℚ] L) → integralClosure ℤ L)
      (hc : ∀ σ τ : L ≃ₐ[ℚ] L, c (σ * τ) = c σ +
        ⟨σ (c τ).1, IsIntegral.map (σ.toAlgHom.restrictScalars ℤ) (c τ).2⟩),
      inflateCocycle L c hc ∈ B1O ↔
        ∃ b : integralClosure ℤ L, ∀ τ : L ≃ₐ[ℚ] L,
          c τ = ⟨τ b.1, IsIntegral.map (τ.toAlgHom.restrictScalars ℤ) b.2⟩ - b) ∧
    (∃ x y : H1ContO, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ 2 • x = 0 ∧ 2 • y = 0) ∧
    (Nonempty (tateH0 (ℤ × ℤ) gaussConj (fun p => by ext <;> simp [gaussConj]) ≃+ ZMod 2) ∧
      Nonempty (groupH1 (ℤ × ℤ) gaussConj (fun p => by ext <;> simp [gaussConj]) ≃+ ZMod 2)) ∧
    (Subsingleton (tateH0 (ℤ × ℤ) goldenConj (fun p => by ext <;> dsimp [goldenConj] <;> omega)) ∧
      Subsingleton (groupH1 (ℤ × ℤ) goldenConj (fun p => by ext <;> dsimp [goldenConj] <;> omega))) := by
  sorry

end OMA.S_mo_407345
