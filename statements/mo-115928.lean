import Mathlib

namespace OMA.S_mo_115928

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def roots (n : ℕ) : Subgroup Kˣ := (powMonoidHom (α := Kˣ) n).ker

noncomputable def liftedNorm (k K : Type) [Field k] [Field K] [Algebra k K] :
    Kˣ →* Kˣ :=
  Units.map ((algebraMap k K).toMonoidHom.comp (Algebra.norm k))

def difference (σ : K ≃ₐ[k] K) : Kˣ →* Kˣ :=
  (MonoidHom.id Kˣ) / Units.map σ.toRingEquiv.toRingHom.toMonoidHom

def productPower (p r t : ℕ) : (Kˣ × roots (K := K) (p^r)) →* Kˣ where
  toFun x := x.1 ^ (p^t) * x.2.1
  map_one' := by simp
  map_mul' := by intros; simp [mul_pow]; ac_rfl

def powerSubgroup (p r t : ℕ) : Subgroup Kˣ :=
  (productPower (K := K) p r t).range

def radical (σ : K ≃ₐ[k] K) (p r t : ℕ) : Subgroup Kˣ :=
  (powerSubgroup p r t).comap (difference σ)

noncomputable def cycles (k K : Type) [Field k] [Field K] [Algebra k K]
    (p r t : ℕ) : Subgroup Kˣ := powerSubgroup p r t ⊓ (liftedNorm k K).ker

-- This is the cyclic H¹ presentation: norm-one elements of the
-- power subgroup modulo differences of elements of that subgroup.
def boundary (σ : K ≃ₐ[k] K) (p r t : ℕ) : Subgroup Kˣ :=
  (powerSubgroup p r t).map (difference σ)

-- Answer to the explicitly separate second question. The parameter r
-- denotes the full p-power roots of unity in K, all already in k.
-- The two characters and, in the stable range, the Kummer character
-- factor through the same cyclic cohomology obstruction.
def Framework : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [IsGalois k K] [IsCyclic (K ≃ₐ[k] K)]
    (σ : K ≃ₐ[k] K), (∀ g, g ∈ Subgroup.zpowers σ) →
    ∀ (p r t : ℕ), Nat.Prime p → Module.finrank k K = p → 0 < r → 0 < t →
    (∀ ξ : Kˣ, ξ ^ (p^r) = 1 → ∃ y : k, algebraMap k K y = ξ) →
    (∀ (ξ : Kˣ) (j : ℕ), ξ ^ (p^j) = 1 → ξ ^ (p^r) = 1) →
    ∃ (B : Subgroup ↥(cycles k K p r t))
      (δ : radical σ p r t →* (↥(cycles k K p r t) ⧸ B))
      (sN sMixed : (↥(cycles k K p r t) ⧸ B) →* ↥(roots (K := K) p)),
      (∀ y : cycles k K p r t, y ∈ B ↔ (y : Kˣ) ∈ boundary σ p r t) ∧
      Function.Surjective δ ∧
      (∀ (x : radical σ p r t) (y : cycles k K p r t),
        (y : Kˣ) = difference σ x → δ x = QuotientGroup.mk y) ∧
      (∀ (x : radical σ p r t) (a : Kˣ) (z : roots (K := K) (p^r)),
        difference σ x = a^(p^t) * (z : Kˣ) →
          ((sN (δ x) : roots (K := K) p) : Kˣ) = (liftedNorm k K a)^(p^(r-1)) ∧
          ((sMixed (δ x) : roots (K := K) p) : Kˣ) =
            z * (liftedNorm k K a)^(p^(t-1))) ∧
      (r ≤ t → ∃ sK : (↥(cycles k K p r t) ⧸ B) →* ↥(roots (K := K) p),
        ∀ (x : radical σ p r t) (a : Kˣ) (z : roots (K := K) (p^r)),
          difference σ x = a^(p^t) * (z : Kˣ) →
            ((sK (δ x) : roots (K := K) p) : Kˣ) = z)

-- With a smaller root group, every decomposition at these levels
-- admits a twist that changes the claimed first symbol.
def NonmaximalObstruction : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    (p r t : ℕ), Module.finrank k K = p → 0 < r → r + 1 ≤ t →
    ∀ ξ : Kˣ, ξ^(p^(r+1)) = 1 → ξ^(p^r) ≠ 1 →
    (∃ y : k, algebraMap k K y = ξ) →
    ∀ a : Kˣ, ∀ z : roots (K := K) (p^r),
      (a*ξ)^(p^t) * (z : Kˣ) = a^(p^t) * (z : Kˣ) ∧
      (liftedNorm k K (a*ξ))^(p^(r-1)) ≠ (liftedNorm k K a)^(p^(r-1))

theorem main : Framework ∧ NonmaximalObstruction := by
  sorry

end OMA.S_mo_115928
