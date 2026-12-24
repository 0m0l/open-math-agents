import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the valuation vector for the `d`-units of `L = K[θ]/(g)`, `K = ℚ(T)`,
`g = X³ + A X + B`.  A `d`-unit is `u` with `u v = 1` and `dᵏ u`, `dᵏ v` integral over `ℚ[T]`.
H1 (finite places): the valuations at the places over `d` give a vector `ν₁`, additive
on `d`-units, and a `d`-unit with `ν₁ u = 0` is integral over `ℚ[T]`.
H2 (places at infinity): the valuations at the places over infinity give a vector `ν₂`,
additive on all units, and a unit `u` of the integral closure of `ℚ[T]` (both `u` and
`u⁻¹` integral over `ℚ[T]`) with `ν₂ u = 0` is integral over `ℚ[1/T]`.
The file joins the two vectors (`Fin.append`) and proves the valuation vector statement:
from `ν₁ u = 0` and additivity, `ν₁ u⁻¹ = 0`, so `u` is a unit of the integral closure.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Finite places: valuations at the places over `d`; zero vector gives integrality
over `ℚ[T]`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ d : ℚ[X], d ≠ 0 → ∃ n : ℕ, ∃ ν : AdjoinRoot g → (Fin n → ℤ),
      (∀ a b a' b' : AdjoinRoot g, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : AdjoinRoot g, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u)

/-- Places at infinity: valuations at the places over infinity, additive on units; a unit
of the integral closure of `ℚ[T]` with zero vector is integral over `ℚ[1/T]`
(the ring map `ℚ[X] → L`, `X ↦ 1/T`). -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∃ n : ℕ, ∃ ν : AdjoinRoot g → (Fin n → ℤ),
      (∀ a b a' b' : AdjoinRoot g, a * a' = 1 → b * b' = 1 → ν (a * b) = ν a + ν b) ∧
      (∀ u v : AdjoinRoot g, u * v = 1 → IsIntegral ℚ[X] u → IsIntegral ℚ[X] v →
        ν u = 0 →
        RingHom.IsIntegralElem ((algebraMap (RatFunc ℚ) (AdjoinRoot g)).comp
          (Polynomial.eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X⁻¹))) u)

theorem join_vec {A : Type*} [CommRing A] [Algebra ℚ[X] A] (dd : A)
    (Inf : A → Prop) (n₁ n₂ : ℕ)
    (ν₁ : A → (Fin n₁ → ℤ)) (ν₂ : A → (Fin n₂ → ℤ))
    (hadd₁ : ∀ a b a' b' : A, a * a' = 1 → b * b' = 1 →
      (∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * a) ∧ IsIntegral ℚ[X] (dd ^ k * a')) →
      (∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * b) ∧ IsIntegral ℚ[X] (dd ^ k * b')) →
      ν₁ (a * b) = ν₁ a + ν₁ b)
    (hker₁ : ∀ u v : A, u * v = 1 →
      (∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * u) ∧ IsIntegral ℚ[X] (dd ^ k * v)) →
      ν₁ u = 0 → IsIntegral ℚ[X] u)
    (hadd₂ : ∀ a b a' b' : A, a * a' = 1 → b * b' = 1 → ν₂ (a * b) = ν₂ a + ν₂ b)
    (hker₂ : ∀ u v : A, u * v = 1 → IsIntegral ℚ[X] u → IsIntegral ℚ[X] v →
      ν₂ u = 0 → Inf u) :
    ∃ n : ℕ, ∃ ν : A → (Fin n → ℤ),
      (∀ a b a' b' : A, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * a) ∧ IsIntegral ℚ[X] (dd ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * b) ∧ IsIntegral ℚ[X] (dd ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : A, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * u) ∧ IsIntegral ℚ[X] (dd ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u ∧ Inf u) := by
  refine ⟨n₁ + n₂, fun x => Fin.append (ν₁ x) (ν₂ x), ?_, ?_⟩
  · intro a b a' b' ha hb hka hkb
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Pi.add_apply, hadd₁ a b a' b' ha hb hka hkb]
    · simp only [Fin.append_right, Pi.add_apply, hadd₂ a b a' b' ha hb]
  · intro u v huv hk h0
    have h01 : ν₁ u = 0 := funext fun j => by
      have := congrFun h0 (Fin.castAdd n₂ j)
      simpa only [Fin.append_left, Pi.zero_apply] using this
    have h02 : ν₂ u = 0 := funext fun j => by
      have := congrFun h0 (Fin.natAdd n₁ j)
      simpa only [Fin.append_right, Pi.zero_apply] using this
    have hu := hker₁ u v huv hk h01
    have hk1 : ∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * (1 : A)) ∧ IsIntegral ℚ[X] (dd ^ k * (1 : A)) :=
      ⟨0, by rw [pow_zero, one_mul]; exact isIntegral_one,
        by rw [pow_zero, one_mul]; exact isIntegral_one⟩
    have hone : ν₁ 1 = 0 := by
      have h := hadd₁ 1 1 1 1 (mul_one 1) (mul_one 1) hk1 hk1
      rw [mul_one] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have hvu' : v * u = 1 := by rw [mul_comm]; exact huv
    have hkv : ∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * v) ∧ IsIntegral ℚ[X] (dd ^ k * u) := by
      obtain ⟨k, k1, k2⟩ := hk
      exact ⟨k, k2, k1⟩
    have hvu := hadd₁ u v v u huv hvu' hk hkv
    rw [huv, hone, h01, zero_add] at hvu
    have hv := hker₁ v u hvu' hkv hvu.symm
    exact ⟨hu, hker₂ u v huv hu hv h02⟩

theorem main : H1 → H2 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 P hP
  have h1' := h1 P hP
  have h2' := h2 P hP
  dsimp only at h1' h2' ⊢
  intro d hd
  obtain ⟨n₁, ν₁, hadd₁, hker₁⟩ := h1' d hd
  obtain ⟨n₂, ν₂, hadd₂, hker₂⟩ := h2'
  exact join_vec _ _ n₁ n₂ ν₁ ν₂ hadd₁ hker₁ hadd₂ hker₂

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
