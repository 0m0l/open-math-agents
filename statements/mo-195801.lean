import Mathlib

/-!
Source: https://mathoverflow.net/questions/195801

Given a birational morphism from a normal variety `Y` to a variety `X` over `k`, and
a prime divisor `E` on `Y`, put `R = O_{Y,η_E}` inside the common
function field. The closed point of `Spec R` maps to `η_E` on
`Y` and to its image on `X`. Successively blow up the closure of the current
image of this closed point. After finitely many steps the local ring at the lifted
point is `R`. Thus the closure of that point is a divisor realizing the same
divisorial valuation as `E`. This applies in particular when `E` is exceptional.

We use the local-ring formulation of the blowup sequence from Kollár–Mori,
Lemma 2.45. The finite type subalgebras `C` and `B` of the common function field
are affine charts at the image point on `X` and at `η_E` on `Y`,
respectively. The normalized order of vanishing at `E` is represented
multiplicatively by `v`, with values less than `1` on the maximal ideal.
The center on either chart is the prime cut out by `v x < 1`.
The hypothesis on `B` identifies its local ring at that prime with the valuation
ring of `v`. Finite type of this chart is the finiteness input for this
application to a divisor on a given model.
-/

namespace OMA.S_mo_195801

open scoped WithZero

variable {K : Type*} [Field K]

/-- Localization in the common function field at the contraction of the valuation
ring's maximal ideal. The denominators have valuation exactly one. -/
def centerLocalRing (v : Valuation K ℤᵐ⁰) (A : Subring K) : Subring K where
  carrier := {x | ∃ a ∈ A, ∃ b ∈ A, v b = 1 ∧ x = a / b}
  zero_mem' := ⟨0, A.zero_mem, 1, A.one_mem, map_one v, by simp⟩
  one_mem' := ⟨1, A.one_mem, 1, A.one_mem, map_one v, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hvb, rfl⟩ ⟨c, hc, d, hd, hvd, rfl⟩
    have hb0 : b ≠ 0 := by rintro rfl; simp at hvb
    have hd0 : d ≠ 0 := by rintro rfl; simp at hvd
    exact ⟨a * d + b * c, A.add_mem (A.mul_mem ha hd) (A.mul_mem hb hc),
      b * d, A.mul_mem hb hd, by rw [map_mul, hvb, hvd, mul_one],
      div_add_div a c hb0 hd0⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hvb, rfl⟩ ⟨c, hc, d, hd, hvd, rfl⟩
    exact ⟨a * c, A.mul_mem ha hc, b * d, A.mul_mem hb hd,
      by rw [map_mul, hvb, hvd, mul_one], div_mul_div_comm a b c d⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, hvb, rfl⟩
    exact ⟨-a, A.neg_mem ha, b, hb, hvb, (neg_div b a).symm⟩

/-- The affine chart of the blowup in the center ideal, using a nonzero chart
denominator `t` in that ideal. -/
def blowupChart (v : Valuation K ℤᵐ⁰) (A : Subring K) (t : K) : Subring K :=
  Subring.closure ((A : Set K) ∪ {z | ∃ a ∈ A, v a < 1 ∧ z = a / t})

/-- The blowup chart contains the lifted center precisely when its chart
denominator has maximal valuation among elements of the center ideal. Localize
that chart at the lifted center. -/
def BlowupStep (v : Valuation K ℤᵐ⁰) (A D : Subring K) : Prop :=
  ∃ t ∈ A, t ≠ 0 ∧ v t < 1 ∧ (∀ a ∈ A, v a < 1 → v a ≤ v t) ∧
    D = centerLocalRing v (blowupChart v A t)

theorem main :
    ∀ {k K : Type*} [Field k] [Field K] [Algebra k K]
    (C B : Subalgebra k K) (hC : C.FG) (hB : B.FG)
    [IsFractionRing C K] [IsFractionRing B K]
    (v : Valuation K ℤᵐ⁰) (hv : Function.Surjective v)
    (hcenter : C.toSubring ≤ v.valuationSubring.toSubring)
    (hdivisor : centerLocalRing v B.toSubring = v.valuationSubring.toSubring),
    Relation.ReflTransGen (BlowupStep v) (centerLocalRing v C.toSubring)
      (centerLocalRing v B.toSubring) ∧
      ringKrullDim (centerLocalRing v B.toSubring) = 1 := by
  sorry

end OMA.S_mo_195801
