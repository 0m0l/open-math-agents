import Mathlib

/-!
# Trace term in the Ito formula for a Q-Wiener vs cylindrical Wiener process

Source: https://mathoverflow.net/questions/241664

Let `V` and `H` be real Hilbert spaces, let `S : V →L[ℝ] V` be a symmetric nonnegative
bounded linear operator (representing `C^{1/2}` where `C = ι ι*`), and let `V₀ = S(V)`
be the range Hilbert space equipped with the Cameron-Martin inner product
`⟨S x, S y⟩_{V₀} = ⟨x, y⟩_V` for `x, y ∈ (ker S)ᗮ`, with `J : V →L[ℝ] V₀` denoting `S`
viewed as a map into `V₀` and `incl : V₀ →L[ℝ] V` the inclusion.

For any Hilbert-Schmidt operator `Φ : V₀ →L[ℝ] H`, any bounded bilinear map
`B : H →L[ℝ] H →L[ℝ] H` (representing `D²f(t, X_t)`), any orthonormal basis `v` of `V`,
and any orthonormal basis `w` of `V₀`, both series
`∑' k, B (Φ (J (v k))) (Φ (J (v k)))` and `∑' k, B (Φ (w k)) (Φ (w k))` converge
unconditionally in `H` and are equal. Moreover, for any `x ∈ H` and any `Tx : H →L[ℝ] H`
representing `⟨B · ·, x⟩_H` (via Riesz representation), the trace
`tr[Tx (Φ J) (Φ J)*]` equals `⟨∑' k, B (Φ (w k)) (Φ (w k)), x⟩_H`.
-/

namespace OMA.S_mo_241664

/-- `Φ : E →L[ℝ] F` is Hilbert-Schmidt if `∑' i, ‖Φ (b i)‖ ^ 2` is summable
for every Hilbert basis `b` of `E`. -/
def IsHilbertSchmidt {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (Φ : E →L[ℝ] F) : Prop :=
  ∀ (α : Type) (b : HilbertBasis α ℝ E), Summable (fun i => ‖Φ (b i)‖ ^ 2)

/-- `V₀` is the Cameron-Martin range Hilbert space `S(V)` of `S : V →L[ℝ] V`,
witnessed by the surjection `J : V →L[ℝ] V₀` and the inclusion `incl : V₀ →L[ℝ] V`
satisfying `incl (J v) = S v` and `⟨J x, J y⟩_{V₀} = ⟨x, y⟩_V` on `(ker S)ᗮ`. -/
def IsCameronMartinSpace {V V₀ : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]
    (S : V →L[ℝ] V) (J : V →L[ℝ] V₀) (incl : V₀ →L[ℝ] V) : Prop :=
  Function.Injective incl ∧
  (∀ v, incl (J v) = S v) ∧
  Function.Surjective J ∧
  ∀ x y : V, x ∈ (LinearMap.ker S.toLinearMap)ᗮ → y ∈ (LinearMap.ker S.toLinearMap)ᗮ →
    inner ℝ (J x) (J y) = inner ℝ x y

theorem main :
    ∀ {V V₀ H ι κ μ : Type}
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (S : V →L[ℝ] V), IsSelfAdjoint S → (∀ v, 0 ≤ inner ℝ (S v) v) →
      ∀ (J : V →L[ℝ] V₀) (incl : V₀ →L[ℝ] V), IsCameronMartinSpace S J incl →
      ∀ (Φ : V₀ →L[ℝ] H), IsHilbertSchmidt Φ →
      ∀ (B : H →L[ℝ] H →L[ℝ] H)
        (v : HilbertBasis ι ℝ V) (w : HilbertBasis κ ℝ V₀)
        (h : HilbertBasis μ ℝ H),
        Summable (fun k => B (Φ (J (v k))) (Φ (J (v k)))) ∧
        Summable (fun k => B (Φ (w k)) (Φ (w k))) ∧
        (∑' k, B (Φ (J (v k))) (Φ (J (v k)))) = (∑' k, B (Φ (w k)) (Φ (w k))) ∧
        ∀ (x : H) (Tx : H →L[ℝ] H),
          (∀ a b, inner ℝ (Tx a) b = inner ℝ (B a b) x) →
          (∑' j, inner ℝ (Tx ((Φ.comp J) ((Φ.comp J).adjoint (h j)))) (h j)) =
            inner ℝ (∑' k, B (Φ (w k)) (Φ (w k))) x := by
  sorry

end OMA.S_mo_241664
