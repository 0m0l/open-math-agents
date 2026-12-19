import Mathlib

/-!
# Lower bound for the Følner pre-invariant Fol(L(F_m), X_m)

Source: https://mathoverflow.net/questions/126644
Credit: @kent234535

For the free group `F_m` on `m` generators `a_l` (`l : Fin m`) acting on `ℓ²(F_m)` by left
translation `U_l δ_g = δ_{a_l g}`, `QCond m ε` asserts the existence of a nonzero finite-rank
orthonormal system `ξ_1, …, ξ_k ∈ ℓ²(F_m)` such that for all `l : Fin m`,
`∑_{i,j} |T^l_{i,j}|^2 ≥ k (1 - ε^2 / 2)` and `|∑_i T^l_{i,i}| ≤ k ε`, where
`T^l_{i,j} = ⟨U_l ξ_j, ξ_i⟩`. Then `folInvariant m := inf {ε > 0 | QCond m ε}`.

We formalize both questions of the post:
1. For all `m ≥ 2`, `folInvariant m ≥ √(2 * (1 - √(2m - 1) / m)) > 0`.
2. The pre-invariant depends on the rank, as witnessed by `folInvariant 2 < folInvariant 162`.
-/

namespace OMA.S_mo_126644

/-- Left regular translation on `ℓ²(F_m)` by an element `a : FreeGroup (Fin m)`. -/
noncomputable def leftShift (m : ℕ) (a : FreeGroup (Fin m))
    (f : lp (fun _ : FreeGroup (Fin m) => ℂ) 2) :
    lp (fun _ : FreeGroup (Fin m) => ℂ) 2 :=
  ⟨fun g => f (a⁻¹ * g), by
    change Memℓp (fun g : FreeGroup (Fin m) => f (a⁻¹ * g)) 2
    rw [memℓp_gen_iff (by norm_num)]
    have hf : Summable (fun g : FreeGroup (Fin m) => ‖f g‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff (by norm_num)).mp (show Memℓp f 2 from f.2)
    exact (Equiv.summable_iff (Equiv.mulLeft a⁻¹)).mpr hf⟩

/-- The Bannon–Ravichandran condition `Q(X_m, ε)` for a nonzero finite-rank projection in
`B(ℓ²(F_m))` represented by an orthonormal basis `ξ : Fin k → ℓ²(F_m)` (`k > 0`). -/
def QCond (m : ℕ) (ε : ℝ) : Prop :=
  ∃ (k : ℕ) (_ : 0 < k)
    (ξ : Fin k → lp (fun _ : FreeGroup (Fin m) => ℂ) 2),
    Orthonormal ℂ ξ ∧
    ∀ l : Fin m,
      (k : ℝ) * (1 - ε ^ 2 / 2) ≤
        ∑ i : Fin k, ∑ j : Fin k,
          ‖@inner ℂ (lp (fun _ : FreeGroup (Fin m) => ℂ) 2) _
            (ξ i) (leftShift m (FreeGroup.of l) (ξ j))‖ ^ 2 ∧
      ‖∑ i : Fin k,
        @inner ℂ (lp (fun _ : FreeGroup (Fin m) => ℂ) 2) _
          (ξ i) (leftShift m (FreeGroup.of l) (ξ i))‖ ≤ (k : ℝ) * ε

/-- The pre-invariant `Fol(L(F_m), X_m) = inf {ε > 0 | Q(X_m, ε)}`. -/
noncomputable def folInvariant (m : ℕ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ QCond m ε}

/-- An explicit positive lower bound for each nonabelian rank and a strict comparison between
two ranks, answering the two questions of the post. -/
theorem main :
    (∀ m : ℕ, 2 ≤ m →
      0 < Real.sqrt (2 * (1 - Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ))) ∧
      Real.sqrt (2 * (1 - Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ))) ≤ folInvariant m) ∧
    folInvariant 2 < folInvariant 162 := by
  sorry

end OMA.S_mo_126644
