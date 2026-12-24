import Mathlib

/-!
# Symmetric differentials on a surface with irregularity three

Source: https://mathoverflow.net/questions/429574 (Francesco Polizzi)
Credit: @Cameron-Lyons (Codex)

We answer the explicitly requested alternative allowing extra hypotheses
on X. Assume q(X) = 3. Keep the original smooth complex projective
general type and globally generated cotangent hypotheses. Write P, Q for
H⁰(K), H⁰(2K), and put a = binom(n+2,2), b = binom(n+1,2). For all n ≥ 2,

  h⁰(Symⁿ Ω) = a,     h¹(Symⁿ Ω) + a dim P = 3a + b dim Q.

In particular, for χ = χ(O) = p_g - 2 one has dim Q = 7χ, by
c₂ = K², Noether, Riemann-Roch and vanishing. The final assertion
also gives the formula in terms of p_g alone.

Here is the cochain formulation. Write V = H⁰(Ω), choose a basis, and
write sᵢ for the signed 2-by-2 minors of evaluation. The evaluation
sequence is 0 → K⁻¹ → V ⊗ O → Ω → 0 with first map given by s.
The sᵢ are independent since they generate the big and base-point-free
K, and μᵢ : P → Q multiplies by sᵢ. The linear relations ∑ sᵢ pᵢ = 0
form a 3-dimensional space, by dualizing the evaluation sequence and
tensoring by K (the kernel bundle is Ω). These are degree-one inputs.

For n ≥ 2 use the presentation
  0 → Symⁿ⁻¹ V ⊗ K⁻¹ → Symⁿ V ⊗ O → Symⁿ Ω → 0.
On an affine Čech cover it is termwise exact. Use a cover by three
affines with affine intersections, e.g. pull back the standard opens
along a finite map to the plane. Split each of the first two cochain
complexes as vector spaces into boundaries, cohomology and lifts of
the next boundaries. This gives the following coordinates in degrees
0,1,2, with all differentials copying only the final boundary summand
to the first summand in the next term.

  A              → A × B       → B × U
  E × C          → C × H × D   → D × W

Indeed H⁰(K⁻¹) = H¹(K⁻¹) = 0 by bigness, nefness and vanishing.
E and H are the monomial copies of H⁰(O) and H¹(O). By Serre duality
U and W are duals of the respective monomial copies of Q and P. The
vertical arrows are F₀,F₁,F₂. Their action on the last cohomology is
the transpose of contraction by s, using monomials and their dual basis.
We compute the actual cycles modulo boundaries of the quotient complex,
for arbitrary choices of splittings, even with infinite cochain spaces.
-/

namespace OMA.S_mo_429574

open Module

abbrev Index (n : ℕ) := Sym (Fin 3) n

variable {k P Q : Type} [Field k] [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]

noncomputable def relations (μ : Fin 3 → P →ₗ[k] Q) : (Fin 3 → P) →ₗ[k] Q where
  toFun p := ∑ i, μ i (p i)
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

noncomputable def contract (μ : Fin 3 → P →ₗ[k] Q) (r : ℕ) :
    (Index (r+1) → P) →ₗ[k] (Index r → Q) where
  toFun p := fun t => ∑ i, μ i (p (Sym.cons i t))
  map_add' := by intros; funext; simp [Finset.sum_add_distrib]
  map_smul' := by intros; funext; simp [Finset.smul_sum]

variable {E H C D W : Type} [AddCommGroup E] [Module k E] [AddCommGroup H] [Module k H]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D] [AddCommGroup W] [Module k W]

/-- The two differentials of the middle complex in the indicated coordinates. -/
def dZero (k E C H D : Type) [Field k] [AddCommGroup E] [Module k E] [AddCommGroup C]
    [Module k C] [AddCommGroup H] [Module k H] [AddCommGroup D] [Module k D] :
    (E × C) →ₗ[k] C × H × D :=
  (LinearMap.snd k E C).prod 0

def dOne (k C H D W : Type) [Field k] [AddCommGroup C] [Module k C] [AddCommGroup H]
    [Module k H] [AddCommGroup D] [Module k D] [AddCommGroup W] [Module k W] :
    (C × H × D) →ₗ[k] D × W :=
  ((LinearMap.snd k H D).comp (LinearMap.snd k C (H × D))).prod 0

/-- In the quotient complex a cocycle is a cochain whose differential is
in the next relation space L. Divide by current relations and boundaries S. -/
noncomputable def classes (d : E →ₗ[k] H) (L : Submodule k H) (S : Submodule k E) :
    Submodule k (E ⧸ S) :=
  (L.comap d).map S.mkQ

theorem main :
    ∀ (k P Q : Type) [Field k] [CharZero k] [AddCommGroup P] [Module k P]
      [AddCommGroup Q] [Module k Q] [FiniteDimensional k P] [FiniteDimensional k Q]
      (s : Fin 3 → P) (μ : Fin 3 → P →ₗ[k] Q),
      LinearIndependent k s → (∀ i j, μ i (s j) = μ j (s i)) →
      finrank k (LinearMap.ker (relations μ)) = 3 →
      ∀ r : ℕ, let n := r + 2
               let a := (n+2).choose 2
               let b := (n+1).choose 2
               let E := Index n → k
               let H := Index n → Fin 3 → k
               let U := Dual k (Index (r+1) → Q)
               let W := Dual k (Index n → P)
               let T := (contract μ (r+1)).dualMap
               Function.Surjective T ∧
               ∀ (A B C D : Type) [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
                 [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
                 (F₀ : A →ₗ[k] E × C) (F₁ : (A × B) →ₗ[k] C × H × D)
                 (F₂ : (B × U) →ₗ[k] D × W),
                 Function.Injective F₁ → Function.Injective F₂ →
                 (∀ x, F₁ (x,0) = ((F₀ x).2,0,0)) →
                 (∀ x y, F₂ (y,0) = ((F₁ (x,y)).2.2,0)) →
                 (∀ y u, (F₂ (y,u)).2 = T u) →
                 let d₀ := dZero k E C H D
                 let d₁ := dOne k C H D W
                 let H₀ := classes d₀ (LinearMap.range F₁) (LinearMap.range F₀)
                 let H₁ := classes d₁ (LinearMap.range F₂)
                   (LinearMap.range F₁ ⊔ LinearMap.range d₀)
                 finrank k H₀ = a ∧
                   finrank k H₁ + a * finrank k P = 3*a + b * finrank k Q ∧
                   ∀ χ : ℕ, finrank k P = χ + 2 → finrank k Q = 7*χ →
                     finrank k H₁ = a + (n+1)*(3*n-1)*χ := by
  sorry

end OMA.S_mo_429574
