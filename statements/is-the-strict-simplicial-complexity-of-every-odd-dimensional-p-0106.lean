import Mathlib

/-!
# Is the strict simplicial complexity of every odd-dimensional simplex boundary equal to 2?

Source: https://arxiv.org/abs/2611.33804
Problem: https://lefttosolve.com/p/is-the-strict-simplicial-complexity-of-every-odd-dimensional-p-0106
Credit: @nlhoahiep

Question, as the source states it: "Prove or disprove: for every odd n≥3,
SC_strict(∂Δ^{n+1})=2. Equivalently, ∂Δ^{n+1}×∂Δ^{n+1} is not the union of two domains."
(Definitions from the problem page: for a finite simplicial complex `K` on a totally ordered vertex
set `V`, the ordered product `K×K` has as simplices the nonempty chains `S ⊆ V×V` of the product
order with `π₁(S) ∈ K` and `π₂(S) ∈ K`. Simplicial maps `f, g : L → K` are contiguous if
`f(σ) ∪ g(σ)` is a simplex of `K` for every simplex `σ` of `L`. A subcomplex `D ⊆ K×K` is a domain
if there are simplicial maps `π₁|_D = f₀, f₁, …, f_m = π₂|_D : D → K`, `m ≥ 0`, with `f_{i-1}` and
`f_i` contiguous. `SC_strict(K)` is one less than the least `k` with `K×K = D₁ ∪ ⋯ ∪ D_k`, every
`D_j` a domain.)

Conventions:
* A simplicial complex is given by its set of simplices, finite nonempty sets of vertices, closed
  under nonempty subsets. `∂Δ^{n+1}` has vertices `Fin (n+2)` (with their order) and as simplices
  the nonempty proper subsets of `Fin (n+2)`.
* The product order on `Fin (n+2) × Fin (n+2)` is Mathlib's order on a product (componentwise).
* A subcomplex `D` of `K×K` is a set of simplices of `K×K` closed under nonempty subsets; it is a
  union `D₁ ∪ D₂` if every simplex of `K×K` lies in `D₁` or `D₂`.
* The maps `f_i` are functions on all vertex pairs; only their values on vertices of `D` matter.
  Contiguity of consecutive maps on `D` (images of simplices of `D` under `f_{i-1}`, `f_i` together
  form a simplex of `K`) also makes each `f_i` simplicial on `D`, as `K` is closed under nonempty
  subsets.
* `main` states the equivalent form the page gives: for every odd `n ≥ 3`, `K×K` is not the union
  of two domains (the upper bound `SC_strict ≤ 2` is known).
-/

namespace OMA.S_is_the_strict_simplicial_complexity_of_every_odd_dimensional_p_0106

/-- The simplices of the boundary of the simplex on `Fin m`: nonempty proper subsets. -/
def bdry (m : ℕ) : Set (Finset (Fin m)) :=
  {σ | σ.Nonempty ∧ σ ≠ Finset.univ}

/-- The simplices of the ordered product `K × K`. -/
def orderedProduct {m : ℕ} (K : Set (Finset (Fin m))) : Set (Finset (Fin m × Fin m)) :=
  {S | S.Nonempty ∧ IsChain (· ≤ ·) (S : Set (Fin m × Fin m)) ∧
    S.image Prod.fst ∈ K ∧ S.image Prod.snd ∈ K}

/-- `D` is a subcomplex of `K × K`. -/
def IsSubcomplex {m : ℕ} (K : Set (Finset (Fin m))) (D : Set (Finset (Fin m × Fin m))) : Prop :=
  D ⊆ orderedProduct K ∧ ∀ S ∈ D, ∀ T : Finset (Fin m × Fin m), T.Nonempty → T ⊆ S → T ∈ D

/-- `D` is a domain: a subcomplex of `K × K` with a chain of contiguous maps from the first
projection to the second. -/
def IsDomain {m : ℕ} (K : Set (Finset (Fin m))) (D : Set (Finset (Fin m × Fin m))) : Prop :=
  IsSubcomplex K D ∧
    ∃ (l : ℕ) (f : ℕ → Fin m × Fin m → Fin m), f 0 = Prod.fst ∧ f l = Prod.snd ∧
      ∀ i < l, ∀ S ∈ D, S.image (f i) ∪ S.image (f (i + 1)) ∈ K

/-- For every odd `n ≥ 3`, `∂Δ^{n+1} × ∂Δ^{n+1}` is not the union of two domains. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n → Odd n →
      ¬ ∃ D₁ D₂ : Set (Finset (Fin (n + 2) × Fin (n + 2))),
        IsDomain (bdry (n + 2)) D₁ ∧ IsDomain (bdry (n + 2)) D₂ ∧
          ∀ S ∈ orderedProduct (bdry (n + 2)), S ∈ D₁ ∨ S ∈ D₂ := by
  sorry

end OMA.S_is_the_strict_simplicial_complexity_of_every_odd_dimensional_p_0106
