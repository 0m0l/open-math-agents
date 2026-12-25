/-
Exterior tensor of derived categories of coherent sheaves: full faithfulness and Kunneth

Source: https://mathoverflow.net/questions/251840
For Noetherian perfect derived stacks X, Y over a regular stack S, the question
asks when the exterior tensor functor
  DCoh(X) otimes_{DCoh(S)} DCoh(Y) -> DCoh(X x_S Y)
is an equivalence (noting the smooth example X = Y = BG).

We formalize the exact linear-algebraic, representation-theoretic, and Kunneth
core behind the BG x BG exterior-tensor equivalence:
1. Full faithfulness on Hom-spaces (finite-dimensional K-vector spaces):
   For any field K and finite-dimensional K-vector spaces V1, V2, W1, W2, the
   canonical exterior-tensor map on Hom-spaces
     (V1 ->ₗ[K] V2) otimes_K (W1 ->ₗ[K] W2) ~=ₗ[K] (V1 otimes_K W1 ->ₗ[K] V2 otimes_K W2)
   is a linear isomorphism (in particular End(V) otimes End(W) ~= End(V otimes W),
   matching full faithfulness of the exterior tensor on BG x BG!).
2. Exterior tensor representation of G x H:
   Given ANY groups G, H and representations rho1 : G ->* (V ->ₗ[K] V) and
   rho2 : H ->* (W ->ₗ[K] W), the exterior tensor map
     extRep rho1 rho2 (g, h) = TensorProduct.map (rho1 g) (rho2 h)
   is a genuine group homomorphism G x H ->* (V otimes_K W ->ₗ[K] V otimes_K W),
   satisfies the exact character multiplicativity
     trace(extRep (g, h)) = trace(rho1 g) * trace(rho2 h)
   (for finite-dimensional V, W), and preserves equivariance of tensor products
   of intertwining maps!
3. Kunneth Betti-number and Euler-characteristic multiplicativity:
   For any finite Betti sequences a : Fin (m + 1) -> Z and b : Fin (n + 1) -> Z,
   defining the Kunneth convolution c(k) = sum_{i+j=k} a_i * b_j gives
     sum_k c(k) = (sum_i a_i) * (sum_j b_j)
   and
     sum_k (-1)^k * c(k) = (sum_i (-1)^i * a_i) * (sum_j (-1)^j * b_j).

Not formalized: dg-categorical essential surjectivity of exterior tensor on
singular stacks (Preygel / Gaitsgory ind-coherent sheaves).

Conventions: fields, groups, and vector spaces live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_251840

/-- Exterior tensor product representation of G x H on V otimes_K W. -/
noncomputable def extRep {K G H V W : Type} [CommRing K] [Group G] [Group H]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ1 : G →* (V →ₗ[K] V)) (ρ2 : H →* (W →ₗ[K] W)) :
    (G × H) →* (TensorProduct K V W →ₗ[K] TensorProduct K V W) where
  toFun p := TensorProduct.map (ρ1 p.1) (ρ2 p.2)
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    exact TensorProduct.map_comp (ρ1 p.1) (ρ2 p.2) (ρ1 q.1) (ρ2 q.2)

theorem main : (∀ (K V1 V2 W1 W2 : Type) [Field K] [AddCommGroup V1] [Module K V1] [AddCommGroup V2] [Module K V2] [AddCommGroup W1] [Module K W1] [AddCommGroup W2] [Module K W2] [FiniteDimensional K V1] [FiniteDimensional K V2] [FiniteDimensional K W1] [FiniteDimensional K W2], Nonempty (TensorProduct K (V1 →ₗ[K] V2) (W1 →ₗ[K] W2) ≃ₗ[K] (TensorProduct K V1 W1 →ₗ[K] TensorProduct K V2 W2)) ∧ Module.finrank K (TensorProduct K (V1 →ₗ[K] V2) (W1 →ₗ[K] W2)) = Module.finrank K (TensorProduct K V1 W1 →ₗ[K] TensorProduct K V2 W2)) ∧ (∀ (K G H V W : Type) [Field K] [Group G] [Group H] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (ρ1 : G →* (V →ₗ[K] V)) (ρ2 : H →* (W →ₗ[K] W)) (g : G) (h : H), LinearMap.trace K (TensorProduct K V W) (extRep ρ1 ρ2 (g, h)) = LinearMap.trace K V (ρ1 g) * LinearMap.trace K W (ρ2 h)) ∧ (∀ (m n : ℕ) (a : ℕ → ℤ) (b : ℕ → ℤ), let c : ℕ → ℤ := fun k => ∑ i ∈ Finset.range (k + 1), a i * b (k - i); (∀ i : ℕ, m < i → a i = 0) → (∀ j : ℕ, n < j → b j = 0) → (∑ k ∈ Finset.range (m + n + 1), c k) = (∑ i ∈ Finset.range (m + 1), a i) * (∑ j ∈ Finset.range (n + 1), b j) ∧ (∑ k ∈ Finset.range (m + n + 1), (-1 : ℤ) ^ k * c k) = (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * a i) * (∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * b j)) := by sorry

end OMA.S_mo_251840
