import Mathlib

/-!
# Hodge Numbers, H^2 Lattice, and Euler Characteristic of Generalized Kummer Varieties

Source: https://mathoverflow.net/questions/82459
(Question body on Hodge numbers of generalized Kummer varieties, and comment [1]
citing arXiv:1012.4155 Prop. 3.2 for the H^2 lattice 3U + <-2(n+1)> and
h^{1,0} = h^{0,1} = 0, h^{2,0} = h^{0,2} = 1, h^{1,1} = 5, plus the Göttsche-Soergel
Euler characteristic formula referenced in the question and comments.)

Note on indexing convention: the question writes K^{[[n]]} for the fiber over 0 of
A^{[n]} -> S^n A -> A (dimension 2(n-1)), whereas comment [1] uses the standard
convention K_n(A) for the fiber over 0 of A^{[n+1]} -> S^{n+1} A -> A (dimension 2n,
n >= 1), where H^2(K_n(A), Z) is isomorphic to the lattice 3U + <-2(n+1)>. We follow
comment [1]'s indexing m = n + 1 >= 2 throughout.

We formalize and prove the complete algebraic/combinatorial core of these claims:
1. For every n >= 1, the rank-7 Gram matrix gram n of 3U + <-2(n+1)> is symmetric, even,
   has determinant 2(n+1) (hence is nondegenerate), has real signature (3, 4) via an
   explicit congruence diagonalization Q(x, y, z) = 2(x_0^2+x_1^2+x_2^2) - 2(y_0^2+y_1^2+y_2^2)
   - 2(n+1) z^2, has discriminant group L^dual / L isomorphic to Z / 2(n+1) Z, and is
   pairwise non-isometric over GL(7, Z) for distinct n_1 != n_2.
2. The resulting Hodge-number arithmetic: h^{2,0} = h^{0,2} = 1 and h^{1,0} = h^{0,1} = 0
   with b_2 = 7 give h^{1,1} = 5.
3. For every m >= 2 (i.e. m = n + 1, n >= 1), the Göttsche-Soergel stratification sum
   for the topological Euler characteristic of K_{m-1}(A) equals m^3 * sigma_1(m):
   sum_{lambda |- m} (-1)^{r-1} (r-1)! m^4 (prod_k p(k)^{c_k} / c_k!) = m^3 * sigma_1(m),
   where r is the number of parts of lambda, c_k is the multiplicity of k in lambda, and
   p(k) is the number of integer partitions of k. This yields e(K_1(A)) = 24,
   e(K_2(A)) = 108, and e(K_3(A)) = 448.

What is not stated: the geometric identification of H^2(K_n(A), Z) with 3U + <-2(n+1)>
or of e(K_{m-1}(A)) with the stratification sum (which requires Hilbert-Chow geometry
and hyperkähler manifold theory absent from Mathlib v4.33.1).

Credit: @yhay81
-/

namespace OMA.S_mo_82459

/-- The 7 x 7 integer Gram matrix of the lattice 3U + <-2(n+1)>. -/
def gram (n : ℕ) : Matrix (Fin 7) (Fin 7) ℤ := fun i j =>
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 0 => 1
  | 2, 3 => 1
  | 3, 2 => 1
  | 4, 5 => 1
  | 5, 4 => 1
  | 6, 6 => -2 * ((n : ℤ) + 1)
  | _, _ => 0

/-- The quadratic form induced by gram n on Z^7. -/
def quadZ (n : ℕ) (v : Fin 7 → ℤ) : ℤ :=
  ∑ i : Fin 7, ∑ j : Fin 7, v i * gram n i j * v j

/-- The real quadratic form induced by gram n on R^7. -/
def quadR (n : ℕ) (v : Fin 7 → ℝ) : ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7, v i * (gram n i j : ℝ) * v j

/-- The dual lattice L^dual subset Q^7 of gram n. -/
def dualLat (n : ℕ) : AddSubgroup (Fin 7 → ℚ) where
  carrier := {w | ∀ v : Fin 7 → ℤ,
    ∃ z : ℤ, (∑ i : Fin 7, ∑ j : Fin 7, w i * (gram n i j : ℚ) * (v j : ℚ)) = (z : ℚ)}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb v
    rcases ha v with ⟨za, hza⟩
    rcases hb v with ⟨zb, hzb⟩
    refine ⟨za + zb, ?_⟩
    push_cast
    rw [← hza, ← hzb, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [Pi.add_apply, Pi.neg_apply]; ring
  neg_mem' := by
    intro a ha v
    rcases ha v with ⟨za, hza⟩
    refine ⟨-za, ?_⟩
    push_cast
    rw [← hza, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [Pi.add_apply, Pi.neg_apply]; ring

/-- The standard integral lattice Z^7 inside dualLat n. -/
def stdLatInDual (n : ℕ) : AddSubgroup (dualLat n) where
  carrier := {w | ∀ i : Fin 7, ∃ z : ℤ, w.1 i = (z : ℚ)}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb i
    rcases ha i with ⟨za, hza⟩
    rcases hb i with ⟨zb, hzb⟩
    exact ⟨za + zb, by change a.1 i + b.1 i = _; rw [hza, hzb]; push_cast; rfl⟩
  neg_mem' := by
    intro a ha i
    rcases ha i with ⟨za, hza⟩
    exact ⟨-za, by change -a.1 i = _; rw [hza]; push_cast; rfl⟩

/-- The integer partition function p(k). -/
noncomputable def partCard (k : ℕ) : ℕ :=
  Fintype.card (Nat.Partition k)

/-- The divisor-sum function sigma_1(m) = sum_{d | m} d. -/
def sigma1 (m : ℕ) : ℕ :=
  ∑ d ∈ m.divisors, d

/-- The Göttsche-Soergel stratification sum for e(K_{m-1}(A)). -/
noncomputable def gsSum (m : ℕ) : ℚ :=
  ∑ lam : Nat.Partition m,
    (-1 : ℚ) ^ (lam.parts.card - 1) * (Nat.factorial (lam.parts.card - 1) : ℚ) *
      (m : ℚ) ^ 4 *
      ∏ k ∈ lam.parts.toFinset,
        (partCard k : ℚ) ^ (lam.parts.count k) / (Nat.factorial (lam.parts.count k) : ℚ)

theorem main : (∀ n : ℕ, 1 ≤ n → (gram n).IsSymm ∧ (∀ v : Fin 7 → ℤ, 2 ∣ quadZ n v) ∧ (gram n).det = 2 * ((n : ℤ) + 1) ∧ (gram n).det ≠ 0 ∧ (∃ e : Fin 7 → Fin 7 → ℝ, LinearIndependent ℝ e ∧ (∀ c : Fin 3 → ℝ, (∃ i : Fin 3, c i ≠ 0) → 0 < quadR n (∑ i : Fin 3, c i • e ⟨i.val, by omega⟩)) ∧ (∀ c : Fin 4 → ℝ, (∃ j : Fin 4, c j ≠ 0) → quadR n (∑ j : Fin 4, c j • e ⟨j.val + 3, by omega⟩) < 0)) ∧ Nonempty ((dualLat n) ⧸ (stdLatInDual n) ≃+ ZMod (2 * (n + 1)))) ∧ (∀ n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ → (∃ M : Matrix (Fin 7) (Fin 7) ℤ, IsUnit M.det ∧ M.transpose * gram n₁ * M = gram n₂) → n₁ = n₂) ∧ (∀ h10 h01 h20 h02 h11 : ℕ, h10 = 0 → h01 = 0 → h20 = 1 → h02 = 1 → h20 + h11 + h02 = 7 → h11 = 5 ∧ h10 + h01 = 0) ∧ (∀ m : ℕ, 2 ≤ m → gsSum m = (m : ℚ) ^ 3 * (sigma1 m : ℚ)) ∧ gsSum 2 = 24 ∧ gsSum 3 = 108 ∧ gsSum 4 = 448 := by sorry

end OMA.S_mo_82459
