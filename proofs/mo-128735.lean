import OMAStatements.S_mo_128735
import Mathlib

/-!
# Proof for MathOverflow 128735: Centrality of `g` in the 3-variable Sklyanin algebra

We prove `OMA.S_mo_128735.main`: for any commutative ring `k` and `a b c : k`, the degree-3
element `g k a b c` maps into `Subalgebra.center k (SklyaninAlgebra k a b c)`.

In `FreeAlgebra k (Fin 3)`, each commutator `g * v - v * g` for `v ∈ {x, y, z}` is an explicit
`ℤ[a, b, c]`-linear combination of two-sided multiples of the defining quadratic relations
`r1, r2, r3`. Projecting through `RingQuot.mkAlgHom k (Rel k a b c)` kills `r1, r2, r3`, so `g`
commutes with the algebra generators `x, y, z` and hence with every element by `FreeAlgebra.induction`.
-/

universe u

namespace OMA.P_mo_128735

open OMA.S_mo_128735

private lemma comm_x_ideal {k : Type u} [CommRing k] (a b c : k) :
    g k a b c * x k - x k * g k a b c =
      (a * c ^ 2) • (r1 k a b c * y k * z k)
        - (a * c ^ 2) • (y k * z k * r1 k a b c)
        - (c ^ 3) • (x k * y k * r2 k a b c)
        + (b ^ 3) • (x k * y k * r2 k a b c)
        + (c ^ 3) • (y k * r2 k a b c * x k)
        - (a ^ 2 * b) • (y k * x k * r2 k a b c)
        + (b ^ 2 * c) • (r2 k a b c * z k * z k)
        - (a * b * c) • (z k * r2 k a b c * z k)
        + (a ^ 2 * b) • (r3 k a b c * x k * z k)
        - (b ^ 3) • (x k * r3 k a b c * z k)
        + (a * b * c) • (y k * r3 k a b c * y k)
        - (b ^ 2 * c) • (y k * y k * r3 k a b c) := by
  simp only [g, r1, r2, r3, add_mul, mul_add, mul_sub,
    smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

private lemma comm_y_ideal {k : Type u} [CommRing k] (a b c : k) :
    g k a b c * y k - y k * g k a b c =
      - (c ^ 3) • (x k * r1 k a b c * y k)
        + (a * b ^ 2) • (x k * y k * r1 k a b c)
        + (c ^ 3) • (y k * x k * r1 k a b c)
        - (a ^ 3) • (y k * x k * r1 k a b c)
        - (a ^ 2 * c) • (r1 k a b c * z k * z k)
        + (a * b * c) • (z k * r1 k a b c * z k)
        - (b * c ^ 2) • (r2 k a b c * x k * z k)
        + (b * c ^ 2) • (x k * z k * r2 k a b c)
        - (a * b * c) • (x k * r3 k a b c * x k)
        + (a ^ 2 * c) • (x k * x k * r3 k a b c)
        - (a * b ^ 2) • (r3 k a b c * y k * z k)
        + (a ^ 3) • (y k * r3 k a b c * z k) := by
  simp only [g, r1, r2, r3, add_mul, mul_add, mul_sub,
    smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

private lemma comm_z_ideal {k : Type u} [CommRing k] (a b c : k) :
    g k a b c * z k - z k * g k a b c =
      - (c ^ 3) • (r1 k a b c * x k * z k)
        + (a ^ 3) • (r1 k a b c * x k * z k)
        + (b ^ 3) • (x k * r1 k a b c * z k)
        + (b ^ 2 * c) • (r1 k a b c * y k * y k)
        - (a * b * c) • (y k * r1 k a b c * y k)
        + (a ^ 2 * c) • (y k * y k * r1 k a b c)
        + (c ^ 3) • (z k * x k * r1 k a b c)
        - (a ^ 2 * c) • (r2 k a b c * x k * x k)
        + (a * b * c) • (x k * r2 k a b c * x k)
        - (b ^ 2 * c) • (x k * x k * r2 k a b c)
        - (b ^ 3) • (r2 k a b c * y k * z k)
        + (c ^ 3) • (y k * r2 k a b c * z k)
        - (a ^ 3) • (y k * r2 k a b c * z k)
        - (c ^ 3) • (z k * r2 k a b c * y k)
        + (a * c ^ 2) • (r3 k a b c * x k * y k)
        - (a * c ^ 2) • (x k * y k * r3 k a b c) := by
  simp only [g, r1, r2, r3, add_mul, mul_add, mul_sub,
    smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

private lemma main_body : ∀ (k : Type u) [CommRing k] (a b c : k),
    RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) ∈ Subalgebra.center k (SklyaninAlgebra k a b c) := by
  intro k _ a b c
  let π := RingQuot.mkAlgHom k (Rel k a b c)
  have hr1 : π (r1 k a b c) = 0 := by
    rw [← map_zero π]
    exact RingQuot.mkAlgHom_rel k Rel.rel1
  have hr2 : π (r2 k a b c) = 0 := by
    rw [← map_zero π]
    exact RingQuot.mkAlgHom_rel k Rel.rel2
  have hr3 : π (r3 k a b c) = 0 := by
    rw [← map_zero π]
    exact RingQuot.mkAlgHom_rel k Rel.rel3
  have hx : π (g k a b c) * π (x k) = π (x k) * π (g k a b c) := by
    rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, comm_x_ideal]
    simp [map_sub, map_add, map_smul, map_mul, hr1, hr2, hr3]
  have hy : π (g k a b c) * π (y k) = π (y k) * π (g k a b c) := by
    rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, comm_y_ideal]
    simp [map_sub, map_add, map_smul, map_mul, hr1, hr2, hr3]
  have hz : π (g k a b c) * π (z k) = π (z k) * π (g k a b c) := by
    rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, comm_z_ideal]
    simp [map_sub, map_add, map_smul, map_mul, hr1, hr2, hr3]
  rw [Subalgebra.mem_center_iff]
  intro w
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k a b c) w
  induction u using FreeAlgebra.induction with
  | grade0 s =>
      simp only [AlgHom.commutes]
      exact Algebra.commutes s (π (g k a b c))
  | grade1 i =>
      fin_cases i
      · exact hx.symm
      · exact hy.symm
      · exact hz.symm
  | add u₁ u₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, mul_add, ih₁, ih₂]
  | mul u₁ u₂ ih₁ ih₂ =>
      simp only [map_mul, mul_assoc]
      rw [ih₂, ← mul_assoc, ih₁, mul_assoc]

end OMA.P_mo_128735

theorem OMA.solution : type_of% @OMA.S_mo_128735.main :=
  OMA.P_mo_128735.main_body
