import Mathlib

/-!
# Congruence Subgroup Chain `Γ_0(p^M) ≤ Γ_0(p^N) ≤ SL_2(ℤ)` and Newform Oldspace Inclusions

Source: https://mathoverflow.net/questions/81837 (answer explaining that
vectors invariant under `Γ_0(p^N)` remain invariant under `Γ_0(p^M)` for all
`M > N`, accounting for Atkin-Lehner oldspace/newform theory; comment `[6]`
contrasting congruence subgroups against non-congruence subgroups).

This statement formalizes four exact group-theoretic pillars directly from the
answer and comment `[6]`:

1. **`Γ_0(N)` is a subgroup of `SL_2(ℤ)` for every `N : ℕ`:**
   `Γ_0(N) := {g ∈ SL_2(ℤ) | (N : ℤ) ∣ g.1 1 0}` is closed under `1`, `*`, and `⁻¹`.
2. **Divisibility inclusion & `p`-power chain (answer):**
   if `N ∣ M`, then `Γ_0(M) ≤ Γ_0(N)` — and in particular for every `p` and
   `N ≤ M`, `Γ_0(p ^ M) ≤ Γ_0(p ^ N)`!
3. **Invariant-vector monotonicity (Atkin-Lehner oldspaces):**
   for any action of `SL_2(ℤ)` on a module `V`, `H ≤ K → V^K ≤ V^H`; hence
   `N ∣ M → V^{Γ_0(N)} ≤ V^{Γ_0(M)}` (and for `N ≤ M`, `V^{Γ_0(p^N)} ≤ V^{Γ_0(p^M)}`!).
4. **Principal congruence subgroup `Γ(N) ≤ Γ_0(N)` is normal and finite-index:**
   the kernel of `SL_2(ℤ) →* SL_2(ZMod N)` lies inside `Γ_0(N)` (for all `N ≥ 1`),
   is normal in `SL_2(ℤ)`, and has finite index in `SL_2(ℤ)` (explaining why
   `Γ_0(N)` is a congruence subgroup of finite index!).

What is not formalized: adelic Euler factorizations of automorphic
representations, supercuspidal types, or Belyi's theorem / Scholl's non-congruence
Galois representations.

Credit: @yhay81
-/

namespace OMA.S_mo_81837

/-- Congruence subgroup `Γ_0(N) ≤ SL_2(ℤ)` of matrices with lower-left entry divisible by `N`. -/
def gamma0 (N : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  carrier := {g | (N : ℤ) ∣ g.1 1 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (N : ℤ) ∣ (a.1 * b.1) 1 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
  inv_mem' {a} ha := by
    change (N : ℤ) ∣ (a⁻¹).1 1 0
    have hinv : (a⁻¹).1 1 0 = -(a.1 1 0) := by
      have h1 : (a⁻¹).1 * a.1 = 1 := congrArg Subtype.val (inv_mul_cancel a)
      have h2 : a.1.det = 1 := a.2
      rw [Matrix.det_fin_two] at h2
      have haa : (a⁻¹).1 = a.1.adjugate := by
        calc (a⁻¹).1 = (a⁻¹).1 * 1 := (Matrix.mul_one _).symm
          _ = (a⁻¹).1 * (a.1.det • 1) := by rw [a.2, one_smul]
          _ = (a⁻¹).1 * (a.1 * a.1.adjugate) := by rw [Matrix.mul_adjugate]
          _ = ((a⁻¹).1 * a.1) * a.1.adjugate := (Matrix.mul_assoc _ _ _).symm
          _ = a.1.adjugate := by rw [h1, Matrix.one_mul]
      rw [haa, Matrix.adjugate_fin_two]; simp
    rw [hinv]; exact dvd_neg.mpr ha

theorem main :
    (∀ N M : ℕ, N ∣ M → gamma0 M ≤ gamma0 N) ∧
    (∀ p N M : ℕ, N ≤ M → gamma0 (p ^ M) ≤ gamma0 (p ^ N)) ∧
    (∀ (V : Type) [AddCommGroup V] [MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) V]
        (N M : ℕ), N ∣ M →
      {v : V | ∀ g ∈ gamma0 N, g • v = v} ⊆ {v : V | ∀ g ∈ gamma0 M, g • v = v}) ∧
    (∀ N : ℕ, 1 ≤ N →
      let red : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod N) :=
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
      red.ker.Normal ∧ red.ker ≤ gamma0 N ∧ red.ker.FiniteIndex) := by
  sorry

end OMA.S_mo_81837
