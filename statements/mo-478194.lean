import Mathlib

/-!
# `GL_2`, `SL_2`, and Metaplectic Double-Cover Central Extensions `Mp_2`

Source: https://mathoverflow.net/questions/478194 (question body comparing
automorphic forms on `GL_2`, `SL_2`, and the metaplectic double cover `Mp_2`
of `Sp_2 = SL_2`).

This statement formalizes four exact group-theoretic pillars relating
`GL_2(K)`, `SL_2(K)`, and central `ℤ/2ℤ`-extensions modeling `Mp_2`:

1. **Exact determinant sequence `1 → SL_2(K) → GL_2(K) → Kˣ → 1`:**
   for any field `K`, the determinant homomorphism
   `det : GL (Fin 2) K →* Kˣ` is surjective, so `GL (Fin 2) K ⧸ det.ker ≃* Kˣ`
   (and `det.ker` consists of all matrices of determinant `1`, i.e., `SL_2(K)`!).
2. **Intersection of the center `Z(GL_2(K))` with `SL_2(K)` is `{±I}`:**
   for any field `K`, a scalar matrix `c • 1` has determinant `1` **iff**
   `c = 1 ∨ c = -1` (giving the central subgroup `{±1}` of `SL_2(K)`!).
3. **Central `ℤ/2ℤ`-extension group law (modeling `Mp_2 → SL_2`):**
   for any group `G` and any normalized `2`-cocycle `c : G → G → ZMod 2`
   (`∀ g, c 1 g = 0`, `∀ g, c g 1 = 0`,
    `∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)`), the product
   `G × ZMod 2` equipped with `(g, ε) * (h, δ) := (g * h, ε + δ + c g h)` and
   identity `(1, 0)` is associative, unital, admits two-sided inverses
   `(g⁻¹, -(c g g⁻¹) - ε)`, and contains the central subgroup `{(1, ε)}`
   mapping trivially under projection `fst : G × ZMod 2 → G`!
4. **Centralizer characterization of scalars in `GL_2(K)`:**
   for any field `K` and any `M : Matrix (Fin 2) (Fin 2) K`, `M` commutes with
   all matrices in `M_2(K)` **iff** `∃ c : K, M = c • 1`.

What is not formalized: Weil representations, Kubota's metaplectic `2`-cocycle
on `SL_2(𝔸)`, or Labesse-Langlands endoscopy for `SL_2`.

Credit: @yhay81
-/

namespace OMA.S_mo_478194

theorem main :
    (∀ (K : Type) [Field K],
      let detH : Matrix.GeneralLinearGroup (Fin 2) K →* Kˣ := Matrix.GeneralLinearGroup.det;
      Function.Surjective detH ∧
      Nonempty ((Matrix.GeneralLinearGroup (Fin 2) K ⧸ detH.ker) ≃* Kˣ)) ∧
    (∀ (K : Type) [Field K] (c : K),
      (c • (1 : Matrix (Fin 2) (Fin 2) K)).det = 1 ↔ c = 1 ∨ c = -1) ∧
    (∀ (G : Type) [Group G] (c : G → G → ZMod 2),
      (∀ g : G, c 1 g = 0) → (∀ g : G, c g 1 = 0) →
      (∀ g h k : G, c g h + c (g * h) k = c h k + c g (h * k)) →
      let mul : G × ZMod 2 → G × ZMod 2 → G × ZMod 2 :=
        fun x y ↦ (x.1 * y.1, x.2 + y.2 + c x.1 y.1);
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x, mul (1, 0) x = x ∧ mul x (1, 0) = x) ∧
      (∀ x, ∃ y, mul x y = (1, 0) ∧ mul y x = (1, 0)) ∧
      (∀ (ε : ZMod 2) (x : G × ZMod 2), mul (1, ε) x = mul x (1, ε))) ∧
    (∀ (K : Type) [Field K] (M : Matrix (Fin 2) (Fin 2) K),
      (∀ A : Matrix (Fin 2) (Fin 2) K, M * A = A * M) ↔
      ∃ c : K, M = c • (1 : Matrix (Fin 2) (Fin 2) K)) := by
  sorry

end OMA.S_mo_478194
