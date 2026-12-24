import Mathlib

/-!
# A_2 to A_3 monodromy stabilization example (MO 333340)

Source: https://mathoverflow.net/questions/333340
Specifically, this formalizes the explicit counterexample described in the answer comments
(and noted as extending the question) showing that a hypothesis on the monodromy `h` is
necessary in the final sentence of Corollary 3.1 of Colin and Honda: the Picard-Lefschetz
monodromy `h_2 = T_0 T_1` of the `A_2` singularity `x^2 + y^3` (two right-handed Dehn twists
along curves with intersection number `1`) is periodic of order `6` on `H_1 = Z^2`, and its
stabilization `h_3 = T_0 T_1 T_2` to the `A_3` singularity `x^2 + y^4` (composing with a third
right-handed Dehn twist along a curve meeting the second curve once and the first zero times)
is again periodic, of exact order `4` on `H_1 = Z^3` (fixing the boundary radical class
`e_0 + e_2`). It also records the abstract braid-group statement that in any monoid (such as
the Artin braid groups `B_3` and `B_4`), the corresponding powers `(s_1 s_2)^3 = Delta_3^2` and
`(s_1 s_2 s_3)^4 = Delta_4^2` of the Coxeter elements are central (commute with every
generator), so they are trivial modulo the center.

Conventions:
- The `A_2` intersection form is `omega_2(u, v) = u_0 v_1 - u_1 v_0` on `Fin 2 -> Int`, and the
  `A_3` intersection form is `omega_3(u, v) = (u_0 v_1 - u_1 v_0) + (u_1 v_2 - u_2 v_1)` on
  `Fin 3 -> Int`.
- The right-handed Picard-Lefschetz transvection along `a` is `u |-> u - omega(u, a) * a`.
  In the standard basis, the matrices are `A_0 = !![1, 1; 0, 1]`, `A_1 = !![1, 0; -1, 1]` for
  `A_2`, and `B_0 = !![1, 1, 0; 0, 1, 0; 0, 0, 1]`, `B_1 = !![1, 0, 0; -1, 1, 1; 0, 0, 1]`,
  `B_2 = !![1, 0, 0; 0, 1, 0; 0, -1, 1]` for `A_3`.

Not stated here:
- The surface mapping-class-group isotopy statement of Colin-Honda Corollary 3.1 itself, or the
  topological identification of the Milnor fibers of `x^2 + y^3` and `x^2 + y^4` with the once-
  and twice-punctured torus.
- Full faithfulness of the mapping class group action on homology (handled abstractly via the
  Artin braid relations in an arbitrary monoid).

Credit: @yhay81
-/

namespace OMA.S_mo_333340

theorem main :
    let w2 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![-1, 0]]
    let A0 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![0, 1]]
    let A1 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![-1, 1]]
    let h2 : Matrix (Fin 2) (Fin 2) ℤ := A0 * A1
    let w3 : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]]
    let B0 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
    let B1 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![-1, 1, 1], ![0, 0, 1]]
    let B2 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, -1, 1]]
    let h3 : Matrix (Fin 3) (Fin 3) ℤ := B0 * B1 * B2
    (∀ u v : Fin 2 → ℤ,
      Matrix.mulVec A0 u = u - (dotProduct u (w2.mulVec ![1, 0])) • ![1, 0] ∧
      Matrix.mulVec A1 u = u - (dotProduct u (w2.mulVec ![0, 1])) • ![0, 1] ∧
      dotProduct (Matrix.mulVec h2 u) (w2.mulVec (Matrix.mulVec h2 v)) =
        dotProduct u (w2.mulVec v)) ∧
    w2 0 1 = 1 ∧
    A0 * A1 * A0 = A1 * A0 * A1 ∧
    h2 ^ 6 = 1 ∧
    (∀ k : ℕ, 0 < k → k < 6 → h2 ^ k ≠ 1) ∧
    h2 ^ 3 = -1 ∧
    (∀ u : Fin 3 → ℤ,
      Matrix.mulVec B0 u = u - (dotProduct u (w3.mulVec ![1, 0, 0])) • ![1, 0, 0] ∧
      Matrix.mulVec B1 u = u - (dotProduct u (w3.mulVec ![0, 1, 0])) • ![0, 1, 0] ∧
      Matrix.mulVec B2 u = u - (dotProduct u (w3.mulVec ![0, 0, 1])) • ![0, 0, 1]) ∧
    w3 0 1 = 1 ∧ w3 1 2 = 1 ∧ w3 0 2 = 0 ∧
    (∀ i j : Fin 2, B0 i.castSucc j.castSucc = A0 i j ∧ B1 i.castSucc j.castSucc = A1 i j) ∧
    B0.mulVec ![0, 0, 1] = ![0, 0, 1] ∧
    B1.mulVec ![0, 0, 1] = ![0, 1, 1] ∧
    B0 * B1 * B0 = B1 * B0 * B1 ∧
    B1 * B2 * B1 = B2 * B1 * B2 ∧
    B0 * B2 = B2 * B0 ∧
    h3.transpose * w3 * h3 = w3 ∧
    h3.det = 1 ∧
    h3 ^ 4 = 1 ∧
    (∀ k : ℕ, 0 < k → k < 4 → h3 ^ k ≠ 1) ∧
    h3.mulVec ![1, 0, 1] = ![1, 0, 1] ∧
    w3.mulVec ![1, 0, 1] = 0 ∧
    (∀ {M : Type} [Monoid M] (s1 s2 s3 : M),
      s1 * s2 * s1 = s2 * s1 * s2 →
      s2 * s3 * s2 = s3 * s2 * s3 →
      s1 * s3 = s3 * s1 →
      let d3 := s1 * s2 * s1
      let d4 := s1 * s2 * s3 * s1 * s2 * s1
      (s1 * s2) ^ 3 = d3 * d3 ∧
      Commute ((s1 * s2) ^ 3) s1 ∧
      Commute ((s1 * s2) ^ 3) s2 ∧
      (s1 * s2 * s3) ^ 4 = d4 * d4 ∧
      Commute ((s1 * s2 * s3) ^ 4) s1 ∧
      Commute ((s1 * s2 * s3) ^ 4) s2 ∧
      Commute ((s1 * s2 * s3) ^ 4) s3) := by
  sorry

end OMA.S_mo_333340
