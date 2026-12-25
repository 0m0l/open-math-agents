import Mathlib

/-!
# Classical Lie algebra stabilizers on `S^{15}` vs the octonionic Heisenberg geometry of `F_4^{(-20)}`

Source: https://mathoverflow.net/questions/74660
Where the claims appear:
- Question body: whether a generalized flag manifold `G/P` of a simple classical group
  `G ∈ {SL, SO, Sp}` admits a transitive action of `F_4` with parabolic stabilizer `Q = F_4 ∩ P`.
- Question comment [1] (and [2]): `F_4^{(-20)}` acts transitively on the `15`-sphere `S^{15}`
  (the boundary of the octonionic hyperbolic plane `𝕆ℍ^2`), which is also a homogeneous/flag
  manifold of `SL(16, ℝ)`, `SO(16)`, and `Sp(8, ℝ)` with stabilizer a maximal parabolic (or
  isotropy) subgroup, yet the Lie-theoretic structures on `S^{15}` differ fundamentally.

This formalization establishes:
1. Exact real Lie algebra and stabilizer dimensions on `S^{15} ⊂ ℝ^{16}`:
   `dim so(16) = 120` with `e_0`-stabilizer `dim = 105` (`120 - 105 = 15`),
   `dim sl(16, ℝ) = 255` with ray-stabilizer `dim = 240` (`255 - 240 = 15`),
   `dim sp(16, ℝ) = 136` with ray-stabilizer `dim = 121` (`136 - 121 = 15`),
   matching `dim F_4 - dim (ℝ ⊕ so(7) ⊕ (𝕆 ⊕ Im 𝕆)) = 52 - (1 + 21 + 8 + 7) = 15` (and noting
   `dim so(7) = 21`).
2. Construction of the `15`-dimensional octonionic Heisenberg Lie algebra `H(𝕆) = ℝ^8 × ℝ^7`
   (the nilradical of the point stabilizer in `F_4^{(-20)}` on `∂(𝕆ℍ^2) = S^{15}`), via the
   Cayley-Dickson octonion multiplication `octMul` on `ℝ^8`: its bracket
   `heisBracket (u, p) (v, q) = (0, fun k => 2 * octMul u (octConj v) k.succ)` is bilinear,
   skew-symmetric, satisfies the Jacobi identity, is non-abelian and `2`-step nilpotent, and has
   exact center `{0} × ℝ^7` of dimension `7` (with `8`-dimensional horizontal quotient `ℝ^8`).
3. Irreducibility / invariant-subspace obstruction on the tangent space `T_{[e_0]} S^{15} = ℝ^{15}`:
   - The `so(16)` isotropy subalgebra stabilizing `e_0` (`≅ so(15)`) acts irreducibly on `ℝ^{15}`
     (no proper nonzero invariant subspace).
   - The `sl(16, ℝ)` ray-stabilizer subalgebra acts irreducibly on `ℝ^{16} / ℝ e_0` (no proper
     nonzero invariant subspace).
   - The `sp(16, ℝ)` ray-stabilizer subalgebra (for `J = [[0, I_8], [-I_8, 0]]`) preserves the
     `14`-dimensional contact hyperplane `H = {v ∈ ℝ^{16} / ℝ e_0 : v_8 = 0}` and NO other proper
     nonzero subspace — in particular, none of these three classical stabilizers preserves a `7`-
     or `8`-dimensional subspace corresponding to the octonionic Heisenberg splitting `7 + 8 = 15`.

Not formalized here: non-embeddability of the full Lie group `F_4^{(-20)}` into `SL(16, ℝ)`,
`SO(16)`, `Sp(8, ℝ)`, or `SO(17, 1)`, or the classification tables of Cohen-Cooperstein cited in
comment [0].

Credit: @yhay81
-/

namespace OMA.S_mo_74660

/-- Real skew-symmetric Lie algebra `so(n)`. -/
def soR (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | A.transpose = -A}
  add_mem' := fun {A B} hA hB => by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢; rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' := fun c _ hA => by
    simp only [Set.mem_ofPred_eq] at hA ⊢; rw [Matrix.transpose_smul, hA, smul_neg]

/-- Real traceless Lie algebra `sl(n, ℝ)`. -/
def slR (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) ℝ ℝ)

/-- Standard `16 × 16` symplectic form `J = [[0, I_8], [-I_8, 0]]`. -/
def sympJ16 : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j =>
    if i.1 + 8 = j.1 then 1 else if j.1 + 8 = i.1 then -1 else 0

/-- Real symplectic Lie algebra `sp(16, ℝ)` (often denoted `sp(8, ℝ)`). -/
def sp16R : Submodule ℝ (Matrix (Fin 16) (Fin 16) ℝ) where
  carrier := {A | A.transpose * sympJ16 + sympJ16 * A = 0}
  add_mem' := fun {A B} hA hB => by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    have : A.transpose * sympJ16 + B.transpose * sympJ16 + (sympJ16 * A + sympJ16 * B) =
      (A.transpose * sympJ16 + sympJ16 * A) + (B.transpose * sympJ16 + sympJ16 * B) := by abel
    rw [this, hA, hB, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c _ hA => by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]

/-- Ray stabilizer `{A ∈ g : ∃ c, A e_0 = c • e_0}` of `e_0 ∈ ℝ^{16}` inside a matrix subalgebra. -/
def rayStab (g : Submodule ℝ (Matrix (Fin 16) (Fin 16) ℝ)) :
    Submodule ℝ (Matrix (Fin 16) (Fin 16) ℝ) where
  carrier := {A | A ∈ g ∧ ∀ i : Fin 16, i ≠ 0 → A i 0 = 0}
  add_mem' := fun {A B} hA hB =>
    ⟨g.add_mem hA.1 hB.1, fun i hi => by simp [hA.2 i hi, hB.2 i hi]⟩
  zero_mem' := ⟨g.zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun c _ hA =>
    ⟨g.smul_mem c hA.1, fun i hi => by simp [hA.2 i hi]⟩

/-- Induced action of a ray-stabilizer matrix on `T_{[e_0]} S^{15} ≃ ℝ^{15}` (coordinates `1..15`). -/
def quotAction (A : Matrix (Fin 16) (Fin 16) ℝ) (v : Fin 15 → ℝ) : Fin 15 → ℝ :=
  fun i => ∑ j : Fin 15, A i.succ j.succ * v j

/-- A subspace `W ⊂ ℝ^{15}` is invariant under the induced action of `S ⊆ Matrix 16 16 ℝ`. -/
def IsInvSub (S : Submodule ℝ (Matrix (Fin 16) (Fin 16) ℝ)) (W : Submodule ℝ (Fin 15 → ℝ)) : Prop :=
  ∀ A ∈ S, ∀ v ∈ W, quotAction A v ∈ W

/-- Quaternion multiplication on `ℝ^4`. -/
def quatMul (a b : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3
  | 1 => a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2
  | 2 => a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1
  | 3 => a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0

/-- Quaternion conjugation on `ℝ^4`. -/
def quatConj (a : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => a 0
  | 1 => -a 1
  | 2 => -a 2
  | 3 => -a 3

/-- Cayley-Dickson octonion multiplication on `ℝ^8` (split into pairs of quaternions). -/
def octMul (x y : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let a : Fin 4 → ℝ := fun i => x ⟨i.1, by omega⟩
  let b : Fin 4 → ℝ := fun i => x ⟨i.1 + 4, by omega⟩
  let c : Fin 4 → ℝ := fun i => y ⟨i.1, by omega⟩
  let d : Fin 4 → ℝ := fun i => y ⟨i.1 + 4, by omega⟩
  let r0 := fun i => quatMul a c i - quatMul (quatConj d) b i
  let r1 := fun i => quatMul d a i + quatMul b (quatConj c) i
  fun k => if h : k.1 < 4 then r0 ⟨k.1, h⟩ else r1 ⟨k.1 - 4, by omega⟩

/-- Octonion conjugation on `ℝ^8`. -/
def octConj (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun k => if k = 0 then x 0 else -x k

/-- The `15`-dimensional octonionic Heisenberg Lie bracket on `𝕆 × Im 𝕆 = ℝ^8 × ℝ^7`. -/
def heisBracket (x y : (Fin 8 → ℝ) × (Fin 7 → ℝ)) : (Fin 8 → ℝ) × (Fin 7 → ℝ) :=
  (0, fun k => 2 * octMul x.1 (octConj y.1) k.succ)

/-- The `14`-dimensional symplectic contact hyperplane `{v ∈ ℝ^{15} : v_7 = 0}` (index `8` in `ℝ^{16}`). -/
def contactH14 : Submodule ℝ (Fin 15 → ℝ) where
  carrier := {v | v ⟨7, by norm_num⟩ = 0}
  add_mem' := fun {u v} hu hv => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at hu hv ⊢; rw [hu, hv, add_zero]
  zero_mem' := rfl
  smul_mem' := fun c _ hu => by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hu ⊢; rw [hu, mul_zero]

theorem main :
    (Module.finrank ℝ (soR 16) = 120 ∧
      Module.finrank ℝ (rayStab (soR 16)) = 105 ∧
      Module.finrank ℝ (soR 7) = 21 ∧
      Module.finrank ℝ (slR 16) = 255 ∧
      Module.finrank ℝ (rayStab (slR 16)) = 240 ∧
      Module.finrank ℝ sp16R = 136 ∧
      Module.finrank ℝ (rayStab sp16R) = 121 ∧
      52 - (1 + Module.finrank ℝ (soR 7) + 8 + 7) = 15) ∧
    (Module.finrank ℝ ((Fin 8 → ℝ) × (Fin 7 → ℝ)) = 15 ∧
      (∀ x y, heisBracket x y = -heisBracket y x) ∧
      (∀ x y z, heisBracket x (heisBracket y z) = 0) ∧
      (∀ x y z,
        heisBracket x (heisBracket y z) + heisBracket y (heisBracket z x) +
          heisBracket z (heisBracket x y) = 0) ∧
      (∃ x y, heisBracket x y ≠ 0) ∧
      (∀ x : (Fin 8 → ℝ) × (Fin 7 → ℝ),
        (∀ y, heisBracket x y = 0) ↔ x.1 = 0)) ∧
    ((∀ W : Submodule ℝ (Fin 15 → ℝ), IsInvSub (rayStab (soR 16)) W →
        W = ⊥ ∨ W = ⊤) ∧
      (∀ W : Submodule ℝ (Fin 15 → ℝ), IsInvSub (rayStab (slR 16)) W →
        W = ⊥ ∨ W = ⊤) ∧
      (IsInvSub (rayStab sp16R) contactH14 ∧
        Module.finrank ℝ contactH14 = 14 ∧
        ∀ W : Submodule ℝ (Fin 15 → ℝ), IsInvSub (rayStab sp16R) W →
          W = ⊥ ∨ W = contactH14 ∨ W = ⊤)) := by
  sorry

end OMA.S_mo_74660
