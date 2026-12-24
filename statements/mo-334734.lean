import Mathlib.Logic.Basic

/-!
# Underlying Curve of a Family of Genus-Zero `n`-Punctured Curves (MO-334734)

We formalize why any family of `n`-punctured genus-zero curves
`(C → B, s₁, ..., s_n)` (`n ≥ 3`, in particular `n ≥ 4`) with pairwise disjoint
sections has a **globally trivial** underlying `ℙ¹`-bundle `C ≅ ℙ¹_B`, even
though the `n`-punctured family itself need not be trivial when `n ≥ 4`:

1. **Sharp 3-Transitivity of `PGL₂(ℚ)` on `ℙ¹(ℚ)`**:
   For any three pairwise distinct points `p₁, p₂, p₃ ∈ ℙ¹(ℚ)`, there is a
   unique `g ∈ PGL₂(ℚ)` sending `(p₁, p₂, p₃) ↦ (0, 1, ∞)`. In particular,
   `Aut(ℙ¹, 0, 1, ∞) = {1}` is trivial.
2. **Global Trivialization of `PGL₂`-Cocycles with `n ≥ 3` Disjoint Sections**:
   For any trivializing cover `{U_α}_{α ∈ I}` with `PGL₂`-transition cocycle
   `g_{αβ}` and `n ≥ 3` pairwise disjoint global sections `s₁, ..., s_n`, the
   unique local frames `h_α ∈ PGL₂` normalizing `(s₁, s₂, s₃) ↦ (0, 1, ∞)`
   satisfy `h_α ∘ g_{αβ} = h_β`, so `{g_{αβ}}` is a 1-coboundary and
   `C ≅ ℙ¹_B` globally.
3. **Cross-Ratio Obstruction for `n ≥ 4` (Non-Triviality of Punctured Family)**:
   The cross-ratio is `PGL₂`-invariant, so distinct fibers `(ℙ¹, 0, 1, ∞, 2)`
   and `(ℙ¹, 0, 1, ∞, 3)` of the tautological 4-punctured family over
   `ℙ¹ \ {0, 1, ∞}` are non-isomorphic even though the underlying curve is
   `ℙ¹_B`.
4. **Sharpness of `n ≥ 3`**:
   For `n = 2` points `(0, ∞)`, `PGL₂` has a non-trivial stabilizer
   (`diag(2, 1)`), and for `n = 0`, the smooth genus-zero conic
   `x² + y² + z² = 0` has no rational point.
-/

namespace OMA.S_mo_334734

/-- Rational points of the projective line `ℙ¹(ℚ) = ℚ ∪ {∞}`. -/
inductive P1 : Type where
  | fin : Rat → P1
  | infty : P1

/-- Invertible `2 × 2` matrices `GL₂(ℚ)`. -/
structure GL2 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  det_ne : a * d - b * c ≠ 0

/-- Identity matrix in `GL₂(ℚ)`. -/
def gl2One : GL2 :=
  ⟨1, 0, 0, 1, by grind⟩

/-- Matrix multiplication in `GL₂(ℚ)`. -/
def gl2Mul (M N : GL2) : GL2 :=
  ⟨M.a * N.a + M.b * N.c,
   M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c,
   M.c * N.b + M.d * N.d,
   by
     intro h
     have hdet :
         (M.a * N.a + M.b * N.c) * (M.c * N.b + M.d * N.d) -
         (M.a * N.b + M.b * N.d) * (M.c * N.a + M.d * N.c) =
         (M.a * M.d - M.b * M.c) * (N.a * N.d - N.b * N.c) := by grind
     rw [hdet] at h
     have hM := M.det_ne
     have hN := N.det_ne
     grind⟩

/-- Projective equivalence in `PGL₂(ℚ) = GL₂(ℚ) / ℚ×`. -/
def pgl2Eq (M N : GL2) : Prop :=
  ∃ lam : Rat, lam ≠ 0 ∧
    M.a = lam * N.a ∧ M.b = lam * N.b ∧ M.c = lam * N.c ∧ M.d = lam * N.d

/-- Möbius action of `GL₂(ℚ)` on `ℙ¹(ℚ)`. -/
def pgl2Act (M : GL2) : P1 → P1
  | P1.fin z =>
      if M.c * z + M.d = 0 then P1.infty
      else P1.fin ((M.a * z + M.b) / (M.c * z + M.d))
  | P1.infty =>
      if M.c = 0 then P1.infty
      else P1.fin (M.a / M.c)

/-- Cross-ratio `cr(p₁, p₂, p₃, p₄)` of four points in `ℙ¹(ℚ)`, normalized so
    that `cr(0, 1, ∞, z) = z`. -/
def crossRatio (p1 p2 p3 p4 : P1) : Rat :=
  match p1, p2, p3, p4 with
  | P1.fin x1, P1.fin x2, P1.fin x3, P1.fin x4 =>
      ((x4 - x1) * (x2 - x3)) / ((x4 - x3) * (x2 - x1))
  | P1.infty, P1.fin x2, P1.fin x3, P1.fin x4 =>
      (x2 - x3) / (x4 - x3)
  | P1.fin x1, P1.infty, P1.fin x3, P1.fin x4 =>
      (x4 - x1) / (x4 - x3)
  | P1.fin x1, P1.fin x2, P1.infty, P1.fin x4 =>
      (x4 - x1) / (x2 - x1)
  | P1.fin x1, P1.fin x2, P1.fin x3, P1.infty =>
      (x2 - x3) / (x2 - x1)
  | _, _, _, _ => 0

/-- Main theorem for MO-334734: sharp 3-transitivity of `PGL₂(ℚ)`, global
    trivialization of any `PGL₂`-cocycle (`ℙ¹`-bundle) admitting `n ≥ 3`
    disjoint sections, cross-ratio obstruction for `n ≥ 4`, and sharpness for
    `n < 3`. -/
theorem main :
    -- (1) Faithful group action and triviality of `Aut(ℙ¹, 0, 1, ∞)`
    ((∀ M N : GL2, pgl2Eq M N ↔ (∀ p : P1, pgl2Act M p = pgl2Act N p)) ∧
      (∀ (M N : GL2) (p : P1), pgl2Act (gl2Mul M N) p = pgl2Act M (pgl2Act N p)) ∧
      (∀ p : P1, pgl2Act gl2One p = p) ∧
      (∀ M : GL2,
        (pgl2Act M (P1.fin 0) = P1.fin 0 ∧
         pgl2Act M (P1.fin 1) = P1.fin 1 ∧
         pgl2Act M P1.infty = P1.infty) ↔ pgl2Eq M gl2One)) ∧
    -- (2) Sharp 3-transitivity of `PGL₂(ℚ)` on `ℙ¹(ℚ)`
    (∀ p1 p2 p3 : P1, p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      (∃ M : GL2,
        pgl2Act M p1 = P1.fin 0 ∧
        pgl2Act M p2 = P1.fin 1 ∧
        pgl2Act M p3 = P1.infty) ∧
      (∀ M1 M2 : GL2,
        pgl2Act M1 p1 = pgl2Act M2 p1 →
        pgl2Act M1 p2 = pgl2Act M2 p2 →
        pgl2Act M1 p3 = pgl2Act M2 p3 →
        pgl2Eq M1 M2)) ∧
    -- (3) Global trivialization of any `ℙ¹`-bundle (`PGL₂`-cocycle) with
    --     `n ≥ 3` pairwise disjoint global sections (in particular `n ≥ 4`):
    --     the transition cocycle is a 1-coboundary `h_α ∘ g_{αβ} = h_β`
    (∀ (I : Type) (n : Nat) (hn : n ≥ 3)
      (g : I → I → GL2)
      (s : Fin n → I → P1),
      (∀ (i j : Fin n) (α : I), i ≠ j → s i α ≠ s j α) →
      (∀ (i : Fin n) (α β : I), pgl2Act (g α β) (s i β) = s i α) →
      ∃ h : I → GL2,
        (∀ α β : I, pgl2Eq (gl2Mul (h α) (g α β)) (h β)) ∧
        (∀ α : I,
          pgl2Act (h α) (s ⟨0, by omega⟩ α) = P1.fin 0 ∧
          pgl2Act (h α) (s ⟨1, by omega⟩ α) = P1.fin 1 ∧
          pgl2Act (h α) (s ⟨2, by omega⟩ α) = P1.infty)) ∧
    -- (4) Cross-ratio `PGL₂`-invariance and non-triviality of 4-punctured families
    ((∀ (M : GL2) (p1 p2 p3 p4 : P1),
        p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
        crossRatio (pgl2Act M p1) (pgl2Act M p2) (pgl2Act M p3) (pgl2Act M p4) =
          crossRatio p1 p2 p3 p4) ∧
      crossRatio (P1.fin 0) (P1.fin 1) P1.infty (P1.fin 2) = 2 ∧
      crossRatio (P1.fin 0) (P1.fin 1) P1.infty (P1.fin 3) = 3 ∧
      ¬ (∃ M : GL2,
        pgl2Act M (P1.fin 0) = P1.fin 0 ∧
        pgl2Act M (P1.fin 1) = P1.fin 1 ∧
        pgl2Act M P1.infty = P1.infty ∧
        pgl2Act M (P1.fin 2) = P1.fin 3)) ∧
    -- (5) Sharpness for `n < 3`: nontrivial stabilizer of 2 points `(0, ∞)`,
    --     and genus-zero conic `x² + y² + z² = 0` without rational points
    ((∃ M : GL2,
        ¬ pgl2Eq M gl2One ∧
        pgl2Act M (P1.fin 0) = P1.fin 0 ∧
        pgl2Act M P1.infty = P1.infty) ∧
      (∀ x y z : Rat, x * x + y * y + z * z = 0 → x = 0 ∧ y = 0 ∧ z = 0)) := by
  sorry

end OMA.S_mo_334734
