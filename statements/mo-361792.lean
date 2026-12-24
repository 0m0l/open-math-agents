import Mathlib

/-!
# Bott–Samelson vs affine Schubert indexing for ΩSU(2): the rank-one affine Weyl group

Source: https://mathoverflow.net/questions/361792
Question (quoted): "Is there any way to compare these two bases? Are they identical?" (the two bases of
`H_*(ΩG; ℤ)`: Bott–Samelson cycles indexed by affine Weyl group elements whose alcove lies in the
dominant chamber, and affine Schubert varieties of the affine Grassmannian, indexed by `W_aff / W`).
Proved here: for `G = SU(2)`, with the affine Weyl group of type `Ã₁` presented as the Coxeter group
on `s₀, s₁` with `m(s₀,s₁) = ∞`, acting on the line `ℝ ⊇ 𝔱` by `s₁ x = -x`, `s₀ x = 2 - x`
(so the fundamental alcove is `A₀ = (0,1)`):
  (1) the Coxeter length of `w` equals the number of walls (integers) separating `A₀` from `w A₀`,
      i.e. `ℓ w = |⌊w(1/2)⌋|`;
  (2) `w A₀` lies in the dominant chamber `(0,∞)` iff `w` is the minimal-length element of its coset
      `W₀ w`, `W₀ = {1, s₁}` (i.e. `ℓ w < ℓ (s₁ w)`), equivalently `w⁻¹` is the minimal representative
      of `w⁻¹ W₀ ∈ W_aff / W₀`;
  (3) for every `n` there is exactly one such element of length `n`.
Relation to the question (model case): in rank one this shows that the index set of the
Bott–Samelson basis (elements with dominant alcove, dimension = length) is in length-preserving
bijection, via `w ↦ w⁻¹`, with the index set of the affine Schubert basis (minimal representatives of
`W_aff / W₀`, dimension = length), with exactly one index in each length `n` (real degree `2n`); this is
only the combinatorial matching of indices and dimensions that a comparison of the two bases would start from.
Not settled here: the homological statement itself (that the two cycles agree, up to sign, in
`H_{2n}`), and everything for higher rank; no homology or flag varieties are formalized.
Modelling choices: `CoxeterMatrix` `Atilde1` on `Fin 2` with off-diagonal entry `0` (Mathlib's
encoding of `∞`); index `0` is the affine reflection `s₀`, index `1` the finite reflection `s₁`.
`ρ` is the affine action of `W_aff` on `ℝ`, obtained from the universal property of the Coxeter
group (it exists since both reflections are involutions and the off-diagonal relation is empty).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_361792

/-- The Coxeter matrix of the affine Weyl group of type `Ã₁` (the infinite dihedral group);
`0` encodes `m = ∞`. Index `0` = affine simple reflection, index `1` = finite simple reflection. -/
def Atilde1 : CoxeterMatrix (Fin 2) where
  M := !![1, 0; 0, 1]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i i' h := by fin_cases i <;> fin_cases i' <;> simp_all

/-- The affine Weyl group of `SU(2)`, as a Coxeter group. -/
abbrev W : Type := Atilde1.Group

/-- Its Coxeter system. -/
abbrev cs : CoxeterSystem Atilde1 W := Atilde1.toCoxeterSystem

/-- Reflection of the real line in the point `a`: `x ↦ 2a - x`. -/
def pointReflection (a : ℝ) : Equiv.Perm ℝ :=
  Function.Involutive.toPerm (fun x => 2 * a - x) (fun x => by ring)

/-- The generators act by `s₀ = ` reflection in `1`, `s₁ = ` reflection in `0`. -/
def gens : Fin 2 → Equiv.Perm ℝ := ![pointReflection 1, pointReflection 0]

/-- The affine action of `W` on `ℝ` (left action: `(ρ (u * v)) x = ρ u (ρ v x)`). -/
def ρ : W →* Equiv.Perm ℝ := cs.lift ⟨gens, by
  intro i i'
  fin_cases i <;> fin_cases i' <;>
    simp [Atilde1, gens] <;> ext x <;> simp [pointReflection]⟩

theorem main :
    (∀ w : W, cs.length w = Int.natAbs ⌊ρ w (1 / 2)⌋) ∧
    (∀ w : W, ρ w '' Set.Ioo 0 1 ⊆ Set.Ioi 0 ↔ cs.length w < cs.length (cs.simple 1 * w)) ∧
    (∀ n : ℕ, ∃! w : W, cs.length w = n ∧ cs.length w < cs.length (cs.simple 1 * w)) := by
  sorry

end OMA.S_mo_361792
