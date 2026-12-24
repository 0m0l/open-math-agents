import Mathlib

/-!
# Contraction Map `Λ² V → V∨` Across the Four `GL(6)`-Orbits of `Λ³ V∨`

Source: https://mathoverflow.net/q/253323
Location: Comment [0] (4th comment on the question, by Sasha / Alexander Kuznetsov):
"The map Λ² V ⊗ O(-1) → V∨ ⊗ O on P(Λ³ V∨) is surjective at the open orbit of X (this is easy
to see, because a general point of X looks as x₁₂₄ - x₁₃₅ + x₂₃₆, and its convolutions with
bivectors generate V∨). Furthermore, at the next orbit (with general point x₁₂₃ + x₁₄₅) the
cokernel has rank 1, and on the Grassmannian it has rank 3."

Statement:
Let `V = Fin 6 → k` for an arbitrary field `k` (in particular `k = ℂ`), and represent a 3-form
`ω ∈ Λ³ V∨` by its alternating coordinate tensor `ω : Fin 6 → Fin 6 → Fin 6 → k` (satisfying
`ω i j l = -ω j i l = -ω i l j` and `ω i i l = 0`, where `x_{abc}` denotes the unique
alternating 3-form taking value `1` on `(a, b, c)` for distinct `a, b, c ∈ Fin 6`, using
0-based indices `0..5` corresponding to 1-based `1..6`).
Define the bivector contraction linear map
`contr ω : ({p : Fin 6 × Fin 6 // p.1 < p.2} → k) →ₗ[k] (Fin 6 → k)`
by `(contr ω c) l = ∑ p, c p * ω p.1.1 p.1.2 l` (canonically the convolution `Λ² V → V∨`),
and let `act g ω` denote the natural action of `g : Matrix.GeneralLinearGroup (Fin 6) k` on
alternating 3-tensors:
`(act g ω) i j l = ∑ a b c, g i a * g j b * g l c * ω a b c`.

We prove:
1. **Alternation and `GL(6, k)`-invariance:** All four orbit representatives are totally
   alternating; `contr ω` is `GL(6, k)`-equivariant in rank, so for every alternating `ω` and
   every `g : GL(6, k)`, `Module.finrank k (LinearMap.range (contr (act g ω))) = Module.finrank k (LinearMap.range (contr ω))`
   and `Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr (act g ω))) = Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr ω))`.
2. **Open orbit of `ℙ(Λ³ V∨)` (`ω₁ = x₁₂₃ + x₄₅₆`):** `contr ω₁` is surjective, `finrank range = 6`,
   and `finrank coker = 0`.
3. **Open orbit of the quartic projective dual `X = G(3, 6)∨` (`ω₂ = x₁₂₄ - x₁₃₅ + x₂₃₆`):**
   `contr ω₂` is surjective, `finrank range = 6`, `finrank coker = 0`, AND `ω₂` vanishes identically
   on every triple drawn from the 3-dimensional subspace `span{e₄, e₅, e₆}` (and in fact on all
   pairs `e_a, e_b ∈ span{e₄, e₅, e₆}` with arbitrary third vector `v ∈ V`, so `ω₂` is tangent
   to `G(3, 6)` at `[e₄ ∧ e₅ ∧ e₆]`).
4. **Next orbit (`ω₃ = x₁₂₃ + x₁₄₅`):** `contr ω₃` is not surjective, `finrank range = 5`,
   and `finrank coker = 1` (with `range (contr ω₃) = {v | v 5 = 0}`).
5. **Grassmannian orbit `G(3, 6)` (`ω₄ = x₁₂₃`):** `finrank range = 3` and `finrank coker = 3`
   (with `range (contr ω₄) = {v | v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0}`).

What is not formalized:
The sheaf-theoretic locally free resolution of `p_* q^* ℛ` on `ℙ¹⁹*` via Borel–Bott–Weil
(which the question asks for) and the classification theorem that `GL(6, ℂ)` has exactly these
four orbits on `ℙ(Λ³(ℂ⁶)∨)`. This formalizes the complete linear-algebraic orbit-rank and
cokernel theorem stated in Sasha's comment [0].

Credit: @yhay81
-/

namespace OMA.S_mo_253323

theorem main :
    ∀ (k : Type) [Field k],
      let IsAlt3 : (Fin 6 → Fin 6 → Fin 6 → k) → Prop := fun ω =>
        (∀ i j l, ω i j l = -ω j i l) ∧
        (∀ i j l, ω i j l = -ω i l j) ∧
        (∀ i l, ω i i l = 0)
      let e3 : Fin 6 → Fin 6 → Fin 6 → (Fin 6 → Fin 6 → Fin 6 → k) := fun a b c i j l =>
        (if i = a ∧ j = b ∧ l = c then 1 else 0) +
        (if i = b ∧ j = c ∧ l = a then 1 else 0) +
        (if i = c ∧ j = a ∧ l = b then 1 else 0) -
        (if i = a ∧ j = c ∧ l = b then 1 else 0) -
        (if i = c ∧ j = b ∧ l = a then 1 else 0) -
        (if i = b ∧ j = a ∧ l = c then 1 else 0)
      let contr : (Fin 6 → Fin 6 → Fin 6 → k) →
          ({p : Fin 6 × Fin 6 // p.1 < p.2} → k) →ₗ[k] (Fin 6 → k) := fun ω =>
        { toFun := fun c l => ∑ p : {p : Fin 6 × Fin 6 // p.1 < p.2}, c p * ω p.1.1 p.1.2 l
          map_add' := fun c d => by
            ext l; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r c => by
            ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
              Finset.mul_sum] }
      let act : Matrix.GeneralLinearGroup (Fin 6) k →
          (Fin 6 → Fin 6 → Fin 6 → k) → (Fin 6 → Fin 6 → Fin 6 → k) := fun g ω i j l =>
        ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, g.1 i a * g.1 j b * g.1 l c * ω a b c
      let ω₁ : Fin 6 → Fin 6 → Fin 6 → k := fun i j l => e3 0 1 2 i j l + e3 3 4 5 i j l
      let ω₂ : Fin 6 → Fin 6 → Fin 6 → k := fun i j l =>
        e3 0 1 3 i j l - e3 0 2 4 i j l + e3 1 2 5 i j l
      let ω₃ : Fin 6 → Fin 6 → Fin 6 → k := fun i j l => e3 0 1 2 i j l + e3 0 3 4 i j l
      let ω₄ : Fin 6 → Fin 6 → Fin 6 → k := e3 0 1 2
      -- 1. Alternation and GL(6, k)-invariance of rank & cokernel dimension
      (IsAlt3 ω₁ ∧ IsAlt3 ω₂ ∧ IsAlt3 ω₃ ∧ IsAlt3 ω₄) ∧
      (∀ (g : Matrix.GeneralLinearGroup (Fin 6) k) (ω : Fin 6 → Fin 6 → Fin 6 → k),
        IsAlt3 ω →
          Module.finrank k (LinearMap.range (contr (act g ω))) =
            Module.finrank k (LinearMap.range (contr ω)) ∧
          Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr (act g ω))) =
            Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr ω))) ∧
      -- 2. Open orbit of P(Λ³ V∨): ω₁ = x₁₂₃ + x₄₅₆
      (Function.Surjective (contr ω₁) ∧
        Module.finrank k (LinearMap.range (contr ω₁)) = 6 ∧
        Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr ω₁)) = 0) ∧
      -- 3. Open orbit of X = G(3,6)∨: ω₂ = x₁₂₄ - x₁₃₅ + x₂₃₆
      (Function.Surjective (contr ω₂) ∧
        Module.finrank k (LinearMap.range (contr ω₂)) = 6 ∧
        Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr ω₂)) = 0 ∧
        (∀ a b c : Fin 6, 3 ≤ a.1 → 3 ≤ b.1 → ω₂ a b c = 0)) ∧
      -- 4. Next orbit: ω₃ = x₁₂₃ + x₁₄₅
      (LinearMap.range (contr ω₃) =
          { carrier := {v : Fin 6 → k | v 5 = 0}
            zero_mem' := rfl
            add_mem' := fun ha hb => by simp at ha hb ⊢; rw [ha, hb, add_zero]
            smul_mem' := fun r _ ha => by simp; exact Or.inr ha } ∧
        Module.finrank k (LinearMap.range (contr ω₃)) = 5 ∧
        Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr ω₃)) = 1) ∧
      -- 5. Grassmannian orbit G(3,6): ω₄ = x₁₂₃
      (LinearMap.range (contr ω₄) =
          { carrier := {v : Fin 6 → k | v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0}
            zero_mem' := by simp
            add_mem' := fun ha hb => by
              simp at ha hb ⊢
              exact ⟨by rw [ha.1, hb.1, add_zero], by rw [ha.2.1, hb.2.1, add_zero],
                by rw [ha.2.2, hb.2.2, add_zero]⟩
            smul_mem' := fun r _ ha => by
              simp at ha ⊢
              exact ⟨Or.inr ha.1, Or.inr ha.2.1, Or.inr ha.2.2⟩ } ∧
        Module.finrank k (LinearMap.range (contr ω₄)) = 3 ∧
        Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr ω₄)) = 3) := by
  sorry

end OMA.S_mo_253323
