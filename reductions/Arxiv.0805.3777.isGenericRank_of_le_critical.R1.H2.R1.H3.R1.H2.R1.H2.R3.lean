import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1

/- Friedland, Conjecture 5.1. In the two rows below, the tangent
witness for the entire tensor gives full rank on the final slice.
The registered equivalence then rules out a nonzero compatible
family of normal forms. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R3

open MvPolynomial

/-- Tangent coverage at gap a−3 on two sets of widths. -/
def H1 : Prop :=
  ∀ a b : ℕ, ((a=52 ∧ 594≤b) ∨ (a=53 ∧ ((486≤b ∧ b%2=0) ∨ 843≤b))) →
    let c := b+(a-3)
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- The remaining instances of the normal compatibility problem. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 3≤a → a≤b → b<c → c+1<(a-1)*(b-1) →
    (c+1=b+(a-3) → ¬ ((a=52 ∧ 594≤b) ∨ (a=53 ∧ ((486≤b ∧ b%2=0) ∨ 843≤b)))) →
    let w := (a-1)*(b-1)
    let r := a*b*(c+1) ⌈/⌉ (a+b+(c+1)-2)
    r+1<w →
      let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1)))
      let R := MvPolynomial V ℂ
      let K := FractionRing R
      let q (s : V) := algebraMap R K (X s)
      let x (t : Fin r) (i : Fin a) := q (t,.inl i)
      let y (t : Fin r) (j : Fin b) := q (t,.inr (.inl j))
      let z (t : Fin r) (k : Fin (c+1)) := q (t,.inr (.inr k))
      ∀ F : Fin r → Fin a × Fin b → K,
        (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j, y t j*F t (i,j)=0) →
        (∀ t j, ∑ i, x t i*F t (i,j)=0) →
        (∀ v : Fin r → K, (∀ k, ∑ t, v t*z t k=0) → ∑ t, v t • F t=0) → F=0

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro rows other a b c ha ab bc strict
  by_cases hit : c+1=b+(a-3) ∧ ((a=52 ∧ 594≤b) ∨ (a=53 ∧ ((486≤b ∧ b%2=0) ∨ 843≤b)))
  · intro w r _
    apply (CriticalLastSlice.registered_iff ha (ha.trans ab) strict.le).mp
    intro n V R P G old
    have spans := rows a b hit.2
    dsimp only at spans
    rw [←hit.1] at spans
    have hs : Function.Surjective G.mulVec :=
      (CriticalTensor.Unrestricted.generic_surjective_iff P).mpr
        ((CriticalJacobian.restricted_tangent_iff id P (fun _ _ _ _ _ => rfl)).mp spans)
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      ((UnrestrictedSlice.surjective_iff_increment G).mp hs).2
  exact other a b c ha ab bc strict (fun eq row => hit ⟨eq,row⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R3
