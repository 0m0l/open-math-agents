import FormalConjectures.Millennium.PvsNP

/-!
# Derandomization by separation of NP pairs

A BPP language and its complement form a complementary NP pair whenever BPP is
contained in NP. Any deterministic separator of this pair decides the language.
Conversely, equality of P and BPP gives both certificate existence and the
replacement of BPP separators by P separators. The projection fact used for the
easy inclusions is proved by the machine of @ashnewmanjones in AItoBit/p-subset-np
and in the repository proof of ComplexityTheory.P_subset_BPP.
-/

-- Credit: @GodParticle72774
-- uses note #561732

namespace OMA.R_ComplexityTheory_P_eq_BPP_R2

/-- Every bounded-error language has polynomially checkable certificates. -/
def H1 : Prop :=
  ComplexityTheory.BPP ⊆ ComplexityTheory.NP

/-- Two NP languages with a total BPP separator have a deterministic polynomial-time separator. -/
def H2 : Prop :=
  ∀ A B : ComplexityTheory.DecisionProblem,
    A ∈ ComplexityTheory.NP → B ∈ ComplexityTheory.NP →
    (∃ S ∈ ComplexityTheory.BPP,
      (∀ x, A x = true → S x = true) ∧ ∀ x, B x = true → S x = false) →
    ∃ D ∈ ComplexityTheory.P,
      (∀ x, A x = true → D x = true) ∧ ∀ x, B x = true → D x = false

/-- A deterministic machine can ignore the second component of its input. -/
def H3 : Prop :=
  ∀ L : ComplexityTheory.DecisionProblem, ComplexityTheory.IsPolyTime L →
    ComplexityTheory.IsPolyTime (fun z : List Bool × List Bool => L z.1)

open ComplexityTheory

private theorem neg_poly {R : (List Bool × List Bool) → Bool} (hR : IsPolyTime R) :
    IsPolyTime (fun z => !(R z)) := by
  obtain ⟨M⟩ := hR
  refine ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
    outputsFun := fun z => ?_ }⟩
  convert M.outputsFun z using 1
  simp [Equiv.boolNot, BitstringEncoding.toEncoding]

private theorem neg_bpp {L : DecisionProblem} (hL : L ∈ BPP) :
    (fun x => !(L x)) ∈ BPP := by
  obtain ⟨p, R, hR, hacc⟩ := hL
  refine ⟨p, fun z => !(R z), neg_poly hR, fun x => ?_⟩
  simpa only [Bool.not_inj_iff] using hacc x

private theorem deterministic_inclusion (h3 : H3) : P ⊆ BPP := by
  intro L hL
  refine ⟨0, fun z => L z.1, h3 L hL, fun x => ?_⟩
  simp
  norm_num

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_eq_BPP := by
  intro h1 h2 h3
  refine Set.Subset.antisymm (deterministic_inclusion h3) ?_
  intro L hL
  let N : DecisionProblem := fun x => !(L x)
  have hN : N ∈ NP := h1 (neg_bpp hL)
  obtain ⟨D, hD, yes, no⟩ := h2 L N (h1 hL) hN
    ⟨L, hL, fun _ h => h, fun x h => by simpa [N] using h⟩
  have heq : D = L := by
    funext x
    cases hx : L x with
    | false => exact no x (by simp [N, hx])
    | true => exact yes x hx
  exact heq ▸ hD

/-- Both structural conditions are necessary for equality. -/
theorem criterion (h3 : H3) : P = BPP ↔ H1 ∧ H2 := by
  refine ⟨fun heq => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => main h1 h2 h3⟩
  · intro L hL
    have hP : L ∈ P := heq.symm ▸ hL
    refine ⟨0, fun z => L z.1, h3 L hP, fun x => ⟨?_, ?_⟩⟩
    · intro hx
      exact ⟨[], by simp, hx⟩
    · rintro ⟨w, _, hw⟩
      exact hw
  · intro A B _ _ h
    simpa only [heq] using h

end OMA.R_ComplexityTheory_P_eq_BPP_R2
