import OMAReductions.R_oeis_a288760_R1

-- Following the split of the final counts by diptobiswas in the parent reduction.
-- Check the large outputs on one triangle of the input square, with machine-word keys.
namespace OMA.R_oeis_a288760_R1_H3_R1
open OMA.S_oeis_a288760

/-- One word retains the entire reduced fraction, including the boundary denominators. -/
def H1 : Prop := Set.InjOn
    (fun q : ℚ => UInt64.ofNat (q.num.natAbs * 2147483648 + (q.den - 1))) ↑(S 6)

/-- The triangle suffices, provided both orders of the quotient are emitted. -/
def H2 : Prop := ∀ t : Finset ℚ, t ⊆ S 5 →
    (((t ×ˢ t).biUnion (fun p => {p.1+p.2,p.1-p.2,p.1*p.2,p.1/p.2})).filter fun q => 0 ≤ q) =
      ((t ×ˢ t).filter fun p => p.1 ≤ p.2).biUnion
       (fun p => {p.1+p.2,p.2-p.1,p.1*p.2,p.1/p.2,p.2/p.1})

/-- Lower certificate for the input set, complementary to the existing upper bound. -/
def H3 : Prop := ∃ t : Finset ℚ, t ⊆ S 5 ∧ t.card = 37761

/-- The outstanding numerical certificate, using one word per distinct large output. -/
def H4 : Prop :=
  ∀ t : Finset ℚ, t ⊆ S 5 → t.card = 37761 →
    (((((t ×ˢ t).filter fun p => p.1 ≤ p.2).biUnion
       (fun p => {p.1+p.2,p.2-p.1,p.1*p.2,p.1/p.2,p.2/p.1})).filter
       (fun q => ¬ (q.num.natAbs ≤ 32768 ∧ q.den ≤ 32768))).image
       (fun q => UInt64.ofNat (q.num.natAbs * 2147483648 + (q.den - 1)))).card = 342766670

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a288760_R1.H3 := by
  intro hi hp ht hn
  obtain ⟨t, hs, hc⟩ := ht
  refine ⟨t, hs, hc, ?_⟩
  have he := hn t hs hc
  rw [← hp t hs, Finset.filter_filter] at he
  rw [Finset.card_image_of_injOn] at he
  · exact he
  · apply Set.InjOn.mono _ hi
    intro q hq
    obtain ⟨h, hpos, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨p,hp',h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp'
    change q ∈ S (5+1)
    rw [S]
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨p,Finset.mem_product.mpr ⟨hs hx,hs hy⟩,h⟩,hpos⟩
end OMA.R_oeis_a288760_R1_H3_R1
