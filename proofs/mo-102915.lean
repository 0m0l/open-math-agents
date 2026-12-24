import OMAStatements.S_mo_102915
import Mathlib

-- Problem: mo-102915
-- Upstream: https://mathoverflow.net/questions/102915
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_102915
open OMA.S_mo_102915

theorem grp_facts {A : Type} (G : AbGroupData A) (h : IsAbGroup G) :
    (∀ a b, G.neg (G.add a (G.neg b)) = G.add b (G.neg a)) ∧
    (∀ a b c, G.add (G.add a (G.neg b)) (G.add b (G.neg c)) = G.add a (G.neg c)) ∧
    (∀ a b, G.add a (G.neg b) = G.zero → a = b) := by
  obtain ⟨assoc, zadd, addz, comm, addneg⟩ := h
  let : Zero A := ⟨G.zero⟩
  let : Add A := ⟨G.add⟩
  let : Neg A := ⟨G.neg⟩
  let inst : AddCommGroup A :=
    { AddGroup.ofLeftAxioms assoc zadd (fun a => (comm _ _).trans (addneg a)) with
      add_comm := comm }
  refine ⟨fun a b => ?_, fun a b c => ?_, fun a b => ?_⟩
  · change -(a + -b) = b + -a
    abel
  · change (a + -b) + (b + -c) = a + -c
    abel
  · change a + -b = 0 → a = b
    intro h
    exact add_neg_eq_zero.mp h

end OMA.Aux_mo_102915

theorem OMA.solution : type_of% @OMA.S_mo_102915.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro J1 J2 G1 G2 phiPull phiPush d hom h x hx
    rw [← h x, hx]
    exact hom.1
  · intro P1 P2 M G1 G2 GM phiPush hG2 hGM hom
    obtain ⟨f1, f2, f3⟩ := OMA.Aux_mo_102915.grp_facts G2 hG2
    obtain ⟨m1, m2, m3⟩ := OMA.Aux_mo_102915.grp_facts GM hGM
    have key : ∀ chi : P2 → M, OMA.S_mo_102915.InDualKer G2 GM phiPush chi →
          ∀ y1 y2 : P2, OMA.S_mo_102915.CosetRel G2 phiPush y1 y2 → chi y1 = chi y2 := by
      intro chi hchi y1 y2 hrel
      obtain ⟨x, hx⟩ := hrel
      apply m3
      rw [← hchi.1.2.2, ← hchi.1.2.1, hx]
      exact hchi.2 x
    refine ⟨⟨?_, ?_, ?_⟩, key, ?_, ?_, ?_⟩
    · intro y
      refine ⟨G1.zero, ?_⟩
      rw [hG2.2.2.2.2, hom.1]
    · intro y1 y2 hrel
      obtain ⟨x, hx⟩ := hrel
      refine ⟨G1.neg x, ?_⟩
      rw [hom.2.2, ← hx, f1]
    · intro y1 y2 y3 h12 h23
      obtain ⟨x, hx⟩ := h12
      obtain ⟨x', hx'⟩ := h23
      refine ⟨G1.add x x', ?_⟩
      rw [hom.2.1, ← hx, ← hx', f2]
    · intro y1 y2 chi hchi
      exact hchi.1.2.1 y1 y2
    · intro x chi hchi
      exact hchi.2 x
    · intro hsep y1 y2
      exact ⟨hsep y1 y2, fun hrel chi hchi => key chi hchi y1 y2 hrel⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
