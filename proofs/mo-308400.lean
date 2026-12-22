import OMAStatements.S_mo_308400
import Mathlib

-- Problem: mo-308400
-- Upstream: https://mathoverflow.net/questions/308400
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_308400

namespace OMA.Aux_mo_308400

def singleFace {a : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc a))
    (v : ↥K.vertices) : ↥K.faces :=
  ⟨{v.val}, K.mem_vertices.mp v.property⟩

lemma singleInj {a : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc a)) :
    Function.Injective (singleFace K) := by
  intro u v huv
  apply Subtype.ext
  exact Finset.singleton_injective (congrArg Subtype.val huv)

end OMA.Aux_mo_308400

open OMA.Aux_mo_308400

theorem OMA.solution : type_of% @OMA.S_mo_308400.main := by
  classical
  intro a b n m K L hK hL eK eL h
  let : Finite ↥K.faces := hK
  let : Finite ↥L.faces := hL
  let : Finite ↥K.vertices := Finite.of_injective _ (singleInj K)
  let : Finite ↥L.vertices := Finite.of_injective _ (singleInj L)
  have reps : ∀ c : SphereMapClasses n m, ∃ (p : ↥K.vertices → ↥L.vertices)
      (g : C(Sphere n, Sphere m)), Realizes eK eL p g ∧ classOf g = c := by
    intro c
    obtain ⟨f, rfl⟩ := Quotient.exists_rep (s := sphereMapSetoid n m) c
    obtain ⟨p, g, _, hg, hfg⟩ := h f
    exact ⟨p, g, hg, (Quotient.sound (s := sphereMapSetoid n m) hfg).symm⟩
  choose p g hg hc using reps
  have inj : Function.Injective p := by
    intro c d he
    have eq : g c = g d := by
      apply ContinuousMap.ext
      intro y
      obtain ⟨x, rfl⟩ := eK.surjective y
      apply eL.symm.injective
      apply Subtype.ext
      obtain ⟨s, hs, hx⟩ := K.mem_space_iff.mp x.property
      obtain ⟨ι, inst, w, z, hw, hw', hz, hsum⟩ :=
        mem_convexHull_iff_exists_fintype.mp hx
      rw [hg c s hs ι w z hz x hw hw' hsum, hg d s hs ι w z hz x hw hw' hsum, he]
    exact (hc c).symm.trans ((congrArg classOf eq).trans (hc d))
  have bound := Nat.card_le_card_of_injective p inj
  rw [Nat.card_fun] at bound
  have hl := Nat.clog_le_of_le_pow bound
  exact ⟨Finite.of_injective p inj, bound, hl,
    hl.trans (Nat.card_le_card_of_injective _ (singleInj K))⟩
