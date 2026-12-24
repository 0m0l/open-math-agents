import OMAStatements.S_mo_458796
import Mathlib

/-!
Source: https://mathoverflow.net/questions/458796
Credit: @Kay0k1

Orbit obstruction for elliptic curves under a degree-preserving automorphism: finite degree stratum forces every curve to be periodic, and a common finite period suffices for finiteness with finitely many orbit representatives. Abstract curve sets only; no threefold existence claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_458796.main := by
  intro C f degree hd e
  constructor
  · intro hf x hx
    letI := hf.fintype
    let g : ℕ → {y | degree y = e} := fun n => ⟨f^[n] x, by
      change degree (f^[n] x) = e
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply', hd, ih]⟩
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite g
    have aux : ∀ a b, a < b → g a = g b → ∃ n : ℕ, 0 < n ∧ f^[n] x = x := by
      intro a b hab h
      refine ⟨b-a, by omega, f.injective.iterate a ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab.le]
      exact congrArg Subtype.val h.symm
    rcases lt_or_gt_of_ne hij with h | h
    · exact aux i j h he
    · exact aux j i h he.symm
  · intro s N hn hp hr
    refine (((s.finite_toSet.prod (Set.finite_lt_nat N)).image
      (fun z : C × ℕ => f^[z.2] z.1))).subset ?_
    intro x hx
    obtain ⟨y,hy,k,rfl⟩ := hr x hx
    have h : Function.IsPeriodicPt f N y := hp y hy
    exact ⟨(y,k%N), ⟨hy, Nat.mod_lt k hn⟩, h.iterate_mod_apply k⟩
