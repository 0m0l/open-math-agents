import OMAStatements.S_mo_315973
import Mathlib

open scoped BigOperators

private lemma avoid_fin (p : ℕ) [Fact p.Prime] (g : Fin (p - 1) → ZMod p) :
    ∃ x : ZMod p, ∀ k, x ≠ g k := by
  classical
  by_contra! h
  have hs : Function.Surjective g := fun x => by obtain ⟨k,hk⟩ := h x; exact ⟨k,hk.symm⟩
  have hh := Fintype.card_le_of_surjective g hs
  simp only [ZMod.card, Fintype.card_fin] at hh
  have := (Fact.out : p.Prime).pos
  omega

theorem OMA.solution : type_of% @OMA.S_mo_315973.main := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro n hn f
    classical
    choose z hz using fun i : Fin n => avoid_fin p (fun k => f (finProdFinEquiv (k,i)))
    refine ⟨z, ?_⟩
    intro j
    obtain ⟨⟨k,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    simpa [OMA.S_mo_315973.basisFamily, Pi.single_apply, ite_mul] using hz i k
  constructor
  · refine ⟨fun _ _ => 1, ?_⟩
    intro f
    obtain ⟨x, hx⟩ := avoid_fin p f
    exact ⟨fun _ => x, by simpa using hx⟩
  · intro N hN v hs
    obtain ⟨z,hz⟩ := hs (fun j => v j 0 * (j.val : ZMod p))
    let j : Fin N := ⟨(z 0).val, lt_of_lt_of_le (ZMod.val_lt _) hN⟩
    apply hz j
    simp [j]
