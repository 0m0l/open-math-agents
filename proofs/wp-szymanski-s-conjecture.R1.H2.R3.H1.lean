import OMAReductions.R_wp_szymanski_s_conjecture_R1_H2_R3
import Mathlib

/-!
# Completing the two projected matchings

The pair (color, projected source) indexes every demand exactly once,
by injectivity and equality of cardinalities. For each fixed color,
reading off the corresponding projected destination gives an injection
from the smaller cube to itself and therefore a permutation.
-/

theorem OMA.solution : OMA.R_wp_szymanski_s_conjecture_R1_H2_R3.H1 := by
  intro n σ i c drop hs ht
  have hcard : Fintype.card (Fin (n+1) → Bool) = Fintype.card (Bool × (Fin n → Bool)) :=
    Fintype.card_congr (Fin.insertNthEquiv (fun _ => Bool) i).symm
  let e : (Fin (n+1) → Bool) ≃ Bool × (Fin n → Bool) :=
    Equiv.ofBijective (fun v => (c v, drop v))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hs,hcard⟩)
  let f := fun b x => drop (σ (e.symm (b,x)))
  have hc (b x) : c (e.symm (b,x)) = b :=
    congrArg Prod.fst (e.apply_symm_apply (b,x))
  have hi (b) : Function.Injective (f b) := by
    intro x y h
    have hv : e.symm (b,x) = e.symm (b,y) := ht (Prod.ext ((hc b x).trans (hc b y).symm) h)
    exact congrArg Prod.snd (e.symm.injective hv)
  refine ⟨fun b => Equiv.ofBijective (f b) (hi b).bijective_of_finite, ?_⟩
  intro v
  change drop (σ (e.symm (e v))) = drop (σ v)
  rw [e.symm_apply_apply]

