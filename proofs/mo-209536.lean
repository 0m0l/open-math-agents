import OMAStatements.S_mo_209536

/-!
A word with a repeated label cannot become bijective by permuting positions.
On the remaining words, position permutations act by right multiplication
and label permutations by left multiplication. Collecting the contribution
from each input permutation gives the claimed cyclic generator.
-/

-- Credit: @fallen-blossom

namespace WordCoordinates

open OMA.S_mo_209536 Equiv
open scoped Classical

variable {m n : ℕ} {D : Type}

private noncomputable def extend (c : Regular D) : Tensor D :=
  fun v => if h : Function.Bijective v then c (Equiv.ofBijective v h) else 0

private theorem read_extend (c : Regular D) : OMA.S_mo_209536.read (extend c) = c := by
  funext g
  change extend c g = c g
  rw [extend, dif_pos g.bijective]
  exact congrArg c (Equiv.ext fun _ => rfl)

private theorem unique_word {w z : Tensor D} (hw : Multilinear w) (hz : Multilinear z)
    (eq : OMA.S_mo_209536.read w = OMA.S_mo_209536.read z) : w = z := by
  funext v
  by_cases hv : Function.Bijective v
  · exact congrFun eq (Equiv.ofBijective v hv)
  · exact (hw v hv).trans (hz v hv).symm

private theorem stable (g : Perm D) {w : Tensor D} (hw : Multilinear w) :
    Multilinear (relabel g w) := by
  intro v hv
  apply hw
  intro h
  apply hv
  have eq : g ∘ (g.symm ∘ v) = v := by
    funext x
    exact g.apply_symm_apply (v x)
  rw [← eq]
  exact g.bijective.comp h

variable (L : Layout m) (M : Layout n)

private theorem multi (c : Regular (Slots m n)) :
    Multilinear (actOnSlots L M (extend c)) := by
  intro v hv
  unfold actOnSlots
  apply Finset.sum_eq_zero
  intro a _
  have h : ¬ Function.Bijective (v ∘ (place a).symm) := by
    intro hb
    apply hv
    have eq : (v ∘ (place a).symm) ∘ place a = v := by
      funext x
      exact congrArg v ((place a).symm_apply_apply x)
    rw [← eq]
    exact hb.comp (place a).bijective
  rw [extend, dif_neg h, mul_zero]

private theorem convolution (z : Tensor (Slots m n)) (h : Perm (Slots m n)) :
    OMA.S_mo_209536.read (actOnSlots L M z) h =
      ∑ g : Perm (Slots m n), z g * left g (generator L M) h := by
  unfold OMA.S_mo_209536.read actOnSlots left generator
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro a _
  have test (g : Perm (Slots m n)) :
      place a = g⁻¹ * h ↔ g = h * (place a)⁻¹ := by
    rw [eq_inv_mul_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  simp_rw [test, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ _ _, if_pos (Finset.mem_univ _), mul_comm]
  rfl

private theorem cyclic_iff (y : Regular (Slots m n)) :
    Cyclic (generator L M) y ↔
      ∃! w, Plethysm L M w ∧ OMA.S_mo_209536.read w = y := by
  constructor
  · rintro ⟨c, hc⟩
    have eq : OMA.S_mo_209536.read (actOnSlots L M (extend c)) = y := by
      funext h
      rw [convolution, hc]
      apply Finset.sum_congr rfl
      intro g _
      exact congrArg (fun a => a * left g (generator L M) h) (congrFun (read_extend c) g)
    refine ⟨actOnSlots L M (extend c), ⟨⟨multi L M c, extend c, rfl⟩, eq⟩, ?_⟩
    rintro w ⟨⟨hw, _⟩, hy⟩
    exact unique_word hw (multi L M c) (hy.trans eq.symm)
  · rintro ⟨w, ⟨⟨_, z, rfl⟩, rfl⟩, _⟩
    exact ⟨OMA.S_mo_209536.read z, convolution L M z⟩

end WordCoordinates

open OMA.S_mo_209536 WordCoordinates

theorem OMA.solution : type_of% @OMA.S_mo_209536.main := by
  intro m n L M
  refine ⟨fun _ _ _ => rfl, ?_, cyclic_iff L M⟩
  intro g w
  refine ⟨rfl, ?_⟩
  rintro ⟨hw, z, rfl⟩
  exact ⟨stable g hw, relabel g z, rfl⟩
