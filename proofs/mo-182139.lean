import OMAStatements.S_mo_182139
import Mathlib
open OMA.S_mo_182139
open scoped ContDiff
private def rot (p u : V) : V := ![p 1*u 2-p 2*u 1,p 2*u 0-p 0*u 2,p 0*u 1-p 1*u 0]
private lemma orth (p u : V) : dotProduct p (rot p u) = 0 ∧ dotProduct u (rot p u) = 0 := by
  constructor <;> simp [dotProduct, Fin.sum_univ_three, rot] <;> ring
private lemma sizeR (p u : V) : dotProduct (rot p u) (rot p u) = dotProduct p p * dotProduct u u - dotProduct p u ^ 2 := by
  simp [dotProduct, Fin.sum_univ_three, rot]; ring
private lemma smoothR : ContDiff ℝ ∞ (fun q : V × V => rot q.1 q.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [rot] <;> fun_prop
theorem OMA.solution : type_of% @OMA.S_mo_182139.main := by
  intro X hX ht
  let A := fun q : V × V => dotProduct (X q.1) q.2
  let B := fun q : V × V => rot q.1 q.2 - A q • q.1
  refine ⟨fun q => (X q.1, B q), ?_, ?_⟩
  · have hA : ContDiff ℝ ∞ A := by unfold A dotProduct; fun_prop
    exact (hX.comp contDiff_fst).prodMk (smoothR.sub (hA.smul contDiff_fst))
  · intro p u h
    obtain ⟨hp, hu, hpu⟩ := h
    change dotProduct p p = 1 at hp
    change dotProduct u u = 1 at hu
    obtain ⟨hr, hs⟩ := orth p u
    refine ⟨rfl, ?_, ht p hp, ?_, ?_⟩
    · intro hz
      have hx : X p = 0 := congrArg Prod.fst hz
      have hb : B (p,u) = 0 := congrArg Prod.snd hz
      have hrot : rot p u = 0 := by simpa [B,A,hx] using hb
      have := sizeR p u
      simp [hrot,hp,hu,hpu] at this
    · simp [B, dotProduct_sub, dotProduct_smul, hs, dotProduct_comm u p, hpu]
    · simp [B,A,dotProduct_sub, dotProduct_smul,hr,hp]
