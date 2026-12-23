import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
# Complete fibers imply periodicity

Each fiber of the projection has p elements. If all occupancies are
multiples of p, each fiber meeting the set lies entirely inside it.
The kernel of the projection is nontrivial, contradicting primitivity.
-/

namespace FullFibers
open Finset OMA.S_arxiv_1804_06328
variable {N m : ℕ} [NeZero N] [NeZero m]

private lemma blocks (d : m ∣ N) (n : ℕ) (e : N=m*n) (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y=b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y=i)).card =
      (univ.filter (fun y => f y=b)).card := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d (b-i)
    change f x=b-i at hx
    refine card_bij' (fun y _ => y+x) (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ,ZMod.card,sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)


theorem solve :
  ∀ (N p m : ℕ) [NeZero N], 1 < p → N=m*p →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    (∀ i : ℕ, p ∣ (S.filter (fun x => x.val % m = i)).card) → False := by
  intro N p m _ hp e S hs occ
  have pm : 0 < m := Nat.pos_of_ne_zero (fun h => NeZero.ne N (by rw [e,h,zero_mul]))
  let _ : NeZero m := ⟨pm.ne'⟩
  have d : m ∣ N := ⟨p,e⟩
  let f := ZMod.castHom d (ZMod m)
  let H := f.toAddMonoidHom.ker
  have nb : H ≠ ⊥ := by
    intro trivial
    have mem : (m:ZMod N) ∈ H := by change f _ = 0; simp
    rw [trivial,AddSubgroup.mem_bot] at mem
    have less : m < N := by rw [e];nlinarith
    exact Nat.not_dvd_of_pos_of_lt pm less ((ZMod.natCast_eq_zero_iff m N).mp mem)
  apply hs.2 H nb
  intro x hx h hh
  change f h=0 at hh
  let B := univ.filter (fun y => f y=f x)
  let A := S.filter (fun y => y.val%m=(f x).val)
  have cond (y : ZMod N) : y.val%m=(f x).val ↔ f y=f x := by
    rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
    exact ⟨fun h => ZMod.val_injective _ h,fun h => by rw [h]⟩
  have sub : A ⊆ B := fun y hy => mem_filter.mpr ⟨mem_univ _,(cond y).mp (mem_filter.mp hy).2⟩
  have non : 0 < A.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,(cond x).mpr rfl⟩⟩
  have card : B.card=p := blocks d p e _
  have full : A=B := eq_of_subset_of_card_le sub (by rw [card];exact Nat.le_of_dvd non (occ _))
  have inA : x+h ∈ A := by rw [full]; simp [B,hh]
  exact (mem_filter.mp inA).1

end FullFibers

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := FullFibers.solve
