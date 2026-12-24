import OMAStatements.S_mo_487465
import Mathlib
open Polynomial OMA.S_mo_487465
private lemma canc {R : Type} [CommRing R] (y : R) (d : ℕ) (hd : Odd d) :
    ∑ i ∈ Finset.range (d+1), ((d.choose i : R) * (d.choose i : R) * y^(d-i) * (-y)^i) = 0 := by
  let f := fun i : ℕ => (d.choose i : R) * (d.choose i : R) * y^(d-i) * (-y)^i
  change ∑ i ∈ Finset.range (d+1), f i = 0
  apply Finset.sum_involution (fun i _ => d-i)
  · intro i hi
    have h : i ≤ d := by simpa using hi
    dsimp [f]
    rw [Nat.choose_symm h, Nat.sub_sub_self h]
    rcases Nat.even_or_odd i with he|ho
    · have hj : Odd (d-i) := by obtain ⟨k,hk⟩ := hd; obtain ⟨l,hl⟩ := he; exact ⟨k-l, by omega⟩
      rw [he.neg_pow, hj.neg_pow]; ring
    · have hj : Even (d-i) := by obtain ⟨k,hk⟩ := hd; obtain ⟨l,hl⟩ := ho; exact ⟨k-l, by omega⟩
      rw [ho.neg_pow, hj.neg_pow]; ring
  · intro i hi _; have h : i ≤ d := by simpa using hi
    obtain ⟨k,hk⟩ := hd; omega
  · intro i hi; simp
  · intro i hi; have h : i ≤ d := by simpa using hi
    exact Nat.sub_sub_self h

theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ a b d hd
  constructor <;> rw [← sub_neg_eq_add, ← C_neg, dvd_iff_isRoot] <;>
    simp [IsRoot, P, eval_finset_sum, canc _ d hd]
