import OMAStatements.S_arxiv_2406_10201
import Mathlib

open OMA.S_arxiv_2406_10201 Matrix
namespace EvenProof
variable {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)
variable (hc : ∀ a b, a*b=b*a+d a*d b)
include hc
lemma central {a : A} (h : d a = 0) (b : A) : a*b=b*a := by simpa [h] using hc a b
include hc
lemma dsq (a : A) : d a ^ 2 = 0 := by
  have hh : a*a + d a*d a = a*a := (hc a a).symm
  apply add_left_cancel (a := a*a)
  simpa [sq] using hh
include hc
lemma addSq {a b : A} (h : d a = 0) : (a+b)^2=a^2+b^2 := by
  have hz : a*b+b*a=0 := by rw [central d hc h b, CharTwo.add_self_eq_zero]
  calc
    (a+b)^2 = a*a + (a*b+b*a) + b*b := by noncomm_ring
    _ = a^2+b^2 := by rw [hz]; simp [sq]
include hc
lemma sumSq {ι : Type*} (s : Finset ι) (v : ι → A) (h : ∀ i, d (v i)=0) : (∑ i ∈ s, v i)^2=∑ i ∈ s, (v i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [addSq d hc (h a), ih]
end EvenProof
open EvenProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main := by
  intro A _ _ d h1 hp hdd hc m n G hG
  let top (g : G) (i j : Fin m) := g.val.val (Sum.inl i) (Sum.inl j)
  have ht (g : G) (i j : Fin m) : d (top g i j)=0 := by
    obtain ⟨F,C,B,D,E,h,H⟩ := (hG g.val).mp g.property
    simpa [top,H] using h i j
  let p (g : G) : Matrix (Fin m) (Fin m) (fixedRing d h1 hp) := fun i j => ⟨(top g i j)^2, by change d (_^2)=0; simp [sq,hp,ht]⟩
  let q : G →* Matrix (Fin m) (Fin m) (fixedRing d h1 hp) := {
    toFun := p
    map_one' := by
      ext i j
      change ((1 : Matrix (Indices m n) (Indices m n) A) (Sum.inl i) (Sum.inl j))^2 = _
      by_cases h : i=j <;> simp [Matrix.one_apply,h]
    map_mul' := by
      intro g k
      ext i j
      obtain ⟨F,C,B,D,E,hF,H⟩ := (hG g.val).mp g.property
      obtain ⟨L,U,V,X,Y,hL,K⟩ := (hG k.val).mp k.property
      change ((g.val.val * k.val.val) (Sum.inl i) (Sum.inl j))^2 = ↑((p g * p k) i j)
      let a := ∑ t, F i t * L t j
      let b := ∑ t, C i t * V t j
      have ha : d a = 0 := by simp [a,hp,hF,hL]
      have hab : (g.val.val * k.val.val) (Sum.inl i) (Sum.inl j) = a + d b := by
        simp [Matrix.mul_apply,H,K,Fintype.sum_sum_type,a,b,hp,Finset.sum_add_distrib,add_comm]
      rw [hab,addSq d hc ha,dsq d hc,add_zero]
      dsimp [a]
      rw [sumSq d hc _ _ (by intro t; simp [hp,hF,hL])]
      change (∑ t, (F i t * L t j)^2) = ((↑(∑ t, p g i t * p k t j) : A))
      rw [AddSubmonoidClass.coe_finsetSum] 
      apply Finset.sum_congr rfl
      intro t ht
      change _ = (top g i t)^2 * (top k t j)^2
      simp only [top,H,K,Matrix.fromBlocks_apply₁₁]
      exact (show Commute (F i t) (L t j) from central d hc (hF i t) _).mul_pow 2 }
  refine ⟨MonoidHom.toHomUnits q, ?_⟩
  intro g i j
  rfl
