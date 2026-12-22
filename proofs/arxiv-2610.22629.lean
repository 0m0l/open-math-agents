import OMAStatements.S_arxiv_2610_22629
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

namespace D8TP
open OMA.S_arxiv_2610_22629

lemma two_cancel {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (h2 : (2 : K) ≠ 0) {a b : A} (h : 2*a=2*b) : a=b := by
  have hs : (2 : K) • a=(2 : K) • b := by simpa only [two_smul,two_mul] using h
  have ht := congrArg (fun v : A => (2 : K)⁻¹ • v) hs
  simpa only [smul_smul,inv_mul_cancel₀ h2,one_smul] using ht

lemma solution (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    (h2 : (2 : K) ≠ 0) (br : A →ₗ[K] A →ₗ[K] A) :
    IsTransposedPoisson br ↔ ∃! D : Derivation K A A,
      ∀ x y : A, br x y=x*D y-y*D x := by
  constructor
  · rintro ⟨halt,hjac,htp⟩
    have skew (x y : A) : br x y+br y x=0 := by
      have h := halt (x+y)
      simpa only [map_add,LinearMap.add_apply,halt,zero_add,add_zero,add_comm] using h
    have leib (x y : A) : br 1 (x*y)=x*br 1 y+y*br 1 x := by
      apply two_cancel h2
      have hxy : 2*(x*br 1 y)=br x y+br 1 (x*y) := by
        simpa only [mul_one] using htp 1 y x
      have hyx : 2*(y*br 1 x)=br y x+br 1 (x*y) := by
        simpa only [mul_one,mul_comm y x] using htp 1 x y
      have hs := skew x y
      linear_combination -hxy -hyx -hs
    let D : Derivation K A A :=
      { toLinearMap := br 1
        map_one_eq_zero' := halt 1
        leibniz' := by intro x y; exact leib x y }
    refine ⟨D,?_,?_⟩
    · intro x y
      change br x y=x*br 1 y-y*br 1 x
      have hxy : 2*(x*br 1 y)=br x y+br 1 (x*y) := by
        simpa only [mul_one] using htp 1 y x
      rw [leib x y] at hxy
      linear_combination -hxy
    · intro E hE
      apply Derivation.ext
      intro x
      change E x=br 1 x
      have h := hE 1 x
      simpa only [one_mul,E.map_one_eq_zero,mul_zero,sub_zero] using h.symm
  · rintro ⟨D,hD,huniq⟩
    refine ⟨?_,?_,?_⟩
    · intro x
      rw [hD]
      ring
    · intro x y z
      simp only [hD,map_sub,Derivation.leibniz,smul_eq_mul]
      ring
    · intro x y z
      simp only [hD,Derivation.leibniz,smul_eq_mul]
      ring
end D8TP

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22629.main := D8TP.solution
