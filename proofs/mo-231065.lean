import OMAStatements.S_mo_231065
import Mathlib

-- Problem: mo-231065
-- Upstream: https://mathoverflow.net/questions/231065
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_231065

namespace OMA.Aux_mo_231065

variable {K I : Type} [Field K] (u v w : I → K)

lemma pair : LinDep2 u v ↔ ∀ i j, plucker2 u v i j = 0 := by
  constructor
  · rintro ⟨a,b,hab,h⟩ i j
    unfold plucker2
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun e => hab (by rw [ha,e])
      apply mul_left_cancel₀ hb
      linear_combination u i * h j - u j * h i
    · apply mul_left_cancel₀ ha
      linear_combination v j * h i - v i * h j
  · intro h
    by_cases hu : ∀ i, u i = 0
    · exact ⟨1,0,by simp,fun i => by simp [hu]⟩
    push Not at hu
    obtain ⟨i,hi⟩ := hu
    refine ⟨-v i,u i,fun e => hi (congrArg Prod.snd e),fun j => ?_⟩
    unfold plucker2 at h
    linear_combination h i j

lemma triple : LinDep3 u v w ↔ ∀ i j k, plucker3 u v w i j k = 0 := by
  constructor
  · rintro ⟨a,b,c,habc,h⟩ i j k
    unfold plucker3
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have hc : c ≠ 0 := fun e => habc (by rw [ha,hb,e])
        apply mul_left_cancel₀ hc
        linear_combination (u j*v k-u k*v j)*h i - (u i*v k-u k*v i)*h j +
          (u i*v j-u j*v i)*h k
      · apply mul_left_cancel₀ hb
        linear_combination (w j*u k-w k*u j)*h i - (w i*u k-w k*u i)*h j +
          (w i*u j-w j*u i)*h k
    · apply mul_left_cancel₀ ha
      linear_combination (v j*w k-v k*w j)*h i - (v i*w k-v k*w i)*h j +
        (v i*w j-v j*w i)*h k
  · intro h
    by_cases huv : LinDep2 u v
    · obtain ⟨a,b,hn,hz⟩ := huv
      exact ⟨a,b,0,by simpa using hn,fun i => by simp [hz]⟩
    rw [pair] at huv
    push Not at huv
    obtain ⟨i,j,hij⟩ := huv
    refine ⟨plucker2 v w i j, -plucker2 u w i j, plucker2 u v i j,
      fun e => hij (congrArg (fun p : K × K × K => p.2.2) e),fun k => ?_⟩
    unfold plucker2
    unfold plucker3 at h
    linear_combination h i j k

end OMA.Aux_mo_231065

open OMA.Aux_mo_231065

theorem OMA.solution : type_of% @OMA.S_mo_231065.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro K I inst u v w
    refine ⟨pair u v,triple u v w,?_⟩
    simp only [pair]
    intro h
    refine ⟨fun e => h ?_,fun e => h ?_,?_⟩
    · intro i j
      unfold plucker2 at *
      linear_combination e i j
    · intro i j
      unfold plucker2 at *
      linear_combination -e i j
    · intros
      unfold plucker3
      ring
  · intros
    unfold plucker3
    ring
  · intros
    constructor <;> unfold plucker3 <;> ring
  · intros
    unfold plucker3
    ring
