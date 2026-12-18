import OMAReductions.R_OeisA160324_conjecture2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- For dimension 3 this separates two residue classes by an integral similarity of
the norm r²+3s². The signed representation hypothesis in H1 must include
negative pentagonal or hexagonal coordinates; the conclusion uses naturals.
Sun, On universal sums of polygonal numbers, Theorem 1.7(i), establishes
the signed input. The reduction itself uses strong induction and does not
invoke that external theorem. -/
namespace OMA.R_OeisA160324_conjecture2_R1_H1_R2
open OeisA160324

def H1 : Prop :=
  let natural (m : ℕ) := ∃ w : Fin 3 → ℕ,
    m = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i)
  ∀ n : ℕ, ∀ x y z : ℤ,
    2*(n : ℤ) = 2*x^2 + (3*y^2-y) + 2*(2*z^2-z) →
    natural (8281*n+1380) ∧ natural (28561*n+4760)

def H2 : Prop :=
  ∀ n : ℕ, n%8281 ≠ 1380 → n%28561 ≠ 4760 →
    ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i)

def H3 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m < 7 → ∀ n : ℕ,
    ∃ w : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m+(i:ℕ)+1) (w i)

lemma twice_poly (c v : ℕ) :
    2*(polygonalNumber (c+2) v : ℕ) = c*(v*(v-1))+2*v := by
  obtain ⟨a,ha⟩ := Nat.two_dvd_mul_sub_one v
  simp [polygonalNumber,ha]; ring
lemma twice_cast (c v : ℕ) :
    2*(polygonalNumber (c+2) v : ℤ) = (c:ℤ)*(v:ℤ)*((v:ℤ)-1)+2*v := by
  have e := congr_arg (fun a : ℕ => (a:ℤ)) (twice_poly c v)
  cases v <;> push_cast at * <;> simp at * <;> nlinarith

lemma positive_to_signed {n : ℕ}
    (h : ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i)) :
    ∃ x y z : ℤ, 2*(n : ℤ)=2*x^2+(3*y^2-y)+2*(2*z^2-z) := by
  obtain ⟨w,ew⟩ := h
  rw [Fin.sum_univ_three] at ew
  let X := w 0
  let Y := w 1
  let Z := w 2
  change n=polygonalNumber 4 X+polygonalNumber 5 Y+polygonalNumber 6 Z at ew
  refine ⟨X,Y,Z,?_⟩
  have h4 := twice_cast 2 X
  have h5 := twice_cast 3 Y
  have h6 := twice_cast 4 Z
  norm_num1 at h4 h5 h6
  zify at ew
  nlinarith only [h4,h5,h6,ew]

theorem main : H1 → H2 → H3 → OMA.R_OeisA160324_conjecture2_R1.H1 := by
  intro step rest higher m hm hm' n
  by_cases three : m=3
  · subst m
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have descend (q : ℕ) (sm : q < n) :=
        let ⟨x,y,z,h⟩ := positive_to_signed (ih q sm)
        step q x y z h
      by_cases h91 : n%8281=1380
      · have he := Nat.mod_add_div n 8281
        rw [h91] at he
        have next := (descend (n/8281) (by omega)).1
        exact (show 8281*(n/8281)+1380=n by omega) ▸ next
      by_cases h169 : n%28561=4760
      · have he := Nat.mod_add_div n 28561
        rw [h169] at he
        have next := (descend (n/28561) (by omega)).2
        exact (show 28561*(n/28561)+4760=n by omega) ▸ next
      · exact rest n h91 h169
  · exact higher m (by omega) hm' n

end OMA.R_OeisA160324_conjecture2_R1_H1_R2
