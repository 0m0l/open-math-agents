import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1
-- Credit: @bjquinn

/-!
# Recovering an erased suffix by consistent prefix decisions

The target is the padded linear-witness lower bound at R2.H3.R4.H1.
Team note 2423696 proposed injective inversion. Here
many preimages can coexist. Answers about individual positions need
not fit together, so each decision is conditioned on the prefix built
so far. The inverter has to work only on actual outputs of one fixed map.

H1 packages a question and a preimage prefix. A self-delimiting copy
of x followed by the prefix fits when t doubles, which squares the pad.
H2 is a polynomial-time iteration with one new bit per round.
H3 is the open lower bound. Only erasing maps are needed. For intuition,
frame a question x as a one-bit marker followed by a self-delimiting x.
This uses 2*(|x|+1) bits. Append a second marker and an |x|-bit witness.
A valid record loses its last third, all other records become all zeros.
The missing marker ensures that a second application always gives zeros.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3

open ComplexityTheory

/-- Package the question and a prefix for a linear-witness test.
The suffix need only fill the remaining positions of the preimage. -/
def H1 : Prop :=
  ∀ F : List Bool → List Bool, IsPolyTime F →
    ∃ (R : List Bool × List Bool → Bool)
      (pack : (((List Bool × List Bool) × List Bool) × List Bool) →
        ((List Bool × List Bool) × List Bool)),
      IsPolyTime R ∧ IsPolyTime pack ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x y : List Bool, 3*x.length ≤ t^4 → y.length ≤ x.length →
        ∃ z : List Bool, 3*z.length ≤ (2*t)^4 ∧
          pack (((List.replicate t false, List.replicate (2^t) false), x), y) =
            ((List.replicate (2*t) false, List.replicate (2^(2*t)) false), z) ∧
          ((∃ w : List Bool, w.length ≤ z.length ∧ R (z,w) = true) ↔
            ∃ u : List Bool, (y ++ u).length = x.length ∧ F (y ++ u) = x)

/-- Making one adaptive query per input bit takes polynomial time.
This includes malformed inputs and requires no semantic promises. -/
def H2 : Prop :=
  ∀ (pack : (((List Bool × List Bool) × List Bool) × List Bool) →
      ((List Bool × List Bool) × List Bool))
    (test : ((List Bool × List Bool) × List Bool) → Bool),
    IsPolyTime pack → IsPolyTime test →
    IsPolyTime (fun q : (List Bool × List Bool) × List Bool =>
      (fun y : List Bool => y ++ [!test (pack (q,y ++ [false]))])^[q.2.length] [])

/-- Worst-case inversion on the image of a fixed, length-preserving
erasing map. The input includes the full exponential pad. -/
def H3 : Prop :=
  ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ((∀ v, (F v).length = v.length) ∧
      (∀ v, F (F v) = List.replicate v.length false) ∧
      ∀ v, F v = List.replicate v.length false ∨
        ∃ b : ℕ, 0 < b ∧ v.length = 3*b ∧ F v = v.take (2*b) ++ List.replicate b false) ∧
    ¬ ∃ g : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime g ∧
      ∀ t : ℕ, ∀ x : List Bool, (16 ≤ t ∧ 3*x.length ≤ t^4) →
        (∃ v, F v = x) → F (g ((List.replicate t false, List.replicate (2^t) false), x)) = x

/-- If the current prefix can be completed, trying zero either finds
such a branch or certifies that the next bit must be one. -/
lemma recover (F : List Bool → List Bool) (x : List Bool) (ask : List Bool → Bool)
    (correct : ∀ y : List Bool, y.length ≤ x.length →
      (ask y = true ↔ ∃ u : List Bool, (y ++ u).length = x.length ∧ F (y ++ u) = x))
    (start : ∃ v, v.length = x.length ∧ F v = x) :
    F ((fun y : List Bool => y ++ [!ask (y ++ [false])])^[x.length] []) = x := by
  let step := fun y : List Bool => y ++ [!ask (y ++ [false])]
  let alive := fun y : List Bool =>
    ∃ u : List Bool, (y ++ u).length = x.length ∧ F (y ++ u) = x
  have advance (y : List Bool) (short : y.length < x.length) (h : alive y) :
      alive (step y) := by
    have ans := correct (y ++ [false]) (by simp; omega)
    unfold step
    cases bit : ask (y ++ [false]) with
    | true => exact ans.mp bit
    | false =>
      obtain ⟨w,len,ok⟩ := h
      cases w with
      | nil => rw [List.append_nil] at len; omega
      | cons b w =>
        have cont : alive (y ++ [b]) := by
          refine ⟨w,?_,?_⟩
          · simpa only [List.append_assoc,List.cons_append,List.nil_append] using len
          · simpa only [List.append_assoc,List.cons_append,List.nil_append] using ok
        cases b with
        | false => exact absurd (ans.mpr cont) (by rw [bit]; decide)
        | true => exact cont
  have inv (i : ℕ) (hi : i ≤ x.length) :
      (step^[i] []).length = i ∧ alive (step^[i] []) := by
    induction i with
    | zero => exact ⟨rfl,start⟩
    | succ i ih =>
      obtain ⟨len,ok⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      exact ⟨by simp [step,len],advance _ (by omega) ok⟩
  obtain ⟨len,w,size,hit⟩ := inv x.length le_rfl
  rw [List.length_append] at size
  have empty : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [empty,List.append_nil] at hit
  exact hit

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4.H1 := by
  rintro package loop ⟨F,tF,⟨length,_,_⟩,bad⟩
  obtain ⟨R,pack,tR,tp,spec⟩ := package F tF
  refine ⟨R,tR,?_⟩
  rintro ⟨test,tt,decides⟩
  apply bad
  refine ⟨_,loop pack test tp tt,?_⟩
  rintro t x ⟨ht,hx⟩ ⟨v,hv⟩
  let q := ((List.replicate t false, List.replicate (2^t) false), x)
  apply recover F x (fun y => test (pack (q,y)))
  · intro y hy
    obtain ⟨z,hz,eq,can⟩ := spec t ht x y hx hy
    unfold q
    rw [eq,decides (2*t) (by omega) z hz]
    exact can
  · exact ⟨v,(length v).symm.trans (congrArg List.length hv),hv⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3
