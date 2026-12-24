import OMAStatements.S_mo_430042
import Mathlib

open OMA.S_mo_430042
open scoped BigOperators

namespace OMA.P_mo_430042

lemma finSum_eq_sum {r : Nat} (f : Fin r → Int) :
    finSum f = ∑ i, f i := by
  induction r with
  | zero => simp [finSum]
  | succ r ih => rw [finSum, Fin.sum_univ_castSucc, ih]; rfl

lemma matVec_add_parts {r : Nat} (M : Fin r → Fin r → Int)
    (v u w : Fin r → Int) (h : ∀ i, v i = u i + w i) (i : Fin r) :
    matVec M v i = matVec M u i + matVec M w i := by
  simp only [matVec, finSum_eq_sum, h, mul_add, Finset.sum_add_distrib]

lemma effective {r : Nat} (E : ExceptionalIntersection r) (v : Fin r → Int)
    (hv : ∀ i, matVec E.M v i ≤ 0) (i : Fin r) : 0 ≤ v i := by
  let u := fun j => min (v j) 0
  let w := fun j => max (v j) 0
  have hu (j) : u j ≤ 0 := min_le_right .. 
  have hw (j) : 0 ≤ w j := le_max_right ..
  have huv (j) : v j = u j + w j := by
    rcases le_total (v j) 0 with h | h
    · simp [u, w, min_eq_left h, max_eq_right h]
    · simp [u, w, min_eq_right h, max_eq_left h]
  have hnonneg : 0 ≤ bilinForm E.M u v := by
    simp only [bilinForm, finSum_eq_sum]
    exact Finset.sum_nonneg fun j _ => mul_nonneg_of_nonpos_of_nonpos (hu j) (hv j)
  have hcross : bilinForm E.M u w ≤ 0 := by
    simp only [bilinForm, matVec, finSum_eq_sum, Finset.mul_sum]
    apply Finset.sum_nonpos
    intro j _
    apply Finset.sum_nonpos
    intro k _
    by_cases hjk : j = k
    · subst k
      rcases le_total (v j) 0 with h | h
      · simp [w, max_eq_right h]
      · simp [u, min_eq_right h]
    · exact mul_nonpos_of_nonpos_of_nonneg (hu j)
        (mul_nonneg (E.off_diag_nonneg j k hjk) (hw k))
  have hsplit : bilinForm E.M u v = bilinForm E.M u u + bilinForm E.M u w := by
    simp only [bilinForm, finSum_eq_sum, matVec_add_parts E.M v u w huv, mul_add,
      Finset.sum_add_distrib]
  have hz : bilinForm E.M u u = 0 := by
    have := E.neg_semidef u
    omega
  rw [huv i, E.neg_def u hz i, zero_add]
  exact hw i

lemma eq_of_abSub_zero (G : AbGroupData) {a b : G.El}
    (h : abSub G a b = G.zero) : a = b := by
  have h' := congrArg (fun x => G.add x b) h
  change G.add (G.add a (G.neg b)) b = G.add G.zero b at h'
  rwa [G.add_assoc, G.add_left_neg, G.add_comm a G.zero, G.zero_add, G.zero_add] at h'

lemma discrep_comp (B : BirationalSystem) {W Z Y : B.Model}
    (f : B.Mor Z Y) (p : B.Mor W Z) (D : B.Divs Y) (F : B.Val)
    (hF : B.IsDivisorOn F Z) :
    discrepVia B (B.compMor f p) D F = discrepVia B f D F := by
  unfold discrepVia
  rw [B.pb_comp, B.coeff_pb_on_strict p F _ hF]
  rw [eq_of_abSub_zero B.Coeff (B.ramif_zero_on_strict p F hF),
    B.coeff_pb_on_strict p F _ hF]

lemma matW_form (v : Fin 2 → Int) :
    bilinForm matW v v = -(v 0)^2 - (v 0 - v 1)^2 := by
  simp only [bilinForm, matVec, finSum, zero_add]
  change v 0 * (-2 * v 0 + 1 * v 1) + v 1 * (1 * v 0 + -1 * v 1) = _
  ring

lemma matW_exceptional : ∃ E : ExceptionalIntersection 2, E.M = matW := by
  refine ⟨⟨matW, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide
  · intro v
    rw [matW_form]
    linarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1)]
  · intro v hv
    rw [matW_form] at hv
    have ha : (v 0)^2 = 0 := by
      linarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1)]
    have hb : (v 0 - v 1)^2 = 0 := by
      linarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1)]
    have h0 := sq_eq_zero_iff.mp ha
    have h1 : v 1 = 0 := by
      have := sq_eq_zero_iff.mp hb
      omega
    intro i
    fin_cases i
    · exact h0
    · exact h1

end OMA.P_mo_430042

open OMA.P_mo_430042

theorem OMA.solution : type_of% @OMA.S_mo_430042.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, matW_exceptional, ?_, ?_, ?_, ?_⟩
  · intro r E v
    refine ⟨effective E v, fun h => E.neg_def v ?_⟩
    simp [bilinForm, finSum_eq_sum, h]
  · intro B Y W1 W2 q1 q2 D F h1 h2
    obtain ⟨W, p1, p2, h⟩ := B.commonDom q1 q2
    rw [← discrep_comp B q1 p1 D F h1, h, discrep_comp B q2 p2 D F h2]
  · intro B X Y Z f g DY DX F h hF
    obtain ⟨W, p, q, hcomm⟩ := B.commonDom g f
    refine ⟨W, p, q, hcomm, B.lift_divisor p F hF, ?_, discrep_comp B g p DX F hF⟩
    simp only [discrepVia, hcomm, B.pb_comp, h]
  · intro h
    have hf := h (1, 1) (by simp [fanY])
    simpa [fanZ] using hf
  · intro h
    have hf := h (1, 2) (by simp [fanZ])
    simpa [fanY] using hf
  · intro r hr
    simp only [fanY, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [fanW]
  · intro r hr
    simp only [fanZ, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [fanW]
  all_goals decide
