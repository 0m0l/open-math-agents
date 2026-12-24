import OMAStatements.S_mo_500918
import Mathlib
open Polynomial OMA.S_mo_500918
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_500918.main := by
  intro K _ _ _ d hz A B C D _ _ _ _ hdeg hsep
  have hcard := (IsAlgClosed.splits D).natDegree_eq_card_roots.symm.trans hdeg
  obtain ⟨r,s,p,q,heq⟩ := Multiset.card_eq_four.mp hcard
  have hn := Polynomial.nodup_roots hsep
  rw [heq] at hn
  simp at hn
  have hdist : r ≠ s ∧ r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q ∧ p ≠ q := by tauto
  obtain ⟨hrs,hrp,hrq,hsp,hsq,hpq⟩ := hdist
  let k := D.leadingCoeff
  have hk : k ≠ 0 := by intro h; have h0 : D = 0 := Polynomial.leadingCoeff_eq_zero.mp h; simp [h0] at hdeg
  have hd : B^2-4*A*C = Polynomial.C k*(X-Polynomial.C r)*(X-Polynomial.C s)*(X-Polynomial.C p)*(X-Polynomial.C q) := by
    change D = _
    calc
      D = _ := (IsAlgClosed.splits D).eq_prod_roots
      _ = _ := by rw [heq]; simp [k]; ring
  refine ⟨k,r,s,p,q,hk,hrs,hrp,hrq,hsp,hsq,hpq,?_,?_⟩
  · intro t x
    simp [quint, plane, A,B,C,Finset.sum_range_succ, hz]
    ring
  dsimp only
  have disc (t : K) := congrArg (Polynomial.eval t) hd
  simp only [eval_sub, eval_pow, eval_mul, eval_ofNat, eval_C, eval_X] at disc
  constructor
  · intro t x ht htr hA hF
    unfold plane at hF
    have he : r + 1 / (1 / (t-r)) = t := by simp
    refine ⟨?_, he, ?_⟩
    · unfold sext
      field_simp [ht, sub_ne_zero.mpr htr]
      linear_combination (norm := ring_nf) 4 * A.eval t * hF + t^2 * disc t
    · rw [he]; field_simp [ht, sub_ne_zero.mpr htr,hA] <;> ring
  constructor
  · intro U W hU ht hA hF
    let t := r + 1/U
    change t ≠ 0 at ht
    change A.eval t ≠ 0 at hA
    have he : 1/(t-r) = U := by simp [t,hU]
    change plane A B C t (t*(W/U^2-B.eval t)/(2*A.eval t)) = 0 ∧ _
    refine ⟨?_, he, ?_⟩
    · have hd' : U^4*(B.eval t^2-4*A.eval t*C.eval t) = W^2 := by
        rw [disc]; unfold sext at hF; dsimp [t]; field_simp [hU] <;> linear_combination (norm := ring_nf) -hF
      unfold plane
      field_simp [hA,hU]
      linear_combination (norm := ring_nf) - t^2*hd'
    · change (2*A.eval t*(t*(W/U^2-B.eval t)/(2*A.eval t))/t+B.eval t)*(1/(t-r))^2 = W
      rw [he]; field_simp [hU,ht,hA] <;> ring
  · intro H U W hn hF
    by_cases hw : W = 0
    · subst W; right
      simp [sext,hk] at hF
      have hu : U ≠ 0 := by
        rintro rfl
        simp at hF
        simp [hF] at hn
      have aux (i j : K) (h : i ≠ j) (hi : H^2+(r-i)*U=0) : H^2+(r-j)*U ≠ 0 := by
        intro hj
        exact mul_ne_zero (sub_ne_zero.mpr h) hu (by linear_combination hj-hi)
      rcases hF with ((hs|hp)|hq)
      · have hp := aux s p hsp hs
        have hq := aux s q hsq hs
        simpa [du,hs,hp,hq,hk,sub_ne_zero.mpr hrs]
      · have hs := aux p s hsp.symm hp
        have hq := aux p q hpq hp
        simpa [du,hs,hp,hq,hk,sub_ne_zero.mpr hrp]
      · have hs := aux q s hsq.symm hq
        have hp := aux q p hpq.symm hq
        simpa [du,hs,hp,hq,hk,sub_ne_zero.mpr hrq]
    · exact Or.inl hw
