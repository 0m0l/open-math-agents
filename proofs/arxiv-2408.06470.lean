import OMAStatements.S_arxiv_2408_06470
import Mathlib
open NormedSpace in

private lemma weighted (a b l p t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l) (hp : 1 < p) (ht : 0 < t) :
 l*a*b ≤ t/2*a^p + (1/(p/(p-1)))*(2/(p*t))^(1/(p-1))*l^(p/(p-1))*b^(p/(p-1)) := by
 let s := p*t/2
 let r := p/(p-1)
 have hs : 0 < s := by dsimp [s]; positivity
 have hr : p.HolderConjugate r := Real.HolderConjugate.conjExponent hp
 have h := Real.young_inequality_of_nonneg (a := s^(1/p)*a) (b := s^(-(1/p))*(l*b)) (by positivity) (by positivity) hr
 rw [Real.mul_rpow (by positivity) ha, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hl.le hb, ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le] at h
 have e : 1/p*p=1 := by field_simp
 have e' : -(1/p)*r = -(1/(p-1)) := by grind
 rw [e,e',Real.rpow_one] at h
 have cancel : s^(1/p)*s^(-(1/p))=1 := by rw [← Real.rpow_add hs]; simp
 have lhs : s^(1/p)*a*(s^(-(1/p))*(l*b))=l*a*b := by linear_combination a*l*b*cancel
 rw [lhs, Real.rpow_neg hs.le, ← Real.inv_rpow hs.le] at h
 have invs : s⁻¹=2/(p*t) := by dsimp [s]; field_simp
 rw [invs] at h
 dsimp [s,r] at h
 convert h using 1 <;> field_simp <;> ring

open NormedSpace in

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06470.main := by
 intro X _ _ _ _ Xh _ K Kh S _ _ _ _ _ hKS f fh ell u uh q alpha L hu huh hus hq hal hvi hd hm hL hLip
 dsimp only
 rw [← sub_le_iff_le_add']
 let C := (1 / (q / (q - 1))) * (2 / (q * alpha)) ^ (1 / (q - 1)) * L (max ‖u‖ ‖uh‖) ^ (q / (q - 1))
 let g : X → ℝ := fun vh => (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ (q / (q - 1))
 have hne : (g '' Kh).Nonempty := ⟨g uh, ⟨uh, huh, rfl⟩⟩
 apply le_csInf hne
 rintro z ⟨v, hv, rfl⟩
 have M := hm u (hKS hu) uh hus
 have D := hd v hv
 let R := max ‖u‖ ‖uh‖
 have hR : 0 ≤ R := le_trans (norm_nonneg u) (le_max_left _ _)
 have lip := hLip R u (hKS hu) uh hus (le_max_left _ _) (le_max_right _ _)
 have B := (f u - f uh).le_opNorm (u-v)
 have E := le_trans (le_abs_self ((f u - f uh) (u-v))) (B.trans (mul_le_mul_of_nonneg_right lip (norm_nonneg _)))
 rw [norm_sub_rev u v] at E
 have W := weighted ‖u-uh‖ ‖v-u‖ (L R) q alpha (norm_nonneg _) (norm_nonneg _) (hL R hR) hq hal
 change _ ≤ _ + _ + (1 / (q / (q-1)) * (2/(q*alpha))^(1/(q-1))*L R^(q/(q-1))) * _
 simp only [ContinuousLinearMap.sub_apply, map_sub] at *
 linarith
