import OMAStatements.S_mo_269516
import Mathlib
open Polynomial OMA.S_mo_269516
noncomputable abbrev xx := AdjoinRoot.of P X
noncomputable abbrev ww := AdjoinRoot.root P
noncomputable abbrev JJ := Ideal.span {ww - xx^2}
lemma curveRel : ww^2 = xx^4 + xx := by
  simpa only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_add, map_add, map_pow, sub_eq_zero] using AdjoinRoot.eval₂_root P
lemma prodRel : (ww-xx^2)*(ww+xx^2)=xx := by linear_combination curveRel
lemma xmem : xx ∈ JJ := prodRel ▸ Ideal.mul_mem_right (ww+xx^2) JJ (Ideal.subset_span (Set.mem_singleton _))
lemma wmem : ww ∈ JJ := by
  have h : ww-xx^2 ∈ JJ := Ideal.subset_span (Set.mem_singleton _)
  have h' := JJ.mul_mem_left xx xmem
  rw [← pow_two] at h'
  simpa using JJ.add_mem h h'
noncomputable abbrev ee := AdjoinRoot.lift (evalRingHom (0:ℂ)) 0 (f := P) (by rw [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_add, map_pow]; simp)
noncomputable abbrev qq := Ideal.Quotient.mk JJ
noncomputable abbrev cc := (qq.comp (AdjoinRoot.of P)).comp C
lemma mapsAgree : qq = cc.comp ee := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a; simp [cc,ee]
    · simpa [cc,ee,qq,xx] using Ideal.Quotient.eq_zero_iff_mem.mpr xmem
  · simpa [cc,ee,qq,ww] using Ideal.Quotient.eq_zero_iff_mem.mpr wmem
lemma originKer : JJ = RingHom.ker ee := by
  apply le_antisymm
  · apply Ideal.span_le.mpr; apply Set.singleton_subset_iff.mpr
    simp [RingHom.mem_ker,ee,ww,xx]
  · intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change qq a = 0
    rw [mapsAgree]; simp [RingHom.mem_ker.mp ha]
theorem OMA.solution : type_of% @OMA.S_mo_269516.main := by
  rw [map_pow]
  constructor
  · apply (Ideal.span_singleton_prime _).mp
    · change JJ.IsPrime
      rw [originKer]; exact RingHom.ker_isPrime ee
    · intro h
      have hh := prodRel
      rw [h,zero_mul] at hh
      let g := AdjoinRoot.lift (evalRingHom (-1:ℂ)) 0 (f := P) (by rw [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_add, map_pow]; norm_num)
      have bad := congrArg g hh
      norm_num [g,xx,AdjoinRoot.lift_of] at bad
  · apply le_antisymm
    · apply Ideal.span_le.mpr; apply Set.singleton_subset_iff.mpr
      apply Ideal.sub_mem
      · exact Ideal.subset_span (by simp)
      · rw [pow_two]; apply Ideal.mul_mem_left; exact Ideal.subset_span (by simp)
    · apply Ideal.span_le.mpr
      intro a ha
      rcases ha with h | h
      · simpa [h] using xmem
      · simpa [Set.mem_singleton_iff.mp h] using wmem
