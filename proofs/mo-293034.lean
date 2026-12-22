import OMAStatements.S_mo_293034
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_293034.main := by
  intro a b c n u v hn
  simp only
  set f : ℂ[X] := X ^ n + C a with hfdef
  set g : ℂ[X] := X ^ (n * u + 1) + C b * X ^ (n * v) + C c with hgdef
  have hfm : f.Monic := monic_X_pow_add_C a hn.ne'
  have hfd : f.natDegree = n := natDegree_X_pow_add_C
  have hsp : f.Splits := IsAlgClosed.splits f
  have hres := resultant_eq_prod_eval f g g.natDegree le_rfl hsp
  rw [hfm.leadingCoeff, one_pow, one_mul] at hres
  rw [hres]
  have hcard : Multiset.card f.roots = n := by
    rw [← hfd]; exact (hsp.natDegree_eq_card_roots).symm
  have hroot : ∀ α ∈ f.roots, α ^ n = -a := by
    intro α hα
    have := (mem_roots hfm.ne_zero).1 hα
    simp [f] at this
    linear_combination this
  have hev : f.roots.map g.eval = f.roots.map (fun α => (-a) ^ u * α + (b * (-a) ^ v + c)) := by
    apply Multiset.map_congr rfl
    intro α hα
    have h := hroot α hα
    simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [pow_succ, pow_mul, pow_mul, h]
    ring
  rw [hev]
  have hprod : (f.roots.map (fun α => X - C α)).prod = f := by
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hfm (by rw [hcard, hfd]))
  have hevx : ∀ x : ℂ, (f.roots.map (fun α => x - α)).prod = x ^ n + a := by
    intro x
    have := congrArg (eval x) hprod
    rw [eval_multiset_prod, Multiset.map_map] at this
    simp only [f, Function.comp_def, eval_sub, eval_X, eval_C, eval_add, eval_pow] at this
    exact this
  set d := (-a) ^ u
  set e := b * (-a) ^ v + c
  by_cases hd : d = 0
  · simp only [hd, zero_mul, zero_add, Multiset.map_const', Multiset.prod_replicate, hcard]
    rw [zero_pow hn.ne']
    ring
  · have : f.roots.map (fun α => d * α + e) =
        f.roots.map (fun α => (-d) * ((-e / d) - α)) := by
      apply Multiset.map_congr rfl
      intro α _
      field_simp
      ring
    rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, hevx]
    have hde : (-d) * (-e / d) = e := by field_simp
    rw [mul_add, ← mul_pow, hde, neg_pow d]
    ring
