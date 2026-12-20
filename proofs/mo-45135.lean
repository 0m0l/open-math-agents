import OMAStatements.S_mo_45135
import Mathlib
open Polynomial in
theorem oddroot_45135 (f : ℝ[X]) (hf : Odd f.natDegree) (ha : 0 < f.leadingCoeff) :
    ∃ x, f.IsRoot x := by
  have hn : 0 < f.natDegree := hf.pos
  have hdeg : 0 < f.degree := natDegree_pos_iff_degree_pos.1 hn
  have h1 := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg f hdeg ha.le
  set g := f.comp (-X) with hgdef
  have hg : g.natDegree = f.natDegree := by
    rw [hgdef, natDegree_comp]; simp
  have hgl : g.leadingCoeff = -f.leadingCoeff := by
    rw [hgdef, leadingCoeff_comp (by simp)]
    simp [hf.neg_one_pow]
  have hgdeg : 0 < g.degree := natDegree_pos_iff_degree_pos.1 (hg ▸ hn)
  have h2 := Polynomial.tendsto_atBot_of_leadingCoeff_nonpos g hgdeg (by rw [hgl]; linarith)
  obtain ⟨b, hb⟩ := (h1.eventually (Filter.eventually_ge_atTop 0)).exists
  obtain ⟨a, ha'⟩ := (h2.eventually (Filter.eventually_le_atBot 0)).exists
  have ha2 : f.eval (-a) ≤ 0 := by
    have : g.eval a = f.eval (-a) := by simp [hgdef, eval_comp]
    rw [← this]; exact ha'
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge f.continuous ⟨-a, ha2⟩ ⟨b, hb⟩
  exact ⟨x, hx⟩

open Polynomial in
theorem oddroot'_45135 (f : ℝ[X]) (hf : Odd f.natDegree) : ∃ x, f.IsRoot x := by
  have hf0 : f ≠ 0 := by
    intro h; rw [h] at hf; simp at hf
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.2 hf0) with h | h
  · obtain ⟨x, hx⟩ := oddroot_45135 (-f) (by rwa [natDegree_neg]) (by rw [leadingCoeff_neg]; linarith)
    exact ⟨x, by simpa using hx⟩
  · exact oddroot_45135 f hf h

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_45135.main := by
  rintro ⟨F, p, hdeg, hconj, hfix⟩
  have hinj : Function.Injective (fun x => p.eval x) := by
    intro x y hxy
    simp only [hconj] at hxy
    have := F.injective hxy
    have := add_left_cancel this
    exact F.symm.injective this
  rcases Nat.even_or_odd p.natDegree with he | ho
  · -- even degree: derivative vanishes everywhere
    have hd : ∀ t : ℝ, (derivative p).eval t = 0 := by
      intro t
      set q := p - C (p.eval t) with hq
      have hroot : q.IsRoot t := by simp [hq]
      set r := q /ₘ (X - C t) with hr
      have hmul : (X - C t) * r = q := (mul_divByMonic_eq_iff_isRoot).2 hroot
      have hqdeg : q.natDegree = p.natDegree := by
        rw [hq, natDegree_sub_C]
      have hrdeg : r.natDegree = p.natDegree - 1 := by
        rw [hr, natDegree_divByMonic _ (monic_X_sub_C t), hqdeg, natDegree_X_sub_C]
      have hodd : Odd r.natDegree := by
        rw [hrdeg]
        obtain ⟨k, hk⟩ := he
        exact ⟨k - 1, by omega⟩
      obtain ⟨x, hx⟩ := oddroot'_45135 r hodd
      have hpx : p.eval x = p.eval t := by
        have := congrArg (eval x) hmul
        simp only [eval_mul, IsRoot.def.1 hx, mul_zero, hq, eval_sub, eval_C] at this
        linarith
      have hxt : x = t := hinj hpx
      have hder := congrArg derivative hmul
      have hder2 := congrArg (eval t) hder
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, hq] at hder2
      rw [← hder2, ← hxt]
      exact hx
    have hd0 : derivative p = 0 := Polynomial.funext (fun t => by simpa using hd t)
    have := derivative_eq_zero.1 hd0
    omega
  · have hq : (p - X).natDegree = p.natDegree := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      simp; omega
    obtain ⟨x, hx⟩ := oddroot'_45135 (p - X) (hq ▸ ho)
    apply hfix x
    have := IsRoot.def.1 hx
    simp only [eval_sub, eval_X] at this
    linarith
