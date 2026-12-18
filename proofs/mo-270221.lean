import OMAStatements.S_mo_270221
import Mathlib.Topology.Algebra.MvPolynomial

open OMA.S_mo_270221
open Polynomial Filter
open scoped Topology

namespace OMA.P_mo_270221

lemma clearing (A B z d : ℂ) (n : ℤ) (hd : d ≠ 0)
    (hn : 0 ≤ n ∨ z ≠ 0) :
    B = A * z ^ n / d ↔ A * z ^ n.toNat - B * d * z ^ (-n).toNat = 0 := by
  have hp : z ^ n * z ^ (-n).toNat = z ^ n.toNat := by
    by_cases h : 0 ≤ n
    · rw [show (-n).toNat = 0 by omega, pow_zero, mul_one,
        ← zpow_natCast, Int.toNat_of_nonneg h]
    · have hz := hn.resolve_left h
      rw [show n.toNat = 0 by omega, pow_zero, ← zpow_natCast,
        Int.toNat_of_nonneg (by omega : 0 ≤ -n), ← zpow_add₀ hz, add_neg_cancel, zpow_zero]
  have hnon : z ^ (-n).toNat ≠ 0 := by
    rcases hn with h | h
    · rw [show (-n).toNat = 0 by omega, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ h
  rw [eq_comm, div_eq_iff hd, sub_eq_zero]
  constructor
  · intro h
    rw [← hp, ← mul_assoc, h]
  · intro h
    apply mul_right_cancel₀ hnon
    rw [mul_assoc, hp, h]

lemma not_dvd_iff (p f : ℂ[X]) (hf : f ≠ 0) :
    (¬ p ∣ f ^ p.natDegree) ↔ ∃ z : ℂ, p.eval z = 0 ∧ f.eval z ≠ 0 := by
  classical
  constructor
  · intro h
    by_contra! hn
    apply h
    by_cases hp : p = 0
    · obtain ⟨z, hz⟩ := (finite_setOfPred_isRoot hf).exists_notMem
      exact False.elim (hz (hn z (by simp [hp])))
    · apply (IsAlgClosed.dvd_iff_roots_le_roots hp (pow_ne_zero _ hf)).2
      rw [roots_pow]
      refine le_trans (b := p.roots.card • f.roots) (Multiset.le_card_smul_iff_subset.2 ?_) ?_
      · intro z hz
        exact (mem_roots hf).2 (hn z ((mem_roots hp).1 hz))
      · rw [Multiset.le_iff_count]
        intro z
        simp only [Multiset.count_nsmul]
        exact Nat.mul_le_mul_right _ (card_roots' p)
  · rintro ⟨z, hz, hzf⟩ hd
    have he := eval_eq_zero_of_dvd_of_eval_eq_zero hd hz
    rw [eval_pow] at he
    exact (pow_ne_zero _ hzf) he

lemma forbidden_eval (a b c : ℕ) (x z : ℂ) :
    (forbidden a b c x).eval z ≠ 0 ↔
    ((0 ≤ exponentP a b ∧ 0 ≤ exponentQ a b c) ∨ z ≠ 0) ∧ z ≠ x ∧ z ≠ 1 := by
  classical
  by_cases h : 0 ≤ exponentP a b ∧ 0 ≤ exponentQ a b c
  · simp [forbidden, h, mul_ne_zero_iff, sub_ne_zero]
  · simp [forbidden, h, mul_ne_zero_iff, sub_ne_zero, and_left_comm, and_comm, and_assoc]

lemma forbidden_nonzero (a b c : ℕ) (x : ℂ) : forbidden a b c x ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := ({0, 1, x} : Finset ℂ).exists_notMem
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have h := (forbidden_eval a b c x z).2 ⟨Or.inr hz.1, hz.2.2, hz.2.1⟩
  intro he
  exact h (by simp [he])

lemma elimination (a b c : ℕ) (x y : ℂ) :
    Solution a b c x y ↔
      (a ≤ b ∨ x ≠ 0) ∧
      ¬commonPoly a b c x y ∣ (forbidden a b c x) ^ (commonPoly a b c x y).natDegree := by
  classical
  rw [not_dvd_iff _ _ (forbidden_nonzero a b c x)]
  constructor
  · rintro ⟨z, ⟨hx, hz, hzx, hz1⟩, h1, h2⟩
    have hp : 0 ≤ exponentP a b ∨ z ≠ 0 := hz.imp And.left id
    have hq : 0 ≤ exponentQ a b c ∨ z ≠ 0 := hz.imp And.right id
    refine ⟨hx, z, ?_, (forbidden_eval a b c x z).2 ⟨hz, hzx, hz1⟩⟩
    apply eval_gcd_eq_zero
    · simpa [firstPoly] using (clearing _ y z (z-x) _ (sub_ne_zero.mpr hzx) hp).1 h1
    · simpa [secondPoly] using (clearing _ 1 z (z-1) _ (sub_ne_zero.mpr hz1) hq).1 h2
  · rintro ⟨hx, z, hg, hf⟩
    obtain ⟨hz, hzx, hz1⟩ := (forbidden_eval a b c x z).1 hf
    have hp : 0 ≤ exponentP a b ∨ z ≠ 0 := hz.imp And.left id
    have hq : 0 ≤ exponentQ a b c ∨ z ≠ 0 := hz.imp And.right id
    have hh := (isRoot_gcd_iff_isRoot_left_right (f := firstPoly a b x y)
      (g := secondPoly a b c x) (α := z)).1 hg
    refine ⟨z, ⟨hx, hz, hzx, hz1⟩, ?_, ?_⟩
    · apply (clearing _ y z (z-x) _ (sub_ne_zero.mpr hzx) hp).2
      simpa [firstPoly, IsRoot] using hh.1
    · apply (clearing _ 1 z (z-1) _ (sub_ne_zero.mpr hz1) hq).2
      simpa [secondPoly, IsRoot] using hh.2

lemma special (z : ℂ) (hz : z ≠ 0) (h1 : z ≠ 1) :
    Solution 0 0 0 (z^2) (1 / (1-z)) := by
  have hzx : z ≠ z^2 := by
    intro h
    have he : z * (z-1) = 0 := by linear_combination -h
    exact (mul_ne_zero hz (sub_ne_zero.mpr h1)) he
  refine ⟨z, ⟨Or.inl (by decide), Or.inr hz, hzx, h1⟩, ?_, ?_⟩
  · norm_num [exponentP]
    field_simp [sub_ne_zero.mpr hzx, sub_ne_zero.mpr (Ne.symm h1)]
    <;> ring
  · norm_num [exponentQ, zpow_neg]
    field_simp [hz, sub_ne_zero.mpr h1]
    <;> ring

lemma missing : ¬ Solution 0 0 0 0 1 := by
  rintro ⟨z, hd, h, h2⟩
  have hz : z ≠ 0 := hd.2.2.1
  have h1 : z ≠ 1 := hd.2.2.2
  norm_num [exponentQ, zpow_neg] at h2
  field_simp [hz, sub_ne_zero.mpr h1] at h2
  exact hz (by linear_combination h2)

lemma no_polynomial : ¬ ∃ F : MvPolynomial (Fin 2) ℂ, ∀ x y : ℂ,
    Solution 0 0 0 x y ↔ MvPolynomial.eval ![x,y] F = 0 := by
  rintro ⟨F, hF⟩
  let g : ℂ → Fin 2 → ℂ := fun z => ![z^2, 1/(1-z)]
  have hc : ContinuousAt g 0 := by
    apply continuousAt_pi.2
    intro i
    fin_cases i
    · change ContinuousAt (fun z : ℂ => z^2) 0
      fun_prop
    · change ContinuousAt (fun z : ℂ => 1/(1-z)) 0
      exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hc' := (MvPolynomial.continuous_eval F).continuousAt.comp hc
  have he : (fun z => MvPolynomial.eval (g z) F) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
    filter_upwards [eventually_mem_nhdsWithin, eventually_ne_nhdsWithin (show (0 : ℂ) ≠ 1 by norm_num)] with z hz h1
    exact (hF _ _).1 (special z (by simpa using hz) h1)
  have hv := tendsto_nhds_unique (hc'.continuousWithinAt) he.tendsto
  apply missing
  apply (hF _ _).2
  simpa [g] using hv

end OMA.P_mo_270221

theorem OMA.solution : type_of% @OMA.S_mo_270221.main := by
  exact ⟨OMA.P_mo_270221.elimination, OMA.P_mo_270221.no_polynomial⟩
