import OMAStatements.S_mo_155489
import Mathlib

open OMA.S_mo_155489
open scoped Quaternion

namespace OMA_Helpers

lemma fill (z : Tri 5) (h : cycle z) : ∃ u : Tet 5, oriented u ∧ boundary u = z := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  let f : Fin 5 → ℤ := fun i => if i = 0 then 1 else 0
  refine ⟨fun a b c d => f a * z b c d - f b * z a c d +
    f c * z a b d - f d * z a b c, ⟨?_,?_,?_⟩,?_⟩
  · intro a b c d
    dsimp only
    rw [h₁ a b d, h₁ a b c]
    ring
  · intro a b c d
    dsimp only
    rw [h₁ b c d, h₂ a b c]
    ring
  · intro a b c d
    dsimp only
    rw [h₂ b c d, h₂ a c d]
    ring
  · funext i j k
    simp [boundary, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      h₃, f, ite_mul]

lemma missing (w : List Bool) (hw : degree w ≠ 0) : misses w := by
  have hf : cycle fundamental := by
    unfold cycle
    simp only [Fin.sum_univ_four]
    decide
  have hn : dual w ≠ 0 := by
    intro h
    have e := congrFun (congrFun (congrFun h 1) 2) 3
    exact hw (by simpa [dual, cap, fundamental] using e)
  refine ⟨⟨?_,?_,?_⟩,hn,?_⟩
  · intro i j k
    simp only [dual, cap, hf.1 i j k, mul_neg]
  · intro i j k
    simp only [dual, cap, hf.2.1 i j k, mul_neg]
  · intro i j
    simp [dual, cap, ← Finset.mul_sum, hf.2.2]
  · intro L h z hz
    obtain ⟨u,hu,rfl⟩ := fill z hz
    rw [h.2 u hu, h.1]
    exact Ne.symm hn

lemma modelNorm (w : List Bool) (q : ℍ) : ‖model w q‖ = ‖q‖ ^ exponent w := by
  have ha : ‖axis‖ = 1 := by
    have e : axis * axis = -1 := by
      generalize he : axis = x
      ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul] <;> rw [← he] <;> norm_num [axis]
    have h := congrArg norm e
    rw [norm_mul, norm_neg, norm_one] at h
    nlinarith [norm_nonneg axis]
  have hw : ‖word w q‖ = ‖q‖ ^ w.length := by
    induction w with
    | nil => simp [word]
    | cons b w ih => cases b <;> simp [word, norm_mul, ih, pow_succ', norm_star]
  simp [model, hopf, norm_mul, norm_star, ha, hw, exponent, pow_mul, sq]

lemma modelRe (w : List Bool) (q : ℍ) : (model w q).re = 0 := by
  have ha : star axis = -axis := by
    generalize he : axis = x
    ext <;> simp
    rw [← he]
    simp [axis]
  have e : star (model w q) = -model w q := by
    simp [model, hopf, star_mul, ha, mul_assoc]
  have h := congrArg (fun x : ℍ => x.re) e
  change (star (model w q)).re = (-(model w q)).re at h
  rw [Quaternion.re_star, Quaternion.re_neg] at h
  linarith

lemma scale (w : List Bool) (r : ℝ) (q : ℍ) :
    model w (r • q) = (r ^ exponent w) • model w q := by
  have hw : word w (r • q) = (r ^ w.length) • word w q := by
    induction w with
    | nil => simp [word]
    | cons b w ih =>
      cases b <;> simp [word, ih, smul_smul, pow_succ]
  simp [model, hopf, hw, smul_smul, exponent, pow_mul, sq]

lemma cont (w : List Bool) : Continuous (model w) := by
  have hw : Continuous (word w) := by
    induction w with
    | nil => exact continuous_const
    | cons b w ih =>
      cases b
      · exact continuous_id.star.mul ih
      · exact continuous_id.mul ih
  exact (hw.mul continuous_const).mul hw.star

lemma home (w : List Bool) (hn : exponent w ≠ 0) (a : ℝ) (ha : 0 < a) :
    ∃ (r : ℝ) (e : S3 ≃ₜ roots (deformation w a)), 0 < r ∧ r < 1 ∧
      ∀ u, (e u).val.2.val = r • u.val ∧ (e u).val.1.val = model w u.val := by
  let f := fun t : ℝ => t ^ exponent w - a * (1 - t ^ exponent w)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (f := f) (by unfold f; fun_prop) (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) by
      simp [f, zero_pow hn, ha.le])
  have h0 : 0 < r := hr.1.lt_of_ne (by
    rintro h
    rw [← h] at he
    simp [f, zero_pow hn, ha.ne'] at he)
  have h1 : r < 1 := hr.2.lt_of_ne (by
    rintro h
    rw [h] at he
    simp [f] at he)
  have eq := sub_eq_zero.mp he
  have rad (p : roots (deformation w a)) : ‖p.val.2.val‖ = r := by
    have h := congrArg norm (sub_eq_zero.mp p.property)
    have ht : ‖p.val.2.val‖ ^ exponent w ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) p.val.2.property
    rw [modelNorm, norm_smul, Real.norm_of_nonneg
      (mul_nonneg ha.le (sub_nonneg.mpr ht)), p.val.1.property.2, mul_one] at h
    apply (pow_left_inj₀ (norm_nonneg _) h0.le hn).mp
    apply mul_left_cancel₀ (show 1 + a ≠ 0 by positivity)
    linarith
  let g : S3 → roots (deformation w a) := fun u =>
    ⟨(⟨model w u.val, modelRe _ _, by rw [modelNorm, u.property, one_pow]⟩,
      ⟨r • u.val, by simpa [norm_smul, Real.norm_of_nonneg h0.le, u.property] using h1.le⟩), by
        change model w (r • u.val) - (a * (1 - ‖r • u.val‖ ^ exponent w)) • model w u.val = 0
        rw [scale, norm_smul, Real.norm_of_nonneg h0.le, u.property, mul_one, ← eq, sub_self]⟩
  let k : roots (deformation w a) → S3 := fun p =>
    ⟨r⁻¹ • p.val.2.val, by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), rad, inv_mul_cancel₀ h0.ne']⟩
  refine ⟨r, ⟨⟨g,k,?_,?_⟩,?_,?_⟩,h0,h1,fun u => ⟨rfl,rfl⟩⟩
  · intro u
    exact Subtype.ext (inv_smul_smul₀ h0.ne' u.val)
  · intro p
    have hq : r • (k p).val = p.val.2.val := smul_inv_smul₀ h0.ne' _
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext hq))
    change model w (k p).val = p.val.1.val
    apply smul_right_injective ℍ (pow_ne_zero (exponent w) h0.ne')
    change r ^ exponent w • model w (k p).val = r ^ exponent w • p.val.1.val
    rw [← scale, hq, sub_eq_zero.mp p.property, rad, ← eq]
  · have hc := cont w
    unfold g
    fun_prop
  · unfold k
    fun_prop

lemma words (m : ℤ) : ∃ w, degree w = m := by
  have rep (b : Bool) (n : ℕ) :
      degree (List.replicate n b) = (if b then 1 else -1) * (n : ℤ) := by
    induction n with
    | zero => simp [degree]
    | succ n ih => rw [List.replicate_succ, degree, ih, Nat.cast_succ]; ring
  cases m with
  | ofNat n => exact ⟨List.replicate n true, by simp [rep]⟩
  | negSucc n => exact ⟨List.replicate (n+1) false, by rw [rep]; simp; omega⟩

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_155489.main := by
  refine ⟨?_, fill, ?_⟩
  · intro n hn v
    have h : ¬ Function.Surjective v := by
      intro hs
      have := Fintype.card_le_of_surjective v hs
      simp at this
      omega
    unfold Function.Surjective at h
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact ⟨j,fun s => by simp [projected,hj]⟩
  intro m hm
  obtain ⟨w,rfl⟩ := words m
  have hn : exponent w ≠ 0 := by
    cases w <;> simp_all [degree, exponent]
  refine ⟨w,rfl,missing w hm,?_⟩
  intro ε hε
  obtain ⟨a,ha,haε⟩ := exists_between hε
  refine ⟨a,ha,haε,?_,?_,?_,home w hn a ha⟩
  · have hc := cont w
    unfold deformation
    fun_prop
  · intro p
    have ht : ‖p.2.val‖ ^ exponent w ≤ 1 := pow_le_one₀ (norm_nonneg _) p.2.property
    constructor
    · unfold deformation
      rw [Quaternion.re_sub, modelRe, Quaternion.re_smul, p.1.property.1, smul_zero, sub_zero]
    · unfold deformation
      rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, p.1.property.2,
        mul_one, Real.norm_of_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ht))]
      exact lt_of_le_of_lt (mul_le_of_le_one_right ha.le (sub_le_self _ (by positivity))) haε
  · intro p hp
    have he : deformation w a p = model w p.2.val := by simp [deformation, hp]
    exact ⟨he, by rw [he, modelNorm, hp, one_pow]⟩
