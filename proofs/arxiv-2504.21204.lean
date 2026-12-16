import OMAStatements.S_arxiv_2504_21204

open OMA.S_arxiv_2504_21204 in
theorem signsAgree {a b : ℕ} (h : a % 2 = b % 2) (l : ℕ) : (-1 : ℂ)^(a*l) = (-1 : ℂ)^(b*l) := by
  rw [pow_mul, pow_mul, neg_one_pow_eq_pow_mod_two a, neg_one_pow_eq_pow_mod_two b, h]

namespace OMA.S_arxiv_2504_21204
end OMA.S_arxiv_2504_21204

namespace OMA.S_arxiv_2504_21204
end OMA.S_arxiv_2504_21204

namespace OMA.S_arxiv_2504_21204
lemma kernel_four (y : ℂ) (hy : y ≠ 0) (hp : 2 + y ≠ 0) (hm : 2 - y ≠ 0) :
  1 / (2-y) + 1 / (-2-y) + 2 / y = 8 / (y * (2-y) * (2+y)) := by
  have hn : -2-y ≠ 0 := by intro h; apply hp; linear_combination -h
  field_simp
  <;> ring
end OMA.S_arxiv_2504_21204

open OMA.S_arxiv_2504_21204 in
theorem not_main_of_collision
    (hEq : apsInvariant 2 7 2 0 = apsInvariant 2 7 8 0) :
    ¬ (∀ k r s t₁ t₂ : ℕ, 1 < k → 1 ≤ r → s < 2 ^ (k - 1) →
      1 ≤ t₁ → t₁ ≤ 2 * r → 1 ≤ t₂ → t₂ ≤ 2 * r → t₁ % 2 = t₂ % 2 →
      apsInvariant k r t₁ s = apsInvariant k r t₂ s → t₁ = t₂) := by
  intro h
  have hh := h 2 7 0 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hEq
  norm_num at hh

namespace OMA.S_arxiv_2504_21204
lemma root_four_eq_I : root 4 = Complex.I := by
  unfold root
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 4 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  simp
end OMA.S_arxiv_2504_21204

namespace OMA.S_arxiv_2504_21204
lemma mixed_four_diff (q : ℕ) : mixedTerm 2 7 2 0 q - mixedTerm 2 7 8 0 q =
  (pair (root 15 ^ q) 2 - pair (root 15 ^ q) 8) *
  (1/(2 - pair (root 15) q) + 1/(-2 - pair (root 15) q) + 2/pair (root 15) q) := by
  simp only [mixedTerm, show 2^2 = 4 by decide, show 2*7+1 = 15 by decide, root_four_eq_I, Finset.sum_range_succ, Finset.sum_range_zero, pair, Nat.mul_zero, pow_zero, mul_one, add_zero, zero_add, pow_mul, Complex.I_sq, Complex.inv_I]
  norm_num [pow_succ, Complex.I_mul_I, Complex.inv_I, div_eq_mul_inv] <;> ring
end OMA.S_arxiv_2504_21204

namespace OMA.S_arxiv_2504_21204
lemma root15_pow_facts {q : ℕ} (h₀ : 1 ≤ q) (h₁ : q < 15) :
  let x := root 15 ^ q; x ^ 15 = 1 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ 0 := by
  have h : IsPrimitiveRoot (root 15) 15 := Complex.isPrimitiveRoot_exp _ (by decide)
  have ha : (root 15 ^ q)^15 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow]
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro he; have := (h.pow_eq_one_iff_dvd q).mp he; omega
  · intro he; rw [he] at ha; norm_num at ha
  · intro he; rw [he] at ha; norm_num at ha
end OMA.S_arxiv_2504_21204

namespace OMA.S_arxiv_2504_21204
lemma collision_denoms {x : ℂ} (hx : x^15 = 1) (hn : x ≠ 1) (hm : x ≠ -1) (hz : x ≠ 0) :
  (x+x⁻¹ ≠ 0) ∧ (2+(x+x⁻¹) ≠ 0) ∧ (2-(x+x⁻¹) ≠ 0) := by
  constructor
  · intro h
    field_simp at h
    have h2 : x^2 = -1 := by linear_combination h
    have h30 : x^30 = 1 := by rw [show 30=15*2 by decide, pow_mul, hx]; norm_num
    rw [show 30=2*15 by decide, pow_mul, h2] at h30; norm_num at h30
  constructor
  · intro h; field_simp at h
    apply hm; apply sub_eq_zero.mp; apply pow_eq_zero_iff (n := 2) (by decide) |>.mp
    linear_combination h
  · intro h; field_simp at h
    apply hn; apply sub_eq_zero.mp; apply pow_eq_zero_iff (n := 2) (by decide) |>.mp
    linear_combination -h
end OMA.S_arxiv_2504_21204

open OMA.S_arxiv_2504_21204

open Finset

noncomputable def collisionPoly (x : ℂ) : ℂ := 4 + 12*(x+x^14) - 4*(x^2+x^13) + 12*(x^3+x^12) + 4*(x^4+x^11) + 4*(x^5+x^10) - 4*(x^6+x^9) + 4*(x^7+x^8)

theorem root15_orth (j : ℕ) (hj : 0 < j) (hlt : j < 15) : ∑ q ∈ range 15, (root 15 ^ q)^j = 0 := by
  have h := Complex.isPrimitiveRoot_exp 15 (by decide)
  change IsPrimitiveRoot (root 15) 15 at h
  have hn : root 15 ^ j ≠ 1 := fun hh => (by omega : ¬ 15 ∣ j) ((h.pow_eq_one_iff_dvd j).mp hh)
  have hs := geom_sum_mul (root 15 ^ j) 15
  rw [← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow, sub_self, mul_eq_zero] at hs
  simpa only [← pow_mul, Nat.mul_comm] using hs.resolve_right (sub_ne_zero.mpr hn)

open OMA.S_arxiv_2504_21204 Finset

lemma collisionPoly_sum_range : ∑ q ∈ range 15, collisionPoly (root 15 ^ q) = 60 := by
  have h (j : ℕ) (ha : 0 < j) (hb : j < 15) := root15_orth j ha hb
  have h1 : ∑ q ∈ range 15, root 15 ^ q = 0 := by simpa using h 1 (by decide) (by decide)
  simp (disch := decide) only [collisionPoly, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, h1, h]
  norm_num

lemma collisionPoly_sum_Ico : ∑ q ∈ Ico 1 15, collisionPoly (root 15 ^ q) = 0 := by
  have h := collisionPoly_sum_range
  rw [show range 15 = insert 0 (Ico 1 15) by decide, sum_insert (by decide)] at h
  norm_num [collisionPoly] at h ⊢
  linear_combination h

open OMA.S_arxiv_2504_21204 Finset

lemma collisionPoly_scaled {x : ℂ} (hx : x^15 = 1) :
    (x^2+x^13-(x^8+x^7))*8 = collisionPoly x * ((x+x^14)*(2-(x+x^14))*(2+(x+x^14))) := by
  have h (n : ℕ) (hn : 15 ≤ n) : x^n = x^(n % 15) := by
    conv_lhs => rw [← Nat.mod_add_div n 15, pow_add, pow_mul, hx, one_pow, mul_one]
  unfold collisionPoly
  ring_nf
  simp (disch := decide) only [h]
  ring_nf

open OMA.S_arxiv_2504_21204 Finset

lemma mixed_to_collisionPoly {q : ℕ} (ha : 1 ≤ q) (hb : q < 15) : mixedTerm 2 7 2 0 q - mixedTerm 2 7 8 0 q = collisionPoly (root 15 ^ q) := by
  let x := root 15 ^ q
  obtain ⟨hx, hn, hm, hz⟩ := root15_pow_facts ha hb
  obtain ⟨h1,h2,h3⟩ := collision_denoms hx hn hm hz
  change x ^ 15 = 1 at hx
  change x ≠ 0 at hz
  have hi : x⁻¹ = x^14 := by field_simp; linear_combination -hx
  have hj : (x^2)⁻¹ = x^13 := by field_simp; linear_combination -hx
  have hk : (x^8)⁻¹ = x^7 := by field_simp; linear_combination -hx
  rw [mixed_four_diff]
  change (x^2 + (x^2)⁻¹ - (x^8 + (x^8)⁻¹)) * (1/(2-(x+x⁻¹)) + 1/(-2-(x+x⁻¹)) + 2/(x+x⁻¹)) = collisionPoly x
  rw [kernel_four _ h1 h2 h3, ← mul_div_assoc]
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero h1 h3) h2)).2
  rw [hi,hj,hk]
  exact collisionPoly_scaled hx

open OMA.S_arxiv_2504_21204 Finset

lemma collision_mixed_sum : ∑ q ∈ Ico 1 15, mixedTerm 2 7 2 0 q = ∑ q ∈ Ico 1 15, mixedTerm 2 7 8 0 q := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib, ← collisionPoly_sum_Ico]
  exact sum_congr rfl fun q hq => mixed_to_collisionPoly (mem_Ico.mp hq).1 (mem_Ico.mp hq).2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_21204.main) := by
  apply not_main_of_collision
  unfold apsInvariant
  rw [show 2 * 7 + 1 = 15 by decide, collision_mixed_sum]
  simp only [signsAgree (a := 2) (b := 8) (by decide)]
