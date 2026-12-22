import OMAStatements.S_mo_233946
import Mathlib
open OMA.S_mo_233946 Finset

namespace P233

variable {N : ℕ} [NeZero N]

lemma inv (x : ZMod N → ℂ) (j : ZMod N) :
    x j = (N:ℂ)⁻¹ * ∑ k, ZMod.stdAddChar (k * j) * ZMod.dft x k := by
  have := ZMod.invDFT_apply (ZMod.dft x) j
  rw [LinearEquiv.symm_apply_apply] at this
  simpa [smul_eq_mul] using this

lemma diff (x : ZMod N → ℂ) (a b : ZMod N) :
    x b - x a = (N:ℂ)⁻¹ * ∑ k, ZMod.dft x k * charDiff k a b := by
  rw [inv x b, inv x a, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [charDiff]; ring

lemma gram (x : ZMod N → ℂ) (a b c d : ZMod N) :
    chordGram (ZMod.dft x) a b c d = star (x b - x a) * (x d - x c) := by
  rw [diff x a b, diff x c d, chordGram]
  simp only [star_mul', star_sum, star_inv₀, star_natCast]
  rw [mul_mul_mul_comm, sum_mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring

lemma hull_iff {ι : Type*} (next : ι → ι) (x : ι → ℂ) :
    supportsHull next x ↔ ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      ∀ i j, 0 ≤ σ * (star (x (next i) - x i) * (x j - x i)).im := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    exact ⟨σ, hσ, fun i j => h i (x j) (subset_convexHull ℝ _ ⟨j, rfl⟩)⟩
  · rintro ⟨σ, hσ, h⟩
    refine ⟨σ, hσ, fun i z hz => ?_⟩
    have hc : Convex ℝ {z : ℂ | 0 ≤ σ * (star (x (next i) - x i) * (z - x i)).im} := by
      intro u hu v hv a b ha hb hab
      simp only [Set.mem_setOf_eq] at hu hv ⊢
      have e1 : a • u + b • v - x i = (a:ℂ) * (u - x i) + (b:ℂ) * (v - x i) := by
        rw [Complex.real_smul, Complex.real_smul]
        have : (a:ℂ) + b = 1 := by exact_mod_cast hab
        linear_combination (x i) * this
      have e2 : (star (x (next i) - x i) * (a • u + b • v - x i)).im =
          a * (star (x (next i) - x i) * (u - x i)).im +
          b * (star (x (next i) - x i) * (v - x i)).im := by
        rw [e1, mul_add, Complex.add_im, mul_left_comm, Complex.im_ofReal_mul,
          mul_left_comm _ (b:ℂ), Complex.im_ofReal_mul]
      rw [e2]
      nlinarith [mul_nonneg ha hu, mul_nonneg hb hv]
    exact (convexHull_min (by rintro _ ⟨j, rfl⟩; exact h i j) hc) hz

lemma part2 (x : ZMod N → ℂ) : supportsHull (·+1) x ↔ gramSupport (ZMod.dft x) := by
  rw [hull_iff]; simp only [gramSupport, gram]

lemma shadow_iff (x k : ℝ) :
    shadowHit x k ↔ ∃ s ∈ Set.Ico (0:ℝ) 1, x + s * k ∈ Set.Ico (0:ℝ) 1 := by
  unfold shadowHit
  split_ifs with h1 h2
  · constructor
    · rintro ⟨hx1, hx2⟩
      by_cases hx : 0 ≤ x
      · exact ⟨0, ⟨le_refl _, one_pos⟩, by simpa using ⟨hx, hx1⟩⟩
      · refine ⟨-x/k, ⟨div_nonneg (by linarith) h1.le, (div_lt_one h1).2 (by linarith)⟩, ?_⟩
        rw [div_mul_cancel₀ _ h1.ne']; simp
    · rintro ⟨s, ⟨hs0, hs1⟩, hy0, hy1⟩
      constructor <;> nlinarith
  · constructor
    · rintro ⟨hx0, hx1⟩
      by_cases hx : x < 1
      · exact ⟨0, ⟨le_refl _, one_pos⟩, by simpa using ⟨hx0, hx⟩⟩
      · push Not at hx
        have hm1 : x + k ≤ max (x + k) 0 := le_max_left _ _
        have hm2 : 0 ≤ max (x + k) 0 := le_max_right _ _
        have hm3 : max (x + k) 0 < 1 := max_lt hx1 one_pos
        refine ⟨((max (x + k) 0 + 1)/2 - x)/k, ⟨div_nonneg_of_nonpos (by linarith) h2.le,
          (div_lt_one_of_neg h2).2 (by linarith)⟩, ?_⟩
        rw [div_mul_cancel₀ _ h2.ne]
        constructor <;> linarith
    · rintro ⟨s, ⟨hs0, hs1⟩, hy0, hy1⟩
      constructor <;> nlinarith
  · have hk : k = 0 := by linarith [not_lt.1 h1, not_lt.1 h2]
    subst hk
    constructor
    · intro h; exact ⟨0, ⟨le_refl _, one_pos⟩, by simpa using h⟩
    · rintro ⟨s, -, h⟩; simpa using h

lemma hit_iff (A V : ℂ) : hitNormal A V ↔
    ∃ s ∈ Set.Ico (0:ℝ) 1, ∃ t ∈ Set.Ico (0:ℝ) 1, A + (s:ℂ) * V = (t:ℂ) := by
  unfold hitNormal
  split_ifs with hV
  · rw [shadow_iff]
    constructor
    · rintro ⟨hA, s, hs, ht⟩
      refine ⟨s, hs, _, ht, Complex.ext ?_ ?_⟩
      · simp
      · simp [hA, hV]
    · rintro ⟨s, hs, t, ht, h⟩
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp [hV] at h1 h2
      refine ⟨h2, s, hs, ?_⟩
      rw [h1]; exact ht
  · constructor
    · rintro ⟨hs, ht⟩
      refine ⟨_, hs, _, ht, Complex.ext ?_ ?_⟩
      · simp
      · simp; field_simp; ring
    · rintro ⟨s, hs, t, ht, h⟩
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp at h1 h2
      have : s = -A.im / V.im := by field_simp; linarith
      subst this
      exact ⟨hs, h1 ▸ ht⟩

lemma walk_iff {ι : Type*} (next : ι → ι) (x : ι → ℂ) : simpleWalk next x ↔
    (∀ i, x (next i) - x i ≠ 0) ∧ ∀ i j, i ≠ j → ¬ ∃ s ∈ Set.Ico (0:ℝ) 1, ∃ t ∈ Set.Ico (0:ℝ) 1,
      x j + (s:ℂ) * (x (next j) - x j) = x i + (t:ℂ) * (x (next i) - x i) := by
  constructor
  · intro h
    refine ⟨fun i he => ?_, fun i j hij ⟨s, hs, t, ht, heq⟩ => ?_⟩
    · have := @h (i, ⟨0, by norm_num⟩) (i, ⟨1/2, by norm_num⟩) (by simp [edgePoint, he])
      simp [Prod.ext_iff, Subtype.ext_iff] at this
    · have := @h (j, ⟨s, hs⟩) (i, ⟨t, ht⟩) (by simpa [edgePoint] using heq)
      exact hij (congrArg Prod.fst this).symm
  · rintro ⟨he, hd⟩ ⟨i, t⟩ ⟨j, s⟩ heq
    simp only [edgePoint] at heq
    by_cases hij : i = j
    · subst hij
      have : (t:ℂ) = s := by
        have := mul_right_cancel₀ (he i) (add_left_cancel heq)
        exact this
      exact Prod.ext rfl (Subtype.ext (by exact_mod_cast this))
    · exact absurd ⟨s.1, s.2, t.1, t.2, heq.symm⟩ (hd i j hij)

lemma key (a b e : ℂ) (he : e ≠ 0) (s t : ℂ) :
    a / e + s * (b / e) = t ↔ a + s * b = t * e := by
  rw [mul_div_assoc', ← add_div, div_eq_iff he]

lemma part1 (x : ZMod N → ℂ) : simpleWalk (·+1) x ↔ gramSimple (ZMod.dft x) := by
  rw [walk_iff]
  unfold gramSimple simpleFromGram
  simp only [gram]
  constructor
  · rintro ⟨he, hd⟩
    refine ⟨fun i => mul_ne_zero (star_ne_zero.2 (he i)) (he i), fun i j hij hh => hd i j hij ?_⟩
    rw [hit_iff] at hh
    obtain ⟨s, hs, t, ht, h⟩ := hh
    refine ⟨s, hs, t, ht, ?_⟩
    rw [mul_div_mul_left _ _ (star_ne_zero.2 (he i)), mul_div_mul_left _ _ (star_ne_zero.2 (he i)),
      key _ _ _ (he i)] at h
    linear_combination h
  · rintro ⟨he, hd⟩
    have he' : ∀ i, x (i+1) - x i ≠ 0 := fun i h => he i (by simp [h])
    refine ⟨he', fun i j hij hh => hd i j hij ?_⟩
    rw [hit_iff]
    obtain ⟨s, hs, t, ht, h⟩ := hh
    refine ⟨s, hs, t, ht, ?_⟩
    rw [mul_div_mul_left _ _ (star_ne_zero.2 (he' i)), mul_div_mul_left _ _ (star_ne_zero.2 (he' i)),
      key _ _ _ (he' i)]
    linear_combination h

lemma shift (x : ZMod N → ℂ) (r : ZMod N) :
    edgeSpectrum ZMod.stdAddChar (ZMod.dft x) r = ZMod.dft (fun j => x (j + r) - x j) := by
  ext k
  have h1 : ∑ j, ZMod.stdAddChar (-(j * k)) * x (j + r) =
      ZMod.stdAddChar (r * k) * ∑ j, ZMod.stdAddChar (-(j * k)) * x j := by
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.addRight r) _ _ (fun j => by
      simp only [Equiv.coe_addRight]; rw [← mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring)
  simp only [edgeSpectrum, ZMod.dft_apply, smul_eq_mul, mul_sub, sum_sub_distrib, h1]; ring

lemma orth (a b : ZMod N) : ∑ l : ZMod N, ZMod.stdAddChar (l * (a - b)) =
    if a = b then (N:ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  simp [sub_eq_zero, ZMod.card]

lemma conv (v y : ZMod N → ℂ) (k : ZMod N) :
    freqConv (ZMod.dft v) (ZMod.dft y) k = N * ZMod.dft (fun j => v j * y j) k := by
  simp only [freqConv, ZMod.dft_apply, smul_eq_mul]
  simp_rw [sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have : ∀ b, ∑ l : ZMod N, ZMod.stdAddChar (-(a * l)) * v a * (ZMod.stdAddChar (-(b * (k - l))) * y b)
      = v a * y b * ZMod.stdAddChar (-(b * k)) * ∑ l : ZMod N, ZMod.stdAddChar (l * (b - a)) := by
    intro b
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have : ZMod.stdAddChar (-(a * l)) * ZMod.stdAddChar (-(b * (k - l))) =
        ZMod.stdAddChar (-(b * k)) * ZMod.stdAddChar (l * (b - a)) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    linear_combination (v a * y b) * this
  simp only [this, orth, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  ring

lemma parseval (a b : ZMod N → ℂ) :
    ∑ k, star (ZMod.dft a k) * ZMod.dft b k = N * ∑ j, star (a j) * b j := by
  simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul', sum_mul_sum]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have : ∀ j, ∑ k : ZMod N, star (ZMod.stdAddChar (-(i * k))) * star (a i) *
      (ZMod.stdAddChar (-(j * k)) * b j)
      = star (a i) * b j * ∑ k : ZMod N, ZMod.stdAddChar (k * (i - j)) := by
    intro j
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have : star (ZMod.stdAddChar (-(i * k))) * ZMod.stdAddChar (-(j * k)) =
        ZMod.stdAddChar (k * (i - j)) := by
      rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]; congr 1; ring
    linear_combination (star (a i) * b j) * this
  simp only [this, orth]
  simp
  ring

lemma psd_formula (x v : ZMod N → ℂ) (r : ZMod N) :
    (∑ k, star (freqConv (ZMod.dft v) (edgeSpectrum ZMod.stdAddChar (ZMod.dft x) 1) k) *
      freqConv (ZMod.dft v) (edgeSpectrum ZMod.stdAddChar (ZMod.dft x) r) k).im =
    (N:ℝ)^3 * ∑ j, Complex.normSq (v j) * (star (x (j+1) - x j) * (x (j + r) - x j)).im := by
  simp only [shift, conv, star_mul', star_natCast]
  have : ∀ k : ZMod N, (N:ℂ) * star (ZMod.dft (fun j => v j * (x (j + 1) - x j)) k) *
      ((N:ℂ) * ZMod.dft (fun j => v j * (x (j + r) - x j)) k) = (N:ℂ)^2 *
      (star (ZMod.dft (fun j => v j * (x (j + 1) - x j)) k) *
        ZMod.dft (fun j => v j * (x (j + r) - x j)) k) := fun k => by ring
  simp only [this, ← mul_sum, parseval]
  rw [← mul_assoc, show (N:ℂ)^2 * N = ((N:ℝ)^3 : ℝ) by push_cast; ring, Complex.im_ofReal_mul,
    Complex.im_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [star_mul', show star (v j) * star (x (j + 1) - x j) * (v j * (x (j + r) - x j)) =
    (Complex.normSq (v j) : ℂ) * (star (x (j + 1) - x j) * (x (j + r) - x j)) by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]; ring, Complex.im_ofReal_mul]

lemma part3 (x : ZMod N → ℂ) : supportsHull (·+1) x ↔ psdSupport (ZMod.dft x) := by
  rw [hull_iff]
  unfold psdSupport turnPSD
  constructor
  · rintro ⟨σ, hσ, h⟩
    refine ⟨σ, hσ, fun r V => ?_⟩
    obtain ⟨v, rfl⟩ := (ZMod.dft (N := N) (E := ℂ)).surjective V
    rw [psd_formula]
    have hN : (0:ℝ) ≤ (N:ℝ)^3 := by positivity
    rw [mul_left_comm, mul_sum]
    refine mul_nonneg hN (sum_nonneg fun j _ => ?_)
    rw [mul_left_comm]
    exact mul_nonneg (Complex.normSq_nonneg _) (h j (j + r))
  · rintro ⟨σ, hσ, h⟩
    refine ⟨σ, hσ, fun i j => ?_⟩
    have := h (j - i) (ZMod.dft (Pi.single i 1))
    rw [psd_formula] at this
    rw [sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)] at this
    simp only [Pi.single_eq_same, map_one, one_mul, add_sub_cancel] at this
    have hN : (0:ℝ) < (N:ℝ)^3 := by have := NeZero.pos N; positivity
    nlinarith

end P233

namespace P233
open Finset

lemma ang (w w' : ℂ) (ρ θ : ℝ) (hρ : 0 < ρ) (hw : ρ ≤ ‖w‖) (hw' : ρ ≤ ‖w'‖)
    (hre : 0 < w.re) (hre' : 0 < w'.re) (hθ0 : 0 ≤ θ)
    (hd : ‖w' - w‖^2 < ρ^2 * (2 - 2 * Real.cos θ)) : Complex.arg w - θ < Complex.arg w' := by
  by_contra hc
  push Not at hc
  have hb := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have hb' := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre')
  rw [abs_lt] at hb hb'
  have hα1 : θ ≤ Complex.arg w - Complex.arg w' := by linarith
  have hα2 : Complex.arg w - Complex.arg w' ≤ Real.pi := by linarith
  have hcos : Real.cos (Complex.arg w - Complex.arg w') ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hθ0 hα2 hα1
  have hnorm : ‖w' - w‖^2 = ‖w‖^2 + ‖w'‖^2 - 2 * ‖w‖ * ‖w'‖ *
      Real.cos (Complex.arg w - Complex.arg w') := by
    have e0 : ‖w' - w‖^2 = (w'.re - w.re)^2 + (w'.im - w.im)^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]; ring
    rw [e0, ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w,
      ← Complex.norm_mul_cos_arg w', ← Complex.norm_mul_sin_arg w', Real.cos_sub]
    have h5 := Real.sin_sq_add_cos_sq (Complex.arg w)
    have h6 := Real.sin_sq_add_cos_sq (Complex.arg w')
    linear_combination (‖w‖^2) * h5 + (‖w'‖^2) * h6
  have hrr : ρ^2 ≤ ‖w‖ * ‖w'‖ := by nlinarith
  have hc1 := Real.cos_le_one (Complex.arg w - Complex.arg w')
  nlinarith [mul_nonneg (sub_nonneg.2 hrr) (sub_nonneg.2 hc1),
    mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 hcos), sq_nonneg (‖w‖ - ‖w'‖)]

lemma core (θ : ℝ) (hθ : 0 < θ) (Nn : ℕ) (hNθ : (Nn:ℝ) * θ = 2 * Real.pi)
    (E w : ℕ → ℂ) (C : ℂ) (hC : C ≠ 0)
    (hE : ∀ j, E j = C * Complex.exp (θ * Complex.I) ^ j * w j)
    (hper : ∀ j, w (j + Nn) = w j) (ρ : ℝ) (hρ : 0 < ρ)
    (hwn : ∀ j, ρ ≤ ‖w j‖) (hwr : ∀ j, 0 < (w j).re)
    (hstep : ∀ j, ‖w (j+1) - w j‖^2 < ρ^2 * (2 - 2 * Real.cos θ))
    (i0 : ℕ) (hsum : ∑ p ∈ range Nn, E (i0 + p) = 0) (m : ℕ) (hm2 : 2 ≤ m) (hmN : m < Nn) :
    0 < (star (E i0) * ∑ p ∈ range m, E (i0 + p)).im := by
  set φ : ℕ → ℝ := fun p => p * θ + Complex.arg (w (i0 + p)) - Complex.arg (w i0) with hφ
  have hmono : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro p
    have := ang (w (i0+p)) (w (i0+p+1)) ρ θ hρ (hwn _) (hwn _) (hwr _) (hwr _) hθ.le (hstep _)
    simp only [hφ]; push_cast; rw [← add_assoc]; linarith
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφN : φ Nn = 2 * Real.pi := by
    simp only [hφ]; rw [hper, hNθ]; ring
  have hterm : ∀ p, (star (E i0) * E (i0 + p)).im =
      ‖C‖^2 * (‖w i0‖ * ‖w (i0+p)‖ * Real.sin (φ p)) := by
    intro p
    rw [hE, hE, pow_add]
    set ω := Complex.exp (θ * Complex.I) with hω
    have h1 : star (ω ^ i0) * ω ^ i0 = 1 := by
      rw [Complex.star_def, Complex.conj_mul', norm_pow, hω, Complex.norm_exp_ofReal_mul_I]; simp
    have hCC : star C * C = ((‖C‖^2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    have hωp : ω ^ p = Complex.exp (((p * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hω, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have e : star (C * ω ^ i0 * w i0) * (C * (ω ^ i0 * ω ^ p) * w (i0 + p)) =
        ((‖C‖^2 : ℝ) : ℂ) * (ω ^ p * (star (w i0) * w (i0 + p))) := by
      rw [← hCC, star_mul', star_mul']
      linear_combination (star C * C * (ω ^ p * (star (w i0) * w (i0 + p)))) * h1
    rw [e, Complex.im_ofReal_mul, hωp]
    congr 1
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [← Complex.norm_mul_cos_arg (w i0), ← Complex.norm_mul_sin_arg (w i0),
      ← Complex.norm_mul_cos_arg (w (i0+p)), ← Complex.norm_mul_sin_arg (w (i0+p))]
    simp only [hφ]
    rw [Real.sin_sub, Real.sin_add, Real.cos_add]
    ring
  have hK : 0 < ‖C‖^2 := by have := norm_pos_iff.2 hC; positivity
  have hr : ∀ j, 0 < ‖w j‖ := fun j => lt_of_lt_of_le hρ (hwn j)
  rw [mul_sum, Complex.im_sum]
  simp only [hterm]
  by_cases hc : φ (m - 1) < Real.pi
  · apply sum_pos'
    · intro p hp
      simp only [mem_range] at hp
      have a1 : 0 ≤ φ p := hφ0 ▸ hmono.monotone (Nat.zero_le p)
      have a2 : φ p ≤ φ (m-1) := hmono.monotone (by omega)
      have := Real.sin_nonneg_of_nonneg_of_le_pi a1 (by linarith)
      have := hr i0; have := hr (i0+p)
      positivity
    · refine ⟨1, by simp; omega, ?_⟩
      have h1 : 0 < φ 1 := hφ0 ▸ hmono (by norm_num)
      have h2 : φ 1 ≤ φ (m-1) := hmono.monotone (by omega)
      have := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
      have := hr i0; have := hr (i0+1)
      positivity
  · push Not at hc
    have htot : ∑ p ∈ range Nn, ‖C‖^2 * (‖w i0‖ * ‖w (i0+p)‖ * Real.sin (φ p)) = 0 := by
      have := congrArg (fun z => (star (E i0) * z).im) hsum
      simp only [mul_sum, Complex.im_sum, mul_zero, Complex.zero_im, hterm] at this
      exact this
    rw [← sum_range_add_sum_Ico _ hmN.le] at htot
    have hneg : 0 < ∑ p ∈ Ico m Nn, -(‖C‖^2 * (‖w i0‖ * ‖w (i0+p)‖ * Real.sin (φ p))) := by
      apply sum_pos
      · intro p hp
        simp only [mem_Ico] at hp
        have a1 : φ (m-1) < φ p := hmono (by omega)
        have a2 : φ p < φ Nn := hmono hp.2
        have hs : Real.sin (φ p) < 0 := by
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
        have := hr i0; have := hr (i0+p)
        have : 0 < ‖C‖^2 * (‖w i0‖ * ‖w (i0+p)‖ * -Real.sin (φ p)) :=
          mul_pos hK (mul_pos (mul_pos (hr i0) (hr (i0+p))) (by linarith))
        linarith
      · exact ⟨m, by simp; omega⟩
    rw [sum_neg_distrib] at hneg
    linarith

end P233

namespace P233
open Finset OMA.S_mo_233946

lemma two_ne (n : ℕ) [NeZero n] (h3 : 3 ≤ n) : (2 : ZMod n) ≠ 0 ∧ (1 : ZMod n) ≠ 0 := by
  constructor
  · intro h
    have : ((2:ℕ) : ZMod n) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  · intro h
    have : ((1:ℕ) : ZMod n) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega

lemma sl_conv {n : ℕ} [NeZero n] (h3 : 3 ≤ n) (x : ZMod n → ℂ)
    (hSL : ∀ i j : ZMod n, j ≠ i → j ≠ i + 1 → 0 < (star (x (i+1) - x i) * (x j - x i)).im) :
    simpleConvex x := by
  obtain ⟨h2, h1⟩ := two_ne n h3
  have hA : ∀ i : ZMod n, i + 1 + 1 ≠ i := fun i h => h2 (by linear_combination h)
  have hB : ∀ i : ZMod n, i + 1 + 1 ≠ i + 1 := fun i h => h1 (by linear_combination h)
  have he : ∀ i, x (i+1) - x i ≠ 0 := fun i h => by
    have := hSL i (i+1+1) (hA i) (hB i); rw [h] at this; simp at this
  have hself : ∀ z : ℂ, (star z * z).im = 0 := fun z => by
    simp [Complex.mul_im]; ring
  have hL : ∀ i j, 0 ≤ (star (x (i+1) - x i) * (x j - x i)).im := by
    intro i j
    by_cases h : j = i
    · subst h; simp
    by_cases h' : j = i + 1
    · subst h'; rw [hself]
    exact (hSL i j h h').le
  refine ⟨?_, ?_⟩
  · rw [walk_iff]
    beta_reduce
    refine ⟨he, fun i j hij ⟨s, hs, t, ht, heq⟩ => ?_⟩
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨ht0, ht1⟩ := ht
    have E1 : (star (x (i+1) - x i) * (x j + (s:ℂ) * (x (j+1) - x j) - x i)).im =
        (1 - s) * (star (x (i+1) - x i) * (x j - x i)).im +
          s * (star (x (i+1) - x i) * (x (j+1) - x i)).im := by
      have : x j + (s:ℂ) * (x (j+1) - x j) - x i =
          ((1 - s : ℝ) : ℂ) * (x j - x i) + (s:ℂ) * (x (j+1) - x i) := by push_cast; ring
      rw [this, mul_add, Complex.add_im, mul_left_comm, Complex.im_ofReal_mul,
        mul_left_comm _ (s:ℂ), Complex.im_ofReal_mul]
    have E2 : (star (x (i+1) - x i) * (x j + (s:ℂ) * (x (j+1) - x j) - x i)).im = 0 := by
      rw [heq, show x i + (t:ℂ) * (x (i+1) - x i) - x i = (t:ℂ) * (x (i+1) - x i) by ring,
        mul_left_comm, Complex.im_ofReal_mul, hself, mul_zero]
    by_cases hj : j = i + 1
    · subst hj
      have hpos := hSL i (i+1+1) (hA i) (hB i)
      have h0 := hself (x (i+1) - x i)
      rw [E2, h0] at E1
      have hm : s * (star (x (i+1) - x i) * (x (i+1+1) - x i)).im = 0 := by linarith
      have hs : s = 0 := by
        rcases mul_eq_zero.1 hm with h | h
        · exact h
        · linarith
      subst hs
      have : ((1 - t : ℝ) : ℂ) * (x (i+1) - x i) = 0 := by
        push_cast
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at heq
        linear_combination heq
      rcases mul_eq_zero.1 this with h | h
      · have : (1 - t : ℝ) = 0 := by exact_mod_cast h
        linarith
      · exact he i h
    · have hpos := hSL i j (Ne.symm hij) hj
      have := hL i (j+1)
      rw [E2] at E1
      nlinarith [mul_pos (sub_pos.2 hs1) hpos, mul_nonneg hs0 this]
  · rw [hull_iff]
    exact ⟨1, Or.inl rfl, fun i j => by rw [one_mul]; exact hL i j⟩

lemma sum_zmod {n : ℕ} [NeZero n] (F : ZMod n → ℂ) :
    ∑ k, F k = ∑ k ∈ range n, F (k : ZMod n) := by
  refine (sum_nbij (fun k : ℕ => (k : ZMod n)) (by simp) ?_ ?_ (fun _ _ => rfl)).symm
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have := congrArg ZMod.val hab
    simp only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
    exact this
  · intro y _
    exact ⟨y.val, by simp [ZMod.val_lt], ZMod.natCast_zmod_val y⟩

lemma part5 {n : ℕ} [NeZero n] (h3 : 3 ≤ n) (x : ZMod n → ℂ)
    (hd : dominatedModes (ZMod.dft x)) : simpleConvex x := by
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
  set X := ZMod.dft x with hX
  set θ : ℝ := 2 * Real.pi / ((M+2 : ℕ) : ℝ) with hθ
  set ω : ℂ := Complex.exp (θ * Complex.I) with hω
  have hNpos : (0:ℝ) < ((M+2 : ℕ) : ℝ) := by positivity
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hNθ : ((M+2 : ℕ) : ℝ) * θ = 2 * Real.pi := by rw [hθ]; field_simp
  have hθle : θ ≤ Real.pi := by
    rw [hθ, div_le_iff₀ hNpos]
    have : (3:ℝ) ≤ ((M+2:ℕ):ℝ) := by exact_mod_cast h3
    nlinarith [Real.pi_pos]
  have hchi : ∀ q : ℕ, ZMod.stdAddChar (q : ZMod (M+2)) = ω ^ q := by
    intro q
    have := ZMod.stdAddChar_coe (N := M+2) (q : ℤ)
    simp only [Int.cast_natCast] at this
    rw [this, hω, ← Complex.exp_nat_mul]; congr 1; rw [hθ]; push_cast; ring
  have hωN : ω ^ (M+2) = 1 := by
    rw [hω, ← Complex.exp_nat_mul,
      show ((M+2 : ℕ) : ℂ) * (θ * Complex.I) = 2 * Real.pi * Complex.I by
        rw [← mul_assoc]; congr 1; exact_mod_cast hNθ]
    exact Complex.exp_two_pi_mul_I
  have hω1 : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hωsq : ‖ω - 1‖^2 = 2 - 2 * Real.cos θ := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hω,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq θ
  have hcos : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hθle hθpos
    simpa using this
  have hωpos : 0 < ‖ω - 1‖ := by
    rcases (norm_nonneg (ω - 1)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hωsq; nlinarith
  have hωne : ω - 1 ≠ 0 := norm_pos_iff.1 hωpos
  -- domination in shifted form
  have hdom : ∑ k ∈ range M, ((k:ℝ) + 2)^2 * ‖X ((k:ZMod (M+2)) + 2)‖ < ‖X 1‖ := by
    have h := hd
    unfold dominatedModes at h
    rw [sum_filter, sum_range_succ', sum_range_succ'] at h
    simpa [add_assoc, one_add_one_eq_two] using h
  have hX1pos : 0 < ‖X 1‖ :=
    lt_of_le_of_lt (sum_nonneg fun k _ => by positivity) hdom
  have hX1 : X 1 ≠ 0 := norm_pos_iff.1 hX1pos
  set c : ℕ → ℂ := fun k => X ((k : ZMod (M+2)) + 2) / X 1 with hc
  set G : ℕ → ℂ := fun q => ∑ r ∈ range q, ω ^ r with hG
  set w : ℕ → ℂ := fun j => 1 + ∑ k ∈ range M, c k * ω ^ ((k+1)*j) * G (k+2) with hw
  set C : ℂ := X 1 * (ω - 1) / ((M+2 : ℕ) : ℂ) with hC
  set E : ℕ → ℂ := fun j => x ((j+1 : ℕ) : ZMod (M+2)) - x ((j : ℕ) : ZMod (M+2)) with hE
  have hgs : ∀ k, G k * (ω - 1) = ω^k - 1 := fun k => geom_sum_mul ω k
  have hcast : ∀ k : ℕ, (((k+1+1 : ℕ)) : ZMod (M+2)) = (k:ZMod (M+2)) + 2 := by
    intro k; push_cast; ring
  have hEf : ∀ j, E j = C * ω ^ j * w j := by
    intro j
    have h1 : E j = ((M+2:ℕ):ℂ)⁻¹ *
        ∑ k ∈ range (M+2), X (k : ZMod (M+2)) * (ω^(k*(j+1)) - ω^(k*j)) := by
      simp only [hE]
      rw [diff x, sum_zmod]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      simp only [charDiff]
      rw [← Nat.cast_mul, ← Nat.cast_mul, hchi, hchi]
    have Tk : ∀ k, X ((k+1+1 : ℕ) : ZMod (M+2)) * (ω^((k+1+1)*(j+1)) - ω^((k+1+1)*j)) =
        X 1 * (ω - 1) * ω^j * (c k * ω^((k+1)*j) * G (k+2)) := by
      intro k
      rw [hcast k, show ω^((k+1+1)*(j+1)) - ω^((k+1+1)*j) =
        ω^j * ω^((k+1)*j) * (ω^(k+2) - 1) by ring, ← hgs (k+2)]
      simp only [hc]
      field_simp
    have T1 : X ((0+1 : ℕ) : ZMod (M+2)) * (ω^((0+1)*(j+1)) - ω^((0+1)*j)) =
        X 1 * (ω - 1) * ω^j := by simp; ring
    have T0 : X ((0 : ℕ) : ZMod (M+2)) * (ω^(0*(j+1)) - ω^(0*j)) = 0 := by simp
    rw [h1, sum_range_succ', sum_range_succ', sum_congr rfl (fun k _ => Tk k), T1, T0,
      ← mul_sum]
    simp only [hw, hC]
    field_simp
    ring
  have hper : ∀ j, w (j + (M+2)) = w j := by
    intro j
    simp only [hw]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [show ω^((k+1)*(j+(M+2))) = ω^((k+1)*j) * (ω^(M+2))^(k+1) by ring, hωN, one_pow,
      mul_one]
  have hpart : ∀ i0 m : ℕ, x ((i0 + m : ℕ) : ZMod (M+2)) - x ((i0 : ℕ) : ZMod (M+2)) =
      ∑ p ∈ range m, E (i0 + p) := by
    intro i0 m
    have : ∀ p, E (i0 + p) = (fun q => x ((i0 + q : ℕ) : ZMod (M+2))) (p+1) -
        (fun q => x ((i0 + q : ℕ) : ZMod (M+2))) p := fun p => rfl
    rw [sum_congr rfl (fun p _ => this p),
      sum_range_sub (fun q => x ((i0 + q : ℕ) : ZMod (M+2)))]
    simp
  have hsum : ∀ i0, ∑ p ∈ range (M+2), E (i0 + p) = 0 := by
    intro i0
    rw [← hpart]
    simp
  have hS : ∑ k ∈ range M, ‖c k‖ * ((k:ℝ)+2)^2 < 1 := by
    have : ∑ k ∈ range M, ‖c k‖ * ((k:ℝ)+2)^2 =
        (∑ k ∈ range M, ((k:ℝ) + 2)^2 * ‖X ((k:ZMod (M+2)) + 2)‖) / ‖X 1‖ := by
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      simp only [hc, norm_div]
      ring
    rw [this, div_lt_one hX1pos]
    exact hdom
  set S1 := ∑ k ∈ range M, ‖c k‖ * ((k:ℝ)+2) with hS1
  set S2 := ∑ k ∈ range M, ‖c k‖ * (((k:ℝ)+1)*((k:ℝ)+2)) with hS2
  have hS12 : S1 + S2 < 1 := by
    rw [hS1, hS2, ← sum_add_distrib]
    calc _ = ∑ k ∈ range M, ‖c k‖ * ((k:ℝ)+2)^2 := sum_congr rfl fun k _ => by ring
      _ < 1 := hS
  have hS2n : 0 ≤ S2 := sum_nonneg fun k _ => by positivity
  have hGn : ∀ q : ℕ, ‖G q‖ ≤ q := by
    intro q
    simp only [hG]
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hω1]
  have hpow : ∀ q : ℕ, ‖ω^q - 1‖ ≤ q * ‖ω - 1‖ := by
    intro q
    rw [← hgs q, norm_mul]
    exact mul_le_mul_of_nonneg_right (hGn q) (norm_nonneg _)
  have hw1 : ∀ j, ‖w j - 1‖ ≤ S1 := by
    intro j
    simp only [hw, add_sub_cancel_left]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, norm_pow, hω1, one_pow, mul_one]
    have := hGn (k+2); push_cast at this
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  have hwd : ∀ j, ‖w (j+1) - w j‖ ≤ S2 * ‖ω - 1‖ := by
    intro j
    have : w (j+1) - w j =
        ∑ k ∈ range M, c k * ω^((k+1)*j) * (ω^(k+1) - 1) * G (k+2) := by
      simp only [hw]
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [this, hS2, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hω1, one_pow, mul_one]
    have h1 := hpow (k+1); have h2 := hGn (k+2); push_cast at h1 h2
    have := norm_nonneg (c k)
    calc ‖c k‖ * ‖ω^(k+1) - 1‖ * ‖G (k+2)‖ ≤ ‖c k‖ * (((k:ℝ)+1) * ‖ω-1‖) * ((k:ℝ)+2) := by
          gcongr
      _ = _ := by ring
  have hρ : 0 < 1 - S1 := by linarith
  have hwn : ∀ j, 1 - S1 ≤ ‖w j‖ := by
    intro j
    have h := norm_sub_norm_le (1:ℂ) (w j)
    rw [norm_sub_rev, norm_one] at h
    linarith [hw1 j]
  have hwr : ∀ j, 0 < (w j).re := by
    intro j
    have h := (abs_le.1 (Complex.abs_re_le_norm (w j - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h
    linarith [hw1 j]
  have hstep : ∀ j, ‖w (j+1) - w j‖^2 < (1 - S1)^2 * (2 - 2 * Real.cos θ) := by
    intro j
    rw [← hωsq]
    have h := hwd j
    have h2 : S2 * ‖ω - 1‖ < (1 - S1) * ‖ω - 1‖ := mul_lt_mul_of_pos_right (by linarith) hωpos
    have h3 := norm_nonneg (w (j+1) - w j)
    nlinarith
  have hC0 : C ≠ 0 := by
    simp only [hC]
    exact div_ne_zero (mul_ne_zero hX1 hωne) (Nat.cast_ne_zero.2 (by omega))
  apply sl_conv h3 x
  intro i j hji hji1
  have hi : ((i.val : ℕ) : ZMod (M+2)) = i := ZMod.natCast_zmod_val i
  have hm' : (((j - i).val : ℕ) : ZMod (M+2)) = j - i := ZMod.natCast_zmod_val _
  have hjj : ((i.val + (j - i).val : ℕ) : ZMod (M+2)) = j := by
    push_cast [hi, hm']; ring
  have hm0 : (j - i).val ≠ 0 := by
    intro h; apply hji
    have : j - i = 0 := by rw [← hm', h, Nat.cast_zero]
    linear_combination this
  have hm1 : (j - i).val ≠ 1 := by
    intro h; apply hji1
    have : j - i = 1 := by rw [← hm', h, Nat.cast_one]
    linear_combination this
  have hmlt : (j - i).val < M + 2 := ZMod.val_lt _
  have e1 : x (i+1) - x i = E i.val := by
    simp only [hE, Nat.cast_add, Nat.cast_one, hi]
  have e2 : x j - x i = ∑ p ∈ range (j - i).val, E (i.val + p) := by
    rw [← hpart, hjj, hi]
  rw [e1, e2]
  exact core θ hθpos (M+2) hNθ E w C hC0 hEf hper (1 - S1) hρ hwn hwr hstep i.val (hsum _)
    (j - i).val (by omega) hmlt

end P233

theorem OMA.solution : type_of% @OMA.S_mo_233946.main := by
  intro n _ h3 x
  refine ⟨P233.part1 x, P233.part2 x, P233.part3 x, ?_, fun hd => P233.part5 h3 x hd⟩
  unfold OMA.S_mo_233946.simpleConvex
  rw [P233.part1, P233.part2]
