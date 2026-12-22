import OMAStatements.S_mo_159949
import Mathlib
-- Credit: @pankajarm

open ComplexConjugate

namespace OMA.X159949

open OMA.S_mo_159949

def toC (x : ℝ × ℝ) : ℂ := ⟨x.1, x.2⟩

def ofC (z : ℂ) : ℝ × ℝ := (z.re, z.im)

@[simp] theorem toC_ofC (z : ℂ) : toC (ofC z) = z := by
  apply Complex.ext <;> rfl

theorem eq_of_toC {x y : ℝ × ℝ} (h : toC x = toC y) : x = y := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  exact Prod.ext h1 h2

theorem toC_inj {x y : ℝ × ℝ} : toC x = toC y ↔ x = y :=
  ⟨eq_of_toC, fun h => h ▸ rfl⟩

@[simp] theorem toC_re (x : ℝ × ℝ) : (toC x).re = x.1 := rfl
@[simp] theorem toC_im (x : ℝ × ℝ) : (toC x).im = x.2 := rfl

theorem fst_eq (x : ℝ × ℝ) : x.1 = (toC x).re := rfl

@[simp] theorem toC_cAdd (x y : ℝ × ℝ) : toC (cAdd x y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC, cAdd]

@[simp] theorem toC_cSub (x y : ℝ × ℝ) : toC (cSub x y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC, cSub]

@[simp] theorem toC_cMul (x y : ℝ × ℝ) : toC (cMul x y) = toC x * toC y := by
  apply Complex.ext <;> simp [toC, cMul]

@[simp] theorem toC_cConj (x : ℝ × ℝ) : toC (cConj x) = conj (toC x) := by
  apply Complex.ext <;> simp [toC, cConj]

@[simp] theorem toC_cSmul (r : ℝ) (x : ℝ × ℝ) : toC (cSmul r x) = (r : ℂ) * toC x := by
  apply Complex.ext <;> simp [toC, cSmul]

@[simp] theorem toC_cZero : toC cZero = 0 := by
  apply Complex.ext <;> simp [toC, cZero]

@[simp] theorem toC_cOne : toC cOne = 1 := by
  apply Complex.ext <;> simp [toC, cOne]

@[simp] theorem toC_cOfReal (r : ℝ) : toC (cOfReal r) = (r : ℂ) := by
  apply Complex.ext <;> simp [toC, cOfReal]

@[simp] theorem toC_cPow (z : ℝ × ℝ) (n : ℕ) : toC (cPow z n) = toC z ^ n := by
  induction n with
  | zero => simp [cPow]
  | succ n ih => simp [cPow, ih, pow_succ]

@[simp] theorem toC_cSum (N : ℕ) (f : ℕ → ℝ × ℝ) :
    toC (cSum N f) = ∑ n ∈ Finset.range N, toC (f n) := by
  induction N with
  | zero => simp [cSum]
  | succ n ih => simp [cSum, ih, Finset.sum_range_succ]

theorem rSum_eq (N : ℕ) (f : ℕ → ℝ) : rSum N f = ∑ n ∈ Finset.range N, f n := by
  induction N with
  | zero => simp [rSum]
  | succ n ih => simp [rSum, ih, Finset.sum_range_succ]

theorem cNormSq_eq (x : ℝ × ℝ) : cNormSq x = Complex.normSq (toC x) := by
  simp [cNormSq, Complex.normSq_apply, toC]

@[simp] theorem toC_basisE (k n : ℕ) : toC (basisE k n) = if n = k then 1 else 0 := by
  unfold basisE; split_ifs <;> simp

theorem toC_innerN (N : ℕ) (ξ η : ℕ → ℝ × ℝ) :
    toC (innerN N ξ η) = ∑ n ∈ Finset.range N, conj (toC (ξ n)) * toC (η n) := by
  simp [innerN]

theorem toC_zero_iff (x : ℝ × ℝ) : x = cZero ↔ toC x = 0 := by
  rw [← toC_cZero, toC_inj]

/-! piA -/

theorem piA_apply (q : ℝ) (ξ : ℕ → ℝ × ℝ) (m : ℕ) :
    toC (podlesPiA q ξ m) = ((q : ℂ) ^ (2 * m)) * toC (ξ m) := by
  simp [podlesPiA, podlesA, opComp, suq2Gamma, suq2GammaStar]
  ring

theorem opPow_piA (q : ℝ) (k : ℕ) : ∀ (ξ : ℕ → ℝ × ℝ) (m : ℕ),
    toC (opPow (podlesPiA q) k ξ m) = ((q : ℂ) ^ (2 * m)) ^ k * toC (ξ m) := by
  induction k with
  | zero => intro ξ m; simp [opPow, opId]
  | succ k ih =>
    intro ξ m
    show toC (opPow (podlesPiA q) k (podlesPiA q ξ) m) = _
    rw [ih, piA_apply]; ring

theorem vecState_basis (q : ℝ) (n k : ℕ) :
    (vecState (n + 1) (basisE n) (opPow (podlesPiA q) k)).1 = (q ^ (2 * n)) ^ k := by
  rw [fst_eq, vecState, toC_innerN]
  simp only [opPow_piA, toC_basisE]
  rw [Finset.sum_eq_single n]
  · simp
    norm_cast
  · intro b _ hb; simp [hb]
  · intro h; simp at h

theorem part5 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
      (∀ k M : Nat,
        rSum M (fun n => (1 - q ^ 2) * q ^ (2 * n) *
          (vecState (n + 1) (basisE n) (opPow (podlesPiA q) k)).1) =
        haarMoment q k * (1 - q ^ (2 * (k + 1) * M))) ∧
      (∀ k : Nat,
        haarMoment q k =
          (1 - q ^ 2) * (vecState 1 (basisE 0) (opPow (podlesPiA q) k)).1 +
          q ^ 2 * (q ^ (2 * k) * haarMoment q k)) ∧
      (0 < 1 - q ^ 2 ∧ 1 - q ^ 2 < 1) ∧
      (vecState 1 (basisE 0) (podlesPiA q)).1 ≠ q ^ 2 * haarMoment q 1 := by
  have hr : ∀ k : ℕ, q ^ (2 * (k + 1)) < 1 := fun k =>
    pow_lt_one₀ hq0.le hq1 (by omega)
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  refine ⟨?_, ?_, ⟨by linarith, by nlinarith⟩, ?_⟩
  · intro k M
    simp only [vecState_basis, rSum_eq]
    have e : ∀ n : ℕ, (1 - q ^ 2) * q ^ (2 * n) * (q ^ (2 * n)) ^ k =
        (1 - q ^ 2) * (q ^ (2 * (k + 1))) ^ n := by
      intro n; rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
    simp only [e, ← Finset.mul_sum]
    have hne : q ^ (2 * (k + 1)) - 1 ≠ 0 := by linarith [hr k]
    have hne2 : 1 - q ^ (2 * (k + 1)) ≠ 0 := by linarith [hr k]
    rw [geom_sum_eq (by linarith [hr k]), haarMoment, pow_mul q (2 * (k + 1)) M]
    generalize q ^ (2 * (k + 1)) = x at *
    have : (1 - x) = -(x - 1) := by ring
    rw [this] at hne2 ⊢
    field_simp
    ring
  · intro k
    have h0 := vecState_basis q 0 k
    simp only [zero_add, mul_zero, pow_zero, one_pow] at h0
    rw [h0, haarMoment]
    have hne : 1 - q ^ (2 * (k + 1)) ≠ 0 := by linarith [hr k]
    field_simp
    ring
  · have h0 := vecState_basis q 0 1
    simp only [zero_add, mul_zero, pow_zero, one_pow] at h0
    have e : opPow (podlesPiA q) 1 = podlesPiA q := rfl
    rw [e] at h0
    rw [h0, haarMoment]
    have hne : 1 - q ^ (2 * (1 + 1)) ≠ 0 := by linarith [hr 1]
    intro h
    field_simp at h
    ring_nf at h
    nlinarith [sq_nonneg q, pow_pos hq0 2]

end OMA.X159949

namespace OMA.X159949

open OMA.S_mo_159949

theorem part1a (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (α γ : ℝ × ℝ) :
    IsSUq2Char q α γ ↔ γ = cZero ∧ cNormSq α = 1 := by
  unfold IsSUq2Char
  simp only [← toC_inj, toC_cAdd, toC_cMul, toC_cConj, toC_cSmul, toC_cOne, toC_cZero,
    cNormSq_eq]
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, Complex.mul_conj,
    Complex.mul_conj]
  have hq : (1 - (q : ℂ) * q) ≠ 0 := by
    have : (1 - q * q : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  constructor
  · rintro ⟨h1, h2, -, -, -⟩
    push_cast at h2
    have h3 : (Complex.normSq (toC γ) : ℂ) * (1 - q * q) = 0 := by linear_combination h1 - h2
    have hg : (Complex.normSq (toC γ) : ℂ) = 0 := (mul_eq_zero.1 h3).resolve_right hq
    have hg' : Complex.normSq (toC γ) = 0 := by exact_mod_cast hg
    rw [Complex.normSq_eq_zero] at hg'
    refine ⟨hg', ?_⟩
    rw [hg'] at h1
    simp at h1
    exact_mod_cast h1
  · rintro ⟨hg, ha⟩
    rw [hg]
    have ha' : (Complex.normSq (toC α) : ℂ) = 1 := by exact_mod_cast ha
    simp [ha']

theorem part2b (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (A B : ℝ × ℝ) :
    IsPodlesChar q A B ↔ A = cZero ∧ B = cZero := by
  obtain ⟨a1, a2⟩ := A
  obtain ⟨b1, b2⟩ := B
  unfold IsPodlesChar
  simp only [cConj, cMul, cSmul, cSub, cZero, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨-, ha2⟩, ⟨h1, h2⟩, ⟨h3, -⟩, ⟨h5, -⟩⟩
    have ha2' : a2 = 0 := by linarith
    subst ha2'
    have hq2 : 0 < 1 - q * q := by nlinarith
    have e1 : a1 * b1 = 0 := by
      have : (1 - q * q) * (a1 * b1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have e2 : a1 * b2 = 0 := by
      have : (1 - q * q) * (a1 * b2) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have e3 : a1 * a1 * (1 - a1) = 0 := by
      have : a1 * (b1 * b1 + b2 * b2) = 0 := by nlinarith
      nlinarith
    have ha1 : a1 = 0 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact mul_self_eq_zero.1 h
      · exfalso
        have : a1 = 1 := by linarith
        subst this
        have hb1 : b1 = 0 := by linarith
        have hb2 : b2 = 0 := by linarith
        subst hb1 hb2
        ring_nf at h5
        have := mul_pos (mul_pos hq0 hq0) hq2
        nlinarith
    subst ha1
    have hb : b1 * b1 + b2 * b2 = 0 := by linarith
    refine ⟨⟨rfl, rfl⟩, by nlinarith, by nlinarith⟩
  · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    norm_num

section abs
variable {R : Type} (rone : R) (radd rmul : R → R → R)
      (rsmul : Real × Real → R → R) (rstar : R → R)

theorem state_zero
      (hmul_one_left : ∀ x, rmul rone x = x)
      (hmul_one_right : ∀ x, rmul x rone = x)
      (hldist : ∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z))
      (hrdist : ∀ x y z, rmul (radd x y) z = radd (rmul x z) (rmul y z))
      (hsmul_mul_left : ∀ c x y, rmul (rsmul c x) y = rsmul c (rmul x y))
      (hsmul_mul_right : ∀ c x y, rmul x (rsmul c y) = rsmul c (rmul x y))
      (hstar_add : ∀ x y, rstar (radd x y) = radd (rstar x) (rstar y))
      (hstar_smul : ∀ c x, rstar (rsmul c x) = rsmul (cConj c) (rstar x))
      (hstar_one : rstar rone = rone)
      (φ : R → Real × Real) (hφ : IsStarAlgState radd rmul rsmul rstar rone φ)
      (y : R) (hy : toC (φ (rmul (rstar y) y)) = 0) : toC (φ y) = 0 := by
  obtain ⟨hadd, hsm, hone, hpos⟩ := hφ
  have key : ∀ t : ℝ × ℝ, 0 ≤ (1 + toC t * toC (φ y) + conj (toC t) * toC (φ (rstar y))).re ∧
      (1 + toC t * toC (φ y) + conj (toC t) * toC (φ (rstar y))).im = 0 := by
    intro t
    have e : rmul (rstar (radd rone (rsmul t y))) (radd rone (rsmul t y)) =
        radd (radd rone (rsmul t y)) (radd (rsmul (cConj t) (rstar y))
          (rsmul t (rsmul (cConj t) (rmul (rstar y) y)))) := by
      rw [hstar_add, hstar_one, hstar_smul, hrdist, hmul_one_left, hldist, hmul_one_right,
        hsmul_mul_right, hsmul_mul_left]
    have h := hpos (radd rone (rsmul t y))
    rw [e] at h
    have e2 : toC (φ (radd (radd rone (rsmul t y)) (radd (rsmul (cConj t) (rstar y))
          (rsmul t (rsmul (cConj t) (rmul (rstar y) y)))))) =
        1 + toC t * toC (φ y) + conj (toC t) * toC (φ (rstar y)) := by
      simp only [hadd, hsm, hone, toC_cAdd, toC_cMul, toC_cOne, toC_cConj, hy]
      ring
    rw [fst_eq, e2] at h
    exact ⟨h.1, by rw [← e2]; exact h.2⟩
  set a := toC (φ y)
  set b := toC (φ (rstar y))
  have real_t : ∀ s : ℝ, 0 ≤ 1 + s * (a + b).re ∧ s * (a + b).im = 0 := by
    intro s
    have h := key (ofC (s : ℂ))
    simp only [toC_ofC, Complex.conj_ofReal] at h
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im] at h
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    refine ⟨by ring_nf; ring_nf at h; linarith [h.1], by ring_nf; ring_nf at h; linarith [h.2]⟩
  have im_t : ∀ s : ℝ, 0 ≤ 1 - s * (a - b).im ∧ s * (a - b).re = 0 := by
    intro s
    have h := key (ofC ((s : ℂ) * Complex.I))
    simp only [toC_ofC, map_mul, Complex.conj_ofReal, Complex.conj_I] at h
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im] at h
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    refine ⟨by ring_nf; ring_nf at h; linarith [h.1], by ring_nf; ring_nf at h; linarith [h.2]⟩
  have lin0 : ∀ r : ℝ, (∀ s : ℝ, 0 ≤ 1 + s * r) → r = 0 := by
    intro r h
    by_contra hr
    have := h (-2 / r)
    field_simp at this
    linarith
  have r1 : (a + b).re = 0 := lin0 _ (fun s => (real_t s).1)
  have r2 : (a - b).im = 0 := neg_eq_zero.mp (lin0 (-(a - b).im) (fun s => by
    have := (im_t s).1; linarith))
  have r3 : (a + b).im = 0 := by have := (real_t 1).2; linarith
  have r4 : (a - b).re = 0 := by have := (im_t 1).2; linarith
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im] at r1 r2 r3 r4
  apply Complex.ext
  · simp; linarith
  · simp; linarith

theorem part4a
      (hmul_one_left : ∀ x, rmul rone x = x)
      (hmul_one_right : ∀ x, rmul x rone = x)
      (hldist : ∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z))
      (hrdist : ∀ x y z, rmul (radd x y) z = radd (rmul x z) (rmul y z))
      (hsmul_mul_left : ∀ c x y, rmul (rsmul c x) y = rsmul c (rmul x y))
      (hsmul_mul_right : ∀ c x y, rmul x (rsmul c y) = rsmul c (rmul x y))
      (hstar_add : ∀ x y, rstar (radd x y) = radd (rstar x) (rstar y))
      (hstar_smul : ∀ c x, rstar (rsmul c x) = rsmul (cConj c) (rstar x))
      (hstar_one : rstar rone = rone)
      (χ φ₁ φ₂ : R → Real × Real) (lam : Real)
      (hχ : IsStarAlgChar radd rmul rsmul rstar rone χ)
      (h1 : IsStarAlgState radd rmul rsmul rstar rone φ₁)
      (h2 : IsStarAlgState radd rmul rsmul rstar rone φ₂)
      (hl0 : 0 < lam) (hl1 : lam < 1)
      (hc : ∀ x, χ x = cAdd (cSmul lam (φ₁ x)) (cSmul (1 - lam) (φ₂ x))) :
      (∀ x, φ₁ x = χ x) ∧ (∀ x, φ₂ x = χ x) := by
  obtain ⟨cadd, csm, cone, cmul, cstar⟩ := hχ
  have gen : ∀ (φ : R → Real × Real), IsStarAlgState radd rmul rsmul rstar rone φ →
      (∀ y, toC (χ y) = 0 → toC (φ (rmul (rstar y) y)) = 0) → ∀ x, φ x = χ x := by
    intro φ hφ hz x
    set y := radd x (rsmul (ofC (-(toC (χ x)))) rone)
    have hχy : toC (χ y) = 0 := by
      simp only [y, cadd, csm, cone, toC_cAdd, toC_cMul, toC_ofC, toC_cOne]; ring
    have hφy := state_zero rone radd rmul rsmul rstar hmul_one_left hmul_one_right hldist hrdist
      hsmul_mul_left hsmul_mul_right hstar_add hstar_smul hstar_one φ hφ y (hz y hχy)
    obtain ⟨hadd, hsm, hone, -⟩ := hφ
    simp only [y, hadd, hsm, hone, toC_cAdd, toC_cMul, toC_ofC, toC_cOne] at hφy
    apply eq_of_toC
    linear_combination hφy
  have zz : ∀ y, toC (χ y) = 0 →
      toC (φ₁ (rmul (rstar y) y)) = 0 ∧ toC (φ₂ (rmul (rstar y) y)) = 0 := by
    intro y hy
    have e : toC (χ (rmul (rstar y) y)) = 0 := by
      rw [cmul, cstar, toC_cMul, hy, mul_zero]
    rw [hc, toC_cAdd, toC_cSmul, toC_cSmul] at e
    have er := congrArg Complex.re e
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, toC_re, Complex.zero_re] at er
    have p1 := (h1.2.2.2 y)
    have p2 := (h2.2.2.2 y)
    have z1 : (φ₁ (rmul (rstar y) y)).1 = 0 := by nlinarith [p1.1, p2.1]
    have z2 : (φ₂ (rmul (rstar y) y)).1 = 0 := by nlinarith [p1.1, p2.1]
    exact ⟨Complex.ext (by simpa using z1) (by simpa using p1.2),
      Complex.ext (by simpa using z2) (by simpa using p2.2)⟩
  exact ⟨gen φ₁ h1 (fun y hy => (zz y hy).1), gen φ₂ h2 (fun y hy => (zz y hy).2)⟩

end abs

end OMA.X159949

namespace OMA.X159949

open OMA.S_mo_159949

theorem supp_mono {N M : ℕ} {ξ : ℕ → ℝ × ℝ} (h : HasSupport N ξ) (hNM : N ≤ M) :
    HasSupport M ξ := fun n hn => h n (le_trans hNM hn)

theorem inner_ext {M M' : ℕ} {ξ : ℕ → ℝ × ℝ} (η : ℕ → ℝ × ℝ) (h : HasSupport M ξ)
    (hM : M ≤ M') : innerN M' ξ η = innerN M ξ η := by
  apply eq_of_toC
  rw [toC_innerN, toC_innerN]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 hM)
  intro n _ hn
  rw [Finset.mem_range, not_lt] at hn
  rw [h n hn]; simp

theorem inner_conj (M : ℕ) (a b : ℕ → ℝ × ℝ) : innerN M a b = cConj (innerN M b a) := by
  apply eq_of_toC
  rw [toC_cConj, toC_innerN, toC_innerN, map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp [mul_comm]

theorem adj_rev {T Ts : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)} (h : IsAdjointPair T Ts) :
    IsAdjointPair Ts T := by
  intro N ξ η hξ hη
  obtain ⟨M, hNM, h1, h2, h3⟩ := h N η ξ hη hξ
  refine ⟨M, hNM, h2, h1, ?_⟩
  rw [inner_conj, ← h3, ← inner_conj]

theorem adj_comp {S Ss T Ts : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)} (hS : IsAdjointPair S Ss)
    (hT : IsAdjointPair T Ts) : IsAdjointPair (opComp S T) (opComp Ts Ss) := by
  intro N ξ η hξ hη
  obtain ⟨M1, hNM1, h1a, -, -⟩ := hT N ξ η hξ hη
  obtain ⟨M2, hM12, h2a, h2b, h2c⟩ := hS M1 (T ξ) η h1a (supp_mono hη hNM1)
  obtain ⟨M3, hM23, -, h3b, h3c⟩ := hT M2 ξ (Ss η) (supp_mono hξ (le_trans hNM1 hM12)) h2b
  refine ⟨M3, by omega, supp_mono h2a hM23, h3b, ?_⟩
  show innerN M3 (S (T ξ)) η = innerN M3 ξ (Ts (Ss η))
  rw [inner_ext η h2a hM23, h2c, ← h3c, inner_ext _ (supp_mono h1a hM12) hM23]

theorem lin_comp {S T : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)} (hS : IsLinearOp S) (hT : IsLinearOp T) :
    IsLinearOp (opComp S T) := by
  constructor
  · intro ξ η n
    show S (T _) n = _
    rw [show T (fun k => cAdd (ξ k) (η k)) = fun k => cAdd (T ξ k) (T η k) from
      funext (hT.1 ξ η)]
    exact hS.1 _ _ n
  · intro c ξ n
    show S (T _) n = _
    rw [show T (fun k => cMul c (ξ k)) = fun k => cMul c (T ξ k) from funext (hT.2 c ξ)]
    exact hS.2 _ _ n

theorem cSmul_eq (r : ℝ) (x : ℝ × ℝ) : cSmul r x = cMul (cOfReal r) x :=
  eq_of_toC (by simp)

theorem cSub_eq (x y : ℝ × ℝ) : cSub x y = cAdd x (cSmul (-1) y) :=
  eq_of_toC (by simp; ring)

theorem lin_add_f {T : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)} (hT : IsLinearOp T) (ξ η : ℕ → ℝ × ℝ) :
    T (fun k => cAdd (ξ k) (η k)) = fun n => cAdd (T ξ n) (T η n) := funext (hT.1 ξ η)

theorem lin_smul_f {T : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)} (hT : IsLinearOp T) (r : ℝ)
    (ξ : ℕ → ℝ × ℝ) : T (fun k => cSmul r (ξ k)) = fun n => cSmul r (T ξ n) := by
  simp only [cSmul_eq]; exact funext (hT.2 _ ξ)

theorem lin_cmul_f {T : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)} (hT : IsLinearOp T) (c : ℝ × ℝ)
    (ξ : ℕ → ℝ × ℝ) : T (fun k => cMul c (ξ k)) = fun n => cMul c (T ξ n) :=
  funext (hT.2 c ξ)

theorem lin_sub_f {T : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)} (hT : IsLinearOp T) (ξ η : ℕ → ℝ × ℝ) :
    T (fun k => cSub (ξ k) (η k)) = fun n => cSub (T ξ n) (T η n) := by
  simp only [cSub_eq]
  rw [lin_add_f hT, lin_smul_f hT]

/-! Part 1b -/

theorem sqrt_sq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ((Real.sqrt (1 - q ^ (2 * (n + 1))) : ℝ) : ℂ) * (Real.sqrt (1 - q ^ (2 * (n + 1))) : ℂ)
      = 1 - (q : ℂ) ^ (2 * (n + 1)) := by
  have h : 0 ≤ 1 - q ^ (2 * (n + 1)) := by
    have := pow_le_one₀ hq0.le hq1.le (n := 2 * (n + 1)); linarith
  have := Real.mul_self_sqrt h
  exact_mod_cast this

theorem sqrt_pos' (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < Real.sqrt (1 - q ^ (2 * (n + 1))) := by
  apply Real.sqrt_pos.2
  have := pow_lt_one₀ hq0.le hq1 (n := 2 * (n + 1)) (by omega); linarith

theorem part1b (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (u : ℝ × ℝ) (hu : cNormSq u = 1) :
    IsSUq2Rep q (suq2Alpha q) (suq2AlphaStar q) (suq2Gamma q u) (suq2GammaStar q u) := by
  have hu' : conj (toC u) * toC u = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← cNormSq_eq, hu]; simp
  have hs := sqrt_sq q hq0 hq1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ η n; apply eq_of_toC; simp [suq2Alpha]; ring
  · intro c ξ n; apply eq_of_toC; simp [suq2Alpha]; ring
  · intro ξ η n; cases n <;> (apply eq_of_toC; simp [suq2AlphaStar]) ; ring
  · intro c ξ n; cases n <;> (apply eq_of_toC; simp [suq2AlphaStar]) ; ring
  · intro ξ η n; apply eq_of_toC; simp [suq2Gamma]; ring
  · intro c ξ n; apply eq_of_toC; simp [suq2Gamma]; ring
  · intro ξ η n; apply eq_of_toC; simp [suq2GammaStar]; ring
  · intro c ξ n; apply eq_of_toC; simp [suq2GammaStar]; ring
  · intro N ξ η hξ hη
    refine ⟨N + 1, by omega, ?_, ?_, ?_⟩
    · intro n hn
      apply eq_of_toC; simp [suq2Alpha, hξ (n + 1) (by omega)]
    · intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      apply eq_of_toC; simp [suq2AlphaStar, hη m (by omega)]
    · apply eq_of_toC
      rw [toC_innerN, toC_innerN, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [hη N le_rfl, toC_cZero, mul_zero, add_zero]
      simp only [suq2Alpha, suq2AlphaStar, toC_cSmul, toC_cZero, mul_zero, add_zero, map_mul,
        Complex.conj_ofReal]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
  · intro N ξ η hξ hη
    refine ⟨N, le_rfl, ?_, ?_, ?_⟩
    · intro n hn
      apply eq_of_toC; simp [suq2Gamma, hξ n hn]
    · intro n hn
      apply eq_of_toC; simp [suq2GammaStar, hη n hn]
    · apply eq_of_toC
      rw [toC_innerN, toC_innerN]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [suq2Gamma, suq2GammaStar]
      ring
  · intro ξ n
    cases n with
    | zero =>
      apply eq_of_toC
      simp [opAdd, opComp, suq2Alpha, suq2AlphaStar, suq2Gamma, suq2GammaStar]
      linear_combination toC (ξ 0) * hu'
    | succ m =>
      apply eq_of_toC
      simp [opAdd, opComp, suq2Alpha, suq2AlphaStar, suq2Gamma, suq2GammaStar]
      linear_combination toC (ξ (m + 1)) * hs m + (q : ℂ) ^ (2 * (m + 1)) * toC (ξ (m + 1)) * hu'
  · intro ξ n
    apply eq_of_toC
    simp [opAdd, opComp, opRSmul, suq2Alpha, suq2AlphaStar, suq2Gamma, suq2GammaStar]
    linear_combination toC (ξ n) * hs n + (q : ℂ) ^ (2 * (n + 1)) * toC (ξ n) * hu'
  · intro ξ n
    apply eq_of_toC
    simp [opComp, suq2Gamma, suq2GammaStar]
    ring
  · intro ξ n
    apply eq_of_toC
    simp [opComp, opRSmul, suq2Alpha, suq2Gamma]
    ring
  · intro ξ n
    apply eq_of_toC
    simp [opComp, opRSmul, suq2Alpha, suq2GammaStar]
    ring

/-! Generic Schur lemma -/

theorem schur_gen (T D S : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)) (d s : ℕ → ℂ)
    (hT : IsLinearOp T)
    (hD : ∀ ξ m, toC (D ξ m) = d m * toC (ξ m)) (hd : Function.Injective d)
    (hS0 : ∀ ξ, toC (S ξ 0) = 0) (hS : ∀ ξ m, toC (S ξ (m + 1)) = s m * toC (ξ m))
    (hs : ∀ m, s m ≠ 0)
    (hTD : ∀ ξ n, T (D ξ) n = D (T ξ) n) (hTS : ∀ ξ n, T (S ξ) n = S (T ξ) n) :
    ∃ lam : ℝ × ℝ, ∀ k n, T (basisE k) n = cMul lam (basisE k n) := by
  have De : ∀ k, D (basisE k) = fun n => cMul (ofC (d k)) (basisE k n) := by
    intro k; funext n; apply eq_of_toC
    rw [hD]; simp only [toC_cMul, toC_ofC, toC_basisE]
    split_ifs with h
    · subst h; rfl
    · simp
  have Se : ∀ k, S (basisE k) = fun n => cMul (ofC (s k)) (basisE (k + 1) n) := by
    intro k; funext n; apply eq_of_toC
    cases n with
    | zero => rw [hS0]; simp
    | succ m =>
      rw [hS]; simp only [toC_cMul, toC_ofC, toC_basisE]
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · omega
      · omega
      · simp
  have off : ∀ k m, m ≠ k → T (basisE k) m = cZero := by
    intro k m hmk
    have h := hTD (basisE k) m
    rw [De, lin_cmul_f hT] at h
    have h2 := congrArg toC h
    rw [hD, toC_cMul, toC_ofC] at h2
    have h3 : (d k - d m) * toC (T (basisE k) m) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (hd (sub_eq_zero.1 h4)).symm hmk
    · exact eq_of_toC (by rw [h4, toC_cZero])
  have step : ∀ k, T (basisE (k + 1)) (k + 1) = T (basisE k) k := by
    intro k
    have h := hTS (basisE k) (k + 1)
    rw [Se, lin_cmul_f hT] at h
    have h2 := congrArg toC h
    rw [hS, toC_cMul, toC_ofC] at h2
    apply eq_of_toC
    exact mul_left_cancel₀ (hs k) h2
  have diag : ∀ k, T (basisE k) k = T (basisE 0) 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [step, ih]
  refine ⟨T (basisE 0) 0, fun k n => ?_⟩
  by_cases h : n = k
  · subst h; rw [diag]; apply eq_of_toC; simp
  · rw [off k n h]; apply eq_of_toC; simp [h]

theorem qpow_inj (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : Function.Injective (fun n : ℕ => q ^ n) :=
  pow_right_injective₀ hq0 (ne_of_lt hq1)

theorem part1c (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (u : ℝ × ℝ) (hu : cNormSq u = 1)
    (T : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)) (hT : IsLinearOp T)
    (h1 : ∀ ξ n, opComp T (suq2AlphaStar q) ξ n = opComp (suq2AlphaStar q) T ξ n)
    (h2 : ∀ ξ n, opComp T (suq2Gamma q u) ξ n = opComp (suq2Gamma q u) T ξ n) :
    ∃ lam : Real × Real, ∀ k n, T (basisE k) n = cMul lam (basisE k n) := by
  have hu0 : toC u ≠ 0 := by
    intro h; rw [cNormSq_eq, h] at hu; simp at hu
  refine schur_gen T (suq2Gamma q u) (suq2AlphaStar q) (fun m => toC u * (q : ℂ) ^ m)
    (fun m => (Real.sqrt (1 - q ^ (2 * (m + 1))) : ℂ)) hT ?_ ?_ ?_ ?_ ?_ h2 h1
  · intro ξ m; simp [suq2Gamma]; ring
  · intro a b hab
    have : (q : ℂ) ^ a = (q : ℂ) ^ b := mul_left_cancel₀ hu0 hab
    exact qpow_inj q hq0 hq1 (by exact_mod_cast this)
  · intro ξ; simp [suq2AlphaStar]
  · intro ξ m; simp [suq2AlphaStar]
  · intro m; exact_mod_cast (sqrt_pos' q hq0 hq1 m).ne'

theorem part1d (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (u v : ℝ × ℝ) (hu : cNormSq u = 1)
    (hv : cNormSq v = 1) (huv : u ≠ v)
    (T : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)) (hT : IsLinearOp T)
    (_h1 : ∀ ξ n, opComp T (suq2AlphaStar q) ξ n = opComp (suq2AlphaStar q) T ξ n)
    (h2 : ∀ ξ n, opComp T (suq2Gamma q u) ξ n = opComp (suq2Gamma q v) T ξ n) :
    ∀ k n, T (basisE k) n = cZero := by
  intro k m
  have Ge : suq2Gamma q u (basisE k) = fun n => cMul (ofC (toC u * (q : ℂ) ^ k)) (basisE k n) := by
    funext n; apply eq_of_toC
    simp only [suq2Gamma, toC_cMul, toC_cSmul, toC_ofC, toC_basisE]
    split_ifs with h
    · subst h; push_cast; ring
    · simp
  have h := h2 (basisE k) m
  simp only [opComp] at h
  rw [Ge, lin_cmul_f hT] at h
  have h3 := congrArg toC h
  simp only [suq2Gamma, toC_cMul, toC_ofC, toC_cSmul] at h3
  by_contra hne
  have hx : toC (T (basisE k) m) ≠ 0 := by
    intro h0; exact hne (eq_of_toC (by rw [h0, toC_cZero]))
  push_cast at h3
  have h4 : toC u * (q : ℂ) ^ k = toC v * (q : ℂ) ^ m := by
    have h7 : (toC u * (q : ℂ) ^ k - toC v * (q : ℂ) ^ m) * toC (T (basisE k) m) = 0 := by
      linear_combination h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_right hx)
  have h5 := congrArg Complex.normSq h4
  simp only [map_mul, map_pow, Complex.normSq_ofReal, ← cNormSq_eq, hu, hv, one_mul] at h5
  have h6 : (q * q) ^ k = (q * q) ^ m := by
    first
    | exact h5
    | (rw [mul_pow, mul_pow]; exact h5)
  have hkm : k = m := pow_right_injective₀ (mul_pos hq0 hq0) (by nlinarith) h6
  subst hkm
  have hq : (q : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq0.ne')
  exact huv (eq_of_toC (mul_right_cancel₀ hq h4))

end OMA.X159949

namespace OMA.X159949

open OMA.S_mo_159949

theorem part2a (q : ℝ) (α αs γ γs : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ))
    (h : IsSUq2Rep q α αs γ γs) :
    IsPodlesRep q (podlesA γ γs) (podlesB α γs) (podlesBs αs γ) := by
  obtain ⟨hα, hαs, hγ, hγs, aα, aγ, R1, R2, R3, R4, R5⟩ := h
  have R1f : ∀ ξ, αs (α ξ) = fun n => cSub (ξ n) (γs (γ ξ) n) := by
    intro ξ; funext n; apply eq_of_toC
    have := congrArg toC (R1 ξ n)
    simp only [opAdd, opComp, toC_cAdd] at this
    rw [toC_cSub]; linear_combination this
  have R2f : ∀ ξ, α (αs ξ) = fun n => cSub (ξ n) (cSmul (q * q) (γs (γ ξ) n)) := by
    intro ξ; funext n; apply eq_of_toC
    have := congrArg toC (R2 ξ n)
    simp only [opAdd, opComp, opRSmul, toC_cAdd] at this
    rw [toC_cSub]; linear_combination this
  have R3f : ∀ ξ, γ (γs ξ) = γs (γ ξ) := fun ξ => (funext (R3 ξ)).symm
  have R4f : ∀ ξ, α (γ ξ) = fun n => cSmul q (γ (α ξ) n) := fun ξ => funext (R4 ξ)
  have R5f : ∀ ξ, α (γs ξ) = fun n => cSmul q (γs (α ξ) n) := fun ξ => funext (R5 ξ)
  refine ⟨lin_comp hγs hγ, lin_comp hα hγs, lin_comp hγ hαs, adj_comp (adj_rev aγ) aγ,
    adj_comp aα (adj_rev aγ), ?_, ?_, ?_⟩
  · intro ξ n
    simp only [podlesA, podlesB, opComp, opRSmul]
    simp only [R5f, R4f, R3f, lin_smul_f hγs, lin_smul_f hγ, lin_smul_f hα]
    apply eq_of_toC; simp; ring
  · intro ξ n
    simp only [podlesA, podlesB, podlesBs, opComp]
    simp only [R1f, R3f, lin_sub_f hγ, lin_sub_f hγs]
  · intro ξ n
    simp only [podlesA, podlesB, podlesBs, opComp]
    simp only [R5f, R4f, R3f, R2f, lin_smul_f hγs, lin_smul_f hγ, lin_sub_f hγ, lin_sub_f hγs]
    apply eq_of_toC; simp; ring

theorem part2d (q : ℝ) (u : ℝ × ℝ) (hu : cNormSq u = 1) :
        (∀ N ξ η, innerN N (diagUnitary u ξ) (diagUnitary u η) = innerN N ξ η) ∧
        (∀ ξ n, diagUnitary (cConj u) (diagUnitary u ξ) n = ξ n) ∧
        (∀ ξ n, opComp (diagUnitary (cConj u))
            (opComp (podlesA (suq2Gamma q u) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
          podlesPiA q ξ n) ∧
        (∀ ξ n, opComp (diagUnitary (cConj u))
            (opComp (podlesB (suq2Alpha q) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
          podlesPiB q ξ n) ∧
        (∀ ξ n, opComp (diagUnitary (cConj u))
            (opComp (podlesBs (suq2AlphaStar q) (suq2Gamma q u)) (diagUnitary u)) ξ n =
          podlesPiBs q ξ n) := by
  have hu' : conj (toC u) * toC u = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← cNormSq_eq, hu]; simp
  have hu0 : toC u ≠ 0 := by intro h; rw [h] at hu'; simp at hu'
  have hinv : conj (toC u) = (toC u)⁻¹ := eq_inv_of_mul_eq_one_left hu'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N ξ η
    apply eq_of_toC
    rw [toC_innerN, toC_innerN]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [diagUnitary, toC_cMul, toC_cPow, map_mul, map_pow, hinv]
    have hp : (toC u)⁻¹ ^ n * toC u ^ n = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    linear_combination (conj (toC (ξ n)) * toC (η n)) * hp
  · intro ξ n
    apply eq_of_toC
    simp only [diagUnitary, toC_cMul, toC_cPow, toC_cConj, hinv]
    have hp : (toC u)⁻¹ ^ n * toC u ^ n = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    linear_combination toC (ξ n) * hp
  · intro ξ n
    apply eq_of_toC
    simp [diagUnitary, opComp, podlesA, podlesPiA, suq2Gamma, suq2GammaStar, hinv]
    field_simp
  · intro ξ n
    apply eq_of_toC
    simp [diagUnitary, opComp, podlesB, podlesPiB, suq2Alpha, suq2GammaStar, hinv]
    field_simp
    ring
  · intro ξ n
    cases n with
    | zero =>
      apply eq_of_toC
      simp [diagUnitary, opComp, podlesBs, podlesPiBs, suq2Gamma, suq2AlphaStar]
    | succ m =>
      apply eq_of_toC
      simp [diagUnitary, opComp, podlesBs, podlesPiBs, suq2Gamma, suq2AlphaStar, hinv]
      field_simp
      ring

theorem part2e (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (T : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)) (hT : IsLinearOp T)
    (h1 : ∀ ξ n, opComp T (podlesPiA q) ξ n = opComp (podlesPiA q) T ξ n)
    (h2 : ∀ ξ n, opComp T (podlesPiBs q) ξ n = opComp (podlesPiBs q) T ξ n) :
    ∃ lam : Real × Real, ∀ k n, T (basisE k) n = cMul lam (basisE k n) := by
  refine schur_gen T (podlesPiA q) (podlesPiBs q) (fun m => (q : ℂ) ^ (2 * m))
    (fun m => (q : ℂ) ^ (m + 1) * (Real.sqrt (1 - q ^ (2 * (m + 1))) : ℂ)) hT ?_ ?_ ?_ ?_ ?_ h1 h2
  · intro ξ m; exact piA_apply q ξ m
  · intro a b hab
    have : (q : ℂ) ^ (2 * a) = (q : ℂ) ^ (2 * b) := hab
    have h' : q ^ (2 * a) = q ^ (2 * b) := by exact_mod_cast this
    have := qpow_inj q hq0 hq1 h'
    omega
  · intro ξ; simp [podlesPiBs, podlesBs, opComp, suq2Gamma, suq2AlphaStar]
  · intro ξ m; simp [podlesPiBs, podlesBs, opComp, suq2Gamma, suq2AlphaStar]; ring
  · intro m
    apply mul_ne_zero
    · exact pow_ne_zero _ (by exact_mod_cast hq0.ne')
    · exact_mod_cast (sqrt_pos' q hq0 hq1 m).ne'

theorem part2 (q : Real) (hq0 : 0 < q) (hq1 : q < 1) :
      (∀ α αs γ γs, IsSUq2Rep q α αs γ γs →
        IsPodlesRep q (podlesA γ γs) (podlesB α γs) (podlesBs αs γ)) ∧
      (∀ A B : Real × Real, IsPodlesChar q A B ↔ A = cZero ∧ B = cZero) ∧
      IsPodlesRep q (podlesPiA q) (podlesPiB q) (podlesPiBs q) ∧
      (∀ u : Real × Real, cNormSq u = 1 →
        (∀ N ξ η, innerN N (diagUnitary u ξ) (diagUnitary u η) = innerN N ξ η) ∧
        (∀ ξ n, diagUnitary (cConj u) (diagUnitary u ξ) n = ξ n) ∧
        (∀ ξ n, opComp (diagUnitary (cConj u))
            (opComp (podlesA (suq2Gamma q u) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
          podlesPiA q ξ n) ∧
        (∀ ξ n, opComp (diagUnitary (cConj u))
            (opComp (podlesB (suq2Alpha q) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
          podlesPiB q ξ n) ∧
        (∀ ξ n, opComp (diagUnitary (cConj u))
            (opComp (podlesBs (suq2AlphaStar q) (suq2Gamma q u)) (diagUnitary u)) ξ n =
          podlesPiBs q ξ n)) ∧
      (∀ T : (Nat → Real × Real) → (Nat → Real × Real),
        IsLinearOp T →
        (∀ ξ n, opComp T (podlesPiA q) ξ n = opComp (podlesPiA q) T ξ n) →
        (∀ ξ n, opComp T (podlesPiBs q) ξ n = opComp (podlesPiBs q) T ξ n) →
        ∃ lam : Real × Real, ∀ k n, T (basisE k) n = cMul lam (basisE k n)) :=
  ⟨part2a q, part2b q hq0 hq1,
    part2a q _ _ _ _ (part1b q hq0 hq1 cOne (by simp [cNormSq, cOne])),
    fun u hu => part2d q u hu, part2e q hq0 hq1⟩

end OMA.X159949

namespace OMA.X159949

open OMA.S_mo_159949

theorem vecState_diag (N : ℕ) (v : ℕ → ℝ × ℝ) (T : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)) (f : ℕ → ℝ)
    (hT : ∀ m, toC (T v m) = (f m : ℂ) * toC (v m)) :
    toC (vecState N v T) = ((∑ n ∈ Finset.range N, Complex.normSq (toC (v n)) * f n : ℝ) : ℂ) := by
  rw [vecState, toC_innerN]
  push_cast
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [hT, Complex.normSq_eq_conj_mul_self]
  ring

theorem vecState_diag_re (N : ℕ) (v : ℕ → ℝ × ℝ) (T : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)) (f : ℕ → ℝ)
    (hT : ∀ m, toC (T v m) = (f m : ℂ) * toC (v m)) :
    (vecState N v T).1 = ∑ n ∈ Finset.range N, Complex.normSq (toC (v n)) * f n := by
  rw [fst_eq, vecState_diag N v T f hT, Complex.ofReal_re]

theorem part3a (q : Real) (hq0 : 0 < q) (hq1 : q < 1) (N : Nat) (v : Nat → Real × Real)
    (hsupp : HasSupport N v) (hn : normSqN N v = 1) :
        vecState N v opId = cOne ∧
        (∀ k : Nat, vecState N v (opPow (podlesPiA q) k) =
          cOfReal (rSum N (fun n => cNormSq (v n) * (q ^ (2 * n)) ^ k))) ∧
        (0 ≤ (vecState N v (podlesPiA q)).1 ∧ (vecState N v (podlesPiA q)).1 ≤ 1) ∧
        (∀ k : Nat, (vecState N v (opPow (podlesPiA q) (k + 1))).1 ≤
          (vecState N v (opPow (podlesPiA q) k)).1) ∧
        cNormSq (vecState N v (podlesPiB q)) ≤
          (vecState N v (podlesPiA q)).1 -
            (vecState N v (opComp (podlesPiA q) (podlesPiA q))).1 := by
  have hv1 : ∑ n ∈ Finset.range N, Complex.normSq (toC (v n)) = 1 := by
    rw [← hn, normSqN, rSum_eq]
    exact Finset.sum_congr rfl (fun n _ => (cNormSq_eq _).symm)
  have hAk : ∀ k m, toC (opPow (podlesPiA q) k v m) = (((q ^ (2 * m)) ^ k : ℝ) : ℂ) * toC (v m) := by
    intro k m; rw [opPow_piA]; push_cast; ring
  have hA : ∀ m, toC (podlesPiA q v m) = ((q ^ (2 * m) : ℝ) : ℂ) * toC (v m) := by
    intro m; rw [piA_apply]; push_cast; ring
  have hAA : ∀ m, toC (opComp (podlesPiA q) (podlesPiA q) v m) =
      ((q ^ (2 * m) * q ^ (2 * m) : ℝ) : ℂ) * toC (v m) := by
    intro m; show toC (podlesPiA q (podlesPiA q v) m) = _
    rw [piA_apply, piA_apply]; push_cast; ring
  have hq2 : ∀ m : ℕ, q ^ (2 * m) ≤ 1 := fun m => pow_le_one₀ hq0.le hq1.le
  have hq2' : ∀ m : ℕ, 0 ≤ q ^ (2 * m) := fun m => pow_nonneg hq0.le _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply eq_of_toC
    rw [vecState_diag N v opId (fun _ => 1) (fun m => by simp [opId])]
    simp [hv1]
  · intro k
    apply eq_of_toC
    rw [vecState_diag N v _ _ (hAk k), toC_cOfReal, rSum_eq]
    simp only [cNormSq_eq]
  · rw [vecState_diag_re N v _ _ hA]
    constructor
    · exact Finset.sum_nonneg (fun n _ => mul_nonneg (Complex.normSq_nonneg _) (hq2' n))
    · rw [← hv1]
      exact Finset.sum_le_sum (fun n _ => mul_le_of_le_one_right (Complex.normSq_nonneg _) (hq2 n))
  · intro k
    rw [vecState_diag_re N v _ _ (hAk (k + 1)), vecState_diag_re N v _ _ (hAk k)]
    refine Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _))
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (hq2' n) _) (hq2 n)
  · rw [vecState_diag_re N v _ _ hA, vecState_diag_re N v _ _ hAA, ← Finset.sum_sub_distrib]
    set c : ℕ → ℝ := fun n => Real.sqrt (1 - q ^ (2 * (n + 1)))
    have hc2 : ∀ n, c n ^ 2 = 1 - q ^ (2 * (n + 1)) := by
      intro n; simp only [c]
      rw [Real.sq_sqrt]
      have := pow_le_one₀ hq0.le hq1.le (n := 2 * (n + 1)); linarith
    have hc0 : ∀ n, 0 ≤ c n := fun n => Real.sqrt_nonneg _
    have hB : toC (vecState N v (podlesPiB q)) =
        ∑ n ∈ Finset.range N, conj (toC (v n)) * (((c n * q ^ (n + 1)) : ℝ) * toC (v (n + 1))) := by
      rw [vecState, toC_innerN]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      simp only [podlesPiB, podlesB, opComp, suq2Alpha, suq2GammaStar, c, toC_cSmul, toC_cMul,
        toC_cConj, toC_cOne, map_one]
      push_cast
      ring
    set a : ℕ → ℝ := fun n => ‖toC (v n)‖
    set b : ℕ → ℝ := fun n => c n * q ^ (n + 1) * ‖toC (v (n + 1))‖
    have h1 : ‖toC (vecState N v (podlesPiB q))‖ ≤ ∑ n ∈ Finset.range N, a n * b n := by
      rw [hB]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun n _ => ?_)))
      simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, a, b]
      rw [abs_of_nonneg (hc0 n), abs_of_nonneg (pow_nonneg hq0.le _)]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
    have ha2 : ∑ n ∈ Finset.range N, a n ^ 2 = 1 := by
      rw [← hv1]
      exact Finset.sum_congr rfl (fun n _ => by simp only [a]; rw [Complex.normSq_eq_norm_sq])
    set g : ℕ → ℝ := fun m => Complex.normSq (toC (v m)) * q ^ (2 * m) -
      Complex.normSq (toC (v m)) * (q ^ (2 * m) * q ^ (2 * m))
    have hb2 : ∑ n ∈ Finset.range N, b n ^ 2 = ∑ n ∈ Finset.range N, g (n + 1) := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      simp only [b, g]
      rw [mul_pow, mul_pow, hc2, Complex.normSq_eq_norm_sq]
      ring
    have hshift : ∑ n ∈ Finset.range N, g (n + 1) = ∑ m ∈ Finset.range N, g m := by
      have e := Finset.sum_range_succ' g N
      rw [Finset.sum_range_succ] at e
      have g0 : g 0 = 0 := by simp [g]
      have gN : g N = 0 := by simp [g, hsupp N le_rfl]
      rw [g0, gN] at e
      linarith
    have hnn : 0 ≤ ‖toC (vecState N v (podlesPiB q))‖ := norm_nonneg _
    rw [cNormSq_eq, Complex.normSq_eq_norm_sq]
    calc ‖toC (vecState N v (podlesPiB q))‖ ^ 2 ≤ (∑ n ∈ Finset.range N, a n * b n) ^ 2 :=
          pow_le_pow_left₀ hnn h1 2
      _ ≤ _ := h2
      _ = ∑ m ∈ Finset.range N, g m := by rw [ha2, one_mul, hb2, hshift]

theorem rank1 (N : ℕ) (v a b : ℕ → ℝ × ℝ) :
    toC (vecState N v (rankOneOp N a b)) =
      (∑ m ∈ Finset.range N, conj (toC (b m)) * toC (v m)) *
      ∑ n ∈ Finset.range N, conj (toC (v n)) * toC (a n) := by
  rw [vecState, toC_innerN, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [rankOneOp, toC_cMul, toC_innerN]
  ring

theorem basis_supp (N k : ℕ) (hk : k < N) : HasSupport N (basisE k) := by
  intro n hn; simp [basisE]; omega

theorem part3b (N : Nat) (v w : Nat → Real × Real)
    (hv : HasSupport N v) (hw : HasSupport N w) (hv1 : normSqN N v = 1)
    (_hw1 : normSqN N w = 1) :
      ((∀ a b, HasSupport N a → HasSupport N b →
          vecState N v (rankOneOp N a b) = vecState N w (rankOneOp N a b)) ↔
        (∃ ζ : Real × Real, cNormSq ζ = 1 ∧ ∀ n, w n = cMul ζ (v n))) := by
  constructor
  · intro h
    have key : ∀ n m, n < N → m < N →
        toC (v n) * conj (toC (v m)) = toC (w n) * conj (toC (w m)) := by
      intro n m hn hm
      have := congrArg toC (h (basisE m) (basisE n) (basis_supp N m hm) (basis_supp N n hn))
      rw [rank1, rank1] at this
      have s1 : ∀ x : ℕ → ℝ × ℝ, ∑ j ∈ Finset.range N, conj (toC (basisE n j)) * toC (x j)
          = toC (x n) := by
        intro x
        rw [Finset.sum_eq_single n]
        · simp
        · intro j _ hj; simp [hj]
        · intro h'; exact absurd (Finset.mem_range.2 hn) h'
      have s2 : ∀ x : ℕ → ℝ × ℝ, ∑ j ∈ Finset.range N, conj (toC (x j)) * toC (basisE m j)
          = conj (toC (x m)) := by
        intro x
        rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hj; simp [hj]
        · intro h'; exact absurd (Finset.mem_range.2 hm) h'
      rw [s1, s1, s2, s2] at this
      exact this
    obtain ⟨m, hm, hvm⟩ : ∃ m, m < N ∧ toC (v m) ≠ 0 := by
      by_contra hc
      push Not at hc
      have : normSqN N v = 0 := by
        rw [normSqN, rSum_eq]
        exact Finset.sum_eq_zero (fun n hn => by
          rw [cNormSq_eq, hc n (Finset.mem_range.1 hn)]; simp)
      linarith
    have kmm := key m m hm hm
    have hwm : toC (w m) ≠ 0 := by
      intro h0; rw [h0] at kmm; simp at kmm
      exact hvm kmm
    have hcw : conj (toC (w m)) ≠ 0 := by simpa using hwm
    refine ⟨ofC (conj (toC (v m)) / conj (toC (w m))), ?_, ?_⟩
    · rw [cNormSq_eq, toC_ofC, map_div₀, Complex.normSq_conj, Complex.normSq_conj]
      have : Complex.normSq (toC (v m)) = Complex.normSq (toC (w m)) := by
        have := congrArg Complex.re kmm
        rw [Complex.mul_conj, Complex.mul_conj] at this
        simpa using this
      rw [this, div_self]
      simpa using hwm
    · intro n
      by_cases hn : n < N
      · apply eq_of_toC
        rw [toC_cMul, toC_ofC]
        field_simp
        linear_combination (key n m hn hm).symm
      · rw [hw n (by omega), hv n (by omega)]
        apply eq_of_toC; simp
  · rintro ⟨ζ, hζ, hwz⟩ a b _ _
    have hz : conj (toC ζ) * toC ζ = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, ← cNormSq_eq, hζ]; simp
    apply eq_of_toC
    rw [rank1, rank1]
    simp only [hwz, toC_cMul, map_mul]
    have e1 : ∑ m ∈ Finset.range N, conj (toC (b m)) * (toC ζ * toC (v m)) =
        toC ζ * ∑ m ∈ Finset.range N, conj (toC (b m)) * toC (v m) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    have e2 : ∑ n ∈ Finset.range N, conj (toC ζ) * conj (toC (v n)) * toC (a n) =
        conj (toC ζ) * ∑ n ∈ Finset.range N, conj (toC (v n)) * toC (a n) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e1, e2]
    linear_combination (-(∑ m ∈ Finset.range N, conj (toC (b m)) * toC (v m)) *
      ∑ n ∈ Finset.range N, conj (toC (v n)) * toC (a n)) * hz

end OMA.X159949

namespace OMA.X159949

open OMA.S_mo_159949

def ofM (M : ℕ → ℕ → ℂ) : ℕ → ℕ → ℝ × ℝ := fun i j => ofC (M i j)

@[simp] theorem toC_ofM (M : ℕ → ℕ → ℂ) (i j : ℕ) : toC (ofM M i j) = M i j := toC_ofC _

theorem toC_matMul (N : ℕ) (X Y : ℕ → ℕ → ℝ × ℝ) (i j : ℕ) :
    toC (matMul N X Y i j) = ∑ k ∈ Finset.range N, toC (X i k) * toC (Y k j) := by
  simp [matMul]

theorem matStar_matStar (X : ℕ → ℕ → ℝ × ℝ) : matStar (matStar X) = X := by
  funext i j; apply eq_of_toC; simp [matStar]

theorem toC_matVecState (N : ℕ) (v : ℕ → ℝ × ℝ) (X : ℕ → ℕ → ℝ × ℝ) :
    toC (matVecState N v X) = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      conj (toC (v i)) * (toC (X i j) * toC (v j)) := by
  simp [matVecState]

section ms
variable {N : ℕ} {φ : (ℕ → ℕ → ℝ × ℝ) → ℝ × ℝ}

theorem ms_congr (hφ : IsMatState N φ) {X Y : ℕ → ℕ → ℝ × ℝ}
    (h : ∀ i j, i < N → j < N → toC (X i j) = toC (Y i j)) : φ X = φ Y :=
  hφ.1 X Y (fun i j hi hj => eq_of_toC (h i j hi hj))

theorem ms_add (hφ : IsMatState N φ) (X Y : ℕ → ℕ → ℝ × ℝ) :
    toC (φ (matAdd X Y)) = toC (φ X) + toC (φ Y) := by rw [hφ.2.1]; simp

theorem ms_smul (hφ : IsMatState N φ) (c : ℝ × ℝ) (X : ℕ → ℕ → ℝ × ℝ) :
    toC (φ (matSmul c X)) = toC c * toC (φ X) := by rw [hφ.2.2.1]; simp

/-- Cauchy–Schwarz type vanishing. -/
theorem ms_cs (hφ : IsMatState N φ) (Y : ℕ → ℕ → ℝ × ℝ)
    (hY : toC (φ (matMul N (matStar Y) Y)) = 0) (Z : ℕ → ℕ → ℝ × ℝ) :
    toC (φ (matMul N (matStar Y) Z)) = 0 ∧ toC (φ (matMul N (matStar Z) Y)) = 0 := by
  have expand : ∀ t : ℝ × ℝ, toC (φ (matMul N (matStar (matAdd Y (matSmul t Z)))
      (matAdd Y (matSmul t Z)))) =
      toC (φ (matMul N (matStar Y) Y)) + toC t * toC (φ (matMul N (matStar Y) Z)) +
      conj (toC t) * toC (φ (matMul N (matStar Z) Y)) +
      conj (toC t) * toC t * toC (φ (matMul N (matStar Z) Z)) := by
    intro t
    have e : matMul N (matStar (matAdd Y (matSmul t Z))) (matAdd Y (matSmul t Z)) =
        matAdd (matAdd (matMul N (matStar Y) Y) (matSmul t (matMul N (matStar Y) Z)))
          (matAdd (matSmul (cConj t) (matMul N (matStar Z) Y))
            (matSmul (cMul (cConj t) t) (matMul N (matStar Z) Z))) := by
      funext i j; apply eq_of_toC
      simp only [toC_matMul, matAdd, matSmul, matStar, toC_cAdd, toC_cMul, toC_cConj, map_add,
        map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [e, ms_add hφ, ms_add hφ, ms_add hφ, ms_smul hφ, ms_smul hφ, ms_smul hφ]
    simp only [toC_cMul, toC_cConj]
    ring
  set a := toC (φ (matMul N (matStar Y) Z))
  set b := toC (φ (matMul N (matStar Z) Y))
  set c := toC (φ (matMul N (matStar Z) Z))
  have hc0 : 0 ≤ c.re := (hφ.2.2.2.2 Z).1
  have hc1 : c.im = 0 := (hφ.2.2.2.2 Z).2
  have pos : ∀ t : ℝ × ℝ, 0 ≤ (toC t * a + conj (toC t) * b + conj (toC t) * toC t * c).re ∧
      (toC t * a + conj (toC t) * b + conj (toC t) * toC t * c).im = 0 := by
    intro t
    have h := hφ.2.2.2.2 (matAdd Y (matSmul t Z))
    rw [fst_eq, expand, hY] at h
    have h2 := h.2
    rw [show (φ (matMul N (matStar (matAdd Y (matSmul t Z))) (matAdd Y (matSmul t Z)))).2 =
      (toC (φ (matMul N (matStar (matAdd Y (matSmul t Z))) (matAdd Y (matSmul t Z))))).im
      from rfl, expand, hY] at h2
    simp only [zero_add] at h h2
    exact ⟨h.1, h2⟩
  have quad : ∀ r : ℝ, (∀ s : ℝ, 0 ≤ s * r + s * s * c.re) → r = 0 := by
    intro r h
    by_contra hr
    have hc1' : 0 < c.re + 1 := by linarith
    have h0 := h (-r / (c.re + 1))
    have key : (-r / (c.re + 1)) * r + (-r / (c.re + 1)) * (-r / (c.re + 1)) * c.re
        = -(r * r) / ((c.re + 1) * (c.re + 1)) := by
      field_simp; ring
    rw [key] at h0
    have hrr : 0 < r * r := mul_self_pos.2 hr
    have hneg := div_neg_of_neg_of_pos (neg_neg_of_pos hrr) (mul_pos hc1' hc1')
    linarith
  have real_t : ∀ s : ℝ, 0 ≤ s * (a + b).re + s * s * c.re ∧ s * (a + b).im = 0 := by
    intro s
    have h := pos (ofC (s : ℂ))
    simp only [toC_ofC, Complex.conj_ofReal] at h
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, hc1] at h
    simp only [Complex.add_re, Complex.add_im]
    refine ⟨by ring_nf; ring_nf at h; linarith [h.1], by ring_nf; ring_nf at h; linarith [h.2]⟩
  have im_t : ∀ s : ℝ, 0 ≤ s * (-(a - b).im) + s * s * c.re ∧ s * (a - b).re = 0 := by
    intro s
    have h := pos (ofC ((s : ℂ) * Complex.I))
    simp only [toC_ofC, map_mul, Complex.conj_ofReal, Complex.conj_I] at h
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, hc1] at h
    simp only [Complex.sub_re, Complex.sub_im]
    refine ⟨by ring_nf; ring_nf at h; linarith [h.1], by ring_nf; ring_nf at h; linarith [h.2]⟩
  have r1 : (a + b).re = 0 := quad _ (fun s => (real_t s).1)
  have r2 : (a - b).im = 0 := neg_eq_zero.mp (quad _ (fun s => (im_t s).1))
  have r3 : (a + b).im = 0 := by have := (real_t 1).2; linarith
  have r4 : (a - b).re = 0 := by have := (im_t 1).2; linarith
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im] at r1 r2 r3 r4
  exact ⟨Complex.ext (by simp; linarith) (by simp; linarith),
    Complex.ext (by simp; linarith) (by simp; linarith)⟩

end ms

theorem part4b (N : Nat) (v : Nat → Real × Real) (hv : normSqN N v = 1) :
      IsMatState N (matVecState N v) ∧
      (∀ (φ₁ φ₂ : (Nat → Nat → Real × Real) → Real × Real) (lam : Real),
        IsMatState N φ₁ → IsMatState N φ₂ → 0 < lam → lam < 1 →
        (∀ X, matVecState N v X = cAdd (cSmul lam (φ₁ X)) (cSmul (1 - lam) (φ₂ X))) →
        (∀ X, φ₁ X = matVecState N v X) ∧ (∀ X, φ₂ X = matVecState N v X)) := by
  have hv1 : ∑ n ∈ Finset.range N, conj (toC (v n)) * toC (v n) = 1 := by
    have : ∑ n ∈ Finset.range N, Complex.normSq (toC (v n)) = 1 := by
      rw [← hv, normSqN, rSum_eq]
      exact Finset.sum_congr rfl (fun n _ => (cNormSq_eq _).symm)
    rw [← Complex.ofReal_one, ← this]; push_cast
    exact Finset.sum_congr rfl (fun n _ => (Complex.normSq_eq_conj_mul_self).symm)
  have hω : IsMatState N (matVecState N v) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X Y h
      apply eq_of_toC
      rw [toC_matVecState, toC_matVecState]
      refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
      rw [h i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)]
    · intro X Y
      apply eq_of_toC
      rw [toC_cAdd, toC_matVecState, toC_matVecState, toC_matVecState, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [matAdd]; ring
    · intro c X
      apply eq_of_toC
      rw [toC_cMul, toC_matVecState, toC_matVecState, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [matSmul]; ring
    · apply eq_of_toC
      rw [toC_matVecState, toC_cOne, ← hv1]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.sum_eq_single i]
      · simp [matId]
      · intro j _ hj; simp [matId, Ne.symm hj]
      · intro h; exact absurd hi h
    · intro X
      have e : toC (matVecState N v (matMul N (matStar X) X)) =
          ((∑ k ∈ Finset.range N, Complex.normSq
            (∑ j ∈ Finset.range N, toC (X k j) * toC (v j)) : ℝ) : ℂ) := by
        rw [toC_matVecState]
        push_cast
        simp only [Complex.normSq_eq_conj_mul_self, map_sum, map_mul, Finset.sum_mul,
          Finset.mul_sum, toC_matMul, matStar, toC_cConj]
        conv_rhs => arg 2; ext k; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
      have e1 := congrArg Complex.re e
      have e2 := congrArg Complex.im e
      simp only [Complex.ofReal_re, Complex.ofReal_im, toC_re, toC_im] at e1 e2
      exact ⟨e1 ▸ Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _), e2⟩
  refine ⟨hω, ?_⟩
  intro φ₁ φ₂ lam h1 h2 hl0 hl1 hc
  set w : ℕ → ℂ := fun i => toC (v i)
  set P := ofM (fun i j => w i * conj (w j))
  set Y := ofM (fun i j => (if i = j then 1 else 0) - w i * conj (w j))
  have hYs : matStar Y = Y := by
    funext i j; apply eq_of_toC
    simp only [matStar, toC_cConj, Y, toC_ofM, map_sub, map_mul, Complex.conj_conj]
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h, Ne.symm h]; ring
  have hYY : ∀ i j, i < N → j < N → toC (matMul N (matStar Y) Y i j) = toC (Y i j) := by
    intro i j hi hj
    rw [hYs, toC_matMul]
    simp only [Y, toC_ofM]
    have : ∀ k, ((if i = k then (1 : ℂ) else 0) - w i * conj (w k)) *
        ((if k = j then 1 else 0) - w k * conj (w j)) =
        (if i = k then (if k = j then 1 else 0) else 0) - (if i = k then w k * conj (w j) else 0)
        - (if k = j then w i * conj (w k) else 0) + w i * conj (w j) * (conj (w k) * w k) := by
      intro k; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_range, hi, hj, if_true]
    rw [hv1]
    split_ifs with h
    · subst h; ring
    · ring
  have hωY : toC (matVecState N v Y) = 0 := by
    rw [toC_matVecState]
    simp only [Y, toC_ofM]
    have : ∀ i j, conj (toC (v i)) * (((if i = j then (1 : ℂ) else 0) - w i * conj (w j)) *
        toC (v j)) = (if i = j then conj (w i) * w j else 0) -
          (conj (w i) * w i) * (conj (w j) * w j) := by
      intro i j; split_ifs <;> simp [w] <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_range,
      ← Finset.sum_mul, ← Finset.mul_sum]
    have hv1' : ∑ n ∈ Finset.range N, conj (w n) * w n = 1 := hv1
    rw [Finset.sum_congr rfl (fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]), hv1']
    simp
  have hωYY : toC (matVecState N v (matMul N (matStar Y) Y)) = 0 := by
    rw [ms_congr hω hYY]; exact hωY
  have zz : toC (φ₁ (matMul N (matStar Y) Y)) = 0 ∧ toC (φ₂ (matMul N (matStar Y) Y)) = 0 := by
    have e := hωYY
    rw [hc, toC_cAdd, toC_cSmul, toC_cSmul] at e
    have er := congrArg Complex.re e
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, toC_re, Complex.zero_re] at er
    have p1 := (h1.2.2.2.2 Y)
    have p2 := (h2.2.2.2.2 Y)
    have z1 : (φ₁ (matMul N (matStar Y) Y)).1 = 0 := by nlinarith [p1.1, p2.1]
    have z2 : (φ₂ (matMul N (matStar Y) Y)).1 = 0 := by nlinarith [p1.1, p2.1]
    exact ⟨Complex.ext (by simpa using z1) (by simpa using p1.2),
      Complex.ext (by simpa using z2) (by simpa using p2.2)⟩
  have gen : ∀ φ, IsMatState N φ → toC (φ (matMul N (matStar Y) Y)) = 0 →
      ∀ X, φ X = matVecState N v X := by
    intro φ hφ hz X
    have L : ∀ Z, toC (φ (matMul N Y Z)) = 0 := by
      intro Z; have := (ms_cs hφ Y hz Z).1; rwa [hYs] at this
    have R : ∀ Z, toC (φ (matMul N Z Y)) = 0 := by
      intro Z; have := (ms_cs hφ Y hz (matStar Z)).2; rwa [matStar_matStar] at this
    have hPY : ∀ i j, toC (P i j) + toC (Y i j) = if i = j then 1 else 0 := by
      intro i j; simp [P, Y]
    -- φ X = φ (P X)
    have s1 : φ X = φ (matAdd (matMul N P X) (matMul N Y X)) := by
      apply ms_congr hφ
      intro i j hi _
      simp only [matAdd, toC_cAdd, toC_matMul, ← Finset.sum_add_distrib, ← add_mul, hPY]
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk])
        (fun h => absurd (Finset.mem_range.2 hi) h)]
      simp
    have s2 : φ (matMul N P X) =
        φ (matAdd (matMul N (matMul N P X) P) (matMul N (matMul N P X) Y)) := by
      apply ms_congr hφ
      intro i j _ hj
      simp only [matAdd, toC_cAdd, toC_matMul, ← Finset.sum_add_distrib, ← mul_add, hPY]
      simp only [← toC_matMul]
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk])
        (fun h => absurd (Finset.mem_range.2 hj) h)]
      simp
    have s3 : φ (matMul N (matMul N P X) P) = φ (matSmul (matVecState N v X) P) := by
      apply ms_congr hφ
      intro i j _ _
      simp only [matSmul, toC_cMul, toC_matMul, toC_matVecState, P, toC_ofM, w]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      ring
    have hφY : toC (φ Y) = 0 := by
      have : φ Y = φ (matMul N Y matId) := by
        apply ms_congr hφ
        intro i j _ hj
        rw [toC_matMul]
        simp only [matId]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_range.2 hj) h
      rw [this]; exact L _
    have hφP : toC (φ P) = 1 := by
      have : φ matId = φ (matAdd P Y) := by
        apply ms_congr hφ
        intro i j _ _
        simp only [matAdd, toC_cAdd, hPY, matId]
        split_ifs <;> simp
      have h1' := congrArg toC this
      rw [hφ.2.2.2.1, ms_add hφ, hφY, toC_cOne, add_zero] at h1'
      exact h1'.symm
    apply eq_of_toC
    rw [s1, ms_add hφ, L, add_zero, s2, ms_add hφ, R, add_zero, s3, ms_smul hφ, hφP, mul_one]
  exact ⟨gen φ₁ h1 zz.1, gen φ₂ h2 zz.2⟩

end OMA.X159949

namespace OMA.X159949

open OMA.S_mo_159949

theorem solution' : type_of% @OMA.S_mo_159949.main :=
  ⟨fun q h0 h1 => ⟨fun α γ => part1a q h0 h1 α γ, fun u hu => part1b q h0 h1 u hu,
      fun u hu T hT ha hb => part1c q h0 h1 u hu T hT ha hb,
      fun u v hu hv huv T hT ha hb => part1d q h0 h1 u v hu hv huv T hT ha hb⟩,
    part2,
    fun q h0 h1 N v hs hn => part3a q h0 h1 N v hs hn,
    fun N v w hv hw h1 h2 => part3b N v w hv hw h1 h2,
    fun {R} => @part4a R,
    part4b,
    part5⟩

end OMA.X159949

theorem OMA.solution : type_of% @OMA.S_mo_159949.main := OMA.X159949.solution'
