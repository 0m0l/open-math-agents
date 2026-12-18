import OMAStatements.S_mo_364116

/-!
# Proof for mo-364116: for r = 5 the cyclotomic v_n is infinite

Plan: work in Z[ζ₅], whose real elements are A + Bφ (φ the golden ratio). For a natural
number N ≥ 2 we show τ(N) = N, and every nonzero real d has τ(d)² ≥ |N(d)| / 5. For
X = 20K² the numbers (X!/N(e)) · ē, with e = a + bφ, 3K ≤ a ≤ 4K, 1 ≤ b ≤ K, are K(K + 1)
pairwise non-associate divisors of X!, each with τ ≥ X!/(10K). Hence σ(X!) ≥ K · X!/10 while
log log X! grows only like log K, so u(X!) is unbounded.
-/

namespace Mo364116

open OMA.S_mo_364116 Real
open scoped goldenRatio

/-! ## Numbers `A + Bφ` with integer `A, B` -/

/-- `A + Bφ`. -/
noncomputable def val (A B : ℤ) : ℝ := A + B * φ
/-- The conjugate `A + Bψ`. -/
noncomputable def cnj (A B : ℤ) : ℝ := A + B * ψ
/-- The norm `(A + Bφ)(A + Bψ)`. -/
def nrm (A B : ℤ) : ℤ := A ^ 2 + A * B - B ^ 2
/-- `(A + Bφ)² + (A + Bψ)²`. -/
def qf (A B : ℤ) : ℤ := 2 * A ^ 2 + 2 * A * B + 3 * B ^ 2

lemma val_mul_cnj (A B : ℤ) : val A B * cnj A B = nrm A B := by
  unfold val cnj nrm; push_cast
  linear_combination (A * B : ℝ) * goldenRatio_add_goldenConj + (B : ℝ) ^ 2 * goldenRatio_mul_goldenConj

lemma val_sq_add_cnj_sq (A B : ℤ) : val A B ^ 2 + cnj A B ^ 2 = qf A B := by
  unfold val cnj qf; push_cast
  linear_combination (2 * A * B + B ^ 2 : ℝ) * goldenRatio_add_goldenConj +
    (B : ℝ) ^ 2 * goldenRatio_sq + (B : ℝ) ^ 2 * goldenConj_sq

lemma val_sub_cnj_sq (A B : ℤ) : (val A B - cnj A B) ^ 2 = 5 * (B : ℝ) ^ 2 := by
  unfold val cnj
  have h5 : (φ - ψ) ^ 2 = 5 := by
    rw [goldenRatio_sub_goldenConj]; exact Real.sq_sqrt (by norm_num)
  linear_combination (B : ℝ) ^ 2 * h5

lemma val_add_cnj (A B : ℤ) : val A B + cnj A B = 2 * A + B := by
  unfold val cnj; linear_combination (B : ℝ) * goldenRatio_add_goldenConj

lemma val_inj {A B C E : ℤ} (h : val A B = val C E) : A = C ∧ B = E := by
  unfold val at h
  by_cases hB : B = E
  · subst hB; refine ⟨?_, rfl⟩; exact_mod_cast (by linarith : (A : ℝ) = C)
  · exfalso
    have hne : ((B : ℝ) - E) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hB)
    have hne' : ((B - E : ℤ) : ℝ) ≠ 0 := by push_cast; exact hne
    have : φ = ((C - A : ℤ) : ℝ) / ((B - E : ℤ) : ℝ) := by
      rw [eq_div_iff hne']; push_cast; linear_combination h
    exact (irrational_iff_ne_rational φ).mp goldenRatio_irrational (C - A) (B - E)
      (by exact_mod_cast hne') this

lemma cnj_eq_zero {A B : ℤ} (h : cnj A B = 0) : A = 0 ∧ B = 0 := by
  unfold cnj at h
  by_cases hB : B = 0
  · subst hB; refine ⟨?_, rfl⟩; exact_mod_cast (by simpa using h : (A : ℝ) = 0)
  · exfalso
    have hne : (B : ℝ) ≠ 0 := by exact_mod_cast hB
    have : ψ = ((-A : ℤ) : ℝ) / ((B : ℤ) : ℝ) := by
      rw [eq_div_iff hne]; push_cast; linear_combination h
    exact (irrational_iff_ne_rational ψ).mp goldenConj_irrational (-A) B hB this

lemma nrm_ne_zero {A B : ℤ} (h : val A B ≠ 0) : nrm A B ≠ 0 := by
  intro h0
  have := val_mul_cnj A B
  rw [h0, Int.cast_zero] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact h h1
  · obtain ⟨rfl, rfl⟩ := cnj_eq_zero h1
    exact h (by simp [val])

lemma val_mul (A B C E : ℤ) : val A B * val C E = val (A * C + B * E) (A * E + B * C + B * E) := by
  unfold val; push_cast; linear_combination (B * E : ℝ) * goldenRatio_sq

lemma cnj_mul (A B C E : ℤ) : cnj A B * cnj C E = cnj (A * C + B * E) (A * E + B * C + B * E) := by
  unfold cnj; push_cast; linear_combination (B * E : ℝ) * goldenConj_sq

lemma nrm_mul (A B C E : ℤ) :
    nrm (A * C + B * E) (A * E + B * C + B * E) = nrm A B * nrm C E := by
  unfold nrm; ring

lemma cnj_mul_of_val {A B C E F G : ℤ} (h : val A B * val C E = val F G) :
    cnj A B * cnj C E = cnj F G := by
  rw [val_mul] at h
  obtain ⟨rfl, rfl⟩ := val_inj h
  exact cnj_mul A B C E

lemma nrm_mul_of_val {A B C E F G : ℤ} (h : val A B * val C E = val F G) :
    nrm A B * nrm C E = nrm F G := by
  rw [val_mul] at h
  obtain ⟨rfl, rfl⟩ := val_inj h
  exact (nrm_mul A B C E).symm

lemma qf_eq_sq_add_nrm (A B : ℤ) : qf A B = 5 * B ^ 2 + 2 * nrm A B := by
  unfold qf nrm; ring

lemma qf_eq_sq_sub_nrm (A B : ℤ) : qf A B = (2 * A + B) ^ 2 - 2 * nrm A B := by
  unfold qf nrm; ring

lemma val_zero_one : val 0 1 = φ := by simp [val]
lemma val_one_zero : val 1 0 = 1 := by simp [val]
lemma val_nat (N : ℕ) : val N 0 = N := by simp [val]

/-! ## The fifth root of unity -/

lemma zeta_pow (k : ℕ) : zeta 5 ^ k = Complex.exp (↑(2 * π / 5 * k) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma zeta_pow_five : zeta 5 ^ 5 = 1 := by
  rw [zeta_pow]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast; ring

lemma sin_pi_div_five_pos : 0 < Real.sin (π / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma cos_pi_div_five' : Real.cos (π / 5) = φ / 2 := by
  rw [Real.cos_pi_div_five, Real.goldenRatio]; ring

lemma cos1 : Real.cos (2 * π / 5 * (1 : ℕ)) = -ψ / 2 := by
  have : 2 * π / 5 * ((1 : ℕ) : ℝ) = 2 * (π / 5) := by push_cast; ring
  rw [this, Real.cos_two_mul, cos_pi_div_five']
  linear_combination (1 / 2 : ℝ) * goldenRatio_sq + (1 / 2 : ℝ) * goldenRatio_add_goldenConj

lemma sin1 : Real.sin (2 * π / 5 * (1 : ℕ)) = Real.sin (π / 5) * φ := by
  have : 2 * π / 5 * ((1 : ℕ) : ℝ) = 2 * (π / 5) := by push_cast; ring
  rw [this, Real.sin_two_mul, cos_pi_div_five']; ring

lemma cos2 : Real.cos (2 * π / 5 * (2 : ℕ)) = -φ / 2 := by
  have : 2 * π / 5 * ((2 : ℕ) : ℝ) = π - π / 5 := by push_cast; ring
  rw [this, Real.cos_pi_sub, cos_pi_div_five']; ring

lemma sin2 : Real.sin (2 * π / 5 * (2 : ℕ)) = Real.sin (π / 5) := by
  have : 2 * π / 5 * ((2 : ℕ) : ℝ) = π - π / 5 := by push_cast; ring
  rw [this, Real.sin_pi_sub]

lemma cos3 : Real.cos (2 * π / 5 * (3 : ℕ)) = -φ / 2 := by
  have : 2 * π / 5 * ((3 : ℕ) : ℝ) = π / 5 + π := by push_cast; ring
  rw [this, Real.cos_add_pi, cos_pi_div_five']; ring

lemma sin3 : Real.sin (2 * π / 5 * (3 : ℕ)) = -Real.sin (π / 5) := by
  have : 2 * π / 5 * ((3 : ℕ) : ℝ) = π / 5 + π := by push_cast; ring
  rw [this, Real.sin_add_pi]

lemma cos4 : Real.cos (2 * π / 5 * (4 : ℕ)) = -ψ / 2 := by
  have : 2 * π / 5 * ((4 : ℕ) : ℝ) = 2 * π - 2 * π / 5 * (1 : ℕ) := by push_cast; ring
  rw [this, Real.cos_two_pi_sub, cos1]

lemma sin4 : Real.sin (2 * π / 5 * (4 : ℕ)) = -(Real.sin (π / 5) * φ) := by
  have : 2 * π / 5 * ((4 : ℕ) : ℝ) = 2 * π - 2 * π / 5 * (1 : ℕ) := by push_cast; ring
  rw [this, Real.sin_two_pi_sub, sin1]

lemma sMap_coe (v : Fin 5 → ℤ) : ((sMap 5 v : cycInt 5) : ℂ) =
    v 0 + v 1 * zeta 5 ^ 1 + v 2 * zeta 5 ^ 2 + v 3 * zeta 5 ^ 3 + v 4 * zeta 5 ^ 4 := by
  simp [sMap, Fin.sum_univ_five, zetaElt]

lemma sMap_re (v : Fin 5 → ℤ) : ((sMap 5 v : cycInt 5) : ℂ).re =
    v 0 - (v 1 + v 4) * ψ / 2 - (v 2 + v 3) * φ / 2 := by
  rw [sMap_coe]
  simp only [zeta_pow, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
    cos1, cos2, cos3, cos4]
  ring

lemma sMap_im (v : Fin 5 → ℤ) : ((sMap 5 v : cycInt 5) : ℂ).im =
    Real.sin (π / 5) * ((v 1 - v 4) * φ + (v 2 - v 3)) := by
  rw [sMap_coe]
  simp only [zeta_pow, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero,
    sin1, sin2, sin3, sin4]
  ring

/-- A vector `v` gives a real number exactly when `v 1 = v 4` and `v 2 = v 3`. -/
lemma sMap_real_iff (v : Fin 5 → ℤ) :
    ((sMap 5 v : cycInt 5) : ℂ).im = 0 ↔ v 1 = v 4 ∧ v 2 = v 3 := by
  rw [sMap_im]
  constructor
  · intro h
    have h' : val (v 2 - v 3) (v 1 - v 4) = val 0 0 := by
      have := (mul_eq_zero.mp h).resolve_left sin_pi_div_five_pos.ne'
      simp only [val]; push_cast; linarith
    obtain ⟨h1, h2⟩ := val_inj h'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; ring

lemma sMap_val (v : Fin 5 → ℤ) (h : ((sMap 5 v : cycInt 5) : ℂ).im = 0) :
    ((sMap 5 v : cycInt 5) : ℂ) = (val (v 0 - v 1) (v 1 - v 2) : ℂ) := by
  obtain ⟨h1, h2⟩ := (sMap_real_iff v).mp h
  apply Complex.ext
  · rw [sMap_re, Complex.ofReal_re, val, ← h1, ← h2]; push_cast
    linear_combination (-(v 1 : ℝ)) * goldenRatio_add_goldenConj
  · rw [h, Complex.ofReal_im]

end Mo364116

namespace Mo364116

open OMA.S_mo_364116 Real
open scoped goldenRatio

/-! ## Every element of `ℤ[ζ₅]` is `s(v)` -/

/-- The value `∑ v_k ζ^k` in `ℂ`. -/
noncomputable def cv (v : Fin 5 → ℤ) : ℂ :=
  v 0 + v 1 * zeta 5 ^ 1 + v 2 * zeta 5 ^ 2 + v 3 * zeta 5 ^ 3 + v 4 * zeta 5 ^ 4

/-- Coefficients of a product. -/
def conv (v w : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![v 0 * w 0 + v 1 * w 4 + v 2 * w 3 + v 3 * w 2 + v 4 * w 1,
    v 0 * w 1 + v 1 * w 0 + v 2 * w 4 + v 3 * w 3 + v 4 * w 2,
    v 0 * w 2 + v 1 * w 1 + v 2 * w 0 + v 3 * w 4 + v 4 * w 3,
    v 0 * w 3 + v 1 * w 2 + v 2 * w 1 + v 3 * w 0 + v 4 * w 4,
    v 0 * w 4 + v 1 * w 3 + v 2 * w 2 + v 3 * w 1 + v 4 * w 0]

lemma cv_mul (v w : Fin 5 → ℤ) : cv v * cv w = cv (conv v w) := by
  have h := zeta_pow_five
  simp only [cv, conv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  push_cast
  linear_combination ((v 1 * w 4 + v 2 * w 3 + v 3 * w 2 + v 4 * w 1 : ℂ) +
    (v 2 * w 4 + v 3 * w 3 + v 4 * w 2 : ℂ) * zeta 5 + (v 3 * w 4 + v 4 * w 3 : ℂ) * zeta 5 ^ 2 +
    (v 4 * w 4 : ℂ) * zeta 5 ^ 3) * h

lemma sMap_coe_cv (v : Fin 5 → ℤ) : ((sMap 5 v : cycInt 5) : ℂ) = cv v := sMap_coe v

lemma exists_sMap (a : cycInt 5) : ∃ v, sMap 5 v = a := by
  have key : ∀ x ∈ Subring.closure ({zeta 5} : Set ℂ), ∃ v, cv v = x := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨![0, 1, 0, 0, 0], by simp [cv]⟩
    | zero => exact ⟨0, by simp [cv]⟩
    | one => exact ⟨![1, 0, 0, 0, 0], by simp [cv]⟩
    | add x y _ _ hx hy =>
      obtain ⟨v, rfl⟩ := hx; obtain ⟨w, rfl⟩ := hy
      exact ⟨v + w, by simp only [cv, Pi.add_apply]; push_cast; ring⟩
    | neg x _ hx =>
      obtain ⟨v, rfl⟩ := hx
      exact ⟨-v, by simp only [cv, Pi.neg_apply]; push_cast; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨v, rfl⟩ := hx; obtain ⟨w, rfl⟩ := hy
      exact ⟨conv v w, (cv_mul v w).symm⟩
  obtain ⟨v, hv⟩ := key a a.2
  exact ⟨v, Subtype.ext (by rw [sMap_coe_cv]; exact hv)⟩

/-! ## Real elements -/

/-- The element `A + Bφ = s(A, 0, -B, -B, 0)` of `ℤ[ζ₅]`. -/
noncomputable def elt (A B : ℤ) : cycInt 5 := sMap 5 ![A, 0, -B, -B, 0]

lemma elt_coe (A B : ℤ) : ((elt A B : cycInt 5) : ℂ) = (val A B : ℂ) := by
  have him : ((elt A B : cycInt 5) : ℂ).im = 0 := (sMap_real_iff _).mpr ⟨by simp, by simp⟩
  rw [elt, sMap_val _ him]; simp

lemma real_rep (a : cycInt 5) (ha : (a : ℂ).im = 0) : ∃ A B : ℤ, (a : ℂ) = (val A B : ℂ) := by
  obtain ⟨v, rfl⟩ := exists_sMap a
  exact ⟨_, _, sMap_val v ha⟩

lemma eq_elt (a : cycInt 5) {A B : ℤ} (h : (a : ℂ) = (val A B : ℂ)) : a = elt A B :=
  Subtype.ext (by rw [h, elt_coe])

lemma coe_mul_val {a b c : cycInt 5} {A B C E F G : ℤ} (ha : (a : ℂ) = (val A B : ℂ))
    (hb : (b : ℂ) = (val C E : ℂ)) (hc : (c : ℂ) = (val F G : ℂ)) (h : a * b = c) :
    val A B * val C E = val F G := by
  have : ((a * b : cycInt 5) : ℂ) = (c : ℂ) := by rw [h]
  rw [Subring.coe_mul, ha, hb, hc, ← Complex.ofReal_mul] at this
  exact_mod_cast this

/-- If `a` is real and nonzero and `a * u = b` is real, then `u` is real. -/
lemma unit_real {a b : cycInt 5} {u : cycInt 5} {x y : ℝ} (ha : (a : ℂ) = (x : ℂ))
    (hb : (b : ℂ) = (y : ℂ)) (hx : x ≠ 0) (h : a * u = b) : ((u : cycInt 5) : ℂ).im = 0 := by
  have : ((a * u : cycInt 5) : ℂ) = (b : ℂ) := by rw [h]
  rw [Subring.coe_mul, ha, hb] at this
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hu : ((u : cycInt 5) : ℂ) = ((y / x : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, ← this]; field_simp
  rw [hu, Complex.ofReal_im]

/-- A real unit is `A + Bφ` with norm `±1`. -/
lemma unit_rep (u : (cycInt 5)ˣ) (hu : ((u : cycInt 5) : ℂ).im = 0) :
    ∃ A B : ℤ, ((u : cycInt 5) : ℂ) = (val A B : ℂ) ∧ (nrm A B = 1 ∨ nrm A B = -1) := by
  obtain ⟨A, B, hAB⟩ := real_rep _ hu
  have hmul : ((u : cycInt 5) * ((u⁻¹ : (cycInt 5)ˣ) : cycInt 5)) = 1 := u.mul_inv
  have hne : val A B ≠ 0 := by
    intro h0
    have : (((u : cycInt 5) * ((u⁻¹ : (cycInt 5)ˣ) : cycInt 5) : cycInt 5) : ℂ) = 1 := by
      rw [hmul]; rfl
    rw [Subring.coe_mul, hAB, h0, Complex.ofReal_zero, zero_mul] at this
    exact zero_ne_one this
  have hinv : (((u⁻¹ : (cycInt 5)ˣ) : cycInt 5) : ℂ).im = 0 :=
    unit_real hAB (by rw [show ((1 : cycInt 5) : ℂ) = ((1 : ℝ) : ℂ) by simp]) hne hmul
  obtain ⟨C, E, hCE⟩ := real_rep _ hinv
  have h1 : val A B * val C E = val 1 0 :=
    coe_mul_val hAB hCE (by simp [val]) hmul
  have h2 := nrm_mul_of_val h1
  have h3 : nrm 1 0 = 1 := by simp [nrm]
  rw [h3] at h2
  exact ⟨A, B, hAB, Int.eq_one_or_neg_one_of_mul_eq_one h2⟩

/-- `φ` as a unit of `ℤ[ζ₅]`, with inverse `φ - 1`. -/
noncomputable def phiU : (cycInt 5)ˣ where
  val := elt 0 1
  inv := elt (-1) 1
  val_inv := Subtype.ext (by
    rw [Subring.coe_mul, elt_coe, elt_coe, ← Complex.ofReal_mul, val_mul]; simp [val])
  inv_val := Subtype.ext (by
    rw [Subring.coe_mul, elt_coe, elt_coe, ← Complex.ofReal_mul, val_mul]; simp [val])

/-- If `a` (real, `= A + Bφ ≠ 0`) and `w` (real, `= C + Eφ`) are associates, their norms agree up
to sign. -/
lemma nrm_abs_of_assoc {a w : cycInt 5} {A B C E : ℤ} (ha : (a : ℂ) = (val A B : ℂ))
    (hw : (w : ℂ) = (val C E : ℂ)) (hne : val A B ≠ 0)
    (h : Associates.mk a = Associates.mk w) : |nrm C E| = |nrm A B| := by
  obtain ⟨u, hu⟩ := Associates.mk_eq_mk_iff_associated.mp h
  have hur := unit_real ha hw hne hu
  obtain ⟨F, G, hFG, hn⟩ := unit_rep u hur
  have := nrm_mul_of_val (coe_mul_val ha hFG hw hu)
  rw [← this, abs_mul]
  rcases hn with hn | hn <;> simp [hn]

/-! ## Existence of `τ` for any `r` -/

lemma exists_least (r : ℕ) (S : Set (Fin r → ℤ)) (hS : S.Nonempty) :
    ∃ v ∈ normMin r S, ∀ w ∈ normMin r S, revLexLe r v w := by
  classical
  have hnn : ∀ v, 0 ≤ sqNorm r v := fun v => Finset.sum_nonneg (fun k _ => sq_nonneg (v k))
  have hP : ∃ n : ℕ, ∃ v ∈ S, (sqNorm r v).toNat = n := ⟨_, hS.some, hS.some_mem, rfl⟩
  obtain ⟨v0, hv0S, hv0m⟩ := Nat.find_spec hP
  have hmin : ∀ w ∈ S, sqNorm r v0 ≤ sqNorm r w := by
    intro w hw
    have h1 := Nat.find_min' hP ⟨w, hw, rfl⟩
    have e0 := Int.toNat_of_nonneg (hnn v0)
    have e1 := Int.toNat_of_nonneg (hnn w)
    omega
  have hne : (normMin r S).Nonempty := ⟨v0, hv0S, hmin⟩
  have hfin : (normMin r S).Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin r =>
      Set.Icc (-(sqNorm r v0)) (sqNorm r v0)) (fun _ => Set.finite_Icc _ _))
    intro w hw k _
    have hwk : w k ^ 2 ≤ sqNorm r w :=
      Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg (w j))
        (Finset.mem_univ k)
    have hle : sqNorm r w ≤ sqNorm r v0 := hw.2 v0 hv0S
    constructor <;> nlinarith [sq_nonneg (w k - 1), sq_nonneg (w k + 1)]
  let key : (Fin r → ℤ) → Lex ((Fin r)ᵒᵈ → ℤ) := fun v => toLex (fun i => v (OrderDual.ofDual i))
  obtain ⟨v, hv, hvmin⟩ := Set.exists_min_image (normMin r S) key hfin hne
  refine ⟨v, hv, fun w hw => ?_⟩
  rcases (hvmin w hw).lt_or_eq with hlt | heq
  · right
    obtain ⟨i, hi1, hi2⟩ := hlt
    exact ⟨OrderDual.ofDual i, hi2, fun j hj => hi1 (OrderDual.toDual j) (OrderDual.toDual_lt.mpr hj)⟩
  · left
    funext k
    exact congrFun heq (OrderDual.toDual k)

lemma tau_spec (r : ℕ) (x : Associates (cycInt r)) (h : (preimg r x).Nonempty) :
    ∃ v ∈ normMin r (preimg r x), tau r x = ((sMap r v : cycInt r) : ℂ).re := by
  have hex := exists_least r _ h
  refine ⟨hex.choose, hex.choose_spec.1, ?_⟩
  unfold tau
  rw [dif_pos hex]

lemma tau_nonneg (r : ℕ) (x : Associates (cycInt r)) : 0 ≤ tau r x := by
  unfold tau
  split_ifs with h
  · exact h.choose_spec.1.1.2.2
  · exact le_rfl

end Mo364116

namespace Mo364116

open OMA.S_mo_364116 Real
open scoped goldenRatio

/-! ## The squared norm of a real vector -/

/-- The vector `(A + c, c, c - B, c - B, c)`, with `s = A + Bφ`. -/
def vec (A B c : ℤ) : Fin 5 → ℤ := ![A + c, c, c - B, c - B, c]

lemma sMap_vec (A B c : ℤ) : ((sMap 5 (vec A B c) : cycInt 5) : ℂ) = (val A B : ℂ) := by
  have him : ((sMap 5 (vec A B c) : cycInt 5) : ℂ).im = 0 :=
    (sMap_real_iff _).mpr ⟨by simp [vec], by simp [vec]⟩
  rw [sMap_val _ him]; simp [vec]

lemma five_sqNorm (v : Fin 5 → ℤ) (h : ((sMap 5 v : cycInt 5) : ℂ).im = 0) :
    5 * sqNorm 5 v = (v 0 + 2 * v 1 + 2 * v 2) ^ 2 + 2 * qf (v 0 - v 1) (v 1 - v 2) := by
  obtain ⟨h1, h2⟩ := (sMap_real_iff v).mp h
  simp only [sqNorm, Fin.sum_univ_five, qf]
  rw [← h1, ← h2]; ring

/-- A good choice of `c`. -/
def cb (A B : ℤ) : ℤ := -((A - 2 * B + 2) / 5)

lemma five_sqNorm_vec (A B : ℤ) : 5 * sqNorm 5 (vec A B (cb A B)) ≤ 4 + 2 * qf A B := by
  have him : ((sMap 5 (vec A B (cb A B)) : cycInt 5) : ℂ).im = 0 := by
    rw [sMap_vec, Complex.ofReal_im]
  rw [five_sqNorm _ him]
  have e0 : vec A B (cb A B) 0 = A + cb A B := rfl
  have e1 : vec A B (cb A B) 1 = cb A B := rfl
  have e2 : vec A B (cb A B) 2 = cb A B - B := rfl
  rw [e0, e1, e2, add_sub_cancel_right, sub_sub_cancel]
  have h1 : -2 ≤ A + cb A B + 2 * cb A B + 2 * (cb A B - B) ∧
      A + cb A B + 2 * cb A B + 2 * (cb A B - B) ≤ 2 := by
    unfold cb; omega
  nlinarith

lemma qf_nonneg (A B : ℤ) : 0 ≤ qf A B := by
  unfold qf; nlinarith [sq_nonneg (A + B), sq_nonneg A, sq_nonneg B]

lemma sq_le_qf (A B : ℤ) : A ^ 2 ≤ qf A B ∧ B ^ 2 ≤ qf A B := by
  unfold qf; constructor <;> nlinarith [sq_nonneg (A + B), sq_nonneg A, sq_nonneg B]

lemma vec_mem_preimg {x : Associates (cycInt 5)} {w : cycInt 5} {A B : ℤ}
    (hx : Associates.mk w = x) (hw : (w : ℂ) = (val A B : ℂ)) (hpos : 0 ≤ val A B) (c : ℤ) :
    vec A B c ∈ preimg 5 x := by
  have heq : sMap 5 (vec A B c) = w := Subtype.ext (by rw [sMap_vec, hw])
  refine ⟨by rw [heq, hx], ?_, ?_⟩
  · rw [sMap_vec, Complex.ofReal_im]
  · rw [sMap_vec, Complex.ofReal_re]; exact hpos

lemma tau_eq (x : Associates (cycInt 5)) (hne : (preimg 5 x).Nonempty) :
    ∃ v ∈ normMin 5 (preimg 5 x), tau 5 x = val (v 0 - v 1) (v 1 - v 2) := by
  obtain ⟨v, hv, ht⟩ := tau_spec 5 x hne
  refine ⟨v, hv, ?_⟩
  rw [ht, sMap_val v hv.1.2.1, Complex.ofReal_re]

lemma val_nonneg_of_mem {x : Associates (cycInt 5)} {v : Fin 5 → ℤ} (hv : v ∈ preimg 5 x) :
    0 ≤ val (v 0 - v 1) (v 1 - v 2) := by
  have := hv.2.2
  rwa [sMap_val v hv.2.1, Complex.ofReal_re] at this

lemma val_ne_zero_of_nrm {C E : ℤ} (hn : nrm C E = 1 ∨ nrm C E = -1) : val C E ≠ 0 := by
  intro h
  have := val_mul_cnj C E
  rw [h, zero_mul] at this
  rcases hn with hn | hn <;> rw [hn] at this <;> norm_num at this

lemma qf_ge_three {C E : ℤ} (hn : nrm C E = 1 ∨ nrm C E = -1) (hpos : 0 < val C E)
    (hne : ¬ (C = 1 ∧ E = 0)) : 3 ≤ qf C E := by
  rw [qf_eq_sq_add_nrm]
  by_cases hE : E = 0
  · subst hE
    have hC : (0 : ℝ) < C := by simpa [val] using hpos
    have hC' : 0 < C := by exact_mod_cast hC
    have hval : nrm C 0 = C ^ 2 := by simp [nrm]
    rw [hval] at hn
    have : C = 1 := by
      by_contra hc
      have h2 : 2 ≤ C := by omega
      rcases hn with hn | hn <;> nlinarith
    exact absurd ⟨this, rfl⟩ hne
  · have h1 : 0 < E ^ 2 := by positivity
    rcases hn with hn | hn <;> rw [hn] <;> omega

/-- `τ(N) = N` for a natural number `N ≥ 2`. -/
lemma tau_nat (N : ℕ) (hN : 2 ≤ N) : tau 5 (Associates.mk (N : cycInt 5)) = N := by
  have hNc : ((N : cycInt 5) : ℂ) = (val N 0 : ℂ) := by simp [val]
  have hpos : (0 : ℝ) < val N 0 := by simp [val]; omega
  have hmem := vec_mem_preimg rfl hNc hpos.le (cb N 0)
  obtain ⟨v, hv, ht⟩ := tau_eq _ ⟨_, hmem⟩
  have hvr := hv.1.2.1
  have hvval := sMap_val v hvr
  have hvnn := val_nonneg_of_mem hv.1
  obtain ⟨u, hu⟩ := Associates.mk_eq_mk_iff_associated.mp hv.1.1.symm
  have hur := unit_real hNc hvval hpos.ne' hu
  obtain ⟨C, E, hCE, hn⟩ := unit_rep u hur
  have hprod := coe_mul_val hNc hCE hvval hu
  have hCEpos : 0 < val C E := by
    have hne := val_ne_zero_of_nrm hn
    rcases lt_or_gt_of_ne hne with h | h
    · exfalso; nlinarith
    · exact h
  have hprod' := hprod
  rw [val_mul] at hprod'
  obtain ⟨hA, hB⟩ := val_inj hprod'
  have hmin := hv.2 _ hmem
  have h5v := five_sqNorm v hvr
  have h5w := five_sqNorm_vec (N : ℤ) 0
  have hqfN : qf N 0 = 2 * (N : ℤ) ^ 2 := by simp [qf]
  have hqfAB : qf (v 0 - v 1) (v 1 - v 2) = (N : ℤ) ^ 2 * qf C E := by
    rw [← hA, ← hB]; simp only [qf]; ring
  by_cases hce : C = 1 ∧ E = 0
  · obtain ⟨rfl, rfl⟩ := hce
    rw [ht, ← hA, ← hB]; simp [val]
  · exfalso
    have h3 := qf_ge_three hn hCEpos hce
    have hN2 : (4 : ℤ) ≤ (N : ℤ) ^ 2 := by nlinarith [(by exact_mod_cast hN : (2 : ℤ) ≤ N)]
    nlinarith [sq_nonneg (v 0 + 2 * v 1 + 2 * v 2)]

/-! ## A balanced representative -/

lemma neg_assoc (b : cycInt 5) : Associates.mk (-b) = Associates.mk b :=
  Associates.mk_eq_mk_iff_associated.mpr ⟨-1, by simp⟩

lemma mul_unit_assoc (w : cycInt 5) (u : (cycInt 5)ˣ) :
    Associates.mk (w * u) = Associates.mk w :=
  Associates.mk_eq_mk_iff_associated.mpr ⟨u⁻¹, by simp [mul_assoc]⟩

lemma phiU_coe : (((phiU : (cycInt 5)ˣ) : cycInt 5) : ℂ) = (val 0 1 : ℂ) := elt_coe 0 1

lemma phiU_inv_coe : (((phiU⁻¹ : (cycInt 5)ˣ) : cycInt 5) : ℂ) = (val (-1) 1 : ℂ) := elt_coe (-1) 1

lemma xy_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ φ * y) (h2 : y ≤ φ * x) :
    x ^ 2 + y ^ 2 ≤ 3 * (x * y) := by
  have hφ := one_lt_goldenRatio
  have hsq := goldenRatio_sq
  have hp : 0 ≤ (φ * y - x) * (φ * x - y) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hx hy]

/-- Every nonzero real `b` has a positive associate `A' + B'φ` with `qf A' B' ≤ 3 |N(b)|`. -/
lemma balanced (b : cycInt 5) {A B : ℤ} (hb : (b : ℂ) = (val A B : ℂ)) (hne : val A B ≠ 0) :
    ∃ A' B' : ℤ, ∃ w : cycInt 5, Associates.mk w = Associates.mk b ∧
      (w : ℂ) = (val A' B' : ℂ) ∧ 0 < val A' B' ∧ |nrm A' B'| = |nrm A B| ∧
      qf A' B' ≤ 3 * |nrm A' B'| := by
  classical
  have hP : ∃ n : ℕ, ∃ A' B' : ℤ, ∃ w : cycInt 5, Associates.mk w = Associates.mk b ∧
      (w : ℂ) = (val A' B' : ℂ) ∧ 0 < val A' B' ∧ (qf A' B').toNat = n := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine ⟨_, -A, -B, -b, neg_assoc b, ?_, ?_, rfl⟩
      · rw [Subring.coe_neg, hb]; simp [val]; ring
      · simp only [val] at hneg ⊢; push_cast; linarith
    · exact ⟨_, A, B, b, rfl, hb, hpos, rfl⟩
  obtain ⟨A', B', w, hw1, hw2, hw3, hw4⟩ := Nat.find_spec hP
  have hmin : ∀ (A'' B'' : ℤ) (w' : cycInt 5), Associates.mk w' = Associates.mk b →
      (w' : ℂ) = (val A'' B'' : ℂ) → 0 < val A'' B'' → qf A' B' ≤ qf A'' B'' := by
    intro A'' B'' w' h1 h2 h3
    have hm := Nat.find_min' hP ⟨A'', B'', w', h1, h2, h3, rfl⟩
    have e1 := Int.toNat_of_nonneg (qf_nonneg A'' B'')
    have e0 := Int.toNat_of_nonneg (qf_nonneg A' B')
    omega
  have hnrm : |nrm A' B'| = |nrm A B| := nrm_abs_of_assoc hb hw2 hne hw1.symm
  refine ⟨A', B', w, hw1, hw2, hw3, hnrm, ?_⟩
  have hφ1 := one_lt_goldenRatio
  have hφsq := goldenRatio_sq
  have hψsq := goldenConj_sq
  have hadd := goldenRatio_add_goldenConj
  set x := val A' B' with hx
  set c := cnj A' B' with hc
  have hqx : (qf A' B' : ℝ) = x ^ 2 + c ^ 2 := (val_sq_add_cnj_sq A' B').symm
  have hdown : x ≤ φ * |c| := by
    by_contra hlt
    push_neg at hlt
    have hw'c : ((w * ((phiU⁻¹ : (cycInt 5)ˣ) : cycInt 5) : cycInt 5) : ℂ) =
        (val (A' * (-1) + B' * 1) (A' * 1 + B' * (-1) + B' * 1) : ℂ) := by
      rw [Subring.coe_mul, hw2, phiU_inv_coe, ← Complex.ofReal_mul, val_mul]
    have hv2 : val (A' * (-1) + B' * 1) (A' * 1 + B' * (-1) + B' * 1) = x * (φ - 1) := by
      rw [← val_mul, show val (-1) 1 = φ - 1 by simp only [val]; push_cast; ring]
    have hc2 : cnj (A' * (-1) + B' * 1) (A' * 1 + B' * (-1) + B' * 1) = c * (-φ) := by
      rw [← cnj_mul, show cnj (-1) 1 = -φ by simp only [cnj]; push_cast; linarith [hadd]]
    have hpos' : 0 < val (A' * (-1) + B' * 1) (A' * 1 + B' * (-1) + B' * 1) := by
      rw [hv2]; exact mul_pos hw3 (by linarith)
    have hq := hmin _ _ _ (by rw [mul_unit_assoc, hw1]) hw'c hpos'
    have hx2 : φ ^ 2 * c ^ 2 < x ^ 2 := by
      have h0 : 0 ≤ φ * |c| := mul_nonneg (by linarith) (abs_nonneg c)
      have := mul_self_lt_mul_self h0 hlt
      nlinarith [sq_abs c]
    have key : φ * c ^ 2 < (φ - 1) * x ^ 2 := by
      have h := mul_lt_mul_of_pos_left hx2 (sub_pos.mpr hφ1)
      have e : (φ - 1) * (φ ^ 2 * c ^ 2) = φ * c ^ 2 := by linear_combination (c ^ 2 * φ) * hφsq
      linarith
    have hq' : (qf (A' * (-1) + B' * 1) (A' * 1 + B' * (-1) + B' * 1) : ℝ) < qf A' B' := by
      rw [← val_sq_add_cnj_sq, hv2, hc2, hqx]
      have e : (x * (φ - 1)) ^ 2 + (c * (-φ)) ^ 2 = x ^ 2 * (2 - φ) + c ^ 2 * (φ + 1) := by
        linear_combination (x ^ 2 + c ^ 2) * hφsq
      rw [e]; nlinarith
    exact absurd hq (not_le.mpr (by exact_mod_cast hq'))
  have hup : |c| ≤ φ * x := by
    by_contra hlt
    push_neg at hlt
    have hw'c : ((w * ((phiU : (cycInt 5)ˣ) : cycInt 5) : cycInt 5) : ℂ) =
        (val (A' * 0 + B' * 1) (A' * 1 + B' * 0 + B' * 1) : ℂ) := by
      rw [Subring.coe_mul, hw2, phiU_coe, ← Complex.ofReal_mul, val_mul]
    have hv2 : val (A' * 0 + B' * 1) (A' * 1 + B' * 0 + B' * 1) = x * φ := by
      rw [← val_mul, show val 0 1 = φ by simp only [val]; push_cast; ring]
    have hc2 : cnj (A' * 0 + B' * 1) (A' * 1 + B' * 0 + B' * 1) = c * ψ := by
      rw [← cnj_mul, show cnj 0 1 = ψ by simp only [cnj]; push_cast; ring]
    have hpos' : 0 < val (A' * 0 + B' * 1) (A' * 1 + B' * 0 + B' * 1) := by
      rw [hv2]; exact mul_pos hw3 (by linarith)
    have hq := hmin _ _ _ (by rw [mul_unit_assoc, hw1]) hw'c hpos'
    have hx2 : φ ^ 2 * x ^ 2 < c ^ 2 := by
      have h0 : 0 ≤ φ * x := mul_nonneg (by linarith) hw3.le
      have := mul_self_lt_mul_self h0 hlt
      nlinarith [sq_abs c]
    have key : φ * x ^ 2 < (φ - 1) * c ^ 2 := by
      have h := mul_lt_mul_of_pos_left hx2 (sub_pos.mpr hφ1)
      have e : (φ - 1) * (φ ^ 2 * x ^ 2) = φ * x ^ 2 := by linear_combination (x ^ 2 * φ) * hφsq
      linarith
    have hq' : (qf (A' * 0 + B' * 1) (A' * 1 + B' * 0 + B' * 1) : ℝ) < qf A' B' := by
      rw [← val_sq_add_cnj_sq, hv2, hc2, hqx]
      have e : (x * φ) ^ 2 + (c * ψ) ^ 2 = x ^ 2 * (φ + 1) + c ^ 2 * (2 - φ) := by
        linear_combination x ^ 2 * hφsq + c ^ 2 * hψsq + c ^ 2 * hadd
      rw [e]; nlinarith
    exact absurd hq (not_le.mpr (by exact_mod_cast hq'))
  have hb3 := xy_bound hw3.le (abs_nonneg c) hdown hup
  have hxc : x * |c| = |(nrm A' B' : ℝ)| := by
    rw [← val_mul_cnj, abs_mul, abs_of_pos hw3]
  have hq : (qf A' B' : ℝ) ≤ 3 * |(nrm A' B' : ℝ)| := by
    rw [hqx, ← hxc, ← sq_abs c]; exact hb3
  have : ((qf A' B' : ℤ) : ℝ) ≤ ((3 * |nrm A' B'| : ℤ) : ℝ) := by push_cast; exact hq
  exact_mod_cast this

/-! ## A lower bound for `τ` -/

lemma tau_lower (b : cycInt 5) {A B : ℤ} (hb : (b : ℂ) = (val A B : ℂ)) (hne : val A B ≠ 0) :
    (|nrm A B| : ℝ) ≤ 5 * tau 5 (Associates.mk b) ^ 2 := by
  obtain ⟨A', B', w, hw1, hw2, hw3, hw4, hw5⟩ := balanced b hb hne
  have hmem := vec_mem_preimg hw1 hw2 hw3.le (cb A' B')
  obtain ⟨v, hv, ht⟩ := tau_eq _ ⟨_, hmem⟩
  have hvr := hv.1.2.1
  have hvval := sMap_val v hvr
  have hvnn := val_nonneg_of_mem hv.1
  have hnv : |nrm (v 0 - v 1) (v 1 - v 2)| = |nrm A B| :=
    nrm_abs_of_assoc hb hvval hne hv.1.1.symm
  have hmin := hv.2 _ hmem
  have h5v := five_sqNorm v hvr
  have h5w := five_sqNorm_vec A' B'
  have hM : 1 ≤ |nrm A B| := Int.one_le_abs (nrm_ne_zero hne)
  have hq : qf (v 0 - v 1) (v 1 - v 2) ≤ 5 * |nrm A B| := by
    nlinarith [sq_nonneg (v 0 + 2 * v 1 + 2 * v 2)]
  rw [ht]
  set a := val (v 0 - v 1) (v 1 - v 2)
  set c := cnj (v 0 - v 1) (v 1 - v 2)
  have hreal : a ^ 2 + c ^ 2 = qf (v 0 - v 1) (v 1 - v 2) := val_sq_add_cnj_sq _ _
  have hnorm : a * c = nrm (v 0 - v 1) (v 1 - v 2) := val_mul_cnj _ _
  have hM' : (1 : ℝ) ≤ |(nrm A B : ℝ)| := by exact_mod_cast hM
  have hq' : a ^ 2 + c ^ 2 ≤ 5 * |(nrm A B : ℝ)| := by
    rw [hreal]; exact_mod_cast hq
  have hsq : (a * c) ^ 2 = |(nrm A B : ℝ)| ^ 2 := by
    rw [hnorm, ← sq_abs, ← Int.cast_abs, hnv, Int.cast_abs]
  push_cast
  nlinarith [sq_nonneg a, sq_nonneg c, mul_nonneg (sq_nonneg a) (sq_nonneg c)]

/-! ## The divisor set of a natural number is finite -/

lemma D_finite (N : ℕ) (hN : 1 ≤ N) : (D 5 (Associates.mk (N : cycInt 5))).Finite := by
  set K : ℤ := 3 * (N : ℤ) ^ 2
  apply Set.Finite.subset (((Set.finite_Icc (-K) K).prod (Set.finite_Icc (-K) K)).image
    (fun p : ℤ × ℤ => Associates.mk (elt p.1 p.2)))
  rintro y ⟨a, bb, c, ha1, ha2, hb1, hb2, hb3, hc, habc⟩
  obtain ⟨F, G, hFG⟩ := real_rep a ha2
  obtain ⟨A, B, hAB⟩ := real_rep bb hb2
  obtain ⟨C, E, hCE⟩ := real_rep c hc
  have hNc : ((N : cycInt 5) : ℂ) = (val N 0 : ℂ) := by simp [val]
  have hposN : (0 : ℝ) < val N 0 := by simp [val]; omega
  have hprod : val A B * val C E = val F G := coe_mul_val hAB hCE hFG habc.symm
  have hnN : |nrm F G| = |nrm N 0| := nrm_abs_of_assoc hNc hFG hposN.ne' ha1.symm
  have hnN' : |nrm F G| = (N : ℤ) ^ 2 := by rw [hnN]; simp [nrm]
  have hvalA : val A B ≠ 0 := by
    intro h0
    apply hb3
    apply Subtype.ext
    rw [hAB, h0]; simp
  have hvalF : val F G ≠ 0 := by
    intro h0
    have := val_mul_cnj F G
    rw [h0, zero_mul] at this
    have h1 : nrm F G = 0 := by exact_mod_cast this.symm
    rw [h1] at hnN'
    have : (1 : ℤ) ≤ (N : ℤ) ^ 2 := by nlinarith [(by exact_mod_cast hN : (1 : ℤ) ≤ N)]
    simp at hnN'; omega
  have hvalC : val C E ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod; exact hvalF hprod.symm
  have hnm := nrm_mul_of_val hprod
  have hCn : 1 ≤ |nrm C E| := Int.one_le_abs (nrm_ne_zero hvalC)
  have hAn : |nrm A B| ≤ (N : ℤ) ^ 2 := by
    rw [← hnN', ← hnm, abs_mul]
    nlinarith [abs_nonneg (nrm A B)]
  obtain ⟨A', B', w, hw1, hw2, hw3, hw4, hw5⟩ := balanced bb hAB hvalA
  have hq : qf A' B' ≤ K := by rw [hw4] at hw5; simp only [K]; linarith
  obtain ⟨hA2, hB2⟩ := sq_le_qf A' B'
  refine ⟨(A', B'), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · nlinarith [sq_nonneg (A' - 1), sq_nonneg (A' + 1)]
  · nlinarith [sq_nonneg (A' - 1), sq_nonneg (A' + 1)]
  · nlinarith [sq_nonneg (B' - 1), sq_nonneg (B' + 1)]
  · nlinarith [sq_nonneg (B' - 1), sq_nonneg (B' + 1)]
  · show Associates.mk (elt A' B') = y
    rw [← eq_elt w hw2, hw1, hb1]

end Mo364116

namespace Mo364116

open OMA.S_mo_364116 Real
open scoped goldenRatio

/-! ## Many divisors of `X!` -/

lemma val_dpair (Q a b : ℤ) : val (Q * (a + b)) (-(Q * b)) = Q * cnj a b := by
  simp only [val, cnj]; push_cast; linear_combination (Q * b : ℝ) * goldenRatio_add_goldenConj

lemma cnj_dpair (Q a b : ℤ) : cnj (Q * (a + b)) (-(Q * b)) = Q * val a b := by
  simp only [val, cnj]; push_cast; linear_combination (Q * b : ℝ) * goldenRatio_add_goldenConj

lemma nrm_dpair (Q a b : ℤ) : nrm (Q * (a + b)) (-(Q * b)) = Q ^ 2 * nrm a b := by
  simp only [nrm]; ring

lemma sqrt_five_lt : √5 < 7 / 3 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma fam_vals {a b : ℤ} (hab : 3 * b ≤ a) (hb : 1 ≤ b) :
    0 < cnj a b ∧ cnj a b ≤ val a b ∧ val a b ≤ 2 * cnj a b := by
  have hψ1 := neg_one_lt_goldenConj
  have hψ0 := goldenConj_neg
  have hs := sqrt_five_lt
  have hφ : φ < 5 / 3 := by rw [Real.goldenRatio]; linarith
  have hadd := goldenRatio_add_goldenConj
  have hab' : (3 : ℝ) * b ≤ a := by exact_mod_cast hab
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  simp only [val, cnj]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma fam_nrm {K a b : ℕ} (ha1 : 3 * K ≤ a) (ha2 : a ≤ 4 * K) (hb1 : 1 ≤ b) (hb2 : b ≤ K) :
    1 ≤ nrm a b ∧ nrm a b ≤ 20 * (K : ℤ) ^ 2 := by
  have ha1' : 3 * (K : ℤ) ≤ a := by exact_mod_cast ha1
  have ha2' : (a : ℤ) ≤ 4 * K := by exact_mod_cast ha2
  have hb1' : (1 : ℤ) ≤ b := by exact_mod_cast hb1
  have hb2' : (b : ℤ) ≤ K := by exact_mod_cast hb2
  simp only [nrm]
  constructor <;> nlinarith

lemma fam_dvd {K a b : ℕ} (ha1 : 3 * K ≤ a) (ha2 : a ≤ 4 * K) (hb1 : 1 ≤ b) (hb2 : b ≤ K) :
    nrm a b ∣ (((20 * K ^ 2).factorial : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := fam_nrm ha1 ha2 hb1 hb2
  have e := Int.toNat_of_nonneg (by omega : 0 ≤ nrm a b)
  have hd : (nrm a b).toNat ∣ (20 * K ^ 2).factorial :=
    Nat.dvd_factorial (by omega) (by zify; rw [e]; exact_mod_cast h2)
  rw [← e]; exact_mod_cast hd

/-- The divisor attached to `(a, b)`: `(X! / N(a + bφ)) · (a + bψ)`. -/
noncomputable def dv (N : ℕ) (p : ℕ × ℕ) : cycInt 5 :=
  elt ((N : ℤ) / nrm p.1 p.2 * (p.1 + p.2)) (-((N : ℤ) / nrm p.1 p.2 * p.2))

/-- The index set `[3K, 4K] × [1, K]`. -/
def fam (K : ℕ) : Finset (ℕ × ℕ) := Finset.Icc (3 * K) (4 * K) ×ˢ Finset.Icc 1 K

lemma fam_card (K : ℕ) : (fam K).card = (K + 1) * K := by
  simp only [fam, Finset.card_product, Nat.card_Icc]; congr 1 <;> omega

/-- Data of a member of the family. -/
lemma fam_data {K : ℕ} {p : ℕ × ℕ} (hp : p ∈ fam K) :
    let N : ℕ := (20 * K ^ 2).factorial
    let Q : ℤ := (N : ℤ) / nrm p.1 p.2
    1 ≤ nrm p.1 p.2 ∧ nrm p.1 p.2 ≤ 20 * (K : ℤ) ^ 2 ∧ Q * nrm p.1 p.2 = N ∧
      0 < cnj p.1 p.2 ∧ cnj p.1 p.2 ≤ val p.1 p.2 ∧ val p.1 p.2 ≤ 2 * cnj p.1 p.2 ∧
      ((dv N p : cycInt 5) : ℂ) = (val (Q * (p.1 + p.2)) (-(Q * p.2)) : ℂ) := by
  intro N Q
  simp only [fam, Finset.mem_product, Finset.mem_Icc] at hp
  obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hp
  obtain ⟨h1, h2⟩ := fam_nrm ha1 ha2 hb1 hb2
  have hd := fam_dvd ha1 ha2 hb1 hb2
  have hab : 3 * (p.2 : ℤ) ≤ p.1 := by
    have : 3 * p.2 ≤ p.1 := by nlinarith
    exact_mod_cast this
  obtain ⟨v1, v2, v3⟩ := fam_vals hab (by exact_mod_cast hb1)
  refine ⟨h1, h2, Int.ediv_mul_cancel hd, v1, v2, v3, elt_coe _ _⟩

lemma fam_mem_D {K : ℕ} {p : ℕ × ℕ} (hp : p ∈ fam K) :
    Associates.mk (dv (20 * K ^ 2).factorial p) ∈
      D 5 (Associates.mk (((20 * K ^ 2).factorial : ℕ) : cycInt 5)) := by
  obtain ⟨h1, -, hQ, v1, -, -, hd⟩ := fam_data hp
  set N := (20 * K ^ 2).factorial
  set Q := (N : ℤ) / nrm p.1 p.2
  have hQpos : (0 : ℝ) < Q := by
    have hN : (0 : ℤ) < N := by exact_mod_cast Nat.factorial_pos _
    have : (0 : ℤ) < Q := by nlinarith
    exact_mod_cast this
  refine ⟨(N : cycInt 5), dv N p, elt p.1 p.2, rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · show ((N : cycInt 5) : ℂ).im = 0
    simp
  · show ((dv N p : cycInt 5) : ℂ).im = 0
    rw [hd, Complex.ofReal_im]
  · intro h0
    have : ((dv N p : cycInt 5) : ℂ) = 0 := by rw [h0]; rfl
    rw [hd, val_dpair] at this
    have : (Q : ℝ) * cnj p.1 p.2 = 0 := by exact_mod_cast this
    rcases mul_eq_zero.mp this with h | h <;> linarith
  · show ((elt p.1 p.2 : cycInt 5) : ℂ).im = 0
    rw [elt_coe, Complex.ofReal_im]
  · apply Subtype.ext
    rw [Subring.coe_mul, hd, elt_coe, ← Complex.ofReal_mul, val_dpair, mul_assoc,
      mul_comm (cnj _ _), val_mul_cnj]
    have : ((Q * nrm p.1 p.2 : ℤ) : ℝ) = (N : ℝ) := by rw [hQ]; push_cast; ring
    push_cast at this ⊢
    exact_mod_cast this.symm

lemma fam_tau {K : ℕ} (hK : 1 ≤ K) {p : ℕ × ℕ} (hp : p ∈ fam K) :
    ((20 * K ^ 2).factorial : ℝ) / (10 * K) ≤ tau 5 (Associates.mk (dv (20 * K ^ 2).factorial p)) := by
  obtain ⟨h1, h2, hQ, v1, -, -, hd⟩ := fam_data hp
  set N := (20 * K ^ 2).factorial
  set Q := (N : ℤ) / nrm p.1 p.2
  have hQpos : (0 : ℤ) < Q := by
    have hN : (0 : ℤ) < N := by exact_mod_cast Nat.factorial_pos _
    nlinarith
  have hne : val (Q * (p.1 + p.2)) (-(Q * p.2)) ≠ 0 := by
    rw [val_dpair]; exact (mul_pos (by exact_mod_cast hQpos) v1).ne'
  have hl := tau_lower _ hd hne
  rw [nrm_dpair] at hl
  have hnn : (0 : ℤ) ≤ Q ^ 2 * nrm p.1 p.2 := mul_nonneg (sq_nonneg _) (by omega)
  rw [abs_of_nonneg (by exact_mod_cast hnn : (0 : ℝ) ≤ ((Q ^ 2 * nrm p.1 p.2 : ℤ) : ℝ))] at hl
  have ht0 := tau_nonneg 5 (Associates.mk (dv N p))
  set t := tau 5 (Associates.mk (dv N p))
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn1 : (1 : ℝ) ≤ nrm p.1 p.2 := by exact_mod_cast h1
  have hn2 : (nrm p.1 p.2 : ℝ) ≤ 20 * (K : ℝ) ^ 2 := by exact_mod_cast h2
  have hQN : (Q : ℝ) * nrm p.1 p.2 = N := by exact_mod_cast hQ
  have hl' : (Q : ℝ) ^ 2 * nrm p.1 p.2 ≤ 5 * t ^ 2 := by exact_mod_cast hl
  rw [div_le_iff₀ (by positivity)]
  by_contra hlt
  push_neg at hlt
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQpos
  -- (t · 10K)² < N² = Q² n² ≤ Q² n · 20 K² ≤ 100 K² t²
  have hsq : (t * (10 * K)) ^ 2 < (N : ℝ) ^ 2 := by
    have h0 : 0 ≤ t * (10 * K) := by positivity
    nlinarith
  rw [← hQN] at hsq
  have : (Q : ℝ) ^ 2 * (nrm p.1 p.2 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 * nrm p.1 p.2 * (20 * (K : ℝ) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hn2 (by positivity : (0 : ℝ) ≤ (Q : ℝ) ^ 2 * nrm p.1 p.2)
    nlinarith
  nlinarith

lemma fam_inj {K : ℕ} : Set.InjOn (fun p => Associates.mk (dv (20 * K ^ 2).factorial p))
    (fam K : Set (ℕ × ℕ)) := by
  intro p hp p' hp' hpp
  obtain ⟨h1, -, hQ, v1, v2, v3, hd⟩ := fam_data (Finset.mem_coe.mp hp)
  obtain ⟨h1', -, hQ', v1', v2', v3', hd'⟩ := fam_data (Finset.mem_coe.mp hp')
  set N := (20 * K ^ 2).factorial
  set Q := (N : ℤ) / nrm p.1 p.2
  set Q' := (N : ℤ) / nrm p'.1 p'.2
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.factorial_pos _
  have hQpos : (0 : ℝ) < Q := by
    have : (0 : ℤ) < Q := by nlinarith
    exact_mod_cast this
  have hQpos' : (0 : ℝ) < Q' := by
    have : (0 : ℤ) < Q' := by nlinarith
    exact_mod_cast this
  have hne : val (Q * (p.1 + p.2)) (-(Q * p.2)) ≠ 0 := by
    rw [val_dpair]; exact (mul_pos hQpos v1).ne'
  obtain ⟨u, hu⟩ := Associates.mk_eq_mk_iff_associated.mp hpp
  have hur := unit_real hd hd' hne hu
  obtain ⟨C, E, hCE, hn⟩ := unit_rep u hur
  have hv := coe_mul_val hd hCE hd' hu
  have hc := cnj_mul_of_val hv
  rw [val_dpair, val_dpair] at hv
  rw [cnj_dpair, cnj_dpair] at hc
  set x := val C E with hxd
  set y := cnj C E with hyd
  set e := val p.1 p.2
  set eb := cnj p.1 p.2
  set e' := val p'.1 p'.2
  set eb' := cnj p'.1 p'.2
  have hx : 0 < x := by
    by_contra h; push_neg at h
    have : (Q : ℝ) * eb * x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hQpos v1).le h
    nlinarith [mul_pos hQpos' v1']
  have hy : 0 < y := by
    by_contra h; push_neg at h
    have : (Q : ℝ) * e * y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hQpos (by linarith)).le h
    nlinarith [mul_pos hQpos' (by linarith : (0 : ℝ) < e')]
  have hxy : x * y = 1 := by
    have := val_mul_cnj C E
    rcases hn with hn | hn
    · rw [hn] at this; push_cast at this; exact this
    · rw [hn] at this; push_cast at this; nlinarith [mul_pos hx hy]
  have hM : 0 < (Q : ℝ) * eb * ((Q : ℝ) * e) := by
    have := mul_pos hQpos v1; have := mul_pos hQpos (by linarith : (0 : ℝ) < e); positivity
  have hx2 : x ≤ 2 * y := by
    have key : x * ((Q : ℝ) * eb * ((Q : ℝ) * e)) ≤ 2 * y * ((Q : ℝ) * eb * ((Q : ℝ) * e)) := by
      have l : x * ((Q : ℝ) * eb * ((Q : ℝ) * e)) = Q' * eb' * (Q * e) := by rw [← hv]; ring
      have r : 2 * y * ((Q : ℝ) * eb * ((Q : ℝ) * e)) = 2 * (Q' * e') * (Q * eb) := by
        rw [← hc]; ring
      rw [l, r]
      have i1 : eb' * e ≤ 2 * (e' * eb) := by nlinarith
      nlinarith [mul_pos hQpos hQpos']
    exact le_of_mul_le_mul_right key hM
  have hy2 : y ≤ 2 * x := by
    have key : y * ((Q : ℝ) * eb * ((Q : ℝ) * e)) ≤ 2 * x * ((Q : ℝ) * eb * ((Q : ℝ) * e)) := by
      have l : y * ((Q : ℝ) * eb * ((Q : ℝ) * e)) = Q' * e' * (Q * eb) := by rw [← hc]; ring
      have r : 2 * x * ((Q : ℝ) * eb * ((Q : ℝ) * e)) = 2 * (Q' * eb') * (Q * e) := by
        rw [← hv]; ring
      rw [l, r]
      have i1 : e' * eb ≤ 2 * (eb' * e) := by nlinarith
      nlinarith [mul_pos hQpos hQpos']
    exact le_of_mul_le_mul_right key hM
  have hE : E = 0 := by
    have h5 := val_sub_cnj_sq C E
    have : 5 * (E : ℝ) ^ 2 ≤ 2 := by nlinarith
    have : 5 * E ^ 2 ≤ 2 := by exact_mod_cast this
    nlinarith [sq_nonneg E]
  have hC : C = 1 := by
    have hxC : x = C := by rw [hxd, hE]; simp only [val]; push_cast; ring
    have hyC : y = C := by rw [hyd, hE]; simp only [cnj]; push_cast; ring
    rw [hxC, hyC] at hxy
    rw [hxC] at hx
    have h1 : C * C = 1 := by exact_mod_cast hxy
    have h2 : 0 < C := by exact_mod_cast hx
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> omega
  have hx1 : x = 1 := by rw [hxd, hE, hC]; simp [val]
  rw [hx1, mul_one] at hv
  -- `d * e = N` for both, hence `e = e'`
  have hNe : (Q : ℝ) * eb * e = N := by
    rw [mul_assoc, mul_comm eb, val_mul_cnj]
    have : ((Q * nrm p.1 p.2 : ℤ) : ℝ) = (N : ℝ) := by rw [hQ]; push_cast; ring
    push_cast at this; exact this
  have hNe' : (Q' : ℝ) * eb' * e' = N := by
    rw [mul_assoc, mul_comm eb', val_mul_cnj]
    have : ((Q' * nrm p'.1 p'.2 : ℤ) : ℝ) = (N : ℝ) := by rw [hQ']; push_cast; ring
    push_cast at this; exact this
  have hee : e = e' := by
    rw [hv] at hNe
    have hpos : (0 : ℝ) < Q' * eb' := mul_pos hQpos' v1'
    have := hNe.trans hNe'.symm
    exact mul_left_cancel₀ hpos.ne' this
  obtain ⟨ha, hb⟩ := val_inj hee
  exact Prod.ext (by exact_mod_cast ha) (by exact_mod_cast hb)

end Mo364116

namespace Mo364116

open OMA.S_mo_364116 Real
open scoped goldenRatio

lemma natCast_im (m : ℕ) : ((m : cycInt 5) : ℂ).im = 0 := by simp

lemma sigma_lower (K : ℕ) (hK : 1 ≤ K) :
    (K : ℝ) * ((20 * K ^ 2).factorial : ℝ) / 10 ≤
      sigma 5 (Associates.mk (((20 * K ^ 2).factorial : ℕ) : cycInt 5)) := by
  classical
  set N := (20 * K ^ 2).factorial with hNdef
  set x := Associates.mk ((N : ℕ) : cycInt 5)
  have hfin := D_finite N (Nat.factorial_pos _)
  haveI : Finite (D 5 x) := hfin.to_subtype
  let f : ℕ × ℕ → Associates (cycInt 5) := fun p => Associates.mk (dv N p)
  let g : {p // p ∈ fam K} → D 5 x := fun p => ⟨f p.1, fam_mem_D p.2⟩
  have hg : Function.Injective g := by
    intro p p' h
    have : f p.1 = f p'.1 := congrArg Subtype.val h
    exact Subtype.ext (fam_inj (Finset.mem_coe.mpr p.2) (Finset.mem_coe.mpr p'.2) this)
  have hsum : ∑ p ∈ (fam K).attach, tau 5 (f p.1) ≤ sigma 5 x := by
    unfold sigma
    have h1 : ∑ p ∈ (fam K).attach, tau 5 (f p.1) =
        ∑ y ∈ (fam K).attach.image g, tau 5 y.1 := by
      rw [Finset.sum_image (fun p _ p' _ h => hg h)]
    rw [h1]
    exact Summable.sum_le_tsum _ (fun y _ => tau_nonneg 5 y.1) Summable.of_finite
  have hlow : ∀ p ∈ (fam K).attach, (N : ℝ) / (10 * K) ≤ tau 5 (f p.1) :=
    fun p _ => fam_tau hK p.2
  have hcs := Finset.card_nsmul_le_sum _ _ _ hlow
  rw [nsmul_eq_mul, Finset.card_attach, fam_card] at hcs
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have e : (((K + 1) * K : ℕ) : ℝ) * ((N : ℝ) / (10 * K)) = ((K : ℝ) + 1) * N / 10 := by
    push_cast; field_simp
  rw [e] at hcs
  calc (K : ℝ) * N / 10 ≤ ((K : ℝ) + 1) * N / 10 := by nlinarith
    _ ≤ _ := hcs
    _ ≤ sigma 5 x := hsum

theorem main_proof : ∃ r : ℕ, 1 ≤ r ∧ ∀ n : ℕ, 3 ≤ n →
    ¬ BddAbove {t : ℝ | ∃ x ∈ P r, (n : ℝ) < tau r x ∧ t = u r x} := by
  refine ⟨5, by norm_num, fun n hn => ?_⟩
  rintro ⟨Bd, hBd⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈80 * |Bd|⌉₊ + n + 1 := ⟨_, rfl⟩
  have hj1 : 1 ≤ j := by omega
  have hjB : 80 * Bd < j := by
    have h1 := Nat.le_ceil (80 * |Bd|)
    have h2 := le_abs_self Bd
    have h3 : ((⌈80 * |Bd|⌉₊ : ℕ) : ℝ) + 1 ≤ j := by
      rw [hj]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = j ^ 2 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = 20 * K ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = X.factorial := ⟨_, rfl⟩
  have hXN : X ≤ N := by rw [hN]; exact Nat.self_le_factorial X
  have hj4 : j ≤ j ^ 4 := Nat.le_self_pow (by norm_num) j
  have hjX : 20 * j ≤ X := by
    have : X = 20 * j ^ 4 := by rw [hX, hK]; ring
    omega
  have hN2 : 2 ≤ N := by omega
  have hτ := tau_nat N hN2
  set x := Associates.mk ((N : ℕ) : cycInt 5)
  have hxP : x ∈ P 5 := ⟨(N : cycInt 5), natCast_im N, rfl⟩
  have hmem : u 5 x ∈ {t : ℝ | ∃ x ∈ P 5, (n : ℝ) < tau 5 x ∧ t = u 5 x} :=
    ⟨x, hxP, by rw [hτ]; exact_mod_cast (by omega : n < N), rfl⟩
  have hle := hBd hmem
  have hσ := sigma_lower K hK1
  rw [← hX, ← hN] at hσ
  have hNr : (20 : ℝ) ≤ N := by exact_mod_cast (by omega : 20 ≤ N)
  have hlogN : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < Real.log (Real.log N) := Real.log_pos hlogN
  have hX0 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX : Real.log N ≤ (X : ℝ) ^ 2 := by
    have h1 : (N : ℝ) ≤ (X : ℝ) ^ X := by rw [hN]; exact_mod_cast Nat.factorial_le_pow X
    have h2 : Real.log N ≤ X * Real.log X := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at this
    have h3 : Real.log X ≤ X := Real.log_le_self (Nat.cast_nonneg _)
    nlinarith
  have hL : Real.log (Real.log N) ≤ 2 * Real.log X := by
    have := Real.log_le_log (by linarith) hlogX
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlogX' : Real.log X ≤ 4 * j - 1 := by
    have hXj : (X : ℝ) = 20 * (j : ℝ) ^ 4 := by rw [hX, hK]; push_cast; ring
    rw [hXj, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h20 : Real.log 20 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he := Real.exp_one_gt_d9
      have h3 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      have h4 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (20 : ℝ) < 2.7182818283 ^ 3 := by norm_num
        _ < _ := h3
    have hjl : Real.log j ≤ j - 1 := Real.log_le_sub_one_of_pos (by positivity)
    push_cast
    linarith
  have hLj : Real.log (Real.log N) ≤ 8 * j := by linarith
  have hu : u 5 x = sigma 5 x / ((N : ℝ) * Real.log (Real.log N)) := by
    simp only [u, hτ]
  have hKr : (K : ℝ) = (j : ℝ) ^ 2 := by rw [hK]; push_cast; ring
  have hNpos : (0 : ℝ) < N := by positivity
  have hju : (j : ℝ) / 80 ≤ u 5 x := by
    rw [hu, le_div_iff₀ (by positivity)]
    calc (j : ℝ) / 80 * (N * Real.log (Real.log N)) ≤ (j : ℝ) / 80 * (N * (8 * j)) := by
          gcongr
      _ = (K : ℝ) * N / 10 := by rw [hKr]; ring
      _ ≤ sigma 5 x := hσ
  linarith

end Mo364116

theorem OMA.solution : type_of% @OMA.S_mo_364116.main := Mo364116.main_proof
