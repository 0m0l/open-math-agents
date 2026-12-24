import OMAStatements.S_mo_382896

-- Problem: On the stabilizer in GL(2,Z) of a real quadratic irrationality (MathOverflow 382896)
-- Upstream: formal-conjectures statements/mo-382896.lean (declaration OMA.S_mo_382896.main)
-- Credit: @yhay81
-- A fixed matrix [[k, l], [m, n]] gives m θ² + (n - k) θ - l = 0, and θ is a root of the primitive
-- a X² - b X + c, so (m, n - k, -l) = v (a, -b, c) for an integer v (√Δ is irrational, and
-- gcd(a, b, c) = 1 by Bezout). Then mθ + n = (u + v√Δ)/2 with u = 2n + bv and u² - Δv² = 4 det.
-- The value mθ + n is the eigenvalue of g on (θ, 1), hence multiplicative. Conversely
-- (u + bv)(u - bv) = ±4 - 4acv² is even, so u + bv is even and the stated matrix is integral.

namespace OMA.P382896

theorem lin_indep {s : ℝ} (hs : Irrational s) (X Y : ℤ) (h : (X : ℝ) + (Y : ℝ) * s = 0) :
    X = 0 ∧ Y = 0 := by
  by_cases hY : Y = 0
  · subst hY
    simp at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have h1 := hs.intCast_mul hY
    apply h1.ne_int (-X)
    push_cast
    linarith

end OMA.P382896

open OMA.P382896 in
theorem OMA.solution : type_of% @OMA.S_mo_382896.main := by
  intro a b c ha hg hD hsq D θ S U φ
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD.le
  set s : ℝ := Real.sqrt (D : ℝ) with hs_def
  have hs2 : s ^ 2 = (D : ℝ) := Real.sq_sqrt hD0
  have hirr : Irrational s := (irrational_sqrt_intCast_iff_of_nonneg hD.le).2 hsq
  have hDdef : (D : ℝ) = (b : ℝ) ^ 2 - 4 * a * c := by simp [D]
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hθ : 2 * (a : ℝ) * θ = b + s := by
    simp only [θ, hs_def]
    field_simp
  -- Bezout for gcd(a, b, c) = 1
  have bez : ∃ A B C, a * A + b * B + c * C = 1 := by
    have e1 := Int.gcd_eq_gcd_ab a (Int.gcd b c : ℤ)
    have e2 := Int.gcd_eq_gcd_ab b c
    rw [hg] at e1
    push_cast at e1
    refine ⟨a.gcdA (Int.gcd b c : ℤ), b.gcdA c * a.gcdB (Int.gcd b c : ℤ),
      b.gcdB c * a.gcdB (Int.gcd b c : ℤ), ?_⟩
    linear_combination -e1 - a.gcdB (Int.gcd b c : ℤ) * e2
  obtain ⟨A, B, C, hABC⟩ := bez
  -- structure of the stabilizer
  have key : ∀ g ∈ S, ∃ v : ℤ, g 1 0 = a * v ∧ g 0 0 = g 1 1 + b * v ∧ g 0 1 = -(c * v) := by
    intro g hgS
    obtain ⟨_, hfix⟩ := hgS
    have e : ((2 * b * g 1 0 + 2 * a * (g 1 1 - g 0 0) : ℤ) : ℝ) * s +
        (((g 1 0) * (2 * b ^ 2 - 4 * a * c) + 2 * a * b * (g 1 1 - g 0 0) - 4 * a ^ 2 * g 0 1 : ℤ)
          : ℝ) = 0 := by
      have h4 : (2 * (a : ℝ)) ^ 2 * ((g 1 0 : ℝ) * θ ^ 2 + ((g 1 1 : ℝ) - g 0 0) * θ
          - g 0 1) = 0 := by rw [show (g 1 0 : ℝ) * θ ^ 2 + ((g 1 1 : ℝ) - g 0 0) * θ - g 0 1
            = 0 by linear_combination -hfix]; ring
      have h5 : (2 * (a : ℝ)) ^ 2 * ((g 1 0 : ℝ) * θ ^ 2 + ((g 1 1 : ℝ) - g 0 0) * θ
          - g 0 1) = (g 1 0 : ℝ) * (2 * a * θ) ^ 2 + 2 * a * ((g 1 1 : ℝ) - g 0 0) * (2 * a * θ)
          - 4 * a ^ 2 * g 0 1 := by ring
      rw [h5, hθ] at h4
      push_cast
      rw [hDdef] at hs2
      linear_combination h4 - (g 1 0 : ℝ) * hs2
    obtain ⟨e1, e2⟩ := lin_indep hirr _ _ (by rw [add_comm]; exact e)
    -- e1 : g10 (2b² - 4ac) + 2ab (g11 - g00) - 4a² g01 = 0, e2 : 2b g10 + 2a (g11 - g00) = 0
    have q1 : a * (g 1 1 - g 0 0) = -(b * g 1 0) := by linarith
    have q2 : a * g 0 1 = -(c * g 1 0) := by
      have : a * (4 * a * g 0 1 + 4 * c * g 1 0) = 0 := by linear_combination -e1 + b * e2
      have h4 : 4 * a * g 0 1 + 4 * c * g 1 0 = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h ha
        · exact h
      linarith
    have hdvd : a ∣ g 1 0 := by
      have : g 1 0 = a * (g 1 0 * A) + (a * (g 0 0 - g 1 1)) * B + (-(a * g 0 1)) * C := by
        linear_combination (-(g 1 0)) * hABC + B * q1 + C * q2
      rw [this]
      exact dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
        (dvd_mul_of_dvd_left (dvd_neg.2 (dvd_mul_right _ _)) _)
    obtain ⟨v, hv⟩ := hdvd
    refine ⟨v, hv, ?_, ?_⟩
    · have : a * (g 0 0 - (g 1 1 + b * v)) = 0 := by rw [hv] at q1; linear_combination -q1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ha
      · linarith
    · have : a * (g 0 1 + c * v) = 0 := by rw [hv] at q2; linear_combination q2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ha
      · linarith
  have phi_eq : ∀ g ∈ S, ∀ v : ℤ, g 1 0 = a * v →
      φ g = ((2 * g 1 1 + b * v : ℤ) + (v : ℝ) * s) / 2 := by
    intro g _ v hv
    simp only [φ, hv]
    push_cast
    have : (a : ℝ) * v * θ = v * (b + s) / 2 := by rw [← hθ]; ring
    rw [this]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hgS
    obtain ⟨v, hv, h0, h1⟩ := key g hgS
    refine ⟨2 * g 1 1 + b * v, v, ?_, phi_eq g hgS v hv⟩
    have hdet := hgS.1
    rw [Int.isUnit_iff, Matrix.det_fin_two] at hdet
    rw [h0, h1, hv] at hdet
    rcases hdet with h | h
    · left; simp only [D]; linear_combination 4 * h
    · right; simp only [D]; linear_combination 4 * h
  · intro g hgS h hhS
    have hgf := hgS.2
    have hhf := hhS.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.det_mul]; exact hgS.1.mul hhS.1
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      linear_combination ((g 0 0 : ℝ) - θ * g 1 0) * hhf + ((h 1 0 : ℝ) * θ + h 1 1) * hgf
    · simp only [φ, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      linear_combination (g 1 0 : ℝ) * hhf
  · intro g hgS g' hgS' heq
    obtain ⟨v, hv, h0, h1⟩ := key g hgS
    obtain ⟨v', hv', h0', h1'⟩ := key g' hgS'
    have e := heq
    rw [phi_eq g hgS v hv, phi_eq g' hgS' v' hv'] at e
    have e' : (((2 * g 1 1 + b * v) - (2 * g' 1 1 + b * v') : ℤ) : ℝ) + ((v - v' : ℤ) : ℝ) * s
        = 0 := by push_cast at e ⊢; linear_combination 2 * e
    obtain ⟨r1, r2⟩ := lin_indep hirr _ _ e'
    have hvv : v = v' := by linarith
    subst hvv
    have h11 : g 1 1 = g' 1 1 := by linarith
    ext i j
    fin_cases i <;> fin_cases j
    · simp [h0, h0', h11]
    · simp [h1, h1']
    · simp [hv, hv']
    · simpa using h11
  · intro u v huv
    have hev : Even (u + b * v) := by
      rcases Int.even_or_odd (u + b * v) with he | ho
      · exact he
      · exfalso
        have hz : Odd (u - b * v) := by
          have : u - b * v = (u + b * v) - 2 * (b * v) := by ring
          rw [this]
          exact ho.sub_even (even_two_mul _)
        have hp : Odd ((u + b * v) * (u - b * v)) := ho.mul hz
        have : Even ((u + b * v) * (u - b * v)) := by
          rcases huv with h | h
          · refine ⟨2 - 2 * a * c * v ^ 2, ?_⟩
            simp only [D] at h
            linear_combination h
          · refine ⟨-2 - 2 * a * c * v ^ 2, ?_⟩
            simp only [D] at h
            linear_combination h
        exact (Int.not_even_iff_odd.2 hp) this
    obtain ⟨w, hw⟩ := hev
    refine ⟨!![w, -(c * v); a * v, w - b * v], ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Int.isUnit_iff, Matrix.det_fin_two_of]
      rcases huv with h | h
      · left
        simp only [D] at h
        have : 4 * (w * (w - b * v) - -(c * v) * (a * v)) = 4 * 1 := by
          have hu : u = w + w - b * v := by linarith
          subst hu
          linear_combination h
        linarith
      · right
        simp only [D] at h
        have : 4 * (w * (w - b * v) - -(c * v) * (a * v)) = 4 * (-1) := by
          have hu : u = w + w - b * v := by linarith
          subst hu
          linear_combination h
        linarith
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
      push_cast
      have hq : (a : ℝ) * θ ^ 2 - b * θ + c = 0 := by
        have : (2 * (a : ℝ)) * ((a : ℝ) * θ ^ 2 - b * θ + c) = 0 := by
          have e1 : (2 * (a : ℝ)) * ((a : ℝ) * θ ^ 2 - b * θ + c)
              = ((2 * a * θ) ^ 2 - 2 * b * (2 * a * θ) + 4 * a * c) / 2 := by ring
          rw [e1, hθ]
          rw [hDdef] at hs2
          linear_combination hs2 / 2
        rcases mul_eq_zero.1 this with h | h
        · exfalso; apply ha'; linarith
        · exact h
      linear_combination (-(v : ℝ)) * hq
    · simp only [φ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
      push_cast
      have : (a : ℝ) * v * θ = v * (b + s) / 2 := by rw [← hθ]; ring
      rw [this]
      have hu : (u : ℝ) = w + w - b * v := by
        have : u = w + w - b * v := by linarith
        rw [this]; push_cast; ring
      rw [hu]
      ring
    · simp; linarith
    · simp
    · simp
    · simp; linarith
