import OMAStatements.S_mo_477497
open OMA.S_mo_477497
namespace OMAAux_S_mo_477497
theorem circ_unique (o c e a d : ℂ) (ha : ‖o - e‖ = ‖o - a‖) (hd : ‖o - e‖ = ‖o - d‖)
    (ha' : ‖c - e‖ = ‖c - a‖) (hd' : ‖c - e‖ = ‖c - d‖)
    (hind : ∀ s t : ℝ, (s:ℂ) * (a - e) + (t:ℂ) * (d - e) = 0 → s = 0 ∧ t = 0) : o = c := by
  have sq : ∀ x y : ℂ, ‖x‖ = ‖y‖ → x.re^2 + x.im^2 = y.re^2 + y.im^2 := by
    intro x y h
    have := congrArg (fun z => z^2) h
    simp only [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  have key : ∀ x : ℂ, ‖o - e‖ = ‖o - x‖ → ‖c - e‖ = ‖c - x‖ →
      (o - c).re * (x - e).re + (o - c).im * (x - e).im = 0 := by
    intro x h1 h2
    have s1 := sq _ _ h1
    have s2 := sq _ _ h2
    simp only [Complex.sub_re, Complex.sub_im] at s1 s2 ⊢
    nlinarith
  by_contra hne
  set w := o - c with hw
  have hw0 : w ≠ 0 := sub_ne_zero.2 hne
  have hn : w.re^2 + w.im^2 ≠ 0 := by
    intro h
    apply hw0
    have h1 : w.re = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    have h2 : w.im = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    exact Complex.ext h1 h2
  have par : ∀ x : ℂ, w.re * x.re + w.im * x.im = 0 →
      x = (((w.re * x.im - w.im * x.re)/(w.re^2+w.im^2) : ℝ) : ℂ) * (Complex.I * w) := by
    intro x hx
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp
      linear_combination w.re * hx
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp
      linear_combination w.im * hx
  have p1 := par _ (key a ha ha')
  have p2 := par _ (key d hd hd')
  set α := (w.re * (a - e).im - w.im * (a - e).re)/(w.re^2+w.im^2) with hα
  set β := (w.re * (d - e).im - w.im * (d - e).re)/(w.re^2+w.im^2) with hβ
  have h0 := hind β (-α) (by
    rw [p1, p2]
    push_cast
    ring)
  have hα0 : α = 0 := neg_eq_zero.1 h0.2
  rw [hα0, Complex.ofReal_zero, zero_mul] at p1
  have := hind 1 0 (by rw [p1]; simp)
  exact one_ne_zero this.1
theorem two_sub (p : ℂ) (hp : p.re = 1) : ‖p - 2‖ = ‖p‖ := by
  have h : p - 2 = -(starRingEnd ℂ p) := by
    apply Complex.ext
    · simp [hp]; norm_num
    · simp
  rw [h, norm_neg, Complex.norm_conj]
theorem core (A B C D E F O₁ O₂ O₃ O₄ : ℂ) (s1 r1 s2 r2 : ℝ)
    (e1 : E = A + s1 * (B - A)) (e2 : E = C + r1 * (D - C))
    (f1 : F = A + s2 * (D - A)) (f2 : F = B + r2 * (C - B))
    (i1 : ∀ s t : ℝ, (s:ℂ) * (A - E) + (t:ℂ) * (D - E) = 0 → s = 0 ∧ t = 0)
    (i2 : ∀ s t : ℝ, (s:ℂ) * (B - E) + (t:ℂ) * (C - E) = 0 → s = 0 ∧ t = 0)
    (i3 : ∀ s t : ℝ, (s:ℂ) * (A - F) + (t:ℂ) * (B - F) = 0 → s = 0 ∧ t = 0)
    (i4 : ∀ s t : ℝ, (s:ℂ) * (C - F) + (t:ℂ) * (D - F) = 0 → s = 0 ∧ t = 0)
    (h1 : ‖O₁ - E‖ = ‖O₁ - A‖ ∧ ‖O₁ - E‖ = ‖O₁ - D‖)
    (h2 : ‖O₂ - E‖ = ‖O₂ - B‖ ∧ ‖O₂ - E‖ = ‖O₂ - C‖)
    (h3 : ‖O₃ - F‖ = ‖O₃ - A‖ ∧ ‖O₃ - F‖ = ‖O₃ - B‖)
    (h4 : ‖O₄ - F‖ = ‖O₄ - C‖ ∧ ‖O₄ - F‖ = ‖O₄ - D‖) :
    ∃ X Y Z : ℂ, ∃ R : ℝ,
      ‖X - E‖ = R ∧ ‖X - O₁‖ = R ∧ ‖X - O₂‖ = R ∧ ‖Y - F‖ = R ∧ ‖Y - O₃‖ = R ∧ ‖Y - O₄‖ = R ∧
      ‖Z - O₁‖ = R ∧ ‖Z - O₂‖ = R ∧ ‖Z - O₃‖ = R ∧ ‖Z - O₄‖ = R := by
  have nz : ∀ x y : ℂ, (∀ s t : ℝ, (s:ℂ) * x + (t:ℂ) * y = 0 → s = 0 ∧ t = 0) →
      x ≠ 0 ∧ y ≠ 0 ∧ x - y ≠ 0 := by
    intro x y h
    refine ⟨fun hx => ?_, fun hy => ?_, fun hxy => ?_⟩
    · exact one_ne_zero (h 1 0 (by rw [hx]; simp)).1
    · exact one_ne_zero (h 0 1 (by rw [hy]; simp)).2
    · refine one_ne_zero (h 1 (-1) ?_).1
      push_cast
      linear_combination hxy
  have hAD : A - D ≠ 0 := by
    have := (nz _ _ i1).2.2
    intro h; apply this; linear_combination h
  have hBC : B - C ≠ 0 := by
    have := (nz _ _ i2).2.2
    intro h; apply this; linear_combination h
  have hAB : A - B ≠ 0 := by
    have := (nz _ _ i3).2.2
    intro h; apply this; linear_combination h
  have hDC : D - C ≠ 0 := by
    have := (nz _ _ i4).2.2
    intro h; apply this; linear_combination -h
  set q1 := (A - B)/(D - C) with hq1
  set q2 := (A - D)/(B - C) with hq2
  have m1 : q1 * (D - C) = A - B := div_mul_cancel₀ _ hDC
  have m2 : q2 * (B - C) = A - D := div_mul_cancel₀ _ hBC
  have im1 : q1.im ≠ 0 := by
    intro h
    set κ := q1.re with hκ
    have hk : q1 = (κ:ℂ) := Complex.ext (by simp [hκ]) (by simpa using h)
    rw [hk] at m1
    have x1 : E - A = -((s1 * κ : ℝ):ℂ) * (D - C) := by
      push_cast
      linear_combination e1 + (s1:ℂ) * m1
    have x2 : E - D = ((r1 - 1 : ℝ):ℂ) * (D - C) := by
      push_cast
      linear_combination e2
    have h0 := i1 (r1 - 1) (s1 * κ) (by
      have a1 : A - E = ((s1 * κ : ℝ):ℂ) * (D - C) := by linear_combination -x1
      have a2 : D - E = -(((r1 - 1 : ℝ):ℂ) * (D - C)) := by linear_combination -x2
      rw [a1, a2]; ring)
    have hr : r1 = 1 := by linarith [h0.1]
    apply (nz _ _ i1).2.1
    rw [hr] at x2
    simp at x2
    linear_combination -x2
  have im2 : q2.im ≠ 0 := by
    intro h
    set κ := q2.re with hκ
    have hk : q2 = (κ:ℂ) := Complex.ext (by simp [hκ]) (by simpa using h)
    rw [hk] at m2
    have x1 : A - F = ((s2 * κ : ℝ):ℂ) * (B - C) := by
      push_cast
      linear_combination -f1 - (s2:ℂ) * m2
    have x2 : B - F = ((r2 : ℝ):ℂ) * (B - C) := by
      linear_combination -f2
    have h0 := i3 r2 (-(s2 * κ)) (by
      rw [x1, x2]; push_cast; ring)
    apply (nz _ _ i3).2.1
    rw [x2, h0.1]; simp
  have hden : A + C - B - D ≠ 0 := by
    intro h
    apply im1
    have : q1 = 1 := by
      rw [hq1, div_eq_one_iff_eq hDC]
      linear_combination h
    rw [this]; simp
  set M := (A * C - B * D)/(A + C - B - D) with hM
  have mM : M * (A + C - B - D) = A * C - B * D := div_mul_cancel₀ _ hden
  set a := A - M with ha
  set b := B - M with hb
  set c := C - M with hc
  set d := D - M with hd
  have hac : a * c = b * d := by
    simp only [ha, hb, hc, hd]
    linear_combination -mM
  have fa : a * (A + C - B - D) = (A - B) * (A - D) := by
    simp only [ha]; linear_combination -mM
  have fb : b * (A + C - B - D) = (A - B) * (B - C) := by
    simp only [hb]; linear_combination -mM
  have fd : d * (A + C - B - D) = (A - D) * (D - C) := by
    simp only [hd]; linear_combination -mM
  have ha0 : a ≠ 0 := by
    intro h; rw [h, zero_mul] at fa; exact mul_ne_zero hAB hAD fa.symm
  have hb0 : b ≠ 0 := by
    intro h; rw [h, zero_mul] at fb; exact mul_ne_zero hAB hBC fb.symm
  have hd0 : d ≠ 0 := by
    intro h; rw [h, zero_mul] at fd; exact mul_ne_zero hAD hDC fd.symm
  have r1d : q1 * d = a := by
    apply mul_right_cancel₀ hden
    rw [mul_assoc, fd, fa]
    linear_combination (A - D) * m1
  have r2b : q2 * b = a := by
    apply mul_right_cancel₀ hden
    rw [mul_assoc, fb, fa]
    linear_combination (A - B) * m2
  have mkp : ∀ q : ℂ, q.im ≠ 0 → ∃ p : ℂ, p.re = 1 ∧ (q * p).re = 1 := by
    intro q hq
    refine ⟨⟨1, (q.re - 1)/q.im⟩, rfl, ?_⟩
    rw [Complex.mul_re]
    show q.re * 1 - q.im * ((q.re - 1)/q.im) = 1
    field_simp
    ring
  obtain ⟨p2, hp2, hp1⟩ := mkp q1 im1
  obtain ⟨p4, hp4, hp3⟩ := mkp q2 im2
  set p1 := q1 * p2 with dp1
  set p3 := q2 * p4 with dp3
  have n0 : ∀ p : ℂ, p.re = 1 → p ≠ 0 := by
    intro p hp h
    rw [h] at hp
    simp at hp
  have p20 := n0 _ hp2
  have p40 := n0 _ hp4
  have p10 := n0 _ hp1
  have p30 := n0 _ hp3
  set l := b * d / (a * p2 * p4) with hl
  have Ec : c = l * p2 * p4 := by
    rw [hl]
    field_simp
    linear_combination hac
  have Ea : a = l * p1 * p3 := by
    have : l * p1 * p3 = (q1 * d) * (q2 * b) / a := by
      rw [hl, dp1, dp3]; field_simp
    rw [this, r1d, r2b]
    field_simp
  have Eb : b = l * p1 * p4 := by
    have : l * p1 * p4 = (q1 * d) * b / a := by
      rw [hl, dp1]; field_simp
    rw [this, r1d]
    field_simp
  have Ed : d = l * p2 * p3 := by
    have : l * p2 * p3 = (q2 * b) * d / a := by
      rw [hl, dp3]; field_simp
    rw [this, r2b]
    field_simp
  have EA : A = M + l * p1 * p3 := by rw [← Ea, ha]; ring
  have EB : B = M + l * p1 * p4 := by rw [← Eb, hb]; ring
  have EC : C = M + l * p2 * p4 := by rw [← Ec, hc]; ring
  have ED : D = M + l * p2 * p3 := by rw [← Ed, hd]; ring
  have cancel : ∀ x y : ℂ, ∀ s r : ℝ, x.re = 1 → y.re = 1 → (s:ℂ) * (y - x) = (r:ℂ) * (y - x) →
      x ≠ y → s = r := by
    intro x y s r _ _ h hxy
    exact_mod_cast mul_right_cancel₀ (sub_ne_zero.2 hxy.symm) h
  have EE : E = M + l * p1 * p2 := by
    have key : ‖(0:ℂ)‖ = 0 := norm_zero
    have u1 : E = M + l * p1 * (p3 + s1 * (p4 - p3)) := by
      rw [e1, EA, EB]; ring
    have u2 : E = M + l * p2 * (p4 + r1 * (p3 - p4)) := by
      rw [e2, EC, ED]; ring
    have hl0 : l ≠ 0 := by
      rw [hl]
      exact div_ne_zero (mul_ne_zero hb0 hd0) (mul_ne_zero (mul_ne_zero ha0 p20) p40)
    have u3 : p1 * (p3 + s1 * (p4 - p3)) = p2 * (p4 + r1 * (p3 - p4)) := by
      apply mul_left_cancel₀ hl0
      linear_combination u2 - u1
    set u := p3 + s1 * (p4 - p3) with hu
    set v := p4 + r1 * (p3 - p4) with hv
    have ure : u.re = 1 := by
      rw [hu]; simp [hp3, hp4]
    have vre : v.re = 1 := by
      rw [hv]; simp [hp3, hp4]
    have hp12 : p1 ≠ p2 := by
      intro h
      apply im1
      have : q1 = 1 := by
        have h' : q1 * p2 = 1 * p2 := by rw [one_mul, ← dp1]; exact h
        exact mul_right_cancel₀ p20 h'
      rw [this]; simp
    have hv2 : v = p1 := by
      have x := congrArg Complex.re u3
      have y := congrArg Complex.im u3
      simp only [Complex.mul_re, Complex.mul_im, ure, vre, hp1, hp2] at x y
      have hi : p1.im ≠ p2.im := fun h => hp12 (Complex.ext (by rw [hp1, hp2]) h)
      have huv : u.im = p2.im ∧ v.im = p1.im := by
        have z1 : p1.im * u.im = p2.im * v.im := by linarith
        have z2 : u.im + p1.im = v.im + p2.im := by linarith
        have z3 : (p1.im - p2.im) * (u.im - p2.im) = 0 := by
          linear_combination z1 - p2.im * z2
        have z4 : u.im = p2.im := by
          rcases mul_eq_zero.1 z3 with h | h
          · exact absurd (sub_eq_zero.1 h) hi
          · exact sub_eq_zero.1 h
        refine ⟨z4, ?_⟩
        linarith
      exact Complex.ext (by rw [vre, hp1]) huv.2
    rw [u2, hv2]; ring
  have FF : F = M + l * p3 * p4 := by
    have u1 : F = M + l * p3 * (p1 + s2 * (p2 - p1)) := by
      rw [f1, EA, ED]; ring
    have u2 : F = M + l * p4 * (p1 + r2 * (p2 - p1)) := by
      rw [f2, EB, EC]; ring
    have hl0 : l ≠ 0 := by
      rw [hl]
      exact div_ne_zero (mul_ne_zero hb0 hd0) (mul_ne_zero (mul_ne_zero ha0 p20) p40)
    have u3 : p3 * (p1 + s2 * (p2 - p1)) = p4 * (p1 + r2 * (p2 - p1)) := by
      apply mul_left_cancel₀ hl0
      linear_combination u2 - u1
    set u := p1 + s2 * (p2 - p1) with hu
    set v := p1 + r2 * (p2 - p1) with hv
    have ure : u.re = 1 := by
      rw [hu]; simp [hp1, hp2]
    have vre : v.re = 1 := by
      rw [hv]; simp [hp1, hp2]
    have hp34 : p3 ≠ p4 := by
      intro h
      apply im2
      have : q2 = 1 := by
        have h' : q2 * p4 = 1 * p4 := by rw [one_mul, ← dp3]; exact h
        exact mul_right_cancel₀ p40 h'
      rw [this]; simp
    have hv2 : u = p4 := by
      have x := congrArg Complex.re u3
      have y := congrArg Complex.im u3
      simp only [Complex.mul_re, Complex.mul_im, ure, vre, hp3, hp4] at x y
      have hi : p3.im ≠ p4.im := fun h => hp34 (Complex.ext (by rw [hp3, hp4]) h)
      have z1 : p3.im * u.im = p4.im * v.im := by linarith
      have z2 : u.im + p3.im = v.im + p4.im := by linarith
      have z3 : (p3.im - p4.im) * (u.im - p4.im) = 0 := by
        linear_combination z1 - p4.im * z2
      have z4 : u.im = p4.im := by
        rcases mul_eq_zero.1 z3 with h | h
        · exact absurd (sub_eq_zero.1 h) hi
        · exact sub_eq_zero.1 h
      exact Complex.ext (by rw [ure, hp4]) z4
    rw [u1, hv2]
  have iso : ∀ x p : ℂ, p.re = 1 → ‖x * (p - 2)‖ = ‖x * p‖ := by
    intro x p hp
    rw [norm_mul, norm_mul, two_sub p hp]
  have centre : ∀ x y z : ℂ, x.re = 1 → y.re = 1 → z.re = 1 →
      ‖(M + l * x * y * z / 2) - (M + l * x * y)‖ = ‖l * x * y * z / 2‖ ∧
      ‖(M + l * x * y * z / 2) - (M + l * x * z)‖ = ‖l * x * y * z / 2‖ ∧
      ‖(M + l * x * y * z / 2) - (M + l * y * z)‖ = ‖l * x * y * z / 2‖ := by
    intro x y z hx hy hz
    refine ⟨?_, ?_, ?_⟩
    · have e : (M + l * x * y * z / 2) - (M + l * x * y) = (l * x * y / 2) * (z - 2) := by ring
      have e' : l * x * y * z / 2 = (l * x * y / 2) * z := by ring
      rw [e, e', iso _ _ hz]
    · have e : (M + l * x * y * z / 2) - (M + l * x * z) = (l * x * z / 2) * (y - 2) := by ring
      have e' : l * x * y * z / 2 = (l * x * z / 2) * y := by ring
      rw [e, e', iso _ _ hy]
    · have e : (M + l * x * y * z / 2) - (M + l * y * z) = (l * y * z / 2) * (x - 2) := by ring
      have e' : l * x * y * z / 2 = (l * y * z / 2) * x := by ring
      rw [e, e', iso _ _ hx]
  have C1 : O₁ = M + l * p1 * p2 * p3 / 2 := by
    obtain ⟨c1, c2, c3⟩ := centre p1 p2 p3 hp1 hp2 hp3
    rw [← EE] at c1
    rw [← EA] at c2
    rw [← ED] at c3
    exact circ_unique _ _ E A D h1.1 h1.2 (c1.trans c2.symm) (c1.trans c3.symm) i1
  have C2 : O₂ = M + l * p1 * p2 * p4 / 2 := by
    obtain ⟨c1, c2, c3⟩ := centre p1 p2 p4 hp1 hp2 hp4
    rw [← EE] at c1
    rw [← EB] at c2
    rw [← EC] at c3
    exact circ_unique _ _ E B C h2.1 h2.2 (c1.trans c2.symm) (c1.trans c3.symm) i2
  have C3 : O₃ = M + l * p1 * p3 * p4 / 2 := by
    obtain ⟨c1, c2, c3⟩ := centre p1 p3 p4 hp1 hp3 hp4
    rw [← EA] at c1
    rw [← EB] at c2
    rw [← FF] at c3
    exact circ_unique _ _ F A B h3.1 h3.2 (c3.trans c1.symm) (c3.trans c2.symm) i3
  have C4 : O₄ = M + l * p2 * p3 * p4 / 2 := by
    obtain ⟨c1, c2, c3⟩ := centre p2 p3 p4 hp2 hp3 hp4
    rw [← ED] at c1
    rw [← EC] at c2
    rw [← FF] at c3
    exact circ_unique _ _ F C D h4.1 h4.2 (c3.trans c2.symm) (c3.trans c1.symm) i4
  set P := l * p1 * p2 * p3 * p4 / 4 with hP
  set Z := M + P with hZ
  have z1 : ‖Z - O₁‖ = ‖P‖ := by
    have e : Z - O₁ = (l * p1 * p2 * p3 / 4) * (p4 - 2) := by rw [hZ, hP, C1]; ring
    have e' : P = (l * p1 * p2 * p3 / 4) * p4 := by rw [hP]; ring
    rw [e, e', iso _ _ hp4]
  have z2 : ‖Z - O₂‖ = ‖P‖ := by
    have e : Z - O₂ = (l * p1 * p2 * p4 / 4) * (p3 - 2) := by rw [hZ, hP, C2]; ring
    have e' : P = (l * p1 * p2 * p4 / 4) * p3 := by rw [hP]; ring
    rw [e, e', iso _ _ hp3]
  have z3 : ‖Z - O₃‖ = ‖P‖ := by
    have e : Z - O₃ = (l * p1 * p3 * p4 / 4) * (p2 - 2) := by rw [hZ, hP, C3]; ring
    have e' : P = (l * p1 * p3 * p4 / 4) * p2 := by rw [hP]; ring
    rw [e, e', iso _ _ hp2]
  have z4 : ‖Z - O₄‖ = ‖P‖ := by
    have e : Z - O₄ = (l * p2 * p3 * p4 / 4) * (p1 - 2) := by rw [hZ, hP, C4]; ring
    have e' : P = (l * p2 * p3 * p4 / 4) * p1 := by rw [hP]; ring
    rw [e, e', iso _ _ hp1]
  have prodnorm : ∀ x y z w : ℂ, y.re = 1 → z.re = 1 → ‖x * (y - 2) * (z - 2)‖ = ‖x * y * z‖ := by
    intro x y z _ hy hz
    simp only [norm_mul, two_sub y hy, two_sub z hz]
  refine ⟨O₁ + O₂ - Z, O₃ + O₄ - Z, Z, ‖P‖, ?_, ?_, ?_, ?_, ?_, ?_, z1, z2, z3, z4⟩
  · have e : O₁ + O₂ - Z - E = -((l * p1 * p2 / 4) * (p3 - 2) * (p4 - 2)) := by
      rw [C1, C2, hZ, hP, EE]; ring
    have e' : P = (l * p1 * p2 / 4) * p3 * p4 := by rw [hP]; ring
    rw [e, norm_neg, e', prodnorm _ p3 p4 0 hp3 hp4]
  · have e : O₁ + O₂ - Z - O₁ = -(Z - O₂) := by ring
    rw [e, norm_neg, z2]
  · have e : O₁ + O₂ - Z - O₂ = -(Z - O₁) := by ring
    rw [e, norm_neg, z1]
  · have e : O₃ + O₄ - Z - F = -((l * p3 * p4 / 4) * (p1 - 2) * (p2 - 2)) := by
      rw [C3, C4, hZ, hP, FF]; ring
    have e' : P = (l * p3 * p4 / 4) * p1 * p2 := by rw [hP]; ring
    rw [e, norm_neg, e', prodnorm _ p1 p2 0 hp1 hp2]
  · have e : O₃ + O₄ - Z - O₃ = -(Z - O₄) := by ring
    rw [e, norm_neg, z4]
  · have e : O₃ + O₄ - Z - O₄ = -(Z - O₃) := by ring
    rw [e, norm_neg, z3]
theorem main_aux : ∀ (A B C D E F O₁ O₂ O₃ O₄ : EuclideanSpace ℝ (Fin 2)),
    E ∈ line[ℝ, A, B] → E ∈ line[ℝ, C, D] → F ∈ line[ℝ, A, D] → F ∈ line[ℝ, B, C] →
    AffineIndependent ℝ ![E, A, D] → AffineIndependent ℝ ![E, B, C] →
    AffineIndependent ℝ ![F, A, B] → AffineIndependent ℝ ![F, C, D] →
    (dist O₁ E = dist O₁ A ∧ dist O₁ E = dist O₁ D) → (dist O₂ E = dist O₂ B ∧ dist O₂ E = dist O₂ C) →
    (dist O₃ F = dist O₃ A ∧ dist O₃ F = dist O₃ B) → (dist O₄ F = dist O₄ C ∧ dist O₄ F = dist O₄ D) →
    ∃ X Y Z : EuclideanSpace ℝ (Fin 2), ∃ R : ℝ,
      dist X E = R ∧ dist X O₁ = R ∧ dist X O₂ = R ∧ dist Y F = R ∧ dist Y O₃ = R ∧ dist Y O₄ = R ∧
      dist Z O₁ = R ∧ dist Z O₂ = R ∧ dist Z O₃ = R ∧ dist Z O₄ = R  := by
  intro A B C D E F O₁ O₂ O₃ O₄ hE1 hE2 hF1 hF2 a1 a2 a3 a4 h1 h2 h3 h4
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have line : ∀ P Q R : EuclideanSpace ℝ (Fin 2), P ∈ line[ℝ, Q, R] →
      ∃ s : ℝ, φ P = φ Q + (s:ℂ) * (φ R - φ Q) := by
    intro P Q R h
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
    refine ⟨s, ?_⟩
    rw [← hs, AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, Complex.real_smul, add_comm]
  have ind : ∀ P Q R : EuclideanSpace ℝ (Fin 2), AffineIndependent ℝ ![P, Q, R] →
      ∀ s t : ℝ, (s:ℂ) * (φ Q - φ P) + (t:ℂ) * (φ R - φ P) = 0 → s = 0 ∧ t = 0 := by
    intro P Q R h s t hst
    have h' : s • (Q - P) + t • (R - P) = 0 := by
      apply φ.injective
      rw [map_add, map_smul, map_smul, map_sub, map_sub, map_zero, Complex.real_smul,
        Complex.real_smul]
      exact hst
    have h0 := affineIndependent_iff.1 h Finset.univ ![-(s+t), s, t]
      (by simp [Fin.sum_univ_three]) (by
        simp [Fin.sum_univ_three]
        rw [← h']
        module)
    exact ⟨h0 1 (Finset.mem_univ _), h0 2 (Finset.mem_univ _)⟩
  have dd : ∀ P Q : EuclideanSpace ℝ (Fin 2), dist P Q = ‖φ P - φ Q‖ := by
    intro P Q
    rw [← dist_eq_norm, φ.dist_map]
  have rot : ∀ P Q R : EuclideanSpace ℝ (Fin 2), AffineIndependent ℝ ![P, Q, R] →
      ∀ s t : ℝ, (s:ℂ) * (φ Q - φ P) + (t:ℂ) * (φ R - φ P) = 0 → s = 0 ∧ t = 0 := ind
  obtain ⟨s1, e1⟩ := line _ _ _ hE1
  obtain ⟨r1, e2⟩ := line _ _ _ hE2
  obtain ⟨s2, f1⟩ := line _ _ _ hF1
  obtain ⟨r2, f2⟩ := line _ _ _ hF2
  have swapE : ∀ P Q R : EuclideanSpace ℝ (Fin 2), AffineIndependent ℝ ![P, Q, R] →
      ∀ s t : ℝ, (s:ℂ) * (φ Q - φ P) + (t:ℂ) * (φ R - φ P) = 0 → s = 0 ∧ t = 0 := ind
  have i3 : ∀ s t : ℝ, (s:ℂ) * (φ A - φ F) + (t:ℂ) * (φ B - φ F) = 0 → s = 0 ∧ t = 0 :=
    ind F A B a3
  have i4 : ∀ s t : ℝ, (s:ℂ) * (φ C - φ F) + (t:ℂ) * (φ D - φ F) = 0 → s = 0 ∧ t = 0 :=
    ind F C D a4
  simp only [dd] at h1 h2 h3 h4
  obtain ⟨X, Y, Z, R, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ :=
    core (φ A) (φ B) (φ C) (φ D) (φ E) (φ F) (φ O₁) (φ O₂) (φ O₃) (φ O₄) s1 r1 s2 r2 e1 e2 f1 f2
      (ind E A D a1) (ind E B C a2) i3 i4 h1 h2 h3 h4
  refine ⟨φ.symm X, φ.symm Y, φ.symm Z, R, ?_⟩
  simp only [dd, LinearIsometryEquiv.apply_symm_apply]
  exact ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩
end OMAAux_S_mo_477497

theorem OMA.solution : type_of% @OMA.S_mo_477497.main := by exact @OMAAux_S_mo_477497.main_aux
