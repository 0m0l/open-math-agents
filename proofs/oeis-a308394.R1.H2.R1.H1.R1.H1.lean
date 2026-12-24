import OMAReductions.R_oeis_a308394_R1_H2_R1_H1_R1
-- Credit: @evstki

private lemma gap (p q m : ℕ) (h : p^10 + q = q^3 + p)
    (a : m^3 + p < p^10 + m) (b : p^10 + (m+1) < (m+1)^3 + p) : False := by
  have mono (x y : ℕ) (hxy : x ≤ y) : x^3 + y ≤ y^3 + x := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have hd : d ≤ d^3 := Nat.le_self_pow (by decide) _
    nlinarith only [hd, Nat.zero_le (x^2*d), Nat.zero_le (x*d^2)]
  rcases le_or_gt q m with hq | hq
  · have := mono q m hq
    omega
  · have := mono (m+1) q hq
    omega

private lemma large (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (a : 2 < p) (b : p < q) (h : p^10 + q = q^3 + p) : 120 ≤ p := by
  have odd8 (x : ℕ) (hx : x.Prime) (hh : 2 < x) : (x : ZMod 8).val % 2 = 1 := by
    rw [ZMod.val_natCast]
    have := hx.eq_two_or_odd
    omega
  have hm : (p : ZMod 8)^10 + q = (q : ZMod 8)^3 + p := by
    simpa using congrArg (fun n : ℕ => (n : ZMod 8)) h
  have test : ∀ u v : ZMod 8, u.val % 2 = 1 → v.val % 2 = 1 →
      u^10 + v = v^3 + u → u.val = 1 := by decide
  have r := test _ _ (odd8 p hp a) (odd8 q hq (a.trans b)) hm
  rw [ZMod.val_natCast] at r
  by_contra! lt
  have cases' : ∀ i : Fin 120, i.val % 8 = 1 → i.val.Prime →
      i.val = 17 ∨ i.val = 41 ∨ i.val = 73 ∨ i.val = 89 ∨ i.val = 97 ∨ i.val = 113 := by
    decide
  have c : p = 17 ∨ p = 41 ∨ p = 73 ∨ p = 89 ∨ p = 97 ∨ p = 113 :=
    cases' ⟨p, lt⟩ r hp
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap _ _ 12632 h (by decide) (by decide)
  · exact gap _ _ 237654 h (by decide) (by decide)
  · exact gap _ _ 1625833 h (by decide) (by decide)
  · exact gap _ _ 3147506 h (by decide) (by decide)
  · exact gap _ _ 4193459 h (by decide) (by decide)
  · exact gap _ _ 6975812 h (by decide) (by decide)

private def liftRoot (p e : ℤ) := 128*e - 64*p - 48*e*p^2 - 64*p^3 - 105*e*p^4

private lemma lifted (p e : ℤ) (he : e = 1 ∨ e = -1) :
    p^5 ∣ liftRoot p e ^ 3 - 128^2 * liftRoot p e + 128^3*p := by
  refine ⟨6291456 + 2863104*e*p + 1996800*p^2 + 337536*e*p^3 -
    4314304*p^4 - 2877840*e*p^5 - 2116800*p^6 - 1157625*e*p^7, ?_⟩
  unfold liftRoot
  rcases he with rfl | rfl <;> ring

private lemma bound (p q : ℤ) (a : 120 ≤ p) (b : p < q)
    (h : p^10 + q = q^3 + p) : 128*q < 10*p^4 := by
  have qp : 0 < q := by omega
  have pp : 0 < p := by omega
  have c : q^3 < 2*p^10 := by
    nlinarith [mul_nonneg (show 0 ≤ q^2 - 2 by nlinarith) qp.le]
  have d := mul_lt_mul_of_pos_right (show (4200 : ℤ) < p^2 by nlinarith)
    (show 0 < p^10 by positivity)
  by_contra! bad
  linarith only [c, d, pow_pos pp 10, pow_le_pow_left₀ (by positivity) bad 3]

private lemma finish (p x e : ℤ) (a : 120 ≤ p) (b : 0 < x) (c : x < 10*p^4)
    (he : e = 1 ∨ e = -1) (hd : p^5 ∣ x - liftRoot p e) : False := by
  have pp : 0 < p := by omega
  have h (n : ℕ) := mul_le_mul_of_nonneg_right a (pow_nonneg pp.le n)
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  unfold liftRoot at hd
  rcases he with rfl | rfl
  · have l := Int.le_of_dvd (by unfold liftRoot; linarith : 0 < x - liftRoot p 1) hd
    unfold liftRoot at l
    linarith
  · have l := Int.le_of_dvd (by unfold liftRoot; linarith : 0 < -(x - liftRoot p (-1))) (dvd_neg.mpr hd)
    unfold liftRoot at l
    linarith

theorem OMA.solution : OMA.R_oeis_a308394_R1_H2_R1_H1_R1.H1 := by
  intro p q hp hq a b h
  have big := large p q hp hq a b h
  have A : 120 ≤ (p : ℤ) := by exact_mod_cast big
  have B : (p : ℤ) < q := by exact_mod_cast b
  have H : (p : ℤ)^10 + q = (q : ℤ)^3 + p := by exact_mod_cast h
  let _ : Fact p.Prime := ⟨hp⟩
  have nz : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hv
    rcases (Nat.dvd_prime hq).mp hv with h1 | h1 <;> omega
  have eq : (p : ZMod p)^10 + q = (q : ZMod p)^3 + p := by
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) h
  rw [ZMod.natCast_self] at eq
  have fac : (q : ZMod p) * ((q : ZMod p) - 1) * ((q : ZMod p) + 1) = 0 := by
    linear_combination -eq
  obtain ⟨e, he, er⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (q : ZMod p) = e := by
    rcases mul_eq_zero.mp fac with h1 | h1
    · exact ⟨1, Or.inl rfl, by simpa using sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left nz)⟩
    · exact ⟨-1, Or.inr rfl, by simpa using eq_neg_of_add_eq_zero_left h1⟩
  let x : ℤ := 128*q
  let t := liftRoot p e
  have dx : (p : ℤ)^5 ∣ x^3 - 128^2*x + 128^3*p := by
    refine ⟨128^3*(p : ℤ)^5, ?_⟩
    unfold x
    linear_combination -128^3 * H
  have prod : (p : ℤ)^5 ∣ (x-t)*(x^2+x*t+t^2-128^2) := by
    have iden : (x-t)*(x^2+x*t+t^2-128^2) =
        (x^3 - 128^2*x + 128^3*p) - (t^3 - 128^2*t + 128^3*p) := by ring
    rw [iden]
    exact dvd_sub dx (lifted p e he)
  have nd : ¬ (p : ℤ) ∣ x^2+x*t+t^2-128^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have two : (2 : ZMod p) ≠ 0 := by
      have z := mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) a)
      simpa using z
    have ne := pow_ne_zero 15 two
    unfold x t liftRoot
    push_cast
    rw [ZMod.natCast_self, er]
    intro hz
    apply ne
    rcases he with rfl | rfl <;> push_cast at hz <;> linear_combination hz
  exact finish p x e A (by unfold x; have : 0 < q := hq.pos; positivity)
    (bound p q A B H) he ((Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right 5 nd prod)
