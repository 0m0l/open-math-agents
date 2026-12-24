import OMAStatements.S_oeis_a182755

-- Problem: A182755: Expansion of (1+35*x)/(1-90*x^2).
-- Upstream: formal-conjectures statements/oeis-a182755.lean:0 (declaration OMA.S_oeis_a182755.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: a(2k+1) = 90^k and a(2k+2) = 35*90^k. Put c = 90^k. For n odd the claim is about
-- c*(35c)*h | (36c)(c+h)(35c+h) with 35c < h < 90c; write h = pg, c = qg with p, q coprime: then
-- 35qp | 36(q+p)(35q+p), so q | 36 and p | 1260, and a kernel check of these finitely many
-- pairs finds none. For n even (35c, 90c, 35c < 90c < h < 3150c) the same gives
-- 126qp | 5(35q+p)(90q+p), q | 5, p | 15750, and again no pair. At h = a(n) the quotient is 130.

open OMA.S_oeis_a182755 in
theorem rec182755 (n : ℕ) : a (n + 3) = 90 * a (n + 1) := rfl

open OMA.S_oeis_a182755 in
theorem odd182755 (k : ℕ) : a (2 * k + 1) = 90 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, rec182755, ih]
    ring

open OMA.S_oeis_a182755 in
theorem even182755 (k : ℕ) : a (2 * k + 2) = 35 * 90 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = 2 * k + 1 + 3 by ring, rec182755,
      show 2 * k + 1 + 1 = 2 * k + 2 by ring, ih]
    ring

theorem finA182755 : ∀ q ∈ Nat.divisors 36, ∀ p ∈ Nat.divisors 1260,
    35 * q < p → p < 90 * q → ¬ (35 * q * p ∣ 36 * (q + p) * (35 * q + p)) := by
  decide +kernel

theorem finB182755 : ∀ q ∈ Nat.divisors 5, ∀ p ∈ Nat.divisors 15750,
    90 * q < p → p < 3150 * q → ¬ (126 * q * p ∣ 5 * (35 * q + p) * (90 * q + p)) := by
  decide +kernel

theorem normalized182755 (A B D R F L U c h : ℕ)
    (hAB : A*B = D*F) (hSum : A+B = R*F) (hF : 0 < F)
    (hc : 0 < c) (h₁ : L*c < h) (h₂ : h < U*c)
    (hd : A*c*(B*c)*h ∣ (A*c+B*c)*(A*c+h)*(B*c+h))
    (certificate : ∀ p q, q ∣ R → p ∣ R*A*B →
      L*q < p → p < U*q → ¬ D*q*p ∣ R*(A*q+p)*(B*q+p)) : False := by
  obtain ⟨g,p,q,hg,hcop,rfl,rfl⟩ :
      ∃ g p q : ℕ, 0 < g ∧ Nat.Coprime p q ∧ h = p*g ∧ c = q*g :=
    ⟨Nat.gcd h c, h / Nat.gcd h c, c / Nat.gcd h c, Nat.gcd_pos_of_pos_right h hc,
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right h hc),
      (Nat.div_mul_cancel (Nat.gcd_dvd_left h c)).symm,
      (Nat.div_mul_cancel (Nat.gcd_dvd_right h c)).symm⟩
  have hq : 0 < q := Nat.pos_of_ne_zero (fun e => by simp [e] at hc)
  have e₁ : A*(q*g)*(B*(q*g))*(p*g) = (D*q*p)*(F*q*g^3) := by
    calc
      _ = (A*B)*(q*p)*(q*g^3) := by ring
      _ = _ := by rw [hAB]; ring
  have e₂ : (A*(q*g)+B*(q*g))*(A*(q*g)+p*g)*(B*(q*g)+p*g) =
      (R*(A*q+p)*(B*q+p))*(F*q*g^3) := by
    calc
      _ = (A+B)*(A*q+p)*(B*q+p)*(q*g^3) := by ring
      _ = _ := by rw [hSum]; ring
  rw [e₁,e₂] at hd
  have hred := Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos (Nat.mul_pos hF hq) (pow_pos hg 3)) hd
  have hq' := dvd_trans (show q ∣ D*q*p from ⟨D*p,by ring⟩) hred
  have hp' := dvd_trans (dvd_mul_left p (D*q)) hred
  rw [show R*(A*q+p)*(B*q+p) = q*(R*A*B*q+R*(A+B)*p) + R*p^2 by ring] at hq'
  rw [show R*(A*q+p)*(B*q+p) = p*(R*(A+B)*q+R*p) + (R*A*B)*q^2 by ring] at hp'
  exact certificate p q
    ((Nat.Coprime.pow_right 2 hcop.symm).dvd_of_dvd_mul_right
      ((Nat.dvd_add_right (dvd_mul_right q _)).mp hq'))
    ((Nat.Coprime.pow_right 2 hcop).dvd_of_dvd_mul_right
      ((Nat.dvd_add_right (dvd_mul_right p _)).mp hp'))
    (Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_assoc] using h₁))
    (Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_assoc] using h₂)) hred

theorem keyA182755 (c h : ℕ) (hc : 0 < c) (h1 : 35 * c < h) (h2 : h < 90 * c)
    (hd : c * (35 * c) * h ∣ (c + 35 * c) * (c + h) * (35 * c + h)) : False := by
  refine normalized182755 1 35 35 36 1 35 90 c h rfl rfl (by decide) hc h1 h2
    (by simpa only [one_mul] using hd) ?_
  intro p q hq hp
  simp only [one_mul]
  exact finA182755 q (Nat.mem_divisors.mpr ⟨hq,by decide⟩) p
    (Nat.mem_divisors.mpr ⟨hp,by decide⟩)

theorem keyB182755 (c h : ℕ) (hc : 0 < c) (h1 : 90 * c < h) (h2 : h < 90 * (35 * c))
    (hd : 35 * c * (90 * c) * h ∣ (35 * c + 90 * c) * (35 * c + h) * (90 * c + h)) : False := by
  refine normalized182755 35 90 126 5 25 90 3150 c h rfl rfl (by decide) hc h1
    (by simpa only [← Nat.mul_assoc] using h2) hd ?_
  intro p q hq hp
  exact finB182755 q (Nat.mem_divisors.mpr ⟨hq,by decide⟩) p
    (Nat.mem_divisors.mpr ⟨hp,by decide⟩)

theorem caseA182755 (c : ℕ) (hc : 0 < c) :
    IsLeast {h : ℕ | 35 * c < h ∧
        c * (35 * c) * h ∣ (c + 35 * c) * (c + h) * (35 * c + h)} (90 * c) ∧
    (c + 35 * c) * (c + 90 * c) * (35 * c + 90 * c) = 130 * (c * (35 * c) * (90 * c)) := by
  refine ⟨⟨⟨by omega, 130, by ring⟩, ?_⟩, by ring⟩
  intro h hh
  obtain ⟨hlt, hdvd⟩ := hh
  by_contra hcon
  exact keyA182755 c h hc hlt (not_le.mp hcon) hdvd

theorem caseB182755 (c : ℕ) (hc : 0 < c) :
    IsLeast {h : ℕ | 90 * c < h ∧
        35 * c * (90 * c) * h ∣ (35 * c + 90 * c) * (35 * c + h) * (90 * c + h)} (90 * (35 * c)) ∧
    (35 * c + 90 * c) * (35 * c + 90 * (35 * c)) * (90 * c + 90 * (35 * c)) =
      130 * (35 * c * (90 * c) * (90 * (35 * c))) := by
  refine ⟨⟨⟨by omega, 130, by ring⟩, ?_⟩, by ring⟩
  intro h hh
  obtain ⟨hlt, hdvd⟩ := hh
  by_contra hcon
  exact keyB182755 c h hc hlt (not_le.mp hcon) hdvd

open OMA.S_oeis_a182755 in
theorem OMA.solution : type_of% @OMA.S_oeis_a182755.main := by
  intro n hn
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 3 ∨ n = 2 * k + 4 := ⟨(n - 3) / 2, by omega⟩
  · have e3 : a (2 * k + 3) = 90 * 90 ^ k := by rw [rec182755, odd182755]
    rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, show 2 * k + 3 - 2 = 2 * k + 1 by omega, e3,
      even182755, odd182755]
    exact caseA182755 (90 ^ k) (pow_pos (by norm_num) k)
  · have e3 : a (2 * k + 3) = 90 * 90 ^ k := by rw [rec182755, odd182755]
    have e4 : a (2 * k + 4) = 90 * (35 * 90 ^ k) := by
      rw [show 2 * k + 4 = 2 * k + 1 + 3 by ring, rec182755,
        show 2 * k + 1 + 1 = 2 * k + 2 by ring, even182755]
    rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega, show 2 * k + 4 - 2 = 2 * k + 2 by omega, e3, e4,
      even182755]
    exact caseB182755 (90 ^ k) (pow_pos (by norm_num) k)
