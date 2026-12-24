import OMAStatements.S_oeis_a236306

/-!
Reduction oeis-a236306.R1 of A236306 (for every prime p > 7 there is a prime q < p with both
q and q! primitive roots modulo p).
The lemmas adapt the merged sibling reduction oeis-a234972.R1 (credit: @speech115).
For p - 1 a power of two (p >= 17) the prime q = 3 works (3 and 3! = 6 = 2*3 are nonsquares).
For safe primes p = 2r+1 > 7: q = 2 works when p = 3 (mod 8), q = 5 works when p = 7 (mod 8)
and p = 2, 3 (mod 5) (5 and 5! = 120 are nonsquares); otherwise a prime q with q and q! both
quadratic nonresidues different from -1 suffices (H1). Other primes need the prime-index
subgroup test for both q and q! (H2).
Credit: @survexman, @speech115 (lemmas from oeis-a234972.R1)
-/

namespace OMA.R_oeis_a236306_R1

theorem safe_test {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (x : ZMod q) (hne : x ≠ -1) :
    IsPrimitiveRoot x (q-1) ↔ ¬ IsSquare x := by
  have hr0 := hr.pos
  have hqr : q/2 = r := by omega
  have horder : q-1 = 2*r := by omega
  constructor
  · intro h hs
    have hx : x ≠ 0 := by
      rintro rfl
      have he := h.pow_eq_one
      simp [zero_pow (by omega : q-1 ≠ 0)] at he
    have eq := (ZMod.euler_criterion q hx).mp hs
    rw [hqr] at eq
    have div := h.dvd_of_pow_eq_one r eq
    have := Nat.le_of_dvd hr0 div
    omega
  · intro hs
    have hx : x ≠ 0 := by rintro rfl; exact hs IsSquare.zero
    have hx1 : x ≠ 1 := by rintro rfl; exact hs IsSquare.one
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hx)
    intro d hd hdiv
    rw [horder] at hdiv ⊢
    rcases hd.dvd_mul.mp hdiv with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h
      subst d
      simpa [hqr] using mt (ZMod.euler_criterion q hx).mpr hs
    · have := (Nat.prime_dvd_prime_iff_eq hd hr).mp h
      subst d
      simpa [Nat.mul_div_cancel _ hr0, sq_eq_one_iff] using
        (show ¬ (x = 1 ∨ x = -1) from fun h => h.elim hx1 hne)

private theorem mod_three_nonsquare (q : ℕ) (hq : q%3 = 2) : ¬ IsSquare (q : ZMod 3) := by
  have table : ∀ a : ZMod 3, a.val = 2 → ¬ ∃ y, a = y*y := by decide +kernel
  exact table _ (by simpa [ZMod.val_natCast] using hq)

private theorem mod_five_nonsquare (q : ℕ) (hq : q%5 = 2 ∨ q%5 = 3) :
    ¬ IsSquare (q : ZMod 5) := by
  have table : ∀ a : ZMod 5, (a.val = 2 ∨ a.val = 3) → ¬ ∃ y, a = y*y := by decide +kernel
  exact table _ (by simpa [ZMod.val_natCast] using hq)

private theorem prime_not_multiple_three {q : ℕ} (hq : q.Prime) (h : 3 < q) : ¬3 ∣ q := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
  omega

theorem nonsquare_mul {F : Type*} [Field F] {a b : F} (ha : IsSquare a) (ha0 : a ≠ 0)
    (hb : ¬ IsSquare b) : ¬ IsSquare (a*b) := by
  rintro ⟨z, hz⟩
  obtain ⟨y, rfl⟩ := ha
  have hy : y ≠ 0 := fun h => ha0 (by simp [h])
  apply hb
  refine ⟨z/y, ?_⟩
  field_simp
  linear_combination hz

/-- `3` is a square modulo a safe prime `q > 7`. -/
theorem three_square_safe {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (large : 7 < q) : IsSquare ((3 : ℕ) : ZMod q) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have odd := hr.eq_two_or_odd
  have h4 : q%4 = 3 := by omega
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by decide : 3%4=3) (by omega)).mpr
  apply mod_three_nonsquare
  have h₁ := prime_not_multiple_three hr (by omega : 3 < r)
  have h₂ := prime_not_multiple_three (Fact.out : q.Prime) (by omega : 3 < q)
  omega

/-- In the power-of-two case a nonsquare is a primitive root. -/
theorem fermat_root {q t : ℕ} [Fact q.Prime] (hq : q = 2^t+1) (large : 7 < q) (x : ZMod q)
    (ns : ¬IsSquare x) : IsPrimitiveRoot x (q-1) := by
  have hn : x ≠ 0 := by
    rintro h; exact ns (h ▸ IsSquare.zero)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hn)
  intro d hd hdiv
  rw [show q-1 = 2^t by omega] at hdiv
  have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow hdiv)
  subst d
  rw [show (q-1)/2 = q/2 by omega]
  exact mt (ZMod.euler_criterion q hn).mpr ns

/-- In the power-of-two case `3` and `3! = 6` are primitive roots. -/
theorem fermat_witness {q t : ℕ} [Fact q.Prime] (hq : q = 2^t+1) (large : 7 < q) :
    IsPrimitiveRoot ((3 : ℕ) : ZMod q) (q-1) ∧
    IsPrimitiveRoot ((Nat.factorial 3 : ℕ) : ZMod q) (q-1) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ht : 3 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  have height : 8 ∣ 2^t := by
    have := pow_dvd_pow 2 ht
    simpa using this
  have h4 : q%4 = 1 := by omega
  have nd := prime_not_multiple_three (Fact.out : q.Prime) (by omega : 3 < q)
  have np : ¬3 ∣ 2^t := fun hd =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have ns3 : ¬IsSquare ((3 : ℕ) : ZMod q) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 3 ≠ 2)]
    exact mod_three_nonsquare q (by omega)
  have s2 : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (by omega)
  have h20 : (2 : ZMod q) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 2 q).not.mpr
      (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)
    simpa using this
  have ns : ¬IsSquare (((Nat.factorial 3 : ℕ) : ZMod q)) := by
    rw [show Nat.factorial 3 = 2 * 3 from rfl, Nat.cast_mul]
    exact nonsquare_mul (by simpa using s2) (by simpa using h20) ns3
  exact ⟨fermat_root hq large _ ns3, fermat_root hq large _ ns⟩

/-- Safe primes `q ≡ 3 (mod 8)`: `2! = 2` (and so `2`) is a primitive root. -/
theorem two_witness {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (large : 7 < q) (h8 : q % 8 = 3) :
    IsPrimitiveRoot ((Nat.factorial 2 : ℕ) : ZMod q) (q-1) := by
  rw [show Nat.factorial 2 = 2 from rfl]
  apply (safe_test hr hq _ _).mpr
  · rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  · intro h
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by
      push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by decide) h3
    omega

/-- Safe primes `q ≡ 7 (mod 8)` with `q ≡ 2, 3 (mod 5)`: `5` and `5! = 120` are primitive roots. -/
theorem five_witness {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (large : 7 < q) (h8 : q % 8 = 7) (h5 : q % 5 = 2 ∨ q % 5 = 3) :
    IsPrimitiveRoot ((5 : ℕ) : ZMod q) (q-1) ∧
    IsPrimitiveRoot ((Nat.factorial 5 : ℕ) : ZMod q) (q-1) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hqp : q.Prime := Fact.out
  have hne : ∀ m : ℕ, 0 < m → m < q → ((m : ℕ) : ZMod q) ≠ 0 := by
    intro m hm hmq h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd hm h
    omega
  have s2 : IsSquare ((2 : ℕ) : ZMod q) := by
    rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]; omega
  have s3 := three_square_safe hr hq large
  have ns5 : ¬ IsSquare ((5 : ℕ) : ZMod q) := by
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 5 % 4 = 1) (by omega)]
    exact mod_five_nonsquare q h5
  have s24 : IsSquare (((2 : ℕ) : ZMod q) * ((2 : ℕ) : ZMod q) * ((2 : ℕ) : ZMod q) *
      ((3 : ℕ) : ZMod q)) := by
    obtain ⟨a, ha⟩ := s2
    obtain ⟨b, hb⟩ := s3
    exact ⟨a * a * a * b, by rw [ha, hb]; ring⟩
  have n24 : ((2 : ℕ) : ZMod q) * ((2 : ℕ) : ZMod q) * ((2 : ℕ) : ZMod q) *
      ((3 : ℕ) : ZMod q) ≠ 0 := by
    have := hne 2 (by decide) (by omega)
    have := hne 3 (by decide) (by omega)
    simp_all
  have ns : ¬ IsSquare ((Nat.factorial 5 : ℕ) : ZMod q) := by
    have := nonsquare_mul s24 n24 ns5
    have e : ((Nat.factorial 5 : ℕ) : ZMod q) = ((2 : ℕ) : ZMod q) * ((2 : ℕ) : ZMod q) *
        ((2 : ℕ) : ZMod q) * ((3 : ℕ) : ZMod q) * ((5 : ℕ) : ZMod q) := by
      rw [show Nat.factorial 5 = 2 * 2 * 2 * 3 * 5 from rfl]
      push_cast
      ring
    rw [e]
    exact this
  refine ⟨(safe_test hr hq _ ?_).mpr ns5, (safe_test hr hq _ ?_).mpr ns⟩
  · intro h
    have h6 : ((6 : ℕ) : ZMod q) = 0 := by
      push_cast at h ⊢
      linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h6
    have := Nat.le_of_dvd (by decide) h6
    omega
  intro h
  have h121 : ((121 : ℕ) : ZMod q) = 0 := by
    rw [show Nat.factorial 5 = 120 from rfl] at h
    push_cast at h ⊢
    linear_combination h
  rw [ZMod.natCast_eq_zero_iff] at h121
  have h11 : q ∣ 11 := hqp.dvd_of_dvd_pow (show q ∣ 11^2 by simpa using h121)
  have := (Nat.prime_dvd_prime_iff_eq hqp (by decide)).mp h11
  omega

/-- Safe primes `q = 2r+1 ≡ 7 (mod 8)` with `q ≡ 1, 4 (mod 5)`: some prime `p < q` has
both `p` and `p!` quadratic nonresidues different from `-1` modulo `q`. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → q = 2*r+1 → 7 < q → q % 8 = 7 → (q % 5 = 1 ∨ q % 5 = 4) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ((p : ℕ) : ZMod q) ≠ -1 ∧ ¬ IsSquare ((p : ℕ) : ZMod q) ∧
      ((Nat.factorial p : ℕ) : ZMod q) ≠ -1 ∧ ¬ IsSquare ((Nat.factorial p : ℕ) : ZMod q)

/-- For the other primes (neither Fermat nor safe), it suffices to exclude the
subgroups of prime index by modular exponentiation, for both `p` and `p!`, with a prime `p < q`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 7 < q → (∀ t : ℕ, q ≠ 2^t+1) → ¬ ((q-1)/2).Prime →
    ∃ p : ℕ, p.Prime ∧ p < q ∧
      ((p : ℕ) : ZMod q) ≠ 0 ∧ (∀ d : ℕ, d.Prime → d ∣ q-1 → ((p : ℕ) : ZMod q)^((q-1)/d) ≠ 1) ∧
      ((Nat.factorial p : ℕ) : ZMod q) ≠ 0 ∧
      (∀ d : ℕ, d.Prime → d ∣ q-1 → ((Nat.factorial p : ℕ) : ZMod q)^((q-1)/d) ≠ 1)

theorem order_of_root {q : ℕ} {x : ZMod q} (h : IsPrimitiveRoot x (q-1)) :
    orderOf x = q - 1 :=
  h.eq_orderOf.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236306.main := by
  intro h₁ h₂ q hq large
  let : Fact q.Prime := ⟨hq⟩
  show ∃ p : ℕ, p.Prime ∧ p < q ∧ orderOf ((p : ℕ) : ZMod q) = q - 1 ∧
    orderOf ((Nat.factorial p : ℕ) : ZMod q) = q - 1
  by_cases hf : ∃ t : ℕ, q = 2^t+1
  · obtain ⟨t, ht⟩ := hf
    obtain ⟨w1, w2⟩ := fermat_witness ht large
    exact ⟨3, Nat.prime_three, by omega, order_of_root w1, order_of_root w2⟩
  have odd := hq.eq_two_or_odd
  have shape : q = 2*((q-1)/2)+1 := by omega
  by_cases hr : ((q-1)/2).Prime
  · have rodd := hr.eq_two_or_odd
    have hq4 : q % 4 = 3 := by
      rcases rodd with h | h
      · exact absurd ⟨2, by omega⟩ hf
      · omega
    by_cases h8 : q % 8 = 3
    · have w := order_of_root (two_witness hr shape large h8)
      refine ⟨2, Nat.prime_two, by omega, ?_, w⟩
      simpa using w
    have h87 : q % 8 = 7 := by omega
    have q15 : 15 ≤ q := by omega
    by_cases h5 : q % 5 = 2 ∨ q % 5 = 3
    · obtain ⟨w1, w2⟩ := five_witness hr shape large h87 h5
      exact ⟨5, by decide, by omega, order_of_root w1, order_of_root w2⟩
    · have h5' : q % 5 = 1 ∨ q % 5 = 4 := by
        have : q % 5 ≠ 0 := by
          intro h0
          have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
            (Nat.dvd_of_mod_eq_zero h0)
          omega
        omega
      obtain ⟨p, hp, hpq, hne1, hn1, hne, hn⟩ := h₁ q _ hq hr shape large h87 h5'
      exact ⟨p, hp, hpq, order_of_root ((safe_test hr shape _ hne1).mpr hn1),
        order_of_root ((safe_test hr shape _ hne).mpr hn)⟩
  · obtain ⟨p, hp, hpq, hx1, hd1, hx, hd⟩ := h₂ q hq large (fun t ht => hf ⟨t, ht⟩) hr
    exact ⟨p, hp, hpq,
      orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hx1) hd1,
      orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hx) hd⟩

end OMA.R_oeis_a236306_R1
