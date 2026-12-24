import OMAStatements.S_oeis_a237594

/-!
Reduction oeis-a237594.R2 of A237594 (for every prime p > 3 there is a prime q < p/2 with
the Bell number B(q) a primitive root modulo p).
Lemmas adapted from oeis-a237112.R1 / oeis-a234972.R1 (credit: @speech115).
For p - 1 a power of two: p = 5 uses B(2) = 2, p ≥ 17 uses B(3) = 5 (then p ≡ 2 (mod 5), so 5 is
a nonresidue). For safe primes p = 2r+1: p = 7 uses B(3) = 5; p ≡ 3 (mod 8) uses B(2) = 2;
p ≡ 7 (mod 8) with p ≡ 2, 3 (mod 5) uses B(3) = 5; otherwise a quadratic nonresidue
B(q) ≠ -1 suffices (H1). Other primes need the prime-index subgroup test (H2).
Credit: @survexman, @speech115 (lemmas from oeis-a234972.R1)
-/

namespace OMA.R_oeis_a237594_R2

private lemma iic_eq_range (n : ℕ) : Finset.Iic n = Finset.range (n + 1) := by
  ext k; simp only [Finset.mem_Iic, Finset.mem_range]; omega

private lemma bell_2 : Nat.bell 2 = 2 := by
  have h0 : Nat.bell 0 = 1 := Nat.bell_zero
  have h1 : Nat.bell 1 = 1 := by rw [Nat.bell_succ, iic_eq_range]; simp [h0]
  rw [Nat.bell_succ, iic_eq_range]; simp [Finset.sum_range_succ, h0, h1]

private lemma bell_3 : Nat.bell 3 = 5 := by
  have h0 : Nat.bell 0 = 1 := Nat.bell_zero
  have h1 : Nat.bell 1 = 1 := by rw [Nat.bell_succ, iic_eq_range]; simp [h0]
  have h2 : Nat.bell 2 = 2 := bell_2
  rw [Nat.bell_succ, iic_eq_range]; simp [Finset.sum_range_succ, h0, h1, h2]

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

private theorem mod_five_nonsquare (q : ℕ) (hq : q%5 = 2 ∨ q%5 = 3) :
    ¬ IsSquare (q : ZMod 5) := by
  have table : ∀ a : ZMod 5, (a.val = 2 ∨ a.val = 3) → ¬ ∃ y, a = y*y := by decide +kernel
  exact table _ (by simpa [ZMod.val_natCast] using hq)

private theorem two_ns_five : ¬ IsSquare ((2 : ℕ) : ZMod 5) := by decide

private theorem five_ne_seven : ((5 : ℕ) : ZMod 7) ≠ -1 := by decide

private theorem five_ns_seven : ¬ IsSquare ((5 : ℕ) : ZMod 7) := by decide

/-- If `q - 1` is a power of two, every nonresidue is a primitive root. -/
theorem fermat_test {q t : ℕ} [Fact q.Prime] (hq : q = 2^t+1) (h3 : 2 < q) (x : ZMod q)
    (ns : ¬ IsSquare x) : IsPrimitiveRoot x (q-1) := by
  have hn : x ≠ 0 := by rintro h; exact ns (h ▸ IsSquare.zero)
  have hq2 := (Fact.out : q.Prime).two_le
  have ht : t ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hq
    omega
  have h2 : 2 ∣ 2^t := dvd_pow_self 2 (by omega)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hn)
  intro d hd hdiv
  rw [show q-1 = 2^t by omega] at hdiv
  have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow hdiv)
  subst d
  rw [show (q-1)/2 = q/2 by omega]
  exact mt (ZMod.euler_criterion q hn).mpr ns

/-- A Fermat-type prime `q = 2^t + 1 > 5` is `≡ 2, 3 (mod 5)`. -/
theorem fermat_mod_five {q t : ℕ} (hqp : q.Prime) (hq : q = 2^t+1) (large : 5 < q) :
    q % 5 = 2 ∨ q % 5 = 3 := by
  have e : 2^t = 16^(t/4) * 2^(t%4) := by
    rw [show (16:ℕ) = 2^4 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  have h5 : 16^(t/4) % 5 = 1 := by rw [Nat.pow_mod]; norm_num
  have h3 : 16^(t/4) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have n3 : q % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have n5 : q % 5 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hqp).mp
      (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hlt : t % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [hq, e] at n3 n5 ⊢
  interval_cases (t % 4) <;> simp [Nat.add_mod, Nat.mul_mod, h5, h3] at n3 n5 ⊢

/-- Safe primes `q = 2r+1 > 7` with `q ≡ 7 (mod 8)` and `q ≡ 1, 4 (mod 5)`: some prime
`p < q/2` has `B(p)` a quadratic nonresidue different from `-1` modulo `q`. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → q = 2*r+1 → 7 < q → q % 8 = 7 → (q % 5 = 1 ∨ q % 5 = 4) →
    ∃ p : ℕ, p.Prime ∧ 2 * p < q ∧ ((Nat.bell p : ℕ) : ZMod q) ≠ -1 ∧
      ¬ IsSquare ((Nat.bell p : ℕ) : ZMod q)

/-- For the other primes (neither Fermat nor safe), it suffices to exclude the
subgroups of prime index by modular exponentiation, with a prime `p < q/2`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 3 < q → (∀ t : ℕ, q ≠ 2^t+1) → ¬ ((q-1)/2).Prime →
    ∃ p : ℕ, p.Prime ∧ 2 * p < q ∧
      let x : ZMod q := ((Nat.bell p : ℕ) : ZMod q)
      x ≠ 0 ∧ ∀ d : ℕ, d.Prime → d ∣ q-1 → x^((q-1)/d) ≠ 1

theorem order_of_root {q : ℕ} {x : ZMod q} (h : IsPrimitiveRoot x (q-1)) :
    orderOf x = q - 1 :=
  h.eq_orderOf.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237594.main := by
  intro h₁ h₂ q hq large
  let : Fact q.Prime := ⟨hq⟩
  show ∃ p : ℕ, p.Prime ∧ 2 * p < q ∧ orderOf ((Nat.bell p : ℕ) : ZMod q) = q - 1
  have hne : ∀ m : ℕ, 0 < m → m < q → ((m : ℕ) : ZMod q) ≠ 0 := by
    intro m hm hmq h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd hm h
    omega
  by_cases hf : ∃ t : ℕ, q = 2^t+1
  · obtain ⟨t, ht⟩ := hf
    by_cases h5 : q = 5
    · subst h5
      have n2 := two_ns_five
      refine ⟨2, Nat.prime_two, by omega, order_of_root (fermat_test ht (by omega) _ ?_)⟩
      rw [bell_2]; exact n2
    · have q5 : 7 ≤ q := by
        have := hq.eq_two_or_odd
        omega
      refine ⟨3, Nat.prime_three, by omega, order_of_root (fermat_test ht (by omega) _ ?_)⟩
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      have h4 : q % 4 = 1 := by
        have ht2 : 2 ≤ t := by
          by_contra! h
          interval_cases t <;> omega
        have : 4 ∣ 2^t := by
          have := pow_dvd_pow 2 ht2
          simpa using this
        omega
      rw [bell_3, ← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 5 % 4 = 1)
        (by omega)]
      exact mod_five_nonsquare q (fermat_mod_five hq ht (by omega))
  have odd := hq.eq_two_or_odd
  have shape : q = 2*((q-1)/2)+1 := by omega
  by_cases hr : ((q-1)/2).Prime
  · have rodd := hr.eq_two_or_odd
    have hq4 : q % 4 = 3 := by
      rcases rodd with h | h
      · exact absurd ⟨2, by omega⟩ hf
      · omega
    by_cases h7 : q = 7
    · subst h7
      have n1 := five_ne_seven
      have n2 := five_ns_seven
      refine ⟨3, Nat.prime_three, by omega, order_of_root ((safe_test hr shape _ ?_).mpr ?_)⟩
      · rw [bell_3]; exact n1
      · rw [bell_3]; exact n2
    have large7 : 7 < q := by
      have : q ≠ 5 := fun h => hf ⟨2, by omega⟩
      omega
    by_cases h8 : q % 8 = 3
    · refine ⟨2, Nat.prime_two, by omega, order_of_root ((safe_test hr shape _ ?_).mpr ?_)⟩
      · rw [bell_2]
        intro h
        have h3 : ((3 : ℕ) : ZMod q) = 0 := by
          push_cast at h ⊢; linear_combination h
        exact hne 3 (by decide) (by omega) h3
      · rw [bell_2, Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
        omega
    have h87 : q % 8 = 7 := by omega
    by_cases h5 : q % 5 = 2 ∨ q % 5 = 3
    · refine ⟨3, Nat.prime_three, by omega, order_of_root ((safe_test hr shape _ ?_).mpr ?_)⟩
      · rw [bell_3]
        intro h
        have h6 : ((6 : ℕ) : ZMod q) = 0 := by
          push_cast at h ⊢; linear_combination h
        exact hne 6 (by decide) (by omega) h6
      · let : Fact (Nat.Prime 5) := ⟨by decide⟩
        rw [bell_3, ← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 5 % 4 = 1)
          (by omega)]
        exact mod_five_nonsquare q h5
    · have h5' : q % 5 = 1 ∨ q % 5 = 4 := by
        have : q % 5 ≠ 0 := by
          intro h0
          have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
            (Nat.dvd_of_mod_eq_zero h0)
          omega
        omega
      obtain ⟨p, hp, hpq, hne', hn⟩ := h₁ q _ hq hr shape large7 h87 h5'
      exact ⟨p, hp, hpq, order_of_root ((safe_test hr shape _ hne').mpr hn)⟩
  · obtain ⟨p, hp, hpq, hx, hd⟩ := h₂ q hq large (fun t ht => hf ⟨t, ht⟩) hr
    exact ⟨p, hp, hpq,
      orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hx) hd⟩

end OMA.R_oeis_a237594_R2
