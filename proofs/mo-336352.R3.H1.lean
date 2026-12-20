import OMAReductions.R_mo_336352_R3

namespace OMA.Mo336352Leaf

/-- Order-3 argument (adapted from merged `reductions/mo-432432.R1.lean`): every odd prime
`p ≠ 3` dividing `z^2 - z + 1` satisfies `p % 6 = 1`. -/
lemma prime_mod_six_of_dvd_quad (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (z : ℤ)
    (hdvd : (p : ℤ) ∣ z ^ 2 - z + 1) : p % 6 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hzero : ((z ^ 2 - z + 1 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ 2 - z + 1) p).mpr hdvd
  set y : ZMod p := -(z : ZMod p) with hy_def
  have hy_quad : y ^ 2 + y + 1 = 0 := by
    have h1 : y ^ 2 + y + 1 = ((z ^ 2 - z + 1 : ℤ) : ZMod p) := by
      rw [hy_def]; push_cast; ring
    rw [h1, hzero]
  have hy3 : y ^ 3 = 1 := by
    have h1 : y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) := by ring
    rw [hy_quad, mul_zero] at h1
    exact sub_eq_zero.mp h1
  have hy1 : y ≠ 1 := by
    intro h1
    rw [h1] at hy_quad
    have h3z : ((3 : ℕ) : ZMod p) = 0 := by
      have : ((3 : ℕ) : ZMod p) = (1 : ZMod p) ^ 2 + 1 + 1 := by norm_num
      rw [this, hy_quad]
    have hp_dvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
    have hp_le3 : p ≤ 3 := Nat.le_of_dvd (by decide) hp_dvd3
    have := hp.two_le
    omega
  set u : (ZMod p)ˣ := ⟨y, y ^ 2, by rw [← pow_succ', hy3], by rw [← pow_succ, hy3]⟩ with hu_def
  have hu3 : u ^ 3 = 1 := by
    apply Units.ext
    simpa [hu_def] using hy3
  have hu1 : u ≠ 1 := by
    intro h1
    apply hy1
    have := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h1
    simpa [hu_def] using this
  have hord_dvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h1
    exact hu1 (orderOf_eq_one_iff.mp h1)
  have hord3 : orderOf u = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp hord_dvd3).resolve_left hord_ne1
  have h3_dvd_card : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [← hord3]
    exact orderOf_dvd_card
  have h3_dvd : 3 ∣ p - 1 := by
    rwa [ZMod.card_units p] at h3_dvd_card
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have := hp.two_le
  rcases h3_dvd with ⟨t, ht⟩
  omega


/-- Cube-root witness: if `2r+1 ∣ 3(2m)^2+1` then `2r+1 ∣ z^2 - z + 1` for `z = 3m+r+1`. -/
lemma dvd_quad (m r k : ℤ) (hk : 3 * (m + m) ^ 2 + 1 = (2 * r + 1) * k) :
    (2 * r + 1) ∣ (3 * m + r + 1) ^ 2 - (3 * m + r + 1) + 1 :=
  ⟨3 * (r + 1) ^ 2 * k + (12 * m + 2 * r + 1) * (r + 1) ^ 2
      - ((3 * m + r + 1) ^ 2 - (3 * m + r + 1) + 1) * (2 * r + 3),
    by linear_combination (3 * (r + 1) ^ 2) * hk⟩

/-- For even `n`, every prime factor of `3n^2+1` is `≡ 1 (mod 3)`. -/
lemma prime_mod3 (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : Even n) (hd : p ∣ 3 * n ^ 2 + 1) :
    p % 3 = 1 := by
  obtain ⟨m, rfl⟩ := hn
  have hp3 : p ≠ 3 := by
    rintro rfl
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h : 3 * (m + m) ^ 2 + 1 = 2 * (6 * m ^ 2) + 1 := by ring
    rw [h] at hd
    omega
  obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by have := hp.eq_two_or_odd; omega⟩
  have hz : ((2 * r + 1 : ℕ) : ℤ) ∣ (3 * (m : ℤ) + r + 1) ^ 2 - (3 * (m : ℤ) + r + 1) + 1 := by
    have h := Int.natCast_dvd_natCast.mpr hd
    push_cast at h ⊢
    obtain ⟨k, hk⟩ := h
    exact dvd_quad m r k hk
  have h6 := prime_mod_six_of_dvd_quad (2 * r + 1) hp hp2 hp3 _ hz
  omega

/-- If every prime factor of `N > 0` is `≡ 1 (mod 3)`, so is every divisor. -/
lemma dvd_mod3 (N : ℕ) (hN : 0 < N) (hP : ∀ p : ℕ, p.Prime → p ∣ N → p % 3 = 1) :
    ∀ d : ℕ, d ∣ N → d % 3 = 1 := by
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih hd
  by_cases h1 : d = 1
  · subst h1
    rfl
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hd
    omega
  have hp : d.minFac.Prime := Nat.minFac_prime h1
  have hpd : d.minFac ∣ d := Nat.minFac_dvd d
  have hp3 : d.minFac % 3 = 1 := hP _ hp (hpd.trans hd)
  obtain ⟨e, he⟩ := hpd
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero] at he
      exact absurd he hd0
    · exact h
  have hp2 := hp.two_le
  have hlt : e < d := by nlinarith
  have he3 : e % 3 = 1 := ih e hlt ((Dvd.intro_left _ he.symm).trans hd)
  rw [he, Nat.mul_mod, hp3, he3]

end OMA.Mo336352Leaf

open OMA.Mo336352Leaf in
theorem OMA.solution : OMA.R_mo_336352_R3.H1 := by
  intro n
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, h1, he⟩
    obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = (a' : ℤ) + 1 := ⟨(a - 1).toNat, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = (b' : ℤ) + 1 := ⟨(b - 1).toNat, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c' : ℕ, c = (c' : ℤ) + 1 := ⟨(c - 1).toNat, by omega⟩
    rcases h1 with h1 | h1 | h1
    · -- a = 1: 3n^2+1 = (3b-1)(3c-1)
      obtain rfl : a' = 0 := by omega
      have key : 3 * n ^ 2 + 1 = (3 * b' + 2) * (3 * c' + 2) := by
        have h : 3 * (n : ℤ) ^ 2 + 1 = (3 * (b' : ℤ) + 2) * (3 * (c' : ℤ) + 2) := by
          push_cast at he
          linear_combination 3 * he
        exact_mod_cast h
      rcases Nat.even_or_odd n with hn | hn
      · exfalso
        have hd : (3 * b' + 2) ∣ 3 * n ^ 2 + 1 := ⟨3 * c' + 2, key⟩
        have h3 := dvd_mod3 (3 * n ^ 2 + 1) (by omega)
          (fun p hp hpd => prime_mod3 p hp n hn hpd) _ hd
        omega
      · right
        refine ⟨2 * n ^ 2 + 1, ?_, dvd_refl _⟩
        obtain ⟨m, rfl⟩ := hn
        have h : 2 * (2 * m + 1) ^ 2 + 1 = 4 * (2 * m ^ 2 + 2 * m) + 3 := by ring
        rw [h]
        omega
    · -- b = 1: n^2+1 = (3a-1)c
      obtain rfl : b' = 0 := by omega
      left
      refine ⟨3 * a' + 2, by omega, c' + 1, ?_⟩
      have h : (n : ℤ) ^ 2 + 1 = (3 * (a' : ℤ) + 2) * ((c' : ℤ) + 1) := by
        push_cast at he
        linear_combination he
      exact_mod_cast h
    · -- c = 1: 2n^2+1 = (4b-1)(2a-1)
      obtain rfl : c' = 0 := by omega
      right
      refine ⟨4 * b' + 3, by omega, 2 * a' + 1, ?_⟩
      have h : 2 * (n : ℤ) ^ 2 + 1 = (4 * (b' : ℤ) + 3) * (2 * (a' : ℤ) + 1) := by
        push_cast at he
        linear_combination 2 * he
      exact_mod_cast h
  · rintro (⟨q, hq3, k, hk⟩ | ⟨q, hq4, k, hk⟩)
    · obtain ⟨t, rfl⟩ : ∃ t, q = 3 * t + 2 := ⟨q / 3, by omega⟩
      have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      refine ⟨(t : ℤ) + 1, 1, (k : ℤ), by omega, by norm_num, by omega,
        Or.inr (Or.inl rfl), ?_⟩
      have hkZ : (n : ℤ) ^ 2 + 1 = (3 * (t : ℤ) + 2) * (k : ℤ) := by exact_mod_cast hk
      linear_combination hkZ
    · obtain ⟨t, rfl⟩ : ∃ t, q = 4 * t + 3 := ⟨q / 4, by omega⟩
      have hodd : Odd ((4 * t + 3) * k) := by
        rw [← hk]
        exact ⟨n ^ 2, rfl⟩
      obtain ⟨j, rfl⟩ := (Nat.odd_mul.mp hodd).2
      refine ⟨(j : ℤ) + 1, (t : ℤ) + 1, 1, by omega, by omega, by norm_num,
        Or.inr (Or.inr rfl), ?_⟩
      have hkZ : 2 * (n : ℤ) ^ 2 + 1 = (4 * (t : ℤ) + 3) * (2 * (j : ℤ) + 1) := by
        exact_mod_cast hk
      apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
      linear_combination hkZ
