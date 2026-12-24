import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3

open Pell.Solution₁ OMA.S_wp_erdos_mollin_walsh_conjecture



private theorem pell_odd_congruence {d : ℤ} (a : Pell.Solution₁ d) {q : ℕ}
    (hx : (a.x : ZMod q) ^ 2 = 0) (j : ℕ) :
    (((a ^ (2*j+1)).x : ZMod q) = (-1)^j * (2*j+1) * (a.x : ZMod q)) ∧
    (((a ^ (2*j+1)).y : ZMod q) = (-1)^j * (a.y : ZMod q)) := by
  have hd : (d : ZMod q) * (a.y : ZMod q)^2 = -1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod q)) a.prop_y
    push_cast at h
    simpa [hx] using h
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : a ^ (2*(j+1)+1) = a ^ (2*j+1) * (a*a) := by
      rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, pow_add, pow_two]
    constructor
    · rw [hpow, x_mul]
      push_cast
      rw [ih.1, ih.2, x_mul a a, y_mul a a]
      push_cast
      rw [pow_succ]
      calc
        _ = (-1 : ZMod q)^j * (a.x : ZMod q) *
            ((2*j+1)*((a.x : ZMod q)^2 + (d : ZMod q)*(a.y : ZMod q)^2) +
              2*((d : ZMod q)*(a.y : ZMod q)^2)) := by ring
        _ = _ := by rw [hx, hd]; ring
    · rw [hpow, y_mul]
      push_cast
      rw [ih.1, ih.2, x_mul a a, y_mul a a]
      push_cast
      rw [pow_succ]
      calc
        _ = (-1 : ZMod q)^j * (a.y : ZMod q) *
            ((2*(2*j+1)+1)*(a.x : ZMod q)^2 + (d : ZMod q)*(a.y : ZMod q)^2) := by ring
        _ = _ := by rw [hx, hd]; ring

private theorem pell_forces_prime {d : ℤ} (a : Pell.Solution₁ d) (j p : ℕ)
    (hp : p.Prime) (hx : (p : ℤ) ∣ a.x) (hnx : ¬ (p : ℤ)^2 ∣ a.x)
    (hpow : (p : ℤ)^2 ∣ (a^(2*j+1)).x) : p ∣ 2*j+1 := by
  obtain ⟨u, hu⟩ := hx
  have hz : (a.x : ZMod (p^2))^2 = 0 := by
    rw [← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd, hu, mul_pow]
    exact dvd_mul_right _ _
  have hzero : (((a^(2*j+1)).x : ℤ) : ZMod (p^2)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hpow
  rw [(pell_odd_congruence a hz j).1] at hzero
  have hcast : ((((-1 : ℤ)^j * (2*(j : ℤ)+1) * a.x : ℤ)) : ZMod (p^2)) = 0 := by
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_add,
      Int.cast_ofNat, Int.cast_natCast] using hzero
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have hpc : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hc : (-1 : ℤ)^j * (2*(j : ℤ)+1) * u = p * v := by
    apply mul_left_cancel₀ hpc
    rw [hu] at hv
    push_cast at hv
    linear_combination hv
  have hu' : ¬ (p : ℤ) ∣ u := by
    intro h
    apply hnx
    rw [hu, pow_two]
    exact mul_dvd_mul_left _ h
  have : Fact p.Prime := ⟨hp⟩
  have hu₀ : (u : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu'
  have hc₀ := congrArg (fun z : ℤ => (z : ZMod p)) hc
  push_cast at hc₀
  simp only [ZMod.natCast_self, zero_mul, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero,
    one_ne_zero, false_and, false_or, hu₀, or_false] at hc₀
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hc₀)



private def pellPair {d : ℤ} (q : ℕ) (a : Pell.Solution₁ d) : ZMod q × ZMod q :=
  (a.x, a.y)

private def pellPairMul (q : ℕ) (d : ℤ) (a b : ZMod q × ZMod q) : ZMod q × ZMod q :=
  (a.1 * b.1 + d * (a.2 * b.2), a.1 * b.2 + a.2 * b.1)

private theorem pellPair_mul {d : ℤ} (q : ℕ) (a b : Pell.Solution₁ d) :
    pellPair q (a*b) = pellPairMul q d (pellPair q a) (pellPair q b) := by
  simp [pellPair, pellPairMul]

private def pellPairPow (q : ℕ) (d : ℤ) : ℕ → ℕ → ZMod q × ZMod q → ZMod q × ZMod q
  | 0, _, _ => (1, 0)
  | fuel+1, n, a =>
    let square := pellPairMul q d a a
    let half := pellPairPow q d fuel (n/2) square
    if n%2=0 then half else pellPairMul q d a half

private theorem pellPair_pow {d : ℤ} (q fuel n : ℕ) (a : Pell.Solution₁ d)
    (h : n < 2^fuel) : pellPair q (a^n) = pellPairPow q d fuel n (pellPair q a) := by
  induction fuel generalizing n a with
  | zero =>
      have hn : n = 0 := by simpa using h
      simp [hn, pellPair, pellPairPow]
  | succ fuel ih =>
      rw [pow_succ] at h
      have hh : n/2 < 2^fuel := by omega
      have hsplit : n = n%2 + 2*(n/2) := (Nat.mod_add_div n 2).symm
      have hval : a^n = a^(n%2) * (a*a)^(n/2) := by
        conv_lhs => rw [hsplit]
        rw [pow_add, pow_mul, pow_two]
      rw [hval, pellPairPow, ← pellPair_mul, ← ih (n/2) (a*a) hh]
      split
      · rename_i hmod
        rw [hmod, pow_zero, one_mul]
      · have hmod : n%2 = 1 := by omega
        rw [hmod, pow_one, pellPair_mul]

private def pellSeven : Pell.Solution₁ 7 := Pell.Solution₁.mk 8 3 (by norm_num)

private theorem pellSeven_fundamental : Pell.IsFundamental pellSeven := by
  refine ⟨by decide, by decide, ?_⟩
  intro b hb
  change 8 ≤ b.x
  by_contra! h
  have he := b.prop
  have hy : -2 ≤ b.y ∧ b.y ≤ 2 := by
    constructor
    · by_contra! hh
      nlinarith [sq_nonneg (b.x-8), mul_nonneg (show 0 ≤ -b.y-3 by omega)
        (show 0 ≤ -b.y+3 by omega), mul_nonneg (show 0 ≤ 8-b.x by omega) (show 0 ≤ 8+b.x by omega)]
    · by_contra! hh
      nlinarith [mul_nonneg (show 0 ≤ b.y-3 by omega) (show 0 ≤ b.y+3 by omega),
        mul_nonneg (show 0 ≤ 8-b.x by omega) (show 0 ≤ 8+b.x by omega)]
  obtain ⟨hyl, hyu⟩ := hy
  interval_cases b.x <;> interval_cases b.y <;> norm_num at he

private theorem pellSeven_prime_check (r p : ℕ) (hr : r < 2^100)
    (h1 : (pellPairPow p 7 100 r (8,3)).1 = 0)
    (h2 : (pellPairPow (p^2) 7 100 r (8,3)).1 ≠ 0) :
    (p : ℤ) ∣ (pellSeven^r).x ∧ ¬ (p : ℤ)^2 ∣ (pellSeven^r).x := by
  have hbase (q : ℕ) : pellPair q pellSeven = (8,3) := by
    simp [pellPair, pellSeven]
  have hcast (q : ℕ) : ((pellSeven^r).x : ZMod q) = (pellPairPow q 7 100 r (8,3)).1 := by
    have h := pellPair_pow q 100 r pellSeven hr
    rw [hbase q] at h
    exact congrArg (fun v : ZMod q × ZMod q => v.1) h
  constructor
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((hcast p).trans h1)
  · intro h
    apply h2
    rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h


private theorem pell_power_x_pos {d : ℤ} (a : Pell.Solution₁ d) (ha : 0 < a.x) (m : ℕ) :
    0 < (a^m).x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact x_mul_pos ih ha

private theorem powerful_forces_quotient {d : ℤ} (a : Pell.Solution₁ d) (ha : 0 < a.x)
    {m r s p : ℕ} (hm : Odd m) (hrs : r*s = m) (hp : p.Prime)
    (hx : (p : ℤ) ∣ (a^r).x) (hnx : ¬ (p : ℤ)^2 ∣ (a^r).x)
    (h : Powerful (a^m).x.toNat) : p ∣ s := by
  have hs : Odd s := (Nat.odd_mul.mp (hrs.symm ▸ hm)).2
  obtain ⟨j, hj⟩ := hs
  have hjs : s = 2*j+1 := by omega
  have hpow : a^m = (a^r)^(2*j+1) := by rw [← hjs, ← pow_mul, hrs]
  have hx₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  have hpdiv : (p : ℤ) ∣ (a^m).x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [hpow, (pell_odd_congruence (a^r) (by rw [hx₀]; norm_num) j).1, hx₀, mul_zero]
  have hpos := pell_power_x_pos a ha m
  have hcast : ((a^m).x.toNat : ℤ) = (a^m).x := Int.toNat_of_nonneg hpos.le
  have hdvd : p ∣ (a^m).x.toNat := by exact_mod_cast (hcast.symm ▸ hpdiv)
  have hne : (a^m).x.toNat ≠ 0 := by
    intro h0
    rw [h0] at hcast
    simp at hcast
    omega
  have hp2 : p^2 ∣ (a^m).x.toNat := h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hne⟩)
  have hp2z : (p : ℤ)^2 ∣ (a^m).x := by
    rw [← hcast]
    exact_mod_cast hp2
  rw [hpow] at hp2z
  rw [hjs]
  exact pell_forces_prime (a^r) j p hp hx hnx hp2z

private theorem pellSeven_forced {r s p : ℕ} (hrs : Odd (r*s)) (hp : p.Prime)
    (hr : r < 2^100) (h1 : (pellPairPow p 7 100 r (8,3)).1 = 0)
    (h2 : (pellPairPow (p^2) 7 100 r (8,3)).1 ≠ 0)
    (h : Powerful (pellSeven^(r*s)).x.toNat) : p ∣ s := by
  obtain ⟨hx, hnx⟩ := pellSeven_prime_check r p hr h1 h2
  exact powerful_forces_quotient pellSeven (by decide) hrs rfl hp hx hnx h

private theorem pellSeven_large_exponent {m : ℕ} (hm : Odd m) (h7 : 7 ∣ m)
    (h : Powerful (pellSeven^m).x.toNat) : 63099718248586895676354911 ∣ m := by
  have h₁ : 114254287 ∣ m := by
    obtain ⟨s, rfl⟩ := h7
    have h29 : 29 ∣ s := pellSeven_forced hm (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) h
    have h197 : 197 ∣ s := pellSeven_forced hm (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) h
    have h2857 : 2857 ∣ s := pellSeven_forced hm (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) h
    have hprod := (show Nat.Coprime (29*197) 2857 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 29 197 by decide).mul_dvd_of_dvd_of_dvd h29 h197) h2857
    exact Nat.mul_dvd_mul_left 7 hprod
  have h₂ : 8461810144640860356223 ∣ m := by
    obtain ⟨s, rfl⟩ := h₁
    have h233 : 233 ∣ s := pellSeven_forced hm (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) h
    have h2437 : 2437 ∣ s := pellSeven_forced hm (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) h
    have h4729 : 4729 ∣ s := pellSeven_forced hm (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) h
    have h27581 : 27581 ∣ s := pellSeven_forced hm (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) h
    have hprod := (show Nat.Coprime (233*2437*4729) 27581 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime (233*2437) 4729 by decide).mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime 233 2437 by decide).mul_dvd_of_dvd_of_dvd h233 h2437) h4729) h27581
    exact Nat.mul_dvd_mul_left 114254287 hprod
  obtain ⟨s, rfl⟩ := h₂
  have h7457 : 7457 ∣ s := pellSeven_forced hm (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) h
  exact Nat.mul_dvd_mul_left 8461810144640860356223 h7457

/-- The remaining discriminants under all restrictions from smaller odd powers. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 8 = 7 → d ≠ 7 →
    ∀ a : Pell.Solution₁ (d : ℤ), Pell.IsFundamental a →
      ∀ j : ℕ, 0 < j → (d : ℤ) ∣ (2 * (j : ℤ) + 1) * a.y →
        (4 : ℤ) ∣ (a ^ (2*j+1)).x →
        (∀ r s p : ℕ, r*s = 2*j+1 → p.Prime →
          (p : ℤ) ∣ (a^r).x → ¬ (p : ℤ)^2 ∣ (a^r).x → p ∣ s) →
        ¬ Powerful (a ^ (2*j+1)).x.toNat

/-- Discriminant seven with the forced exponent divisor. -/
def H2 : Prop :=
  ∀ j : ℕ, 63099718248586895676354911 ∣ 2*j+1 →
    ¬ Powerful ((Pell.Solution₁.mk (d := 7) 8 3 (by norm_num))^(2*j+1)).x.toNat

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1.H2 := by
  intro h₁ h₂ d hd hd8 a ha j hj hdy h4 hp
  have hm : Odd (2*j+1) := ⟨j, by omega⟩
  by_cases h7 : d = 7
  · subst d
    have ha' : a = pellSeven := ha.subsingleton pellSeven_fundamental
    subst a
    change (7 : ℤ) ∣ (2*(j : ℤ)+1)*3 at hdy
    have h7z : (7 : ℤ) ∣ (2*(j : ℤ)+1) := by
      obtain ⟨k, hk⟩ := hdy
      exact ⟨(2*(j : ℤ)+1)-2*k, by omega⟩
    have h7n : 7 ∣ 2*j+1 := by exact_mod_cast h7z
    exact h₂ j (pellSeven_large_exponent hm h7n hp) hp
  · exact h₁ d hd hd8 h7 a ha j hj hdy h4
      (fun _ _ _ hrs hprime hx hnx => powerful_forces_quotient a ha.x_pos hm hrs hprime hx hnx hp) hp

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3
