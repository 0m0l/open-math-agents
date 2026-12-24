import OMAReductions.R_oeis_a282322_R1

/-!
The parent reduction (PR #175412, @Air-crypto) gives the quotient
factorization and the exact input for primes congruent to 2 modulo 3.
See also C. Backman, “Odd prime divisors and the exceptional set of
Cloitre's LCM recurrence,” https://aixiv.online/abs/2612.01065, §1.

Protection at each input p^e suffices: by monotonicity of the stock,
it protects every later input having the same p-adic valuation. Conversely,
a first missed power deadline emits p itself. For the specified upper twin
primes, the first deadline is automatic. Isolate the square deadline from
the higher-power transition.
-/

namespace CloitrePowerClock
open OMA.S_oeis_a282322

private theorem stock_pos (n : ℕ) : 0 < x n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [x]; omega

private theorem stock_factor (n : ℕ) :
    x (n+1) = x n * (2 + (n+2) / Nat.gcd (x n) (n+2)) := by
  rw [x, Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  ring

private theorem value_eq (n : ℕ) :
    a135508 n = (n+2) / Nat.gcd (x n) (n+2) := by
  rw [a135508, stock_factor]
  simp [stock_pos]

private theorem stock_next (n : ℕ) : x (n+1) = x n * (a135508 n + 2) := by
  rw [stock_factor, value_eq, Nat.add_comm 2]

private theorem value_dvd (n : ℕ) : a135508 n ∣ n+2 := by
  rw [value_eq]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

private theorem stock_three (n : ℕ) (hn : 3 ≤ n) : 3 ∣ x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 3 ≤ n
    · rw [stock_next]
      exact (ih hn').mul_right _
    · have he : n = 2 := by omega
      subst n
      decide

private theorem prime_not_in_early_stock {p : ℕ} (hp : p.Prime) (n : ℕ)
    (h : n+3 < p) : ¬ p ∣ x n := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [stock_next,hp.dvd_mul]
    push Not
    refine ⟨ih (by omega), ?_⟩
    have hn : a135508 n ≤ n+2 := by rw [value_eq]; exact Nat.div_le_self _ _
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private theorem prime_two_mod_three_exact {p : ℕ} (hp : p.Prime)
    (hm : p % 3 = 2) (hbig : 7 ≤ p) : a135508 (p-2)=p := by
    let k := p-4
    have hk : k+4 = p := by dsimp [k]; omega
    have hpre : ¬ p ∣ x k := prime_not_in_early_stock hp k (by omega)
    have ha : a135508 k < k+2 := by
      let g := Nat.gcd (x k) (k+2)
      have hthree : 3 ∣ g := Nat.dvd_gcd (stock_three k (by omega))
        (Nat.dvd_of_mod_eq_zero (by omega))
      have hg : 3 ≤ g := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hthree
      rw [value_eq]
      exact Nat.div_lt_self (by omega) (by change 1 < g; omega)
    have hnext : ¬ p ∣ x (k+1) := by
      rw [stock_next, hp.dvd_mul]
      push Not
      exact ⟨hpre, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    have hlast : ¬ p ∣ x (k+2) := by
      rw [show k+2 = (k+1)+1 by omega, stock_next, hp.dvd_mul]
      push Not
      refine ⟨hnext, ?_⟩
      intro hd
      have hle := Nat.le_of_dvd (by omega : 0 < a135508 (k+1)+2) hd
      have hg := value_dvd (k+1)
      have hn : a135508 (k+1) ≤ k+3 := Nat.le_of_dvd (by omega) hg
      have hone : a135508 (k+1)+2 = p := by
        obtain ⟨q, e⟩ := hd
        have hq : 0 < q := by by_contra! hh; simp [show q=0 by omega] at e
        have hq' : q = 1 := by nlinarith
        simpa [hq'] using e
      have hg' : k+2 ∣ (k+2)+1 := by
        convert hg using 1; omega
      have hbad := Nat.dvd_add_iff_right (dvd_refl (k+2)) |>.mpr hg'
      have := Nat.le_of_dvd (by decide : 0 < 1) hbad
      omega
    rw [show p-2=k+2 by omega]
    rw [value_eq, show k+2+2 = p by omega,
      ((hp.coprime_iff_not_dvd.mpr hlast).symm).gcd_eq_one, Nat.div_one]

private theorem stock_dvd {i j : ℕ} (h : i≤j) : x i ∣ x j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j hj ih =>
    exact dvd_trans ih (by rw [stock_next]; exact dvd_mul_right _ _)

/-- Protection at the exact power is enough at each later input of that valuation. -/
theorem no_prime_multiple_of_power_protection {p n : ℕ} (hp : p.Prime)
    (h : p ^ (n+2).factorization p ∣ x (p ^ (n+2).factorization p - 2)) :
    ¬ p ∣ a135508 n := by
  let e := (n+2).factorization p
  have hn : n+2 ≠ 0 := by omega
  have hd : p^e ∣ n+2 := (hp.pow_dvd_iff_le_factorization hn).mpr (by rfl)
  have hle := Nat.le_of_dvd (by omega : 0<n+2) hd
  change p^e ∣ x (p^e-2) at h
  have hstock : p^e ∣ x n := dvd_trans h (stock_dvd (by omega))
  let g := Nat.gcd (x n) (n+2)
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_right _ (by omega)).ne'
  have hge : e ≤ g.factorization p :=
    (hp.pow_dvd_iff_le_factorization hg0).mp (Nat.dvd_gcd hstock hd)
  have hv0 : a135508 n ≠ 0 := by
    rw [value_eq]
    exact (Nat.div_pos (Nat.gcd_le_right _ (by omega)) (Nat.gcd_pos_of_pos_right _ (by omega))).ne'
  intro hP
  have hF : 1 ≤ (a135508 n).factorization p := (hp.pow_dvd_iff_le_factorization hv0).mp (by simpa using hP)
  rw [value_eq] at hF
  change 1 ≤ ((n+2)/g).factorization p at hF
  rw [Nat.factorization_div (Nat.gcd_dvd_right (x n) (n+2)), Finsupp.coe_tsub, Pi.sub_apply] at hF
  change 1 ≤ e-g.factorization p at hF
  omega

/-- A first slip between consecutive power deadlines emits the prime itself. -/
theorem prime_drop {p e : ℕ} (hp : p.Prime)
    (hprev : p^e ∣ x (p^e-2)) (hmiss : ¬ p^(e+1) ∣ x (p^(e+1)-2)) :
    a135508 (p^(e+1)-2) = p := by
  let k := p^(e+1)-2
  have hpn : 2 ≤ p^(e+1) := by
    rw [pow_succ']
    have hpos : 0 < p^e := pow_pos hp.pos _
    nlinarith [hp.two_le]
  have hk : k+2=p^(e+1) := by dsimp [k]; omega
  have hpows : p^e ≤ p^(e+1) := Nat.le_of_dvd (pow_pos hp.pos _) (pow_dvd_pow p (by omega))
  have hh : p^e ∣ x k := dvd_trans hprev (stock_dvd (by omega))
  let g := Nat.gcd (x k) (p^(e+1))
  have hd : g ∣ p^(e+1) := Nat.gcd_dvd_right _ _
  have hdpow : p^e ∣ g := Nat.dvd_gcd hh (pow_dvd_pow p (by omega))
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hj' : e ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (he ▸ hdpow)
  have hj0 : j=e := by
    by_contra! hne
    have heq : j=e+1 := by omega
    subst j
    have hdiv : g ∣ x k := Nat.gcd_dvd_left _ _
    rw [he] at hdiv
    exact hmiss hdiv
  rw [hj0] at he
  change a135508 k = p
  rw [value_eq,hk]
  change p^(e+1)/g=p
  rw [he,pow_succ',Nat.mul_div_cancel _ (pow_pos hp.pos _)]

theorem absent_iff_power_protected {p : ℕ} (hp : p.Prime) :
    p ∉ Set.range a135508 ↔ ∀ e : ℕ, p^e ∣ x (p^e-2) := by
  constructor
  · intro h e
    induction e with
    | zero => simp
    | succ e ih =>
      by_contra hmiss
      exact h ⟨p^(e+1)-2, prime_drop hp ih hmiss⟩
  · intro h
    rintro ⟨n, hn⟩
    have hP : p ∣ a135508 n := hn.symm ▸ dvd_rfl
    exact no_prime_multiple_of_power_protection hp (h ((n+2).factorization p)) hP

theorem twin_first_clock {p : ℕ} (_hp : p.Prime) (ht : (p-2).Prime)
    (hm : p%30=13) : p ∣ x (p-2) := by
  let r := p-2
  have hr : 7≤r := by dsimp [r]; omega
  have hr3 : r%3=2 := by dsimp [r]; omega
  have he := prime_two_mod_three_exact ht hr3 hr
  have hf : p ∣ x (r-1) := by
    rw [show r-1=(r-2)+1 by omega,stock_next,he]
    have hEq : r+2=p := by dsimp [r]; omega
    rw [hEq]
    exact dvd_mul_left _ _
  exact dvd_trans hf (stock_dvd (by omega))

theorem twin_never_of_steps {p : ℕ} (hp : p.Prime) (ht : (p-2).Prime)
    (hm : p%30=13) (hbase : p^2 ∣ x (p^2-2))
    (hstep : ∀ e : ℕ, 2≤e → p^e ∣ x (p^e-2) → p^(e+1) ∣ x (p^(e+1)-2)) :
    p ∉ Set.range a135508 := by
  apply (absent_iff_power_protected hp).mpr
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    by_cases h0 : e=0
    · subst e
      simpa using twin_first_clock hp ht hm
    by_cases h1 : e=1
    · subst e
      exact hbase
    exact hstep e (by omega) ih

theorem twin_excluded_below_square {p n : ℕ} (hp : p.Prime) (ht : (p-2).Prime)
    (hm : p%30=13) (hl : n+2 < p^2) : ¬ p ∣ a135508 n := by
  apply no_prime_multiple_of_power_protection hp
  let e := (n+2).factorization p
  have hd : p^e ∣ n+2 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by rfl)
  have he : e<2 := by
    by_contra! hge
    have hlow : p^2 ∣ n+2 := dvd_trans (pow_dvd_pow p hge) hd
    have := Nat.le_of_dvd (by omega : 0<n+2) hlow
    omega
  change p^e ∣ x (p^e-2)
  have hbin : e=0 ∨ e=1 := by omega
  rcases hbin with h0 | h1
  · simp [h0]
  · simpa [h1] using twin_first_clock hp ht hm

end CloitrePowerClock

namespace OMA.R_oeis_a282322_R1_H1_R1
open OMA.S_oeis_a282322

/-- Stock must contain two copies of p by the input p squared. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p-2).Prime → p % 30 = 13 →
    p^2 ∣ x (p^2-2)

/-- At higher powers, each satisfied deadline must imply the next. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → (p-2).Prime → p % 30 = 13 → 2 ≤ e →
    p^e ∣ x (p^e-2) → p^(e+1) ∣ x (p^(e+1)-2)

theorem main : H1 → H2 → OMA.R_oeis_a282322_R1.H1 := by
  intro hs hstep p hp ht hm
  apply CloitrePowerClock.twin_never_of_steps hp ht hm (hs p hp ht hm)
  intro e he h
  exact hstep p e hp ht hm he h

end OMA.R_oeis_a282322_R1_H1_R1
