import OMAReductions.R_oeis_a292794_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Interval

/-!
# Reduction `oeis-a292794.R1.H2.R1.H1.R2`

Distinct, strictly sharper reduction of `OMA.R_oeis_a292794_R1_H2_R1.H1`:
1. Tight LCM-halving Fibonacci upper bound (sharper than R1 by dropping `+ 1`
   and proving the closed form `8 * S ≤ 3 * n^2 + 6 * n`).
2. Coprime Fibonacci divisor saving: for `d ∈ {3, 4, 5, 7}` (`F_d ∈ {2, 3, 5, 13}`),
   `∏_d F_d^(c_d - 1) * fibLcm n ∣ ∏_{k ∈ Icc (n/2+1) n} F_k`.
3. Cassini quadratic-residue reduction: for odd prime `p`,
   `fibLcm n ≡ F_{p-1} [MOD F_p] → F_p ∣ (fibLcm n)^2 + 1`.
4. Splits by `p % 5` (Legendre symbol `(5/p)` split vs inert primes), distinct from R1's `p % 4`.
-/

namespace OMA.R_oeis_a292794_R1_H2_R1_H1_R2

open OMA.S_oeis_a292794

/-! ## Section 1: LCM-halving and tight product-to-Fibonacci upper bounds -/

/-- `fibLcm n` equals the LCM over the upper half `[n/2 + 1, n]`. -/
theorem upper_half_lcm (n : ℕ) :
    fibLcm n = (Finset.Icc (n / 2 + 1) n).lcm Nat.fib := by
  unfold fibLcm
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    let j := i * (n / i)
    have hq : 1 ≤ n / i := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by simpa using hin)
    have hij : i ≤ j := by simpa [j] using Nat.mul_le_mul_left i hq
    have hdvd : i ∣ j := ⟨n / i, rfl⟩
    have hdiv : n % i + j = n := Nat.mod_add_div n i
    have hrem : n % i < i := Nat.mod_lt _ (by omega)
    have hj : j ∈ Finset.Icc (n / 2 + 1) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact dvd_trans (Nat.fib_dvd i j hdvd) (Finset.dvd_lcm hj)
  · apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, hin⟩)

/-- `F_a * F_b ≤ F_{a+b}` for all `a, b : ℕ`. -/
theorem fib_mul_le (a b : ℕ) : Nat.fib a * Nat.fib b ≤ Nat.fib (a + b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h := Nat.fib_add a' b'
  have h2 : Nat.fib (a' + b' + 1) ≤ Nat.fib (a' + 1 + (b' + 1)) := Nat.fib_mono (by omega)
  nlinarith

/-- For any nonempty `s : Finset ℕ`, `∏ k ∈ s, F_k ≤ F_{∑ k ∈ s, k}` (no `+ 1` needed!). -/
theorem prod_fib_le_fib_sum (s : Finset ℕ) (hs : s.Nonempty) :
    ∏ k ∈ s, Nat.fib k ≤ Nat.fib (∑ k ∈ s, k) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    · calc Nat.fib a * ∏ k ∈ t, Nat.fib k
          ≤ Nat.fib a * Nat.fib (∑ k ∈ t, k) := Nat.mul_le_mul_left _ (ih ht)
        _ ≤ Nat.fib (a + ∑ k ∈ t, k) := fib_mul_le _ _

/-- `fibLcm n ≤ ∏ k ∈ Icc (n/2+1) n, F_k`. -/
theorem fibLcm_le_prod_upper_half (n : ℕ) :
    fibLcm n ≤ ∏ k ∈ Finset.Icc (n / 2 + 1) n, Nat.fib k := by
  rw [upper_half_lcm]
  have hdvd : (Finset.Icc (n / 2 + 1) n).lcm Nat.fib ∣
      ∏ k ∈ Finset.Icc (n / 2 + 1) n, Nat.fib k :=
    Finset.lcm_dvd fun _ hk => Finset.dvd_prod_of_mem _ hk
  have hpos : 0 < ∏ k ∈ Finset.Icc (n / 2 + 1) n, Nat.fib k :=
    Finset.prod_pos fun k hk => Nat.fib_pos.mpr (by
      have := (Finset.mem_Icc.mp hk).1; omega)
  exact Nat.le_of_dvd hpos hdvd

/-- Tighter bound without `+ 1`: `fibLcm n ≤ F_{∑ k ∈ Icc (n/2+1) n, k}` for `n ≥ 1`. -/
theorem fibLcm_le_fib_sum_upper_half (n : ℕ) (hn : 1 ≤ n) :
    fibLcm n ≤ Nat.fib (∑ k ∈ Finset.Icc (n / 2 + 1) n, k) := by
  have hs : (Finset.Icc (n / 2 + 1) n).Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  exact (fibLcm_le_prod_upper_half n).trans (prod_fib_le_fib_sum _ hs)

/-- Unconditional strict upper bound: for all `p > ∑ k ∈ Icc (n/2+1) n, k`, `fibLcm n < F_p`. -/
theorem fibLcm_lt_fib_of_sum_lt {n p : ℕ} (hn : 4 ≤ n)
    (hp : ∑ k ∈ Finset.Icc (n / 2 + 1) n, k < p) :
    fibLcm n < Nat.fib p := by
  let b := ∑ k ∈ Finset.Icc (n / 2 + 1) n, k
  have hb2 : 2 ≤ b := by
    have hmem : n ∈ Finset.Icc (n / 2 + 1) n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hle : n ≤ b := Finset.single_le_sum (f := fun k => k) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hlt : b - 2 < p - 2 := by omega
  have hF := Nat.fib_add_two_strictMono hlt
  simp only at hF
  rw [show b - 2 + 2 = b by omega, show p - 2 + 2 = p by omega] at hF
  exact (fibLcm_le_fib_sum_upper_half n (by omega)).trans_lt hF

/-- Sharp cutoff: `4 ≤ n → F_p ≤ fibLcm n → p ≤ ∑ k ∈ Icc (n/2+1) n, k` (strictly sharper than R1 by 1). -/
theorem le_sum_upper_half_of_fib_le {n p : ℕ} (hn : 4 ≤ n) (hF : Nat.fib p ≤ fibLcm n) :
    p ≤ ∑ k ∈ Finset.Icc (n / 2 + 1) n, k := by
  by_contra h
  push Not at h
  exact (fibLcm_lt_fib_of_sum_lt hn h).not_ge hF

/-- Explicit asymptotic bound: `8 * ∑ k ∈ Icc (n/2+1) n, k ≤ 3 * n^2 + 6 * n`. -/
theorem eight_mul_sum_upper_half_le (n : ℕ) :
    8 * ∑ k ∈ Finset.Icc (n / 2 + 1) n, k ≤ 3 * n * n + 6 * n := by
  have hsum : 2 * ∑ k ∈ Finset.Icc (n / 2 + 1) n, k =
      (n - n / 2) * (n / 2 + 1 + n) := by
    have hIcc : ∀ a b : ℕ, a ≤ b →
        2 * ∑ k ∈ Finset.Icc a b, k = (b + 1 - a) * (a + b) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel_left]
        ring
      | succ m ham ih =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
        have : m + 1 + 1 - a = (m + 1 - a) + 1 := by omega
        rw [this]
        zify [show a ≤ m + 1 by omega]
        ring
    by_cases hle : n / 2 + 1 ≤ n
    · have := hIcc (n / 2 + 1) n hle
      rwa [show n + 1 - (n / 2 + 1) = n - n / 2 by omega] at this
    · have hn0 : n = 0 := by omega
      subst hn0; simp
  set q := n / 2 with hq
  have h2 : n = 2 * q + n % 2 := (Nat.div_add_mod n 2).symm
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with h | h
  · have hn_eq : n = 2 * q := by omega
    have hsub : n - q = q := by omega
    rw [hsub] at hsum
    rw [hn_eq] at hsum ⊢
    nlinarith
  · have hn_eq : n = 2 * q + 1 := by omega
    have hsub : n - q = q + 1 := by omega
    rw [hsub] at hsum
    rw [hn_eq] at hsum ⊢
    nlinarith

/-! ## Section 2: General GCD/LCM divisor-saving lemma & coprime Fibonacci divisors -/

/-- If `g ∣ f k` for every `k ∈ T ⊆ S` (`T` nonempty), then `g^(T.card - 1) * S.lcm f ∣ ∏ k ∈ S, f k`. -/
theorem pow_mul_lcm_dvd_prod {α : Type*} [DecidableEq α] (S T : Finset α) (f : α → ℕ) (g : ℕ)
    (hTS : T ⊆ S) (hT : T.Nonempty) (hg : ∀ k ∈ T, g ∣ f k) :
    g ^ (T.card - 1) * S.lcm f ∣ ∏ k ∈ S, f k := by
  induction T using Finset.induction_on generalizing S with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | @insert x T' hxT' ih =>
    rcases T'.eq_empty_or_nonempty with rfl | hT'ne
    · rw [Finset.card_insert_of_notMem hxT', Finset.card_empty, Nat.sub_self, pow_zero, one_mul]
      exact Finset.lcm_dvd fun _ hk => Finset.dvd_prod_of_mem _ hk
    · have hxS : x ∈ S := hTS (Finset.mem_insert_self x T')
      have hT'sub : T' ⊆ S.erase x := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨fun h => hxT' (h ▸ hy), hTS (Finset.mem_insert_of_mem hy)⟩
      have hih := ih (S.erase x) hT'sub hT'ne (fun k hk => hg k (Finset.mem_insert_of_mem hk))
      have hgx : g ∣ f x := hg x (Finset.mem_insert_self x T')
      obtain ⟨y, hyT'⟩ := hT'ne
      have hgy : g ∣ (S.erase x).lcm f :=
        dvd_trans (hg y (Finset.mem_insert_of_mem hyT')) (Finset.dvd_lcm (hT'sub hyT'))
      have hgcd : g ∣ Nat.gcd (f x) ((S.erase x).lcm f) := Nat.dvd_gcd hgx hgy
      have hlcm_eq : S.lcm f = Nat.lcm (f x) ((S.erase x).lcm f) := by
        conv_lhs => rw [← Finset.insert_erase hxS]
        exact Finset.lcm_insert (s := S.erase x) (b := x) (f := f)
      have hprod_eq : ∏ k ∈ S, f k = f x * ∏ k ∈ S.erase x, f k := by
        conv_lhs => rw [← Finset.insert_erase hxS]
        exact Finset.prod_insert (Finset.notMem_erase x S)
      have hstep : g * S.lcm f ∣ f x * (S.erase x).lcm f := by
        rw [hlcm_eq, ← Nat.gcd_mul_lcm (f x) ((S.erase x).lcm f)]
        exact Nat.mul_dvd_mul_right hgcd _
      have hcard : (insert x T').card - 1 = (T'.card - 1) + 1 := by
        rw [Finset.card_insert_of_notMem hxT']
        have := Finset.card_pos.mpr ⟨y, hyT'⟩
        omega
      rw [hcard, pow_succ, mul_assoc, hprod_eq]
      calc g ^ (T'.card - 1) * (g * S.lcm f)
          ∣ g ^ (T'.card - 1) * (f x * (S.erase x).lcm f) := Nat.mul_dvd_mul_left _ hstep
        _ = f x * (g ^ (T'.card - 1) * (S.erase x).lcm f) := by ring
        _ ∣ f x * ∏ k ∈ S.erase x, f k := Nat.mul_dvd_mul_left _ hih

/-- For any single `d ≥ 1`, letting `T` be the multiples of `d` in `[n/2+1, n]`,
`(Nat.fib d)^(T.card - 1) * fibLcm n ∣ ∏ k ∈ Icc (n/2+1) n, Nat.fib k`. -/
theorem fib_pow_mul_fibLcm_dvd_prod (n d : ℕ)
    (hT : ((Finset.Icc (n / 2 + 1) n).filter (fun k => d ∣ k)).Nonempty) :
    Nat.fib d ^ (((Finset.Icc (n / 2 + 1) n).filter (fun k => d ∣ k)).card - 1) * fibLcm n ∣
      ∏ k ∈ Finset.Icc (n / 2 + 1) n, Nat.fib k := by
  rw [upper_half_lcm]
  exact pow_mul_lcm_dvd_prod _ _ Nat.fib (Nat.fib d)
    (Finset.filter_subset _ _) hT
    (fun k hk => Nat.fib_dvd d k (Finset.mem_filter.mp hk).2)

/-- Combined coprime saving for `d ∈ {3, 4, 5, 7}` (`F_3 = 2, F_4 = 3, F_5 = 5, F_7 = 13`):
all four prime-power factors simultaneously divide `(∏_{k ∈ [n/2+1, n]} F_k) / fibLcm n`. -/
theorem coprime_fib_divisors_saving (n : ℕ) (hn : 14 ≤ n) :
    (2 ^ (((Finset.Icc (n / 2 + 1) n).filter (fun k => 3 ∣ k)).card - 1) *
     3 ^ (((Finset.Icc (n / 2 + 1) n).filter (fun k => 4 ∣ k)).card - 1) *
     5 ^ (((Finset.Icc (n / 2 + 1) n).filter (fun k => 5 ∣ k)).card - 1) *
     13 ^ (((Finset.Icc (n / 2 + 1) n).filter (fun k => 7 ∣ k)).card - 1)) * fibLcm n ∣
      ∏ k ∈ Finset.Icc (n / 2 + 1) n, Nat.fib k := by
  set S := Finset.Icc (n / 2 + 1) n with hS
  set P := ∏ k ∈ S, Nat.fib k with hP
  set e3 := (S.filter (fun k => 3 ∣ k)).card - 1 with he3
  set e4 := (S.filter (fun k => 4 ∣ k)).card - 1 with he4
  set e5 := (S.filter (fun k => 5 ∣ k)).card - 1 with he5
  set e7 := (S.filter (fun k => 7 ∣ k)).card - 1 with he7
  have hne : ∀ d : ℕ, 1 ≤ d → d ≤ n / 2 → (S.filter (fun k => d ∣ k)).Nonempty := by
    intro d hd1 hd2
    refine ⟨d * (n / d), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ⟨n / d, rfl⟩⟩⟩
    have hdiv := Nat.mod_add_div n d
    have hrem := Nat.mod_lt n (by omega : 0 < d)
    omega
  have hL : fibLcm n ∣ P := by
    rw [hP, hS, upper_half_lcm]
    exact Finset.lcm_dvd fun _ hk => Finset.dvd_prod_of_mem _ hk
  obtain ⟨Q, hQ⟩ := hL
  have hLpos : 0 < fibLcm n := by
    have hPpos : 0 < P :=
      Finset.prod_pos fun k hk => Nat.fib_pos.mpr (by
        have := (Finset.mem_Icc.mp (hS ▸ hk)).1; omega)
    exact Nat.pos_of_dvd_of_pos ⟨Q, hQ⟩ hPpos
  have cancel_L : ∀ a : ℕ, a * fibLcm n ∣ P → a ∣ Q := by
    intro a ha
    rw [hQ, mul_comm (fibLcm n) Q] at ha
    exact Nat.dvd_of_mul_dvd_mul_right hLpos ha
  have h2 : 2 ^ e3 ∣ Q := cancel_L _ (by
    rw [he3, hP, hS, show (2 : ℕ) = Nat.fib 3 by decide]
    exact fib_pow_mul_fibLcm_dvd_prod n 3 (hne 3 (by omega) (by omega)))
  have h3 : 3 ^ e4 ∣ Q := cancel_L _ (by
    rw [he4, hP, hS, show (3 : ℕ) = Nat.fib 4 by decide]
    exact fib_pow_mul_fibLcm_dvd_prod n 4 (hne 4 (by omega) (by omega)))
  have h5 : 5 ^ e5 ∣ Q := cancel_L _ (by
    rw [he5, hP, hS, show (5 : ℕ) = Nat.fib 5 by decide]
    exact fib_pow_mul_fibLcm_dvd_prod n 5 (hne 5 (by omega) (by omega)))
  have h13 : 13 ^ e7 ∣ Q := cancel_L _ (by
    rw [he7, hP, hS, show (13 : ℕ) = Nat.fib 7 by decide]
    exact fib_pow_mul_fibLcm_dvd_prod n 7 (hne 7 (by omega) (by omega)))
  have hc23 : Nat.Coprime (2 ^ e3) (3 ^ e4) := (by decide : Nat.Coprime 2 3).pow _ _
  have hc235 : Nat.Coprime (2 ^ e3 * 3 ^ e4) (5 ^ e5) :=
    ((by decide : Nat.Coprime 2 5).pow _ _).mul_left ((by decide : Nat.Coprime 3 5).pow _ _)
  have hc23513 : Nat.Coprime (2 ^ e3 * 3 ^ e4 * 5 ^ e5) (13 ^ e7) :=
    (((by decide : Nat.Coprime 2 13).pow _ _).mul_left
      ((by decide : Nat.Coprime 3 13).pow _ _)).mul_left
      ((by decide : Nat.Coprime 5 13).pow _ _)
  have hall : 2 ^ e3 * 3 ^ e4 * 5 ^ e5 * 13 ^ e7 ∣ Q :=
    hc23513.mul_dvd_of_dvd_of_dvd
      (hc235.mul_dvd_of_dvd_of_dvd (hc23.mul_dvd_of_dvd_of_dvd h2 h3) h5) h13
  rw [hQ, mul_comm (fibLcm n) Q]
  exact Nat.mul_dvd_mul_right hall (fibLcm n)

/-! ## Section 3: Cassini quadratic-residue constraint -/

/-- Cassini's identity over `ℤ` for odd `p`: `F_{p-1} * F_{p+1} - F_p^2 = -1`. -/
lemma cassini_int (k : ℕ) :
    (Nat.fib k : ℤ) * (Nat.fib (k + 2) : ℤ) - (Nat.fib (k + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (k + 1) := by
  induction k with
  | zero => norm_num [Nat.fib]
  | succ k ih =>
    have h1 : (Nat.fib (k + 3) : ℤ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    have h2 : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega, h1, h2]
    have hpow : (-1 : ℤ) ^ (k + 2) = -((-1 : ℤ) ^ (k + 1)) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
      ring
    rw [hpow, ← ih, h2]
    ring

/-- For any odd `p ≥ 3`, `F_p ∣ F_{p-1}^2 + 1`. -/
theorem fib_dvd_fib_pred_sq_add_one {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) :
    Nat.fib p ∣ Nat.fib (p - 1) ^ 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hcas := cassini_int k
  have hpow : (-1 : ℤ) ^ (k + 1) = -1 := hodd.neg_one_pow
  rw [hpow] at hcas
  have hrec : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
    exact_mod_cast Nat.fib_add_two (n := k)
  have hdvd_z : (Nat.fib (k + 1) : ℤ) ∣ (Nat.fib k : ℤ) ^ 2 + 1 := by
    refine ⟨(Nat.fib (k + 1) : ℤ) - (Nat.fib k : ℤ), ?_⟩
    nlinarith
  exact_mod_cast hdvd_z

/-- If `fibLcm n ≡ F_{p-1} [MOD F_p]` for an odd prime `p`, then `F_p ∣ (fibLcm n)^2 + 1`. -/
theorem fib_dvd_fibLcm_sq_add_one {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hcong : fibLcm n ≡ Nat.fib (p - 1) [MOD Nat.fib p]) :
    Nat.fib p ∣ fibLcm n ^ 2 + 1 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hsq : fibLcm n ^ 2 + 1 ≡ Nat.fib (p - 1) ^ 2 + 1 [MOD Nat.fib p] :=
    (hcong.pow 2).add_right 1
  exact (Nat.modEq_zero_iff_dvd.mp
    (hsq.trans (Nat.modEq_zero_iff_dvd.mpr (fib_dvd_fib_pred_sq_add_one hp3 hodd))))

/-! ## Section 4: Distinct `R2` reduction skeleton (NO extra top-level `def`) -/

/-- Remaining case 1: `p ≡ 1, 4 [MOD 5]` (i.e. `(5/p) = 1`, where `p ∣ F_{p-1}`),
with tightened `∑_{k ∈ [n/2+1, n]} k` cutoff and Cassini constraint `F_p ∣ L^2 + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ p : ℕ, p.Prime → n < p → (p % 5 = 1 ∨ p % 5 = 4) →
    p ≤ ∑ k ∈ Finset.Icc (n / 2 + 1) n, k →
    Nat.fib p ≤ fibLcm n →
    Nat.fib p ∣ fibLcm n ^ 2 + 1 →
    ¬ (fibLcm n ≡ Nat.fib (p - 1) [MOD Nat.fib p])

/-- Remaining case 2: `p ≡ 2, 3 [MOD 5]` (i.e. `(5/p) = -1`, where `p ∣ F_{p+1}`) or `p = 5`,
with tightened `∑_{k ∈ [n/2+1, n]} k` cutoff and Cassini constraint `F_p ∣ L^2 + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ p : ℕ, p.Prime → n < p → (p % 5 = 0 ∨ p % 5 = 2 ∨ p % 5 = 3) →
    p ≤ ∑ k ∈ Finset.Icc (n / 2 + 1) n, k →
    Nat.fib p ≤ fibLcm n →
    Nat.fib p ∣ fibLcm n ^ 2 + 1 →
    ¬ (fibLcm n ≡ Nat.fib (p - 1) [MOD Nat.fib p])

theorem main : H1 → H2 → OMA.R_oeis_a292794_R1_H2_R1.H1 := by
  intro h1 h2 n hn p hp hnp _ hF hcong
  have hcut := le_sum_upper_half_of_fib_le hn hF
  have hcas := fib_dvd_fibLcm_sq_add_one hp (by omega) hcong
  have hmod : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases hmod with h | h | h | h | h
  · exact h2 n hn p hp hnp (Or.inl h) hcut hF hcas hcong
  · exact h1 n hn p hp hnp (Or.inl h) hcut hF hcas hcong
  · exact h2 n hn p hp hnp (Or.inr (Or.inl h)) hcut hF hcas hcong
  · exact h2 n hn p hp hnp (Or.inr (Or.inr h)) hcut hF hcas hcong
  · exact h1 n hn p hp hnp (Or.inr h) hcut hF hcas hcong

end OMA.R_oeis_a292794_R1_H2_R1_H1_R2
