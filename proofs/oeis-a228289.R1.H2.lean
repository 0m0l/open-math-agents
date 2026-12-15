import OMAReductions.R_oeis_a228289_R1
import Mathlib

/-!
# The scalar Domb congruence at split primes

The congruence is the split-prime case of Mao and Liu's Theorem 1.1
(arXiv:2112.00511). Sun's finite transformation (arXiv:1302.1715, Lemma 3.1)
reduces the Domb sum to one binomial sum. Writing `p = 6t + 1`, the summand
at `j = 2t` survives modulo `p`. A partial fraction identity evaluates the
contribution of the other summands to first order in `p`.

The same first-order expansion occurs in the square of a quadratic–cubic
Jacobi sum, evaluated at a lifted cube root of unity modulo `p²`. Its norm
is `p` and its trace has square `4x²` when `p = x² + 3y²`.
-/

namespace DombScalar

open Finset OMA.S_oeis_a228289

/- The two summands in Sun's identity satisfy the same telescoping recurrence
after summation. The factorial factors are extended by zero at negative indices. -/

private def central (k : ℤ) : ℚ :=
  if 0 ≤ k then ((2 * k.toNat).factorial : ℚ) / (k.toNat.factorial : ℚ) ^ 4 else 0

private def scaledInvFac (a : ℚ) (k : ℤ) : ℚ :=
  if 0 ≤ k then a ^ k.toNat / (k.toNat.factorial : ℚ) else 0

private lemma fac_ne (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by
  exact_mod_cast (Nat.factorial_ne_zero n)

private lemma fac_succ (n : ℕ) :
    ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
  norm_cast

private lemma central_nat (k : ℕ) :
    central k = ((2 * k).factorial : ℚ) / (k.factorial : ℚ) ^ 4 := by
  simp [central]

private lemma scaledInvFac_nat (a : ℚ) (k : ℕ) :
    scaledInvFac a k = a ^ k / (k.factorial : ℚ) := by
  simp [scaledInvFac]

private lemma central_step (k : ℤ) :
    2 * (2 * (k : ℚ) - 1) * central (k - 1) = (k : ℚ)^3 * central k := by
  by_cases hk : k ≤ 0
  · rw [central, if_neg (by omega)]
    rcases hk.eq_or_lt with rfl | hk
    · norm_num
    · rw [central, if_neg (by omega)]
      ring
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k-1).toNat, by omega⟩
    rw [hn, add_sub_cancel_right, ← Int.natCast_succ, central_nat, central_nat]
    push_cast
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, fac_succ, fac_succ, fac_succ n]
    push_cast
    have hn0 : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp [fac_ne, hn0]
    ring

private lemma scaledInvFac_step (a : ℚ) (k : ℤ) :
    (k : ℚ) * scaledInvFac a k = a * scaledInvFac a (k - 1) := by
  by_cases hk : k ≤ 0
  · rw [show scaledInvFac a (k - 1) = 0 by rw [scaledInvFac, if_neg (by omega)]]
    rcases hk.eq_or_lt with rfl | hk
    · norm_num
    · rw [show scaledInvFac a k = 0 by simp [scaledInvFac, hk.not_ge]]
      ring
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k-1).toNat, by omega⟩
    rw [hn, add_sub_cancel_right, ← Int.natCast_succ, scaledInvFac_nat, scaledInvFac_nat,
      fac_succ, pow_succ]
    push_cast
    have hn0 : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp [fac_ne, hn0]

private def dTerm (n k : ℕ) : ℚ :=
  (n.factorial : ℚ) ^ 2 * central k * central ((n : ℤ) - k)

private def sTerm (n k : ℕ) : ℚ :=
  central k / (k.factorial : ℚ) * ((n + k).factorial : ℚ) * scaledInvFac 4 ((n : ℤ) - 2*k)

private def recurrenceCoeff (n : ℚ) := (2*n-1)*(5*n*(n-1)+2)

private lemma dTerm_zero {n k : ℕ} (h : n < k) : dTerm n k = 0 := by
  rw [dTerm, show central ((n : ℤ) - k) = 0 by rw [central, if_neg (by omega)], mul_zero]

private lemma sTerm_zero {n k : ℕ} (h : n < 2*k) : sTerm n k = 0 := by
  rw [sTerm, show scaledInvFac 4 ((n : ℤ) - 2*k) = 0 by
    rw [scaledInvFac, if_neg (by omega)], mul_zero]

private lemma dTerm_down {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    2 * (n : ℚ)^2 * (2*((n : ℚ)-k)-1) * dTerm (n-1) k =
      ((n : ℚ)-k)^3 * dTerm n k := by
  have hf : (n.factorial : ℚ) = n * ((n-1).factorial : ℚ) := by
    calc
      _ = (((n-1)+1).factorial : ℚ) := by rw [Nat.sub_add_cancel hn]
      _ = _ := by rw [fac_succ, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  have h := central_step ((n : ℤ) - k)
  rw [show (n : ℤ) - k - 1 = ((n-1 : ℕ) : ℤ) - k by omega] at h
  push_cast at h
  unfold dTerm
  rw [hf]
  linear_combination ((n : ℚ) * ((n - 1).factorial : ℚ))^2 * central k * h

private lemma dTerm_next (n k : ℕ) :
    ((k : ℚ)+1)^3 * (2*((n : ℚ)-k)-1) * dTerm n (k+1) =
      (2*(k : ℚ)+1) * ((n : ℚ)-k)^3 * dTerm n k := by
  have h₁ := central_step ((k+1 : ℕ) : ℤ)
  rw [show ((k+1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega] at h₁
  have h₂ := central_step ((n : ℤ) - k)
  rw [show (n : ℤ) - k - 1 = (n : ℤ) - ((k+1 : ℕ) : ℤ) by omega] at h₂
  push_cast at h₁ h₂
  unfold dTerm
  push_cast
  linear_combination (n.factorial : ℚ)^2 * (2*((n : ℚ)-k)-1) *
      central ((n : ℤ) - ((k : ℤ)+1)) * (-h₁) +
    (n.factorial : ℚ)^2 * (2*(k : ℚ)+1) * central k * h₂

private lemma sTerm_down {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    4*((n : ℚ)+k) * sTerm (n-1) k = ((n : ℚ)-2*k) * sTerm n k := by
  have hf : ((n+k).factorial : ℚ) = ((n : ℚ)+k) * (((n-1)+k).factorial : ℚ) := by
    conv_lhs => rw [show n+k=(n-1+k)+1 by omega, fac_succ]
    push_cast [Nat.cast_sub hn]
    ring
  have h := scaledInvFac_step 4 ((n : ℤ) - 2*k)
  rw [show (n : ℤ) - 2*k - 1 = ((n-1 : ℕ) : ℤ) - 2*k by omega] at h
  push_cast at h
  unfold sTerm
  rw [hf]
  linear_combination - (central (k : ℤ) / (k.factorial : ℚ) *
    ((n : ℚ)+k) * (((n-1)+k).factorial : ℚ)) * h

private lemma sTerm_next (n k : ℕ) :
    8 * ((k : ℚ)+1)^4 * sTerm n (k+1) =
      (2*(k : ℚ)+1)*((n : ℚ)+k+1)*((n : ℚ)-2*k)*((n : ℚ)-2*k-1)*sTerm n k := by
  have h₁ := central_step ((k+1 : ℕ) : ℤ)
  rw [show ((k+1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega] at h₁
  have h₂ := scaledInvFac_step 4 ((n : ℤ) - 2*k)
  have h₃ := scaledInvFac_step 4 ((n : ℤ) - 2*k - 1)
  rw [show (n : ℤ) - 2*k - 1 - 1 = (n : ℤ) - 2*((k+1 : ℕ) : ℤ) by omega] at h₃
  push_cast at h₁ h₂ h₃
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  have hc : ((k : ℚ)+1)^4 * (central ((k : ℤ)+1) / ((k+1).factorial : ℚ)) =
      2*(2*(k : ℚ)+1)*(central k / (k.factorial : ℚ)) := by
    rw [fac_succ]
    calc
      _ = (((k : ℚ)+1)^3 * central ((k : ℤ)+1)) / (k.factorial : ℚ) := by
        field_simp [hk, fac_ne]
      _ = _ := by
        rw [← h₁]
        ring
  have ha : 16 * scaledInvFac 4 ((n : ℤ)-2*((k : ℤ)+1)) =
      ((n : ℚ)-2*k)*((n : ℚ)-2*k-1)*scaledInvFac 4 ((n : ℤ)-2*k) := by
    linear_combination -(((n : ℚ)-2*k-1)*h₂+4*h₃)
  unfold sTerm
  rw [show n+(k+1)=n+k+1 by omega, fac_succ (n+k)]
  push_cast
  calc
    _ = (((k : ℚ)+1)^4 * (central ((k : ℤ)+1) / ((k+1).factorial : ℚ))) *
        (8*((n : ℚ)+k+1) * ((n+k).factorial : ℚ) *
          scaledInvFac 4 ((n : ℤ)-2*((k : ℤ)+1))) := by ring
    _ = (2*(k : ℚ)+1)*(central k / (k.factorial : ℚ))*((n : ℚ)+k+1)*
        ((n+k).factorial : ℚ)*(16 * scaledInvFac 4 ((n : ℤ)-2*((k : ℤ)+1))) := by rw [hc]; ring
    _ = _ := by rw [ha]; ring

private def dPoly (n k : ℚ) := 4*k^3 + (6-18*n)*k^2 + (26*n^2-15*n)*k + 10*n^2-12*n^3

private def dCert (n k : ℕ) : ℚ :=
  (k : ℚ)^3 * dPoly n k / ((n : ℚ)^2*(2*((n : ℚ)-k)-1)) * dTerm n k

private def sCert (n k : ℕ) : ℚ :=
  (k : ℚ)^4 * (24-36*(n : ℚ)) / (((n : ℚ)+k)*((n : ℚ)+k-1)) * sTerm n k

private lemma d_telescoping {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (n : ℚ)^3*dTerm n k - 2*recurrenceCoeff n*dTerm (n-1) k +
      64*((n : ℚ)-1)^3*dTerm (n-2) k = dCert n (k+1) - dCert n k := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hn1 : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have hm1 : 2*((n : ℚ)-k)-1 ≠ 0 := by
    exact_mod_cast (show 2*((n : ℤ)-k)-1 ≠ 0 by omega)
  have hm3 : 2*((n : ℚ)-k)-3 ≠ 0 := by
    exact_mod_cast (show 2*((n : ℤ)-k)-3 ≠ 0 by omega)
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  have down := dTerm_down (by omega : 1 ≤ n) k
  have down' := dTerm_down (by omega : 1 ≤ n-1) k
  rw [show n-1-1=n-2 by omega] at down'
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at down'
  have next := dTerm_next n k
  have hd : dTerm (n-1) k = ((n : ℚ)-k)^3*dTerm n k /
      (2*(n : ℚ)^2*(2*((n : ℚ)-k)-1)) :=
    (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn0)) hm1)).2 (by linarith only [down])
  have hd' : dTerm (n-2) k = ((n : ℚ)-1-k)^3*dTerm (n-1) k /
      (2*((n : ℚ)-1)^2*(2*((n : ℚ)-1-k)-1)) := by
    have hm : 2*((n : ℚ)-1-k)-1 ≠ 0 := by
      rwa [show 2*((n : ℚ)-1-k)-1=2*((n : ℚ)-k)-3 by ring]
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn1)) hm)).2
    linarith only [down']
  have he : dTerm n (k+1) = (2*(k : ℚ)+1)*((n : ℚ)-k)^3*dTerm n k /
      (((k : ℚ)+1)^3*(2*((n : ℚ)-k)-1)) :=
    (eq_div_iff (mul_ne_zero (pow_ne_zero _ hk) hm1)).2 (by linarith only [next])
  rw [dCert, dCert, hd', hd, he]
  push_cast
  rw [show 2*((n : ℚ)-(k+1))-1=2*((n : ℚ)-k)-3 by ring,
      show 2*((n : ℚ)-1-k)-1=2*((n : ℚ)-k)-3 by ring]
  unfold recurrenceCoeff dPoly
  field_simp [hn0, hn1, hk, hm1, hm3]
  ring

private lemma s_telescoping {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (n : ℚ)^3*sTerm n k - 2*recurrenceCoeff n*sTerm (n-1) k +
      64*((n : ℚ)-1)^3*sTerm (n-2) k = sCert n (k+1) - sCert n k := by
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hs : (n : ℚ)+k ≠ 0 := by positivity
  have hs₁ : (n : ℚ)+k-1 ≠ 0 := by
    have : 0 ≤ (k : ℚ) := by positivity
    linarith
  have hs₂ : (n : ℚ)+k+1 ≠ 0 := by positivity
  have hk : (k : ℚ)+1 ≠ 0 := by positivity
  have down := sTerm_down (by omega : 1 ≤ n) k
  have down' := sTerm_down (by omega : 1 ≤ n-1) k
  rw [show n-1-1=n-2 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    show (n : ℚ)-1+k=(n : ℚ)+k-1 by ring] at down'
  have hd : sTerm (n-1) k = ((n : ℚ)-2*k)*sTerm n k / (4*((n : ℚ)+k)) :=
    (eq_div_iff (mul_ne_zero (by norm_num) hs)).2 (by linarith only [down])
  have hd' : sTerm (n-2) k = ((n : ℚ)-1-2*k)*sTerm (n-1) k / (4*((n : ℚ)+k-1)) :=
    (eq_div_iff (mul_ne_zero (by norm_num) hs₁)).2 (by linarith only [down'])
  have he : sTerm n (k+1) =
      (2*(k : ℚ)+1)*((n : ℚ)+k+1)*((n : ℚ)-2*k)*((n : ℚ)-2*k-1)*sTerm n k /
        (8*((k : ℚ)+1)^4) :=
    (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hk))).2
      (by linarith only [sTerm_next n k])
  rw [sCert, sCert, hd', hd, he]
  push_cast
  rw [show (n : ℚ)+(k+1)=(n : ℚ)+k+1 by ring,
    show (n : ℚ)+k+1-1=(n : ℚ)+k by ring]
  unfold recurrenceCoeff
  field_simp [hs, hs₁, hs₂, hk]
  ring

private def total (f : ℕ → ℕ → ℚ) (n : ℕ) := ∑ k ∈ range (n+1), f n k

private lemma total_recurrence (f c : ℕ → ℕ → ℚ) (hz : ∀ n k, n < k → f n k = 0)
    (h₀ : ∀ n, c n 0 = 0) (h₁ : ∀ n, c n (n+1) = 0)
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ k, (n : ℚ)^3*f n k - 2*recurrenceCoeff n*f (n-1) k +
      64*((n : ℚ)-1)^3*f (n-2) k = c n (k+1) - c n k) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℚ)^3*total f n - 2*recurrenceCoeff n*total f (n-1) +
      64*((n : ℚ)-1)^3*total f (n-2) = 0 := by
  have pad (m : ℕ) (hm : m ≤ n) : ∑ k ∈ range (n+1), f m k = total f m :=
    (sum_subset (range_mono (Nat.succ_le_succ hm)) (fun k _ hk =>
      hz _ _ (by simpa using hk))).symm
  have he := sum_congr (s₁ := range (n+1)) rfl (fun k _ => h n hn k)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    pad (n-1) (by omega), pad (n-2) (by omega), sum_range_sub, h₀, h₁, sub_zero] at he
  exact he

private lemma dTerm_cast {n k : ℕ} (hk : k ≤ n) :
    dTerm n k = ((n.choose k : ℕ) : ℚ)^2 * ((2*n-2*k).choose (n-k) : ℚ) *
      ((2*k).choose k : ℚ) := by
  have ch {a b : ℕ} (hb : b ≤ a) : (a.choose b : ℚ) =
      (a.factorial : ℚ) / ((b.factorial : ℚ) * ((a-b).factorial : ℚ)) := by
    apply (eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _))).2
    exact_mod_cast (by simpa only [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hb)
  rw [dTerm, show (n : ℤ) - k = ((n-k : ℕ) : ℤ) by omega, central_nat, central_nat, ch hk,
    show 2*n-2*k=2*(n-k) by omega, ch (by omega : n-k ≤ 2*(n-k)), ch (by omega : k ≤ 2*k),
    show 2*(n-k)-(n-k)=n-k by omega, show 2*k-k=k by omega]
  field_simp [fac_ne]

private lemma sTerm_cast {n k : ℕ} (hk : 2*k ≤ n) :
    sTerm n k = (4:ℚ)^(n-2*k) * (((2*k).choose k ^ 2 * (3*k).choose k : ℕ):ℚ) *
      ((n+k).choose (3*k) : ℚ) := by
  have ch {a b : ℕ} (hb : b ≤ a) : (a.choose b : ℚ) =
      (a.factorial : ℚ) / ((b.factorial : ℚ) * ((a-b).factorial : ℚ)) := by
    apply (eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _))).2
    exact_mod_cast (by simpa only [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hb)
  rw [sTerm, show (n : ℤ) - 2*k = ((n-2*k : ℕ) : ℤ) by omega, central_nat, scaledInvFac_nat]
  push_cast
  rw [ch (by omega : k ≤ 2*k), ch (by omega : k ≤ 3*k),
    ch (by omega : 3*k ≤ n+k), show 2*k-k=k by omega, show 3*k-k=2*k by omega,
    show n+k-3*k=n-2*k by omega]
  field_simp [fac_ne]

private theorem domb_transform : OMA.R_oeis_a228289_R1.H1 := by
  have drec := @total_recurrence dTerm dCert (fun _ _ => dTerm_zero)
    (by intro n; simp [dCert])
    (by intro n; rw [dCert, dTerm_zero (by omega), mul_zero])
    (fun _ hn => d_telescoping hn)
  have srec := @total_recurrence sTerm sCert (fun _ _ h => sTerm_zero (by omega))
    (by intro n; simp [sCert])
    (by intro n; rw [sCert, sTerm_zero (by omega), mul_zero])
    (fun _ hn => s_telescoping hn)
  have he (n : ℕ) : total dTerm n = total sTerm n := by
    induction n using Nat.twoStepInduction with
    | zero => norm_num [total, dTerm, sTerm, central, scaledInvFac]
    | one => norm_num [total, dTerm, sTerm, central, scaledInvFac, sum_range_succ]
    | more n h₀ h₁ =>
      have hd := drec (n := n+2) (by omega)
      have hs := srec (n := n+2) (by omega)
      simp only [show n+2-1=n+1 by omega, show n+2-2=n by omega, h₀, h₁] at hd hs
      have hh : ((n+2 : ℕ) : ℚ)^3 * (total dTerm (n+2) - total sTerm (n+2)) = 0 := by
        linear_combination hd - hs
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))
  intro n
  apply (Int.cast_injective (α := ℚ))
  rw [domb]
  push_cast
  have hd : total dTerm n = ∑ k ∈ range (n+1),
      ((n.choose k : ℕ) : ℚ)^2 * ((2*n-2*k).choose (n-k) : ℚ) *
        ((2*k).choose k : ℚ) :=
    sum_congr rfl fun _ hk => dTerm_cast (by have := mem_range.mp hk; omega)
  have hs : (∑ k ∈ range (n/2+1), sTerm n k) = total sTerm n :=
    sum_subset (range_mono (by omega)) (fun j _ hj =>
      sTerm_zero (by simp only [mem_range] at hj; omega))
  rw [← hd, he, ← hs]
  apply sum_congr rfl
  intro k hk
  simpa only [Nat.cast_mul, Nat.cast_pow] using sTerm_cast (by have := mem_range.mp hk; omega)

section Congruences

private abbrev Sq (p : ℕ) := ZMod (p^2)

private def reduce (p : ℕ) : Sq p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _

private lemma primeSq_neZero {p : ℕ} [Fact p.Prime] : NeZero (p^2) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

private lemma cast_prime_sq (p : ℕ) : (p : Sq p)^2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma znz {p n : ℕ} (h₀ : 0 < n) (h₁ : n < p) : (n : ZMod p) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt h₀ h₁ ((ZMod.natCast_eq_zero_iff _ _).1 h)

private lemma sq_unit {p : ℕ} [Fact p.Prime] {a : Sq p} (h : reduce p a ≠ 0) : IsUnit a := by
  let := primeSq_neZero (p := p)
  have he : a = (a.val : Sq p) := (ZMod.natCast_zmod_val a).symm
  have hh : ¬ p ∣ a.val := by
    intro hd
    exact h (by rw [he, map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hd)
  rw [he, ZMod.isUnit_iff_coprime]
  exact (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hh).symm.pow_right 2

private lemma cast_unit {p n : ℕ} [Fact p.Prime] (h₀ : 0 < n) (h₁ : n < p) :
    IsUnit (n : Sq p) :=
  sq_unit (by rw [map_natCast]; exact znz h₀ h₁)

private lemma fac_unit {p n : ℕ} [Fact p.Prime] (h : n < p) :
    IsUnit (n.factorial : Sq p) :=
  sq_unit (by rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
              exact not_le_of_gt h)

private lemma in_kernel {p : ℕ} [Fact p.Prime] {a : Sq p} (h : reduce p a = 0) :
    ∃ b : Sq p, a = (p : Sq p)*b := by
  let := primeSq_neZero (p := p)
  have hh : (a.val : ZMod p) = 0 := by
    rw [← map_natCast (reduce p), ZMod.natCast_zmod_val, h]
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hh
  exact ⟨k, by rw [← ZMod.natCast_zmod_val a, hk, Nat.cast_mul]⟩

private lemma mul_prime_congr {p : ℕ} [Fact p.Prime] {a b : Sq p}
    (h : reduce p a = reduce p b) : (p : Sq p)*a = (p : Sq p)*b := by
  obtain ⟨c, hc⟩ := in_kernel (a := a-b) (by rw [map_sub, h, sub_self])
  linear_combination (p : Sq p)*hc + c*cast_prime_sq p

private lemma kernel_sq {p : ℕ} [Fact p.Prime] {a : Sq p} (h : reduce p a = 0) : a^2 = 0 := by
  obtain ⟨b, rfl⟩ := in_kernel h
  rw [mul_pow, cast_prime_sq, zero_mul]

private lemma reduce_inv {p : ℕ} [Fact p.Prime] {a : Sq p} (h : IsUnit a) :
    reduce p a⁻¹ = (reduce p a)⁻¹ := by
  have hz := (h.map (reduce p)).ne_zero
  have hc := congrArg (reduce p) (ZMod.inv_mul_of_unit a h)
  simp only [map_mul, map_one] at hc
  exact (eq_div_iff hz).2 hc |>.trans (one_div _)

private lemma prod_first_order {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R)
    {e : R} (he : e^2 = 0) :
    ∏ i ∈ s, (1+e*f i) = 1+e*∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih]
    linear_combination (f i * ∑ j ∈ s, f j) * he

private lemma prod_perturb {p : ℕ} (s : Finset ℕ) (u v : ℕ → Sq p)
    (hu : ∀ i ∈ s, IsUnit (u i)) :
    ∏ i ∈ s, (u i + (p : Sq p)*v i) =
      (∏ i ∈ s, u i)*(1+(p : Sq p)*∑ i ∈ s, v i*(u i)⁻¹) := by
  calc
    _ = ∏ i ∈ s, u i * (1+(p : Sq p)*(v i*(u i)⁻¹)) := by
      apply prod_congr rfl
      intro i hi
      have hh := ZMod.mul_inv_of_unit _ (hu i hi)
      linear_combination -((p : Sq p)*v i)*hh
    _ = _ := by rw [prod_mul_distrib, prod_first_order _ _ (cast_prime_sq p)]

private lemma fac_prod {R : Type*} [CommSemiring R] (n : ℕ) :
    (n.factorial : R) = ∏ i ∈ range n, ((i : R)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ih, prod_range_succ, mul_comm]

private lemma choose_prod {R : Type*} [CommSemiring R] {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : R)*(k.factorial : R) = ∏ i ∈ range k, ((n-k : ℕ) + (i : R) + 1) := by
  have h : n.choose k * k.factorial = (n-k+1).ascFactorial k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n-k))
    rw [Nat.factorial_mul_ascFactorial, Nat.sub_add_cancel hk]
    simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.choose_mul_factorial_mul_factorial hk
  rw [← Nat.cast_mul, h, Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  push_cast
  apply prod_congr rfl
  intro i _
  ac_rfl

private lemma choose_desc {R : Type*} [CommRing R] {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : R)*(k.factorial : R) = ∏ i ∈ range k, ((n : R) - i) := by
  rw [← Nat.cast_mul, mul_comm (n.choose k), ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact prod_congr rfl fun i hi => Nat.cast_sub (by have := mem_range.mp hi; omega)

private def harmonic (R : Type*) [NatCast R] [One R] [AddCommMonoid R] [Inv R] (n : ℕ) : R :=
  ∑ i ∈ range n, ((i : R)+1)⁻¹

private def oddHarmonic (R : Type*) [Ring R] [Inv R] (n : ℕ) : R :=
  ∑ i ∈ range n, (2*(i : R)+1)⁻¹

private lemma reduce_harmonic {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n < p) :
    reduce p (harmonic (Sq p) n) = harmonic (ZMod p) n := by
  rw [harmonic, harmonic, map_sum]
  apply sum_congr rfl
  intro i hi
  rw [← Nat.cast_succ, reduce_inv (cast_unit (by omega) (by have := mem_range.mp hi; omega)),
    map_natCast, Nat.cast_succ]

private lemma cast_choose_shift {p : ℕ} [Fact p.Prime] {n k : ℕ} (hk : k ≤ n) (hn : n < p) :
    ((p+n).choose k : Sq p) = (n.choose k : Sq p) *
      (1+(p : Sq p)*(harmonic (Sq p) n - harmonic (Sq p) (n-k))) := by
  apply (fac_unit (p := p) (show k < p by omega)).mul_left_inj.mp
  rw [choose_prod (show k ≤ p+n by omega)]
  have he : p+n-k=p+(n-k) := by omega
  rw [he, Nat.cast_add]
  calc
    _ = ∏ i ∈ range k, (((n-k : ℕ) : Sq p)+(i : Sq p)+1+(p : Sq p)*1) := by
      apply prod_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [prod_perturb _ _ _ (fun i hi => by
        have := mem_range.mp hi
        convert cast_unit (p := p) (n := n-k+i+1) (by omega) (by omega) using 1
        push_cast
        rfl), ← choose_prod hk]
      have hh : (∑ i ∈ range k, (1 : Sq p)*(((n-k : ℕ) : Sq p)+i+1)⁻¹) =
          harmonic (Sq p) n - harmonic (Sq p) (n-k) := by
        unfold harmonic
        rw [show (∑ i ∈ range n, ((i : Sq p)+1)⁻¹) =
            ∑ i ∈ range (n-k+k), ((i : Sq p)+1)⁻¹ by rw [Nat.sub_add_cancel hk],
          sum_range_add]
        simp only [Nat.cast_add, one_mul, add_sub_cancel_left]
      rw [hh]
      ring

private lemma odd_product {R : Type*} [CommSemiring R] (j : ℕ) :
    (2*j).choose j * (j.factorial : R) = (2 : R)^j * ∏ i ∈ range j, (2*(i : R)+1) := by
  have hfac (j : ℕ) : (2*j).factorial =
      (2 : ℕ)^j * j.factorial * ∏ i ∈ range j, (2*i+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2*(j+1)=(2*j+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ (2*j), ih,
        pow_succ, Nat.factorial_succ j, prod_range_succ]
      ring
  have hn : (2*j).choose j * j.factorial = (2 : ℕ)^j * ∏ i ∈ range j, (2*i+1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos j)
    calc
      _ = (2*j).factorial := by
        simpa [show 2*j-j=j by omega] using
          Nat.choose_mul_factorial_mul_factorial (n := 2*j) (k := j) (by omega)
      _ = _ := by rw [hfac]; ring
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    using congrArg (fun z : ℕ => (z : R)) hn

private lemma double_harmonic {p : ℕ} [Fact p.Prime] (hp : 2 < p) {n : ℕ} (hn : 2*n < p) :
    harmonic (Sq p) (2*n) = oddHarmonic (Sq p) n + (2 : Sq p)⁻¹ * harmonic (Sq p) n := by
  have u₂ : IsUnit (2 : Sq p) := cast_unit (n := 2) (by decide) hp
  induction n with
  | zero => simp [harmonic, oddHarmonic]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    unfold harmonic oddHarmonic at *
    rw [sum_range_succ, sum_range_succ (f := fun i : ℕ => ((i : Sq p)+1)⁻¹),
      sum_range_succ (f := fun i : ℕ => (2*(i : Sq p)+1)⁻¹),
      sum_range_succ (f := fun i : ℕ => ((i : Sq p)+1)⁻¹) n, ih (by omega)]
    push_cast
    have hu : IsUnit ((n : Sq p)+1) := by
      simpa only [Nat.cast_succ] using cast_unit (p := p) (n := n+1) (by omega) (by omega)
    have h₂ : ((2 : Sq p)*n+1+1)⁻¹ = (2 : Sq p)⁻¹*((n : Sq p)+1)⁻¹ := by
      have h := u₂.mul hu
      rw [show (2 : Sq p)*n+1+1=2*((n : Sq p)+1) by ring]
      apply h.mul_right_inj.mp
      rw [ZMod.mul_inv_of_unit _ h]
      have h1 := ZMod.mul_inv_of_unit _ u₂
      have h2 := ZMod.mul_inv_of_unit _ hu
      symm
      calc
        _ = (2 * (2 : Sq p)⁻¹) * (((n : Sq p)+1)*((n : Sq p)+1)⁻¹) := by ring
        _ = _ := by rw [h1,h2,one_mul]
    rw [h₂]
    ring

private lemma central_ratio {p h j : ℕ} [Fact p.Prime] (hp : p=2*h+1) (hj : j ≤ h)
    (hp4 : 4 < p) :
    (((2*j).choose j : Sq p) * (4 : Sq p)⁻¹^j)^2 =
      (h.choose j : Sq p)^2 * (1+2*(p : Sq p)*oddHarmonic (Sq p) j) := by
  let P : Sq p := p
  let o := oddHarmonic (Sq p) j
  let F : Sq p := j.factorial
  let A : Sq p := ((2*j).choose j : Sq p) * (4 : Sq p)⁻¹^j
  let B : Sq p := h.choose j
  have hf : IsUnit F := fac_unit (by omega)
  have hu₂ : IsUnit (2 : Sq p) := cast_unit (n := 2) (by decide) (by omega)
  have hu₄ : IsUnit (4 : Sq p) := cast_unit (n := 4) (by decide) hp4
  have hd : (2 : Sq p)^j * B * F =
      (-1 : Sq p)^j * (∏ i ∈ range j, (2*(i : Sq p)+1)) * (1-P*o) := by
    dsimp [B,F]
    rw [mul_assoc, choose_desc hj, ← show (∏ _i ∈ range j, (2 : Sq p)) = (2 : Sq p)^j by simp,
      ← prod_mul_distrib]
    calc
      _ = ∏ i ∈ range j, (-1 : Sq p) * ((2*(i : Sq p)+1)+P*(-1)) := by
        apply prod_congr rfl
        intro i _
        have hh : P = 2*(h : Sq p)+1 := by dsimp [P]; rw [hp]; push_cast; rfl
        rw [hh]
        ring
      _ = _ := by
        rw [prod_mul_distrib, prod_const, card_range, prod_perturb _ _ _ (fun i hi => by
          have := mem_range.mp hi
          convert cast_unit (p := p) (n := 2*i+1) (by omega) (by omega) using 1
          push_cast
          rfl)]
        simp only [neg_one_mul, sum_neg_distrib, o, oddHarmonic, P, mul_neg, ← sub_eq_add_neg, mul_assoc]
  have ha : (2 : Sq p)^j * A * F = ∏ i ∈ range j, (2*(i : Sq p)+1) := by
    dsimp [A,F]
    calc
      _ = ((2*j).choose j : Sq p) * (j.factorial : Sq p) *
          ((2 : Sq p)^j * (4 : Sq p)⁻¹^j) := by ring
      _ = _ := by
        rw [odd_product]
        have he : (2 : Sq p)^j * ((2 : Sq p)^j * (4 : Sq p)⁻¹^j) = 1 := by
          rw [← mul_assoc, ← mul_pow, show (2 : Sq p)*2=4 by ring,
            ← mul_pow, ZMod.mul_inv_of_unit _ hu₄, one_pow]
        rw [mul_comm ((2 : Sq p)^j), mul_assoc, he, mul_one]
  have he : B = (-1 : Sq p)^j * A * (1-P*o) := by
    apply (hf.mul (hu₂.pow j)).mul_left_inj.mp
    calc
      _ = (2 : Sq p)^j * B * F := by ring
      _ = _ := by rw [hd, ← ha]; ring
  have he' : A = (-1 : Sq p)^j * B * (1+P*o) := by
    have hn : (-1 : Sq p)^j * (-1 : Sq p)^j = 1 := by rw [← mul_pow]; simp
    have hz : (1-P*o)*(1+P*o)=1 := by
      linear_combination -o^2*cast_prime_sq p
    calc
      _ = A * ((-1 : Sq p)^j * (-1 : Sq p)^j) * ((1-P*o)*(1+P*o)) := by rw [hn,hz,mul_one,mul_one]
      _ = _ := by rw [he]; ring
  change A^2 = B^2*(1+2*P*o)
  rw [he', mul_pow, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul]
  linear_combination B^2*o^2*cast_prime_sq p

private def weight (j : ℕ) : ℕ :=
  (2*j).choose j ^ 2 * (3*j).choose j

private def windowTerm (p j : ℕ) : Sq p :=
  (4 : Sq p)⁻¹^(2*j) * (weight j : Sq p) * ((p+j).choose (3*j+1) : Sq p)

private lemma hockey (n j k : ℕ) :
    ∑ i ∈ range n, (j+i).choose k = (j+n).choose (k+1) - j.choose (k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show j+(n+1)=j+n+1 by omega, Nat.choose_succ_succ]
    have hm : j.choose (k+1) ≤ (j+n).choose (k+1) := Nat.choose_le_choose _ (by omega)
    simp only [Nat.succ_eq_add_one]
    omega

private lemma domb_window {p h : ℕ} [Fact p.Prime] (hp : p=2*h+1) (hp4 : 4 < p) :
    (∑ k ∈ range p, (domb k : Sq p) * (4 : Sq p)⁻¹^k) =
      ∑ j ∈ range (h+1), windowTerm p j := by
  let V : Sq p := (4 : Sq p)⁻¹
  have hv : (4 : Sq p)*V = 1 :=
    ZMod.mul_inv_of_unit _ (cast_unit (n := 4) (by decide) hp4)
  have he {k : ℕ} (hk : k < p) :
      (domb k : Sq p) * V^k =
        ∑ j ∈ range (h+1), V^(2*j) * (weight j : Sq p) * ((j+k).choose (3*j) : Sq p) := by
    rw [domb_transform k]
    push_cast
    rw [sum_mul]
    trans ∑ j ∈ range (k/2+1), V^(2*j) * (weight j : Sq p) * ((j+k).choose (3*j) : Sq p)
    · apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [show V^k=V^(2*j)*V^(k-2*j) by rw [← pow_add]; congr 1; omega]
      have hcan : (4 : Sq p)^(k-2*j)*V^(k-2*j)=1 := by rw [← mul_pow, hv, one_pow]
      rw [weight, Nat.cast_mul, Nat.cast_pow, Nat.add_comm k j]
      linear_combination (((2*j).choose j : Sq p)^2 * ((3*j).choose j : Sq p) *
        ((j+k).choose (3*j) : Sq p) * V^(2*j)) * hcan
    · apply sum_subset (range_mono (by omega))
      intro j _ hj
      simp only [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega : j+k<3*j), Nat.cast_zero, mul_zero]
  rw [show (4 : Sq p)⁻¹ = V from rfl, sum_congr rfl (fun k hk => he (mem_range.mp hk)),
    sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, ← Nat.cast_sum, hockey, Nat.choose_eq_zero_of_lt (by omega : j<3*j+1),
    Nat.sub_zero, Nat.add_comm j p]
  rfl

private lemma window_factor (p j : ℕ) :
    weight j * (p+j).choose (3*j+1) * (3*j+1) * j.factorial^3 =
      p * ((2*j).choose j) * (∏ i ∈ range j, (p+i+1)) *
        ∏ i ∈ range (2*j), (p-1-i) := by
  have h₂ : (2*j).choose j * j.factorial * j.factorial = (2*j).factorial := by
    simpa [show 2*j-j=j by omega] using
      Nat.choose_mul_factorial_mul_factorial (n := 2*j) (k := j) (by omega)
  have h₃ : (3*j).choose j * j.factorial * (2*j).factorial = (3*j).factorial := by
    simpa [show 3*j-j=2*j by omega] using
      Nat.choose_mul_factorial_mul_factorial (n := 3*j) (k := j) (by omega)
  have hw : weight j * j.factorial^3 = ((2*j).choose j) * (3*j).factorial := by
    unfold weight
    calc
      _ = ((2*j).choose j) * ((3*j).choose j * j.factorial) *
          ((2*j).choose j * j.factorial * j.factorial) := by ring
      _ = _ := by rw [h₂, mul_assoc, h₃]
  calc
    _ = (weight j * j.factorial^3) * ((3*j+1) * (p+j).choose (3*j+1)) := by ring
    _ = ((2*j).choose j) * (p+j).descFactorial (3*j+1) := by
      rw [hw, Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
      ring
    _ = _ := by
      rw [Nat.descFactorial_eq_prod_range, show 3*j+1=j+1+2*j by omega,
        prod_range_add, prod_range_succ, Nat.add_sub_cancel]
      have hplus : (∏ i ∈ range j, (p+j-i)) = ∏ i ∈ range j, (p+i+1) := by
        rw [← prod_range_reflect (fun i => p+i+1) j]
        apply prod_congr rfl
        intro i hi
        have := mem_range.mp hi
        omega
      have hminus : (∏ i ∈ range (2*j), (p+j-(j+1+i))) = ∏ i ∈ range (2*j), (p-1-i) := by
        apply prod_congr rfl
        intro i _
        omega
      rw [hplus, hminus]
      ring

private lemma window_product {p h j : ℕ} [Fact p.Prime] (hp : p=2*h+1) (hp4 : 4 < p)
    (hj : j ≤ h) :
    (4 : Sq p)⁻¹^(2*j) * ((2*j).choose j : Sq p) *
        (∏ i ∈ range j, ((p : Sq p)+i+1)) *
        (∏ i ∈ range (2*j), ((p : Sq p)-1-i)) =
      (j.factorial : Sq p)^3 * (h.choose j : Sq p)^2 *
        (1+(p : Sq p)*harmonic (Sq p) (2*j)) := by
  let P : Sq p := p
  let H := harmonic (Sq p)
  let A : Sq p := ((2*j).choose j : Sq p) * (4 : Sq p)⁻¹^j
  let B : Sq p := h.choose j
  have hplus : (∏ i ∈ range j, (P+i+1)) = (j.factorial : Sq p)*(1+P*H j) := by
    simp_rw [show ∀ i : ℕ, P+i+1 = ((i : Sq p)+1)+P*1 by intro; ring]
    rw [prod_perturb _ _ _ (fun i hi => by
      rw [← Nat.cast_succ]; exact cast_unit (by omega) (by have := mem_range.mp hi; omega)),
      ← fac_prod]
    simp [P, H, harmonic]
  have hminus : (∏ i ∈ range (2*j), (P-1-i)) = ((2*j).factorial : Sq p)*(1-P*H (2*j)) := by
    simp_rw [show ∀ i : ℕ, P-1-i = (-1 : Sq p)*(((i : Sq p)+1)+P*(-1)) by intro; ring]
    rw [prod_mul_distrib, prod_const, card_range, pow_mul, neg_one_sq, one_pow, one_mul,
      prod_perturb _ _ _ (fun i hi => by
        rw [← Nat.cast_succ]; exact cast_unit (by omega) (by have := mem_range.mp hi; omega)),
      ← fac_prod]
    simp only [neg_one_mul, sum_neg_distrib, H, harmonic, P, mul_neg, sub_eq_add_neg]
  have hf : ((2*j).factorial : Sq p) =
      ((2*j).choose j : Sq p) * (j.factorial : Sq p)^2 := by
    have hh := Nat.choose_mul_factorial_mul_factorial (n := 2*j) (k := j) (by omega)
    simpa only [show 2*j-j=j by omega, pow_two, ← mul_assoc, Nat.cast_mul] using
      (congrArg (fun n : ℕ => (n : Sq p)) hh).symm
  have ha := central_ratio hp hj hp4
  have ht := double_harmonic (p := p) (by omega) (show 2*j<p by omega)
  have h₂ := ZMod.mul_inv_of_unit (2 : Sq p) (cast_unit (n := 2) (by decide) (by omega))
  have ho : 2*oddHarmonic (Sq p) j + H j - H (2*j) = H (2*j) := by
    change 2*oddHarmonic (Sq p) j + harmonic (Sq p) j - harmonic (Sq p) (2*j) =
      harmonic (Sq p) (2*j)
    linear_combination -2*ht - H j*h₂
  change _ = (j.factorial : Sq p)^3 * B^2 * (1+P*H (2*j))
  have hv : (4 : Sq p)⁻¹^(2*j) = (4 : Sq p)⁻¹^j * (4 : Sq p)⁻¹^j := by
    rw [← pow_add, ← two_mul]
  rw [hv, hplus, hminus, hf]
  calc
    _ = (j.factorial : Sq p)^3 * A^2 * (1+P*H j)*(1-P*H (2*j)) := by
      dsimp [A]
      ring
    _ = _ := by
      change A^2 = B^2*(1+2*P*oddHarmonic (Sq p) j) at ha
      rw [ha]
      linear_combination (j.factorial : Sq p)^3 * B^2 * P * ho +
        (j.factorial : Sq p)^3 * B^2 *
          (2*oddHarmonic (Sq p) j * (H j - H (2*j)) - H j*H (2*j) -
            2*P*oddHarmonic (Sq p) j*H j*H (2*j)) * cast_prime_sq p

private lemma window_nonspecial {p h j : ℕ} [Fact p.Prime] (hp : p=2*h+1) (hp4 : 4 < p)
    (hj : j ≤ h) (hne : 3*j+1 ≠ p) :
    windowTerm p j = (p : Sq p) * (h.choose j : Sq p)^2 * ((3*j+1 : ℕ) : Sq p)⁻¹ := by
  have hf := fac_unit (p := p) (n := j) (by omega)
  have hu : IsUnit ((3*j+1 : ℕ) : Sq p) := by
    apply sq_unit
    rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hk₁ : k ≠ 0 := by intro hz; simp [hz] at hk
    have hk₂ : k < 2 := by
      by_contra hn
      have hm := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
      omega
    have : k = 1 := by omega
    exact hne (by simpa [this] using hk)
  apply (hu.mul (hf.pow 3)).mul_left_inj.mp
  have hnat := window_factor p j
  have hcast : ((∏ i ∈ range (2*j), (p-1-i) : ℕ) : Sq p) =
      ∏ i ∈ range (2*j), ((p : Sq p)-1-i) := by
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ p-1), Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hh := congrArg (fun n : ℕ => (n : Sq p)) hnat
  simp only [Nat.cast_mul, Nat.cast_pow, hcast, Nat.cast_prod, Nat.cast_add, Nat.cast_one] at hh
  have hprod := window_product hp hp4 hj
  have hi := ZMod.mul_inv_of_unit _ hu
  push_cast at hi ⊢
  unfold windowTerm
  linear_combination (4 : Sq p)⁻¹^(2*j)*hh + (p : Sq p)*hprod -
    ((p : Sq p) * (h.choose j : Sq p)^2 * (j.factorial : Sq p)^3)*hi +
    (j.factorial : Sq p)^3 * (h.choose j : Sq p)^2 *
      harmonic (Sq p) (2*j) * cast_prime_sq p

private lemma window_special {p h j : ℕ} [Fact p.Prime] (hp : p=2*h+1) (hp4 : 4 < p)
    (hj : j ≤ h) (hs : 3*j+1 = p) :
    windowTerm p j = (h.choose j : Sq p)^2 * (1+(p : Sq p)*harmonic (Sq p) (2*j)) := by
  have hf := fac_unit (p := p) (n := j) (by omega)
  apply (hf.pow 3).mul_left_inj.mp
  have hnat := window_factor p j
  rw [hs] at hnat
  have hnat' : weight j * (p+j).choose p * j.factorial^3 =
      ((2*j).choose j) * (∏ i ∈ range j, (p+i+1)) * ∏ i ∈ range (2*j), (p-1-i) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
    convert hnat using 1 <;> ring
  have hcast : ((∏ i ∈ range (2*j), (p-1-i) : ℕ) : Sq p) =
      ∏ i ∈ range (2*j), ((p : Sq p)-1-i) := by
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ p-1), Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hh := congrArg (fun n : ℕ => (n : Sq p)) hnat'
  simp only [Nat.cast_mul, Nat.cast_pow, hcast, Nat.cast_prod, Nat.cast_add, Nat.cast_one] at hh
  have h := window_product hp hp4 hj
  unfold windowTerm
  rw [hs]
  linear_combination (4 : Sq p)⁻¹^(2*j)*hh + h

private lemma range_erase (n j : ℕ) (hj : j ≤ n) :
    (range (n+1)).erase j =
      range j ∪ (range (n-j)).map ⟨fun i => j+1+i, by intro a b h; change j+1+a=j+1+b at h; omega⟩ := by
  ext i
  simp only [mem_erase, mem_range, mem_union, mem_map]
  constructor
  · intro ⟨hne, hi⟩
    by_cases h : i<j
    · exact Or.inl h
    · exact Or.inr ⟨i-(j+1), by omega, by change j+1+(i-(j+1))=i; omega⟩
  · rintro (hi | ⟨a, ha, rfl⟩)
    · omega
    · change j+1+a ≠ j ∧ j+1+a < n+1
      omega

private lemma range_erase_disjoint (n j : ℕ) :
    Disjoint (range j) ((range (n-j)).map ⟨fun i => j+1+i, by intro a b h; change j+1+a=j+1+b at h; omega⟩) := by
  rw [disjoint_left]
  simp only [mem_range, mem_map]
  rintro i hi ⟨a, ha, rfl⟩
  change j+1+a<j at hi
  omega

private lemma erase_prod {M : Type*} [CommMonoid M] (n j : ℕ) (hj : j ≤ n) (f : ℕ → M) :
    ∏ i ∈ (range (n+1)).erase j, f i =
      (∏ i ∈ range j, f i) * ∏ i ∈ range (n-j), f (j+1+i) := by
  rw [range_erase _ _ hj, prod_union (range_erase_disjoint _ _), prod_map]
  rfl

private lemma erase_sum {M : Type*} [AddCommMonoid M] (n j : ℕ) (hj : j ≤ n) (f : ℕ → M) :
    ∑ i ∈ (range (n+1)).erase j, f i =
      (∑ i ∈ range j, f i) + ∑ i ∈ range (n-j), f (j+1+i) := by
  rw [range_erase _ _ hj, sum_union (range_erase_disjoint _ _), sum_map]
  rfl

/- Clearing the denominator in the partial fraction expansion gives this
polynomial identity. Its values at `-j` follow from products of factorials. -/
open Polynomial in
private lemma residue_numerator {p h : ℕ} [Fact p.Prime] (hp : p=2*h+1) :
    (∑ j ∈ range (h+1), C ((h.choose j : ZMod p)^2) *
      ∏ i ∈ (range (h+1)).erase j, (X + C (i : ZMod p))) =
        ∏ i ∈ range h, (C ((i : ZMod p)+1) - X) := by
  let f (i : ℕ) : (ZMod p)[X] := X + C (i : ZMod p)
  let g (i : ℕ) : (ZMod p)[X] := C ((i : ZMod p)+1) - X
  let s := range (h+1)
  let a (j : Fin (h+1)) : ZMod p := -(j.val : ZMod p)
  have ainj : Function.Injective a := by
    intro i j hij
    apply Fin.ext
    have hh := congrArg ZMod.val (neg_injective hij)
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i.val<p),
      Nat.mod_eq_of_lt (by omega : j.val<p)] using hh
  change (∑ j ∈ s, C ((h.choose j : ZMod p)^2) * ∏ i ∈ s.erase j, f i) = ∏ i ∈ range h, g i
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ ainj
  · intro j
    let k := j.val
    have hk : k ≤ h := by have := j.isLt; omega
    have hks : k ∈ s := mem_range.mpr j.isLt
    have eval_f (i : ℕ) : eval (a j) (f i) = (i : ZMod p)-k := by simp [a, f, k]; ring
    have eval_g (i : ℕ) : eval (a j) (g i) = (k : ZMod p)+i+1 := by simp [a, g, k]; ring
    change (evalRingHom (a j)) _ = (evalRingHom (a j)) _
    simp only [map_sum, map_mul, map_prod, coe_evalRingHom, eval_C, eval_f, eval_g]
    rw [← sum_erase_add _ _ hks, sum_eq_zero (fun l hl => by
      have hl' : l ≠ k := (mem_erase.mp hl).1
      have hkm : k ∈ s.erase l := mem_erase.mpr ⟨Ne.symm hl', hks⟩
      rw [← prod_erase_mul _ _ hkm, sub_self, mul_zero, mul_zero]), zero_add]
    change (h.choose k : ZMod p)^2 * (∏ i ∈ (range (h+1)).erase k, ((i : ZMod p)-k)) =
      ∏ i ∈ range h, ((k : ZMod p)+i+1)
    rw [erase_prod _ _ hk]
    have hn : (∏ i ∈ range k, ((i : ZMod p)-k)) = (-1 : ZMod p)^k * (k.factorial : ZMod p) := by
      simp_rw [show ∀ i : ℕ, (i : ZMod p)-k = (-1 : ZMod p)*((k : ZMod p)-i) by intro; ring]
      rw [prod_mul_distrib, prod_const, card_range, ← choose_desc le_rfl, Nat.choose_self, Nat.cast_one, one_mul]
    have hpos : (∏ i ∈ range (h-k), (((k+1+i : ℕ) : ZMod p)-k)) =
        ((h-k).factorial : ZMod p) := by
      rw [fac_prod]
      apply prod_congr rfl
      intro i _
      push_cast
      ring
    rw [hn, hpos]
    have hc : (h.choose k : ZMod p)*(k.factorial : ZMod p)*((h-k).factorial : ZMod p) =
        (h.factorial : ZMod p) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hk]
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    have hh : 2*(h : ZMod p)+1=0 := by
      simpa only [hp, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hp0
    have hshift : (∏ i ∈ range k, ((h : ZMod p)+i+1)) =
        (-1 : ZMod p)^k * (h.choose k : ZMod p)*(k.factorial : ZMod p) := by
      simp_rw [show ∀ i : ℕ, (h : ZMod p)+i+1=(-1 : ZMod p)*((h : ZMod p)-i) by
        intro; linear_combination hh]
      rw [prod_mul_distrib, prod_const, card_range, ← choose_desc hk, mul_assoc]
    have hfac : (k.factorial : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
      omega
    apply mul_right_cancel₀ hfac
    have h₁ := fac_prod (R := ZMod p) (k+h)
    have h₂ := fac_prod (R := ZMod p) (h+k)
    rw [prod_range_add, ← fac_prod] at h₁ h₂
    simp only [Nat.cast_add] at h₁ h₂
    have heq : ((k+h).factorial : ZMod p) = ((h+k).factorial : ZMod p) := by rw [Nat.add_comm k h]
    rw [hshift] at h₂
    linear_combination (h.choose k : ZMod p)*(-1 : ZMod p)^k*(k.factorial : ZMod p)*hc +
      h₁ - h₂ - heq
  · have hf (i : ℕ) : (f i).natDegree ≤ 1 := by dsimp [f]; rw [natDegree_X_add_C]
    have hg (i : ℕ) : (g i).natDegree ≤ 1 := by
      dsimp [g]
      exact (natDegree_sub_le _ _).trans (by rw [natDegree_C, natDegree_X]; decide)
    rw [Fintype.card_fin, max_lt_iff]
    constructor
    · apply Nat.lt_succ_of_le
      apply natDegree_sum_le_of_forall_le
      intro j hj
      refine natDegree_mul_le.trans ?_
      simp only [natDegree_C, zero_add]
      refine (natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ s.erase j, 1 := sum_le_sum fun i _ => hf i
        _ = h := by simp [s, card_erase_of_mem hj]
    · apply Nat.lt_succ_of_le
      refine (natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ range h, 1 := sum_le_sum fun i _ => hg i
        _ = h := by simp

open Polynomial in
private lemma eval_linear_derivative {K : Type*} [Field K] (s : Finset ℕ) (f : ℕ → K)
    (a c : K) :
    eval a (derivative (∏ i ∈ s, (C c * X + C (f i)))) =
      ∑ i ∈ s, c * ∏ j ∈ s.erase i, (c*a+f j) := by
  rw [derivative_prod_finset]
  change (evalRingHom a) _ = _
  simp only [map_sum, map_mul, map_prod, map_add, coe_evalRingHom, eval_C, eval_X,
    derivative_mul, derivative_C, zero_mul, derivative_X, mul_one, zero_add, add_zero,
    mul_comm _ c]

private lemma harmonic_interval {R : Type*} [Ring R] [Inv R] (n k : ℕ) :
    harmonic R (n+k) - harmonic R n =
      ∑ i ∈ range k, ((n : R)+i+1)⁻¹ := by
  simp only [harmonic, sum_range_add, Nat.cast_add, add_sub_cancel_left]

/- Differentiating the cleared identity at `-m` gives the finite sum
with its pole at `m` omitted. -/
open Polynomial in
private lemma nonspecial_sum {p h m : ℕ} [Fact p.Prime] (hp : p=2*h+1) (hm : m ≤ h) :
    (∑ j ∈ (range (h+1)).erase m, (h.choose j : ZMod p)^2 * ((j : ZMod p)-m)⁻¹) =
      (h.choose m : ZMod p)^2 *
        (2*harmonic (ZMod p) m - harmonic (ZMod p) (h+m) - harmonic (ZMod p) (h-m)) := by
  let F := ZMod p
  let s := range (h+1)
  let a : F := -(m : F)
  let d (i : ℕ) : F := (i : F)-m
  let v (i : ℕ) : F := (m : F)+i+1
  let w (i : ℕ) : F := (h.choose i : F)^2
  let D := ∏ i ∈ s.erase m, d i
  let U := ∏ i ∈ range h, v i
  have hms : m ∈ s := mem_range.mpr (by omega)
  have hdn (i : ℕ) (hi : i ∈ s.erase m) : d i ≠ 0 := by
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    have ilt := mem_range.mp hi
    intro he
    have hh : (i : ZMod p) = (m : ZMod p) := sub_eq_zero.mp he
    have hv := congrArg ZMod.val hh
    exact hne (by simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i<p),
      Nat.mod_eq_of_lt (by omega : m<p)] using hv)
  have hvn (i : ℕ) (hi : i ∈ range h) : v i ≠ 0 := by
    have := mem_range.mp hi
    simpa only [v, Nat.cast_add, Nat.cast_one] using znz (p := p) (n := m+i+1) (by omega) (by omega)
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr hdn
  let l (i : ℕ) : F[X] := C (1 : F) * X + C (i : F)
  let r (i : ℕ) : F[X] := C (-1 : F) * X + C ((i : F)+1)
  have hpoly : ∑ j ∈ s, C (w j) * ∏ i ∈ s.erase j, l i = ∏ i ∈ range h, r i := by
    simpa only [s, w, l, r, map_one, map_neg, one_mul, neg_one_mul, sub_eq_neg_add, add_comm] using
      residue_numerator hp
  have heval (i : ℕ) : eval a (l i) = d i := by simp [l,a,d]; ring
  have hreval (i : ℕ) : eval a (r i) = v i := by simp [r,a,v]; ring
  have hc : w m * D = U := by
    have he := congrArg (evalRingHom a) hpoly
    simp only [map_sum, map_mul, map_prod, coe_evalRingHom, eval_C, heval, hreval] at he
    rw [← sum_erase_add _ _ hms, sum_eq_zero (fun i hi => by
      have hmi : m ∈ s.erase i := mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, hms⟩
      rw [← prod_erase_mul _ _ hmi, show d m=0 by simp [d], mul_zero, mul_zero]), zero_add] at he
    exact he
  have hder := congrArg (fun P : F[X] => eval a (derivative P)) hpoly
  have heL (j : ℕ) :
      eval a (derivative (∏ i ∈ s.erase j, l i)) =
        ∑ i ∈ s.erase j, ∏ k ∈ (s.erase j).erase i, d k := by
    simpa only [l, a, d, one_mul, sub_eq_neg_add] using
      eval_linear_derivative (s.erase j) (fun i => (i : F)) a 1
  have heR :
      eval a (derivative (∏ i ∈ range h, r i)) =
        -(U * ∑ i ∈ range h, (v i)⁻¹) := by
    rw [show (∏ i ∈ range h, r i) = ∏ i ∈ range h, (C (-1 : F)*X+C ((i : F)+1)) from rfl,
      eval_linear_derivative]
    have hneg : -(-(m : F))=(m : F) := neg_neg _
    simp only [a, neg_one_mul, hneg, ← add_assoc]
    change (∑ i ∈ range h, -(∏ j ∈ (range h).erase i, v j)) =
      -(U * ∑ i ∈ range h, (v i)⁻¹)
    rw [sum_neg_distrib, neg_inj, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show U=(∏ j ∈ (range h).erase i, v j)*v i from (prod_erase_mul _ _ hi).symm,
      mul_assoc, mul_inv_cancel₀ (hvn _ hi), mul_one]
  have helog :
      eval a (derivative (∏ i ∈ s.erase m, l i)) =
        D * ∑ i ∈ s.erase m, (d i)⁻¹ := by
    rw [heL, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show D=(∏ j ∈ (s.erase m).erase i, d j)*d i from (prod_erase_mul _ _ hi).symm,
      mul_assoc, mul_inv_cancel₀ (hdn _ hi), mul_one]
  have heother (j : ℕ) (hj : j ∈ s.erase m) :
      eval a (derivative (∏ i ∈ s.erase j, l i)) = D * (d j)⁻¹ := by
    have hmi : m ∈ s.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, hms⟩
    rw [← prod_erase_mul _ _ hmi, derivative_mul, eval_add, eval_mul, eval_mul, heval,
      show d m = 0 by simp [d], mul_zero, zero_add,
      show derivative (l m) = 1 by simp [l], eval_one, mul_one]
    change (evalRingHom a) _ = _
    rw [map_prod]
    simp only [coe_evalRingHom, heval]
    rw [erase_right_comm, show D=(∏ k ∈ (s.erase m).erase j, d k)*d j from
      (prod_erase_mul _ _ hj).symm, mul_assoc, mul_inv_cancel₀ (hdn _ hj), mul_one]
  simp only [derivative_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C, heR] at hder
  rw [← sum_erase_add _ _ hms, helog, sum_congr rfl (fun j hj => by rw [heother j hj]),
    show (∑ j ∈ s.erase m, w j * (D * (d j)⁻¹)) =
      D * ∑ j ∈ s.erase m, w j * (d j)⁻¹ by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,
    ← hc] at hder
  have hUlog : (∑ i ∈ range h, (v i)⁻¹) = harmonic F (h+m) - harmonic F m := by
    rw [Nat.add_comm h m, harmonic_interval]
  have hDlog : (∑ i ∈ s.erase m, (d i)⁻¹) = harmonic F (h-m) - harmonic F m := by
    rw [show s=range (h+1) by rfl, erase_sum _ _ hm]
    have hl : (∑ i ∈ range m, (d i)⁻¹) = -harmonic F m := by
      rw [← sum_range_reflect (fun i => (d i)⁻¹) m, harmonic, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show d (m-1-i) = -((i : F)+1) by
        dsimp [d]
        rw [Nat.cast_sub (by omega : i ≤ m-1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        ring, inv_neg]
    rw [hl, sub_eq_neg_add]
    congr 1
    unfold harmonic
    apply sum_congr rfl
    intro i _
    rw [show d (m+1+i) = (i : F)+1 by dsimp [d]; push_cast; ring]
  rw [hUlog, hDlog] at hder
  apply mul_left_cancel₀ hD
  change D * (∑ j ∈ s.erase m, w j * (d j)⁻¹) =
    D * (w m * (2*harmonic F m - harmonic F (h+m) - harmonic F (h-m)))
  linear_combination hder

private lemma harm_reflect {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {k : ℕ} (hk : k < p) :
    harmonic (ZMod p) (p-1-k) = harmonic (ZMod p) k := by
  let F := ZMod p
  let H := harmonic F
  have neg_tail {a b : ℕ} (hab : a+b=p-1) :
      (∑ i ∈ range b, ((a : F)+i+1)⁻¹) = -H b := by
    rw [← sum_range_reflect (fun i : ℕ => ((a : F)+i+1)⁻¹), show H b=harmonic F b from rfl,
      harmonic, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : (a : F)+((b-1-i : ℕ) : F)+1 = -((i : F)+1) := by
      have hh : a+(b-1-i)+1+(i+1)=p := by omega
      have hz := congrArg (fun n : ℕ => (n : F)) hh
      push_cast at hz
      change _ = (p : ZMod p) at hz
      rw [ZMod.natCast_self] at hz
      linear_combination hz
    rw [he, inv_neg]
  have h₀ : H (p-1) = -H (p-1) := by
    simpa [H, harmonic] using neg_tail (a := 0) (b := p-1) (by simp)
  have he : H (p-1)=0 := by
    have hz : (2 : F)*H (p-1)=0 := by linear_combination h₀
    exact (mul_eq_zero.mp hz).resolve_left (znz (by decide : 0<2) hp2)
  have hh := harmonic_interval (R := F) (p-1-k) k
  rw [Nat.sub_add_cancel (by omega), neg_tail (by omega)] at hh
  change H (p-1) - H (p-1-k) = -H k at hh
  change H (p-1-k) = H k
  linear_combination he - hh

private lemma harm_half {p t : ℕ} [Fact p.Prime] (hp : p=6*t+1) (ht : 0<t) :
    harmonic (ZMod p) (3*t) + harmonic (ZMod p) (2*t) = harmonic (ZMod p) t := by
  let F := ZMod p
  let H := harmonic F
  let S := oddHarmonic F
  have hu : IsUnit (2 : Sq p) := cast_unit (n := 2) (by decide) (by omega)
  have hz : (2 : F) ≠ 0 := znz (n := 2) (by decide) (by omega)
  have hp0 : (p : F)=0 := ZMod.natCast_self p
  have hodd : reduce p (oddHarmonic (Sq p) t) = S t := by
    unfold oddHarmonic S
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hcast : ((2 : Sq p)*(i : Sq p)+1)=((2*i+1 : ℕ) : Sq p) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [hcast, reduce_inv (cast_unit (p := p) (n := 2*i+1) (by omega) (by omega)),
      map_natCast]
    change (((2*i+1 : ℕ) : ZMod p)⁻¹) = ((2 : ZMod p)*i+1)⁻¹
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hd := congrArg (reduce p) (double_harmonic (p := p) (n := t) (by omega) (by omega))
  simp only [map_add, map_mul, reduce_inv hu, map_ofNat, reduce_harmonic (by omega : 2*t<p),
    reduce_harmonic (by omega : t<p), hodd] at hd
  change H (2*t) = S t + (2 : F)⁻¹ * H t at hd
  have hr : S t = -(2 : F)⁻¹ * (H (3*t)-H (2*t)) := by
    rw [show H (3*t) - H (2*t) = ∑ i ∈ range t, ((2*t : ℕ)+(i : F)+1)⁻¹ by
      rw [show 3*t=2*t+t by omega]; exact harmonic_interval _ _]
    unfold S oddHarmonic
    rw [← sum_range_reflect (fun i : ℕ => (2*(i : F)+1)⁻¹), mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : 2*((t-1-i : ℕ) : F)+1 = -(2*(((2*t : ℕ) : F)+i+1)) := by
      have hh : 2*(t-1-i)+1+2*(2*t+i+1)=p := by omega
      have h := congrArg (fun n : ℕ => (n : F)) hh
      simp only [F, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h
      rw [hp0] at h
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linear_combination h
    rw [he, inv_neg, mul_inv_rev]
    ring
  have hcancel := mul_inv_cancel₀ hz
  change H (3*t) + H (2*t) = H t
  linear_combination 2*hd + 2*hr + (H t - H (3*t) + H (2*t))*hcancel

private lemma domb_harmonic {p t : ℕ} [Fact p.Prime] (hp : p=6*t+1) (ht : 0<t) :
    (∑ k ∈ range p, (domb k : Sq p) * (4 : Sq p)⁻¹^k) =
      ((3*t).choose (2*t) : Sq p)^2 *
        (1+(p : Sq p)*(3 : Sq p)⁻¹*(5*harmonic (Sq p) (2*t)-2*harmonic (Sq p) t)) := by
  let h := 3*t
  let m := 2*t
  let P : Sq p := p
  let R := Sq p
  let F := ZMod p
  let H := harmonic R
  let C : R := h.choose m
  let D := range (h+1)
  have hp' : p=2*h+1 := by dsimp [h]; omega
  have hm : m ≤ h := by dsimp [h,m]; omega
  have hmp : 3*m+1=p := by dsimp [m]; omega
  have h₃ : IsUnit (3 : R) := cast_unit (n := 3) (by decide) (by omega)
  rw [domb_window hp' (by omega)]
  change (∑ j ∈ D, windowTerm p j) = C^2 * (1+P*(3 : R)⁻¹*(5*H m-2*H t))
  rw [← sum_erase_add _ _ (show m ∈ D from mem_range.mpr (by omega)),
    window_special hp' (by omega) hm hmp]
  have hs : (∑ j ∈ D.erase m, windowTerm p j) =
      P * ∑ j ∈ D.erase m, (h.choose j : R)^2 * ((3*j+1 : ℕ) : R)⁻¹ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj₁ := (mem_erase.mp hj).1
    have hj₂ := mem_range.mp (mem_erase.mp hj).2
    rw [window_nonspecial hp' (by omega) (by omega) (by omega)]
    ring
  rw [hs]
  have hs' : P * (∑ j ∈ D.erase m, (h.choose j : R)^2 * ((3*j+1 : ℕ) : R)⁻¹) =
      P * ((3 : R)⁻¹ * C^2 * (2*H m-H (h+m)-H (h-m))) := by
    apply mul_prime_congr
    have h₀ : (3 : F)*(m : F)+1=0 := by
      have h := congrArg (fun n : ℕ => (n : F)) hmp
      simp only [F, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h
      rw [ZMod.natCast_self] at h
      exact h
    have hh (j : ℕ) (hj : j ∈ D.erase m) :
        reduce p ((3*j+1 : ℕ) : R)⁻¹ = (3 : F)⁻¹ * ((j : F)-m)⁻¹ := by
      have hj₁ := (mem_erase.mp hj).1
      have hj₂ := mem_range.mp (mem_erase.mp hj).2
      have he : reduce p ((3*j+1 : ℕ) : R) = (3 : F)*((j : F)-m) := by
        rw [map_natCast]
        push_cast
        linear_combination h₀
      have hn : (j : F) - m ≠ 0 := by
        intro hz
        have hcast : (j : ZMod p) = (m : ZMod p) := sub_eq_zero.mp hz
        have hv := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : j<p),
          Nat.mod_eq_of_lt (by omega : m<p)] at hv
        exact hj₁ hv
      have hunit := sq_unit (by rw [he]; exact mul_ne_zero (znz (n := 3) (by decide) (by omega)) hn)
      rw [reduce_inv hunit, he, mul_inv_rev, mul_comm]
    simp only [map_sum, map_mul, map_pow, map_natCast, reduce_inv h₃, map_ofNat,
      map_sub, C, H]
    rw [reduce_harmonic (by omega : m<p), reduce_harmonic (by omega : h+m<p),
      reduce_harmonic (by omega : h-m<p)]
    rw [sum_congr rfl (fun j hj => by rw [hh j hj])]
    rw [show (∑ j ∈ D.erase m, (h.choose j : F)^2 * ((3 : F)⁻¹*((j : F)-m)⁻¹)) =
        (3 : F)⁻¹ * ∑ j ∈ D.erase m, (h.choose j : F)^2 * ((j : F)-m)⁻¹ by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,
      nonspecial_sum hp' hm]
    ring
  rw [hs']
  have hc : P*(H (2*m)+(3 : R)⁻¹*(2*H m-H (h+m)-H (h-m))) =
      P*((3 : R)⁻¹*(5*H m-2*H t)) := by
    apply mul_prime_congr
    simp only [H, map_add, map_sub, map_mul, map_ofNat, reduce_inv h₃]
    rw [
      reduce_harmonic (by omega : 2*m<p), reduce_harmonic (by omega : m<p),
      reduce_harmonic (by omega : h+m<p), reduce_harmonic (by omega : h-m<p),
      reduce_harmonic (by omega : t<p)]
    have hr₁ := harm_reflect (p := p) (k := m) (by omega) (by omega)
    have hr₂ := harm_reflect (p := p) (k := t) (by omega) (by omega)
    rw [show p-1-m=2*m by dsimp [m]; omega] at hr₁
    rw [show p-1-t=h+m by dsimp [h,m]; omega] at hr₂
    rw [hr₁, hr₂, show h-m=t by dsimp [h,m]; omega]
    linear_combination -harmonic F m * mul_inv_cancel₀ (znz (p := p) (n := 3) (by decide) (by omega))
  linear_combination C^2*hc

private def binomialJacobi (p t : ℕ) : Sq p :=
  ((p : Sq p)-1) *
    ((1-(3*t : ℕ)) * ((3*t).choose (2*t) : Sq p) +
      (3*t : ℕ) * (((9*t).choose (2*t) : Sq p)+((9*t).choose t : Sq p)))

private lemma jacobi_harmonic {p t : ℕ} [Fact p.Prime] (hp : p=6*t+1) (ht : 0<t) :
    binomialJacobi p t ^ 2 = ((3*t).choose (2*t) : Sq p)^2 *
      (1+(p : Sq p)*(3 : Sq p)⁻¹*(5*harmonic (Sq p) (2*t)-2*harmonic (Sq p) t)) := by
  let R := Sq p
  let F := ZMod p
  let P : R := p
  let h : ℕ := 3*t
  let m : ℕ := 2*t
  let H := harmonic R
  let C : R := h.choose m
  have h₃ : IsUnit (3 : R) := cast_unit (n := 3) (by decide) (by omega)
  have hp0 : P^2=0 := cast_prime_sq p
  have hp' : P=2*(h : R)+1 := by
    have he : p=2*h+1 := by dsimp [h]; omega
    change (p : Sq p) = 2*(h : Sq p)+1
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hC : (h.choose t : R)=C := by
    rw [show t=h-m by dsimp [h,m]; omega, Nat.choose_symm (by dsimp [h,m]; omega)]
  have he (k : ℕ) (hk : k ≤ h) :
      ((9*t).choose k : R)*(P+(h : R)) =
        ((h.choose k : ℕ) : R)*(P+(h : R)-(k : R))*(1+P*(H h-H (h-k))) := by
    have he₁ : 9*t+1=p+h := by dsimp [h]; omega
    have hc := congrArg (fun n : ℕ => (n : R)) (Nat.choose_mul_succ_eq (9*t) k)
    rw [he₁] at hc
    simp only [R, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (show k ≤ p+h by omega)] at hc
    rw [cast_choose_shift (p := p) hk (by dsimp [h]; omega)] at hc
    change _ = (h.choose k : R)*(1+P*(H h-H (h-k)))*(P+(h : R)-k) at hc
    rw [hc]
    ring
  let L : R := (h : R)*H h - (t : R)*H t - (m : R)*H m
  let J := binomialJacobi p t
  have h' : h=t+m := by dsimp [h,m]; omega
  have hL : (t : R)*(H h-H t)+(m : R)*(H h-H m)=L := by
    have hc : (h : R) = (t : R)+(m : R) := by rw [← Nat.cast_add, h']
    dsimp [L]
    linear_combination -(H h)*hc
  have hm := he m (by dsimp [h,m]; omega)
  have ht' := he t (by dsimp [h]; omega)
  rw [show h-m=t by dsimp [h,m]; omega] at hm
  rw [show h-t=m by dsimp [h,m]; omega, hC] at ht'
  have hu : IsUnit (P+(h : R)) := sq_unit (by
    simp only [P, map_add, map_natCast, ZMod.natCast_self, zero_add]
    exact znz (by dsimp [h]; omega) (by dsimp [h]; omega))
  have hdiff : (((9*t).choose m : R)+((9*t).choose t : R)-C)*(P+(h : R)) = P*C*(1+L) := by
    have hc : (h : R) = (t : R)+(m : R) := by rw [← Nat.cast_add, h']
    change _ = C*(P+(h : R)-(m : R))*(1+P*(H h-H t)) at hm
    change _ = C*(P+(h : R)-(t : R))*(1+P*(H h-H m)) at ht'
    linear_combination hm + ht' + C*hc + C*P*(2*H h-H t-H m)*hc +
      C*(2*H h-H t-H m)*hp0 + P*C*hL
  have hJ : J = -C*(1+P*L) := by
    apply hu.mul_left_inj.mp
    change J*(P+(h : R)) = -C*(1+P*L)*(P+(h : R))
    change (P-1)*((1-(h : R))*C+(h : R)*(((9*t).choose m : R)+((9*t).choose t : R)))*
        (P+(h : R)) = _
    linear_combination (P-1)*(h : R)*hdiff + C*(1+(h : R))*(1+L)*hp0
  have hL' : P*(2*L) = P*((3 : R)⁻¹*(5*H m-2*H t)) := by
    apply mul_prime_congr
    have hhalf := harm_half hp ht
    have ht6 : 6*(t : F)+1=0 := by
      have he := congrArg (fun n : ℕ => (n : F)) hp
      simp only [F, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at he
      rw [ZMod.natCast_self] at he
      exact he.symm
    have h3 := mul_inv_cancel₀ (znz (p := p) (n := 3) (by decide) (by omega))
    simp only [L, H, h, m, map_mul, map_sub, map_ofNat, map_natCast, reduce_inv h₃,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [reduce_harmonic (by omega : 3*t<p), reduce_harmonic (by omega : 2*t<p),
      reduce_harmonic (by omega : t<p)]
    linear_combination -hhalf +
      (harmonic F (3*t)-(3 : F)⁻¹*harmonic F t-2*(3 : F)⁻¹*harmonic F (2*t))*ht6 +
      ((2*(t : F)+1)*harmonic F t+(4*(t : F)-1)*harmonic F (2*t))*h3
  change J^2 = C^2*(1+P*(3 : R)⁻¹*(5*H m-2*H t))
  rw [hJ]
  linear_combination C^2*hL' + C^2*L^2*hp0

private lemma pow_perturb {R : Type*} [CommRing R] {e : R} (he : e^2=0)
    (x y : R) (n : ℕ) :
    (x+e*y)^n = x^n + (n : R)*x^(n-1)*e*y := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ (x+e*y), ih, show n+1-1=n by omega, show n+1+1-1=n+1 by omega,
        pow_succ x (n+1), pow_succ x n]
      push_cast
      linear_combination ((n : R)+1)*x^n*y^2*he

private lemma pow_lift_eq {p : ℕ} [Fact p.Prime] {a b : Sq p}
    (h : reduce p a = reduce p b) : a^p=b^p := by
  obtain ⟨c, hc⟩ := in_kernel (a := a-b) (by rw [map_sub,h,sub_self])
  rw [show a=b+(p : Sq p)*c by linear_combination hc, pow_perturb (cast_prime_sq p)]
  linear_combination b^(p-1)*c*cast_prime_sq p

private noncomputable def teich (p : ℕ) [Fact p.Prime] : ZMod p →*₀ Sq p where
  toFun x := (x.val : Sq p)^p
  map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
  map_one' := by
    have h := ZMod.val_natCast p 1
    rw [Nat.cast_one, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at h
    rw [h,Nat.cast_one,one_pow]
  map_mul' x y := by
    let := NeZero.of_pos (Fact.out : p.Prime).pos
    rw [← mul_pow]
    apply pow_lift_eq
    simp only [map_mul, map_natCast, ZMod.natCast_zmod_val]

private lemma reduce_teich {p : ℕ} [Fact p.Prime] (x : ZMod p) : reduce p (teich p x) = x := by
  let := NeZero.of_pos (Fact.out : p.Prime).pos
  change reduce p ((x.val : Sq p)^p) = _
  rw [map_pow, map_natCast, ZMod.natCast_zmod_val, ZMod.pow_card]

private lemma teich_reduce {p : ℕ} [Fact p.Prime] (x : Sq p) : teich p (reduce p x) = x^p := by
  let := NeZero.of_pos (Fact.out : p.Prime).pos
  apply pow_lift_eq
  rw [map_natCast, ZMod.natCast_zmod_val]

private lemma teich_fermat {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    (teich p x)^(p-1)=1 := by
  rw [← map_pow, ZMod.pow_card_sub_one_eq_one hx, map_one]

private lemma teich_sum {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0<n) :
    (∑ x : ZMod p, (teich p x)^n) = if p-1 ∣ n then ((p : Sq p)-1) else 0 := by
  classical
  by_cases hd : p-1 ∣ n
  · rw [if_pos hd, ← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
    simp only [map_zero, zero_pow hn.ne', add_zero]
    obtain ⟨k,hk⟩ := hd
    rw [sum_congr rfl (g := fun _ => (1 : Sq p)) (fun x hx => by
      rw [hk, pow_mul, teich_fermat (mem_erase.mp hx).1, one_pow])]
    simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ (0 : ZMod p)),
      card_univ, ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  · rw [if_neg hd]
    have hn' : ¬ ∀ a : (ZMod p)ˣ, a^n=1 := by
      rw [FiniteField.forall_pow_eq_one_iff, ZMod.card]
      exact hd
    push Not at hn'
    obtain ⟨a,ha⟩ := hn'
    let A : ZMod p := a
    have he := (Equiv.sum_comp (Equiv.mulLeft₀ A (Units.ne_zero a))
      (fun x => (teich p x)^n))
    change (∑ x : ZMod p, (teich p (A*x))^n) = _ at he
    simp only [map_mul, mul_pow, ← mul_sum] at he
    have hu : IsUnit ((teich p A)^n-1) := sq_unit (by
      simp only [map_sub,map_pow,map_one,reduce_teich]
      intro h
      exact ha (Units.ext (sub_eq_zero.mp h)))
    apply hu.mul_left_cancel
    rw [mul_zero, sub_mul, one_mul, he, sub_self]

private lemma teich_binomial {p t n : ℕ} [Fact p.Prime] (hp : p=6*t+1)
    (ht : 0<t) (hn : n≤9*t) :
    (∑ x : ZMod p, (teich p x)^(4*t)*(1-teich p x)^n) =
      ((p : Sq p)-1)*((n.choose (2*t) : Sq p) + (n.choose (8*t) : Sq p)) := by
  let R := Sq p
  let T := teich p
  let P : R := p
  have he (x : ZMod p) : (T x)^(4*t)*(1-T x)^n =
      ∑ j ∈ range (n+1), ((-1 : R)^j*(n.choose j : R))*(T x)^(4*t+j) := by
    rw [sub_eq_add_neg, add_comm 1 _, add_pow, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [one_pow, mul_one, ← neg_one_mul, mul_pow, pow_add]
    ring
  change (∑ x : ZMod p, (T x)^(4*t)*(1-T x)^n) = _
  simp_rw [he]
  rw [sum_comm]
  let f (j : ℕ) : R := ((-1 : R)^j*(n.choose j : R))*
    (if p-1 ∣ 4*t+j then P-1 else 0)
  have hs (j : ℕ) :
      (∑ x : ZMod p, ((-1 : R)^j*(n.choose j : R))*(T x)^(4*t+j)) = f j := by
    rw [← mul_sum]
    change ((-1 : R)^j*(n.choose j : R)) *
      (∑ x : ZMod p, (teich p x)^(4*t+j)) = _
    rw [teich_sum (by omega : 0<4*t+j)]
  rw [sum_congr rfl (fun j _ => hs j)]
  have heq : (∑ j ∈ range (n+1), f j) = ∑ j ∈ range (9*t+1), f j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hh : n<j := by simp only [mem_range] at hj; omega
    simp [f, Nat.choose_eq_zero_of_lt hh]
  change (∑ j ∈ range (n+1), f j) = _
  rw [heq]
  have h₂ : (2*t) ∈ range (9*t+1) := mem_range.mpr (by omega)
  have h₈ : (8*t) ∈ (range (9*t+1)).erase (2*t) :=
    mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  rw [← sum_erase_add _ _ h₂, ← sum_erase_add _ _ h₈]
  have hz : (∑ j ∈ ((range (9*t+1)).erase (2*t)).erase (8*t), f j)=0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨hj₈,hj⟩ := mem_erase.mp hj
    obtain ⟨hj₂,hj⟩ := mem_erase.mp hj
    have hj' := mem_range.mp hj
    have hd : ¬ p-1 ∣ 4*t+j := by
      rintro ⟨k,hk⟩
      have hp₁ : p-1=6*t := by omega
      have hk₁ : k≠0 := by rintro rfl; simp at hk; omega
      have hk₃ : k<3 := by
        by_contra hn
        have := Nat.mul_le_mul_left (p-1) (show 3≤k by omega)
        omega
      have hk' : k=1 ∨ k=2 := by omega
      rcases hk' with rfl | rfl <;> omega
    simp [f,hd]
  rw [hz, zero_add]
  have hd₂ : p-1 ∣ 4*t+2*t := ⟨1,by omega⟩
  have hd₈ : p-1 ∣ 4*t+8*t := ⟨2,by omega⟩
  simp only [f, hd₂, hd₈, if_pos, pow_mul, show (-1 : R)^2=1 by ring,
    show (-1 : R)^8=1 by ring, one_pow, one_mul]
  ring

private lemma teich_quadratic_poly {p t : ℕ} [Fact p.Prime] (hp : p=6*t+1)
    (ht : 0<t) (z : Sq p) :
    (teich p (reduce p z))^(3*t) =
      (1-((3*t : ℕ) : Sq p))*z^(3*t) + ((3*t : ℕ) : Sq p)*z^(9*t) := by
  rw [teich_reduce, ← pow_mul]
  by_cases hz : reduce p z=0
  · have hs := kernel_sq hz
    have vanish {n : ℕ} (hn : 2≤n) : z^n=0 := by
      rw [show n=2+(n-2) by omega, pow_add,hs,zero_mul]
    rw [vanish (by have := (Fact.out : p.Prime).two_le; nlinarith), vanish (by omega), vanish (by omega)]
    ring
  · have hz' : reduce p (z^(p-1)-1)=0 := by
      rw [map_sub,map_pow,map_one, ZMod.pow_card_sub_one_eq_one hz, sub_self]
    obtain ⟨c,hc⟩ := in_kernel hz'
    have h₁ : z^(p-1)=1+(p : Sq p)*c := by linear_combination hc
    have hn : p*(3*t)=3*t+(p-1)*(3*t) := by
      have := (Fact.out : p.Prime).pos
      calc
        _ = (1+(p-1))*(3*t) := by rw [show 1+(p-1)=p by omega]
        _ = _ := by rw [Nat.add_mul, one_mul]
    have hn' : 9*t=3*t+(p-1) := by omega
    rw [hn,hn',pow_add z (3*t) ((p-1)*(3*t)), pow_mul z (p-1) (3*t),
      pow_add z (3*t) (p-1), h₁, pow_perturb (cast_prime_sq p)]
    simp only [one_pow,mul_one]
    ring

private lemma summed_teich_jacobi {p t : ℕ} [Fact p.Prime] (hp : p=6*t+1) (ht : 0<t) :
    (∑ x : ZMod p, (teich p x)^(4*t)*(teich p (1-x))^(3*t)) = binomialJacobi p t := by
  have he (x : ZMod p) : reduce p (1-teich p x)=1-x := by
    rw [map_sub,map_one,reduce_teich]
  have hexp (x : ZMod p) : (teich p x)^(4*t)*(teich p (1-x))^(3*t) =
      (1-((3*t : ℕ) : Sq p))*((teich p x)^(4*t)*(1-teich p x)^(3*t)) +
        ((3*t : ℕ) : Sq p)*((teich p x)^(4*t)*(1-teich p x)^(9*t)) := by
    conv_lhs => rw [← he x, teich_quadratic_poly hp ht]
    ring
  simp_rw [hexp]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, teich_binomial hp ht (by omega),
    teich_binomial hp ht (by omega), Nat.choose_eq_zero_of_lt (by omega : 3*t<8*t), Nat.cast_zero, add_zero,
    show (9*t).choose (8*t)=(9*t).choose t by
      rw [← Nat.choose_symm (by omega : 8*t≤9*t), show 9*t-8*t=t by omega]]
  unfold binomialJacobi
  ring

end Congruences

section Jacobi

open QuadraticAlgebra

-- Eisenstein norm and evaluation formulas and divisibility at a root from proof mo-425925.
private abbrev E (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) (-1)

private def changeRing {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    E R →+* E S where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp] private lemma changeRing_re {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : E R) : (changeRing f z).re = f z.re := rfl

@[simp] private lemma changeRing_im {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : E R) : (changeRing f z).im = f z.im := rfl

private abbrev red (p : ℕ) : E ℤ →+* E (ZMod p) := changeRing (Int.castRingHom _)

private lemma norm_formula {R : Type*} [CommRing R] (z : E R) :
    norm z = z.re ^ 2 - z.re * z.im + z.im ^ 2 := by
  rw [norm_def]
  ring

private lemma self_mul_star {R : Type*} [CommRing R] (z : E R) :
    z * star z = QuadraticAlgebra.C (norm z) :=
  (algebraMap_norm_eq_mul_star z).symm

private lemma omega_sq {R : Type*} [CommRing R] :
    (QuadraticAlgebra.omega : E R) ^ 2 = ⟨-1, -1⟩ := by
  rw [pow_two, omega_mul_omega_eq_mk]

private lemma omega_cube {R : Type*} [CommRing R] :
    (QuadraticAlgebra.omega : E R) ^ 3 = 1 := by
  rw [pow_succ, omega_sq]
  ext <;> simp

private def evaluate {R : Type*} [CommRing R] (r : R) (hr : r ^ 2 + r + 1 = 0) : E ℤ →+* R where
  toFun z := (z.re : R) + z.im * r
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [re_mul, im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
    linear_combination -((x.im : R) * y.im) * hr

@[simp] private lemma evaluate_apply {R : Type*} [CommRing R] (r : R) (hr : r ^ 2 + r + 1 = 0)
    (z : E ℤ) : evaluate r hr z = (z.re : R) + z.im * r := rfl

private lemma conjugate_root {R : Type*} [CommRing R] {r : R} (hr : r ^ 2 + r + 1 = 0) :
    (-1 - r) ^ 2 + (-1 - r) + 1 = 0 := by
  linear_combination hr

private lemma evaluate_star {R : Type*} [CommRing R] {r : R} (hr : r ^ 2 + r + 1 = 0)
    (z : E ℤ) : evaluate r hr (star z) = evaluate (-1 - r) (conjugate_root hr) z := by
  simp
  ring

private lemma eval_norm {R : Type*} [CommRing R] {r : R} (hr : r^2+r+1=0) (z : E ℤ) :
    evaluate r hr z * evaluate r hr (star z) = ((QuadraticAlgebra.norm z : ℤ) : R) := by
  rw [← map_mul, self_mul_star]
  simp

private lemma eval_reduce {p : ℕ} [Fact p.Prime] {r : Sq p} (hr : r^2+r+1=0) (z : E ℤ) :
    reduce p (evaluate r hr z) =
      evaluate (reduce p r) (by simpa only [map_add,map_pow,map_one,map_zero] using congrArg (reduce p) hr) z := by
  simp

private lemma eisenstein_quotient {p : ℕ} [Fact p.Prime] (hp3 : 3<p)
    {r : ZMod p} (hr : r^2+r+1=0) {α β : E ℤ}
    (hβ : norm β = (p : ℤ)) (ha : evaluate r hr α=0) (hb : evaluate r hr β=0) :
    ∃ γ : E ℤ, α=β*γ := by
  let u := α * star β
  have h₁ : evaluate r hr u = 0 := by
    change evaluate r hr (α * star β) = 0
    rw [map_mul,ha,zero_mul]
  have h₂ : evaluate (-1-r) (conjugate_root hr) u = 0 := by
    have hh := evaluate_star (conjugate_root hr) β
    simp only [show (-1 : ZMod p)-(-1-r)=r by ring, hb] at hh
    simp only [u, map_mul,hh,mul_zero]
  have hn : (2 : ZMod p)*r+1 ≠ 0 := by
    intro he
    have hz : (3 : ZMod p)=0 := by linear_combination 4*hr-(2*r+1)*he
    exact znz (n := 3) (by decide) hp3 hz
  simp only [evaluate_apply] at h₁ h₂
  have hb₀ : (u.im : ZMod p)=0 := by
    have hz : (u.im : ZMod p)*(2*r+1)=0 := by linear_combination h₁-h₂
    exact (mul_eq_zero.mp hz).resolve_right hn
  have ha₀ : (u.re : ZMod p)=0 := by simpa [hb₀] using h₁
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u.re p).mp ha₀
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u.im p).mp hb₀
  let γ : E ℤ := ⟨a,b⟩
  have hγ : QuadraticAlgebra.C (p : ℤ)*γ = u := by
    rw [C_mul_eq_smul]
    ext <;> simp [γ,ha,hb]
  have H : QuadraticAlgebra.C (p : ℤ)*α = QuadraticAlgebra.C (p : ℤ)*(β*γ) := by
    calc
      _ = (β*star β)*α := by rw [self_mul_star,hβ]
      _ = β*u := by dsimp [u]; ring
      _ = _ := by rw [← hγ]; ring
  rw [C_mul_eq_smul, C_mul_eq_smul] at H
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hre := congrArg QuadraticAlgebra.re H
  have him := congrArg QuadraticAlgebra.im H
  simp only [re_smul,im_smul,smul_eq_mul] at hre him
  exact ⟨γ, QuadraticAlgebra.ext (mul_left_cancel₀ hp hre) (mul_left_cancel₀ hp him)⟩

private def traceE (z : E ℤ) : ℤ := 2*z.re-z.im

private lemma trace_star (z : E ℤ) : traceE (star z)=traceE z := by
  simp [traceE]
  ring

private lemma trace_eq_of_aligned_norm {p : ℕ} [Fact p.Prime] (hp3 : 3<p) (hpodd : Odd p)
    {r : ZMod p} (hr : r^2+r+1=0) {α β : E ℤ}
    (hα : norm α=(p : ℤ)) (hβ : norm β=(p : ℤ)) (ha : evaluate r hr α=0) (hb : evaluate r hr β=0)
    (ea : 2 ∣ α.im) (eb : 2 ∣ β.im) : traceE α ^ 2 = traceE β ^ 2 := by
  obtain ⟨γ,hγ⟩ := eisenstein_quotient hp3 hr hβ ha hb
  have hn : norm γ = 1 := by
    have hh := hα
    rw [hγ, map_mul, hβ] at hh
    exact mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero) (hh.trans (mul_one _).symm)
  have he : QuadraticAlgebra.C (p : ℤ)*γ = α * star β := by
    rw [hγ]
    calc
      _ = (β*star β)*γ := by rw [self_mul_star,hβ]
      _ = _ := by ring
  have hea : 2 ∣ (α * star β).im := by
    obtain ⟨a,ha⟩ := ea
    obtain ⟨b,hb⟩ := eb
    refine ⟨-α.re*b+a*β.re, ?_⟩
    simp only [im_mul, im_star, re_star, ha, hb]
    ring
  rw [← he, C_mul_eq_smul, im_smul, smul_eq_mul] at hea
  have hEven : 2 ∣ γ.im := by
    rcases hpodd with ⟨k,hk⟩
    rw [hk] at hea
    push_cast at hea
    obtain ⟨d,hd⟩ := hea
    exact ⟨d - (k : ℤ)*γ.im, by linear_combination hd⟩
  have hi : γ.im=0 := by
    rw [norm_formula] at hn
    obtain ⟨k,hk⟩ := hEven
    by_contra hnz
    have hh : γ.im ≤ -2 ∨ 2 ≤ γ.im := by omega
    rcases hh with hh | hh
    · nlinarith [sq_nonneg (2*γ.re-γ.im), mul_nonneg (by omega : 0 ≤ -γ.im) (by omega : 0 ≤ -γ.im-2)]
    · nlinarith [sq_nonneg (2*γ.re-γ.im), mul_nonneg (by omega : 0 ≤ γ.im) (by omega : 0 ≤ γ.im-2)]
  have hre : γ.re^2=1 := by simpa [norm_formula,hi] using hn
  have hunit : γ=1 ∨ γ=-1 := by
    rcases sq_eq_one_iff.mp hre with h | h
    · exact Or.inl (QuadraticAlgebra.ext (by simpa using h) (by simpa using hi))
    · exact Or.inr (QuadraticAlgebra.ext (by simpa using h) (by simpa using hi))
  rcases hunit with rfl | rfl
  · simpa using congrArg (fun z : E ℤ => traceE z ^ 2) hγ
  · rw [hγ, mul_neg, mul_one]
    simp [traceE]
    ring

private lemma trace_eq_of_representation {p : ℕ} [Fact p.Prime] (hp3 : 3<p) (hpodd : Odd p)
    {r : ZMod p} (hr : r^2+r+1=0) {α : E ℤ} (hα : norm α=(p : ℤ))
    (ha : evaluate r hr α=0) (ea : 2 ∣ α.im)
    (x y : ℤ) (hxy : (p : ℤ)=x^2+3*y^2) : traceE α ^ 2 = 4*x^2 := by
  let β : E ℤ := ⟨x+y,2*y⟩
  have hβ : norm β=(p : ℤ) := by
    rw [norm_formula,hxy]
    change (x+y)^2-(x+y)*(2*y)+(2*y)^2 = _
    ring
  have ht : traceE β^2=4*x^2 := by dsimp [traceE,β]; ring
  have eb : 2 ∣ β.im := ⟨y,rfl⟩
  have he := eval_norm hr β
  rw [hβ,Int.cast_natCast,ZMod.natCast_self] at he
  rcases mul_eq_zero.mp he with hz | hz
  · exact (trace_eq_of_aligned_norm hp3 hpodd hr hα hβ ha hz ea eb).trans ht
  · have hs : norm (star β)=(p : ℤ) := by simpa using hβ
    have es : 2 ∣ (star β).im := by simpa using dvd_neg.mpr eb
    rw [← trace_star β] at ht
    exact (trace_eq_of_aligned_norm hp3 hpodd hr hα hs ha hz ea es).trans ht

private noncomputable def teichChar (p n : ℕ) [Fact p.Prime] (hn : 0<n) :
    MulChar (ZMod p) (Sq p) where
  toFun x := (teich p x)^n
  map_one' := by simp
  map_mul' x y := by simp [mul_pow]
  map_nonunit' x hx := by
    have hx0 : x=0 := by
      by_contra hne
      exact hx (isUnit_iff_ne_zero.mpr hne)
    simp [hx0, zero_pow hn.ne']

/- In characteristic two the quadratic character is trivial, so the reduced
Jacobi sum is the scalar `-1` and its imaginary coordinate is even. -/
private lemma jacobi_norm_parity {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ a, a ∈ Subgroup.zpowers g)
    {χ ψ : MulChar (ZMod p) (E ℤ)}
    (hχ : χ (g : ZMod p)=QuadraticAlgebra.omega)
    (hψ : ψ (g : ZMod p)=-1) :
    norm (jacobiSum χ ψ) = (p : ℤ) ∧ 2 ∣ (jacobiSum χ ψ).im := by
  classical
  let : Fact (∀ r : ℚ, r^2 ≠ (-1 : ℚ)+(-1 : ℚ)*r) :=
    ⟨fun r hr => by nlinarith [sq_nonneg (r+1/2)]⟩
  let f : E ℤ →+* E ℚ := changeRing (Int.castRingHom _)
  have hf : Function.Injective f := by
    intro a b hab
    apply QuadraticAlgebra.ext
    · exact Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.re hab)
    · exact Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.im hab)
  have hneχ : χ ≠ 1 := by
    intro he
    have hh := congrArg QuadraticAlgebra.im hχ
    rw [he,MulChar.one_apply_coe] at hh
    norm_num at hh
  have hneψ : ψ ≠ 1 := by
    intro he
    have hh := congrArg QuadraticAlgebra.re hψ
    rw [he,MulChar.one_apply_coe] at hh
    norm_num at hh
  have hneχψ : χ*ψ ≠ 1 := by
    intro he
    have hh : (χ*ψ) (g : ZMod p)=(1 : E ℤ) := by rw [he,MulChar.one_apply_coe]
    rw [MulChar.mul_apply,hχ,hψ] at hh
    have hi := congrArg QuadraticAlgebra.im hh
    norm_num at hi
  have hstarχ : star χ=χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply (MulChar.eq_iff hg _ _).2
    rw [MulChar.mul_apply,MulChar.star_apply,hχ,MulChar.one_apply_coe]
    ext <;> norm_num
  have hstarψ : star ψ=ψ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply (MulChar.eq_iff hg _ _).2
    rw [MulChar.mul_apply,MulChar.star_apply,hψ,MulChar.one_apply_coe]
    simp
  have hchar : ringChar (E ℚ) ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  have H := jacobiSum_mul_jacobiSum_inv hchar
    ((MulChar.ringHomComp_ne_one_iff hf).2 hneχ)
    ((MulChar.ringHomComp_ne_one_iff hf).2 hneψ)
    (show χ.ringHomComp f * ψ.ringHomComp f ≠ 1 by
      rw [← MulChar.ringHomComp_mul]
      exact (MulChar.ringHomComp_ne_one_iff hf).2 hneχψ)
  have hJ : star (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
    change (starRingEnd (E ℤ)) (jacobiSum χ ψ) = _
    rw [← jacobiSum_ringHomComp χ ψ (starRingEnd (E ℤ))]
    change jacobiSum (star χ) (star ψ) = _
    rw [hstarχ,hstarψ]
  have hn : jacobiSum χ ψ * star (jacobiSum χ ψ) = (p : E ℤ) := by
    apply hf
    rw [hJ,map_mul, ← jacobiSum_ringHomComp χ ψ f, ← jacobiSum_ringHomComp χ⁻¹ ψ⁻¹ f,
      ← MulChar.ringHomComp_inv, ← MulChar.ringHomComp_inv, map_natCast]
    simpa only [ZMod.card] using H
  rw [self_mul_star] at hn
  refine ⟨congrArg QuadraticAlgebra.re hn, ?_⟩
  let : Fact (∀ r : ZMod 2, r^2 ≠ (-1 : ZMod 2)+(-1 : ZMod 2)*r) :=
    ⟨by decide⟩
  have hpψ : ψ.ringHomComp (red 2) = 1 := by
    apply (MulChar.eq_iff hg _ _).2
    rw [MulChar.one_apply_coe, MulChar.ringHomComp_apply, hψ]
    decide
  have hpχ : χ.ringHomComp (red 2) ≠ 1 := by
    intro he
    have hv := (MulChar.eq_iff hg _ _).mp he
    rw [MulChar.one_apply_coe, MulChar.ringHomComp_apply, hχ] at hv
    have hh := congrArg QuadraticAlgebra.im hv
    exact (by decide : (1 : ZMod 2) ≠ 0) hh
  have he : red 2 (jacobiSum χ ψ) = -1 := by
    rw [← jacobiSum_ringHomComp, hpψ, jacobiSum_comm, jacobiSum_one_nontrivial hpχ]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
  simpa only [changeRing_im, Int.coe_castRingHom, im_neg, im_one, neg_zero] using
    congrArg QuadraticAlgebra.im he

private lemma jacobi_matches {p t : ℕ} [Fact p.Prime] (hp : p=6*t+1) (ht : 0<t) :
    ∃ (r : Sq p) (hr : r^2+r+1=0) (J : E ℤ),
      norm J=(p : ℤ) ∧ 2 ∣ J.im ∧ evaluate r hr J = binomialJacobi p t := by
  classical
  let F := ZMod p
  let R := Sq p
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let a : F := g
  let T := teich p
  have ord : orderOf g=6*t := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card]
    omega
  have hc : Fintype.card (ZMod p)ˣ=6*t := by rw [Fintype.card_units,ZMod.card]; omega
  have hgpow {n : ℕ} (hn : 0<n) (hn' : n<6*t) : (a : F)^n ≠ 1 := by
    intro he
    have hh : g^n=1 := Units.ext he
    have hd := orderOf_dvd_of_pow_eq_one hh
    rw [ord] at hd
    exact Nat.not_dvd_of_pos_of_lt hn hn' hd
  have hT : (T a)^(6*t)=1 := by
    rw [show 6*t=p-1 by omega]
    exact teich_fermat (Units.ne_zero g)
  let r : R := (T a)^(4*t)
  have hr₃ : r^3=1 := by
    change ((T a)^(4*t))^3 = _
    rw [← pow_mul, show 4*t*3=(6*t)*2 by omega, pow_mul,hT,one_pow]
  have hr₁ : IsUnit (r-1) := sq_unit (by
    simp only [r, T, map_sub, map_pow, reduce_teich, map_one, sub_ne_zero]
    exact hgpow (by omega) (by omega))
  have hr : r^2+r+1=0 := by
    apply hr₁.mul_left_cancel
    rw [mul_zero]
    linear_combination hr₃
  have hs : (T a)^(3*t)=-1 := by
    let s := (T a)^(3*t)
    have hs₂ : s^2=1 := by
      change ((T a)^(3*t))^2 = _
      rw [← pow_mul, show 3*t*2=6*t by omega, hT]
    have hs₁ : IsUnit (s-1) := sq_unit (by
      simp only [s, T, map_sub, map_pow, reduce_teich, map_one, sub_ne_zero]
      exact hgpow (by omega) (by omega))
    have hh : s+1=0 := by
      apply hs₁.mul_left_cancel
      rw [mul_zero]
      linear_combination hs₂
    exact eq_neg_of_add_eq_zero_left hh
  let omegaUnit : (E ℤ)ˣ := Units.ofPowEqOne QuadraticAlgebra.omega 3 omega_cube (by decide)
  have hω : omegaUnit ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) (E ℤ) := by
    rw [mem_rootsOfUnity, hc, show 6*t=3*(2*t) by omega, pow_mul,
      Units.pow_ofPowEqOne omega_cube (by decide : 3≠0),one_pow]
  let η : (E ℤ)ˣ := -1
  have hη : η ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) (E ℤ) := by
    rw [mem_rootsOfUnity, hc, show 6*t=2*(3*t) by omega, pow_mul]
    simp [η]
  let χ := MulChar.ofRootOfUnity hω hg
  let ψ := MulChar.ofRootOfUnity hη hg
  have hχ : χ (g : ZMod p)=QuadraticAlgebra.omega := MulChar.ofRootOfUnity_spec _ _
  have hψ : ψ (g : ZMod p)=-1 := MulChar.ofRootOfUnity_spec _ _
  let f := evaluate r hr
  have eχ : χ.ringHomComp f = teichChar p (4*t) (by omega) := by
    apply (MulChar.eq_iff hg _ _).2
    rw [MulChar.ringHomComp_apply,hχ]
    change f QuadraticAlgebra.omega = r
    simp [f]
  have eψ : ψ.ringHomComp f = teichChar p (3*t) (by omega) := by
    apply (MulChar.eq_iff hg _ _).2
    rw [MulChar.ringHomComp_apply,hψ,map_neg,map_one]
    exact hs.symm
  obtain ⟨hn,he⟩ := jacobi_norm_parity hg hχ hψ
  refine ⟨r, hr, jacobiSum χ ψ, hn, he, ?_⟩
  change f (jacobiSum χ ψ) = _
  rw [← jacobiSum_ringHomComp, eχ,eψ]
  exact summed_teich_jacobi hp ht

private theorem jacobi_scalar {p t : ℕ} [Fact p.Prime] (hp : p=6*t+1) (ht : 0<t)
    (x y : ℤ) (hxy : (p : ℤ)=x^2+3*y^2) :
    binomialJacobi p t ^ 2 = ((4*x^2-2*p : ℤ) : Sq p) := by
  obtain ⟨r,hr,J,hJ,eJ,he⟩ := jacobi_matches hp ht
  let z := evaluate r hr J
  let zb := evaluate r hr (star J)
  have hn : z*zb=(p : Sq p) := by
    change evaluate r hr J * evaluate r hr (star J) = _
    rw [eval_norm hr, hJ, Int.cast_natCast]
  have hnz : reduce p z ≠ 0 := by
    intro hz
    have heq := congrArg (reduce p) (jacobi_harmonic hp ht)
    rw [← he] at heq
    change reduce p (z^2) = _ at heq
    simp only [map_pow, hz, zero_pow (by decide : 2≠0), map_mul, map_add, map_natCast,
      ZMod.natCast_self, zero_mul, add_zero, map_one, mul_one] at heq
    have hchoose : ((3*t).choose (2*t) : ZMod p) = 0 := by simpa using heq.symm
    have hfac : ((3*t).factorial : ZMod p) = 0 := by
      have hh := congrArg (fun n : ℕ => (n : ZMod p))
        (Nat.choose_mul_factorial_mul_factorial (n := 3*t) (k := 2*t) (by omega))
      simp only [Nat.cast_mul, hchoose, zero_mul] at hh
      exact hh.symm
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 hfac
    exact (not_le_of_gt (show 3*t<p by omega)) (((Fact.out : p.Prime).dvd_factorial).1 hd)
  have hz0 : reduce p zb=0 := by
    have hh := congrArg (reduce p) hn
    simp only [map_mul,map_natCast,ZMod.natCast_self] at hh
    exact (mul_eq_zero.mp hh).resolve_left hnz
  have hzb : zb^2=0 := kernel_sq hz0
  have hs : z+zb=(traceE J : Sq p) := by
    change evaluate r hr J + evaluate r hr (star J) = _
    simp only [evaluate_apply,re_star,im_star,traceE,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_neg]
    ring
  have hts : traceE J^2=4*x^2 := by
    have hz := eval_reduce hr (star J)
    change reduce p zb = _ at hz
    rw [hz0] at hz
    have hh := trace_eq_of_representation (p := p) (r := reduce p r)
      (by omega) ((Fact.out : p.Prime).odd_of_ne_two (by omega))
      (by simpa only [map_add,map_pow,map_one,map_zero] using congrArg (reduce p) hr)
      (show norm (star J) = (p : ℤ) by simpa using hJ) hz.symm
      (show 2 ∣ (star J).im by simpa using dvd_neg.mpr eJ) x y hxy
    simpa only [trace_star] using hh
  have htt := congrArg (fun n : ℤ => (n : Sq p)) hts
  simp only [Int.cast_pow,Int.cast_mul,Int.cast_ofNat] at htt
  rw [← he]
  change z^2 = _
  push_cast
  linear_combination htt + (z+zb+(traceE J : Sq p))*hs - 2*hn - hzb

end Jacobi

end DombScalar

theorem OMA.solution : OMA.R_oeis_a228289_R1.H2 := by
  intro p hp hsplit x y hxy
  let : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨t,ht,ht'⟩ : ∃ t : ℕ, p=6*t+1 ∧ 0<t := by
    rcases hodd with ⟨k,hk⟩
    have := hp.two_le
    exact ⟨p/6,by omega,by omega⟩
  rw [DombScalar.domb_harmonic ht ht', ← DombScalar.jacobi_harmonic ht ht']
  exact DombScalar.jacobi_scalar ht ht' x y hxy
