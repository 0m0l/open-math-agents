import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1

-- Step Grimm.grimm_conjecture_weak.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture_weak.R1.H1.R1.H2.R1
-- Credit: @para1lel

/-! Suppose the interval contains M = lcm(1,…,k−1). Reserve the prime 2 for M.
For every other term M ± d write M = dR and choose an odd prime p dividing
R ± 1. Since p cannot divide R, d contains the largest power of p below k.
Thus M ± d is divisible by a power of p at least k, which makes p unique to
that term. Smooth terms inject into the primes at most k.

If R ± 1 were a power of two, R would be odd and d would have to be the
largest power of two below k. Then R contains every odd modulus below k.
The orders of two for a few such moduli already force the exponent to be
too large, using only k < 2^38 and the elementary bound M ≤ k^(k−1).
This proves the step of @Ho2ru's reduction without the compositeness or
logarithmic growth assumptions. -/

namespace GrimmNeighbors
open Finset

private abbrev base (k : ℕ) := (Ico 1 k).lcm id

private theorem divides_base {a k : ℕ} (ha : 1 ≤ a) (hk : a < k) : a ∣ base k :=
  dvd_lcm (f := id) (mem_Ico.mpr ⟨ha,hk⟩)

private theorem exponent_bound {d R e k c : ℕ} (hk : k ≤ 2^c) (hd : 0 < d)
    (hM : base k = d * R) (he : 2^e ≤ R + 1) : e ≤ c * (k-1) + 1 := by
  have hprod : (Ico 1 k).prod id ≠ 0 := prod_ne_zero_iff.mpr fun a ha =>
    Nat.ne_of_gt (mem_Ico.mp ha).1
  have hR : R ≤ 2^(c * (k-1)) := calc
    R ≤ d * R := Nat.le_mul_of_pos_left _ hd
    _ = base k := hM.symm
    _ ≤ (Ico 1 k).prod id := Nat.le_of_dvd (Nat.pos_of_ne_zero hprod) (lcm_dvd_prod _ _)
    _ ≤ (2^c) ^ (Ico 1 k).card := prod_le_pow_card _ _ _ fun a ha =>
      (mem_Ico.mp ha).2.le.trans hk
    _ = 2^(c * (k-1)) := by rw [Nat.card_Ico, pow_mul]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_succ]
  have : 0 < 2^(c * (k-1)) := by positivity
  omega

-- A short table of powers proves that t divides every return time modulo m.
private theorem period (m t a : ℕ) (h : 2^a ≡ 1 [MOD m]) (ht : 0 < t)
    (hperiod : 2^t ≡ 1 [MOD m])
    (hsmall : ∀ r : Fin t, 2^r.val ≡ 1 [MOD m] → r.val = 0) : t ∣ a := by
  have hmul : 2^(a%t) * 2^(t*(a/t)) ≡ 1 [MOD m] := by
    rw [← pow_add, Nat.mod_add_div]; exact h
  rw [pow_mul] at hmul
  have hred := (((hperiod.pow (a/t)).mul_left (2^(a%t))).symm.trans hmul)
  rw [one_pow, mul_one] at hred
  exact Nat.dvd_iff_mod_eq_zero.mpr (hsmall ⟨a%t, Nat.mod_lt a ht⟩ hred)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem incompatible_orders {k e : ℕ} (hk : 21 ≤ k) (hk' : k < 2^38)
    (he : 0 < e) (hsize : ∀ c : ℕ, k ≤ 2^c → e ≤ c * (k-1) + 1)
    (h : ∀ m : ℕ, 0 < m → m < k → Odd m → 2^(2*e) ≡ 1 [MOD m]) : False := by
  have h11 := period 11 10 _ (h 11 (by decide) (lt_of_lt_of_le (by decide) hk) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have h17 := period 17 8 _ (h 17 (by decide) (lt_of_lt_of_le (by decide) hk) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have h19 := period 19 18 _ (h 19 (by decide) (lt_of_lt_of_le (by decide) hk) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have ha : 360 ∣ 2*e := Nat.lcm_dvd (Nat.lcm_dvd h11 h17) h19
  have hpos := Nat.mul_pos (by decide : 0 < 2) he
  rcases lt_or_ge k 30 with h30 | h30
  · have h5 := hsize 5 (h30.le.trans (by decide))
    have hlo := Nat.le_of_dvd hpos ha
    clear h11 h17 h19 ha
    omega
  have h23 := period 23 11 _ (h 23 (by decide) (lt_of_lt_of_le (by decide) h30) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have h29 := period 29 28 _ (h 29 (by decide) (lt_of_lt_of_le (by decide) h30) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have hb : 27720 ∣ 2*e := Nat.lcm_dvd (Nat.lcm_dvd ha h23) h29
  have h38 := hsize 38 hk'.le
  clear h11 h17 h19 ha h23 h29
  rcases lt_or_ge k 108 with h108 | h108
  · have hlo := Nat.le_of_dvd hpos hb
    clear hb
    omega
  have h47 := period 47 23 _ (h 47 (by decide) (lt_of_lt_of_le (by decide) h108) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have h53 := period 53 52 _ (h 53 (by decide) (lt_of_lt_of_le (by decide) h108) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have h59 := period 59 58 _ (h 59 (by decide) (lt_of_lt_of_le (by decide) h108) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have h83 := period 83 82 _ (h 83 (by decide) (lt_of_lt_of_le (by decide) h108) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have h97 := period 97 48 _ (h 97 (by decide) (lt_of_lt_of_le (by decide) h108) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have h101 := period 101 100 _ (h 101 (by decide) (lt_of_lt_of_le (by decide) h108) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have h103 := period 103 51 _ (h 103 (by decide) (lt_of_lt_of_le (by decide) h108) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have h107 := period 107 106 _ (h 107 (by decide) (lt_of_lt_of_le (by decide) h108) (by decide))
    (by decide) (by decide) (by decide +kernel)
  have hc : 240360120 ∣ 2*e := Nat.lcm_dvd (Nat.lcm_dvd hb h47) (Nat.lcm_dvd h53 h59)
  have hd : 98547649200 ∣ 2*e := Nat.lcm_dvd (Nat.lcm_dvd hc h83) (Nat.lcm_dvd h97 h101)
  have hf : 88791431929200 ∣ 2*e := Nat.lcm_dvd hd (Nat.lcm_dvd h103 h107)
  have hlo := Nat.le_of_dvd hpos hf
  clear hb h47 h53 h59 h83 h97 h101 h103 h107 hc hd hf
  omega

private theorem odd_factor {k d R b : ℕ} (hk : 21 ≤ k) (hk' : k < 2^38)
    (hd : 0 < d) (hd' : d < k) (hM : base k = d * R)
    (hb : 1 < b) (hnear : R + 1 = b ∨ b + 1 = R) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ b := by
  by_contra h
  have hu : ∀ {p : ℕ}, p.Prime → p ∣ b → p = 2 := by
    intro p hp hpb
    exact by_contra fun hn => h ⟨p,hp,hn,hpb⟩
  obtain ⟨e, hpow⟩ : ∃ e, b = 2^e := ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) hu⟩
  have he : 0 < e := by by_contra! hz; interval_cases e; simp at hpow; omega
  have h2 : 2 ∣ b := hpow.symm ▸ dvd_pow_self 2 he.ne'
  have hR : Odd R := Nat.odd_iff.mpr (by omega)
  let t := Nat.log 2 (k-1)
  have hmax : 2^t < k := (Nat.pow_log_le_self 2 (by omega : k-1 ≠ 0)).trans_lt (by omega)
  have hbig := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k-1)
  change k-1 < 2^(t+1) at hbig
  rw [pow_succ] at hbig
  have hdvd : 2^t ∣ d := by
    apply ((Nat.coprime_two_left.mpr hR).pow_left t).dvd_of_dvd_mul_right
    rw [← hM]
    exact divides_base (Nat.pow_pos (by decide : 0 < 2)) hmax
  have heqd : d = 2^t := Nat.eq_of_dvd_of_lt_two_mul hd.ne' hdvd (by omega)
  have hs : 2^(2*e) ≡ 1 [MOD R] := by
    rw [mul_comm 2 e, pow_mul, ← hpow]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0 < b))).mpr
    rcases hnear with rfl | rfl
    · refine ⟨R + 2, ?_⟩
      rw [Nat.sub_eq_of_eq_add (by ring : (R+1)^2 = R*(R+2)+1)]
    · refine ⟨b - 1, ?_⟩
      rw [Nat.mul_sub, mul_one, Nat.sub_eq_iff_eq_add (Nat.pow_pos (by omega : 0 < b))]
      rw [show (b+1)*b = b^2+b by ring]
      have : b^2 ≥ b := by nlinarith
      omega
  refine incompatible_orders hk hk' he (fun c hkc => exponent_bound hkc hd hM (by omega)) ?_
  intro m hm hmk hodd
  apply hs.of_dvd
  apply ((Nat.coprime_two_right.mpr hodd).pow_right t).dvd_of_dvd_mul_left
  rw [← heqd, ← hM]
  exact divides_base hm hmk

private def high (k p : ℕ) := p ^ (Nat.log p (k-1) + 1)

private theorem neighbor {k x : ℕ} (hk : 21 ≤ k) (hk' : k < 2^38)
    (hx : k < x) (hs : x ∈ Nat.smoothNumbers (k+1))
    (d : ℕ) (hd : 0 < d) (hd' : d < k) (h : base k + d = x ∨ x + d = base k) :
    ∃ p ∈ Nat.primesLE k, p ≠ 2 ∧ high k p ∣ x := by
  obtain ⟨R,hM⟩ := divides_base hd hd'
  have hxdiv : d ∣ x := by
    rcases h with h | h
    · rw [← h, hM]; exact dvd_add (dvd_mul_right _ _) (dvd_refl _)
    · exact (Nat.dvd_add_iff_left (dvd_refl d)).mpr (h.symm ▸ divides_base hd hd')
  obtain ⟨b,hb⟩ := hxdiv
  have hnear : R + 1 = b ∨ b + 1 = R := by
    rw [hb, hM, ← mul_add_one, ← mul_add_one] at h
    exact h.imp (Nat.eq_of_mul_eq_mul_left hd) (Nat.eq_of_mul_eq_mul_left hd)
  have hbl : 1 < b := by
    by_contra! hb'
    have := (Nat.mul_le_mul_left d hb').trans_eq (mul_one d)
    omega
  obtain ⟨p,hp,hne,hpb⟩ := odd_factor hk hk' hd hd' hM hbl hnear
  have hcop : b.Coprime R := by
    rcases hnear with rfl | rfl
    · exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hpx : p ∣ x := by rw [hb]; exact dvd_mul_of_dvd_right hpb _
  refine ⟨p, Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp hs p hp hpx), hp⟩,
    hne, ?_⟩
  have hpow : p ^ Nat.log p (k-1) ∣ d := by
    apply ((hcop.of_dvd_left hpb).pow_left _).dvd_of_dvd_mul_right
    rw [← hM]
    exact divides_base (Nat.pow_pos hp.pos)
      ((Nat.pow_log_le_self p (by omega : k-1 ≠ 0)).trans_lt (by omega))
  rw [high, pow_succ, hb]
  exact Nat.mul_dvd_mul hpow hpb

private theorem count (n k : ℕ) (hk : 21 ≤ k) (hk' : k < 2^38) (hn : k < n)
    (j : Fin k) (hj : n + j.val = base k) :
    (univ.filter (fun i : Fin k => (n + i) ∈ Nat.smoothNumbers (k+1))).card ≤ k.primeCounting := by
  let S := univ.filter (fun i : Fin k => (n + i) ∈ Nat.smoothNumbers (k+1))
  have witness (i : Fin k) (hi : i ∈ S) :
      ∃ p ∈ Nat.primesLE k, (p = 2 → i = j) ∧ (p ≠ 2 → high k p ∣ n+i.val) := by
    by_cases h : i = j
    · exact ⟨2, Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩, fun _ => h, fun hn => (hn rfl).elim⟩
    obtain ⟨d,hd,hd',hg⟩ : ∃ d : ℕ, 0 < d ∧ d < k ∧ (base k + d = n+i.val ∨ n+i.val+d = base k) := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact ⟨j.val - i.val, by omega, by omega, Or.inr (by omega)⟩
      · exact ⟨i.val - j.val, by omega, by omega, Or.inl (by omega)⟩
    obtain ⟨p,hpk,hne,hdiv⟩ := neighbor hk hk' (by omega : k < n+i.val) (mem_filter.mp hi).2 d hd hd' hg
    exact ⟨p, hpk, fun he => (hne he).elim, fun _ => hdiv⟩
  choose! f hf using witness
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply card_le_card_of_injOn f (fun i hi => (hf i hi).1)
  intro i hi l hl heq
  have h₁ := (hf i hi).2
  have h₂ := (hf l hl).2
  rw [← heq] at h₂
  by_cases he : f i = 2
  · exact (h₁.1 he).trans (h₂.1 he).symm
  have hp := (Nat.mem_primesLE.mp (hf i hi).1).2
  have hh : k-1 < high k (f i) := Nat.lt_pow_succ_log_self hp.one_lt _
  have hmod : n+i.val ≡ n+l.val [MOD high k (f i)] :=
    (Nat.modEq_zero_iff_dvd.mpr (h₁.2 he)).trans (Nat.modEq_zero_iff_dvd.mpr (h₂.2 he)).symm
  exact Fin.ext ((Nat.ModEq.add_left_cancel' n hmod).eq_of_lt_of_lt (by omega) (by omega))

end GrimmNeighbors

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1.H1 := by
  intro n k hk hk' hn j hj _ _
  exact GrimmNeighbors.count n k hk hk' hn j hj

