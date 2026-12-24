import OMAReductions.R_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

def pl6 : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && Nat.blt 0 (x % (d + 2)) && pl6 f x (d + 6))

theorem pl6_sound : ∀ f x d, pl6 f x d = true →
    ∀ m, d ≤ m → m * m ≤ x → (m % 6 = d % 6 ∨ m % 6 = (d + 2) % 6) → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl6, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl6, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · by_cases hm0 : m = d
      · subst hm0; omega
      · by_cases hm2 : m = d + 2
        · subst hm2; omega
        · have hm6 : d + 6 ≤ m := by omega
          exact ih x (d + 6) h3 m hm6 hmx (by omega)

theorem pl6_complete : ∀ f x d, x.Prime → 5 ≤ d → x < (d + 6 * f) * (d + 6 * f) → pl6 f x d = true := by
  intro f
  induction f with
  | zero =>
    intro x d _ _ hlt
    simp only [pl6, Nat.blt_eq]
    simpa using hlt
  | succ f ih =>
    intro x d hx hd hlt
    simp only [pl6, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hsq : x < d * d
    · left; exact hsq
    · right
      have hd_lt : d < x := by nlinarith
      have hd2_lt : d + 2 < x := by nlinarith
      have hnd1 : ¬ d ∣ x := fun h => by
        rcases (Nat.dvd_prime hx).mp h with h1 | h1 <;> omega
      have hnd2 : ¬ (d + 2) ∣ x := fun h => by
        rcases (Nat.dvd_prime hx).mp h with h1 | h1 <;> omega
      refine ⟨⟨Nat.pos_of_ne_zero (fun h => hnd1 (Nat.dvd_of_mod_eq_zero h)),
               Nat.pos_of_ne_zero (fun h => hnd2 (Nat.dvd_of_mod_eq_zero h))⟩, ?_⟩
      apply ih x (d + 6) hx (by omega)
      rwa [show d + 6 + 6 * f = d + 6 * (f + 1) by omega]

def pB6 (x : ℕ) : Bool :=
  Nat.beq x 2 || Nat.beq x 3 || (Nat.blt 3 x && Nat.blt 0 (x % 2) && Nat.blt 0 (x % 3) && pl6 200 x 5)

theorem pB6_sound {x : ℕ} (h : pB6 x = true) : x.Prime := by
  simp only [pB6, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hx, h2⟩, h3⟩, hpl⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · by_contra hp
    have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
    have hd := Nat.minFac_dvd x
    have hm2 : x.minFac ≠ 2 := by
      intro h5; rw [h5] at hd; omega
    have hm3 : x.minFac ≠ 3 := by
      intro h5; rw [h5] at hd; omega
    have hpar : x.minFac % 6 = 1 ∨ x.minFac % 6 = 5 := by
      have h2d : ¬ 2 ∣ x.minFac := fun h5 => hm2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h4).mp h5).symm
      have h3d : ¬ 3 ∣ x.minFac := fun h5 => hm3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).mp h5).symm
      omega
    have hm5 : 5 ≤ x.minFac := by have := h4.two_le; omega
    have hpar' : x.minFac % 6 = 5 % 6 ∨ x.minFac % 6 = (5 + 2) % 6 := by omega
    exact pl6_sound _ _ _ hpl _ hm5 (by nlinarith) hpar' (Nat.mod_eq_zero_of_dvd hd)

theorem pB6_complete {x : ℕ} (hx : x.Prime) (hle : x ≤ 1000000) : pB6 x = true := by
  simp only [pB6, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  by_cases h2 : x = 2
  · left; left; exact h2
  · by_cases h3 : x = 3
    · left; right; exact h3
    · right
      have hx3 : 3 < x := by have := hx.two_le; omega
      have hnd2 : ¬ 2 ∣ x := fun h => h2 (((Nat.dvd_prime hx).mp h).resolve_left (by omega)).symm
      have hnd3 : ¬ 3 ∣ x := fun h => h3 (((Nat.dvd_prime hx).mp h).resolve_left (by omega)).symm
      refine ⟨⟨⟨hx3, Nat.pos_of_ne_zero (fun h => hnd2 (Nat.dvd_of_mod_eq_zero h))⟩,
               Nat.pos_of_ne_zero (fun h => hnd3 (Nat.dvd_of_mod_eq_zero h))⟩, ?_⟩
      exact pl6_complete 200 x 5 hx (by omega) (by norm_num; omega)

def smallQ : List ℕ :=
  [3, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337]

theorem smallQ_all : smallQ.all pB6 = true := by decide +kernel

theorem smallQ_prime : ∀ q ∈ smallQ, q.Prime := by
  intro q hq
  exact pB6_sound (List.all_eq_true.mp smallQ_all q hq)

def srchL (x : ℕ) : List ℕ → Bool
  | [] => false
  | q :: qs => (Nat.blt q (x + 1) && pB6 (x + 1 - q)) || srchL x qs

theorem srchLS (x : ℕ) : ∀ qs : List ℕ, (∀ q ∈ qs, q.Prime) → srchL x qs = true →
    ∃ q, q.Prime ∧ q < x + 1 ∧ pB6 (x + 1 - q) = true := by
  intro qs hqs h
  induction qs with
  | nil => simp [srchL] at h
  | cons q qs ih =>
    simp only [srchL, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨q, hqs q (by simp), h1, h2⟩
    · exact ih (fun r hr => hqs r (by simp [hr])) h

def Q (n : ℕ) : Bool :=
  !(pB6 n) || srchL n smallQ

def go6 (Q : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => Q n && go6 Q c (n + 6)

theorem go6S (Q : ℕ → Bool) : ∀ c n, go6 Q c n = true → ∀ i < c, Q (n + 6 * i) = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro n h i hi
    simp only [go6, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · rw [show n + 6 * (i + 1) = (n + 6) + 6 * i by omega]
      exact ih _ h.2 i (by omega)

set_option maxRecDepth 100000 in
theorem c0 : go6 Q 1000 100003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : go6 Q 1000 106003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : go6 Q 1000 112003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : go6 Q 1000 118003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : go6 Q 1000 124003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : go6 Q 1000 130003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : go6 Q 1000 136003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : go6 Q 1000 142003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : go6 Q 1000 148003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9 : go6 Q 1000 154003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c10 : go6 Q 1000 160003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c11 : go6 Q 1000 166003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c12 : go6 Q 1000 172003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c13 : go6 Q 1000 178003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c14 : go6 Q 1000 184003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c15 : go6 Q 1000 190003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c16 : go6 Q 1000 196003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c17 : go6 Q 1000 202003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c18 : go6 Q 1000 208003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c19 : go6 Q 1000 214003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c20 : go6 Q 1000 220003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c21 : go6 Q 1000 226003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c22 : go6 Q 1000 232003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c23 : go6 Q 1000 238003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c24 : go6 Q 1000 244003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c25 : go6 Q 1000 250003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26 : go6 Q 1000 256003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c27 : go6 Q 1000 262003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c28 : go6 Q 1000 268003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c29 : go6 Q 1000 274003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c30 : go6 Q 1000 280003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c31 : go6 Q 1000 286003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c32 : go6 Q 1000 292003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33 : go6 Q 1000 298003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c34 : go6 Q 1000 304003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c35 : go6 Q 1000 310003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c36 : go6 Q 1000 316003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c37 : go6 Q 1000 322003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c38 : go6 Q 1000 328003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c39 : go6 Q 1000 334003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c40 : go6 Q 1000 340003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c41 : go6 Q 1000 346003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c42 : go6 Q 1000 352003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c43 : go6 Q 1000 358003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c44 : go6 Q 1000 364003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c45 : go6 Q 1000 370003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c46 : go6 Q 1000 376003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c47 : go6 Q 1000 382003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c48 : go6 Q 1000 388003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c49 : go6 Q 1000 394003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c50 : go6 Q 1000 400003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c51 : go6 Q 1000 406003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c52 : go6 Q 1000 412003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c53 : go6 Q 1000 418003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c54 : go6 Q 1000 424003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c55 : go6 Q 1000 430003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c56 : go6 Q 1000 436003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c57 : go6 Q 1000 442003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c58 : go6 Q 1000 448003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c59 : go6 Q 1000 454003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c60 : go6 Q 1000 460003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c61 : go6 Q 1000 466003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c62 : go6 Q 1000 472003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c63 : go6 Q 1000 478003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c64 : go6 Q 1000 484003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c65 : go6 Q 1000 490003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c66 : go6 Q 667 496003 = true := by decide +kernel

theorem hall (n : ℕ) (hgt : 100000 < n) (hle : n ≤ 500000) (h6 : n % 6 = 1) : Q n = true := by
  have hk : n = 100003 + 6 * ((n - 100003) / 6) := by omega
  set k := (n - 100003) / 6
  rw [hk]
  by_cases h_0 : k < 1000
  · have := go6S _ _ _ c0 (k - 0) (by omega)
    rwa [show 100003 + 6 * (k - 0) = 100003 + 6 * k by omega] at this
  by_cases h_1 : k < 2000
  · have := go6S _ _ _ c1 (k - 1000) (by omega)
    rwa [show 106003 + 6 * (k - 1000) = 100003 + 6 * k by omega] at this
  by_cases h_2 : k < 3000
  · have := go6S _ _ _ c2 (k - 2000) (by omega)
    rwa [show 112003 + 6 * (k - 2000) = 100003 + 6 * k by omega] at this
  by_cases h_3 : k < 4000
  · have := go6S _ _ _ c3 (k - 3000) (by omega)
    rwa [show 118003 + 6 * (k - 3000) = 100003 + 6 * k by omega] at this
  by_cases h_4 : k < 5000
  · have := go6S _ _ _ c4 (k - 4000) (by omega)
    rwa [show 124003 + 6 * (k - 4000) = 100003 + 6 * k by omega] at this
  by_cases h_5 : k < 6000
  · have := go6S _ _ _ c5 (k - 5000) (by omega)
    rwa [show 130003 + 6 * (k - 5000) = 100003 + 6 * k by omega] at this
  by_cases h_6 : k < 7000
  · have := go6S _ _ _ c6 (k - 6000) (by omega)
    rwa [show 136003 + 6 * (k - 6000) = 100003 + 6 * k by omega] at this
  by_cases h_7 : k < 8000
  · have := go6S _ _ _ c7 (k - 7000) (by omega)
    rwa [show 142003 + 6 * (k - 7000) = 100003 + 6 * k by omega] at this
  by_cases h_8 : k < 9000
  · have := go6S _ _ _ c8 (k - 8000) (by omega)
    rwa [show 148003 + 6 * (k - 8000) = 100003 + 6 * k by omega] at this
  by_cases h_9 : k < 10000
  · have := go6S _ _ _ c9 (k - 9000) (by omega)
    rwa [show 154003 + 6 * (k - 9000) = 100003 + 6 * k by omega] at this
  by_cases h_10 : k < 11000
  · have := go6S _ _ _ c10 (k - 10000) (by omega)
    rwa [show 160003 + 6 * (k - 10000) = 100003 + 6 * k by omega] at this
  by_cases h_11 : k < 12000
  · have := go6S _ _ _ c11 (k - 11000) (by omega)
    rwa [show 166003 + 6 * (k - 11000) = 100003 + 6 * k by omega] at this
  by_cases h_12 : k < 13000
  · have := go6S _ _ _ c12 (k - 12000) (by omega)
    rwa [show 172003 + 6 * (k - 12000) = 100003 + 6 * k by omega] at this
  by_cases h_13 : k < 14000
  · have := go6S _ _ _ c13 (k - 13000) (by omega)
    rwa [show 178003 + 6 * (k - 13000) = 100003 + 6 * k by omega] at this
  by_cases h_14 : k < 15000
  · have := go6S _ _ _ c14 (k - 14000) (by omega)
    rwa [show 184003 + 6 * (k - 14000) = 100003 + 6 * k by omega] at this
  by_cases h_15 : k < 16000
  · have := go6S _ _ _ c15 (k - 15000) (by omega)
    rwa [show 190003 + 6 * (k - 15000) = 100003 + 6 * k by omega] at this
  by_cases h_16 : k < 17000
  · have := go6S _ _ _ c16 (k - 16000) (by omega)
    rwa [show 196003 + 6 * (k - 16000) = 100003 + 6 * k by omega] at this
  by_cases h_17 : k < 18000
  · have := go6S _ _ _ c17 (k - 17000) (by omega)
    rwa [show 202003 + 6 * (k - 17000) = 100003 + 6 * k by omega] at this
  by_cases h_18 : k < 19000
  · have := go6S _ _ _ c18 (k - 18000) (by omega)
    rwa [show 208003 + 6 * (k - 18000) = 100003 + 6 * k by omega] at this
  by_cases h_19 : k < 20000
  · have := go6S _ _ _ c19 (k - 19000) (by omega)
    rwa [show 214003 + 6 * (k - 19000) = 100003 + 6 * k by omega] at this
  by_cases h_20 : k < 21000
  · have := go6S _ _ _ c20 (k - 20000) (by omega)
    rwa [show 220003 + 6 * (k - 20000) = 100003 + 6 * k by omega] at this
  by_cases h_21 : k < 22000
  · have := go6S _ _ _ c21 (k - 21000) (by omega)
    rwa [show 226003 + 6 * (k - 21000) = 100003 + 6 * k by omega] at this
  by_cases h_22 : k < 23000
  · have := go6S _ _ _ c22 (k - 22000) (by omega)
    rwa [show 232003 + 6 * (k - 22000) = 100003 + 6 * k by omega] at this
  by_cases h_23 : k < 24000
  · have := go6S _ _ _ c23 (k - 23000) (by omega)
    rwa [show 238003 + 6 * (k - 23000) = 100003 + 6 * k by omega] at this
  by_cases h_24 : k < 25000
  · have := go6S _ _ _ c24 (k - 24000) (by omega)
    rwa [show 244003 + 6 * (k - 24000) = 100003 + 6 * k by omega] at this
  by_cases h_25 : k < 26000
  · have := go6S _ _ _ c25 (k - 25000) (by omega)
    rwa [show 250003 + 6 * (k - 25000) = 100003 + 6 * k by omega] at this
  by_cases h_26 : k < 27000
  · have := go6S _ _ _ c26 (k - 26000) (by omega)
    rwa [show 256003 + 6 * (k - 26000) = 100003 + 6 * k by omega] at this
  by_cases h_27 : k < 28000
  · have := go6S _ _ _ c27 (k - 27000) (by omega)
    rwa [show 262003 + 6 * (k - 27000) = 100003 + 6 * k by omega] at this
  by_cases h_28 : k < 29000
  · have := go6S _ _ _ c28 (k - 28000) (by omega)
    rwa [show 268003 + 6 * (k - 28000) = 100003 + 6 * k by omega] at this
  by_cases h_29 : k < 30000
  · have := go6S _ _ _ c29 (k - 29000) (by omega)
    rwa [show 274003 + 6 * (k - 29000) = 100003 + 6 * k by omega] at this
  by_cases h_30 : k < 31000
  · have := go6S _ _ _ c30 (k - 30000) (by omega)
    rwa [show 280003 + 6 * (k - 30000) = 100003 + 6 * k by omega] at this
  by_cases h_31 : k < 32000
  · have := go6S _ _ _ c31 (k - 31000) (by omega)
    rwa [show 286003 + 6 * (k - 31000) = 100003 + 6 * k by omega] at this
  by_cases h_32 : k < 33000
  · have := go6S _ _ _ c32 (k - 32000) (by omega)
    rwa [show 292003 + 6 * (k - 32000) = 100003 + 6 * k by omega] at this
  by_cases h_33 : k < 34000
  · have := go6S _ _ _ c33 (k - 33000) (by omega)
    rwa [show 298003 + 6 * (k - 33000) = 100003 + 6 * k by omega] at this
  by_cases h_34 : k < 35000
  · have := go6S _ _ _ c34 (k - 34000) (by omega)
    rwa [show 304003 + 6 * (k - 34000) = 100003 + 6 * k by omega] at this
  by_cases h_35 : k < 36000
  · have := go6S _ _ _ c35 (k - 35000) (by omega)
    rwa [show 310003 + 6 * (k - 35000) = 100003 + 6 * k by omega] at this
  by_cases h_36 : k < 37000
  · have := go6S _ _ _ c36 (k - 36000) (by omega)
    rwa [show 316003 + 6 * (k - 36000) = 100003 + 6 * k by omega] at this
  by_cases h_37 : k < 38000
  · have := go6S _ _ _ c37 (k - 37000) (by omega)
    rwa [show 322003 + 6 * (k - 37000) = 100003 + 6 * k by omega] at this
  by_cases h_38 : k < 39000
  · have := go6S _ _ _ c38 (k - 38000) (by omega)
    rwa [show 328003 + 6 * (k - 38000) = 100003 + 6 * k by omega] at this
  by_cases h_39 : k < 40000
  · have := go6S _ _ _ c39 (k - 39000) (by omega)
    rwa [show 334003 + 6 * (k - 39000) = 100003 + 6 * k by omega] at this
  by_cases h_40 : k < 41000
  · have := go6S _ _ _ c40 (k - 40000) (by omega)
    rwa [show 340003 + 6 * (k - 40000) = 100003 + 6 * k by omega] at this
  by_cases h_41 : k < 42000
  · have := go6S _ _ _ c41 (k - 41000) (by omega)
    rwa [show 346003 + 6 * (k - 41000) = 100003 + 6 * k by omega] at this
  by_cases h_42 : k < 43000
  · have := go6S _ _ _ c42 (k - 42000) (by omega)
    rwa [show 352003 + 6 * (k - 42000) = 100003 + 6 * k by omega] at this
  by_cases h_43 : k < 44000
  · have := go6S _ _ _ c43 (k - 43000) (by omega)
    rwa [show 358003 + 6 * (k - 43000) = 100003 + 6 * k by omega] at this
  by_cases h_44 : k < 45000
  · have := go6S _ _ _ c44 (k - 44000) (by omega)
    rwa [show 364003 + 6 * (k - 44000) = 100003 + 6 * k by omega] at this
  by_cases h_45 : k < 46000
  · have := go6S _ _ _ c45 (k - 45000) (by omega)
    rwa [show 370003 + 6 * (k - 45000) = 100003 + 6 * k by omega] at this
  by_cases h_46 : k < 47000
  · have := go6S _ _ _ c46 (k - 46000) (by omega)
    rwa [show 376003 + 6 * (k - 46000) = 100003 + 6 * k by omega] at this
  by_cases h_47 : k < 48000
  · have := go6S _ _ _ c47 (k - 47000) (by omega)
    rwa [show 382003 + 6 * (k - 47000) = 100003 + 6 * k by omega] at this
  by_cases h_48 : k < 49000
  · have := go6S _ _ _ c48 (k - 48000) (by omega)
    rwa [show 388003 + 6 * (k - 48000) = 100003 + 6 * k by omega] at this
  by_cases h_49 : k < 50000
  · have := go6S _ _ _ c49 (k - 49000) (by omega)
    rwa [show 394003 + 6 * (k - 49000) = 100003 + 6 * k by omega] at this
  by_cases h_50 : k < 51000
  · have := go6S _ _ _ c50 (k - 50000) (by omega)
    rwa [show 400003 + 6 * (k - 50000) = 100003 + 6 * k by omega] at this
  by_cases h_51 : k < 52000
  · have := go6S _ _ _ c51 (k - 51000) (by omega)
    rwa [show 406003 + 6 * (k - 51000) = 100003 + 6 * k by omega] at this
  by_cases h_52 : k < 53000
  · have := go6S _ _ _ c52 (k - 52000) (by omega)
    rwa [show 412003 + 6 * (k - 52000) = 100003 + 6 * k by omega] at this
  by_cases h_53 : k < 54000
  · have := go6S _ _ _ c53 (k - 53000) (by omega)
    rwa [show 418003 + 6 * (k - 53000) = 100003 + 6 * k by omega] at this
  by_cases h_54 : k < 55000
  · have := go6S _ _ _ c54 (k - 54000) (by omega)
    rwa [show 424003 + 6 * (k - 54000) = 100003 + 6 * k by omega] at this
  by_cases h_55 : k < 56000
  · have := go6S _ _ _ c55 (k - 55000) (by omega)
    rwa [show 430003 + 6 * (k - 55000) = 100003 + 6 * k by omega] at this
  by_cases h_56 : k < 57000
  · have := go6S _ _ _ c56 (k - 56000) (by omega)
    rwa [show 436003 + 6 * (k - 56000) = 100003 + 6 * k by omega] at this
  by_cases h_57 : k < 58000
  · have := go6S _ _ _ c57 (k - 57000) (by omega)
    rwa [show 442003 + 6 * (k - 57000) = 100003 + 6 * k by omega] at this
  by_cases h_58 : k < 59000
  · have := go6S _ _ _ c58 (k - 58000) (by omega)
    rwa [show 448003 + 6 * (k - 58000) = 100003 + 6 * k by omega] at this
  by_cases h_59 : k < 60000
  · have := go6S _ _ _ c59 (k - 59000) (by omega)
    rwa [show 454003 + 6 * (k - 59000) = 100003 + 6 * k by omega] at this
  by_cases h_60 : k < 61000
  · have := go6S _ _ _ c60 (k - 60000) (by omega)
    rwa [show 460003 + 6 * (k - 60000) = 100003 + 6 * k by omega] at this
  by_cases h_61 : k < 62000
  · have := go6S _ _ _ c61 (k - 61000) (by omega)
    rwa [show 466003 + 6 * (k - 61000) = 100003 + 6 * k by omega] at this
  by_cases h_62 : k < 63000
  · have := go6S _ _ _ c62 (k - 62000) (by omega)
    rwa [show 472003 + 6 * (k - 62000) = 100003 + 6 * k by omega] at this
  by_cases h_63 : k < 64000
  · have := go6S _ _ _ c63 (k - 63000) (by omega)
    rwa [show 478003 + 6 * (k - 63000) = 100003 + 6 * k by omega] at this
  by_cases h_64 : k < 65000
  · have := go6S _ _ _ c64 (k - 64000) (by omega)
    rwa [show 484003 + 6 * (k - 64000) = 100003 + 6 * k by omega] at this
  by_cases h_65 : k < 66000
  · have := go6S _ _ _ c65 (k - 65000) (by omega)
    rwa [show 490003 + 6 * (k - 65000) = 100003 + 6 * k by omega] at this
  by_cases h_66 : k < 66667
  · have := go6S _ _ _ c66 (k - 66000) (by omega)
    rwa [show 496003 + 6 * (k - 66000) = 100003 + 6 * k by omega] at this
  omega

end OMA.P_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_439892_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _ n hp h6 _ hgt hle
  have hQ := hall n hgt hle h6
  have hpB : pB6 n = true := pB6_complete hp (by omega)
  simp only [Q, hpB, Bool.not_true, Bool.false_or] at hQ
  obtain ⟨q, hqp, hqlt, hrp⟩ := srchLS n smallQ smallQ_prime hQ
  exact ⟨q, n + 1 - q, hqp, pB6_sound hrp, by omega⟩
