import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open ArithmeticFunction Finset

namespace OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1

private def ebucket (e : ℕ) : ℕ :=
  if e = 2 then 0 else if e = 4 then 1 else 2

private def ln (p b : ℕ) : ℕ :=
  if b = 0 then p ^ 2 + p + 1
  else if b = 1 then p ^ 4 + p ^ 3 + p ^ 2 + p + 1
  else p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1

private def ld (p b : ℕ) : ℕ :=
  if b = 0 then p ^ 2
  else if b = 1 then p ^ 4
  else p ^ 6

private def un (p b : ℕ) : ℕ :=
  if b = 0 then p ^ 2 + p + 1
  else if b = 1 then p ^ 4 + p ^ 3 + p ^ 2 + p + 1
  else p

private def ud (p b : ℕ) : ℕ :=
  if b = 0 then p ^ 2
  else if b = 1 then p ^ 4
  else p - 1

private def maskElim (p1 p2 p3 b1 b2 b3 : ℕ) : Bool :=
  let a := p1 * p2 * p3
  let b := (p1 - 1) * (p2 - 1) * (p3 - 1)
  let ab := a + b
  let L := ln p1 b1 * ln p2 b2 * ln p3 b3
  let LD := ld p1 b1 * ld p2 b2 * ld p3 b3
  let U := un p1 b1 * un p2 b2 * un p3 b3
  let UD := ud p1 b1 * ud p2 b2 * ud p3 b3
  (ab * LD < a * L) ||
  (if b1 = 2 ∨ b2 = 2 ∨ b3 = 2 then a * U ≤ ab * UD else a * U != ab * UD)

private def elimSupport (p1 p2 p3 : ℕ) : Bool :=
  [0, 1, 2].all fun b1 =>
    [0, 1, 2].all fun b2 =>
      [0, 1, 2].all fun b3 =>
        maskElim p1 p2 p3 b1 b2 b3

private def checkPair (p2 p3 : ℕ) : Bool :=
  if p3 ≤ p2 || p3 % 2 == 0 || p3 % 5 == 0 then true
  else
    let a := 3 * p2 * p3
    let b := 2 * (p2 - 1) * (p3 - 1)
    let T := 13 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1)
    if b * (a + b) < a * a && T ≤ a * (a + b) then
      elimSupport 3 p2 p3
    else true

private theorem chunk11a :
    (List.range 45).all (fun p3 => decide (p3 ≤ 11) || checkPair 11 p3) = true := by
  decide +kernel

private theorem chunk11b :
    (List.range 42).all (fun k => checkPair 11 (k + 45)) = true := by
  decide +kernel

private theorem chunk11c :
    (List.range 42).all (fun k => checkPair 11 (k + 87)) = true := by
  decide +kernel

private theorem chunk17 :
    (List.range 50).all (fun k => checkPair 17 (k + 18)) = true := by
  decide +kernel

private theorem chunk19 :
    (List.range 28).all (fun k => checkPair 19 (k + 20)) = true := by
  decide +kernel

private theorem chunk23 :
    (List.range 10).all (fun k => checkPair 23 (k + 24)) = true := by
  decide +kernel

private theorem no_other_prime_lt_29 :
    (List.range 29).all (fun p =>
      !decide (Nat.Prime p) || decide (p < 11) ||
      decide (p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23)) = true := by
  decide +kernel

private lemma checkPair_of_le (p2 p3 : ℕ)
    (h : p2 = 11 ∧ p3 ≤ 128 ∨ p2 = 17 ∧ p3 ≤ 66 ∨ p2 = 19 ∧ p3 ≤ 46 ∨ p2 = 23 ∧ p3 ≤ 32)
    (hlt : p2 < p3) : checkPair p2 p3 = true := by
  rcases h with ⟨rfl, hp3⟩ | ⟨rfl, hp3⟩ | ⟨rfl, hp3⟩ | ⟨rfl, hp3⟩
  · by_cases h45 : p3 < 45
    · have := List.all_eq_true.mp chunk11a p3 (List.mem_range.mpr h45)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with hle | hok
      · omega
      · exact hok
    · by_cases h87 : p3 < 87
      · have := List.all_eq_true.mp chunk11b (p3 - 45) (List.mem_range.mpr (by omega))
        simpa [show p3 - 45 + 45 = p3 by omega] using this
      · have := List.all_eq_true.mp chunk11c (p3 - 87) (List.mem_range.mpr (by omega))
        simpa [show p3 - 87 + 87 = p3 by omega] using this
  · have := List.all_eq_true.mp chunk17 (p3 - 18) (List.mem_range.mpr (by omega))
    simpa [show p3 - 18 + 18 = p3 by omega] using this
  · have := List.all_eq_true.mp chunk19 (p3 - 20) (List.mem_range.mpr (by omega))
    simpa [show p3 - 20 + 20 = p3 by omega] using this
  · have := List.all_eq_true.mp chunk23 (p3 - 24) (List.mem_range.mpr (by omega))
    simpa [show p3 - 24 + 24 = p3 by omega] using this

private lemma geom_sum_succ' (p n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), p ^ j = p * (∑ j ∈ Finset.range n, p ^ j) + 1 := by
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma geom_lower_shift (p m k : ℕ) :
    (∑ j ∈ Finset.range (m + 1), p ^ j) * p ^ k ≤ ∑ j ∈ Finset.range (k + m + 1), p ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (∑ j ∈ Finset.range (m + 1), p ^ j) * p ^ (k + 1)
        = p * ((∑ j ∈ Finset.range (m + 1), p ^ j) * p ^ k) := by ring
      _ ≤ p * ∑ j ∈ Finset.range (k + m + 1), p ^ j := Nat.mul_le_mul_left p ih
      _ ≤ ∑ j ∈ Finset.range (k + 1 + m + 1), p ^ j := by
        rw [show k + 1 + m + 1 = (k + m + 1) + 1 by omega, geom_sum_succ' p (k + m + 1)]
        omega

private lemma upper_geom_lt {p e : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ e) * (p - 1) < p * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
  have hg := OMA.R_mo_342609_R1_H1_R2.geom (p - 1) (e + 1)
  rw [hp1, pow_succ'] at hg
  omega

private lemma ebucket_mem {e : ℕ} : ebucket e ∈ ([0, 1, 2] : List ℕ) := by
  dsimp only [ebucket]
  split_ifs <;> simp

private lemma local_lower {p e : ℕ} (hp : p.Prime) (he : e = 2 ∨ e = 4 ∨ 6 ≤ e) :
    ln p (ebucket e) * p ^ e ≤ sigma 1 (p ^ e) * ld p (ebucket e) := by
  rw [sigma_one_apply_prime_pow hp]
  rcases he with rfl | rfl | h6
  · have hb : ebucket 2 = 0 := rfl
    rw [hb]
    have heq : ln p 0 * p ^ 2 = (∑ j ∈ Finset.range 3, p ^ j) * ld p 0 := by
      dsimp [ln, ld]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    exact heq.le
  · have hb : ebucket 4 = 1 := rfl
    rw [hb]
    have heq : ln p 1 * p ^ 4 = (∑ j ∈ Finset.range 5, p ^ j) * ld p 1 := by
      dsimp [ln, ld]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    exact heq.le
  · have hb : ebucket e = 2 := by
      dsimp [ebucket]
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hb]
    have hln : ln p 2 = ∑ j ∈ Finset.range 7, p ^ j := by
      dsimp [ln]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    have hld : ld p 2 = p ^ 6 := rfl
    rw [hln, hld]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 6 := ⟨e - 6, by omega⟩
    have hsh := geom_lower_shift p 6 k
    have hmul := Nat.mul_le_mul_right (p ^ 6) hsh
    calc (∑ j ∈ Finset.range 7, p ^ j) * p ^ (k + 6)
        = (∑ j ∈ Finset.range 7, p ^ j) * p ^ k * p ^ 6 := by ring
      _ ≤ (∑ j ∈ Finset.range (k + 6 + 1), p ^ j) * p ^ 6 := hmul

private lemma local_upper_eq {p e : ℕ} (hp : p.Prime)
    (he : e = 2 ∨ e = 4 ∨ 6 ≤ e) (hnot2 : ebucket e ≠ 2) :
    sigma 1 (p ^ e) * ud p (ebucket e) = un p (ebucket e) * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  rcases he with rfl | rfl | h6
  · have hb : ebucket 2 = 0 := rfl
    rw [hb]
    dsimp [un, ud]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  · have hb : ebucket 4 = 1 := rfl
    rw [hb]
    dsimp [un, ud]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  · exfalso
    apply hnot2
    dsimp [ebucket]
    rw [if_neg (by omega), if_neg (by omega)]

private lemma local_upper_lt {p e : ℕ} (hp : p.Prime)
    (h2 : ebucket e = 2) :
    sigma 1 (p ^ e) * ud p (ebucket e) < un p (ebucket e) * p ^ e := by
  rw [h2]
  change sigma 1 (p ^ e) * (p - 1) < p * p ^ e
  exact upper_geom_lt hp

private lemma local_upper_le {p e : ℕ} (hp : p.Prime) (he : e = 2 ∨ e = 4 ∨ 6 ≤ e) :
    sigma 1 (p ^ e) * ud p (ebucket e) ≤ un p (ebucket e) * p ^ e := by
  by_cases h2 : ebucket e = 2
  · exact (local_upper_lt hp h2).le
  · exact (local_upper_eq hp he h2).le

private lemma mul3_le {a1 b1 a2 b2 a3 b3 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 * a2 * a3 ≤ b1 * b2 * b3 :=
  Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

private lemma mul3_lt_of_le_lt {a1 b1 a2 b2 a3 b3 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (hlt : a1 < b1 ∨ a2 < b2 ∨ a3 < b3)
    (pa1 : 0 < a1) (pa2 : 0 < a2) (pa3 : 0 < a3) :
    a1 * a2 * a3 < b1 * b2 * b3 := by
  have pb1 : 0 < b1 := lt_of_lt_of_le pa1 h1
  have pb2 : 0 < b2 := lt_of_lt_of_le pa2 h2
  rcases hlt with lt1 | lt2 | lt3
  · have m12 := Nat.mul_lt_mul_of_lt_of_le' lt1 h2 pa2
    exact Nat.mul_lt_mul_of_lt_of_le' m12 h3 pa3
  · have m12 : a1 * a2 < b1 * b2 := by
      calc a1 * a2 ≤ b1 * a2 := Nat.mul_le_mul_right a2 h1
        _ < b1 * b2 := Nat.mul_lt_mul_of_pos_left lt2 pb1
    exact Nat.mul_lt_mul_of_lt_of_le' m12 h3 pa3
  · calc a1 * a2 * a3 ≤ b1 * b2 * a3 := Nat.mul_le_mul_right a3 (Nat.mul_le_mul h1 h2)
      _ < b1 * b2 * b3 := Nat.mul_lt_mul_of_pos_left lt3 (Nat.mul_pos pb1 pb2)

private lemma maskElim_contra {p1 p2 p3 e1 e2 e3 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (he1 : e1 = 2 ∨ e1 = 4 ∨ 6 ≤ e1)
    (he2 : e2 = 2 ∨ e2 = 4 ∨ 6 ≤ e2)
    (he3 : e3 = 2 ∨ e3 = 4 ∨ 6 ≤ e3)
    (heq : (p1 * p2 * p3) * (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3)) =
      (p1 * p2 * p3 + (p1 - 1) * (p2 - 1) * (p3 - 1)) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3))
    (hm : maskElim p1 p2 p3 (ebucket e1) (ebucket e2) (ebucket e3) = true) : False := by
  set b1 := ebucket e1
  set b2 := ebucket e2
  set b3 := ebucket e3
  set a := p1 * p2 * p3
  set b := (p1 - 1) * (p2 - 1) * (p3 - 1)
  set S := sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3)
  set P := p1 ^ e1 * p2 ^ e2 * p3 ^ e3
  have ha : 0 < a := by
    have := hp1.pos; have := hp2.pos; have := hp3.pos; positivity
  have hP : 0 < P := by
    have := hp1.pos; have := hp2.pos; have := hp3.pos; positivity
  dsimp only [maskElim] at hm
  rw [Bool.or_eq_true] at hm
  rcases hm with hlow | hup
  · simp only [decide_eq_true_eq] at hlow
    have hl1 := local_lower hp1 he1
    have hl2 := local_lower hp2 he2
    have hl3 := local_lower hp3 he3
    have hmul := mul3_le hl1 hl2 hl3
    have hL : ln p1 b1 * ln p2 b2 * ln p3 b3 * P ≤
        S * (ld p1 b1 * ld p2 b2 * ld p3 b3) := by
      calc ln p1 b1 * ln p2 b2 * ln p3 b3 * P
          = (ln p1 b1 * p1 ^ e1) * (ln p2 b2 * p2 ^ e2) * (ln p3 b3 * p3 ^ e3) := by ring
        _ ≤ (sigma 1 (p1 ^ e1) * ld p1 b1) * (sigma 1 (p2 ^ e2) * ld p2 b2) *
              (sigma 1 (p3 ^ e3) * ld p3 b3) := hmul
        _ = S * (ld p1 b1 * ld p2 b2 * ld p3 b3) := by ring
    have haL := Nat.mul_le_mul_left a hL
    have heq' : a * (S * (ld p1 b1 * ld p2 b2 * ld p3 b3)) =
        ((a + b) * (ld p1 b1 * ld p2 b2 * ld p3 b3)) * P := by
      calc a * (S * (ld p1 b1 * ld p2 b2 * ld p3 b3))
          = (a * S) * (ld p1 b1 * ld p2 b2 * ld p3 b3) := by ring
        _ = ((a + b) * P) * (ld p1 b1 * ld p2 b2 * ld p3 b3) := by rw [heq]
        _ = ((a + b) * (ld p1 b1 * ld p2 b2 * ld p3 b3)) * P := by ring
    rw [heq'] at haL
    have heqP : a * (ln p1 b1 * ln p2 b2 * ln p3 b3 * P) =
        (a * (ln p1 b1 * ln p2 b2 * ln p3 b3)) * P := by ring
    rw [heqP] at haL
    have hle := Nat.le_of_mul_le_mul_right haL hP
    dsimp only [a, b] at hle
    omega
  · by_cases hsome : b1 = 2 ∨ b2 = 2 ∨ b3 = 2
    · rw [if_pos hsome] at hup
      simp only [decide_eq_true_eq] at hup
      have hu1 := local_upper_le hp1 he1
      have hu2 := local_upper_le hp2 he2
      have hu3 := local_upper_le hp3 he3
      have hlt : sigma 1 (p1 ^ e1) * ud p1 b1 < un p1 b1 * p1 ^ e1 ∨
          sigma 1 (p2 ^ e2) * ud p2 b2 < un p2 b2 * p2 ^ e2 ∨
          sigma 1 (p3 ^ e3) * ud p3 b3 < un p3 b3 * p3 ^ e3 := by
        rcases hsome with h | h | h
        · exact Or.inl (local_upper_lt hp1 h)
        · exact Or.inr (Or.inl (local_upper_lt hp2 h))
        · exact Or.inr (Or.inr (local_upper_lt hp3 h))
      have pos_lhs : ∀ {p e : ℕ}, p.Prime → 0 < sigma 1 (p ^ e) * ud p (ebucket e) := by
        intro p e hp'
        have hs : 0 < sigma 1 (p ^ e) := by
          rw [sigma_one_apply_prime_pow hp', Finset.sum_range_succ', pow_zero]
          omega
        have hud : 0 < ud p (ebucket e) := by
          have hp0 := hp'.pos
          have hp2' := hp'.two_le
          dsimp only [ud]
          split_ifs
          · positivity
          · positivity
          · omega
        exact Nat.mul_pos hs hud
      have hmul := mul3_lt_of_le_lt hu1 hu2 hu3 hlt (pos_lhs hp1) (pos_lhs hp2) (pos_lhs hp3)
      have hU : S * (ud p1 b1 * ud p2 b2 * ud p3 b3) <
          un p1 b1 * un p2 b2 * un p3 b3 * P := by
        calc S * (ud p1 b1 * ud p2 b2 * ud p3 b3)
            = (sigma 1 (p1 ^ e1) * ud p1 b1) * (sigma 1 (p2 ^ e2) * ud p2 b2) *
                (sigma 1 (p3 ^ e3) * ud p3 b3) := by ring
          _ < (un p1 b1 * p1 ^ e1) * (un p2 b2 * p2 ^ e2) * (un p3 b3 * p3 ^ e3) := hmul
          _ = un p1 b1 * un p2 b2 * un p3 b3 * P := by ring
      have haU := Nat.mul_lt_mul_of_pos_left hU ha
      have heq' : a * (S * (ud p1 b1 * ud p2 b2 * ud p3 b3)) =
          ((a + b) * (ud p1 b1 * ud p2 b2 * ud p3 b3)) * P := by
        calc a * (S * (ud p1 b1 * ud p2 b2 * ud p3 b3))
            = (a * S) * (ud p1 b1 * ud p2 b2 * ud p3 b3) := by ring
          _ = ((a + b) * P) * (ud p1 b1 * ud p2 b2 * ud p3 b3) := by rw [heq]
          _ = ((a + b) * (ud p1 b1 * ud p2 b2 * ud p3 b3)) * P := by ring
      rw [heq'] at haU
      have heqP : a * (un p1 b1 * un p2 b2 * un p3 b3 * P) =
          (a * (un p1 b1 * un p2 b2 * un p3 b3)) * P := by ring
      rw [heqP] at haU
      have hlt' := Nat.lt_of_mul_lt_mul_right haU
      dsimp only [a, b] at hlt'
      omega
    · rw [if_neg hsome] at hup
      simp only [bne_iff_ne, ne_eq] at hup
      push_neg at hsome
      rcases hsome with ⟨hc1, hc2, hc3⟩
      have hu1 := local_upper_eq hp1 he1 hc1
      have hu2 := local_upper_eq hp2 he2 hc2
      have hu3 := local_upper_eq hp3 he3 hc3
      have hU : S * (ud p1 b1 * ud p2 b2 * ud p3 b3) =
          un p1 b1 * un p2 b2 * un p3 b3 * P := by
        calc S * (ud p1 b1 * ud p2 b2 * ud p3 b3)
            = (sigma 1 (p1 ^ e1) * ud p1 b1) * (sigma 1 (p2 ^ e2) * ud p2 b2) *
                (sigma 1 (p3 ^ e3) * ud p3 b3) := by ring
          _ = (un p1 b1 * p1 ^ e1) * (un p2 b2 * p2 ^ e2) *
                (un p3 b3 * p3 ^ e3) := by rw [hu1, hu2, hu3]
          _ = un p1 b1 * un p2 b2 * un p3 b3 * P := by ring
      have heqU : (a + b) * (ud p1 b1 * ud p2 b2 * ud p3 b3) * P =
          (a * (un p1 b1 * un p2 b2 * un p3 b3)) * P := by
        calc (a + b) * (ud p1 b1 * ud p2 b2 * ud p3 b3) * P
            = ((a + b) * P) * (ud p1 b1 * ud p2 b2 * ud p3 b3) := by ring
          _ = (a * S) * (ud p1 b1 * ud p2 b2 * ud p3 b3) := by rw [← heq]
          _ = a * (S * (ud p1 b1 * ud p2 b2 * ud p3 b3)) := by ring
          _ = a * (un p1 b1 * un p2 b2 * un p3 b3 * P) := by rw [hU]
          _ = (a * (un p1 b1 * un p2 b2 * un p3 b3)) * P := by ring
      exact hup (Nat.mul_right_cancel hP heqU).symm

private lemma prod_of_sort3 {s : Finset ℕ} {p1 p2 p3 : ℕ}
    (hs : s.sort = [p1, p2, p3]) (f : ℕ → ℕ) :
    ∏ p ∈ s, f p = f p1 * f p2 * f p3 := by
  rw [Finset.prod_eq_multiset_prod, ← s.sort_eq (· ≤ ·), hs]
  simp
  ring

private lemma decomp_sorted3 {u p1 p2 p3 : ℕ}
    (hu : u ≠ 0) (hsort : u.primeFactors.sort = [p1, p2, p3])
    (hsq : IsSquare u) (heq : sigma 1 u = u + u.totient) :
    p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
    (u.factorization p1 = 2 ∨ u.factorization p1 = 4 ∨ 6 ≤ u.factorization p1) ∧
    (u.factorization p2 = 2 ∨ u.factorization p2 = 4 ∨ 6 ≤ u.factorization p2) ∧
    (u.factorization p3 = 2 ∨ u.factorization p3 = 4 ∨ 6 ≤ u.factorization p3) ∧
    (p1 * p2 * p3) *
      (sigma 1 (p1 ^ u.factorization p1) * sigma 1 (p2 ^ u.factorization p2) *
        sigma 1 (p3 ^ u.factorization p3)) =
      (p1 * p2 * p3 + (p1 - 1) * (p2 - 1) * (p3 - 1)) *
        (p1 ^ u.factorization p1 * p2 ^ u.factorization p2 * p3 ^ u.factorization p3) := by
  have mem_pf : ∀ p, p ∈ [p1, p2, p3] → p ∈ u.primeFactors := by
    intro p hmem
    exact (u.primeFactors.mem_sort (· ≤ ·)).mp (by rw [hsort]; exact hmem)
  have hp1 : p1.Prime := Nat.prime_of_mem_primeFactors (mem_pf p1 (by simp))
  have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors (mem_pf p2 (by simp))
  have hp3 : p3.Prime := Nat.prime_of_mem_primeFactors (mem_pf p3 (by simp))
  have hupow : u = p1 ^ u.factorization p1 * p2 ^ u.factorization p2 *
      p3 ^ u.factorization p3 := by
    have hpf := Nat.prod_primeFactors_pow_factorization hu
    rw [prod_of_sort3 hsort (fun p => p ^ u.factorization p)] at hpf
    exact hpf
  have hsprod : sigma 1 u = sigma 1 (p1 ^ u.factorization p1) *
      sigma 1 (p2 ^ u.factorization p2) * sigma 1 (p3 ^ u.factorization p3) := by
    have hs := isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu
    change sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) at hs
    rw [hs, prod_of_sort3 hsort (fun p => sigma 1 (p ^ u.factorization p))]
  have htot : u.totient * (p1 * p2 * p3) = u * ((p1 - 1) * (p2 - 1) * (p3 - 1)) := by
    have ht := Nat.totient_mul_prod_primeFactors u
    rw [prod_of_sort3 hsort (fun p => p), prod_of_sort3 hsort (fun p => p - 1)] at ht
    exact ht
  have heq_norm : (p1 * p2 * p3) *
      (sigma 1 (p1 ^ u.factorization p1) * sigma 1 (p2 ^ u.factorization p2) *
        sigma 1 (p3 ^ u.factorization p3)) =
      (p1 * p2 * p3 + (p1 - 1) * (p2 - 1) * (p3 - 1)) *
        (p1 ^ u.factorization p1 * p2 ^ u.factorization p2 * p3 ^ u.factorization p3) := by
    rw [← hsprod, ← hupow]
    calc (p1 * p2 * p3) * sigma 1 u
        = sigma 1 u * (p1 * p2 * p3) := by ring
      _ = (u + u.totient) * (p1 * p2 * p3) := by rw [heq]
      _ = u * (p1 * p2 * p3) + u.totient * (p1 * p2 * p3) := by ring
      _ = u * (p1 * p2 * p3) + u * ((p1 - 1) * (p2 - 1) * (p3 - 1)) := by rw [htot]
      _ = (p1 * p2 * p3 + (p1 - 1) * (p2 - 1) * (p3 - 1)) * u := by ring
  have exp_shape : ∀ {p : ℕ}, p ∈ u.primeFactors →
      u.factorization p = 2 ∨ u.factorization p = 4 ∨ 6 ≤ u.factorization p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have h2 : p * p ∣ u := OMA.R_mo_342609_R1_H1_R2.sq_dvd hpr hsq hdvd
    have hge2 : 2 ≤ u.factorization p := by
      rw [← pow_two] at h2
      exact (hpr.pow_dvd_iff_le_factorization hu).mp h2
    obtain ⟨k, rfl⟩ := hsq
    have hfac : (k * k).factorization p = 2 * k.factorization p := by
      rw [← pow_two, Nat.factorization_pow]
      simp
    omega
  exact ⟨hp1, hp2, hp3, exp_shape (mem_pf p1 (by simp)),
    exp_shape (mem_pf p2 (by simp)), exp_shape (mem_pf p3 (by simp)), heq_norm⟩

private lemma elimSupport_sound {u p1 p2 p3 : ℕ}
    (hu : u ≠ 0) (hsort : u.primeFactors.sort = [p1, p2, p3])
    (hsq : IsSquare u) (hel : elimSupport p1 p2 p3 = true) :
    sigma 1 u ≠ u + u.totient := by
  intro heq
  obtain ⟨hp1, hp2, hp3, he1, he2, he3, heq_norm⟩ := decomp_sorted3 hu hsort hsq heq
  have hm1 := List.all_eq_true.mp hel (ebucket (u.factorization p1)) ebucket_mem
  have hm2 := List.all_eq_true.mp hm1 (ebucket (u.factorization p2)) ebucket_mem
  have hm3 := List.all_eq_true.mp hm2 (ebucket (u.factorization p3)) ebucket_mem
  exact maskElim_contra hp1 hp2 hp3 he1 he2 he3 heq_norm hm3

private lemma tail_11_13_sound {u p2 p3 : ℕ}
    (hu : u ≠ 0) (hsort : u.primeFactors.sort = [3, p2, p3])
    (hsq : IsSquare u)
    (htail : p2 = 11 ∧ 129 ≤ p3 ∨ p2 = 13 ∧ 44 ≤ p3) :
    sigma 1 u ≠ u + u.totient := by
  intro heq
  obtain ⟨_, hp2, hp3, he1, he2, he3, heq_norm⟩ := decomp_sorted3 hu hsort hsq heq
  set e1 := u.factorization 3
  set e2 := u.factorization p2
  set e3 := u.factorization p3
  have he2_ge : 2 ≤ e2 := by omega
  have he3_ge : 2 ≤ e3 := by omega
  by_cases h4 : 4 ≤ e1
  · have h3_low : 121 * 3 ^ e1 ≤ sigma 1 (3 ^ e1) * 81 := by
      rw [sigma_one_apply_prime_pow Nat.prime_three]
      obtain ⟨k, hk⟩ : ∃ k, e1 = k + 4 := ⟨e1 - 4, by omega⟩
      rw [hk]
      have hsh := geom_lower_shift 3 4 k
      have hsum5 : ∑ j ∈ Finset.range 5, 3 ^ j = 121 := by decide
      rw [hsum5] at hsh
      have hmul := Nat.mul_le_mul_right 81 hsh
      calc 121 * 3 ^ (k + 4) = 121 * 3 ^ k * 81 := by ring
        _ ≤ (∑ j ∈ Finset.range (k + 4 + 1), 3 ^ j) * 81 := hmul
    have hp2_low : (p2 * p2 + p2 + 1) * p2 ^ e2 ≤ sigma 1 (p2 ^ e2) * (p2 * p2) := by
      rw [mul_comm]
      exact OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1.pp_lower hp2 he2_ge
    have hp3_low : p3 ^ e3 ≤ sigma 1 (p3 ^ e3) :=
      OMA.R_mo_342609_R1_H1_R2.le_sig (pow_ne_zero e3 hp3.ne_zero)
    have hmul := mul3_le h3_low hp2_low hp3_low
    set a := 3 * p2 * p3
    set b := (3 - 1) * (p2 - 1) * (p3 - 1)
    set S := sigma 1 (3 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3)
    set P := 3 ^ e1 * p2 ^ e2 * p3 ^ e3
    have hP : 0 < P := by
      have := hp2.pos; have := hp3.pos; positivity
    have hL : 121 * (p2 * p2 + p2 + 1) * P ≤ S * (81 * (p2 * p2)) := by
      calc 121 * (p2 * p2 + p2 + 1) * P
          = (121 * 3 ^ e1) * ((p2 * p2 + p2 + 1) * p2 ^ e2) * p3 ^ e3 := by ring
        _ ≤ (sigma 1 (3 ^ e1) * 81) * (sigma 1 (p2 ^ e2) * (p2 * p2)) * sigma 1 (p3 ^ e3) := hmul
        _ = S * (81 * (p2 * p2)) := by ring
    have haL := Nat.mul_le_mul_left a hL
    have heq' : a * (S * (81 * (p2 * p2))) = ((a + b) * (81 * (p2 * p2))) * P := by
      calc a * (S * (81 * (p2 * p2))) = (a * S) * (81 * (p2 * p2)) := by ring
        _ = ((a + b) * P) * (81 * (p2 * p2)) := by rw [heq_norm]
        _ = ((a + b) * (81 * (p2 * p2))) * P := by ring
    rw [heq'] at haL
    have heqP : a * (121 * (p2 * p2 + p2 + 1) * P) =
        (a * (121 * (p2 * p2 + p2 + 1))) * P := by ring
    rw [heqP] at haL
    have hle := Nat.le_of_mul_le_mul_right haL hP
    dsimp only [a, b] at hle
    rcases htail with ⟨hp2_eq, hp3_ge⟩ | ⟨hp2_eq, hp3_ge⟩
    · obtain ⟨k, hp3_eq⟩ : ∃ k, p3 = k + 129 := ⟨p3 - 129, by omega⟩
      rw [hp2_eq, hp3_eq] at hle
      have hk1 : k + 129 - 1 = k + 128 := by omega
      rw [hk1] at hle
      omega
    · obtain ⟨k, hp3_eq⟩ : ∃ k, p3 = k + 44 := ⟨p3 - 44, by omega⟩
      rw [hp2_eq, hp3_eq] at hle
      have hk1 : k + 44 - 1 = k + 43 := by omega
      rw [hk1] at hle
      omega
  · have he1_2 : e1 = 2 := by omega
    rw [he1_2] at heq_norm
    have hs3 : sigma 1 (3 ^ 2) = 13 := by
      rw [sigma_one_apply_prime_pow Nat.prime_three]
      decide
    rw [hs3] at heq_norm
    have u2 := upper_geom_lt (e := e2) hp2
    have u3 := upper_geom_lt (e := e3) hp3
    have umul := Nat.mul_lt_mul'' u2 u3
    set a := 3 * p2 * p3
    set b := (3 - 1) * (p2 - 1) * (p3 - 1)
    have ha13 : 0 < a * 13 := by
      have := hp2.pos; have := hp3.pos; positivity
    have hlt1 := Nat.mul_lt_mul_of_pos_left umul ha13
    have hrewL : a * 13 * ((sigma 1 (p2 ^ e2) * (p2 - 1)) * (sigma 1 (p3 ^ e3) * (p3 - 1))) =
        ((a + b) * (9 * (p2 - 1) * (p3 - 1))) * (p2 ^ e2 * p3 ^ e3) := by
      calc a * 13 * ((sigma 1 (p2 ^ e2) * (p2 - 1)) * (sigma 1 (p3 ^ e3) * (p3 - 1)))
          = (a * (13 * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3))) * ((p2 - 1) * (p3 - 1)) := by ring
        _ = ((a + b) * (3 ^ 2 * p2 ^ e2 * p3 ^ e3)) * ((p2 - 1) * (p3 - 1)) := by rw [heq_norm]
        _ = ((a + b) * (9 * (p2 - 1) * (p3 - 1))) * (p2 ^ e2 * p3 ^ e3) := by ring
    have hrewR : a * 13 * ((p2 * p2 ^ e2) * (p3 * p3 ^ e3)) =
        (a * (13 * p2 * p3)) * (p2 ^ e2 * p3 ^ e3) := by ring
    rw [hrewL, hrewR] at hlt1
    have hlt2 := Nat.lt_of_mul_lt_mul_right hlt1
    dsimp only [a, b] at hlt2
    rcases htail with ⟨hp2_eq, hp3_ge⟩ | ⟨hp2_eq, hp3_ge⟩
    · obtain ⟨k, hp3_eq⟩ : ∃ k, p3 = k + 129 := ⟨p3 - 129, by omega⟩
      rw [hp2_eq, hp3_eq] at hlt2
      have hk1 : k + 129 - 1 = k + 128 := by omega
      rw [hk1] at hlt2
      norm_num at hlt2
      nlinarith
    · obtain ⟨k, hp3_eq⟩ : ∃ k, p3 = k + 44 := ⟨p3 - 44, by omega⟩
      rw [hp2_eq, hp3_eq] at hlt2
      have hk1 : k + 44 - 1 = k + 43 := by omega
      rw [hk1] at hlt2
      norm_num at hlt2
      nlinarith

private lemma ratio_step {q p : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (q - 1) * p ≤ q * (p - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, p = r + s + 1 := ⟨p - (r + 1), by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

private lemma ratio_contra3 {p1 p2 p3 q1 q2 q3 : ℕ}
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hq3 : 1 ≤ q3)
    (hp1 : q1 ≤ p1) (hp2 : q2 ≤ p2) (hp3 : q3 ≤ p3)
    (hc : 13 * (q1 * q2 * q3) ≤ 21 * ((q1 - 1) * (q2 - 1) * (q3 - 1)))
    (hup : ((p1 - 1) * (p2 - 1) * (p3 - 1)) *
        (p1 * p2 * p3 + (p1 - 1) * (p2 - 1) * (p3 - 1)) <
      (p1 * p2 * p3) * (p1 * p2 * p3)) : False := by
  set a := p1 * p2 * p3
  set b := (p1 - 1) * (p2 - 1) * (p3 - 1)
  set Q := q1 * q2 * q3
  set R := (q1 - 1) * (q2 - 1) * (q3 - 1)
  have hQ : 0 < Q := by positivity
  have ha : 0 < a := lt_of_lt_of_le hQ (mul3_le hp1 hp2 hp3)
  have hm := mul3_le (ratio_step hq1 hp1) (ratio_step hq2 hp2) (ratio_step hq3 hp3)
  have hRa : R * a ≤ Q * b := by
    calc R * a = ((q1 - 1) * p1) * ((q2 - 1) * p2) * ((q3 - 1) * p3) := by ring
      _ ≤ (q1 * (p1 - 1)) * (q2 * (p2 - 1)) * (q3 * (p3 - 1)) := hm
      _ = Q * b := by ring
  have h13 : 13 * Q * a ≤ 21 * Q * b := by
    calc 13 * Q * a = (13 * Q) * a := by ring
      _ ≤ (21 * R) * a := Nat.mul_le_mul_right a hc
      _ = 21 * (R * a) := by ring
      _ ≤ 21 * (Q * b) := Nat.mul_le_mul_left 21 hRa
      _ = 21 * Q * b := by ring
  have h13' : 13 * a ≤ 21 * b := by
    have : Q * (13 * a) ≤ Q * (21 * b) := by linarith
    exact Nat.le_of_mul_le_mul_left this hQ
  nlinarith [Nat.mul_le_mul h13' h13', Nat.mul_le_mul_left a h13', Nat.mul_pos ha ha]

end OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro u hodd hsq hcard h3 h5 h7 _ hup hlow
  have hu0 : u ≠ 0 := by rintro rfl; simp at hodd
  have hlen : u.primeFactors.sort.length = 3 := by rw [Finset.length_sort, hcard]
  match hsort : u.primeFactors.sort with
  | [p1, p2, p3] =>
    have hlt : p1 < p2 ∧ p2 < p3 := by
      have hp := u.primeFactors.pairwise_sort (· ≤ ·)
      have hnd := u.primeFactors.sort_nodup (· ≤ ·)
      rw [hsort] at hp hnd
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.nodup_cons] at hp hnd
      omega
    rcases hlt with ⟨h12, h23⟩
    have mem_pf : ∀ p, p ∈ [p1, p2, p3] → p ∈ u.primeFactors := by
      intro p hmem
      exact (u.primeFactors.mem_sort (· ≤ ·)).mp (by rw [hsort]; exact hmem)
    have hp1 : p1.Prime := Nat.prime_of_mem_primeFactors (mem_pf p1 (by simp))
    have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors (mem_pf p2 (by simp))
    have hp3 : p3.Prime := Nat.prime_of_mem_primeFactors (mem_pf p3 (by simp))
    have hd1 := Nat.dvd_of_mem_primeFactors (mem_pf p1 (by simp))
    have hd2 := Nat.dvd_of_mem_primeFactors (mem_pf p2 (by simp))
    have hd3 := Nat.dvd_of_mem_primeFactors (mem_pf p3 (by simp))
    have hp1_eq : p1 = 3 := by
      have hp1_ne2 : p1 ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd1)
      have hp1_ge3 : 3 ≤ p1 := by have := hp1.two_le; omega
      have h3mem : 3 ∈ [p1, p2, p3] := by
        rw [← hsort]
        exact (u.primeFactors.mem_sort (· ≤ ·)).mpr
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hu0⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3mem
      omega
    subst hp1_eq
    rw [OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1.prod_of_sort3 hsort (fun p => p - 1),
      OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1.prod_of_sort3 hsort (fun p => p)] at hup hlow
    rw [OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1.prod_of_sort3 hsort
      (fun p => p * p + p + 1)] at hlow
    have hp2_ge11 : 11 ≤ p2 := by
      have : p2 ≠ 4 := by rintro rfl; exact absurd hp2 (by norm_num)
      have : p2 ≠ 5 := by rintro rfl; exact h5 hd2
      have : p2 ≠ 6 := by rintro rfl; exact absurd hp2 (by norm_num)
      have : p2 ≠ 7 := by rintro rfl; exact h7 hd2
      have : p2 ≠ 8 := by rintro rfl; exact absurd hp2 (by norm_num)
      have : p2 ≠ 9 := by rintro rfl; exact absurd hp2 (by norm_num)
      have : p2 ≠ 10 := by rintro rfl; exact absurd hp2 (by norm_num)
      omega
    have hp2_cases : p2 = 11 ∨ p2 = 13 ∨ p2 = 17 ∨ p2 = 19 ∨ p2 = 23 := by
      by_contra hnot
      have hp2_29 : 29 ≤ p2 := by
        by_contra hlt29
        have hm := List.all_eq_true.mp
          OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1.no_other_prime_lt_29
          p2 (List.mem_range.mpr (by omega))
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at hm
        rcases hm with (hnp | hlt11) | hsmall
        · exact hnp hp2
        · omega
        · exact hnot hsmall
      have hp3_31 : 31 ≤ p3 := by
        have : p3 ≠ 30 := by rintro rfl; exact absurd hp3 (by norm_num)
        omega
      exact OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1.ratio_contra3
        (by norm_num) (by norm_num) (by norm_num)
        (le_refl 3) hp2_29 hp3_31 (by norm_num) hup
    have check_fin : p2 = 11 ∧ p3 ≤ 128 ∨ p2 = 17 ∧ p3 ≤ 66 ∨
        p2 = 19 ∧ p3 ≤ 46 ∨ p2 = 23 ∧ p3 ≤ 32 → sigma 1 u ≠ u + u.totient := by
      intro hbound
      have hcp := OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1.checkPair_of_le p2 p3 hbound h23
      have hp3_2 : p3 % 2 ≠ 0 := by
        intro hm
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp3).mp (Nat.dvd_of_mod_eq_zero hm)
        omega
      have hp3_5 : p3 % 5 ≠ 0 := by
        intro hm
        exact h5 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hd3)
      have hskip : (p3 ≤ p2 || p3 % 2 == 0 || p3 % 5 == 0) = false := by
        simp [Bool.or_eq_false_iff, Nat.not_le_of_gt h23, hp3_2, hp3_5]
      dsimp only [OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1.checkPair] at hcp
      rw [hskip] at hcp
      simp only [Bool.false_eq_true, ↓reduceIte] at hcp
      have hcond : (2 * (p2 - 1) * (p3 - 1) *
          (3 * p2 * p3 + 2 * (p2 - 1) * (p3 - 1)) < 3 * p2 * p3 * (3 * p2 * p3) &&
          13 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) ≤
          3 * p2 * p3 * (3 * p2 * p3 + 2 * (p2 - 1) * (p3 - 1))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        norm_num at hup hlow
        constructor
        · convert hup using 1
        · convert hlow using 1
      have helim : OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1.elimSupport 3 p2 p3 = true := by
        simpa [hcond] using hcp
      exact OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1.elimSupport_sound hu0 hsort hsq helim
    rcases hp2_cases with rfl | rfl | rfl | rfl | rfl
    · by_cases h128 : p3 ≤ 128
      · exact check_fin (Or.inl ⟨rfl, h128⟩)
      · exact OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1.tail_11_13_sound
          hu0 hsort hsq (Or.inl ⟨rfl, by omega⟩)
    · have h44 : 44 ≤ p3 := by
        by_contra hlt
        obtain ⟨k, rfl⟩ : ∃ k, p3 = k + 1 := ⟨p3 - 1, by omega⟩
        have hk : k ≤ 42 := by omega
        have hk2 : k * k ≤ 42 * k := Nat.mul_le_mul_right k hk
        simp only [Nat.add_sub_cancel] at hlow
        norm_num at hlow
        nlinarith
      exact OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H1.tail_11_13_sound
        hu0 hsort hsq (Or.inr ⟨rfl, h44⟩)
    · have h66 : p3 ≤ 66 := by
        by_contra hgt
        obtain ⟨k, rfl⟩ : ∃ k, p3 = k + 67 := ⟨p3 - 67, by omega⟩
        have hk1 : k + 67 - 1 = k + 66 := by omega
        rw [hk1] at hup
        norm_num at hup
        nlinarith
      exact check_fin (Or.inr (Or.inl ⟨rfl, h66⟩))
    · have h46 : p3 ≤ 46 := by
        by_contra hgt
        obtain ⟨k, rfl⟩ : ∃ k, p3 = k + 47 := ⟨p3 - 47, by omega⟩
        have hk1 : k + 47 - 1 = k + 46 := by omega
        rw [hk1] at hup
        norm_num at hup
        nlinarith
      exact check_fin (Or.inr (Or.inr (Or.inl ⟨rfl, h46⟩)))
    · have h32 : p3 ≤ 32 := by
        by_contra hgt
        obtain ⟨k, rfl⟩ : ∃ k, p3 = k + 33 := ⟨p3 - 33, by omega⟩
        have hk1 : k + 33 - 1 = k + 32 := by omega
        rw [hk1] at hup
        norm_num at hup
        nlinarith
      exact check_fin (Or.inr (Or.inr (Or.inr ⟨rfl, h32⟩)))
  | [] => rw [hsort] at hlen; simp at hlen
  | [_] => rw [hsort] at hlen; simp at hlen
  | [_, _] => rw [hsort] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ => rw [hsort] at hlen; simp at hlen
