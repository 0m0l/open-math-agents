import OMAReductions.R_OeisA38552_mod_24_of_isA038552_R1_H3_R1

/-!
# Reduction of `OeisA38552.mod_24_of_isA038552.R1.H3.R1.H1`

Analyzes the coprime odd sum-product equation `u + v = 2 ^ (h + 2)`, `u * v = k * d ^ 2`
with `Squarefree k`, `k % 8 = 7`, `Odd u`, `Odd v`, `u.Coprime v`:
1. Proves the sharp AM-GM upper bound `u * v ≤ 4 ^ (h + 1) - 1` and hence `k ≤ 4 ^ (h + 1) - 1`.
2. Eliminates `h = 0` unconditionally (`k ≤ 3` contradicts `k % 8 = 7`).
3. Completely classifies `h = 1` (`k ∈ {7, 15}`) and `h = 2` (`k ∈ {7, 15, 39, 55}`).
4. For all `h ≥ 1`, proves the exact coprime squarefree-square factorization
   `u = k1 * d1 ^ 2`, `v = k2 * d2 ^ 2`, `k = k1 * k2`, `d = d1 * d2`,
   with `k1.Coprime k2`, `k1 % 2 = 1`, `k2 % 2 = 1`, and `(k1 + k2) % 8 = 0`.
5. Splits `h ≥ 3` cleanly into the unsplit case (`k1 = 1 ∨ k2 = 1`, giving `a^2 + k * b^2 = 2^(h+2)`)
   and the composite split case (`1 < k1 ∧ 1 < k2`).
-/

namespace OMA.R_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1

open OeisA38552

private theorem nat_pow_two (a : Nat) : a ^ 2 = a * a := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem two_pow_ge_four (h : Nat) : 4 ≤ 2 ^ (h + 2) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [show h + 1 + 2 = (h + 2) + 1 by omega, Nat.pow_succ]
    omega

private theorem pow2_sq_eq_pow4 (h : Nat) : (2 ^ (h + 2)) ^ 2 = 4 * 4 ^ (h + 1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    have h1 : 2 ^ (h + 1 + 2) = 2 * 2 ^ (h + 2) := by
      rw [show h + 1 + 2 = (h + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have h2 : 4 ^ (h + 1 + 1) = 4 * 4 ^ (h + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1, h2, nat_pow_two]
    rw [nat_pow_two] at ih
    have h3 : (2 * 2 ^ (h + 2)) * (2 * 2 ^ (h + 2)) = 4 * (2 ^ (h + 2) * 2 ^ (h + 2)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ (h + 2)) 2 (2 ^ (h + 2)), ← Nat.mul_assoc]
    rw [h3, ih]

private theorem am_gm_bound {h u v : Nat} (hu : Odd u) (hv : Odd v)
    (hcop : u.Coprime v) (hsum : u + v = 2 ^ (h + 2)) :
    u * v ≤ 4 ^ (h + 1) - 1 := by
  rcases hu with ⟨ju, hju⟩
  rcases hv with ⟨jv, hjv⟩
  have hge4 : 4 ≤ 2 ^ (h + 2) := two_pow_ge_four h
  have hne : u ≠ v := by
    intro heq
    have hgcd : Nat.gcd u v = u := by rw [heq, Nat.gcd_self]
    have hu1 : u = 1 := by
      unfold Nat.Coprime at hcop
      omega
    omega
  have hdiff : 4 ≤ (u + v) * (u + v) - 4 * (u * v) := by
    by_cases hle : u ≤ v
    · have hlt : u + 2 ≤ v := by omega
      let t := v - u
      have hv_eq : v = u + t := by omega
      have ht2 : 2 ≤ t := by omega
      have hid : (u + v) * (u + v) = 4 * (u * v) + t * t := by
        rw [hv_eq]
        have h1 : (u + (u + t)) * (u + (u + t)) = (2 * u + t) * (2 * u + t) := by
          have : u + (u + t) = 2 * u + t := by omega
          rw [this]
        rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have h2 : (2 * u) * (2 * u) = 4 * (u * u) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm u 2 u, ← Nat.mul_assoc]
        have h3 : (2 * u) * t = 2 * (u * t) := Nat.mul_assoc 2 u t
        have h4 : t * (2 * u) = 2 * (u * t) := by rw [Nat.mul_comm, Nat.mul_assoc]
        have h5 : 4 * (u * (u + t)) = 4 * (u * u) + 4 * (u * t) := by
          rw [Nat.mul_add, Nat.mul_add]
        rw [h2, h3, h4, h5]
        omega
      have ht2sq : 4 ≤ t * t := Nat.mul_le_mul ht2 ht2
      omega
    · have hlt : v + 2 ≤ u := by omega
      let t := u - v
      have hu_eq : u = v + t := by omega
      have ht2 : 2 ≤ t := by omega
      have hid : (u + v) * (u + v) = 4 * (u * v) + t * t := by
        rw [hu_eq]
        have h1 : (v + t + v) * (v + t + v) = (2 * v + t) * (2 * v + t) := by
          have : v + t + v = 2 * v + t := by omega
          rw [this]
        rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have h2 : (2 * v) * (2 * v) = 4 * (v * v) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm v 2 v, ← Nat.mul_assoc]
        have h3 : (2 * v) * t = 2 * (v * t) := Nat.mul_assoc 2 v t
        have h4 : t * (2 * v) = 2 * (v * t) := by rw [Nat.mul_comm, Nat.mul_assoc]
        have h5 : 4 * ((v + t) * v) = 4 * (v * v) + 4 * (v * t) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm t v]
        rw [h2, h3, h4, h5]
        omega
      have ht2sq : 4 ≤ t * t := Nat.mul_le_mul ht2 ht2
      omega
  have hsq : (u + v) * (u + v) = 4 * 4 ^ (h + 1) := by
    rw [hsum, ← nat_pow_two, pow2_sq_eq_pow4]
  have h4pos : 1 ≤ 4 ^ (h + 1) := by
    induction h with
    | zero => decide
    | succ h ih => rw [Nat.pow_succ]; omega
  omega

private theorem k_le_bound {h k u v d : Nat} (hu : Odd u) (hv : Odd v)
    (hcop : u.Coprime v) (hsum : u + v = 2 ^ (h + 2)) (hprod : u * v = k * d ^ 2) :
    k ≤ 4 ^ (h + 1) - 1 := by
  have huv := am_gm_bound hu hv hcop hsum
  rcases hu with ⟨ju, hju⟩
  rcases hv with ⟨jv, hjv⟩
  have huv_pos : 0 < u * v := by
    rw [hju, hjv]
    exact Nat.mul_pos (by omega) (by omega)
  have hd_pos : 1 ≤ d := by
    by_cases hd0 : d = 0
    · rw [hd0, nat_pow_two] at hprod; simp at hprod; omega
    · omega
  have hd2 : 1 ≤ d ^ 2 := by
    rw [nat_pow_two]; exact Nat.mul_le_mul hd_pos hd_pos
  have hk_le : k ≤ k * d ^ 2 := Nat.le_mul_of_pos_right k hd2
  omega

private theorem h1_classify {k u v d : Nat} (hk8 : k % 8 = 7) (hu : Odd u) (hv : Odd v)
    (hcop : u.Coprime v) (hsum : u + v = 2 ^ (1 + 2)) (hprod : u * v = k * d ^ 2) :
    k = 7 ∨ k = 15 := by
  have hkb : k ≤ 4 ^ (1 + 1) - 1 := k_le_bound hu hv hcop hsum hprod
  have h15 : 4 ^ (1 + 1) - 1 = 15 := by decide
  omega

private theorem h2_classify {k u v d : Nat} (hsq : Squarefree k) (hk8 : k % 8 = 7)
    (hu : Odd u) (hv : Odd v) (_hcop : u.Coprime v)
    (hsum : u + v = 2 ^ (2 + 2)) (hprod : u * v = k * d ^ 2) :
    k = 7 ∨ k = 15 ∨ k = 39 ∨ k = 55 := by
  rcases hu with ⟨ju, hju⟩
  rcases hv with ⟨jv, hjv⟩
  have h16 : 2 ^ (2 + 2) = 16 := by decide
  rw [h16] at hsum
  have hcases : u * v = 15 ∨ u * v = 39 ∨ u * v = 55 ∨ u * v = 63 := by
    have : ju = 0 ∨ ju = 1 ∨ ju = 2 ∨ ju = 3 ∨ ju = 4 ∨ ju = 5 ∨ ju = 6 ∨ ju = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;>
      (rw [h] at hju; have hv' : v = 16 - u := (by omega); rw [hv', hju]; decide)
  have hd_le : d ≤ 8 := by
    by_cases hgt : 9 ≤ d
    · have : 81 ≤ d ^ 2 := by rw [nat_pow_two]; exact Nat.mul_le_mul hgt hgt
      have hk7 : 7 ≤ k := by omega
      have : 7 * 81 ≤ k * d ^ 2 := Nat.mul_le_mul hk7 this
      omega
    · omega
  have hnsq9 : ¬ 3 * 3 ∣ k := by
    intro h9
    have : 3 = 1 := Nat.isUnit_iff.mp (hsq 3 h9)
    omega
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hd_cases with hd | hd | hd | hd | hd | hd | hd | hd | hd <;>
    (subst hd; rw [nat_pow_two] at hprod; rcases hcases with huv | huv | huv | huv <;> omega)

private theorem coprime_split {k u v d : Nat} (hu : Odd u) (hv : Odd v)
    (hcop : u.Coprime v) (hprod : u * v = k * d ^ 2) :
    ∃ k1 k2 d1 d2 : Nat,
      k1 * k2 = k ∧ d1 * d2 = d ∧ k1.Coprime k2 ∧ d1.Coprime d2 ∧
      u = k1 * d1 ^ 2 ∧ v = k2 * d2 ^ 2 ∧
      k1 % 2 = 1 ∧ k2 % 2 = 1 ∧ d1 % 2 = 1 ∧ d2 % 2 = 1 := by
  let d1 := Nat.gcd u d
  let d2 := Nat.gcd v d
  have hd1u : d1 ∣ u := Nat.gcd_dvd_left u d
  have hd1d : d1 ∣ d := Nat.gcd_dvd_right u d
  have hd2v : d2 ∣ v := Nat.gcd_dvd_left v d
  have hd2d : d2 ∣ d := Nat.gcd_dvd_right v d
  have hd1_cop_v : d1.Coprime v := Nat.Coprime.coprime_dvd_left hd1u hcop
  have hd2_cop_u : d2.Coprime u := Nat.Coprime.coprime_dvd_left hd2v hcop.symm
  have hd1_cop_d2 : d1.Coprime d2 := Nat.Coprime.coprime_dvd_right hd2v hd1_cop_v
  have hd1sq_dvd_u : d1 ^ 2 ∣ u := by
    have hcop2 : (d1 ^ 2).Coprime v := Nat.Coprime.pow_left 2 hd1_cop_v
    have hdvd : d1 ^ 2 ∣ u * v := by
      rw [hprod]
      have hsq : d1 ^ 2 ∣ d ^ 2 := by
        rcases hd1d with ⟨q, hq⟩
        refine ⟨q ^ 2, ?_⟩
        rw [hq, nat_pow_two, nat_pow_two, nat_pow_two]
        rw [Nat.mul_assoc, Nat.mul_left_comm q d1 q, ← Nat.mul_assoc]
      exact Nat.dvd_mul_left_of_dvd hsq k
    exact hcop2.dvd_of_dvd_mul_right hdvd
  have hd2sq_dvd_v : d2 ^ 2 ∣ v := by
    have hcop2 : (d2 ^ 2).Coprime u := Nat.Coprime.pow_left 2 hd2_cop_u
    have hdvd : d2 ^ 2 ∣ v * u := by
      rw [Nat.mul_comm, hprod]
      have hsq : d2 ^ 2 ∣ d ^ 2 := by
        rcases hd2d with ⟨q, hq⟩
        refine ⟨q ^ 2, ?_⟩
        rw [hq, nat_pow_two, nat_pow_two, nat_pow_two]
        rw [Nat.mul_assoc, Nat.mul_left_comm q d2 q, ← Nat.mul_assoc]
      exact Nat.dvd_mul_left_of_dvd hsq k
    exact hcop2.dvd_of_dvd_mul_right hdvd
  have hd12_dvd_d : d1 * d2 ∣ d := hd1_cop_d2.mul_dvd_of_dvd_of_dvd hd1d hd2d
  rcases hd1sq_dvd_u with ⟨k1, hk1⟩
  rcases hd2sq_dvd_v with ⟨k2, hk2⟩
  rcases hd12_dvd_d with ⟨r, hr⟩
  have hu_eq : u = k1 * d1 ^ 2 := by rw [hk1, Nat.mul_comm]
  have hv_eq : v = k2 * d2 ^ 2 := by rw [hk2, Nat.mul_comm]
  rcases hu with ⟨ju, hju⟩
  rcases hv with ⟨jv, hjv⟩
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by omega
  have hd1_pos : 0 < d1 := by
    by_cases h0 : d1 = 0
    · rw [h0, nat_pow_two] at hu_eq; simp at hu_eq; omega
    · omega
  have hd2_pos : 0 < d2 := by
    by_cases h0 : d2 = 0
    · rw [h0, nat_pow_two] at hv_eq; simp at hv_eq; omega
    · omega
  have hd12sq_pos : 0 < d1 ^ 2 * d2 ^ 2 := by
    rw [nat_pow_two, nat_pow_two]
    exact Nat.mul_pos (Nat.mul_pos hd1_pos hd1_pos) (Nat.mul_pos hd2_pos hd2_pos)
  have hk1k2 : k1 * k2 = k * r ^ 2 := by
    have hmul : (k1 * k2) * (d1 ^ 2 * d2 ^ 2) = (k * r ^ 2) * (d1 ^ 2 * d2 ^ 2) := by
      have lhs : (k1 * k2) * (d1 ^ 2 * d2 ^ 2) = u * v := by
        rw [hu_eq, hv_eq]
        rw [Nat.mul_assoc, Nat.mul_left_comm k2 (d1 ^ 2) (d2 ^ 2), ← Nat.mul_assoc,
            Nat.mul_assoc k1 (d1 ^ 2) (k2 * d2 ^ 2)]
      have rhs : (k * r ^ 2) * (d1 ^ 2 * d2 ^ 2) = k * d ^ 2 := by
        rw [hr, nat_pow_two, nat_pow_two, nat_pow_two, nat_pow_two]
        have hsq : (d1 * d2 * r) * (d1 * d2 * r) = (r * r) * ((d1 * d1) * (d2 * d2)) := by
          have h1 : (d1 * d2) * (d1 * d2) = (d1 * d1) * (d2 * d2) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm d2 d1 d2, ← Nat.mul_assoc]
          have h2 : (d1 * d2 * r) * (d1 * d2 * r) = ((d1 * d2) * (d1 * d2)) * (r * r) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm r (d1 * d2) r, ← Nat.mul_assoc]
          rw [h2, h1, Nat.mul_comm]
        rw [hsq, Nat.mul_assoc k (r * r)]
      rw [lhs, rhs, hprod]
    exact Nat.eq_of_mul_eq_mul_right hd12sq_pos hmul
  have hr_cop_k1 : r.Coprime k1 := by
    unfold Nat.Coprime
    let g := Nat.gcd r k1
    have hgr : g ∣ r := Nat.gcd_dvd_left r k1
    have hgk1 : g ∣ k1 := Nat.gcd_dvd_right r k1
    have hgd1_u : g * d1 ∣ u := by
      rw [hu_eq, nat_pow_two]
      rcases hgk1 with ⟨q, hq⟩
      refine ⟨q * d1, ?_⟩
      rw [hq, Nat.mul_assoc, Nat.mul_left_comm q d1 d1, ← Nat.mul_assoc, Nat.mul_assoc g d1]
    have hgd1_d : g * d1 ∣ d := by
      rw [hr]
      rcases hgr with ⟨q, hq⟩
      refine ⟨d2 * q, ?_⟩
      rw [hq, Nat.mul_assoc, Nat.mul_left_comm d2 g q, ← Nat.mul_assoc,
          Nat.mul_comm d1 g, Nat.mul_assoc]
    have hgd1_d1 : g * d1 ∣ d1 := Nat.dvd_gcd hgd1_u hgd1_d
    have hle : g * d1 ≤ d1 := Nat.le_of_dvd hd1_pos hgd1_d1
    have hg_pos : 0 < g := by
      by_cases hg0 : g = 0
      · have h0 : 0 ∣ k1 := hg0 ▸ hgk1
        rcases h0 with ⟨q, hq⟩
        simp at hq
        rw [hq] at hu_eq; simp at hu_eq; omega
      · omega
    have hg1 : g ≤ 1 := by
      by_cases hg2 : 2 ≤ g
      · have : 2 * d1 ≤ g * d1 := Nat.mul_le_mul_right d1 hg2
        omega
      · omega
    omega
  have hr_cop_k2 : r.Coprime k2 := by
    unfold Nat.Coprime
    let g := Nat.gcd r k2
    have hgr : g ∣ r := Nat.gcd_dvd_left r k2
    have hgk2 : g ∣ k2 := Nat.gcd_dvd_right r k2
    have hgd2_v : g * d2 ∣ v := by
      rw [hv_eq, nat_pow_two]
      rcases hgk2 with ⟨q, hq⟩
      refine ⟨q * d2, ?_⟩
      rw [hq, Nat.mul_assoc, Nat.mul_left_comm q d2 d2, ← Nat.mul_assoc, Nat.mul_assoc g d2]
    have hgd2_d : g * d2 ∣ d := by
      rw [hr]
      rcases hgr with ⟨q, hq⟩
      refine ⟨d1 * q, ?_⟩
      rw [hq, Nat.mul_assoc, Nat.mul_left_comm d2 g q, ← Nat.mul_assoc,
          Nat.mul_comm d1 g, Nat.mul_assoc, Nat.mul_left_comm d1 d2 q, ← Nat.mul_assoc]
    have hgd2_d2 : g * d2 ∣ d2 := Nat.dvd_gcd hgd2_v hgd2_d
    have hle : g * d2 ≤ d2 := Nat.le_of_dvd hd2_pos hgd2_d2
    have hg_pos : 0 < g := by
      by_cases hg0 : g = 0
      · have h0 : 0 ∣ k2 := hg0 ▸ hgk2
        rcases h0 with ⟨q, hq⟩
        simp at hq
        rw [hq] at hv_eq; simp at hv_eq; omega
      · omega
    have hg1 : g ≤ 1 := by
      by_cases hg2 : 2 ≤ g
      · have : 2 * d2 ≤ g * d2 := Nat.mul_le_mul_right d2 hg2
        omega
      · omega
    omega
  have hr1 : r = 1 := by
    have hcop_prod : r.Coprime (k1 * k2) := Nat.Coprime.mul_right hr_cop_k1 hr_cop_k2
    have hdvd_r : r ∣ k1 * k2 := by
      rw [hk1k2, nat_pow_two]
      exact ⟨k * r, Nat.mul_left_comm k r r⟩
    have hr_dvd_1 : r ∣ 1 := by
      have hg : Nat.gcd r (k1 * k2) = r := Nat.gcd_eq_left hdvd_r
      unfold Nat.Coprime at hcop_prod
      rw [hg] at hcop_prod
      simpa [hcop_prod]
    exact Nat.eq_one_of_dvd_one hr_dvd_1
  subst hr1
  simp at hk1k2 hr
  have hk1_cop_k2 : k1.Coprime k2 := by
    have hk1u : k1 ∣ u := ⟨d1 ^ 2, hu_eq⟩
    have hk2v : k2 ∣ v := ⟨d2 ^ 2, hv_eq⟩
    exact Nat.Coprime.coprime_dvd_left hk1u (Nat.Coprime.coprime_dvd_right hk2v hcop)
  have hodd_of_dvd : ∀ a b : Nat, a ∣ b → b % 2 = 1 → a % 2 = 1 := by
    intro a b hab hb
    rcases hab with ⟨q, hq⟩
    have h1 : (a * q) % 2 = 1 := hq ▸ hb
    rw [Nat.mul_mod] at h1
    by_cases ha0 : a % 2 = 0
    · simp [ha0] at h1
    · omega
  have hu1 : u % 2 = 1 := by omega
  have hv1 : v % 2 = 1 := by omega
  refine ⟨k1, k2, d1, d2, hk1k2, hr.symm, hk1_cop_k2, hd1_cop_d2, hu_eq, hv_eq, ?_, ?_, ?_, ?_⟩
  · exact hodd_of_dvd k1 u ⟨d1 ^ 2, hu_eq⟩ hu1
  · exact hodd_of_dvd k2 v ⟨d2 ^ 2, hv_eq⟩ hv1
  · exact hodd_of_dvd d1 u hd1u hu1
  · exact hodd_of_dvd d2 v hd2v hv1

private theorem odd_sq_mod8 {a : Nat} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  have hm : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rw [nat_pow_two, Nat.mul_mod]
  rcases hm with h | h | h | h <;> simp [h]

private theorem pow2_mod8 {h : Nat} (hh : 1 ≤ h) : 2 ^ (h + 2) % 8 = 0 := by
  have heq : h + 2 = (h - 1) + 3 := by omega
  rw [heq, Nat.pow_add]
  have h8 : 2 ^ 3 = 8 := by decide
  rw [h8, Nat.mul_mod]
  simp

private theorem k1_add_k2_mod8 {h k1 k2 d1 d2 : Nat} (hh : 1 ≤ h)
    (hd1 : d1 % 2 = 1) (hd2 : d2 % 2 = 1)
    (hsum : k1 * d1 ^ 2 + k2 * d2 ^ 2 = 2 ^ (h + 2)) :
    (k1 + k2) % 8 = 0 := by
  have h1 := odd_sq_mod8 hd1
  have h2 := odd_sq_mod8 hd2
  have h0 := pow2_mod8 hh
  have hm : (k1 * d1 ^ 2 + k2 * d2 ^ 2) % 8 = 0 := hsum ▸ h0
  rw [Nat.add_mod, Nat.mul_mod k1, Nat.mul_mod k2, h1, h2] at hm
  simp at hm
  exact hm

/-- Finite small-`h` base cases (`h = 1` and `h = 2`): 6 concrete class-number values. -/
def H1 : Prop :=
  (HasClassNumber 7 2 → ∃ m > 7, Squarefree m ∧ HasClassNumber m 2) ∧
  (HasClassNumber 15 2 → ∃ m > 15, Squarefree m ∧ HasClassNumber m 2) ∧
  (HasClassNumber 7 4 → ∃ m > 7, Squarefree m ∧ HasClassNumber m 4) ∧
  (HasClassNumber 15 4 → ∃ m > 15, Squarefree m ∧ HasClassNumber m 4) ∧
  (HasClassNumber 39 4 → ∃ m > 39, Squarefree m ∧ HasClassNumber m 4) ∧
  (HasClassNumber 55 4 → ∃ m > 55, Squarefree m ∧ HasClassNumber m 4)

/-- Unsplit branch (`h ≥ 3`): `a ^ 2 + k * b ^ 2 = 2 ^ (h + 2)` with odd coprime `a, b` and `k ≤ 4 ^ (h + 1) - 1`. -/
def H2 : Prop :=
  ∀ h k a b : Nat, 3 ≤ h → Squarefree k → HasClassNumber k (2 * h) →
    k % 8 = 7 → k ≤ 4 ^ (h + 1) - 1 → a % 2 = 1 → b % 2 = 1 → a.Coprime b →
    a ^ 2 + k * b ^ 2 = 2 ^ (h + 2) →
    ∃ m > k, Squarefree m ∧ HasClassNumber m (2 * h)

/-- Composite split branch (`h ≥ 3`): `k = k1 * k2` with `1 < k1`, `1 < k2`, `k1.Coprime k2`,
    `(k1 + k2) % 8 = 0`, `k1 * d1 ^ 2 + k2 * d2 ^ 2 = 2 ^ (h + 2)`, and `k ≤ 4 ^ (h + 1) - 1`. -/
def H3 : Prop :=
  ∀ h k1 k2 d1 d2 : Nat, 3 ≤ h → 1 < k1 → 1 < k2 →
    Squarefree (k1 * k2) → HasClassNumber (k1 * k2) (2 * h) →
    (k1 * k2) % 8 = 7 → k1 * k2 ≤ 4 ^ (h + 1) - 1 →
    k1.Coprime k2 → d1.Coprime d2 →
    k1 % 2 = 1 → k2 % 2 = 1 → d1 % 2 = 1 → d2 % 2 = 1 →
    (k1 + k2) % 8 = 0 →
    k1 * d1 ^ 2 + k2 * d2 ^ 2 = 2 ^ (h + 2) →
    ∃ m > k1 * k2, Squarefree m ∧ HasClassNumber m (2 * h)

theorem main : H1 → H2 → H3 → OMA.R_OeisA38552_mod_24_of_isA038552_R1_H3_R1.H1 := by
  intro h1 h2 h3 h k u v d hsq hcn hk8 hu hv hcop hsum hprod
  by_cases hh0 : h = 0
  · subst hh0
    have hkb := k_le_bound hu hv hcop hsum hprod
    have h3' : 4 ^ (0 + 1) - 1 = 3 := by decide
    omega
  · by_cases hh1 : h = 1
    · subst hh1
      rcases h1_classify hk8 hu hv hcop hsum hprod with hk7 | hk15
      · subst hk7; exact h1.1 hcn
      · subst hk15; exact h1.2.1 hcn
    · by_cases hh2 : h = 2
      · subst hh2
        rcases h2_classify hsq hk8 hu hv hcop hsum hprod with hk7 | hk15 | hk39 | hk55
        · subst hk7; exact h1.2.2.1 hcn
        · subst hk15; exact h1.2.2.2.1 hcn
        · subst hk39; exact h1.2.2.2.2.1 hcn
        · subst hk55; exact h1.2.2.2.2.2 hcn
      · have hh3 : 3 ≤ h := by omega
        have hkb := k_le_bound hu hv hcop hsum hprod
        rcases coprime_split hu hv hcop hprod with
          ⟨k1, k2, d1, d2, hk12, _, hkcop, hdcop, hueq, hveq, hk1o, hk2o, hd1o, hd2o⟩
        have hsum' : k1 * d1 ^ 2 + k2 * d2 ^ 2 = 2 ^ (h + 2) := by
          rw [← hueq, ← hveq]; exact hsum
        have hk12_mod8 := k1_add_k2_mod8 (by omega) hd1o hd2o hsum'
        by_cases hk1_eq1 : k1 = 1
        · subst hk1_eq1
          simp at hk12 hsum'
          subst hk12
          exact h2 h k2 d1 d2 hh3 hsq hcn hk8 hkb hd1o hd2o hdcop hsum'
        · by_cases hk2_eq1 : k2 = 1
          · subst hk2_eq1
            simp at hk12 hsum'
            subst hk12
            have hsum'' : d2 ^ 2 + k1 * d1 ^ 2 = 2 ^ (h + 2) := by omega
            exact h2 h k1 d2 d1 hh3 hsq hcn hk8 hkb hd2o hd1o hdcop.symm hsum''
          · have hk1_gt1 : 1 < k1 := by omega
            have hk2_gt1 : 1 < k2 := by omega
            rw [← hk12] at hsq hcn hk8 hkb ⊢
            exact h3 h k1 k2 d1 d2 hh3 hk1_gt1 hk2_gt1 hsq hcn hk8 hkb
              hkcop hdcop hk1o hk2o hd1o hd2o hk12_mod8 hsum'

end OMA.R_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1
