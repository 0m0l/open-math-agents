import OMAReductions.R_oeis_a339247_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a339247

private def power : ℕ → ℕ → ZMod 549755813881
  | 0, _ => 1
  | k+1, e => power k (e/2) ^ 2 * 11 ^ (e%2)

private theorem power_eq (k e : ℕ) (h : e < 2^k) :
    power k e = 11 ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,power]
  | succ k ih =>
    rw [pow_succ] at h
    rw [power, ih _ (by omega), ← pow_mul, ← pow_add]
    congr 1
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem large : Nat.Prime 549755813881 := by
  apply lucas_primality _ 11
  · rw [← power_eq 40 _ (by decide)]
    decide +kernel
  intro q hq hd
  have hf : q ∣ Nat.factorial 109 := dvd_trans hd (by decide +kernel)
  have hu := (hq.dvd_factorial).mp hf
  have hl := hq.two_le
  have check : (List.range 110).all (fun j =>
      decide (2 ≤ j → j ∣ 549755813880 → power 40 (549755813880 / j) ≠ 1)) = true := by
    decide +kernel
  rw [← power_eq 40 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))]
  exact (of_decide_eq_true (List.all_eq_true.mp check q
    (List.mem_range.mpr (by omega)))) hl hd

private def witness : ℕ → ℕ
  | 17 => 16349
  | 23 => 977
  | 29 => 197
  | 41 => 173
  | 47 => 929
  | 53 => 149
  | 59 => 137
  | 71 => 881
  | 83 => 857
  | 89 => 3917
  | 101 => 821
  | 107 => 809
  | 113 => 797
  | 131 => 761
  | 137 => 3821
  | 149 => 3797
  | 167 => 3761
  | 173 => 677
  | 179 => 1048217
  | 191 => 641
  | 197 => 3701
  | 227 => 569
  | 233 => 557
  | 239 => 3617
  | 251 => 521
  | 257 => 3581
  | 263 => 1048049
  | 269 => 3557
  | 281 => 3533
  | 293 => 15797
  | _ => 0

private def primeCheck (v : ℕ) : Bool :=
  decide (2 ≤ v ∧ v < 1024^2 ∧ Nat.gcd v (Nat.factorial 1024) = 1)

private theorem sound {v : ℕ} (h : primeCheck v = true) : v.Prime := by
  unfold primeCheck at h
  obtain ⟨hl,hu,hg⟩ := of_decide_eq_true h
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) bad
  have hb : v.minFac ≤ 1024 := by
    by_contra hgt
    have := Nat.pow_le_pow_left (show 1024 ≤ v.minFac by omega) 2
    omega
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos hb)
  rw [hg, Nat.dvd_one] at hd
  exact hp.ne_one hd

private def valid (q : ℕ) : Bool :=
  let p := witness q
  decide (q < 13 ∨ ¬ q.Prime ∨ q % 3 = 1) ||
    ((if p ≤ 1024 then decide p.Prime else primeCheck p) &&
      decide (OMA.S_oeis_a339247.inv p = 2*q))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 301).all valid = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a339247_R1_H2_R1.H1 := by
  intro q hp hi hr h
  rcases h with rfl | lo
  · exact ⟨549755813881,large,by decide +kernel⟩
  have hc := List.all_eq_true.mp checked q (List.mem_range.mpr (by omega))
  simp only [valid,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    not_lt.mpr lo,hp,hr,not_true_eq_false,false_or] at hc
  refine ⟨witness q,?_,hc.2⟩
  have hh := hc.1
  split at hh
  · exact of_decide_eq_true hh
  · exact sound hh
