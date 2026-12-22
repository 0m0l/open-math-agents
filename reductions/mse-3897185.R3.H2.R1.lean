import OMAReductions.R_mse_3897185_R3
import Mathlib

-- Credit: @Falcury
-- The modular powering routine is adapted from the A033919 checker.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8d01f2ace7f3bbcc63a211e07a5b082dd621a217/reductions/oeis-a033919.R1.H1.R1.lean (via LTS Wiki)

namespace OMA.R_mse_3897185_R3_H2_R1

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, n, _ => 1 % n
  | fuel + 1, a, n, e =>
    if e = 0 then 1 % n else
      let half := powModAux fuel a n (e / 2)
      let square := half * half % n
      if e % 2 = 0 then square else square * a % n

private theorem powModAux_eq (a n : ℕ) : ∀ fuel e, e < 2 ^ fuel →
    powModAux fuel a n e = a ^ e % n := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst e
    rfl
  | succ fuel ih =>
    intro e he
    by_cases hz : e = 0
    · simp [hz, powModAux]
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ'] at he
      omega
    simp only [powModAux, if_neg hz, ih _ hhalf]
    have hsq : (a ^ (e / 2) % n * (a ^ (e / 2) % n)) % n = a ^ (2 * (e / 2)) % n := by
      rw [← Nat.mul_mod, ← pow_add, two_mul]
    rw [hsq]
    split_ifs with hparity
    · rw [show 2 * (e / 2) = e by omega]
    · rw [Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]


/-- A positive entry is a proper divisor. Zero invokes a base-two Fermat witness. -/
private def checkOne (n d : ℕ) : Bool :=
  let x := (n - 1) ^ n + n
  if d = 0 then decide (2 < x ∧ x - 1 < 2 ^ 4608 ∧
    powModAux 4608 2 x (x - 1) ≠ 1 % x)
  else decide (1 < d ∧ d < x ∧ x % d = 0)

private theorem checked {n d : ℕ} (h : checkOne n d = true) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  let x := (n - 1) ^ n + n
  unfold checkOne at h
  dsimp only at h
  split at h
  · obtain ⟨hl, hsize, hne⟩ := of_decide_eq_true h
    intro hp
    have hc : Nat.Coprime 2 x := (Nat.coprime_of_lt_prime (by decide) hl hp).symm
    rw [powModAux_eq _ _ _ _ hsize] at hne
    exact hne (Nat.ModEq.pow_card_sub_one_eq_one hp hc)
  · obtain ⟨hl, hu, hd⟩ := of_decide_eq_true h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) hl hu

private def row : ℕ → List ℕ
  | 0 => [5, 3, 7, 271, 3, 17, 11, 3, 13, 5, 3, 277, 17, 3, 11, 0]
  | 1 => [3, 41, 19, 3, 5, 7, 3, 1151, 29, 3, 31, 23, 3, 5, 67, 3]
  | 2 => [37, 73, 3, 271, 41, 3, 43, 7673, 3, 71, 47, 3, 7, 43, 3, 0]
  | 3 => [53, 3, 107, 96017, 3, 113, 59, 3, 53, 11, 3, 0, 5, 3, 67, 7]
  | 4 => [3, 137, 71, 3, 73, 5, 3, 43, 311, 3, 79, 13163, 3, 29, 59, 3]
  | 5 => [5, 13, 3, 19, 89, 3, 7, 17, 3, 5, 13, 3, 97, 11, 3, 13]
  | 6 => [101, 3, 103, 0, 3, 1033, 23, 3, 31, 7, 3, 7309, 113, 3, 179, 0]
  | 7 => [3, 227, 2213, 3, 11, 241, 3, 0, 5, 3, 127, 0, 3, 167, 131, 3]
  | 8 => [7, 5, 3, 127, 137, 3, 139, 0, 3, 281, 163, 3, 5, 17, 3, 2351]
  | 9 => [149, 3, 151, 7, 3, 5, 307, 3, 157, 313, 3, 0, 147401, 3, 163, 167]
  | 10 => [3, 0, 167, 3, 13, 337, 3, 11, 173, 3, 7, 11, 3, 353, 179, 3]
  | 11 => [23, 17, 3, 0, 5, 3, 0, 0, 3, 19, 191, 3, 193, 5, 3, 0]
  | 12 => [197, 3, 199, 263, 3, 401, 107, 3, 5, 109, 3, 11, 31, 3, 211, 0]
  | 13 => [3, 5, 787, 3, 7, 23, 3, 0, 229, 3, 197, 11, 3, 449, 11, 3]
  | 14 => [229, 103, 3, 101, 233, 3, 467, 7, 3, 89, 11, 3, 241, 13, 3, 1259]
  | 15 => [5, 3, 17, 23, 3, 0, 13, 3, 81047, 5, 3, 13, 257, 3, 7, 1451]
  | 16 => [3, 107, 83, 3, 5, 23, 3, 0, 17, 3, 17, 17333, 3, 5, 523, 3]
  | 17 => [17, 7, 3, 95773, 131, 3, 53, 0, 3, 11, 571, 3, 17, 67, 3, 0]
  | 18 => [47, 3, 11, 569, 3, 43, 2309, 3, 7, 71, 3, 0, 5, 3, 23, 157]
  | 19 => [3, 47, 311, 3, 29, 5, 3, 307, 317, 3, 617, 7, 3, 137, 263, 3]
  | 20 => [5, 0, 3, 101, 73, 3, 331, 127, 3, 5, 0, 3, 11, 673, 3, 31]
  | 21 => [11, 3, 7, 43, 3, 134191, 347, 3, 11, 0, 3, 131, 19, 3, 0, 83]
  | 22 => [3, 761, 359, 3, 19, 7, 3, 17, 5, 3, 367, 463, 3, 0, 739, 3]
  | 23 => [157, 5, 3, 0, 30703, 3, 379, 769, 3, 17, 29, 3, 5, 347, 3, 2699]
  | 24 => [389, 3, 349, 11, 3, 5, 787, 3, 53, 13, 3, 67, 89, 3, 0, 7]
  | 25 => [3, 809, 13, 3, 101, 0, 3, 13, 29, 3, 43, 281, 3, 17, 137, 3]
  | 26 => [421, 29, 3, 587, 5, 3, 7, 11, 3, 19, 431, 3, 433, 5, 3, 307]
  | 27 => [0, 3, 97, 64489, 3, 881, 97, 3, 5, 7, 3, 0, 37, 3, 11, 150583]
  | 28 => [3, 5, 631, 3, 79, 47, 3, 0, 59, 3, 463, 0, 3, 23, 467, 3]
  | 29 => [7, 937, 3, 29, 79, 3, 349, 859, 3, 109, 479, 3, 13, 31, 3, 71]
  | 30 => [5, 3, 487, 7, 3, 977, 491, 3, 0, 5, 3, 14369, 103, 3, 499, 41]
  | 31 => [3, 11, 503, 3, 5, 11, 3, 37, 131, 3, 7, 2099, 3]
  | _ => []

private def test (b : ℕ) : Bool :=
  (List.range 16).all fun j =>
    decide (512 < 4 + b * 16 + j) || checkOne (4 + b * 16 + j) ((row b)[j]?.getD 0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block0 : test 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block1 : test 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block2 : test 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block3 : test 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block4 : test 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block5 : test 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block6 : test 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block7 : test 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block8 : test 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block9 : test 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block10 : test 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block11 : test 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block12 : test 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block13 : test 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block14 : test 14 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block15 : test 15 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block16 : test 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block17 : test 17 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block18 : test 18 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block19 : test 19 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block20 : test 20 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block21 : test 21 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block22 : test 22 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block23 : test 23 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block24 : test 24 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block25 : test 25 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block26 : test 26 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block27 : test 27 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block28 : test 28 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block29 : test 29 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block30 : test 30 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block31 : test 31 = true := by decide +kernel

private theorem allBlocks (b : ℕ) (hb : b < 32) : test b = true := by
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31

theorem first_512 {n : ℕ} (hl : 4 ≤ n) (hu : n ≤ 512) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  let b := (n - 4) / 16
  let j := (n - 4) % 16
  have he : 4 + b * 16 + j = n := by dsimp [b,j]; omega
  have h := List.all_eq_true.mp (allBlocks b (by dsimp [b]; omega)) j
    (List.mem_range.mpr (by dsimp [j]; omega))
  simp only [he, Bool.or_eq_true, decide_eq_true_eq] at h
  exact checked (h.resolve_left (by omega))

theorem common_odd {n y r : ℕ} (hn : 4 ≤ n) (hr : 1 < r) (ho : Odd r)
    (hd : r ∣ n) (hy : y ^ r = n) : ¬ Nat.Prime ((n - 1) ^ n + n) := by
  obtain ⟨s, hs⟩ := hd
  have hpos : 0 < s := Nat.pos_of_mul_pos_left (hs ▸ (show 0 < n by omega))
  have hslt : s < n := by
    calc
      s = 1 * s := (one_mul _).symm
      _ < r * s := Nat.mul_lt_mul_of_pos_right hr hpos
      _ = n := hs.symm
  have hfac := ho.nat_add_dvd_pow_add_pow ((n - 1)^s) y
  rw [← pow_mul, mul_comm s r, ← hs, hy] at hfac
  have hbase : n - 1 ≤ (n - 1)^s := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n - 1) (show 1 ≤ s by omega)
  have hypos : 0 < y := by
    by_contra! h
    have : y = 0 := by omega
    rw [this, zero_pow (by omega : r ≠ 0)] at hy
    omega
  have hyle : y ≤ n := by
    calc
      y = y^1 := (pow_one _).symm
      _ ≤ y^r := Nat.pow_le_pow_right hypos hr.le
      _ = n := hy
  exact Nat.not_prime_of_dvd_of_lt hfac (by omega)
    (Nat.add_lt_add_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hslt) hyle)

theorem sophie {n b : ℕ} (hn : 512 < n) (he : n = 4 * b ^ 4) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  have hb : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> norm_num at he <;> omega
  let a := (n - 1) ^ (b ^ 4)
  have hle : b ≤ a := by
    have hb' : b ≤ b ^ 4 := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 4)
    have ha : n - 1 ≤ a := by
      simpa [a] using Nat.pow_le_pow_right (by omega : 0 < n - 1) (show 1 ≤ b^4 by omega)
    omega
  have hfac : (n - 1)^n + n = ((a - b)^2 + b^2) * ((a + b)^2 + b^2) := by
    have hr : (n - 1)^n = a^4 := by
      unfold a
      rw [← pow_mul, mul_comm (b^4), ← he]
    rw [hr]
    nth_rw 1 [he]
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hle
    rw [hu, Nat.add_sub_cancel_left]
    ring
  have hsq : 1 < b^2 := by nlinarith
  apply Nat.not_prime_of_dvd_of_lt (show (a-b)^2+b^2 ∣ _ from
    ⟨(a+b)^2+b^2, hfac⟩) (by omega)
  rw [hfac]
  exact lt_mul_of_one_lt_right (by omega) (by omega)

theorem odd_successor {n p k : ℕ} (hn : 4 ≤ n) (hp : p.Prime)
    (ht : p ≠ 2) (hk : 0 < k) (he : p ^ k = n + 1) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  have hd : p ∣ n + 1 := he ▸ dvd_pow_self p (by omega : k ≠ 0)
  have hper : p - 1 ∣ n := by
    have h := Nat.sub_one_dvd_pow_sub_one p k
    rwa [he, Nat.add_sub_cancel] at h
  have hc : Nat.Coprime (n - 1) p := by
    apply (hp.coprime_iff_not_dvd.mpr _).symm
    intro h
    have ht' := Nat.dvd_sub hd h
    rw [show n + 1 - (n - 1) = 2 by omega] at ht'
    exact ht ((Nat.dvd_prime Nat.prime_two).mp ht' |>.resolve_left hp.ne_one)
  have hm : (n - 1) ^ n ≡ 1 [MOD p] := by
    obtain ⟨r, hr⟩ := hper
    conv_lhs => arg 2; rw [hr]
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp hc).pow r
  have hv : p ∣ (n - 1)^n + n :=
    Nat.modEq_zero_iff_dvd.mp ((hm.add_right n).trans
      (Nat.modEq_zero_iff_dvd.mpr (by rwa [add_comm])))
  have hpl := Nat.le_of_dvd (by omega : 0 < n + 1) hd
  have hx : n - 1 ≤ (n - 1)^n := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n - 1) (show 1 ≤ n by omega)
  exact Nat.not_prime_of_dvd_of_lt hv hp.one_lt (by omega)

/-- The successors that are powers of two. -/
def H1 : Prop :=
  ∀ k : ℕ, 10 ≤ k → ¬ Nat.Prime ((2^k - 2)^ (2^k - 1) + (2^k - 1))

/-- Successors with at least two distinct prime factors, after algebraic exclusions. -/
def H2 : Prop :=
  ∀ n : ℕ, 512 < n → n % 3 ≠ 2 → ¬ IsPrimePow (n + 1) →
    (∀ y r : ℕ, 1 < r → Odd r → r ∣ n → y ^ r ≠ n) →
    (∀ b : ℕ, n ≠ 4 * b ^ 4) → ¬ Nat.Prime ((n - 1)^n + n)

theorem main : H1 → H2 → OMA.R_mse_3897185_R3.H2 := by
  intro mersenne mixed n hn hm _
  by_cases hs : n ≤ 512
  · exact first_512 hn hs
  have hl := lt_of_not_ge hs
  by_cases hp : IsPrimePow (n + 1)
  · obtain ⟨p, k, hpr, hk, he⟩ := (isPrimePow_nat_iff _).mp hp
    by_cases h2 : p = 2
    · subst p
      have hk' : 10 ≤ k := by
        by_contra! h
        have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 9 by omega)
        norm_num at hle
        omega
      have h := mersenne k hk'
      rwa [he, show n+1-2 = n-1 by omega, Nat.add_sub_cancel] at h
    · exact odd_successor hn hpr h2 hk he
  intro prime
  exact mixed n hl hm hp (fun y r hr ho hd hy => common_odd hn hr ho hd hy prime)
    (fun b he => sophie hl he prime) prime

end OMA.R_mse_3897185_R3_H2_R1
