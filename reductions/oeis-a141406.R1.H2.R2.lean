import OMAReductions.R_oeis_a141406_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Reduction oeis-a141406.R1.H2.R2 of step oeis-a141406.R1.H2
-- Credit: @TheBeems

namespace OMA.R_oeis_a141406_R1_H2_R2

open OMA.S_oeis_a141406

private theorem strict_le_inclusive (n : ℕ) : S1 n ≤ S2 n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hdiv, hlt⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hdiv, hlt.le⟩
  · intros
    omega

private theorem sums_eq_of_not_square {n : ℕ} (h : ¬ ∃ k : ℕ, k * k = n) :
    S2 n = S1 n := by
  unfold S1 S2
  congr 1
  ext d
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => ⟨fun hle => lt_of_le_of_ne hle (fun heq => h ⟨d, heq⟩), LT.lt.le⟩)

private theorem bounded_sum_eq {n : ℕ} (hn : 0 < n) (hmax : n ≤ 3780)
    (cut : ℕ → Prop) [DecidablePred cut] (hcut : ∀ d, cut d → d * d ≤ n) :
    ((List.range' 1 61).filter (fun d => decide (d ∣ n ∧ cut d))).sum =
      ∑ d ∈ n.divisors.filter cut, d := by
  let ds := (List.range' 1 61).filter (fun d => decide (d ∣ n ∧ cut d))
  have hnodup : ds.Nodup := List.Nodup.filter _ List.nodup_range'
  let fs : Finset ℕ := ⟨(ds : Multiset ℕ), Multiset.coe_nodup.mpr hnodup⟩
  have hset : fs = n.divisors.filter cut := by
    ext d
    simp only [fs, ds, Finset.mem_mk, Multiset.mem_coe, List.mem_filter, List.mem_range'_1,
      decide_eq_true_eq, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdiv, hc⟩
      exact ⟨⟨hdiv, hn.ne'⟩, hc⟩
    · rintro ⟨⟨hdiv, _⟩, hc⟩
      have hlt : d < 62 := by
        by_contra! h
        have hprod : 62 * 62 ≤ d * d := Nat.mul_le_mul h h
        exact (by decide : ¬ 62 * 62 ≤ (3780 : ℕ)) (hprod.trans ((hcut d hc).trans hmax))
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdiv hn, hlt⟩, hdiv, hc⟩
  rw [← hset]
  change ds.sum = ((ds : Multiset ℕ).map id).sum
  simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem finite_bridge :
    (∀ m : ℕ, 1 ≤ m → m ≤ 3780 → S2 m ≤ S1 3780) ∧
    (∀ n : ℕ, 3600 < n → n < 3780 → ¬ P n ∧ ¬ Q n) ∧ P 3780 ∧ Q 3780 := by
  let strict (n : ℕ) :=
    ((List.range' 1 61).filter (fun d => decide (d ∣ n ∧ d * d < n))).sum
  let inclusive (n : ℕ) :=
    ((List.range' 1 61).filter (fun d => decide (d ∣ n ∧ d * d ≤ n))).sum
  have strict_eq (n : ℕ) (hn : 0 < n) (hle : n ≤ 3780) : strict n = S1 n :=
    bounded_sum_eq hn hle _ (fun _ h => h.le)
  have inclusive_eq (n : ℕ) (hn : 0 < n) (hle : n ≤ 3780) : inclusive n = S2 n :=
    bounded_sum_eq hn hle _ (fun _ h => h)
  have strict_3360 : S1 3360 = 479 := by
    rw [← strict_eq 3360 (by decide) (by decide)]
    dsimp only [strict]
    decide +kernel
  have inclusive_3600 : S2 3600 = 487 := by
    rw [← inclusive_eq 3600 (by decide) (by decide)]
    dsimp only [inclusive]
    decide +kernel
  have strict_3780 : S1 3780 = 504 := by
    rw [← strict_eq 3780 (by decide) (by decide)]
    dsimp only [strict]
    decide +kernel
  have inclusive_3780 : S2 3780 = 504 := by
    rw [← inclusive_eq 3780 (by decide) (by decide)]
    dsimp only [inclusive]
    decide +kernel
  have prior_blocks (i : ℕ) (hi : i < 20) :
      ((List.range 189).all fun j => decide (inclusive (189 * i + j) < 504)) = true := by
    interval_cases i <;> (dsimp only [inclusive]; decide +kernel)
  have prior_lt (m : ℕ) (hm : 1 ≤ m) (hlt : m < 3780) : S2 m < S1 3780 := by
    rw [← inclusive_eq m hm hlt.le, strict_3780]
    have hblock := prior_blocks (m / 189) (by omega)
    have hr : m % 189 < 189 := Nat.mod_lt _ (by decide)
    have h := List.all_eq_true.mp hblock (m % 189) (List.mem_range.mpr hr)
    have hsplit : 189 * (m / 189) + m % 189 = m := by omega
    rw [hsplit] at h
    exact of_decide_eq_true h
  have bridge_scan : ((List.range 179).all fun i =>
      decide (strict (3601 + i) ≤ 479 ∧ inclusive (3601 + i) ≤ 487)) = true := by
    dsimp only [strict, inclusive]
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm hle
    by_cases heq : m = 3780
    · rw [heq, inclusive_3780, strict_3780]
    · exact (prior_lt m hm (lt_of_le_of_ne hle heq)).le
  · intro n hlo hhi
    have hi : n - 3601 < 179 := by omega
    have hscan := List.all_eq_true.mp bridge_scan (n - 3601) (List.mem_range.mpr hi)
    have hsum : 3601 + (n - 3601) = n := by omega
    have hbounded : strict n ≤ 479 ∧ inclusive n ≤ 487 := by
      rw [hsum] at hscan
      exact of_decide_eq_true hscan
    rw [strict_eq n (by omega) hhi.le, inclusive_eq n (by omega) hhi.le] at hbounded
    constructor
    · intro h
      exact (h 3360 (by decide) (by omega)).not_ge (by simpa [strict_3360] using hbounded.1)
    · intro h
      exact (h 3600 (by decide) hlo).not_ge (by simpa [inclusive_3600] using hbounded.2)
  · intro m hm hlt
    exact (strict_le_inclusive m).trans_lt (prior_lt m hm hlt)
  · intro m hm hlt
    exact (prior_lt m hm hlt).trans_le (strict_le_inclusive 3780)

private theorem earlier_strict_sum_ge_twice_root_sub_one {k : ℕ} (hk : 7 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ m < k * k ∧ 2 * k - 1 ≤ S1 m := by
  let x := (k - 1) / 2
  let e := k - 2 * x
  let y := x + e
  let z := 2 * x
  let m := z * (2 * y)
  have hx : 3 ≤ x := by dsimp [x]; omega
  have he : 1 ≤ e ∧ e ≤ 2 := by dsimp [e, x]; omega
  have hxy : x < y := by dsimp [y]; omega
  have hyz : y < z := by dsimp [y, z]; omega
  have hpos : 0 < z := by dsimp [z]; omega
  have hfactor : k = 2 * x + e := by dsimp [e, x]; omega
  have hm_identity : m + e * e = k * k := by
    calc
      m + e * e = (2 * x + e) * (2 * x + e) := by dsimp [m, z, y]; ring
      _ = k * k := by rw [← hfactor]
  have he_square : 0 < e * e := Nat.mul_pos he.1 he.1
  have hbelow : z * z < m :=
    Nat.mul_lt_mul_of_pos_left (show z < 2 * y by dsimp [z, y]; omega) hpos
  have hm_pos : 0 < m := by omega
  let ds : Finset ℕ := {z, y, x, 1}
  have hsub : ds ⊆ m.divisors.filter (fun d => d * d < m) := by
    intro d hd
    have hcases : d = z ∨ d = y ∨ d = x ∨ d = 1 := by simpa [ds] using hd
    have hdle : d ≤ z := by rcases hcases with rfl | rfl | rfl | rfl <;> omega
    have hdiv : d ∣ m := by
      rcases hcases with rfl | rfl | rfl | rfl
      · exact dvd_mul_right _ _
      · exact ⟨2 * z, by dsimp [m]; ring⟩
      · exact ⟨4 * y, by dsimp [m, z]; ring⟩
      · exact one_dvd _
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hm_pos.ne'⟩,
      (Nat.mul_self_le_mul_self hdle).trans_lt hbelow⟩
  have hsum : ∑ d ∈ ds, d = z + y + x + 1 := by
    have nz : z ∉ ({y, x, 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have ny : y ∉ ({x, 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have nx : x ∉ ({1} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    change (∑ d ∈ insert z ({y, x, 1} : Finset ℕ), d) = _
    rw [Finset.sum_insert nz, Finset.sum_insert ny, Finset.sum_insert nx, Finset.sum_singleton]
    omega
  have htotal : 2 * k - 1 ≤ ∑ d ∈ ds, d := by
    rw [hsum]
    dsimp [z, y]
    omega
  refine ⟨m, hm_pos, by omega, htotal.trans ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private theorem inclusive_prime_power_eq {p : ℕ} (hp : p.Prime) (a : ℕ) :
    S2 ((p ^ a) * (p ^ a)) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  have hset : ((p ^ a * p ^ a).divisors.filter (fun d => d * d ≤ p ^ a * p ^ a)) =
      (p ^ a).divisors := by
    ext d
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hd, hcut⟩
      rw [← Nat.pow_add] at hd
      obtain ⟨i, _, rfl⟩ := (Nat.mem_divisors_prime_pow hp (a + a)).mp hd
      have hpow : p ^ i ≤ p ^ a := Nat.mul_self_le_mul_self_iff.mp hcut
      exact (Nat.mem_divisors_prime_pow hp a).mpr
        ⟨i, (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow, rfl⟩
    · intro hd
      obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hp a).mp hd
      constructor
      · rw [← Nat.pow_add]
        exact (Nat.mem_divisors_prime_pow hp (a + a)).mpr ⟨i, by omega, rfl⟩
      · exact Nat.mul_self_le_mul_self (Nat.pow_le_pow_right hp.pos hi)
  unfold S2
  rw [hset, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private theorem power_sum_add_one_le {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    (∑ i ∈ Finset.range (a + 1), p ^ i) + 1 ≤ 2 * p ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have hstep : 2 * p ^ a ≤ p ^ (a + 1) := by
      calc
        2 * p ^ a ≤ p * p ^ a := Nat.mul_le_mul_right _ hp
        _ = p ^ (a + 1) := Nat.pow_succ'.symm
    omega

private theorem prime_power_root_is_dominated {p a : ℕ} (hp : p.Prime) (hk : 7 ≤ p ^ a) :
    ∃ m : ℕ, 1 ≤ m ∧ m < (p ^ a) * (p ^ a) ∧ S2 ((p ^ a) * (p ^ a)) ≤ S1 m := by
  obtain ⟨m, hm, hlt, hsum⟩ := earlier_strict_sum_ge_twice_root_sub_one hk
  have hbound := power_sum_add_one_le hp.two_le a
  rw [← inclusive_prime_power_eq hp] at hbound
  exact ⟨m, hm, hlt, (by omega : S2 ((p ^ a) * (p ^ a)) ≤ 2 * (p ^ a) - 1).trans hsum⟩

private theorem late_record_equivalence
    (dominate : ∀ k : ℕ, 3780 < k * k →
      ∃ t : ℕ, 1 ≤ t ∧ t < k * k ∧ S2 (k * k) ≤ S1 t)
    {n : ℕ} (hn : 3780 < n) : P n ↔ Q n := by
  constructor
  · intro hp m hm hmn
    have hcovered : ∃ t : ℕ, 1 ≤ t ∧ t < n ∧ S2 m ≤ S1 t := by
      by_cases hbase : m ≤ 3780
      · exact ⟨3780, by decide, hn, finite_bridge.1 m hm hbase⟩
      · by_cases hsq : ∃ k : ℕ, k * k = m
        · obtain ⟨k, rfl⟩ := hsq
          obtain ⟨t, ht, htm, hdom⟩ := dominate k (lt_of_not_ge hbase)
          exact ⟨t, ht, htm.trans hmn, hdom⟩
        · exact ⟨m, hm, hmn, (sums_eq_of_not_square hsq).le⟩
    obtain ⟨t, ht, htn, hdom⟩ := hcovered
    exact hdom.trans_lt ((hp t ht htn).trans_le (strict_le_inclusive n))
  · intro hq m hm hmn
    have hnotSquare : ¬ ∃ k : ℕ, k * k = n := by
      rintro ⟨k, rfl⟩
      obtain ⟨t, ht, htn, hdom⟩ := dominate k hn
      exact (hq t ht htn).not_ge (hdom.trans (strict_le_inclusive t))
    exact (strict_le_inclusive m).trans_lt ((hq m hm hmn).trans_le (sums_eq_of_not_square hnotSquare).le)

/-- The finite range for roots with at least two distinct prime factors. -/
def H1 : Prop := ∀ k : ℕ, 3780 < k * k → k ≤ 10000000 → ¬ IsPrimePow k →
  ∃ t : ℕ, 1 ≤ t ∧ t < k * k ∧ S2 (k * k) ≤ S1 t

/-- The remaining range for roots with at least two distinct prime factors. -/
def H2 : Prop := ∀ k : ℕ, 10000000 < k → ¬ IsPrimePow k →
  ∃ t : ℕ, 1 ≤ t ∧ t < k * k ∧ S2 (k * k) ≤ S1 t

theorem main : H1 → H2 → OMA.R_oeis_a141406_R1.H2 := by
  intro hfinite htail
  have dominate (k : ℕ) (hk : 3780 < k * k) :
      ∃ t : ℕ, 1 ≤ t ∧ t < k * k ∧ S2 (k * k) ≤ S1 t := by
    by_cases hp : IsPrimePow k
    · have hlarge : 7 ≤ k := by
        by_contra! h
        have hs : k * k ≤ 6 * 6 := Nat.mul_self_le_mul_self (by omega)
        omega
      obtain ⟨p, a, hprime, _, rfl⟩ := hp
      exact prime_power_root_is_dominated (Nat.prime_iff.mpr hprime) hlarge
    · by_cases hbound : k ≤ 10000000
      · exact hfinite k hk hbound hp
      · exact htail k (lt_of_not_ge hbound) hp
  intro n hn
  obtain ⟨_, hxor⟩ := hn
  by_contra! hlarge
  by_cases hsmall : n < 3780
  · obtain ⟨hp, hq⟩ := finite_bridge.2.1 n hlarge hsmall
    rcases hxor with ⟨h, _⟩ | ⟨h, _⟩
    · exact hp h
    · exact hq h
  · have hequiv : P n ↔ Q n := by
      by_cases heq : n = 3780
      · subst n
        exact ⟨fun _ => finite_bridge.2.2.2, fun _ => finite_bridge.2.2.1⟩
      · exact late_record_equivalence dominate (by omega)
    rcases hxor with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · exact hq (hequiv.mp hp)
    · exact hp (hequiv.mpr hq)

end OMA.R_oeis_a141406_R1_H2_R2
