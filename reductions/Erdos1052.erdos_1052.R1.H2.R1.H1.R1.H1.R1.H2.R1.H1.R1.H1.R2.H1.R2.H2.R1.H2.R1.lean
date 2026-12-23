import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1

/-- If thirteen divides the index, the forced chain removes four primes
    and all but two units of the ternary budget. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ d M : ℕ, 19 ≤ d → Odd d →
    (∀ q : ℕ, q.Prime → q ∣ d → q % 3 = 1) →
    13 ∣ d → 2^d + 1 = 8193 * M →
    ∀ W : Finset ℕ,
    (∀ r ∈ W, r.Prime ∧ 3 < r ∧
      r ∉ ({5,7,17,19,67,83,331,661,683,2731} : Finset ℕ) ∧
      ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬683 ∣ r+1) →
    (∑ r ∈ W, (r+1).factorization 3) = 2 → ¬(11 ∈ W ∧ 31 ∈ W) →
    M * (∏ r ∈ W, (r+1)) = 2^(d-16) * 9 * (∏ r ∈ W, r) → d ≤ L

/-- If seven divides the index and thirteen does not, remove the forced
    primes eleven and forty-three as well as five. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ d M : ℕ, 19 ≤ d → Odd d →
    (∀ q : ℕ, q.Prime → q ∣ d → q % 3 = 1) →
    7 ∣ d → ¬13 ∣ d → 2^d + 1 = 129 * M →
    ∀ W : Finset ℕ,
    (∀ r ∈ W, r.Prime ∧ 3 < r ∧ r ∉ ({5,7,11,17,43,67,83,331,661} : Finset ℕ) ∧
      ¬11 ∣ r+1) →
    (∃ t ∈ W, ∃ s ∈ W, t ≠ s ∧ 5 ∣ t+1 ∧ t ∣ s+1 ∧
      ¬t ∣ 2^d+1 ∧ (t = 19 → 113 ≤ s)) →
    (∑ r ∈ W, (r+1).factorization 3) = 3 →
    M * (∏ r ∈ W, (r+1)) = 2^(d-14) * 135 * (∏ r ∈ W, r) → d ≤ L

/-- The remaining support has the supplier chain at five, but the index
    avoids the small divisors ruled out by forced chains. -/
def H3 : Prop :=
  ∃ L : ℕ, ∀ d : ℕ, 19 ≤ d → Odd d →
    (∀ q : ℕ, q.Prime → q ∣ d → q % 3 = 1) →
    ¬7 ∣ d → ¬13 ∣ d → ¬37 ∣ d → ¬97 ∣ d →
    ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    5 ∈ T → (∃ t ∈ T, ∃ s ∈ T, t ≠ s ∧ 5 ∣ t+1 ∧ t ∣ s+1 ∧ ¬t ∣ 2^d+1) →
    (2^d+1) * (∏ r ∈ T, (r+1)) = 2^(d-9) * 3^6 * (∏ r ∈ T, r) → d ≤ L

lemma seed_multiple {d m : ℕ} (odd : Odd d) (dvd : m ∣ d) : 2^m+1 ∣ 2^d+1 := by
  obtain ⟨j, rfl⟩ := dvd
  have h := (Nat.Odd.of_mul_right odd).nat_add_dvd_pow_add_pow (x := 2^m) (y := 1)
  simpa [pow_mul] using h

lemma three_order {n k : ℕ} (hn : n ≠ 0) (lower : 3^k ∣ n) (upper : ¬3^(k+1) ∣ n) :
    n.factorization 3 = k := by
  have low := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp lower
  have high : ¬k+1 ≤ n.factorization 3 := fun h =>
    upper ((Nat.prime_three.pow_dvd_iff_le_factorization hn).mpr h)
  omega

lemma restore_balance {d t u s z : ℕ} {V : Finset ℕ} (hd : 19 ≤ d)
    (no5 : 5 ∉ insert t (insert s V)) (noT : t ∉ insert s V) (noS : s ∉ V)
    (ht : t+1 = 10*u) (hs : s+1 = 2*t*z)
    (eq : (2^d+1)*u*z*(∏ r ∈ V, (r+1)) = 2^(d-12)*243*s*(∏ r ∈ V, r)) :
    (2^d+1)*(∏ r ∈ insert 5 (insert t (insert s V)), (r+1)) =
      2^(d-9)*3^6*(∏ r ∈ insert 5 (insert t (insert s V)), r) := by
  have power : 2^(d-9) = 2^(d-12)*8 := by
    rw [show d-9 = d-12+3 by omega, pow_add]
    norm_num
  simp only [Finset.prod_insert no5, Finset.prod_insert noT, Finset.prod_insert noS]
  rw [ht, hs, power]
  linear_combination (120*t) * eq

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1.H2 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩ ⟨C, hc⟩
  refine ⟨max A (max B C), ?_⟩
  intro d t u s z hd odd spec tPrime tlo _uPos ht tSeed sPrime sBan zPos hs _sNoFive V vProps _budget eq
  have sGrowth : 2*t ≤ s+1 := by
    rw [hs]
    exact Nat.le_mul_of_pos_right (2*t) zPos
  have sLower : 37 ≤ s := by omega
  have ts : t ≠ s := by omega
  have noT : t ∉ insert s V := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨ts, fun h => (vProps t h).2.2.2.1 rfl⟩
  have noS : s ∉ V := fun h => (vProps s h).2.2.2.2.1 rfl
  have no5 : 5 ∉ insert t (insert s V) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, by omega, fun h => by have := (vProps 5 h).2.1; omega⟩
  let T := insert 5 (insert t (insert s V))
  have tBan : t ∉ ({7,17,67,83,331,661} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  have allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧
      r ∉ ({7,17,67,83,331,661} : Finset ℕ) := by
    intro r hr
    simp only [T, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | rfl | hr
    · norm_num
    · exact ⟨tPrime, by omega, tBan⟩
    · exact ⟨sPrime, by omega, sBan⟩
    · exact ⟨(vProps r hr).1, by have := (vProps r hr).2.1; omega, (vProps r hr).2.2.1⟩
  have full := restore_balance hd no5 noT noS ht hs eq
  change (2^d+1)*(∏ r ∈ T, (r+1)) = 2^(d-9)*3^6*(∏ r ∈ T, r) at full
  have basic : ∀ r ∈ T, r.Prime ∧ 3 < r := fun r hr => ⟨(allowed r hr).1, (allowed r hr).2.1⟩
  obtain ⟨root, edge, unique, ledger⟩ := ledger_data (by positivity) basic full
  have dThree : ¬3 ∣ d := fun h => by have := spec 3 Nat.prime_three h; omega
  have total : (∑ r ∈ T, (r+1).factorization 3) = 5 := by
    rw [seed_depth_one odd dThree] at ledger
    omega
  have fiveMem : 5 ∈ T := by simp [T]
  have tMem : t ∈ T := by simp [T]
  have sMem : s ∈ T := by simp [T]
  have tFive : 5 ∣ t+1 := ⟨2*u, by rw [ht]; ring⟩
  have sT : t ∣ s+1 := ⟨2*z, by rw [hs]; ring⟩
  have order6 : (6:ℕ).factorization 3 = 1 := three_order (by decide) (by decide) (by decide)
  by_cases d13 : 13 ∣ d
  · have seed : 8193 ∣ 2^d+1 := seed_multiple odd d13
    have p2731 := root 2731 (by norm_num) (by decide) ((by decide : 2731 ∣ 8193).trans seed)
    have p683 := edge 2731 p2731 683 (by norm_num) (by decide) (by decide)
    have p19 := edge 683 p683 19 (by norm_num) (by decide) (by decide)
    let K : Finset ℕ := {5,19,683,2731}
    have sub : K ⊆ T := by
      simpa [K, Finset.insert_subset_iff] using And.intro fiveMem (And.intro p19 (And.intro p683 p2731))
    let W := T \ K
    have peeled : (2^d+1)*(∏ r ∈ W, (r+1)) = 2^(d-16)*73737*(∏ r ∈ W, r) :=
      peel sub (by decide : 9 ≤ 16) (by omega : 16 ≤ d) (by norm_num [K, Finset.prod_insert]) full
    have vk : (∑ r ∈ K, (r+1).factorization 3) = 3 := by
      have v20 : (20:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      have v684 : (684:ℕ).factorization 3 = 2 := three_order (by decide) (by decide) (by decide)
      have v2732 : (2732:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      norm_num [K, Finset.sum_insert, order6, v20, v684, v2732]
    have vw : (∑ r ∈ W, (r+1).factorization 3) = 2 := by
      have h := Finset.sum_sdiff (f := fun r : ℕ => (r+1).factorization 3) sub
      change (∑ r ∈ W, (r+1).factorization 3) + _ = _ at h
      omega
    have noPair : ¬(11 ∈ W ∧ 31 ∈ W) := by
      rintro ⟨h11, h31⟩
      have pair : ({11,31} : Finset ℕ) ⊆ W :=
        Finset.insert_subset h11 (Finset.singleton_subset_iff.mpr h31)
      have bound := price pair (by omega : 16 ≤ d) peeled
      norm_num [Finset.prod_insert] at bound
    obtain ⟨M, hM⟩ := seed
    have reduced : M*(∏ r ∈ W, (r+1)) = 2^(d-16)*9*(∏ r ∈ W, r) := by
      rw [hM] at peeled
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8193)
      linear_combination peeled
    refine (ha d M hd odd spec d13 hM W ?_ vw noPair reduced).trans (le_max_left A (max B C))
    intro r hr
    obtain ⟨hrT, hrK⟩ := Finset.mem_sdiff.mp hr
    refine ⟨(allowed r hrT).1, (allowed r hrT).2.1, ?_, ?_, ?_, ?_⟩
    · have forbidden : ({5,7,17,19,67,83,331,661,683,2731} : Finset ℕ) =
          K ∪ {7,17,67,83,331,661} := by decide
      rw [forbidden]
      exact fun h => (Finset.mem_union.mp h).elim hrK (allowed r hrT).2.2
    · intro h
      have r19 := unique 5 fiveMem r hrT 19 p19 h (by decide)
      exact hrK (by simp [K, r19])
    · intro h
      have r683 := unique 19 p19 r hrT 683 p683 h (by decide)
      exact hrK (by simp [K, r683])
    · intro h
      have r2731 := unique 683 p683 r hrT 2731 p2731 h (by decide)
      exact hrK (by simp [K, r2731])
  by_cases d7 : 7 ∣ d
  · have seed : 129 ∣ 2^d+1 := seed_multiple odd d7
    have p43 := root 43 (by norm_num) (by decide) ((by decide : 43 ∣ 129).trans seed)
    have p11 := edge 43 p43 11 (by norm_num) (by decide) (by decide)
    let K : Finset ℕ := {5,11,43}
    have sub : K ⊆ T := by
      simpa [K, Finset.insert_subset_iff] using And.intro fiveMem (And.intro p11 p43)
    let W := T \ K
    have peeled : (2^d+1)*(∏ r ∈ W, (r+1)) = 2^(d-14)*17415*(∏ r ∈ W, r) :=
      peel sub (by decide : 9 ≤ 14) (by omega : 14 ≤ d) (by norm_num [K, Finset.prod_insert]) full
    have vk : (∑ r ∈ K, (r+1).factorization 3) = 2 := by
      have v12 : (12:ℕ).factorization 3 = 1 := three_order (by decide) (by decide) (by decide)
      have v44 : (44:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      norm_num [K, Finset.sum_insert, order6, v12, v44]
    have vw : (∑ r ∈ W, (r+1).factorization 3) = 3 := by
      have h := Finset.sum_sdiff (f := fun r : ℕ => (r+1).factorization 3) sub
      change (∑ r ∈ W, (r+1).factorization 3) + _ = _ at h
      omega
    have t43 : t ≠ 43 := by
      intro h
      omega
    have s43 : s ≠ 43 := by
      intro h
      have ht22 : t ∣ 2*11 := ⟨z, by rw [Nat.mul_assoc] at hs; omega⟩
      rcases tPrime.dvd_mul.mp ht22 with u | v
      · exact (by omega : ¬t ≤ 2) (Nat.le_of_dvd (by decide) u)
      · exact (by omega : ¬t ≤ 11) (Nat.le_of_dvd (by decide) v)
    have tw : t ∈ W := Finset.mem_sdiff.mpr ⟨tMem, by simp [K, t43, show t ≠ 5 by omega,
      show t ≠ 11 by omega]⟩
    have sw : s ∈ W := Finset.mem_sdiff.mpr ⟨sMem, by simp [K, s43, show s ≠ 5 by omega,
      show s ≠ 11 by omega]⟩
    have supplierCut (h : t = 19) : 113 ≤ s := by
      subst t
      by_contra! small
      have cases : s = 37 ∨ s = 75 := by omega
      rcases cases with h37 | h75
      · have pair : ({19,37} : Finset ℕ) ⊆ W :=
          Finset.insert_subset tw (Finset.singleton_subset_iff.mpr (h37 ▸ sw))
        have bound := price pair (by omega : 14 ≤ d) peeled
        norm_num [Finset.prod_insert] at bound
      · exact (by decide : ¬Nat.Prime 75) (h75 ▸ sPrime)
    obtain ⟨M, hM⟩ := seed
    have reduced : M*(∏ r ∈ W, (r+1)) = 2^(d-14)*135*(∏ r ∈ W, r) := by
      rw [hM] at peeled
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 129)
      linear_combination peeled
    refine le_trans (hb d M hd odd spec d7 d13 hM W ?_
        ⟨t, tw, s, sw, ts, tFive, sT, tSeed, supplierCut⟩ vw reduced)
      (le_trans (le_max_left B C) (le_max_right A (max B C)))
    intro r hr
    obtain ⟨hrT, hrK⟩ := Finset.mem_sdiff.mp hr
    refine ⟨(allowed r hrT).1, (allowed r hrT).2.1, ?_, ?_⟩
    · have forbidden : ({5,7,11,17,43,67,83,331,661} : Finset ℕ) =
          K ∪ {7,17,67,83,331,661} := by decide
      rw [forbidden]
      exact fun h => (Finset.mem_union.mp h).elim hrK (allowed r hrT).2.2
    · intro h
      have r43 := unique 11 p11 r hrT 43 p43 h (by decide)
      exact hrK (by simp [K, r43])
  have d37 : ¬37 ∣ d := by
    intro h
    have p := root 1777 (by norm_num) (by decide) ((by decide : 1777 ∣ 2^37+1).trans (seed_multiple odd h))
    exact (allowed 7 (edge 1777 p 7 (by decide) (by decide) (by decide))).2.2 (by decide)
  have d97 : ¬97 ∣ d := by
    intro h
    have p := root 1553 (by norm_num) (by decide) ((by decide : 1553 ∣ 2^97+1).trans (seed_multiple odd h))
    exact (allowed 7 (edge 1553 p 7 (by decide) (by decide) (by decide))).2.2 (by decide)
  exact (hc d hd odd spec d7 d13 d37 d97 T allowed fiveMem
    ⟨t, tMem, s, sMem, ts, tFive, sT, tSeed⟩ full).trans
      ((le_max_right B C).trans (le_max_right A (max B C)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H2_R1
