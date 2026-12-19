import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality

/-! A length-24 tail obstruction excludes width 1,811,233,322. -/

namespace OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1

private def fast {p : Nat} (a : ZMod p) (n : Nat) : ZMod p :=
  if _h : n = 0 then 1 else
    let b := fast a (n / 2)
    b * b * (if n % 2 = 0 then 1 else a)
termination_by n
decreasing_by omega

private theorem pow_fast {p : Nat} (a : ZMod p) (n : Nat) : a ^ n = fast a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      rw [pow_zero, fast]
      simp
    · have ht : n / 2 < n := by omega
      rw [fast, dif_neg hz, ← ih (n / 2) ht]
      by_cases h : n % 2 = 0
      · rw [if_pos h, mul_one, ← pow_add]
        congr 1
        omega
      · rw [if_neg h]
        change a ^ n = a ^ (n / 2) * a ^ (n / 2) * a
        calc
          a ^ n = a ^ (n / 2 + n / 2 + 1) := congrArg (fun t : Nat => a ^ t) (by omega)
          _ = _ := by rw [pow_add, pow_add, pow_one]

private theorem mem_of_prime_dvd_prod {q : Nat} (hq : q.Prime) (l : List Nat)
    (hp : ∀ x ∈ l, x.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => simp at hd; exact (hq.ne_one hd).elim
  | cons x xs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hx | hs
    · have he := (Nat.prime_dvd_prime_iff_eq hq (hp x (by simp))).mp hx
      exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem x (ih (fun y hy => hp y (List.mem_cons_of_mem x hy)) hs)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2083 : Nat.Prime 2083 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p19 : Nat.Prime 19 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p43 : Nat.Prime 43 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p150329 : Nat.Prime 150329 := by
  apply lucas_primality 150329 (3 : ZMod 150329)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,19,23,43] : List Nat).prod := by
      change q ∣ 150328
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,19,23,43] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p19 | exact p23 | exact p43
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p13 : Nat.Prime 13 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p5 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p29 : Nat.Prime 29 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p167 : Nat.Prime 167 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p77489 : Nat.Prime 77489 := by
  apply lucas_primality 77489 (3 : ZMod 77489)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,2,29,167] : List Nat).prod := by
      change q ∣ 77488
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,2,29,167] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p29 | exact p167
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p50367851 : Nat.Prime 50367851 := by
  apply lucas_primality 50367851 (2 : ZMod 50367851)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,5,5,13,77489] : List Nat).prod := by
      change q ∣ 50367850
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,5,5,13,77489] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p5 | exact p13 | exact p77489
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1309564127 : Nat.Prime 1309564127 := by
  apply lucas_primality 1309564127 (5 : ZMod 1309564127)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,13,50367851] : List Nat).prod := by
      change q ∣ 1309564126
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,13,50367851] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p13 | exact p50367851
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1640283059777327957 : Nat.Prime 1640283059777327957 := by
  apply lucas_primality 1640283059777327957 (2 : ZMod 1640283059777327957)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2083,150329,1309564127] : List Nat).prod := by
      change q ∣ 1640283059777327956
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2083,150329,1309564127] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p2083 | exact p150329 | exact p1309564127
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p137 : Nat.Prime 137 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p197 : Nat.Prime 197 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p11 : Nat.Prime 11 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p59 : Nat.Prime 59 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p204613 : Nat.Prime 204613 := by
  apply lucas_primality 204613 (2 : ZMod 204613)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,3,17,17,59] : List Nat).prod := by
      change q ∣ 204612
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,3,17,17,59] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p17 | exact p59
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p223 : Nat.Prime 223 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p3375329 : Nat.Prime 3375329 := by
  apply lucas_primality 3375329 (3 : ZMod 3375329)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,2,2,11,43,223] : List Nat).prod := by
      change q ∣ 3375328
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,2,2,11,43,223] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p11 | exact p43 | exact p223
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p30387992477789 : Nat.Prime 30387992477789 := by
  apply lucas_primality 30387992477789 (2 : ZMod 30387992477789)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,11,204613,3375329] : List Nat).prod := by
      change q ∣ 30387992477788
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,11,204613,3375329] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p11 | exact p204613 | exact p3375329
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1640283057966094643 : Nat.Prime 1640283057966094643 := by
  apply lucas_primality 1640283057966094643 (2 : ZMod 1640283057966094643)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,137,197,30387992477789] : List Nat).prod := by
      change q ∣ 1640283057966094642
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,137,197,30387992477789] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p137 | exact p197 | exact p30387992477789
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p389 : Nat.Prime 389 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p73 : Nat.Prime 73 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p269 : Nat.Prime 269 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p79 : Nat.Prime 79 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p3023 : Nat.Prime 3023 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p126967 : Nat.Prime 126967 := by
  apply lucas_primality 126967 (3 : ZMod 126967)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,3,7,3023] : List Nat).prod := by
      change q ∣ 126966
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,3,7,3023] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p7 | exact p3023
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p40121573 : Nat.Prime 40121573 := by
  apply lucas_primality 40121573 (2 : ZMod 40121573)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,79,126967] : List Nat).prod := by
      change q ∣ 40121572
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,79,126967] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p79 | exact p126967
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2108332972406677 : Nat.Prime 2108332972406677 := by
  apply lucas_primality 2108332972406677 (2 : ZMod 2108332972406677)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,3,73,223,269,40121573] : List Nat).prod := by
      change q ∣ 2108332972406676
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,3,73,223,269,40121573] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p73 | exact p223 | exact p269 | exact p40121573
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1640283052532394707 : Nat.Prime 1640283052532394707 := by
  apply lucas_primality 1640283052532394707 (2 : ZMod 1640283052532394707)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,389,2108332972406677] : List Nat).prod := by
      change q ∣ 1640283052532394706
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,389,2108332972406677] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p389 | exact p2108332972406677
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p83 : Nat.Prime 83 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p89 : Nat.Prime 89 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p691 : Nat.Prime 691 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1277 : Nat.Prime 1277 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p30649 : Nat.Prime 30649 := by
  apply lucas_primality 30649 (7 : ZMod 30649)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,3,1277] : List Nat).prod := by
      change q ∣ 30648
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,3,1277] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p1277
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p379 : Nat.Prime 379 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p201629 : Nat.Prime 201629 := by
  apply lucas_primality 201629 (2 : ZMod 201629)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,7,19,379] : List Nat).prod := by
      change q ∣ 201628
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,7,19,379] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p7 | exact p19 | exact p379
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p820141521738114083 : Nat.Prime 820141521738114083 := by
  apply lucas_primality 820141521738114083 (2 : ZMod 820141521738114083)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,13,83,89,691,30649,201629] : List Nat).prod := by
      change q ∣ 820141521738114082
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,13,83,89,691,30649,201629] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p13 | exact p83 | exact p89 | exact p691 | exact p30649 | exact p201629
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1640283043476228167 : Nat.Prime 1640283043476228167 := by
  apply lucas_primality 1640283043476228167 (5 : ZMod 1640283043476228167)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,820141521738114083] : List Nat).prod := by
      change q ∣ 1640283043476228166
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,820141521738114083] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl <;> first | exact p2 | exact p820141521738114083
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2011 : Nat.Prime 2011 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p394157 : Nat.Prime 394157 := by
  apply lucas_primality 394157 (2 : ZMod 394157)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,7,7,2011] : List Nat).prod := by
      change q ∣ 394156
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,7,7,2011] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p7 | exact p2011
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p199 : Nat.Prime 199 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1279969 : Nat.Prime 1279969 := by
  apply lucas_primality 1279969 (7 : ZMod 1279969)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,2,2,3,67,199] : List Nat).prod := by
      change q ∣ 1279968
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,2,2,3,67,199] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p67 | exact p199
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2562497939 : Nat.Prime 2562497939 := by
  apply lucas_primality 2562497939 (2 : ZMod 2562497939)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,7,11,13,1279969] : List Nat).prod := by
      change q ∣ 2562497938
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,7,11,13,1279969] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p7 | exact p11 | exact p13 | exact p1279969
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1640283036231294953 : Nat.Prime 1640283036231294953 := by
  apply lucas_primality 1640283036231294953 (5 : ZMod 1640283036231294953)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,7,29,394157,2562497939] : List Nat).prod := by
      change q ∣ 1640283036231294952
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,7,29,394157,2562497939] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p7 | exact p29 | exact p394157 | exact p2562497939
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p7103 : Nat.Prime 7103 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p14207 : Nat.Prime 14207 := by
  apply lucas_primality 14207 (5 : ZMod 14207)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,7103] : List Nat).prod := by
      change q ∣ 14206
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,7103] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl <;> first | exact p2 | exact p7103
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p3391 : Nat.Prime 3391 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p71 : Nat.Prime 71 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p12781 : Nat.Prime 12781 := by
  apply lucas_primality 12781 (2 : ZMod 12781)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,3,3,5,71] : List Nat).prod := by
      change q ∣ 12780
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,3,3,5,71] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p5 | exact p71
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p7454543813 : Nat.Prime 7454543813 := by
  apply lucas_primality 7454543813 (2 : ZMod 7454543813)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,43,3391,12781] : List Nat).prod := by
      change q ∣ 7454543812
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,43,3391,12781] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p43 | exact p3391 | exact p12781
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p37279159790854433 : Nat.Prime 37279159790854433 := by
  apply lucas_primality 37279159790854433 (3 : ZMod 37279159790854433)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,2,2,11,14207,7454543813] : List Nat).prod := by
      change q ∣ 37279159790854432
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,2,2,11,14207,7454543813] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p11 | exact p14207 | exact p7454543813
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1640283030797595053 : Nat.Prime 1640283030797595053 := by
  apply lucas_primality 1640283030797595053 (2 : ZMod 1640283030797595053)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,11,37279159790854433] : List Nat).prod := by
      change q ∣ 1640283030797595052
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,11,37279159790854433] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p11 | exact p37279159790854433
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

open OMA.S_mo_388795
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem shortTable : ((List.range (1380 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a + widthResidue + (1380 : Nat) - 1) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) a) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) (a + widthResidue + (1380 : Nat) - 24))) 1262)) = false := by
  decide +kernel



private theorem slot_congr {a b : Nat} (eq : a % (1380 : Nat) = b % (1380 : Nat)) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) a = (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) b := by
  change (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (a % (1380 : Nat))) 690 == 1) = (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (b % (1380 : Nat))) 690 == 1)
  rw [eq]

private theorem capacity_congr {a b : Nat} (eq : a % (1380 : Nat) = b % (1380 : Nat)) :
    (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) a = (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) b := by
  dsimp only
  congr 1
  apply List.filter_congr
  intro i _
  apply slot_congr
  rw [← Nat.mod_add_mod a (1380 : Nat) i, ← Nat.mod_add_mod b (1380 : Nat) i, eq]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
/-- At these widths, the two length-24 ends cannot both have seven slots after
the endpoint and divisibility checks. -/
private theorem liftObstruction {u r : Nat}
    (width : u % (1380 : Nat) = r) (hu : 24 ≤ u)
    (certificate : ((List.range (1380 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a + widthResidue + (1380 : Nat) - 1) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) a) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) (a + widthResidue + (1380 : Nat) - 24))) r)) = false)
    (a : Nat) :
    ¬ ((fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) a = true ∧ (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a + u - 1) = true ∧
      7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) a ∧ 7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) (a + u - 24)) := by
  rintro ⟨h₀,h₁,h₂,h₃⟩
  let w := a % (1380 : Nat)
  have hw : w ∈ List.range (1380 : Nat) := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hh : a % (1380 : Nat) = w % (1380 : Nat) := by simp [w]
  have he : (a + u - 1) % (1380 : Nat) = (w + r + (1380 : Nat) - 1) % (1380 : Nat) := by
    dsimp [w] at *
    omega
  have ht : (a + u - 24) % (1380 : Nat) = (w + r + (1380 : Nat) - 24) % (1380 : Nat) := by
    dsimp [w] at *
    omega
  apply (List.any_eq_false.mp certificate) w hw
  have g₀ : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) w = true := (slot_congr hh).symm.trans h₀
  have g₁ : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (w + r + (1380 : Nat) - 1) = true := (slot_congr he).symm.trans h₁
  have g₂ : 7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) w := (capacity_congr hh) ▸ h₂
  have g₃ : 7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) (w + r + (1380 : Nat) - 24) := (capacity_congr ht) ▸ h₃
  change ((fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) w && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (w+r+(1380 : Nat)-1) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) w) &&
    decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) (w+r+(1380 : Nat)-24))) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨g₀, g₁⟩, g₂⟩, g₃⟩


set_option maxRecDepth 50000 in
section
private theorem step_pos (a : Nat) (positive : 1 ≤ a) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) (a + 1380) = (fun n : Nat => (n * (n - 1)) / 2 + 2) a + (2*a + 1379)*690 := by
  have h₁ : a + 1380 - 1 = (a-1)+1380 := by omega
  have h₂ : (a+1380)*((a-1)+1380) =
      a * (a-1) + (2*a + 1379)*690*2 := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  dsimp only
  rw [h₁,h₂,Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  omega

private theorem step (a : Nat) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) (a + 1380) % 690 = (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 690 := by
  by_cases h : 1 ≤ a
  · rw [step_pos _ h, Nat.add_mul_mod_self_right]
  · have : a = 0 := by omega
    subst a
    decide

private theorem normalize (a : Nat) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 690 = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 1380) % 690 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a < 1380
    · rw [Nat.mod_eq_of_lt ha]
    · have hr : a = (a - 1380) + 1380 := by omega
      calc
        (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 690 = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a - 1380) % 690 := by
          exact (congrArg (fun n => (fun n : Nat => (n * (n - 1)) / 2 + 2) n % 690) hr).trans (step _)
        _ = (fun n : Nat => (n * (n - 1)) / 2 + 2) ((a - 1380) % 1380) % 690 := ih _ (by omega)
        _ = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 1380) % 690 := by
          rw [← Nat.mod_eq_sub_mod (by omega : a ≥ 1380)]


private theorem slot_exact (a : Nat) : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) a = (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) a) 690 == 1) := by
  have eq : Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 1380)) 690 = Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) a) 690 := by
    rw [Nat.gcd_comm _ 690, Nat.gcd_rec 690, ← normalize a]
    rw [← Nat.gcd_rec 690, Nat.gcd_comm 690]
  dsimp only
  rw [eq]
end


private theorem f_eq (n : Nat) : (fun n : Nat => (n * (n - 1)) / 2 + 2) n = (n ^ 2 - n + 4) / 2 := by
  dsimp only
  rw [Nat.mul_sub, Nat.mul_one, pow_two]
  omega

private theorem primeSlot {n : Nat} (hn : 142 ≤ n) (hp : ((fun n : Nat => (n * (n - 1)) / 2 + 2) n).Prime) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) n = true := by
  have hm : 142 * 141 ≤ n * (n-1) := Nat.mul_le_mul hn (by omega)
  have large : 690 < (fun n : Nat => (n * (n - 1)) / 2 + 2) n := by
    dsimp only
    omega
  have cop : ((fun n : Nat => (n * (n - 1)) / 2 + 2) n).Coprime 690 := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt large) (Nat.le_of_dvd (by decide) h))
  rw [slot_exact]
  exact beq_iff_eq.mpr cop

private theorem endSlot {n : Nat} (hn : 142 ≤ n) (hc : 0 < C n n) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) n = true := by
  apply primeSlot hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hc
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
  have hx : x = n := by omega
  subst x
  rwa [f_eq]

private theorem bound24 (a : Nat) (ha : 142 ≤ a) :
    C a (a + 23) ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) a := by
  let L := (List.range 24).filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i))
  have cardL : L.toFinset.card = (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) a := by
    dsimp only
    exact List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  rw [← cardL]
  apply Finset.card_le_card_of_injOn (fun n => n-a)
  · intro n hn
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,hi'⟩ := Finset.mem_Icc.mp hi
    have same : a + (n-a) = n := by omega
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by change n-a < 24; omega), ?_⟩
    rw [same]
    apply primeSlot (ha.trans lo)
    rwa [f_eq]
  · intro n hn m hm eq
    have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hm' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    dsimp only at eq
    omega

private theorem contradictStrict {u r v : Nat} (hu : 142 ≤ u) (hv : u ≤ v)
    (width : u % (1380 : Nat) = r)
    (cert : ((List.range (1380 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a + widthResidue + (1380 : Nat) - 1) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) a) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1380 : Nat))) 690 == 1) (a+i)) (List.range 24))) (a + widthResidue + (1380 : Nat) - 24))) r)) = false)
    (orig : 6 ≤ C (u-23) u)
    (strict : ∀ d : Nat, 1 ≤ d → d ≤ u-49 →
      max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧
      C (u-d+1) u < C (v+1) (v+d)) : False := by
  have s₁ := strict 1 (by omega) (by omega)
  have hr₁ : 0 < C (u+v) (u+v) := by
    have h : u+v-1+1 = u+v := by omega
    rw [h] at s₁
    omega
  have hl₁ : 0 < C (v+1) (v+1) := by omega
  have s₂₄ := strict 24 (by omega) (by omega)
  have eqOrig : u-24+1 = u-23 := by omega
  rw [eqOrig] at s₂₄
  have hl₂₄ : 7 ≤ C (v+1) (v+24) := by omega
  have hr₂₄ : 7 ≤ C (u+v-24+1) (u+v) := by omega
  have fl := bound24 (v+1) (by omega)
  have fr := bound24 (u+v-24+1) (by omega)
  have hfl : v+1+23 = v+24 := by omega
  have hfr : u+v-24+1+23 = u+v := by omega
  rw [hfl] at fl
  rw [hfr] at fr
  apply liftObstruction width (by omega) cert (v+1)
  refine ⟨endSlot (by omega) hl₁, ?_, hl₂₄.trans fl, ?_⟩
  · have he : v+1+u-1 = u+v := by omega
    rw [he]
    exact endSlot (by omega) hr₁
  · have he : v+1+u-24 = u+v-24+1 := by omega
    rw [he]
    exact hr₂₄.trans fr

private theorem baseProof : 6 ≤ C (1811233322-23) 1811233322 := by
  have h : ({1811233315,1811233314,1811233311,1811233306,1811233302,1811233299 } : Finset Nat) ⊆
      ((Finset.Icc (1811233322-23) 1811233322).filter fun n => ((n^2-n+4)/2).Prime) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨by decide, p1640283059777327957⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p1640283057966094643⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p1640283052532394707⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p1640283043476228167⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p1640283036231294953⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p1640283030797595053⟩
  exact (by decide : 6 ≤ ({1811233315,1811233314,1811233311,1811233306,1811233302,1811233299 } : Finset Nat).card).trans (Finset.card_le_card h)

private theorem excludeSymmetric {v : Nat} (hv : 1811233322 ≤ v)
    (strict : ∀ d : Nat, 1 ≤ d → d ≤ 1811233322-49 →
      max (C (1811233322-d+1) 1811233322) (C (v-d+1) v) < C (1811233322+v-d+1) (1811233322+v) ∧
      C (1811233322-d+1) 1811233322 < C (v+1) (v+d)) : False :=
  contradictStrict (by decide) hv (by decide) shortTable baseProof strict


/-- The remaining range below width 1,811,233,322. -/
def H1 : Prop :=
  ∀ u v : Nat, 1957008 < u → u < 1811233322 → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

/-- The remaining range above width 1,811,233,322. -/
def H2 : Prop :=
  ∀ u v : Nat, 1811233322 < u → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro lower upper u v hu hv wheelU wheelV strict
  rcases lt_trichotomy u 1811233322 with h | h | h
  · exact lower u v hu h hv wheelU wheelV strict
  · subst u
    exact (excludeSymmetric hv strict).elim
  · exact upper u v h hv wheelU wheelV strict

end OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1
