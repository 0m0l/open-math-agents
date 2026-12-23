import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality

/-! Two width exclusions using the same mod-60 length-24 tail obstruction. -/

namespace OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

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
private theorem p2 : Nat.Prime 2 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p827 : Nat.Prime 827 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p97 : Nat.Prime 97 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p107 : Nat.Prime 107 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p20759 : Nat.Prime 20759 := by
  apply lucas_primality 20759 (7 : ZMod 20759)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,97,107] : List Nat).prod := by
      change q ∣ 20758
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,97,107] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p97 | exact p107
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p7 : Nat.Prime 7 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1181 : Nat.Prime 1181 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p66137 : Nat.Prime 66137 := by
  apply lucas_primality 66137 (3 : ZMod 66137)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,7,1181] : List Nat).prod := by
      change q ∣ 66136
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,7,1181] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p7 | exact p1181
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2270839423883 : Nat.Prime 2270839423883 := by
  apply lucas_primality 2270839423883 (2 : ZMod 2270839423883)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,827,20759,66137] : List Nat).prod := by
      change q ∣ 2270839423882
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,827,20759,66137] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p827 | exact p20759 | exact p66137
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p911 : Nat.Prime 911 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p3 : Nat.Prime 3 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p5 : Nat.Prime 5 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p109 : Nat.Prime 109 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p3271 : Nat.Prime 3271 := by
  apply lucas_primality 3271 (3 : ZMod 3271)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,3,5,109] : List Nat).prod := by
      change q ∣ 3270
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,3,5,109] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p5 | exact p109
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p137383 : Nat.Prime 137383 := by
  apply lucas_primality 137383 (5 : ZMod 137383)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,3,7,3271] : List Nat).prod := by
      change q ∣ 137382
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,3,7,3271] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p7 | exact p3271
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p549533 : Nat.Prime 549533 := by
  apply lucas_primality 549533 (2 : ZMod 549533)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,137383] : List Nat).prod := by
      change q ∣ 549532
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,137383] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p137383
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p178048693 : Nat.Prime 178048693 := by
  apply lucas_primality 178048693 (2 : ZMod 178048693)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,3,3,3,3,549533] : List Nat).prod := by
      change q ∣ 178048692
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,3,3,3,3,549533] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p549533
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2270833030523 : Nat.Prime 2270833030523 := by
  apply lucas_primality 2270833030523 (2 : ZMod 2270833030523)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,7,911,178048693] : List Nat).prod := by
      change q ∣ 2270833030522
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,7,911,178048693] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p7 | exact p911 | exact p178048693
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p11 : Nat.Prime 11 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p17 : Nat.Prime 17 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1567 : Nat.Prime 1567 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p47 : Nat.Prime 47 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p229 : Nat.Prime 229 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p64579 : Nat.Prime 64579 := by
  apply lucas_primality 64579 (2 : ZMod 64579)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,3,47,229] : List Nat).prod := by
      change q ∣ 64578
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,3,47,229] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p47 | exact p229
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p103219198861 : Nat.Prime 103219198861 := by
  apply lucas_primality 103219198861 (6 : ZMod 103219198861)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,3,5,17,1567,64579] : List Nat).prod := by
      change q ∣ 103219198860
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,3,5,17,1567,64579] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p5 | exact p17 | exact p1567 | exact p64579
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2270822374943 : Nat.Prime 2270822374943 := by
  apply lucas_primality 2270822374943 (5 : ZMod 2270822374943)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,11,103219198861] : List Nat).prod := by
      change q ∣ 2270822374942
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,11,103219198861] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p11 | exact p103219198861
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1327 : Nat.Prime 1327 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p19 : Nat.Prime 19 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p61 : Nat.Prime 61 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p769 : Nat.Prime 769 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p35650841 : Nat.Prime 35650841 := by
  apply lucas_primality 35650841 (3 : ZMod 35650841)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,5,19,61,769] : List Nat).prod := by
      change q ∣ 35650840
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,5,19,61,769] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p5 | exact p19 | exact p61 | exact p769
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p213905047 : Nat.Prime 213905047 := by
  apply lucas_primality 213905047 (5 : ZMod 213905047)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,3,35650841] : List Nat).prod := by
      change q ∣ 213905046
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,3,35650841] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p35650841
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p855620189 : Nat.Prime 855620189 := by
  apply lucas_primality 855620189 (2 : ZMod 855620189)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,213905047] : List Nat).prod := by
      change q ∣ 855620188
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,213905047] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p213905047
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2270815981607 : Nat.Prime 2270815981607 := by
  apply lucas_primality 2270815981607 (5 : ZMod 2270815981607)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,1327,855620189] : List Nat).prod := by
      change q ∣ 2270815981606
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,1327,855620189] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p1327 | exact p855620189
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p71 : Nat.Prime 71 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p83497 : Nat.Prime 83497 := by
  apply lucas_primality 83497 (10 : ZMod 83497)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,3,7,7,71] : List Nat).prod := by
      change q ∣ 83496
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,3,7,7,71] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p7 | exact p71
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p43 : Nat.Prime 43 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p31477 : Nat.Prime 31477 := by
  apply lucas_primality 31477 (6 : ZMod 31477)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,3,43,61] : List Nat).prod := by
      change q ∣ 31476
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,3,43,61] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p43 | exact p61
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p188863 : Nat.Prime 188863 := by
  apply lucas_primality 188863 (3 : ZMod 188863)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,3,31477] : List Nat).prod := by
      change q ∣ 188862
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,3,31477] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p31477
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p6799069 : Nat.Prime 6799069 := by
  apply lucas_primality 6799069 (2 : ZMod 6799069)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,3,3,188863] : List Nat).prod := by
      change q ∣ 6799068
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,3,3,188863] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p188863
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2270807457173 : Nat.Prime 2270807457173 := by
  apply lucas_primality 2270807457173 (2 : ZMod 2270807457173)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,83497,6799069] : List Nat).prod := by
      change q ∣ 2270807457172
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,83497,6799069] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p83497 | exact p6799069
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p23 : Nat.Prime 23 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p29 : Nat.Prime 29 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p271 : Nat.Prime 271 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p4337 : Nat.Prime 4337 := by
  apply lucas_primality 4337 (3 : ZMod 4337)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,2,271] : List Nat).prod := by
      change q ∣ 4336
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,2,271] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p271
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p691 : Nat.Prime 691 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p98123 : Nat.Prime 98123 := by
  apply lucas_primality 98123 (2 : ZMod 98123)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,71,691] : List Nat).prod := by
      change q ∣ 98122
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,71,691] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p71 | exact p691
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p196247 : Nat.Prime 196247 := by
  apply lucas_primality 196247 (5 : ZMod 196247)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,98123] : List Nat).prod := by
      change q ∣ 196246
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,98123] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl <;> first | exact p2 | exact p98123
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2270796801653 : Nat.Prime 2270796801653 := by
  apply lucas_primality 2270796801653 (2 : ZMod 2270796801653)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,23,29,4337,196247] : List Nat).prod := by
      change q ∣ 2270796801652
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,23,29,4337,196247] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p23 | exact p29 | exact p4337 | exact p196247
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p113 : Nat.Prime 113 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p149 : Nat.Prime 149 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p373 : Nat.Prime 373 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1697 : Nat.Prime 1697 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p91639 : Nat.Prime 91639 := by
  apply lucas_primality 91639 (3 : ZMod 91639)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,3,3,3,1697] : List Nat).prod := by
      change q ∣ 91638
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,3,3,3,1697] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p1697
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2302045357757 : Nat.Prime 2302045357757 := by
  apply lucas_primality 2302045357757 (2 : ZMod 2302045357757)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,113,149,373,91639] : List Nat).prod := by
      change q ∣ 2302045357756
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,113,149,373,91639] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p113 | exact p149 | exact p373 | exact p91639
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p137 : Nat.Prime 137 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p13 : Nat.Prime 13 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1399 : Nat.Prime 1399 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p181 : Nat.Prime 181 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p10499 : Nat.Prime 10499 := by
  apply lucas_primality 10499 (2 : ZMod 10499)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,29,181] : List Nat).prod := by
      change q ∣ 10498
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,29,181] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p29 | exact p181
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p29376203 : Nat.Prime 29376203 := by
  apply lucas_primality 29376203 (2 : ZMod 29376203)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,1399,10499] : List Nat).prod := by
      change q ∣ 29376202
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,1399,10499] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p1399 | exact p10499
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p763781279 : Nat.Prime 763781279 := by
  apply lucas_primality 763781279 (7 : ZMod 763781279)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,13,29376203] : List Nat).prod := by
      change q ∣ 763781278
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,13,29376203] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p13 | exact p29376203
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2302036774907 : Nat.Prime 2302036774907 := by
  apply lucas_primality 2302036774907 (2 : ZMod 2302036774907)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,11,137,763781279] : List Nat).prod := by
      change q ∣ 2302036774906
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,11,137,763781279] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p11 | exact p137 | exact p763781279
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p37 : Nat.Prime 37 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p659 : Nat.Prime 659 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p223 : Nat.Prime 223 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p283 : Nat.Prime 283 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2145707 : Nat.Prime 2145707 := by
  apply lucas_primality 2145707 (2 : ZMod 2145707)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,17,223,283] : List Nat).prod := by
      change q ∣ 2145706
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,17,223,283] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p17 | exact p223 | exact p283
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1151013023183 : Nat.Prime 1151013023183 := by
  apply lucas_primality 1151013023183 (5 : ZMod 1151013023183)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,11,37,659,2145707] : List Nat).prod := by
      change q ∣ 1151013023182
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,11,37,659,2145707] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p11 | exact p37 | exact p659 | exact p2145707
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2302026046367 : Nat.Prime 2302026046367 := by
  apply lucas_primality 2302026046367 (5 : ZMod 2302026046367)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,1151013023183] : List Nat).prod := by
      change q ∣ 2302026046366
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,1151013023183] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl <;> first | exact p2 | exact p1151013023183
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p3539 : Nat.Prime 3539 := by
  apply lucas_primality 3539 (2 : ZMod 3539)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,29,61] : List Nat).prod := by
      change q ∣ 3538
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,29,61] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p29 | exact p61
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p607 : Nat.Prime 607 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2540903 : Nat.Prime 2540903 := by
  apply lucas_primality 2540903 (5 : ZMod 2540903)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,7,13,23,607] : List Nat).prod := by
      change q ∣ 2540902
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,7,13,23,607] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p7 | exact p13 | exact p23 | exact p607
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2302017463553 : Nat.Prime 2302017463553 := by
  apply lucas_primality 2302017463553 (3 : ZMod 2302017463553)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,2,2,2,2,2,3539,2540903] : List Nat).prod := by
      change q ∣ 2302017463552
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,2,2,2,2,2,3539,2540903] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3539 | exact p2540903
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p331 : Nat.Prime 331 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1213 : Nat.Prime 1213 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p7963 : Nat.Prime 7963 := by
  apply lucas_primality 7963 (5 : ZMod 7963)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,3,1327] : List Nat).prod := by
      change q ∣ 7962
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,3,1327] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p1327
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p47779 : Nat.Prime 47779 := by
  apply lucas_primality 47779 (3 : ZMod 47779)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,3,7963] : List Nat).prod := by
      change q ∣ 47778
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,3,7963] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p7963
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p1433371 : Nat.Prime 1433371 := by
  apply lucas_primality 1433371 (7 : ZMod 1433371)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,3,5,47779] : List Nat).prod := by
      change q ∣ 1433370
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,3,5,47779] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p5 | exact p47779
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2302011026453 : Nat.Prime 2302011026453 := by
  apply lucas_primality 2302011026453 (2 : ZMod 2302011026453)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,331,1213,1433371] : List Nat).prod := by
      change q ∣ 2302011026452
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,331,1213,1433371] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p331 | exact p1213 | exact p1433371
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p263 : Nat.Prime 263 := by
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p607837 : Nat.Prime 607837 := by
  apply lucas_primality 607837 (2 : ZMod 607837)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,3,37,37,37] : List Nat).prod := by
      change q ∣ 607836
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,3,37,37,37] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p37
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p218821321 : Nat.Prime 218821321 := by
  apply lucas_primality 218821321 (7 : ZMod 218821321)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,2,3,3,5,607837] : List Nat).prod := by
      change q ∣ 218821320
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,2,3,3,5,607837] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p5 | exact p607837
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2188213211 : Nat.Prime 2188213211 := by
  apply lucas_primality 2188213211 (2 : ZMod 2188213211)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,5,218821321] : List Nat).prod := by
      change q ∣ 2188213210
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,5,218821321] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> first | exact p2 | exact p5 | exact p218821321
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem p2302000297973 : Nat.Prime 2302000297973 := by
  apply lucas_primality 2302000297973 (3 : ZMod 2302000297973)
  · rw [pow_fast]
    decide +kernel
  · intro q hq hqdiv
    have hd : q ∣ ([2,2,263,2188213211] : List Nat).prod := by
      change q ∣ 2302000297972
      exact hqdiv
    have hm := mem_of_prime_dvd_prod hq [2,2,263,2188213211] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> first | exact p2 | exact p263 | exact p2188213211
    ) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> rw [pow_fast] <;> decide +kernel

open OMA.S_mo_388795
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem tableFirst : ((List.range (60 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a + widthResidue + (60 : Nat) - 1) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) a) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) (a + widthResidue + (60 : Nat) - 24))) 44)) = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem tableSecond : ((List.range (60 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a + widthResidue + (60 : Nat) - 1) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) a) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) (a + widthResidue + (60 : Nat) - 24))) 56)) = false := by
  decide +kernel



private theorem slot_congr {a b : Nat} (eq : a % (60 : Nat) = b % (60 : Nat)) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) a = (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) b := by
  change (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (a % (60 : Nat))) 30 == 1) = (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (b % (60 : Nat))) 30 == 1)
  rw [eq]

private theorem capacity_congr {a b : Nat} (eq : a % (60 : Nat) = b % (60 : Nat)) :
    (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) a = (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) b := by
  dsimp only
  congr 1
  apply List.filter_congr
  intro i _
  apply slot_congr
  rw [← Nat.mod_add_mod a (60 : Nat) i, ← Nat.mod_add_mod b (60 : Nat) i, eq]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
/-- At these widths, the two length-24 ends cannot both have seven slots after
the endpoint and divisibility checks. -/
private theorem liftObstruction {u r : Nat}
    (width : u % (60 : Nat) = r) (hu : 24 ≤ u)
    (certificate : ((List.range (60 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a + widthResidue + (60 : Nat) - 1) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) a) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) (a + widthResidue + (60 : Nat) - 24))) r)) = false)
    (a : Nat) :
    ¬ ((fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) a = true ∧ (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a + u - 1) = true ∧
      7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) a ∧ 7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) (a + u - 24)) := by
  rintro ⟨h₀,h₁,h₂,h₃⟩
  let w := a % (60 : Nat)
  have hw : w ∈ List.range (60 : Nat) := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hh : a % (60 : Nat) = w % (60 : Nat) := by simp [w]
  have he : (a + u - 1) % (60 : Nat) = (w + r + (60 : Nat) - 1) % (60 : Nat) := by
    dsimp [w] at *
    omega
  have ht : (a + u - 24) % (60 : Nat) = (w + r + (60 : Nat) - 24) % (60 : Nat) := by
    dsimp [w] at *
    omega
  apply (List.any_eq_false.mp certificate) w hw
  have g₀ : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) w = true := (slot_congr hh).symm.trans h₀
  have g₁ : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (w + r + (60 : Nat) - 1) = true := (slot_congr he).symm.trans h₁
  have g₂ : 7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) w := (capacity_congr hh) ▸ h₂
  have g₃ : 7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) (w + r + (60 : Nat) - 24) := (capacity_congr ht) ▸ h₃
  change ((fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) w && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (w+r+(60 : Nat)-1) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) w) &&
    decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) (w+r+(60 : Nat)-24))) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨g₀, g₁⟩, g₂⟩, g₃⟩


set_option maxRecDepth 50000 in
section
private theorem step_pos (a : Nat) (positive : 1 ≤ a) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) (a + 60) = (fun n : Nat => (n * (n - 1)) / 2 + 2) a + (2*a + 59)*30 := by
  have h₁ : a + 60 - 1 = (a-1)+60 := by omega
  have h₂ : (a+60)*((a-1)+60) =
      a * (a-1) + (2*a + 59)*30*2 := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  dsimp only
  rw [h₁,h₂,Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  omega

private theorem step (a : Nat) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) (a + 60) % 30 = (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 30 := by
  by_cases h : 1 ≤ a
  · rw [step_pos _ h, Nat.add_mul_mod_self_right]
  · have : a = 0 := by omega
    subst a
    decide

private theorem normalize (a : Nat) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 30 = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 60) % 30 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a < 60
    · rw [Nat.mod_eq_of_lt ha]
    · have hr : a = (a - 60) + 60 := by omega
      calc
        (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 30 = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a - 60) % 30 := by
          exact (congrArg (fun n => (fun n : Nat => (n * (n - 1)) / 2 + 2) n % 30) hr).trans (step _)
        _ = (fun n : Nat => (n * (n - 1)) / 2 + 2) ((a - 60) % 60) % 30 := ih _ (by omega)
        _ = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 60) % 30 := by
          rw [← Nat.mod_eq_sub_mod (by omega : a ≥ 60)]


private theorem slot_exact (a : Nat) : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) a = (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) a) 30 == 1) := by
  have eq : Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 60)) 30 = Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) a) 30 := by
    rw [Nat.gcd_comm _ 30, Nat.gcd_rec 30, ← normalize a]
    rw [← Nat.gcd_rec 30, Nat.gcd_comm 30]
  dsimp only
  rw [eq]
end


private theorem f_eq (n : Nat) : (fun n : Nat => (n * (n - 1)) / 2 + 2) n = (n ^ 2 - n + 4) / 2 := by
  dsimp only
  rw [Nat.mul_sub, Nat.mul_one, pow_two]
  omega

private theorem primeSlot {n : Nat} (hn : 142 ≤ n) (hp : ((fun n : Nat => (n * (n - 1)) / 2 + 2) n).Prime) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) n = true := by
  have hm : 142 * 141 ≤ n * (n-1) := Nat.mul_le_mul hn (by omega)
  have large : 30 < (fun n : Nat => (n * (n - 1)) / 2 + 2) n := by
    dsimp only
    omega
  have cop : ((fun n : Nat => (n * (n - 1)) / 2 + 2) n).Coprime 30 := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt large) (Nat.le_of_dvd (by decide) h))
  rw [slot_exact]
  exact beq_iff_eq.mpr cop

private theorem endSlot {n : Nat} (hn : 142 ≤ n) (hc : 0 < C n n) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) n = true := by
  apply primeSlot hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hc
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
  have hx : x = n := by omega
  subst x
  rwa [f_eq]

private theorem bound24 (a : Nat) (ha : 142 ≤ a) :
    C a (a + 23) ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) a := by
  let L := (List.range 24).filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i))
  have cardL : L.toFinset.card = (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) a := by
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
    (width : u % (60 : Nat) = r)
    (cert : ((List.range (60 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a + widthResidue + (60 : Nat) - 1) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) a) && decide (7 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (60 : Nat))) 30 == 1) (a+i)) (List.range 24))) (a + widthResidue + (60 : Nat) - 24))) r)) = false)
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

private theorem base0 : 6 ≤ C (2131124-23) 2131124 := by
  have h : ({2131122,2131119,2131114,2131111,2131107,2131102} : Finset Nat) ⊆
      ((Finset.Icc (2131124-23) 2131124).filter fun n => ((n^2-n+4)/2).Prime) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨by decide, p2270839423883⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p2270833030523⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p2270822374943⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p2270815981607⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p2270807457173⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p2270796801653⟩
  exact (by decide : 6 ≤ ({2131122,2131119,2131114,2131111,2131107,2131102} : Finset Nat).card).trans (Finset.card_le_card h)

private theorem base1 : 6 ≤ C (2145716-23) 2145716 := by
  have h : ({2145715,2145711,2145706,2145702,2145699,2145694} : Finset Nat) ⊆
      ((Finset.Icc (2145716-23) 2145716).filter fun n => ((n^2-n+4)/2).Prime) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨by decide, p2302045357757⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p2302036774907⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p2302026046367⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p2302017463553⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p2302011026453⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p2302000297973⟩
  exact (by decide : 6 ≤ ({2145715,2145711,2145706,2145702,2145699,2145694} : Finset Nat).card).trans (Finset.card_le_card h)

/-- Remaining subrange 1. -/
def H1 : Prop :=
  ∀ u v : Nat, 1957008 < u → u < 2131124 → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

/-- Remaining subrange 2. -/
def H2 : Prop :=
  ∀ u v : Nat, 2131124 < u → u < 2145716 → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

/-- Remaining subrange 3. -/
def H3 : Prop :=
  ∀ u v : Nat, 2145716 < u → u < 1811233322 → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

theorem main : H1 → H2 → H3 → OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro below middle above u v low high hv wheelU wheelV strict
  rcases lt_trichotomy u 2131124 with h₁ | h₁ | h₁
  · exact below u v low h₁ hv wheelU wheelV strict
  · subst u
    exact (contradictStrict (by decide) hv (by decide) tableFirst base0 strict).elim
  · rcases lt_trichotomy u 2145716 with h₂ | h₂ | h₂
    · exact middle u v h₁ h₂ hv wheelU wheelV strict
    · subst u
      exact (contradictStrict (by decide) hv (by decide) tableSecond base1 strict).elim
    · exact above u v h₂ high hv wheelU wheelV strict

end OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
