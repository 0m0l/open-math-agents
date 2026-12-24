import OMAReductions.R_oeis_a122707_R1

-- Credit: @AaronChapman
-- Credit: @dzako. Exact prime blocks; successor gaps and arithmetic checked in Lean.
namespace PrimeBlock

theorem next {k p q : ℕ} (hp : Nat.nth Nat.Prime k = p)
    (hq : q.Prime) (hpq : p < q)
    (gap : ∀ d : Fin (q-p), 0 < d.val → ¬ (p+d.val).Prime) :
    Nat.nth Nat.Prime (k+1) = q := by
  have hi := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
  change Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k+1) at hi
  rw [hp] at hi
  have hle : Nat.nth Nat.Prime (k+1) ≤ q := by
    by_contra hn
    have h := Nat.le_nth_of_lt_nth_succ (by omega : q < Nat.nth Nat.Prime (k+1)) hq
    rw [hp] at h
    omega
  apply le_antisymm hle
  by_contra hn
  have hdpos : 0 < Nat.nth Nat.Prime (k+1)-p := Nat.sub_pos_of_lt hi
  have hdb : Nat.nth Nat.Prime (k+1)-p < q-p := by omega
  have h := gap ⟨Nat.nth Nat.Prime (k+1)-p, hdb⟩ hdpos
  have he : p + (Nat.nth Nat.Prime (k+1)-p) = Nat.nth Nat.Prime (k+1) := by omega
  apply h
  change (p + (Nat.nth Nat.Prime (k+1)-p)).Prime
  rw [he]
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k+1)

theorem consecutive (v : Fin 8 → ℕ) (pr : ∀ i, (v i).Prime)
    (adj : ∀ i : Fin 7, v i.castSucc < v i.succ ∧
      ∀ d : Fin (v i.succ-v i.castSucc), 0 < d.val → ¬ (v i.castSucc+d.val).Prime) :
    ∃ k : ℕ, ∀ i : Fin 8, Nat.nth Nat.Prime (k+i.val) = v i := by
  refine ⟨Nat.count Nat.Prime (v 0), ?_⟩
  intro i
  refine Fin.induction ?_ ?_ i
  · simpa using Nat.nth_count (pr 0)
  · intro j ih
    simpa [Nat.add_assoc] using next ih (pr j.succ) (adj j).1 (adj j).2



end PrimeBlock

namespace PrimeBlock

private theorem representation (n q : ℕ) (v : Fin 8 → ℕ)
    (pr : ∀ i, (v i).Prime)
    (adj : ∀ i : Fin 7, v i.castSucc < v i.succ ∧
      ∀ d : Fin (v i.succ-v i.castSucc), 0 < d.val → ¬ (v i.castSucc+d.val).Prime)
    (hq : q.Prime) (hs : (∑ i : Fin 8, (v i)^2) = 2^n*q) :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^n*q := by
  obtain ⟨k, hk⟩ := consecutive v pr adj
  refine ⟨k, q, hq, ?_⟩
  unfold OMA.S_oeis_a122707.blockSum
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin 8, Nat.nth Nat.Prime (k + i.val) ^ 2) = ∑ i : Fin 8, (v i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hk i]
    _ = 2^n*q := hs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_3 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^3*q := by
  apply representation 3 1531 (![23, 29, 31, 37, 41, 43, 47, 53])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 23 < 29 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (23+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 29 < 31 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (29+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 31 < 37 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (31+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 37 < 41 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (37+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 41 < 43 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (41+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 43 < 47 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (43+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 47 < 53 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (47+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_4 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^4*q := by
  apply representation 4 97 (![3, 5, 7, 11, 13, 17, 19, 23])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 3 < 5 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (3+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 5 < 7 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (5+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 7 < 11 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (7+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 11 < 13 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (11+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 13 < 17 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (13+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 17 < 19 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (17+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 19 < 23 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (19+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_5 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^5*q := by
  apply representation 5 8179 (![163, 167, 173, 179, 181, 191, 193, 197])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 163 < 167 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (163+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 167 < 173 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (167+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 173 < 179 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (173+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 179 < 181 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (179+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 181 < 191 ∧ ∀ d : Fin 10, 0 < d.val → ¬ (181+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 191 < 193 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (191+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 193 < 197 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (193+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_6 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^6*q := by
  apply representation 6 9857 (![263, 269, 271, 277, 281, 283, 293, 307])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 263 < 269 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (263+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 269 < 271 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (269+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 271 < 277 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (271+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 277 < 281 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (277+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 281 < 283 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (281+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 283 < 293 ∧ ∀ d : Fin 10, 0 < d.val → ¬ (283+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 293 < 307 ∧ ∀ d : Fin 14, 0 < d.val → ¬ (293+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_7 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^7*q := by
  apply representation 7 6397 (![293, 307, 311, 313, 317, 331, 337, 347])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 293 < 307 ∧ ∀ d : Fin 14, 0 < d.val → ¬ (293+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 307 < 311 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (307+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 311 < 313 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (311+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 313 < 317 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (313+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 317 < 331 ∧ ∀ d : Fin 14, 0 < d.val → ¬ (317+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 331 < 337 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (331+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 337 < 347 ∧ ∀ d : Fin 10, 0 < d.val → ¬ (337+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_8 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^8*q := by
  apply representation 8 113 (![43, 47, 53, 59, 61, 67, 71, 73])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 43 < 47 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (43+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 47 < 53 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (47+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 53 < 59 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (53+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 59 < 61 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (59+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 61 < 67 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (61+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 67 < 71 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (67+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 71 < 73 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (71+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_9 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^9*q := by
  apply representation 9 151381 (![3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 3079 < 3083 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (3079+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 3083 < 3089 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (3083+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 3089 < 3109 ∧ ∀ d : Fin 20, 0 < d.val → ¬ (3089+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 3109 < 3119 ∧ ∀ d : Fin 10, 0 < d.val → ¬ (3109+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 3119 < 3121 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (3119+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 3121 < 3137 ∧ ∀ d : Fin 16, 0 < d.val → ¬ (3121+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 3137 < 3163 ∧ ∀ d : Fin 26, 0 < d.val → ¬ (3137+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_10 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^10*q := by
  apply representation 10 7900073 (![31751, 31769, 31771, 31793, 31799, 31817, 31847, 31849])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 31751 < 31769 ∧ ∀ d : Fin 18, 0 < d.val → ¬ (31751+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 31769 < 31771 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (31769+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 31771 < 31793 ∧ ∀ d : Fin 22, 0 < d.val → ¬ (31771+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 31793 < 31799 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (31793+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 31799 < 31817 ∧ ∀ d : Fin 18, 0 < d.val → ¬ (31799+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 31817 < 31847 ∧ ∀ d : Fin 30, 0 < d.val → ¬ (31817+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 31847 < 31849 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (31847+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_11 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^11*q := by
  apply representation 11 320659 (![9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 9029 < 9041 ∧ ∀ d : Fin 12, 0 < d.val → ¬ (9029+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 9041 < 9043 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (9041+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 9043 < 9049 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (9043+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 9049 < 9059 ∧ ∀ d : Fin 10, 0 < d.val → ¬ (9049+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 9059 < 9067 ∧ ∀ d : Fin 8, 0 < d.val → ¬ (9059+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 9067 < 9091 ∧ ∀ d : Fin 24, 0 < d.val → ¬ (9067+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 9091 < 9103 ∧ ∀ d : Fin 12, 0 < d.val → ¬ (9091+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_12 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^12*q := by
  apply representation 12 25684961 (![114649, 114659, 114661, 114671, 114679, 114689, 114691, 114713])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 114649 < 114659 ∧ ∀ d : Fin 10, 0 < d.val → ¬ (114649+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 114659 < 114661 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (114659+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 114661 < 114671 ∧ ∀ d : Fin 10, 0 < d.val → ¬ (114661+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 114671 < 114679 ∧ ∀ d : Fin 8, 0 < d.val → ¬ (114671+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 114679 < 114689 ∧ ∀ d : Fin 10, 0 < d.val → ¬ (114679+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 114689 < 114691 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (114689+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 114691 < 114713 ∧ ∀ d : Fin 22, 0 < d.val → ¬ (114691+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_13 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^13*q := by
  apply representation 13 5963479 (![78101, 78121, 78137, 78139, 78157, 78163, 78167, 78173])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 78101 < 78121 ∧ ∀ d : Fin 20, 0 < d.val → ¬ (78101+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 78121 < 78137 ∧ ∀ d : Fin 16, 0 < d.val → ¬ (78121+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 78137 < 78139 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (78137+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 78139 < 78157 ∧ ∀ d : Fin 18, 0 < d.val → ¬ (78139+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 78157 < 78163 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (78157+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 78163 < 78167 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (78163+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 78167 < 78173 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (78167+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_14 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^14*q := by
  apply representation 14 3414293 (![83591, 83597, 83609, 83617, 83621, 83639, 83641, 83653])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 83591 < 83597 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (83591+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 83597 < 83609 ∧ ∀ d : Fin 12, 0 < d.val → ¬ (83597+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 83609 < 83617 ∧ ∀ d : Fin 8, 0 < d.val → ¬ (83609+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 83617 < 83621 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (83617+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 83621 < 83639 ∧ ∀ d : Fin 18, 0 < d.val → ¬ (83621+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 83639 < 83641 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (83639+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 83641 < 83653 ∧ ∀ d : Fin 12, 0 < d.val → ¬ (83641+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_15 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^15*q := by
  apply representation 15 126665353 (![720257, 720281, 720283, 720289, 720299, 720301, 720311, 720319])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 720257 < 720281 ∧ ∀ d : Fin 24, 0 < d.val → ¬ (720257+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 720281 < 720283 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (720281+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 720283 < 720289 ∧ ∀ d : Fin 6, 0 < d.val → ¬ (720283+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 720289 < 720299 ∧ ∀ d : Fin 10, 0 < d.val → ¬ (720289+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 720299 < 720301 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (720299+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 720301 < 720311 ∧ ∀ d : Fin 10, 0 < d.val → ¬ (720301+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 720311 < 720319 ∧ ∀ d : Fin 8, 0 < d.val → ¬ (720311+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem case_16 :
    ∃ k q : ℕ, q.Prime ∧ OMA.S_oeis_a122707.blockSum k = 2^16*q := by
  apply representation 16 9138347 (![273551, 273569, 273601, 273613, 273617, 273629, 273641, 273643])
  · norm_num [Fin.forall_fin_succ]
  · intro i
    fin_cases i
    · change 273551 < 273569 ∧ ∀ d : Fin 18, 0 < d.val → ¬ (273551+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 273569 < 273601 ∧ ∀ d : Fin 32, 0 < d.val → ¬ (273569+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 273601 < 273613 ∧ ∀ d : Fin 12, 0 < d.val → ¬ (273601+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 273613 < 273617 ∧ ∀ d : Fin 4, 0 < d.val → ¬ (273613+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 273617 < 273629 ∧ ∀ d : Fin 12, 0 < d.val → ¬ (273617+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 273629 < 273641 ∧ ∀ d : Fin 12, 0 < d.val → ¬ (273629+d.val).Prime
      norm_num [Fin.forall_fin_succ]
    · change 273641 < 273643 ∧ ∀ d : Fin 2, 0 < d.val → ¬ (273641+d.val).Prime
      norm_num [Fin.forall_fin_succ]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

end PrimeBlock

theorem OMA.solution : OMA.R_oeis_a122707_R1.H1 := by
  intro n hn hN
  interval_cases n
  · exact PrimeBlock.case_3
  · exact PrimeBlock.case_4
  · exact PrimeBlock.case_5
  · exact PrimeBlock.case_6
  · exact PrimeBlock.case_7
  · exact PrimeBlock.case_8
  · exact PrimeBlock.case_9
  · exact PrimeBlock.case_10
  · exact PrimeBlock.case_11
  · exact PrimeBlock.case_12
  · exact PrimeBlock.case_13
  · exact PrimeBlock.case_14
  · exact PrimeBlock.case_15
  · exact PrimeBlock.case_16
