import OMAReductions.R_oeis_a360204_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a360204.R1.H1: hypothesis H1 of reduction oeis-a360204.R1
-- Credit: @Stewasev

namespace OMA.Proof_oeis_a360204_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def hasSmallDiv (n : ℕ) : Bool :=
  smallPrimes.any (fun d => decide (2 ≤ d ∧ d < n ∧ n % d = 0))

private theorem not_prime_of_hasSmallDiv {n : ℕ} (h : hasSmallDiv n = true) : ¬ n.Prime := by
  unfold hasSmallDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨d, _, hd⟩ := h
  simp only [decide_eq_true_eq] at hd
  intro hp
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hd.2.2
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private def checkCovered (lo : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | len + 1, ps => (hasSmallDiv lo || ps.contains lo) && checkCovered (lo + 1) len ps

private theorem mem_of_checkCovered {lo len : ℕ} {ps : List ℕ}
    (h : checkCovered lo len ps = true) {p : ℕ} (hlo : lo ≤ p) (hhi : p < lo + len)
    (hp : p.Prime) : p ∈ ps := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    simp only [checkCovered, Bool.and_eq_true, Bool.or_eq_true] at h
    by_cases heq : p = lo
    · subst heq
      rcases h.1 with hdiv | hmem
      · exact False.elim (not_prime_of_hasSmallDiv hdiv hp)
      · exact List.contains_iff_mem.mp hmem
    · exact ih h.2 (by omega) (by omega)

private def witnesses : List (ℕ × ℕ × ℕ) := [
  (179, 2, 32029),
  (181, 2, 32749),
  (191, 2, 36479),
  (193, 2, 37243),
  (197, 2, 38803),
  (199, 2, 39581),
  (211, 2, 44519),
  (223, 2, 49727),
  (227, 2, 51521),
  (229, 2, 52433),
  (233, 2, 54287),
  (239, 2, 57119),
  (241, 2, 58073),
  (251, 2, 62989),
  (257, 2, 66047),
  (263, 2, 69163),
  (269, 2, 72353),
  (271, 2, 73433),
  (277, 2, 76717),
  (281, 2, 78941),
  (283, 2, 80077),
  (293, 2, 85847),
  (307, 2, 94229),
  (311, 2, 96703),
  (313, 2, 97967),
  (317, 2, 100483),
  (331, 2, 109547),
  (337, 2, 113567),
  (347, 2, 120401),
  (349, 2, 121789),
  (353, 2, 124601),
  (359, 2, 128879),
  (367, 2, 134683),
  (373, 2, 139123),
  (379, 2, 143629),
  (383, 2, 146683),
  (389, 2, 151303),
  (397, 2, 157579),
  (401, 2, 160789),
  (409, 2, 167269),
  (419, 2, 175543),
  (421, 2, 177239),
  (431, 2, 185753),
  (433, 2, 187477),
  (439, 2, 192697),
  (443, 2, 196247),
  (449, 2, 201599),
  (457, 2, 208843),
  (461, 2, 212507),
  (463, 2, 214363),
  (467, 2, 218087),
  (479, 2, 229433),
  (487, 2, 237163),
  (491, 2, 241079),
  (499, 2, 248987),
  (503, 2, 253003),
  (509, 2, 259033),
  (521, 2, 271429),
  (523, 2, 273527),
  (541, 2, 292679),
  (547, 2, 299197),
  (557, 2, 310243),
  (563, 2, 316961),
  (569, 2, 323759),
  (571, 2, 326023),
  (577, 2, 332921),
  (587, 2, 344567),
  (593, 2, 351643),
  (599, 2, 358793),
  (601, 2, 361183),
  (607, 2, 368447),
  (613, 2, 375761),
  (617, 2, 380657),
  (619, 2, 383153),
  (631, 2, 398149),
  (641, 2, 410857),
  (643, 2, 413443),
  (647, 2, 418603),
  (653, 2, 426407),
  (659, 2, 434267),
  (661, 2, 436913),
  (673, 2, 452923),
  (677, 2, 458327),
  (683, 2, 466483),
  (691, 2, 477469),
  (701, 2, 491377),
  (709, 2, 502669),
  (719, 2, 516959),
  (727, 2, 528527),
  (733, 2, 537287),
  (739, 2, 546109),
  (743, 2, 552047),
  (751, 2, 563999),
  (757, 2, 573047),
  (761, 2, 579119),
  (769, 2, 591341),
  (773, 2, 597523),
  (787, 2, 619363),
  (797, 2, 635207),
  (809, 2, 654439),
  (811, 2, 657719),
  (821, 2, 674017),
  (823, 2, 677323),
  (827, 2, 683923),
  (829, 2, 687233),
  (839, 2, 703907),
  (853, 2, 727589),
  (857, 2, 734443),
  (859, 2, 737873),
  (863, 2, 744767),
  (877, 2, 769123),
  (881, 2, 776159),
  (883, 2, 779663),
  (887, 2, 786763),
  (907, 2, 822631),
  (911, 2, 829883),
  (919, 2, 844553),
  (929, 2, 863017),
  (937, 2, 877949),
  (941, 2, 885473),
  (947, 2, 896803),
  (953, 2, 908197),
  (967, 2, 935071),
  (971, 2, 942827),
  (977, 2, 954517),
  (983, 2, 966271),
  (991, 2, 982067),
  (997, 2, 993997),
  (37, 3, 50651),
  (41, 3, 68917),
  (43, 3, 79493),
  (47, 3, 103813),
  (53, 3, 148873),
  (59, 3, 205357),
  (61, 3, 226943),
  (67, 3, 300761),
  (71, 3, 357883),
  (73, 3, 389003),
  (79, 3, 493027),
  (83, 3, 571783),
  (89, 3, 704947),
  (97, 3, 912649),
  (17, 4, 83497),
  (19, 4, 130307),
  (23, 4, 279823),
  (29, 4, 707279),
  (31, 4, 923513),
  (11, 5, 161047),
  (13, 5, 371291),
  (7, 6, 117643),
  (5, 7, 78121),
  (7, 7, 823541),
  (5, 8, 390581),
  (3, 10, 59029),
  (3, 11, 177131),
  (3, 12, 531383)
]

private theorem witnesses_valid :
    ∀ x ∈ witnesses, x.2.2.Prime ∧ x.1 ^ x.2.1 - 72 ≤ x.2.2 ∧ x.2.2 < x.1 ^ x.2.1 := by
  intro x hx
  simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide, by decide⟩

private def psForK (k : ℕ) : List ℕ :=
  (witnesses.filter (fun x => x.2.1 == k)).map (fun x => x.1)

private def psForKIn (k lo hi : ℕ) : List ℕ :=
  (psForK k).filter (fun x => decide (lo ≤ x ∧ x < hi))

private theorem exists_q_of_mem_psForK {p k : ℕ} (h : p ∈ psForK k) :
    ∃ q : ℕ, q.Prime ∧ p ^ k - 72 ≤ q ∧ q < p ^ k := by
  unfold psForK at h
  rw [List.mem_map] at h
  obtain ⟨⟨p', k', q⟩, hmem, hp'⟩ := h
  simp only at hp'
  rw [List.mem_filter] at hmem
  have hk' : k' = k := by simpa using hmem.2
  subst hp'
  subst hk'
  exact ⟨q, witnesses_valid (p', k', q) hmem.1⟩

private theorem exists_q_of_chunk {k lo len p : ℕ}
    (hcov : checkCovered lo len (psForKIn k lo (lo + len)) = true)
    (hlo : lo ≤ p) (hhi : p < lo + len) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p ^ k - 72 ≤ q ∧ q < p ^ k := by
  have hmem := mem_of_checkCovered hcov hlo hhi hp
  unfold psForKIn at hmem
  exact exists_q_of_mem_psForK (List.mem_filter.mp hmem).1

private theorem cover_k2_0 : checkCovered 178 100 (psForKIn 2 178 278) = true := by decide
private theorem cover_k2_1 : checkCovered 278 100 (psForKIn 2 278 378) = true := by decide
private theorem cover_k2_2 : checkCovered 378 100 (psForKIn 2 378 478) = true := by decide
private theorem cover_k2_3 : checkCovered 478 100 (psForKIn 2 478 578) = true := by decide
private theorem cover_k2_4 : checkCovered 578 100 (psForKIn 2 578 678) = true := by decide
private theorem cover_k2_5 : checkCovered 678 100 (psForKIn 2 678 778) = true := by decide
private theorem cover_k2_6 : checkCovered 778 100 (psForKIn 2 778 878) = true := by decide
private theorem cover_k2_7 : checkCovered 878 123 (psForKIn 2 878 1001) = true := by decide
private theorem cover_k3 : checkCovered 32 69 (psForK 3) = true := by decide
private theorem cover_k4 : checkCovered 14 18 (psForK 4) = true := by decide
private theorem cover_k5 : checkCovered 8 8 (psForK 5) = true := by decide
private theorem cover_k6 : checkCovered 6 5 (psForK 6) = true := by decide
private theorem cover_k7 : checkCovered 5 3 (psForK 7) = true := by decide
private theorem cover_k8 : checkCovered 4 2 (psForK 8) = true := by decide
private theorem cover_k9 : checkCovered 4 1 (psForK 9) = true := by decide
private theorem cover_k10 : checkCovered 3 1 (psForK 10) = true := by decide
private theorem cover_k11 : checkCovered 3 1 (psForK 11) = true := by decide
private theorem cover_k12 : checkCovered 3 1 (psForK 12) = true := by decide

end OMA.Proof_oeis_a360204_R1_H1

open OMA.Proof_oeis_a360204_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a360204_R1.H1 := by
  intro n hlo hhi hodd hpp hnp _hrec hnoq
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, hk, rfl⟩ := hpp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have := Nat.odd_iff.mp hodd
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    exact hnp (by simpa using hp)
  have hk12 : k ≤ 12 := by
    by_contra hgt
    have h13 : 13 ≤ k := by omega
    have h1 : 3 ^ 13 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) h13
    have h2 : 3 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp3 k
    norm_num at h1
    omega
  have hex : ∃ q : ℕ, q.Prime ∧ p ^ k - 72 ≤ q ∧ q < p ^ k := by
    interval_cases k
    · have hp_lb : 178 ≤ p := by
        by_contra h; have : p ≤ 177 := by omega
        have := Nat.pow_le_pow_left this 2; norm_num at this; omega
      have hp_ub : p < 1001 := by
        by_contra h; have : 1001 ≤ p := by omega
        have := Nat.pow_le_pow_left this 2; norm_num at this; omega
      by_cases h0 : p < 278
      · exact exists_q_of_chunk cover_k2_0 hp_lb h0 hp
      · by_cases h1 : p < 378
        · exact exists_q_of_chunk cover_k2_1 (by omega) h1 hp
        · by_cases h2 : p < 478
          · exact exists_q_of_chunk cover_k2_2 (by omega) h2 hp
          · by_cases h3 : p < 578
            · exact exists_q_of_chunk cover_k2_3 (by omega) h3 hp
            · by_cases h4 : p < 678
              · exact exists_q_of_chunk cover_k2_4 (by omega) h4 hp
              · by_cases h5 : p < 778
                · exact exists_q_of_chunk cover_k2_5 (by omega) h5 hp
                · by_cases h6 : p < 878
                  · exact exists_q_of_chunk cover_k2_6 (by omega) h6 hp
                  · exact exists_q_of_chunk cover_k2_7 (by omega) hp_ub hp
    · have hp_lb : 32 ≤ p := by
        by_contra h; have : p ≤ 31 := by omega
        have := Nat.pow_le_pow_left this 3; norm_num at this; omega
      have hp_ub : p < 32 + 69 := by
        by_contra h; have : 101 ≤ p := by omega
        have := Nat.pow_le_pow_left this 3; norm_num at this; omega
      exact exists_q_of_mem_psForK (mem_of_checkCovered cover_k3 hp_lb hp_ub hp)
    · have hp_lb : 14 ≤ p := by
        by_contra h; have : p ≤ 13 := by omega
        have := Nat.pow_le_pow_left this 4; norm_num at this; omega
      have hp_ub : p < 14 + 18 := by
        by_contra h; have : 32 ≤ p := by omega
        have := Nat.pow_le_pow_left this 4; norm_num at this; omega
      exact exists_q_of_mem_psForK (mem_of_checkCovered cover_k4 hp_lb hp_ub hp)
    · have hp_lb : 8 ≤ p := by
        by_contra h; have : p ≤ 7 := by omega
        have := Nat.pow_le_pow_left this 5; norm_num at this; omega
      have hp_ub : p < 8 + 8 := by
        by_contra h; have : 16 ≤ p := by omega
        have := Nat.pow_le_pow_left this 5; norm_num at this; omega
      exact exists_q_of_mem_psForK (mem_of_checkCovered cover_k5 hp_lb hp_ub hp)
    · have hp_lb : 6 ≤ p := by
        by_contra h; have : p ≤ 5 := by omega
        have := Nat.pow_le_pow_left this 6; norm_num at this; omega
      have hp_ub : p < 6 + 5 := by
        by_contra h; have : 11 ≤ p := by omega
        have := Nat.pow_le_pow_left this 6; norm_num at this; omega
      exact exists_q_of_mem_psForK (mem_of_checkCovered cover_k6 hp_lb hp_ub hp)
    · have hp_lb : 5 ≤ p := by
        by_contra h; have : p ≤ 4 := by omega
        have := Nat.pow_le_pow_left this 7; norm_num at this; omega
      have hp_ub : p < 5 + 3 := by
        by_contra h; have : 8 ≤ p := by omega
        have := Nat.pow_le_pow_left this 7; norm_num at this; omega
      exact exists_q_of_mem_psForK (mem_of_checkCovered cover_k7 hp_lb hp_ub hp)
    · have hp_lb : 4 ≤ p := by
        by_contra h; have : p ≤ 3 := by omega
        have := Nat.pow_le_pow_left this 8; norm_num at this; omega
      have hp_ub : p < 4 + 2 := by
        by_contra h; have : 6 ≤ p := by omega
        have := Nat.pow_le_pow_left this 8; norm_num at this; omega
      exact exists_q_of_mem_psForK (mem_of_checkCovered cover_k8 hp_lb hp_ub hp)
    · have hp_lb : 4 ≤ p := by
        by_contra h; have : p ≤ 3 := by omega
        have := Nat.pow_le_pow_left this 9; norm_num at this; omega
      have hp_ub : p < 4 + 1 := by
        by_contra h; have : 5 ≤ p := by omega
        have := Nat.pow_le_pow_left this 9; norm_num at this; omega
      exact exists_q_of_mem_psForK (mem_of_checkCovered cover_k9 hp_lb hp_ub hp)
    · have hp_ub : p < 3 + 1 := by
        by_contra h; have : 4 ≤ p := by omega
        have := Nat.pow_le_pow_left this 10; norm_num at this; omega
      exact exists_q_of_mem_psForK (mem_of_checkCovered cover_k10 hp3 hp_ub hp)
    · have hp_ub : p < 3 + 1 := by
        by_contra h; have : 4 ≤ p := by omega
        have := Nat.pow_le_pow_left this 11; norm_num at this; omega
      exact exists_q_of_mem_psForK (mem_of_checkCovered cover_k11 hp3 hp_ub hp)
    · have hp_ub : p < 3 + 1 := by
        by_contra h; have : 4 ≤ p := by omega
        have := Nat.pow_le_pow_left this 12; norm_num at this; omega
      exact exists_q_of_mem_psForK (mem_of_checkCovered cover_k12 hp3 hp_ub hp)
  exact hnoq hex
