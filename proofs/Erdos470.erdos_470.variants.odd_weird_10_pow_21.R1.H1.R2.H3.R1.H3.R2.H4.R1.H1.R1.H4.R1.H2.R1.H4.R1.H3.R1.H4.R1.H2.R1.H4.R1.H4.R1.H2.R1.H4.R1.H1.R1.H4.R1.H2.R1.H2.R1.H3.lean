import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Proof of hypothesis `H3` of reduction
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H2.R1`:
no primitive odd weird number below `10 ^ 21` has prime support
`3 ^ 4 * 5 ^ 2 * 13 * 1153 ^ e1153` together with four primes `1155 ≤ q1 < q2 < q3 < q4`.
-/

private def baseDivs : List ℕ :=
  [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675,
    975, 1053, 1153, 1755, 2025, 2925, 3459, 5265, 5765, 8775, 10377, 14989, 17295, 26325,
    28825, 31131, 44967, 51885, 74945, 86475, 93393, 134901, 155655, 224835, 259425, 374725,
    404703, 466965, 674505, 778275, 1124175, 1214109, 2023515, 2334825, 3372525, 6070545,
    10117575]

private def prefix7 : List ℕ := [1, 3, 5, 9, 13, 15, 25]

private def tail52 : List ℕ :=
  [27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 975, 1053, 1153, 1755,
    2025, 2925, 3459, 5265, 5765, 8775, 10377, 14989, 17295, 26325, 28825, 31131, 44967, 51885,
    74945, 86475, 93393, 134901, 155655, 224835, 259425, 374725, 404703, 466965, 674505,
    778275, 1124175, 1214109, 2023515, 2334825, 3372525, 6070545, 10117575]

private def checkListSum : List ℕ → ℕ → Bool
  | [], s => s == 0
  | d :: ds, s => checkListSum ds s || (d ≤ s && checkListSum ds (s - d))

private def checkRange (L : List ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all fun i => checkListSum L (lo + i)

private def tailHi (hi : ℕ) : List ℕ → ℕ
  | [] => hi
  | d :: ds => tailHi (hi + d) ds

private def checkTail (hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (12 + d ≤ hi + 1) && checkTail (hi + d) ds

private theorem ok_split : prefix7 ++ tail52 = baseDivs := by decide +kernel
private theorem ok_nodup : baseDivs.Nodup := by decide +kernel
private theorem ok_dvd : baseDivs.all (fun d => 30352725 % d == 0 && decide (d < 30352725)) = true := by
  decide +kernel
private theorem ok_p7 : checkRange prefix7 12 59 = true := by decide +kernel
private theorem ok_e6 : checkListSum prefix7 6 = true := by decide +kernel
private theorem ok_e10 : checkListSum prefix7 10 = true := by decide +kernel
private theorem ok_tail : checkTail 59 tail52 = true := by decide +kernel
private theorem ok_tailHi : tailHi 59 tail52 = 30248419 := by decide +kernel

private def IntervalCovered (S : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ hi → ∃ t ⊆ S, ∑ x ∈ t, x = s

private lemma subsetSum_of_checkListSum :
    ∀ (L : List ℕ) (_ : L.Nodup) (s : ℕ), checkListSum L s = true →
      ∃ t ⊆ L.toFinset, ∑ x ∈ t, x = s
  | [], _, s, h => by
    simp [checkListSum] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | d :: ds, hnd, s, h => by
    simp only [checkListSum, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons] at hnd
    rcases h with h | ⟨hd_le, hs⟩
    · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum ds hnd.2 s h
      exact ⟨t, ht.trans (fun x hx => by
        simp only [List.toFinset_cons, Finset.mem_insert] at hx ⊢
        exact Or.inr hx), hsum⟩
    · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum ds hnd.2 (s - d) hs
      have hd_not : d ∉ t := fun hm => hnd.1 (by simpa using ht hm)
      refine ⟨insert d t, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.toFinset_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (ht hx)
      · rw [Finset.sum_insert hd_not, hsum]
        omega

private lemma intervalCovered_of_checkRange (L : List ℕ) (hnd : L.Nodup) (lo hi : ℕ)
    (h : checkRange L lo hi = true) : IntervalCovered L.toFinset lo hi := by
  intro s hs1 hs2
  simp only [checkRange, List.all_eq_true, List.mem_range] at h
  have hmem := h (s - lo) (by omega)
  rw [show lo + (s - lo) = s by omega] at hmem
  exact subsetSum_of_checkListSum L hnd s hmem

private lemma intervalCovered_tail :
    ∀ (L2 L1 : List ℕ) (hi : ℕ), (L1 ++ L2).Nodup →
      IntervalCovered L1.toFinset 12 hi →
      checkTail hi L2 = true →
      IntervalCovered (L1 ++ L2).toFinset 12 (tailHi hi L2)
  | [], L1, hi, _, hcov, _ => by simpa [tailHi] using hcov
  | d :: ds, L1, hi, hnd, hcov, hchk => by
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ L1 := by
      have h1 := hnd
      rw [List.nodup_append] at h1
      exact fun hm => h1.2.2 d hm d (by simp) rfl
    have hnd' : ((L1 ++ [d]) ++ ds).Nodup := by simpa [List.append_assoc] using hnd
    have hcov' : IntervalCovered (L1 ++ [d]).toFinset 12 (hi + d) := by
      intro s hs12 hshi
      by_cases hs : s ≤ hi
      · obtain ⟨t, ht, hsum⟩ := hcov s hs12 hs
        exact ⟨t, ht.trans (fun x hx => by
          simp only [List.toFinset_append, Finset.mem_union]
          exact Or.inl hx), hsum⟩
      · have hlo : 12 ≤ s - d := by omega
        have hhi : s - d ≤ hi := by omega
        obtain ⟨t, ht, hsum⟩ := hcov (s - d) hlo hhi
        have hd_not_t : d ∉ t := fun hm => hd_not (by simpa using ht hm)
        refine ⟨insert d t, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, List.toFinset_append, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_union] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (ht hx)
        · rw [Finset.sum_insert hd_not_t, hsum]
          omega
    have hfin := intervalCovered_tail ds (L1 ++ [d]) (hi + d) hnd' hcov' hchk.2
    simpa [List.append_assoc, tailHi] using hfin

private lemma prefix7_nodup : prefix7.Nodup := by
  have h := ok_nodup
  rw [← ok_split, List.nodup_append] at h
  exact h.1

private lemma prefix7_sub_baseDivs : prefix7.toFinset ⊆ baseDivs.toFinset := by
  intro x hx
  simp only [List.mem_toFinset] at hx ⊢
  rw [← ok_split]
  exact List.mem_append_left tail52 hx

private lemma baseDivs_covered :
    ∃ S0 : Finset ℕ, (∀ x ∈ S0, x ∣ 30352725 ∧ x < 30352725) ∧
      IntervalCovered S0 12 30248419 := by
  refine ⟨baseDivs.toFinset, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_toFinset] at hx
    have h := ok_dvd
    rw [List.all_eq_true] at h
    have hx' := h x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
    exact ⟨Nat.dvd_of_mod_eq_zero hx'.1, hx'.2⟩
  · have hcov0 : IntervalCovered prefix7.toFinset 12 59 :=
      intervalCovered_of_checkRange prefix7 prefix7_nodup 12 59 ok_p7
    have hnd_sp : (prefix7 ++ tail52).Nodup := ok_split ▸ ok_nodup
    have hcov1 := intervalCovered_tail tail52 prefix7 59 hnd_sp hcov0 ok_tail
    rw [ok_split, ok_tailHi] at hcov1
    exact hcov1

private lemma small_e_6_or_10 {n e : ℕ} (hM_dvd : 30352725 ∣ n) (hM_le : 30352725 ≤ n)
    (he : e = 6 ∨ e = 10) : ∃ t ⊆ n.properDivisors, ∑ x ∈ t, x = e := by
  have hbase : ∀ x ∈ prefix7.toFinset, x ∣ 30352725 ∧ x < 30352725 := by
    intro x hx
    have hx' := prefix7_sub_baseDivs hx
    simp only [List.mem_toFinset] at hx'
    have h := ok_dvd
    rw [List.all_eq_true] at h
    have hok := h x hx'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    exact ⟨Nat.dvd_of_mod_eq_zero hok.1, hok.2⟩
  rcases he with rfl | rfl
  · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum prefix7 prefix7_nodup 6 ok_e6
    refine ⟨t, fun x hx => ?_, hsum⟩
    have hxd := hbase x (ht hx)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hxd.1 hM_dvd, lt_of_lt_of_le hxd.2 hM_le⟩
  · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum prefix7 prefix7_nodup 10 ok_e10
    refine ⟨t, fun x hx => ?_, hsum⟩
    have hxd := hbase x (ht hx)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hxd.1 hM_dvd, lt_of_lt_of_le hxd.2 hM_le⟩

private lemma covered_scale_step {S : Finset ℕ} {M q hi : ℕ}
    (hS : ∀ x ∈ S, x ∣ M ∧ x < M)
    (hcov : IntervalCovered S 12 hi)
    (hq1 : 1 < q)
    (hcop : q.Coprime M)
    (hstep : 12 * q + 12 ≤ hi + 1) :
    ∃ S' : Finset ℕ, (∀ x ∈ S', x ∣ M * q ∧ x < M * q) ∧
      IntervalCovered S' 12 (hi * (q + 1)) := by
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    simp at hcop
    omega
  have hdisj : Disjoint S (S.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxS hxIm
    rw [Finset.mem_image] at hxIm
    rcases hxIm with ⟨y, _, rfl⟩
    have hdvdM : q ∣ M := dvd_trans (dvd_mul_right q y) (hS (q * y) hxS).1
    have hq_dvd_one : q ∣ 1 :=
      (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hdvdM
    have hq_eq_one := Nat.dvd_one.mp hq_dvd_one
    omega
  refine ⟨S ∪ S.image (q * ·), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxS | ⟨y, hyS, rfl⟩
    · refine ⟨dvd_mul_of_dvd_left (hS x hxS).1 q, ?_⟩
      exact lt_of_lt_of_le (hS x hxS).2 (Nat.le_mul_of_pos_right M (by omega))
    · refine ⟨mul_dvd_mul_left q (hS y hyS).1 |>.trans (by rw [mul_comm]), ?_⟩
      calc q * y < q * M := Nat.mul_lt_mul_of_pos_left (hS y hyS).2 (by omega)
        _ = M * q := mul_comm q M
  · intro s hs12 hshi
    by_cases hs : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov s hs12 hs
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · have hq0 : 0 < q := by omega
      let k := min hi ((s - 12) / q)
      let r := s - q * k
      have hk_lo : 12 ≤ k := by
        dsimp [k]
        apply le_min
        · omega
        · rw [Nat.le_div_iff_mul_le hq0]
          omega
      have hk_hi : k ≤ hi := min_le_left _ _
      have hdiv_mod := Nat.div_add_mod (s - 12) q
      have hmod_lt := Nat.mod_lt (s - 12) hq0
      have hqr_eq : q * k + r = s := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 12) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 12 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_lo : 12 ≤ r := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 12) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 12 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 12) / q
        · rw [min_eq_left hcmp]
          have hmul : hi * (q + 1) = q * hi + hi := by ring
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          have hq_hi : q + 11 ≤ hi := by nlinarith
          omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov r hr_lo hr_hi
      obtain ⟨t2, ht2, hsum2⟩ := hcov k hk_lo hk_hi
      have hdt : Disjoint t1 (t2.image (q * ·)) :=
        hdisj.mono ht1 (Finset.image_subset_image ht2)
      refine ⟨t1 ∪ t2.image (q * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
      rw [Finset.sum_union hdt, hsum1, Finset.sum_image]
      · have hqsum : ∑ x ∈ t2, q * x = q * ∑ x ∈ t2, x := (Finset.mul_sum t2 id q).symm
        rw [hqsum, hsum2]
        omega
      · intro a _ b _ hab
        exact mul_left_cancel₀ (by omega) hab

private lemma sum_divisors_baseM : ∑ d ∈ (30352725 : ℕ).divisors, d = 60601156 := by
  have h1 : (30352725 : ℕ) = 81 * (25 * (13 * 1153)) := by norm_num
  rw [h1]
  have c1 : Nat.Coprime 81 (25 * (13 * 1153)) := by decide +kernel
  have c2 : Nat.Coprime 25 (13 * 1153) := by decide +kernel
  have c3 : Nat.Coprime 13 1153 := by decide +kernel
  rw [c1.sum_divisors_mul, c2.sum_divisors_mul, c3.sum_divisors_mul]
  have s81 : ∑ d ∈ (81 : ℕ).divisors, d = 121 := by decide +kernel
  have s25 : ∑ d ∈ (25 : ℕ).divisors, d = 31 := by decide +kernel
  have s13 : ∑ d ∈ (13 : ℕ).divisors, d = 14 := by decide +kernel
  have s1153 : ∑ d ∈ (1153 : ℕ).divisors, d = 1154 := by decide +kernel
  rw [s81, s25, s13, s1153]

private lemma sum_divisors_prime_eq {p : ℕ} (hp : p.Prime) : ∑ d ∈ p.divisors, d = p + 1 := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]

private lemma coprime_prime_of_lt {p q : ℕ} (hq : q.Prime) (hp : 0 < p) (hlt : p < q) :
    q.Coprime p :=
  hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hlt)

private lemma coprime_baseM {q : ℕ} (hq : q.Prime) (hgt : 1153 < q) : q.Coprime 30352725 := by
  rw [show (30352725 : ℕ) = 3 * 3 * 3 * 3 * 5 * 5 * 13 * 1153 by norm_num]
  have c3 : q.Coprime 3 := coprime_prime_of_lt hq (by omega) (by omega)
  have c5 : q.Coprime 5 := coprime_prime_of_lt hq (by omega) (by omega)
  have c13 : q.Coprime 13 := coprime_prime_of_lt hq (by omega) (by omega)
  have c1153 : q.Coprime 1153 := coprime_prime_of_lt hq (by omega) (by omega)
  exact (((((((c3.mul_right c3).mul_right c3).mul_right c3).mul_right c5).mul_right c5).mul_right c13).mul_right c1153)

private lemma mul_four_le_mul_four {a b c d a' b' c' d' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') :
    a * b * c * d ≤ a' * b' * c' * d' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd

private lemma mul_four_ge_left {a b c d : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    a ≤ a * b * c * d :=
  le_trans (le_trans (Nat.le_mul_of_pos_right a hb) (Nat.le_mul_of_pos_right (a * b) hc))
    (Nat.le_mul_of_pos_right (a * b * c) hd)

private lemma exp1153_eq_one_of_bound {e1153 q1 q2 q3 q4 e1 e2 e3 e4 : ℕ}
    (he1153 : 1 ≤ e1153)
    (hq1 : 1155 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3) (hq4 : q3 + 2 ≤ q4)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hbd : 3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (1153 ^ e1153 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1))))))) < 10 ^ 21) :
    e1153 = 1 := by
  by_contra hne
  have he2_ge : 2 ≤ e1153 := by omega
  have h1153_pow : 1153 ^ 2 ≤ 1153 ^ e1153 := Nat.pow_le_pow_right (by omega) he2_ge
  have hq1p : 1155 ≤ q1 ^ e1 := le_trans hq1 (Nat.le_self_pow he1.ne' q1)
  have hq2p : 1155 ≤ q2 ^ e2 := le_trans (by omega) (Nat.le_self_pow he2.ne' q2)
  have hq3p : 1155 ≤ q3 ^ e3 := le_trans (by omega) (Nat.le_self_pow he3.ne' q3)
  have hq4p : 1155 ≤ q4 ^ e4 := le_trans (by omega) (Nat.le_self_pow he4.ne' q4)
  have hmul : 3 ^ 4 * 5 ^ 2 * 13 * 1153 ^ 2 * 1155 * 1155 * 1155 * 1155 ≤
      3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (1153 ^ e1153 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1))))))) := by
    have hsub : 3 ^ 4 * 5 ^ 2 * 13 * 1153 ^ 2 * 1155 * 1155 * 1155 * 1155 =
        3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (1153 ^ 2 * (1155 * (1155 * (1155 * (1155 * 1))))))) := by ring
    rw [hsub]
    gcongr
  have hbig : 10 ^ 21 ≤ 3 ^ 4 * 5 ^ 2 * 13 * 1153 ^ 2 * 1155 * 1155 * 1155 * 1155 := by
    decide +kernel
  omega

private lemma exp_eq_one_of_bound {q1 q2 q3 q4 e1 e2 e3 e4 : ℕ}
    (hq1 : 1155 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3) (hq4 : q3 + 2 ≤ q4)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hbd : 30352725 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < 10 ^ 21) :
    e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 := by
  have h1 : 1155 ^ e1 ≤ q1 ^ e1 := Nat.pow_le_pow_left hq1 e1
  have h2 : 1155 ^ e2 ≤ q2 ^ e2 := Nat.pow_le_pow_left (by omega) e2
  have h3 : 1155 ^ e3 ≤ q3 ^ e3 := Nat.pow_le_pow_left (by omega) e3
  have h4 : 1155 ^ e4 ≤ q4 ^ e4 := Nat.pow_le_pow_left (by omega) e4
  have hmul : 30352725 * 1155 ^ (e1 + e2 + e3 + e4) ≤
      30352725 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
    calc 30352725 * 1155 ^ (e1 + e2 + e3 + e4)
        = 30352725 * (1155 ^ e1 * 1155 ^ e2 * 1155 ^ e3 * 1155 ^ e4) := by
          simp only [pow_add, mul_assoc]
      _ = 30352725 * 1155 ^ e1 * 1155 ^ e2 * 1155 ^ e3 * 1155 ^ e4 := by ring
      _ ≤ 30352725 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3) h4
  by_contra hne
  have hsum5 : 5 ≤ e1 + e2 + e3 + e4 := by omega
  have hpow5 : 1155 ^ 5 ≤ 1155 ^ (e1 + e2 + e3 + e4) := Nat.pow_le_pow_right (by omega) hsum5
  have hpow5' : 30352725 * 1155 ^ 5 ≤ 30352725 * 1155 ^ (e1 + e2 + e3 + e4) :=
    Nat.mul_le_mul_left _ hpow5
  have hbig : 10 ^ 21 ≤ 30352725 * 1155 ^ 5 := by decide +kernel
  omega

private lemma q4_upper_bound {q1 q2 q3 q4 : ℕ}
    (hq1 : 1155 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3)
    (hbd : 30352725 * q1 * q2 * q3 * q4 < 10 ^ 21) : q4 ≤ 21271 := by
  by_contra hnot
  have hq4_ge : 21272 ≤ q4 := by omega
  have hq2_ge : 1157 ≤ q2 := by omega
  have hq3_ge : 1159 ≤ q3 := by omega
  have hmul : 30352725 * 1155 * 1157 * 1159 * 21272 ≤ 30352725 * q1 * q2 * q3 * q4 :=
    Nat.mul_le_mul (mul_four_le_mul_four (le_refl _) hq1 hq2_ge hq3_ge) hq4_ge
  have hbig : 10 ^ 21 ≤ 30352725 * 1155 * 1157 * 1159 * 21272 := by decide +kernel
  omega

private lemma e_mod4_eq_two {q1 q2 q3 q4 e : ℕ}
    (ho1 : Odd q1) (ho2 : Odd q2) (ho3 : Odd q3) (ho4 : Odd q4)
    (heq : 60601156 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      2 * 30352725 * (q1 * q2 * q3 * q4) + e) : e % 4 = 2 := by
  have hodd : Odd (q1 * q2 * q3 * q4) := ((ho1.mul ho2).mul ho3).mul ho4
  obtain ⟨k, hk⟩ := hodd
  have h4 : 60601156 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      4 * (15150289 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := by ring
  have hr : 2 * 30352725 * (q1 * q2 * q3 * q4) =
      4 * (30352725 * k + 15176362) + 2 := by
    rw [hk]; ring
  omega

private lemma mul_mod3_2_2 {x y : ℕ} (hx : x % 3 = 2) (hy : y % 3 = 2) : (x * y) % 3 = 1 := by
  rw [show x = 3 * (x / 3) + 2 by omega, show y = 3 * (y / 3) + 2 by omega]
  rw [show (3 * (x / 3) + 2) * (3 * (y / 3) + 2) =
      3 * (3 * (x / 3) * (y / 3) + 2 * (x / 3) + 2 * (y / 3) + 1) + 1 by ring]
  omega

private lemma mul_mod3_1_1 {x y : ℕ} (hx : x % 3 = 1) (hy : y % 3 = 1) : (x * y) % 3 = 1 := by
  rw [show x = 3 * (x / 3) + 1 by omega, show y = 3 * (y / 3) + 1 by omega]
  rw [show (3 * (x / 3) + 1) * (3 * (y / 3) + 1) =
      3 * (3 * (x / 3) * (y / 3) + x / 3 + y / 3) + 1 by ring]
  omega

private lemma mod3_ne_zero_of_prime_gt {q : ℕ} (hq : q.Prime) (h3 : 3 < q) : q % 3 ≠ 0 := by
  intro hmod
  have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hq.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega

private lemma dvd3_contra {a b : ℕ} (h : 3 ∣ a) (heq : a = 3 * b + 2) : False := by
  rw [heq] at h
  have h2 : 3 ∣ 2 := (Nat.dvd_add_right (dvd_mul_right 3 b)).mp h
  omega

private lemma no_e2_mod3 {q1 q2 q3 q4 : ℕ}
    (hq1 : q1.Prime) (hg1 : 1155 ≤ q1)
    (hq2 : q2.Prime) (hg2 : q1 + 2 ≤ q2)
    (hq3 : q3.Prime) (hg3 : q2 + 2 ≤ q3)
    (hq4 : q4.Prime) (hg4 : q3 + 2 ≤ q4)
    (heq : 60601156 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      2 * 30352725 * (q1 * q2 * q3 * q4) + 2) : False := by
  have m1 := mod3_ne_zero_of_prime_gt hq1 (by omega)
  have m2 := mod3_ne_zero_of_prime_gt hq2 (by omega)
  have m3 := mod3_ne_zero_of_prime_gt hq3 (by omega)
  have m4 := mod3_ne_zero_of_prime_gt hq4 (by omega)
  have heq3 : 60601156 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      3 * (20235150 * (q1 * q2 * q3 * q4)) + 2 := by
    rw [heq, show (2 * 30352725 : ℕ) = 3 * 20235150 by norm_num, mul_assoc]
  by_cases h1 : q1 % 3 = 2
  · have hd : 3 ∣ q1 + 1 := ⟨q1 / 3 + 1, by omega⟩
    exact dvd3_contra (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _) heq3
  by_cases h2 : q2 % 3 = 2
  · have hd : 3 ∣ q2 + 1 := ⟨q2 / 3 + 1, by omega⟩
    exact dvd3_contra (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) heq3
  by_cases h3 : q3 % 3 = 2
  · have hd : 3 ∣ q3 + 1 := ⟨q3 / 3 + 1, by omega⟩
    exact dvd3_contra (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hd _) _) _) heq3
  by_cases h4 : q4 % 3 = 2
  · have hd : 3 ∣ q4 + 1 := ⟨q4 / 3 + 1, by omega⟩
    exact dvd3_contra (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _) heq3
  have hp1 : (q1 + 1) % 3 = 2 := by omega
  have hp2 : (q2 + 1) % 3 = 2 := by omega
  have hp3 : (q3 + 1) % 3 = 2 := by omega
  have hp4 : (q4 + 1) % 3 = 2 := by omega
  have h12 : ((q1 + 1) * (q2 + 1)) % 3 = 1 := mul_mod3_2_2 hp1 hp2
  have h34 : ((q3 + 1) * (q4 + 1)) % 3 = 1 := mul_mod3_2_2 hp3 hp4
  have h1234 : ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 = 1 := by
    rw [show (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        ((q1 + 1) * (q2 + 1)) * ((q3 + 1) * (q4 + 1)) by ring]
    exact mul_mod3_1_1 h12 h34
  have h60 : (60601156 : ℕ) % 3 = 1 := by norm_num
  have hlhs : (60601156 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) % 3 = 1 :=
    mul_mod3_1_1 h60 h1234
  rw [heq3] at hlhs
  omega

private lemma e_upper_bound {q4 m sdiv n e : ℕ}
    (hq4 : 1155 ≤ q4) (hn_mq4 : n = m * q4)
    (hs_eq : sdiv = 2 * n + e)
    (hs_le : sdiv ≤ (2 * m - 1) * (q4 + 1)) (hm1 : 1 ≤ m) :
    e < 2 * m := by
  have hadd : (2 * m - 1) * (q4 + 1) + (q4 + 1) = 2 * m * (q4 + 1) := by
    rw [← add_one_mul]
    congr 1
    omega
  have hle2 : 2 * m * q4 + e + (q4 + 1) ≤ 2 * m * q4 + 2 * m := by
    calc 2 * m * q4 + e + (q4 + 1)
        = sdiv + (q4 + 1) := by rw [hs_eq, hn_mq4]; ring
      _ ≤ (2 * m - 1) * (q4 + 1) + (q4 + 1) := Nat.add_le_add_right hs_le _
      _ = 2 * m * (q4 + 1) := hadd
      _ = 2 * m * q4 + 2 * m := by ring
  omega

private lemma cover_upper_bound {q1 q2 q3 q4 m e : ℕ}
    (hm_def : m = 30352725 * q1 * q2 * q3)
    (hq4 : 1155 ≤ q4) (he_lt : e < 2 * m) :
    e ≤ 30248419 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
  have h2M : 2 * 30352725 ≤ 30248419 * 1155 := by decide +kernel
  have h1 : 30248419 * q1 * q2 * q3 * 1155 ≤
      30248419 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
    Nat.mul_le_mul (mul_four_le_mul_four (le_refl _) (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _))
      (by omega)
  have h2 : 2 * m ≤ 30248419 * q1 * q2 * q3 * 1155 := by
    rw [hm_def]
    calc 2 * (30352725 * q1 * q2 * q3)
        = (2 * 30352725) * (q1 * q2 * q3) := by ring
      _ ≤ (30248419 * 1155) * (q1 * q2 * q3) := Nat.mul_le_mul_right _ h2M
      _ = 30248419 * q1 * q2 * q3 * 1155 := by ring
  omega

private lemma ge_12_of_mod4 {e : ℕ} (hpos : 0 < e) (hm4 : e % 4 = 2) (hne2 : e ≠ 2)
    (hne610 : ¬(e = 6 ∨ e = 10)) : 12 ≤ e := by omega

private lemma contradict_of_subsetSum {n e : ℕ}
    (hn_weird : n.Weird) (hprop_eq : ∑ d ∈ n.properDivisors, d = n + e)
    {t : Finset ℕ} (ht_prop : t ⊆ n.properDivisors) (hsum_t : ∑ x ∈ t, x = e) : False := by
  have hcomp : ∑ x ∈ n.properDivisors \ t, x = n := by
    have hs := Finset.sum_sdiff (f := fun x : ℕ => x) ht_prop
    rw [hsum_t, hprop_eq] at hs
    omega
  exact hn_weird.2 ⟨hn_weird.pos, n.properDivisors \ t, Finset.sdiff_subset, hcomp⟩

private lemma contradict_weird_core (q1 q2 q3 q4 : ℕ)
    (hq1_lo : 1155 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3) (hq4_lo : q3 + 2 ≤ q4)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (ho1 : Odd q1) (ho2 : Odd q2) (ho3 : Odd q3) (ho4 : Odd q4)
    (hq4_bd : q4 ≤ 21271)
    (hn_weird : (30352725 * q1 * q2 * q3 * q4).Weird)
    (hdef : ∀ d ∈ (30352725 * q1 * q2 * q3 * q4).properDivisors, d.Deficient) : False := by
  obtain ⟨m, hm_def⟩ : ∃ m, m = 30352725 * q1 * q2 * q3 := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = 30352725 * q1 * q2 * q3 * q4 := ⟨_, rfl⟩
  rw [← hn_def] at hn_weird hdef
  have c1 : q1.Coprime 30352725 := coprime_baseM hq1_p (by omega)
  have c2 : q2.Coprime (30352725 * q1) :=
    (coprime_baseM hq2_p (by omega)).mul_right (coprime_prime_of_lt hq2_p hq1_p.pos (by omega))
  have c3 : q3.Coprime (30352725 * q1 * q2) :=
    ((coprime_baseM hq3_p (by omega)).mul_right (coprime_prime_of_lt hq3_p hq1_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq3_p hq2_p.pos (by omega))
  have c4 : q4.Coprime m := by
    rw [hm_def]
    exact (((coprime_baseM hq4_p (by omega)).mul_right (coprime_prime_of_lt hq4_p hq1_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq4_p hq2_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq4_p hq3_p.pos (by omega))
  have hsum_m : ∑ d ∈ m.divisors, d = 60601156 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    rw [hm_def, c3.symm.sum_divisors_mul, c2.symm.sum_divisors_mul, c1.symm.sum_divisors_mul,
      sum_divisors_baseM, sum_divisors_prime_eq hq1_p, sum_divisors_prime_eq hq2_p, sum_divisors_prime_eq hq3_p]
  have hn_mq4 : n = m * q4 := by rw [hn_def, hm_def]
  have hsum_n : ∑ d ∈ n.divisors, d = 60601156 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    rw [hn_mq4, c4.symm.sum_divisors_mul, hsum_m, sum_divisors_prime_eq hq4_p]
  have hab : n < ∑ d ∈ n.properDivisors, d := hn_weird.1
  obtain ⟨e, he_def⟩ : ∃ e, e = (∑ d ∈ n.properDivisors, d) - n := ⟨_, rfl⟩
  have hprop_eq : ∑ d ∈ n.properDivisors, d = n + e := by omega
  have he_pos : 0 < e := by omega
  have hdiv_sum : ∑ d ∈ n.divisors, d = 2 * n + e := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, hprop_eq]
    omega
  have he_eq : 60601156 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      2 * 30352725 * (q1 * q2 * q3 * q4) + e := by
    rw [show 60601156 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
        60601156 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) by ring]
    rw [show 2 * 30352725 * (q1 * q2 * q3 * q4) = 2 * (30352725 * q1 * q2 * q3 * q4) by ring]
    rw [← hsum_n, hdiv_sum, hn_def]
  have he_mod4 : e % 4 = 2 := e_mod4_eq_two ho1 ho2 ho3 ho4 he_eq
  have he_ne2 : e ≠ 2 := by
    intro he2
    subst he2
    exact no_e2_mod3 hq1_p hq1_lo hq2_p hq2_lo hq3_p hq3_lo hq4_p hq4_lo he_eq
  have hm_pos : 1 ≤ m := by
    rw [hm_def]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hq1_p.pos) hq2_p.pos) hq3_p.pos
  have hm_mem : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨q4, by rw [hn_mq4]⟩, ?_⟩
    rw [hn_mq4]
    calc m = m * 1 := (mul_one m).symm
      _ < m * q4 := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos
  have hm_defic : ∑ d ∈ m.properDivisors, d < m := hdef m hm_mem
  have hm_div_lt : ∑ d ∈ m.divisors, d < 2 * m := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hn_div_le : ∑ d ∈ n.divisors, d ≤ (2 * m - 1) * (q4 + 1) := by
    rw [hn_mq4, c4.symm.sum_divisors_mul, sum_divisors_prime_eq hq4_p]
    exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hm_div_lt)
  have he_lt : e < 2 * m := e_upper_bound (by linarith) hn_mq4 hdiv_sum hn_div_le hm_pos
  obtain ⟨S0, hD_dvd, hcov0⟩ := baseDivs_covered
  have hstep1 : 12 * q1 + 12 ≤ 30248419 + 1 := by linarith
  obtain ⟨S1, hS1, hcov1⟩ := covered_scale_step hD_dvd hcov0 (by linarith) c1 hstep1
  have hstep2 : 12 * q2 + 12 ≤ 30248419 * (q1 + 1) + 1 := by
    have : 30248419 ≤ 30248419 * (q1 + 1) := Nat.le_mul_of_pos_right 30248419 (by linarith)
    linarith
  obtain ⟨S2, hS2, hcov2⟩ := covered_scale_step hS1 hcov1 (by linarith) c2 hstep2
  have hstep3 : 12 * q3 + 12 ≤ 30248419 * (q1 + 1) * (q2 + 1) + 1 := by
    have : 30248419 ≤ 30248419 * (q1 + 1) * (q2 + 1) :=
      le_trans (Nat.le_mul_of_pos_right 30248419 (by linarith))
        (Nat.le_mul_of_pos_right (30248419 * (q1 + 1)) (by linarith))
    linarith
  obtain ⟨S3, hS3, hcov3⟩ := covered_scale_step hS2 hcov2 (by linarith) c3 hstep3
  have hstep4 : 12 * q4 + 12 ≤ 30248419 * (q1 + 1) * (q2 + 1) * (q3 + 1) + 1 := by
    have : 30248419 ≤ 30248419 * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
      mul_four_ge_left (by linarith) (by linarith) (by linarith)
    linarith
  obtain ⟨S4, hS4, hcov4⟩ := covered_scale_step hS3 hcov3 (by linarith) (hm_def ▸ c4) hstep4
  have he_le : e ≤ 30248419 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
    cover_upper_bound hm_def (by omega) he_lt
  have hM_le_n : 30352725 ≤ n := by
    rw [hn_def]
    exact le_trans (mul_four_ge_left (by omega) (by omega) (by omega))
      (Nat.le_mul_of_pos_right _ (by omega))
  have hM_dvd_n : 30352725 ∣ n := by
    rw [hn_def]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  by_cases he610 : e = 6 ∨ e = 10
  · obtain ⟨t, ht_prop, hsum_t⟩ := small_e_6_or_10 hM_dvd_n hM_le_n he610
    exact contradict_of_subsetSum hn_weird hprop_eq ht_prop hsum_t
  · obtain ⟨t, ht_S4, hsum_t⟩ := hcov4 e (ge_12_of_mod4 he_pos he_mod4 he_ne2 he610) he_le
    have ht_prop : t ⊆ n.properDivisors := by
      intro x hx
      have hxn := hS4 x (ht_S4 hx)
      rw [Nat.mem_properDivisors, hn_def]
      exact ⟨by simpa [mul_assoc] using hxn.1, by simpa [mul_assoc] using hxn.2⟩
    exact contradict_of_subsetSum hn_weird hprop_eq ht_prop hsum_t

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3]
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨_, _⟩ hn_lt hn_weird hdef
  rcases xs with _ | ⟨⟨p0, a0⟩, _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, e1153⟩, _ | ⟨_, _⟩⟩⟩⟩⟩
  · cases hxs
  · cases hxs with | cons _ h1 => cases h1
  · cases hxs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2
  · cases hxs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3
  · cases hxs with | cons h0 hxs1 =>
    cases hxs1 with | cons h1 hxs2 =>
    cases hxs2 with | cons h2 hxs3 =>
    cases hxs3 with | cons h3 hxs4 =>
    cases hxs4 with | nil =>
    obtain ⟨_, hp0, _, ha0b⟩ := h0
    obtain ⟨_, hp1, _, ha1b⟩ := h1
    obtain ⟨_, hp2, _, ha2b⟩ := h2
    obtain ⟨_, hp3, he1153_ge, _⟩ := h3
    have hp0' : p0 = 3 := hp0.symm
    have hp1' : p1 = 5 := hp1.symm
    have hp2' : p2 = 13 := hp2.symm
    have hp3' : p3 = 1153 := hp3.symm
    have ha0 : a0 = 4 := (ha0b rfl).symm
    have ha1 : a1 = 2 := (ha1b rfl).symm
    have ha2 : a2 = 1 := (ha2b rfl).symm
    rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
      try (simp at hys_len; done)
    dsimp [List.foldr] at hys_fold
    rcases hys_fold with ⟨hq1_lo, _, hq1_p, ho1, he1, hq2_lo, _, hq2_p, ho2, he2,
      hq3_lo, _, hq3_p, ho3, he3, hq4_lo, _, hq4_p, ho4, he4, _⟩
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, hp0', hp1', hp2', hp3',
      ha0, ha1, ha2] at hn_lt hn_weird hdef
    have he1153_eq : e1153 = 1 :=
      exp1153_eq_one_of_bound he1153_ge hq1_lo hq2_lo hq3_lo hq4_lo he1 he2 he3 he4 hn_lt
    rw [he1153_eq] at hn_lt hn_weird hdef
    have hn_norm : (3 ^ 4 * (5 ^ 2 * (13 ^ 1 * (1153 ^ 1 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * 1)))))))) =
        30352725 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
    rw [hn_norm] at hn_lt hn_weird hdef
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      exp_eq_one_of_bound hq1_lo hq2_lo hq3_lo hq4_lo he1 he2 he3 he4 hn_lt
    simp only [pow_one] at hn_lt hn_weird hdef
    have hq4_bd : q4 ≤ 21271 := q4_upper_bound hq1_lo hq2_lo hq3_lo hn_lt
    exact contradict_weird_core q1 q2 q3 q4 hq1_lo hq2_lo hq3_lo hq4_lo hq1_p hq2_p hq3_p hq4_p
      ho1 ho2 ho3 ho4 hq4_bd hn_weird hdef
  · cases hxs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons _ h4 => cases h4
