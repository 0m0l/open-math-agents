import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private def baseDivs : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 19437, 19551, 21483, 28861, 30723, 31899, 33957, 37107, 45353, 50127, 58311, 58653, 71687, 86583, 92169, 95697, 116963, 136059, 150381, 202027, 215061, 259749, 317471, 350889, 408177, 606081, 645183, 952413, 1052667, 1818243, 2222297, 2857239, 6666891]
private def prefix7 : List ℕ := [1, 3, 7, 9, 11, 19, 21]
private def tail88 : List ℕ := [31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 19437, 19551, 21483, 28861, 30723, 31899, 33957, 37107, 45353, 50127, 58311, 58653, 71687, 86583, 92169, 95697, 116963, 136059, 150381, 202027, 215061, 259749, 317471, 350889, 408177, 606081, 645183, 952413, 1052667, 1818243, 2222297, 2857239, 6666891]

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
  | d :: ds => decide (7 + d ≤ hi + 1) && checkTail (hi + d) ds

private theorem ok_split : prefix7 ++ tail88 = baseDivs := by decide +kernel
private theorem ok_nodup : baseDivs.Nodup := by decide +kernel
private theorem ok_dvd : baseDivs.all (fun d => 20000673 % d == 0 && decide (d < 20000673)) = true := by
  decide +kernel
private theorem ok_p7 : checkRange prefix7 7 64 = true := by decide +kernel
private theorem ok_tail : checkTail 64 tail88 = true := by decide +kernel
private theorem ok_tailHi : tailHi 64 tail88 = 19935320 := by decide +kernel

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
      exact ⟨t, ht.trans (fun x hx => by simp only [List.toFinset_cons, Finset.mem_insert] at hx ⊢; exact Or.inr hx), hsum⟩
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
      IntervalCovered L1.toFinset 7 hi →
      checkTail hi L2 = true →
      IntervalCovered (L1 ++ L2).toFinset 7 (tailHi hi L2)
  | [], L1, hi, _, hcov, _ => by simpa [tailHi] using hcov
  | d :: ds, L1, hi, hnd, hcov, hchk => by
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ L1 := by
      have h1 := hnd
      rw [List.nodup_append] at h1
      exact fun hm => h1.2.2 d hm d (by simp) rfl
    have hnd' : ((L1 ++ [d]) ++ ds).Nodup := by simpa [List.append_assoc] using hnd
    have hcov' : IntervalCovered (L1 ++ [d]).toFinset 7 (hi + d) := by
      intro s hs7 hshi
      by_cases hs : s ≤ hi
      · obtain ⟨t, ht, hsum⟩ := hcov s hs7 hs
        exact ⟨t, ht.trans (fun x hx => by simp only [List.toFinset_append, Finset.mem_union]; exact Or.inl hx), hsum⟩
      · have hlo : 7 ≤ s - d := by omega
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

private lemma baseDivs_covered :
    (∀ x ∈ baseDivs.toFinset, x ∣ 20000673 ∧ x < 20000673) ∧
    IntervalCovered baseDivs.toFinset 7 19935320 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_toFinset] at hx
    have h := ok_dvd
    rw [List.all_eq_true] at h
    have hx' := h x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
    exact ⟨Nat.dvd_of_mod_eq_zero hx'.1, hx'.2⟩
  · have hnd_p7 : prefix7.Nodup := by
      have h := ok_nodup
      rw [← ok_split, List.nodup_append] at h
      exact h.1
    have hcov0 : IntervalCovered prefix7.toFinset 7 64 :=
      intervalCovered_of_checkRange prefix7 hnd_p7 7 64 ok_p7
    have hnd_sp : (prefix7 ++ tail88).Nodup := ok_split ▸ ok_nodup
    have hcov1 := intervalCovered_tail tail88 prefix7 64 hnd_sp hcov0 ok_tail
    rw [ok_split, ok_tailHi] at hcov1
    exact hcov1

private lemma covered_scale_step {S : Finset ℕ} {M q hi : ℕ}
    (hS : ∀ x ∈ S, x ∣ M ∧ x < M)
    (hcov : IntervalCovered S 7 hi)
    (hq1 : 1 < q)
    (hcop : q.Coprime M)
    (hstep : 7 * q + 7 ≤ hi + 1) :
    (∀ x ∈ S ∪ S.image (q * ·), x ∣ M * q ∧ x < M * q) ∧
    IntervalCovered (S ∪ S.image (q * ·)) 7 (hi * (q + 1)) := by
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
    have hq_dvd_one : q ∣ 1 := (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hdvdM
    have hq_eq_one := Nat.dvd_one.mp hq_dvd_one
    omega
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxS | ⟨y, hyS, rfl⟩
    · refine ⟨dvd_mul_of_dvd_left (hS x hxS).1 q, ?_⟩
      exact lt_of_lt_of_le (hS x hxS).2 (Nat.le_mul_of_pos_right M (by omega))
    · refine ⟨mul_dvd_mul_left q (hS y hyS).1 |>.trans (by rw [mul_comm]), ?_⟩
      calc q * y < q * M := Nat.mul_lt_mul_of_pos_left (hS y hyS).2 (by omega)
        _ = M * q := mul_comm q M
  · intro s hs7 hshi
    by_cases hs : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov s hs7 hs
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · have hq0 : 0 < q := by omega
      let k := min hi ((s - 7) / q)
      let r := s - q * k
      have hk_lo : 7 ≤ k := by
        dsimp [k]
        apply le_min
        · omega
        · rw [Nat.le_div_iff_mul_le hq0]
          omega
      have hk_hi : k ≤ hi := min_le_left _ _
      have hdiv_mod := Nat.div_add_mod (s - 7) q
      have hmod_lt := Nat.mod_lt (s - 7) hq0
      have hqr_eq : q * k + r = s := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 7 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_lo : 7 ≤ r := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 7 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hmul : hi * (q + 1) = q * hi + hi := by ring
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          have hq_hi : q + 6 ≤ hi := by nlinarith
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

private lemma sum_divisors_baseM : ∑ d ∈ (20000673 : ℕ).divisors, d = 39936000 := by
  have h1 : (20000673 : ℕ) = 9 * (343 * (11 * (19 * 31))) := by norm_num
  rw [h1]
  have c1 : Nat.Coprime 9 (343 * (11 * (19 * 31))) := by decide +kernel
  have c2 : Nat.Coprime 343 (11 * (19 * 31)) := by decide +kernel
  have c3 : Nat.Coprime 11 (19 * 31) := by decide +kernel
  have c4 : Nat.Coprime 19 31 := by decide +kernel
  rw [c1.sum_divisors_mul, c2.sum_divisors_mul, c3.sum_divisors_mul, c4.sum_divisors_mul]
  have s9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide +kernel
  have s343 : ∑ d ∈ (343 : ℕ).divisors, d = 400 := by decide +kernel
  have s11 : ∑ d ∈ (11 : ℕ).divisors, d = 12 := by decide +kernel
  have s19 : ∑ d ∈ (19 : ℕ).divisors, d = 20 := by decide +kernel
  have s31 : ∑ d ∈ (31 : ℕ).divisors, d = 32 := by decide +kernel
  rw [s9, s343, s11, s19, s31]

private lemma sum_divisors_m4 : ∑ d ∈ (140004711 : ℕ).divisors, d = 279651840 := by
  have h1 : (140004711 : ℕ) = 9 * (2401 * (11 * (19 * 31))) := by norm_num
  rw [h1]
  have c1 : Nat.Coprime 9 (2401 * (11 * (19 * 31))) := by decide +kernel
  have c2 : Nat.Coprime 2401 (11 * (19 * 31)) := by decide +kernel
  have c3 : Nat.Coprime 11 (19 * 31) := by decide +kernel
  have c4 : Nat.Coprime 19 31 := by decide +kernel
  rw [c1.sum_divisors_mul, c2.sum_divisors_mul, c3.sum_divisors_mul, c4.sum_divisors_mul]
  have s9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide +kernel
  have s2401 : ∑ d ∈ (2401 : ℕ).divisors, d = 2801 := by decide +kernel
  have s11 : ∑ d ∈ (11 : ℕ).divisors, d = 12 := by decide +kernel
  have s19 : ∑ d ∈ (19 : ℕ).divisors, d = 20 := by decide +kernel
  have s31 : ∑ d ∈ (31 : ℕ).divisors, d = 32 := by decide +kernel
  rw [s9, s2401, s11, s19, s31]

private lemma sum_divisors_prime_eq {p : ℕ} (hp : p.Prime) : ∑ d ∈ p.divisors, d = p + 1 := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]

private lemma coprime_prime_of_lt {p q : ℕ} (hq : q.Prime) (hp : 0 < p) (hlt : p < q) :
    q.Coprime p :=
  hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hlt)

private lemma coprime_baseM {q : ℕ} (hq : q.Prime) (hgt : 31 < q) : q.Coprime 20000673 := by
  rw [show (20000673 : ℕ) = 3 * 3 * 7 * 7 * 7 * 11 * 19 * 31 by norm_num]
  have c3 : q.Coprime 3 := coprime_prime_of_lt hq (by omega) (by omega)
  have c7 : q.Coprime 7 := coprime_prime_of_lt hq (by omega) (by omega)
  have c11 : q.Coprime 11 := coprime_prime_of_lt hq (by omega) (by omega)
  have c19 : q.Coprime 19 := coprime_prime_of_lt hq (by omega) (by omega)
  have c31 : q.Coprime 31 := coprime_prime_of_lt hq (by omega) (by omega)
  exact (((((((c3.mul_right c3).mul_right c7).mul_right c7).mul_right c7).mul_right c11).mul_right c19).mul_right c31)

private lemma coprime_m4 {q : ℕ} (hq : q.Prime) (hgt : 31 < q) : q.Coprime 140004711 := by
  rw [show (140004711 : ℕ) = 7 * 20000673 by norm_num]
  exact (coprime_prime_of_lt hq (by omega) (by omega)).mul_right (coprime_baseM hq hgt)

private lemma mul_four_le_mul_four {a b c d a' b' c' d' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') :
    a * b * c * d ≤ a' * b' * c' * d' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd

private lemma exp_eq_one_of_bound {M q1 q2 q3 q4 e1 e2 e3 e4 : ℕ}
    (hbig : 10 ^ 21 < M * 1329 ^ 5)
    (hq1 : 1329 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3) (hq4 : q3 + 2 ≤ q4)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hbd : M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < 10 ^ 21) :
    e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 := by
  have h1 : 1329 ^ e1 ≤ q1 ^ e1 := Nat.pow_le_pow_left hq1 e1
  have h2 : 1329 ^ e2 ≤ q2 ^ e2 := Nat.pow_le_pow_left (by omega) e2
  have h3 : 1329 ^ e3 ≤ q3 ^ e3 := Nat.pow_le_pow_left (by omega) e3
  have h4 : 1329 ^ e4 ≤ q4 ^ e4 := Nat.pow_le_pow_left (by omega) e4
  have hmul : M * 1329 ^ (e1 + e2 + e3 + e4) ≤
      M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
    calc M * 1329 ^ (e1 + e2 + e3 + e4)
        = M * (1329 ^ e1 * 1329 ^ e2 * 1329 ^ e3 * 1329 ^ e4) := by
          simp only [pow_add, mul_assoc]
      _ = M * 1329 ^ e1 * 1329 ^ e2 * 1329 ^ e3 * 1329 ^ e4 := by ring
      _ ≤ M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3) h4
  by_contra hne
  have hsum5 : 5 ≤ e1 + e2 + e3 + e4 := by omega
  have hpow5 : 1329 ^ 5 ≤ 1329 ^ (e1 + e2 + e3 + e4) := Nat.pow_le_pow_right (by omega) hsum5
  have hpow5' : M * 1329 ^ 5 ≤ M * 1329 ^ (e1 + e2 + e3 + e4) :=
    Nat.mul_le_mul_left _ hpow5
  omega

private lemma mod3_ne_zero_of_prime_gt {q : ℕ} (hq : q.Prime) (h3 : 3 < q) : q % 3 ≠ 0 := by
  intro hmod
  have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hq.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega

private lemma mul_mod3_2_2 {x y : ℕ} (hx : x % 3 = 2) (hy : y % 3 = 2) : (x * y) % 3 = 1 := by
  rw [show x = 3 * (x / 3) + 2 by omega, show y = 3 * (y / 3) + 2 by omega]
  rw [show (3 * (x / 3) + 2) * (3 * (y / 3) + 2) =
      3 * (3 * (x / 3) * (y / 3) + 2 * (x / 3) + 2 * (y / 3) + 1) + 1 by ring]
  omega

private lemma mul_mod3_1_2 {x y : ℕ} (hx : x % 3 = 1) (hy : y % 3 = 2) : (x * y) % 3 = 2 := by
  rw [show x = 3 * (x / 3) + 1 by omega, show y = 3 * (y / 3) + 2 by omega]
  rw [show (3 * (x / 3) + 1) * (3 * (y / 3) + 2) =
      3 * (3 * (x / 3) * (y / 3) + 2 * (x / 3) + (y / 3)) + 2 by ring]
  omega

private lemma contradict_mod3_factor {q k r : ℕ} (hq : q % 3 = 2)
    (heq : (q + 1) * k = 6666891 * r + 1) : False := by
  rw [show q + 1 = 3 * (q / 3 + 1) by omega] at heq
  have hk : 3 * ((q / 3 + 1) * k) = 3 * (2222297 * r) + 1 := by linarith
  omega

private lemma no_e6_m3 {q1 q2 q3 q4 : ℕ}
    (hq1 : q1.Prime) (hg1 : 3 < q1)
    (hq2 : q2.Prime) (hg2 : 3 < q2)
    (hq3 : q3.Prime) (hg3 : 3 < q3)
    (hq4 : q4.Prime) (hg4 : 3 < q4)
    (heq : 6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
      6666891 * q1 * q2 * q3 * q4 + 1) : False := by
  have m1 := mod3_ne_zero_of_prime_gt hq1 hg1
  have m2 := mod3_ne_zero_of_prime_gt hq2 hg2
  have m3 := mod3_ne_zero_of_prime_gt hq3 hg3
  have m4 := mod3_ne_zero_of_prime_gt hq4 hg4
  by_cases h1 : q1 % 3 = 2
  · exact contradict_mod3_factor h1
      (show (q1 + 1) * (6656000 * (q2 + 1) * (q3 + 1) * (q4 + 1)) = 6666891 * (q1 * q2 * q3 * q4) + 1 by
        rw [show 6666891 * (q1 * q2 * q3 * q4) + 1 = 6666891 * q1 * q2 * q3 * q4 + 1 by ring, ← heq]; ring)
  by_cases h2 : q2 % 3 = 2
  · exact contradict_mod3_factor h2
      (show (q2 + 1) * (6656000 * (q1 + 1) * (q3 + 1) * (q4 + 1)) = 6666891 * (q1 * q2 * q3 * q4) + 1 by
        rw [show 6666891 * (q1 * q2 * q3 * q4) + 1 = 6666891 * q1 * q2 * q3 * q4 + 1 by ring, ← heq]; ring)
  by_cases h3 : q3 % 3 = 2
  · exact contradict_mod3_factor h3
      (show (q3 + 1) * (6656000 * (q1 + 1) * (q2 + 1) * (q4 + 1)) = 6666891 * (q1 * q2 * q3 * q4) + 1 by
        rw [show 6666891 * (q1 * q2 * q3 * q4) + 1 = 6666891 * q1 * q2 * q3 * q4 + 1 by ring, ← heq]; ring)
  by_cases h4 : q4 % 3 = 2
  · exact contradict_mod3_factor h4
      (show (q4 + 1) * (6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1)) = 6666891 * (q1 * q2 * q3 * q4) + 1 by
        rw [show 6666891 * (q1 * q2 * q3 * q4) + 1 = 6666891 * q1 * q2 * q3 * q4 + 1 by ring, ← heq]; ring)
  have p0 : 6656000 % 3 = 2 := by decide
  have p1 : (q1 + 1) % 3 = 2 := by omega
  have p2 : (q2 + 1) % 3 = 2 := by omega
  have p3 : (q3 + 1) % 3 = 2 := by omega
  have p4 : (q4 + 1) % 3 = 2 := by omega
  have a1 : (6656000 * (q1 + 1)) % 3 = 1 := mul_mod3_2_2 p0 p1
  have a2 : (6656000 * (q1 + 1) * (q2 + 1)) % 3 = 2 := mul_mod3_1_2 a1 p2
  have a3 : (6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1)) % 3 = 1 := mul_mod3_2_2 a2 p3
  have a4 : (6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 = 2 := mul_mod3_1_2 a3 p4
  have hrhs : (6666891 * q1 * q2 * q3 * q4 + 1) % 3 = 1 := by
    rw [show 6666891 * q1 * q2 * q3 * q4 + 1 = 3 * (2222297 * q1 * q2 * q3 * q4) + 1 by ring]
    omega
  omega

private lemma sq_ge_four_mul (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  rcases le_total a b with h | h
  · have hb : b = a + (b - a) := (Nat.add_sub_of_le h).symm
    rw [hb, show (a + (a + (b - a))) ^ 2 = 4 * a * (a + (b - a)) + (b - a) ^ 2 by ring]
    exact Nat.le_add_right _ _
  · have ha : a = b + (a - b) := (Nat.add_sub_of_le h).symm
    rw [ha, show (b + (a - b) + b) ^ 2 = 4 * (b + (a - b)) * b + (a - b) ^ 2 by ring]
    exact Nat.le_add_right _ _

private lemma am_gm_four (a b c d : ℕ) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := sq_ge_four_mul a b
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := sq_ge_four_mul c d
  have h3 : 4 * (a + b) * (c + d) ≤ (a + b + c + d) ^ 2 := by
    simpa [add_assoc] using sq_ge_four_mul (a + b) (c + d)
  have h4 : 16 * (4 * a * b) * (4 * c * d) ≤ 16 * (a + b) ^ 2 * (c + d) ^ 2 := by
    gcongr
  have h5 : (4 * (a + b) * (c + d)) ^ 2 ≤ ((a + b + c + d) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h3 2
  calc 256 * (a * b * c * d)
      = 16 * (4 * a * b) * (4 * c * d) := by ring
    _ ≤ 16 * (a + b) ^ 2 * (c + d) ^ 2 := h4
    _ = (4 * (a + b) * (c + d)) ^ 2 := by ring
    _ ≤ ((a + b + c + d) ^ 2) ^ 2 := h5
    _ = (a + b + c + d) ^ 4 := by ring

private lemma no_e6_m4 {q1 q2 q3 q4 : ℕ}
    (hq1 : 1329 ≤ q1) (hq2 : 1329 ≤ q2) (hq3 : 1329 ≤ q3) (hq4 : 1329 ≤ q4)
    (hn : 140004711 * q1 * q2 * q3 * q4 < 10 ^ 21)
    (heq : 46608640 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
      46668237 * q1 * q2 * q3 * q4 + 1) : False := by
  set P := q1 * q2 * q3 * q4
  have hP_pos : 1 ≤ P := by
    dsimp [P]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hP_le : P ≤ 7142616793802 := by
    by_contra hnot
    have hgt : 7142616793803 ≤ P := by omega
    have hmul : 140004711 * 7142616793803 ≤ 140004711 * P := Nat.mul_le_mul_left _ hgt
    have hbig : 10 ^ 21 ≤ 140004711 * 7142616793803 := by decide +kernel
    have hP_eq : 140004711 * P = 140004711 * q1 * q2 * q3 * q4 := by dsimp [P]; ring
    omega
  set S3 := q2 * q3 * q4 + q1 * q3 * q4 + q1 * q2 * q4 + q1 * q2 * q3
  have ham : 256 * P ^ 3 ≤ S3 ^ 4 := by
    have h0 := am_gm_four (q2 * q3 * q4) (q1 * q3 * q4) (q1 * q2 * q4) (q1 * q2 * q3)
    have hmul_eq : (q2 * q3 * q4) * (q1 * q3 * q4) * (q1 * q2 * q4) * (q1 * q2 * q3) = P ^ 3 := by
      dsimp [P]; ring
    rwa [hmul_eq] at h0
  have hconst : 59598 ^ 4 * 7142616793802 < 256 * 46608640 ^ 4 := by decide +kernel
  have hpow_lt : (59597 * P + 1) ^ 4 < (46608640 * S3) ^ 4 := by
    have h1 : 59597 * P + 1 ≤ 59598 * P := by omega
    have h2 : (59597 * P + 1) ^ 4 ≤ (59598 * P) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (59598 * P) ^ 4 = (59598 ^ 4 * P) * P ^ 3 := by ring
    have h4 : (59598 ^ 4 * P) * P ^ 3 ≤ (59598 ^ 4 * 7142616793802) * P ^ 3 := by gcongr
    have h5 : (59598 ^ 4 * 7142616793802) * P ^ 3 < (256 * 46608640 ^ 4) * P ^ 3 := by
      have hP3 : 0 < P ^ 3 := Nat.pow_pos hP_pos
      exact Nat.mul_lt_mul_of_pos_right hconst hP3
    have h6 : (256 * 46608640 ^ 4) * P ^ 3 = 46608640 ^ 4 * (256 * P ^ 3) := by ring
    have h7 : 46608640 ^ 4 * (256 * P ^ 3) ≤ 46608640 ^ 4 * S3 ^ 4 :=
      Nat.mul_le_mul_left _ ham
    have h8 : 46608640 ^ 4 * S3 ^ 4 = (46608640 * S3) ^ 4 := by ring
    omega
  have hlin_lt : 59597 * P + 1 < 46608640 * S3 := by
    by_contra hnot
    have hle : 46608640 * S3 ≤ 59597 * P + 1 := by omega
    have hpow := Nat.pow_le_pow_left hle 4
    omega
  have hexp_eq : (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
      (P + S3) + (q1 * q2 + q1 * q3 + q1 * q4 + q2 * q3 + q2 * q4 + q3 * q4 + q1 + q2 + q3 + q4 + 1) := by
    dsimp [P, S3]; ring
  have hexp : P + S3 ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    rw [hexp_eq]; exact Nat.le_add_right _ _
  have h46 : 46608640 * (P + S3) ≤ 46608640 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    have hmul : 46608640 * (P + S3) ≤ 46608640 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) :=
      Nat.mul_le_mul_left _ hexp
    rw [show 46608640 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        46608640 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) by ring]
    exact hmul
  have hrhs : 46668237 * q1 * q2 * q3 * q4 + 1 = 46608640 * P + (59597 * P + 1) := by
    dsimp [P]; ring
  omega

private lemma e_upper_bound {q4 m sdiv n e : ℕ}
    (hq4 : 1329 ≤ q4) (hn_mq4 : n = m * q4)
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

private lemma cover_upper_bound {M q1 q2 q3 q4 m e : ℕ}
    (hm_def : m = M * q1 * q2 * q3) (h2M : 2 * M ≤ 19935320 * 1329)
    (hq4 : 1329 ≤ q4) (he_lt : e < 2 * m) :
    e ≤ 19935320 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
  have h1 : 19935320 * q1 * q2 * q3 * 1329 ≤
      19935320 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
    Nat.mul_le_mul (mul_four_le_mul_four (le_refl _) (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _))
      (by omega)
  have h2 : 2 * m ≤ 19935320 * q1 * q2 * q3 * 1329 := by
    rw [hm_def]
    calc 2 * (M * q1 * q2 * q3)
        = (2 * M) * (q1 * q2 * q3) := by ring
      _ ≤ (19935320 * 1329) * (q1 * q2 * q3) := Nat.mul_le_mul_right _ h2M
      _ = 19935320 * q1 * q2 * q3 * 1329 := by ring
  omega

private lemma mul_four_ge_left {a b c d : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    a ≤ a * b * c * d :=
  le_trans (le_trans (Nat.le_mul_of_pos_right a hb) (Nat.le_mul_of_pos_right (a * b) hc))
    (Nat.le_mul_of_pos_right (a * b * c) hd)

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma contradict_weird_core (M sigM q4_bd q1 q2 q3 q4 : ℕ)
    (hM_pos : 0 < M)
    (hD_dvd : ∀ d ∈ baseDivs.toFinset, d ∣ M ∧ d < M)
    (hcop_M : ∀ q : ℕ, q.Prime → 31 < q → q.Coprime M)
    (hsig_M : ∑ d ∈ M.divisors, d = sigM)
    (h2M_le : 2 * M ≤ 19935320 * 1329)
    (hq4_bd : q4 ≤ q4_bd)
    (hstep_q4 : 7 * q4_bd + 7 ≤ 19935320)
    (hq1_lo : 1329 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3) (hq4_lo : q3 + 2 ≤ q4)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (hn_weird : (M * q1 * q2 * q3 * q4).Weird)
    (hdef : ∀ d ∈ (M * q1 * q2 * q3 * q4).properDivisors, d.Deficient)
    (he7_of_eq : ∀ e : ℕ, 0 < e →
      sigM * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) = 2 * M * (q1 * q2 * q3 * q4) + e →
      7 ≤ e) : False := by
  obtain ⟨m, hm_def⟩ : ∃ m, m = M * q1 * q2 * q3 := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = M * q1 * q2 * q3 * q4 := ⟨_, rfl⟩
  rw [← hn_def] at hn_weird hdef
  have c1 : q1.Coprime M := hcop_M q1 hq1_p (by omega)
  have c2 : q2.Coprime (M * q1) :=
    (hcop_M q2 hq2_p (by omega)).mul_right (coprime_prime_of_lt hq2_p hq1_p.pos (by omega))
  have c3 : q3.Coprime (M * q1 * q2) :=
    ((hcop_M q3 hq3_p (by omega)).mul_right (coprime_prime_of_lt hq3_p hq1_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq3_p hq2_p.pos (by omega))
  have c4 : q4.Coprime m := by
    rw [hm_def]
    exact (((hcop_M q4 hq4_p (by omega)).mul_right (coprime_prime_of_lt hq4_p hq1_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq4_p hq2_p.pos (by omega))).mul_right
      (coprime_prime_of_lt hq4_p hq3_p.pos (by omega))
  have hsum_m : ∑ d ∈ m.divisors, d = sigM * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    rw [hm_def, c3.symm.sum_divisors_mul, c2.symm.sum_divisors_mul, c1.symm.sum_divisors_mul,
      hsig_M, sum_divisors_prime_eq hq1_p, sum_divisors_prime_eq hq2_p, sum_divisors_prime_eq hq3_p]
  have hn_mq4 : n = m * q4 := by rw [hn_def, hm_def]
  have hsum_n : ∑ d ∈ n.divisors, d = sigM * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    rw [hn_mq4, c4.symm.sum_divisors_mul, hsum_m, sum_divisors_prime_eq hq4_p]
  have hab : n < ∑ d ∈ n.properDivisors, d := hn_weird.1
  obtain ⟨e, he_def⟩ : ∃ e, e = (∑ d ∈ n.properDivisors, d) - n := ⟨_, rfl⟩
  have hprop_eq : ∑ d ∈ n.properDivisors, d = n + e := by omega
  have he_pos : 0 < e := by omega
  have hdiv_sum : ∑ d ∈ n.divisors, d = 2 * n + e := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, hprop_eq]
    omega
  have he_eq : sigM * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
      2 * M * (q1 * q2 * q3 * q4) + e := by
    rw [show sigM * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
        sigM * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) by ring]
    rw [show 2 * M * (q1 * q2 * q3 * q4) = 2 * (M * q1 * q2 * q3 * q4) by ring]
    rw [← hsum_n, hdiv_sum, hn_def]
  have he7 : 7 ≤ e := he7_of_eq e he_pos he_eq
  have hm_pos : 1 ≤ m := by
    rw [hm_def]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM_pos hq1_p.pos) hq2_p.pos) hq3_p.pos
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
    exact Nat.mul_le_mul_right _ (by omega)
  have he_lt : e < 2 * m := e_upper_bound (by omega) hn_mq4 hdiv_sum hn_div_le hm_pos
  have hcov0 := baseDivs_covered.2
  have ⟨hS1, hcov1⟩ := covered_scale_step hD_dvd hcov0 (by omega) c1 (by omega)
  have hstep2 : 7 * q2 + 7 ≤ 19935320 * (q1 + 1) + 1 := by
    have : 19935320 ≤ 19935320 * (q1 + 1) := Nat.le_mul_of_pos_right 19935320 (by omega)
    omega
  have ⟨hS2, hcov2⟩ := covered_scale_step hS1 hcov1 (by omega) c2 hstep2
  have hstep3 : 7 * q3 + 7 ≤ 19935320 * (q1 + 1) * (q2 + 1) + 1 := by
    have : 19935320 ≤ 19935320 * (q1 + 1) * (q2 + 1) :=
      le_trans (Nat.le_mul_of_pos_right 19935320 (by omega))
        (Nat.le_mul_of_pos_right (19935320 * (q1 + 1)) (by omega))
    omega
  have ⟨hS3, hcov3⟩ := covered_scale_step hS2 hcov2 (by omega) c3 hstep3
  have hstep4 : 7 * q4 + 7 ≤ 19935320 * (q1 + 1) * (q2 + 1) * (q3 + 1) + 1 := by
    have : 19935320 ≤ 19935320 * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
      mul_four_ge_left (by omega) (by omega) (by omega)
    omega
  have ⟨hS4, hcov4⟩ := covered_scale_step hS3 hcov3 (by omega) (hm_def ▸ c4) hstep4
  have he_le : e ≤ 19935320 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
    cover_upper_bound hm_def h2M_le (by omega) he_lt
  obtain ⟨t, ht_sub, hsum_t⟩ := hcov4 e he7 he_le
  have ht_prop : t ⊆ n.properDivisors := by
    intro x hx
    have hxn := hS4 x (ht_sub hx)
    rw [Nat.mem_properDivisors, hn_def]
    exact ⟨by simpa [mul_assoc] using hxn.1, by simpa [mul_assoc] using hxn.2⟩
  have hcomp : ∑ x ∈ n.properDivisors \ t, x = n := by
    have hs := Finset.sum_sdiff (f := fun x : ℕ => x) ht_prop
    rw [hsum_t, hprop_eq] at hs
    omega
  exact hn_weird.2 ⟨hn_weird.pos, n.properDivisors \ t, Finset.sdiff_subset, hcomp⟩

private lemma mod6_of_six_mul_eq {A B e : ℕ} (h : 6 * A = 6 * B + e) : e % 6 = 0 := by omega

private lemma cancel_six_mul_add_six {A B : ℕ} (h : 6 * A = 6 * B + 6) : A = B + 1 := by omega

private lemma ge_seven_of_pos_mod6_ne6 {e : ℕ} (hpos : 0 < e) (hmod : e % 6 = 0) (hne : e ≠ 6) : 7 ≤ e := by
  omega

private lemma contradict_weird_m3 (q1 q2 q3 q4 : ℕ)
    (hq1_lo : 1329 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3) (hq4_lo : q3 + 2 ≤ q4)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (hn_lt : 20000673 * q1 * q2 * q3 * q4 < 10 ^ 21)
    (hn_weird : (20000673 * q1 * q2 * q3 * q4).Weird)
    (hdef : ∀ d ∈ (20000673 * q1 * q2 * q3 * q4).properDivisors, d.Deficient) : False := by
  have hq4_bd : q4 ≤ 21304 := by
    by_contra hnot
    have hgt : 21305 ≤ q4 := by omega
    have hmul : 20000673 * 1329 * 1329 * 1329 * 21305 ≤ 20000673 * q1 * q2 * q3 * q4 :=
      Nat.mul_le_mul (mul_four_le_mul_four (le_refl _) hq1_lo (by omega) (by omega)) hgt
    have hbig : 10 ^ 21 ≤ 20000673 * 1329 * 1329 * 1329 * 21305 := by decide +kernel
    omega
  refine contradict_weird_core 20000673 39936000 21304 q1 q2 q3 q4
    (by norm_num) baseDivs_covered.1 (fun _ => coprime_baseM) sum_divisors_baseM
    (by norm_num) hq4_bd (by norm_num) hq1_lo hq2_lo hq3_lo hq4_lo hq1_p hq2_p hq3_p hq4_p
    hn_weird hdef ?_
  intro e he_pos he_eq
  have he_mod6 : e % 6 = 0 := by
    have h6 : 6 * (6656000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) =
        6 * (6666891 * (q1 * q2 * q3 * q4)) + e := by
      calc 6 * (6656000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)))
          = 39936000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by ring
        _ = 2 * 20000673 * (q1 * q2 * q3 * q4) + e := he_eq
        _ = 6 * (6666891 * (q1 * q2 * q3 * q4)) + e := by ring
    exact mod6_of_six_mul_eq h6
  have he_ne6 : e ≠ 6 := by
    intro he6
    rw [he6] at he_eq
    have heq6 : 6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        6666891 * q1 * q2 * q3 * q4 + 1 := by
      have h6 : 6 * (6656000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) =
          6 * (6666891 * (q1 * q2 * q3 * q4)) + 6 := by
        calc 6 * (6656000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)))
            = 39936000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by ring
          _ = 2 * 20000673 * (q1 * q2 * q3 * q4) + 6 := he_eq
          _ = 6 * (6666891 * (q1 * q2 * q3 * q4)) + 6 := by ring
      have htmp : 6656000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
          6666891 * (q1 * q2 * q3 * q4) + 1 := cancel_six_mul_add_six h6
      calc 6656000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)
          = 6656000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by ring
        _ = 6666891 * (q1 * q2 * q3 * q4) + 1 := htmp
        _ = 6666891 * q1 * q2 * q3 * q4 + 1 := by ring
    exact no_e6_m3 hq1_p (by omega) hq2_p (by omega) hq3_p (by omega) hq4_p (by omega) heq6
  exact ge_seven_of_pos_mod6_ne6 he_pos he_mod6 he_ne6

private lemma contradict_weird_m4 (q1 q2 q3 q4 : ℕ)
    (hq1_lo : 1329 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3) (hq4_lo : q3 + 2 ≤ q4)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (hn_lt : 140004711 * q1 * q2 * q3 * q4 < 10 ^ 21)
    (hn_weird : (140004711 * q1 * q2 * q3 * q4).Weird)
    (hdef : ∀ d ∈ (140004711 * q1 * q2 * q3 * q4).properDivisors, d.Deficient) : False := by
  have hq4_bd : q4 ≤ 3043 := by
    by_contra hnot
    have hgt : 3044 ≤ q4 := by omega
    have hmul : 140004711 * 1329 * 1329 * 1329 * 3044 ≤ 140004711 * q1 * q2 * q3 * q4 :=
      Nat.mul_le_mul (mul_four_le_mul_four (le_refl _) hq1_lo (by omega) (by omega)) hgt
    have hbig : 10 ^ 21 ≤ 140004711 * 1329 * 1329 * 1329 * 3044 := by decide +kernel
    omega
  have hD_m4 : ∀ d ∈ baseDivs.toFinset, d ∣ 140004711 ∧ d < 140004711 := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := baseDivs_covered.1 d hd
    refine ⟨?_, by omega⟩
    rw [show (140004711 : ℕ) = 7 * 20000673 by norm_num]
    exact dvd_mul_of_dvd_right hd1 7
  refine contradict_weird_core 140004711 279651840 3043 q1 q2 q3 q4
    (by norm_num) hD_m4 (fun _ => coprime_m4) sum_divisors_m4
    (by norm_num) hq4_bd (by norm_num) hq1_lo hq2_lo hq3_lo hq4_lo hq1_p hq2_p hq3_p hq4_p
    hn_weird hdef ?_
  intro e he_pos he_eq
  have he_mod6 : e % 6 = 0 := by
    have h6 : 6 * (46608640 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) =
        6 * (46668237 * (q1 * q2 * q3 * q4)) + e := by
      calc 6 * (46608640 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)))
          = 279651840 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by ring
        _ = 2 * 140004711 * (q1 * q2 * q3 * q4) + e := he_eq
        _ = 6 * (46668237 * (q1 * q2 * q3 * q4)) + e := by ring
    exact mod6_of_six_mul_eq h6
  have he_ne6 : e ≠ 6 := by
    intro he6
    rw [he6] at he_eq
    have heq6 : 46608640 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        46668237 * q1 * q2 * q3 * q4 + 1 := by
      have h6 : 6 * (46608640 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) =
          6 * (46668237 * (q1 * q2 * q3 * q4)) + 6 := by
        calc 6 * (46608640 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)))
            = 279651840 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by ring
          _ = 2 * 140004711 * (q1 * q2 * q3 * q4) + 6 := he_eq
          _ = 6 * (46668237 * (q1 * q2 * q3 * q4)) + 6 := by ring
      have htmp : 46608640 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) =
          46668237 * (q1 * q2 * q3 * q4) + 1 := cancel_six_mul_add_six h6
      calc 46608640 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)
          = 46608640 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by ring
        _ = 46668237 * (q1 * q2 * q3 * q4) + 1 := htmp
        _ = 46668237 * q1 * q2 * q3 * q4 + 1 := by ring
    exact no_e6_m4 hq1_lo (by omega) (by omega) (by omega) hn_lt heq6
  exact ge_seven_of_pos_mod6_ne6 he_pos he_mod6 he_ne6

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1]
  intro _ xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨_, _⟩ hn_lt hn_weird hdef
  rcases xs with _ | ⟨⟨p0, a0⟩, _ | ⟨⟨p1, e7⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
  · cases hxs
  · cases hxs with | cons _ h1 => cases h1
  · cases hxs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2
  · cases hxs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3
  · cases hxs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons _ h4 => cases h4
  · cases hxs with | cons h0 hxs1 =>
    cases hxs1 with | cons h1 hxs2 =>
    cases hxs2 with | cons h2 hxs3 =>
    cases hxs3 with | cons h3 hxs4 =>
    cases hxs4 with | cons h4 hxs5 =>
    cases hxs5 with | nil =>
    obtain ⟨_, hp0, _, ha0b⟩ := h0
    obtain ⟨_, hp1, he7_ge, _⟩ := h1
    obtain ⟨_, hp2, _, ha2b⟩ := h2
    obtain ⟨_, hp3, _, ha3b⟩ := h3
    obtain ⟨_, hp4, _, ha4b⟩ := h4
    have hp0' : p0 = 3 := hp0.symm
    have hp1' : p1 = 7 := hp1.symm
    have hp2' : p2 = 11 := hp2.symm
    have hp3' : p3 = 19 := hp3.symm
    have hp4' : p4 = 31 := hp4.symm
    have ha0 : a0 = 2 := (ha0b rfl).symm
    have he7_3 : 3 ≤ e7 := he7_ge
    have ha2 : a2 = 1 := (ha2b rfl).symm
    have ha3 : a3 = 1 := (ha3b rfl).symm
    have ha4 : a4 = 1 := (ha4b rfl).symm
    rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
      try (simp at hys_len; done)
    dsimp [List.foldr] at hys_fold
    rcases hys_fold with ⟨hq1_lo, _, hq1_p, _, he1, hq2_lo, _, hq2_p, _, he2,
      hq3_lo, _, hq3_p, _, he3, hq4_lo, _, hq4_p, _, he4, _⟩
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, hp0', hp1', hp2', hp3', hp4',
      ha0, ha2, ha3, ha4] at hn_lt hn_weird hdef
    have he7_le : e7 ≤ 4 := by
      by_contra hnot
      have he7_5 : 5 ≤ e7 := by omega
      have h7_pow : 7 ^ 5 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) he7_5
      have hq1p : 1329 ≤ q1 ^ e1 := le_trans hq1_lo (Nat.le_self_pow he1.ne' q1)
      have hq2p : 1329 ≤ q2 ^ e2 := le_trans (by omega) (Nat.le_self_pow he2.ne' q2)
      have hq3p : 1329 ≤ q3 ^ e3 := le_trans (by omega) (Nat.le_self_pow he3.ne' q3)
      have hq4p : 1329 ≤ q4 ^ e4 := le_trans (by omega) (Nat.le_self_pow he4.ne' q4)
      have hmul : 3 ^ 2 * 7 ^ 5 * 11 ^ 1 * 19 ^ 1 * 31 ^ 1 * 1329 * 1329 * 1329 * 1329 ≤
          3 ^ 2 * (7 ^ e7 * (11 ^ 1 * (19 ^ 1 * (31 ^ 1 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))))))) := by
        have hsub : 3 ^ 2 * 7 ^ 5 * 11 ^ 1 * 19 ^ 1 * 31 ^ 1 * 1329 * 1329 * 1329 * 1329 =
            3 ^ 2 * (7 ^ 5 * (11 ^ 1 * (19 ^ 1 * (31 ^ 1 * (1329 * (1329 * (1329 * 1329))))))) := by ring
        rw [hsub]
        gcongr
      have hbig : 10 ^ 21 ≤ 3 ^ 2 * 7 ^ 5 * 11 ^ 1 * 19 ^ 1 * 31 ^ 1 * 1329 * 1329 * 1329 * 1329 := by
        decide +kernel
      omega
    have he7_cases : e7 = 3 ∨ e7 = 4 := by
      have : 3 ≤ e7 := he7_3
      have : e7 ≤ 4 := he7_le
      omega
    rcases he7_cases with he7_eq | he7_eq
    · rw [he7_eq] at hn_lt hn_weird hdef
      have hn_norm : (3 ^ 2 * (7 ^ 3 * (11 ^ 1 * (19 ^ 1 * (31 ^ 1 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)))))))) =
          20000673 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
      rw [hn_norm] at hn_lt hn_weird hdef
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        exp_eq_one_of_bound (by decide +kernel) hq1_lo hq2_lo hq3_lo hq4_lo he1 he2 he3 he4 hn_lt
      simp only [pow_one] at hn_lt hn_weird hdef
      exact contradict_weird_m3 q1 q2 q3 q4 hq1_lo hq2_lo hq3_lo hq4_lo hq1_p hq2_p hq3_p hq4_p
        hn_lt hn_weird hdef
    · rw [he7_eq] at hn_lt hn_weird hdef
      have hn_norm : (3 ^ 2 * (7 ^ 4 * (11 ^ 1 * (19 ^ 1 * (31 ^ 1 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)))))))) =
          140004711 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
      rw [hn_norm] at hn_lt hn_weird hdef
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        exp_eq_one_of_bound (by decide +kernel) hq1_lo hq2_lo hq3_lo hq4_lo he1 he2 he3 he4 hn_lt
      simp only [pow_one] at hn_lt hn_weird hdef
      exact contradict_weird_m4 q1 q2 q3 q4 hq1_lo hq2_lo hq3_lo hq4_lo hq1_p hq2_p hq3_p hq4_p
        hn_lt hn_weird hdef
  · cases hxs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons _ h4 => cases h4 with | cons _ h5 => cases h5
