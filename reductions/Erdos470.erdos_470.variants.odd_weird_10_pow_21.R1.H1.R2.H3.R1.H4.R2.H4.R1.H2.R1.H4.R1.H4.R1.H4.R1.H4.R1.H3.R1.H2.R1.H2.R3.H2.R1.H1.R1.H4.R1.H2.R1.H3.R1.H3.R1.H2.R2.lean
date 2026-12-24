import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4.R1.H2.R1.H3.R1.H3.R1.H2.R2 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4.R1.H2.R1.H3.R1.H3.R1.H2
-- Credit: @lee-pedri

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R2

def H1 : Prop :=
  ∀ e7 k13 e19 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ,
    1 ≤ e7 → 1 ≤ k13 → 1 ≤ e19 → 1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 → 1 ≤ e5 →
    43 ≤ p2 → p2 < p3 → p3 < p4 → p4 < p5 →
    p2.Prime → p3.Prime → p4.Prime → p5.Prime →
    let n := 3 ^ 3 * 7 ^ e7 * 13 ^ (2 * k13) * 19 ^ e19 * 41 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
    n < 10 ^ 21 →
    ((2 ≤ k13 ∧ ∑ d ∈ n.divisors, d = 2 * n + 2) ∨
      ∑ d ∈ n.divisors, d = 2 * n + 6 ∨
      ∑ d ∈ n.divisors, d = 2 * n + 18) →
    False

def H2 : Prop :=
  ∀ k13 e19 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ,
    1 ≤ k13 → 1 ≤ e19 → 1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 → 1 ≤ e5 →
    53 ≤ p1 → p1 < 151 → p1 < p2 → p2 < p3 → p3 < p4 → p4 < p5 →
    p1.Prime → p2.Prime → p3.Prime → p4.Prime → p5.Prime →
    let n := 3 ^ 3 * 7 ^ 1 * 13 ^ (2 * k13) * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
    n < 10 ^ 21 →
    ((2 ≤ k13 ∧ ∑ d ∈ n.divisors, d = 2 * n + 2) ∨
      ∑ d ∈ n.divisors, d = 2 * n + 6 ∨
      ∑ d ∈ n.divisors, d = 2 * n + 18) →
    False

section

private lemma foldl_and_false19 :
    ∀ (l : List ℕ) (r : ℕ),
      (l.foldl (fun (acc : ℕ × Bool) a => (acc.1 + a, acc.2 && decide (a + 18 ≤ acc.1))) (r, false)).2 = false
  | [], _ => rfl
  | _ :: t, r => by simp [List.foldl, foldl_and_false19]

private lemma cover_insert19 {A : Finset ℕ} {R a : ℕ}
    (_hR : 19 ≤ R)
    (hcov : ∀ x, 19 ≤ x → x ≤ R → ∃ s ⊆ A, ∑ i ∈ s, i = x)
    (ha : a ∉ A) (hle : a + 18 ≤ R) :
    ∀ x, 19 ≤ x → x ≤ R + a → ∃ s ⊆ insert a A, ∑ i ∈ s, i = x := by
  intro x hx19 hxR
  by_cases hleR : x ≤ R
  · obtain ⟨s, hsA, hsum⟩ := hcov x hx19 hleR
    exact ⟨s, hsA.trans (Finset.subset_insert a A), hsum⟩
  · have hxa19 : 19 ≤ x - a := by omega
    have hxaR : x - a ≤ R := by omega
    obtain ⟨s, hsA, hsum⟩ := hcov (x - a) hxa19 hxaR
    refine ⟨insert a s, Finset.insert_subset_insert a hsA, ?_⟩
    rw [Finset.sum_insert (fun h => ha (hsA h)), hsum]
    omega

private lemma cover_append_list19 :
    ∀ (l : List ℕ) (A : Finset ℕ) (R : ℕ),
      19 ≤ R →
      (∀ x, 19 ≤ x → x ≤ R → ∃ s ⊆ A, ∑ i ∈ s, i = x) →
      l.Nodup →
      (∀ a ∈ l, a ∉ A) →
      (l.foldl (fun (acc : ℕ × Bool) a => (acc.1 + a, acc.2 && decide (a + 18 ≤ acc.1))) (R, true)).2 = true →
      ∀ x, 19 ≤ x → x ≤ R + l.sum → ∃ s ⊆ A ∪ l.toFinset, ∑ i ∈ s, i = x
  | [], A, R, _, hcov, _, _, _, x, hx19, hxR => by
    simp only [List.sum_nil, add_zero, List.toFinset_nil, Finset.union_empty] at hxR ⊢
    exact hcov x hx19 hxR
  | a :: t, A, R, hR, hcov, hnd, hdisj, hfold, x, hx19, hxR => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Bool.true_and] at hfold
    have ha_le : a + 18 ≤ R := by
      by_contra h
      have hf : decide (a + 18 ≤ R) = false := by simpa using h
      rw [hf, foldl_and_false19] at hfold
      exact Bool.false_ne_true hfold
    have ht_true : decide (a + 18 ≤ R) = true := by simpa using ha_le
    rw [ht_true] at hfold
    have hcov' := cover_insert19 hR hcov (hdisj a (by simp)) ha_le
    have hdisj' : ∀ b ∈ t, b ∉ insert a A := by
      intro b hb hmem
      rcases Finset.mem_insert.mp hmem with rfl | hbA
      · exact hnd.1 hb
      · exact hdisj b (by simp [hb]) hbA
    have hR' : 19 ≤ R + a := by omega
    have hxR' : x ≤ (R + a) + t.sum := by
      simp only [List.sum_cons] at hxR
      omega
    obtain ⟨s, hs, hsum⟩ := cover_append_list19 t (insert a A) (R + a) hR' hcov' hnd.2 hdisj' hfold x hx19 hxR'
    refine ⟨s, hs.trans ?_, hsum⟩
    intro z hz
    simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hz ⊢
    tauto

private lemma base7_cover :
    ∀ x, 19 ≤ x → x ≤ 62 →
      ∃ s ⊆ ({1, 3, 7, 9, 13, 21, 27} : Finset ℕ), ∑ i ∈ s, i = x := by
  have hdec : ∀ x ∈ Finset.Icc 19 62,
      (∃ s ∈ ({1, 3, 7, 9, 13, 21} : Finset ℕ).powerset, ∑ i ∈ s, i = x) ∨
      (27 ≤ x ∧ ∃ s ∈ ({1, 3, 7, 9, 13, 21} : Finset ℕ).powerset, ∑ i ∈ s, i = x - 27) := by
    decide
  have hsub6 : ({1, 3, 7, 9, 13, 21} : Finset ℕ) ⊆ {1, 3, 7, 9, 13, 21, 27} := by decide
  have h27not : (27 : ℕ) ∉ ({1, 3, 7, 9, 13, 21} : Finset ℕ) := by decide
  have h27in : (27 : ℕ) ∈ ({1, 3, 7, 9, 13, 21, 27} : Finset ℕ) := by decide
  intro x hx19 hx62
  rcases hdec x (Finset.mem_Icc.mpr ⟨hx19, hx62⟩) with ⟨s, hs, hsum⟩ | ⟨hx27, s, hs, hsum⟩
  · exact ⟨s, (Finset.mem_powerset.mp hs).trans hsub6, hsum⟩
  · have hs6 := Finset.mem_powerset.mp hs
    refine ⟨insert 27 s, Finset.insert_subset h27in (hs6.trans hsub6), ?_⟩
    rw [Finset.sum_insert (fun h => h27not (hs6 h)), hsum]
    omega

private lemma cover_46683 :
    ∃ A : Finset ℕ,
      ({1, 3, 7, 9, 13, 21, 27} : Finset ℕ) ⊆ A ∧
      (∀ a ∈ A, a ∣ 46683 ∧ a < 46683) ∧
      ∀ x, 19 ≤ x → x ≤ 42898 → ∃ s ⊆ A, ∑ i ∈ s, i = x := by
  let base : Finset ℕ := {1, 3, 7, 9, 13, 21, 27}
  let rem : List ℕ :=
    [19, 39, 57, 63, 91, 117, 133, 171, 189, 247, 273, 351, 399, 513, 741, 819, 1197,
     1729, 2223, 2457, 3591, 5187, 6669, 15561]
  refine ⟨base ∪ rem.toFinset, Finset.subset_union_left, ?_, ?_⟩
  · have h1 : ∀ a ∈ base, a ∣ 46683 ∧ a < 46683 := by decide
    have h2 : ∀ a ∈ rem, a ∣ 46683 ∧ a < 46683 := by decide
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact h1 a h
    · exact h2 a (List.mem_toFinset.mp h)
  · have hnd : rem.Nodup := by decide
    have hdisj : ∀ a ∈ rem, a ∉ base := by decide
    have hfold :
        (rem.foldl (fun (acc : ℕ × Bool) a => (acc.1 + a, acc.2 && decide (a + 18 ≤ acc.1))) (62, true)).2 = true := by
      decide
    have hsum : 62 + rem.sum = 42898 := by decide
    intro x hx19 hxR
    rw [← hsum] at hxR
    exact cover_append_list19 rem base 62 (by omega) base7_cover hnd hdisj hfold x hx19 hxR

private lemma cover_scale_res {M q R0 : ℕ} {A0 C : Finset ℕ}
    (hq : 0 < q) (hC_sub : C ⊆ A0)
    (hC_ndiv : ∀ c ∈ C, ¬ (q ∣ c))
    (hC_res : ∀ r < q, ∃ s ⊆ C, (∑ i ∈ s, i) % q = r ∧ (∑ i ∈ s, i) + 19 * q ≤ R0)
    (hA0_div : ∀ a ∈ A0, a ∣ M ∧ a < M)
    (hcov0 : ∀ x, 19 ≤ x → x ≤ R0 → ∃ s ⊆ A0, ∑ i ∈ s, i = x) :
    ∀ k : ℕ, ∃ B : Finset ℕ,
      A0 ⊆ B ∧
      (∀ b ∈ B, b ∣ M * q ^ k ∧ b < M * q ^ k) ∧
      ∀ x, 19 ≤ x → x ≤ q ^ k * R0 → ∃ s ⊆ B, ∑ i ∈ s, i = x := by
  intro k
  induction k with
  | zero =>
    refine ⟨A0, Finset.Subset.refl A0, ?_, ?_⟩
    · simpa using hA0_div
    · simpa using hcov0
  | succ k ih =>
    obtain ⟨Bk, _, hBk_div, hcovBk⟩ := ih
    refine ⟨A0 ∪ Bk.image (fun b => q * b), Finset.subset_union_left, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_union.mp hb with hbA | hbImg
      · have h1 := hA0_div b hbA
        exact ⟨dvd_mul_of_dvd_left h1.1 _, lt_of_lt_of_le h1.2 (Nat.le_mul_of_pos_right M (pow_pos hq _))⟩
      · rcases Finset.mem_image.mp hbImg with ⟨c, hc, rfl⟩
        have h1 := hBk_div c hc
        constructor
        · rw [show M * q ^ (k + 1) = q * (M * q ^ k) by ring]
          exact mul_dvd_mul_left q h1.1
        · rw [show M * q ^ (k + 1) = q * (M * q ^ k) by ring]
          exact Nat.mul_lt_mul_of_pos_left h1.2 hq
    · intro x hx19 hxR
      by_cases hle : x ≤ R0
      · obtain ⟨s, hs, hsum⟩ := hcov0 x hx19 hle
        exact ⟨s, hs.trans Finset.subset_union_left, hsum⟩
      · obtain ⟨sC, hsC, hmodC, hbdC⟩ := hC_res (x % q) (Nat.mod_lt x hq)
        set c := ∑ i ∈ sC, i
        have hc_lt : c < x := by omega
        have hq_dvd : q ∣ x - c := (Nat.modEq_iff_dvd' (le_of_lt hc_lt)).mp hmodC
        set t := (x - c) / q
        have hqt : q * t = x - c := Nat.mul_div_cancel' hq_dvd
        have ht19 : 19 ≤ t := by
          have : q * 19 ≤ q * t := by omega
          exact Nat.le_of_mul_le_mul_left this hq
        have htR : t ≤ q ^ k * R0 := by
          have h1 : q * t ≤ q * (q ^ k * R0) := by
            rw [show q * (q ^ k * R0) = q ^ (k + 1) * R0 by ring]
            omega
          exact Nat.le_of_mul_le_mul_left h1 hq
        obtain ⟨sB, hsB, hsumB⟩ := hcovBk t ht19 htR
        have hdisj : Disjoint sC (sB.image (fun b => q * b)) := by
          rw [Finset.disjoint_left]
          intro u huC huB
          rcases Finset.mem_image.mp huB with ⟨b, _, rfl⟩
          exact hC_ndiv (q * b) (hsC huC) ⟨b, rfl⟩
        refine ⟨sC ∪ sB.image (fun b => q * b), ?_, ?_⟩
        · exact Finset.union_subset_union (hsC.trans hC_sub) (Finset.image_subset_image hsB)
        · rw [Finset.sum_union hdisj]
          have hinj : Function.Injective (fun b => q * b) := fun b1 b2 h => Nat.eq_of_mul_eq_mul_left hq h
          rw [Finset.sum_image (fun b1 _ b2 _ h => hinj h), ← Finset.mul_sum, hsumB]
          omega

private lemma cover_mul_step19 {A B : Finset ℕ} {p R RB : ℕ}
    (hp : 0 < p) (hR : 19 * (p + 1) ≤ R) (hRB : R ≤ RB)
    (hdisj : ∀ a ∈ A, ¬ (p ∣ a))
    (hcovA : ∀ x, 19 ≤ x → x ≤ R → ∃ s ⊆ A, ∑ i ∈ s, i = x)
    (hcovB : ∀ x, 19 ≤ x → x ≤ RB → ∃ s ⊆ B, ∑ i ∈ s, i = x) :
    ∀ x, 19 ≤ x → x ≤ R + p * RB →
      ∃ s ⊆ A ∪ B.image (fun b => p * b), ∑ i ∈ s, i = x := by
  intro x hx19 hxR
  by_cases hleR : x ≤ R
  · obtain ⟨s, hsA, hsum⟩ := hcovA x hx19 hleR
    exact ⟨s, hsA.trans Finset.subset_union_left, hsum⟩
  · let q := min ((x - 19) / p) RB
    have hq19 : 19 ≤ q := by
      refine le_min ?_ (by omega)
      rw [Nat.le_div_iff_mul_le hp]
      omega
    have hqRB : q ≤ RB := min_le_right _ _
    have hpq_le : p * q ≤ x := by
      have h1 : q ≤ (x - 19) / p := min_le_left _ _
      have h2 : p * ((x - 19) / p) ≤ x - 19 := Nat.mul_div_le (x - 19) p
      have h3 : p * q ≤ x - 19 := le_trans (Nat.mul_le_mul_left p h1) h2
      omega
    have hz19 : 19 ≤ x - p * q := by
      have h1 : q ≤ (x - 19) / p := min_le_left _ _
      have h2 : p * ((x - 19) / p) ≤ x - 19 := Nat.mul_div_le (x - 19) p
      have h3 : p * q ≤ x - 19 := le_trans (Nat.mul_le_mul_left p h1) h2
      omega
    have hzR : x - p * q ≤ R := by
      by_cases hcmp : (x - 19) / p ≤ RB
      · have hqeq : q = (x - 19) / p := min_eq_left hcmp
        rw [hqeq]
        have hmod : p * ((x - 19) / p) + (x - 19) % p = x - 19 := Nat.div_add_mod (x - 19) p
        have hlt : (x - 19) % p < p := Nat.mod_lt (x - 19) hp
        omega
      · have hqeq : q = RB := min_eq_right (le_of_not_ge hcmp)
        rw [hqeq]
        omega
    obtain ⟨sB, hsB, hsumB⟩ := hcovB q hq19 hqRB
    obtain ⟨sA, hsA, hsumA⟩ := hcovA (x - p * q) hz19 hzR
    have hdisj_s : Disjoint sA (sB.image (fun b => p * b)) := by
      rw [Finset.disjoint_left]
      intro u huA huB
      rcases Finset.mem_image.mp huB with ⟨b, _, rfl⟩
      exact hdisj (p * b) (hsA huA) ⟨b, rfl⟩
    refine ⟨sA ∪ sB.image (fun b => p * b), ?_, ?_⟩
    · exact Finset.union_subset_union hsA (Finset.image_subset_image hsB)
    · rw [Finset.sum_union hdisj_s, hsumA]
      have hinj : Function.Injective (fun b => p * b) := fun b1 b2 h => Nat.eq_of_mul_eq_mul_left hp h
      rw [Finset.sum_image (fun b1 _ b2 _ h => hinj h), ← Finset.mul_sum, hsumB]
      omega

private lemma cover_prime_pow19 {M p R : ℕ} {A : Finset ℕ}
    (hp : p.Prime) (hndiv : ¬ (p ∣ M))
    (hA : ∀ a ∈ A, a ∣ M ∧ a < M)
    (hR : 19 * (p + 1) ≤ R)
    (hcov : ∀ x, 19 ≤ x → x ≤ R → ∃ s ⊆ A, ∑ i ∈ s, i = x) :
    ∀ e : ℕ, ∃ B : Finset ℕ,
      (∀ b ∈ B, b ∣ M * p ^ e ∧ b < M * p ^ e) ∧
      ∀ x, 19 ≤ x → x ≤ (∑ d ∈ (p ^ e).divisors, d) * R → ∃ s ⊆ B, ∑ i ∈ s, i = x := by
  have hdisjA : ∀ a ∈ A, ¬ (p ∣ a) := fun a ha hpa => hndiv (dvd_trans hpa (hA a ha).1)
  have hpos : 0 < p := hp.pos
  intro e
  induction e with
  | zero =>
    refine ⟨A, ?_, ?_⟩
    · simpa using hA
    · simpa using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk, hcovBk⟩ := ih
    have hσ_eq : ∑ d ∈ (p ^ (k + 1)).divisors, d = 1 + p * (∑ d ∈ (p ^ k).divisors, d) := by
      rw [Nat.divisors_prime_pow hp, Nat.divisors_prime_pow hp]
      rw [Finset.sum_map, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Finset.mul_sum]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hσ_ge1 : 1 ≤ ∑ d ∈ (p ^ k).divisors, d := by
      have hmem : 1 ∈ (p ^ k).divisors := Nat.one_mem_divisors.mpr (pow_ne_zero k hp.ne_zero)
      exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hmem
    have hRB : R ≤ (∑ d ∈ (p ^ k).divisors, d) * R := le_mul_of_one_le_left (Nat.zero_le R) hσ_ge1
    refine ⟨A ∪ Bk.image (fun b => p * b), ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_union.mp hb with hbA | hbImg
      · have h1 := hA b hbA
        exact ⟨dvd_mul_of_dvd_left h1.1 _, lt_of_lt_of_le h1.2 (Nat.le_mul_of_pos_right M (pow_pos hpos _))⟩
      · rcases Finset.mem_image.mp hbImg with ⟨c, hc, rfl⟩
        have h1 := hBk c hc
        constructor
        · rw [show M * p ^ (k + 1) = p * (M * p ^ k) by ring]
          exact mul_dvd_mul_left p h1.1
        · rw [show M * p ^ (k + 1) = p * (M * p ^ k) by ring]
          exact Nat.mul_lt_mul_of_pos_left h1.2 hpos
    · intro x hx19 hxR
      rw [hσ_eq, add_mul, one_mul, mul_assoc] at hxR
      exact cover_mul_step19 hpos hR hRB hdisjA hcov hcovBk x hx19 hxR

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    (∑ d ∈ (a * b).divisors, d) = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have h1 := hm.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sum_divisors_prime_pow_bound {p e : ℕ} (hp : p.Prime) :
    (p - 1) * (∑ d ∈ (p ^ e).divisors, d) < p * p ^ e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hgeom : (∑ i ∈ Finset.range (e + 1), p ^ i) * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
      have := hp.two_le
      omega
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, add_assoc]
      have hsub : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 2) := by
        have h1 : p - 1 + 1 = p := by have := hp.two_le; omega
        calc p ^ (k + 1) * (p - 1) + p ^ (k + 1)
            = p ^ (k + 1) * (p - 1 + 1) := by rw [mul_add, mul_one]
          _ = p ^ (k + 1) * p := by rw [h1]
          _ = p ^ (k + 2) := by ring
      calc (∑ i ∈ Finset.range (k + 1), p ^ i) * (p - 1) + (p ^ (k + 1) * (p - 1) + 1)
          = ((∑ i ∈ Finset.range (k + 1), p ^ i) * (p - 1) + 1) + p ^ (k + 1) * (p - 1) := by ring
        _ = p ^ (k + 1) + p ^ (k + 1) * (p - 1) := by rw [ih]
        _ = p ^ (k + 1) * (p - 1) + p ^ (k + 1) := by ring
        _ = p ^ (k + 2) := hsub
  rw [pow_succ'] at hgeom
  rw [mul_comm]
  omega

private lemma sum_divisors_prime_pow_bound_ge {p e c : ℕ} (hp : p.Prime) (hc : 2 ≤ c) (hge : c ≤ p) :
    (c - 1) * (∑ d ∈ (p ^ e).divisors, d) < c * p ^ e := by
  have h := sum_divisors_prime_pow_bound hp (e := e)
  have h2 : (c - 1) * p ≤ c * (p - 1) := by
    have hp1 : 1 ≤ p := hp.one_le
    have hmul : (c - 1) * p + p = c * p := by
      have : c - 1 + 1 = c := by omega
      calc (c - 1) * p + p = (c - 1 + 1) * p := by ring
        _ = c * p := by rw [this]
    have hmul2 : c * (p - 1) + c = c * p := by
      have : p - 1 + 1 = p := by omega
      calc c * (p - 1) + c = c * (p - 1 + 1) := by ring
        _ = c * p := by rw [this]
    omega
  have h3 : (c - 1) * p * (∑ d ∈ (p ^ e).divisors, d) ≤ c * (p - 1) * (∑ d ∈ (p ^ e).divisors, d) :=
    Nat.mul_le_mul_right _ h2
  have h4 : c * ((p - 1) * (∑ d ∈ (p ^ e).divisors, d)) < c * (p * p ^ e) :=
    Nat.mul_lt_mul_of_pos_left h (by omega)
  have h5 : p * ((c - 1) * (∑ d ∈ (p ^ e).divisors, d)) < p * (c * p ^ e) := by
    calc p * ((c - 1) * (∑ d ∈ (p ^ e).divisors, d))
        = (c - 1) * p * (∑ d ∈ (p ^ e).divisors, d) := by ring
      _ ≤ c * (p - 1) * (∑ d ∈ (p ^ e).divisors, d) := h3
      _ = c * ((p - 1) * (∑ d ∈ (p ^ e).divisors, d)) := by ring
      _ < c * (p * p ^ e) := h4
      _ = p * (c * p ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left h5

private lemma sum_divisors_prime_pow_ge {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p + 1 ≤ ∑ d ∈ (p ^ e).divisors, d := by
  have h1 : 1 ∈ (p ^ e).divisors := Nat.one_mem_divisors.mpr (pow_ne_zero e hp.ne_zero)
  have h2 : p ∈ (p ^ e).divisors := Nat.mem_divisors.mpr ⟨dvd_pow_self p (by omega), pow_ne_zero e hp.ne_zero⟩
  have hne : (1 : ℕ) ≠ p := hp.ne_one.symm
  have hsub : ({1, p} : Finset ℕ) ⊆ (p ^ e).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  rw [Finset.sum_pair hne] at hle
  omega

private lemma seven_dvd_sigma_13_odd : ∀ k : ℕ, 7 ∣ ∑ d ∈ (13 ^ (2 * k + 1)).divisors, d := by
  intro k
  rw [Nat.divisors_prime_pow (by decide : Nat.Prime 13), Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    refine dvd_add ih ?_
    have h2 : 13 ^ (2 * k + 2) + 13 ^ (2 * k + 3) = 13 ^ (2 * k + 2) * 14 := by ring
    rw [h2]
    exact dvd_mul_of_dvd_right (by decide : 7 ∣ 14) _

private lemma coprime_prime_pow_of_ne {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p ^ e) q :=
  ((Nat.coprime_primes hp hq).mpr hne).pow_left e

private lemma pseudoperfect_of_pair {n a b : ℕ} (hn : 0 < n) (_hab : n < ∑ d ∈ n.properDivisors, d)
    (ha : a ∣ n) (ha_lt : a < n) (hb : b ∣ n) (hb_lt : b < n) (hne : a ≠ b)
    (heq : ∑ d ∈ n.divisors, d = 2 * n + (a + b)) : n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hsub : ({a, b} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨ha, ha_lt⟩
    · exact Nat.mem_properDivisors.mpr ⟨hb, hb_lt⟩
  refine ⟨hn, n.properDivisors \ {a, b}, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hsub (f := fun i => i)
  rw [Finset.sum_pair hne] at hadd
  omega




private lemma close_ge_19
    {e7 e13 e19 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (he7 : 1 ≤ e7) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp1_41 : 41 ≤ p1) (hp1_lt151 : p1 < 151)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hp1_prime : p1.Prime) (hp2_prime : p2.Prime) (hp3_prime : p3.Prime)
    (hp4_prime : p4.Prime) (hp5_prime : p5.Prime)
    (hn_lt : 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21)
    (hweird : (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird)
    (hσn : ∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d =
      40 * (∑ d ∈ (7 ^ e7).divisors, d) * (∑ d ∈ (13 ^ e13).divisors, d) *
        (∑ d ∈ (19 ^ e19).divisors, d) * (∑ d ∈ (p1 ^ e1).divisors, d) *
        (∑ d ∈ (p2 ^ e2).divisors, d) * (∑ d ∈ (p3 ^ e3).divisors, d) *
        (∑ d ∈ (p4 ^ e4).divisors, d) * (∑ d ∈ (p5 ^ e5).divisors, d))
    (hc_base : ∀ q, q.Prime → 41 ≤ q → Nat.Coprime (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19) q)
    (hδ_ge19_in : 19 ≤ (∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d) -
      2 * (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)) :
    False := by
  set n := 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
  set s7 := ∑ d ∈ (7 ^ e7).divisors, d
  set s13 := ∑ d ∈ (13 ^ e13).divisors, d
  set s19 := ∑ d ∈ (19 ^ e19).divisors, d
  set s1 := ∑ d ∈ (p1 ^ e1).divisors, d
  set s2 := ∑ d ∈ (p2 ^ e2).divisors, d
  set s3 := ∑ d ∈ (p3 ^ e3).divisors, d
  set s4 := ∑ d ∈ (p4 ^ e4).divisors, d
  set s5 := ∑ d ∈ (p5 ^ e5).divisors, d
  set δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hp7 : Nat.Prime 7 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hn_pos : 0 < n := by
    have hp1p : 0 < p1 := hp1_prime.pos
    have hp2p : 0 < p2 := hp2_prime.pos
    have hp3p : 0 < p3 := hp3_prime.pos
    have hp4p : 0 < p4 := hp4_prime.pos
    have hp5p : 0 < p5 := hp5_prime.pos
    positivity
  have hsum_split : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hab : n < ∑ d ∈ n.properDivisors, d := hweird.1
  have hδ_ge19 : 19 ≤ δ := hδ_ge19_in
  have hp2_43 : 43 ≤ p2 := by omega
  have hp3_45 : 45 ≤ p3 := by omega
  have hp4_47 : 47 ≤ p4 := by omega
  have h7_pow : 7 ≤ 7 ^ e7 := Nat.le_self_pow (by omega) 7
  have h13_pow : 13 ≤ 13 ^ e13 := Nat.le_self_pow (by omega) 13
  have h19_pow : 19 ≤ 19 ^ e19 := Nat.le_self_pow (by omega) 19
  have hp1_pow : p1 ≤ p1 ^ e1 := Nat.le_self_pow (by omega) p1
  have hp2_pow : p2 ≤ p2 ^ e2 := Nat.le_self_pow (by omega) p2
  have hp3_pow : p3 ≤ p3 ^ e3 := Nat.le_self_pow (by omega) p3
  have hp4_pow : p4 ≤ p4 ^ e4 := Nat.le_self_pow (by omega) p4
  have hp5_pow : p5 ≤ p5 ^ e5 := Nat.le_self_pow (by omega) p5
  have hn_lb : 46683 * p1 * p2 * p3 * p4 * p5 ≤ n := by
    have hM : 3 ^ 3 * 7 * 13 * 19 = 46683 := by norm_num
    rw [← hM]
    dsimp only [n]
    gcongr
  have hp2_ub : p2 < 8600 := by
    by_contra h
    push Not at h
    have : 46683 * 41 * 8600 * 8600 * 8600 * 8600 ≤ 46683 * p1 * p2 * p3 * p4 * p5 := by
      have h3 : 8600 ≤ p3 := by omega
      have h4 : 8600 ≤ p4 := by omega
      have h5 : 8600 ≤ p5 := by omega
      gcongr
    omega
  have hp3_ub : p3 < 230000 := by
    by_contra h
    push Not at h
    have : 46683 * 41 * 43 * 230000 * 230000 * 230000 ≤ 46683 * p1 * p2 * p3 * p4 * p5 := by
      have h4 : 230000 ≤ p4 := by omega
      have h5 : 230000 ≤ p5 := by omega
      gcongr
    omega
  have hp4_ub : p4 < 52000000 := by
    by_contra h
    push Not at h
    have : 46683 * 41 * 43 * 45 * 52000000 * 52000000 ≤ 46683 * p1 * p2 * p3 * p4 * p5 := by
      have h5 : 52000000 ≤ p5 := by omega
      gcongr
    omega
  obtain ⟨A0, hbase0, hA0, hcov0⟩ := cover_46683
  have hC7_sub : ({1, 3, 9, 13} : Finset ℕ) ⊆ A0 :=
    (by decide : ({1, 3, 9, 13} : Finset ℕ) ⊆ {1, 3, 7, 9, 13, 21, 27}).trans hbase0
  have hC7_ndiv : ∀ c ∈ ({1, 3, 9, 13} : Finset ℕ), ¬ (7 ∣ c) := by decide
  have hC7_res : ∀ r < 7, ∃ s ⊆ ({1, 3, 9, 13} : Finset ℕ),
      (∑ i ∈ s, i) % 7 = r ∧ (∑ i ∈ s, i) + 19 * 7 ≤ 42898 := by
    have hdec : ∀ r ∈ Finset.range 7, ∃ s ∈ ({1, 3, 9, 13} : Finset ℕ).powerset,
        (∑ i ∈ s, i) % 7 = r ∧ (∑ i ∈ s, i) + 19 * 7 ≤ 42898 := by decide
    intro r hr
    obtain ⟨s, hs, h1, h2⟩ := hdec r (Finset.mem_range.mpr hr)
    exact ⟨s, Finset.mem_powerset.mp hs, h1, h2⟩
  obtain ⟨B7, hA0_B7, hB7_div, hcovB7⟩ :=
    cover_scale_res (by norm_num) hC7_sub hC7_ndiv hC7_res hA0 hcov0 (e7 - 1)
  have hC13_sub : ({1, 3, 7, 9, 21, 27} : Finset ℕ) ⊆ B7 :=
    ((by decide : ({1, 3, 7, 9, 21, 27} : Finset ℕ) ⊆ {1, 3, 7, 9, 13, 21, 27}).trans hbase0).trans hA0_B7
  have hC13_ndiv : ∀ c ∈ ({1, 3, 7, 9, 21, 27} : Finset ℕ), ¬ (13 ∣ c) := by decide
  have hC13_res : ∀ r < 13, ∃ s ⊆ ({1, 3, 7, 9, 21, 27} : Finset ℕ),
      (∑ i ∈ s, i) % 13 = r ∧ (∑ i ∈ s, i) + 19 * 13 ≤ 7 ^ (e7 - 1) * 42898 := by
    have hdec : ∀ r ∈ Finset.range 13, ∃ s ∈ ({1, 3, 7, 9, 21, 27} : Finset ℕ).powerset,
        (∑ i ∈ s, i) % 13 = r ∧ (∑ i ∈ s, i) + 19 * 13 ≤ 42898 := by decide
    have hpow_ge : 1 ≤ 7 ^ (e7 - 1) := Nat.one_le_pow _ _ (by norm_num)
    intro r hr
    obtain ⟨s, hs, h1, h2⟩ := hdec r (Finset.mem_range.mpr hr)
    refine ⟨s, Finset.mem_powerset.mp hs, h1, le_trans h2 ?_⟩
    exact Nat.le_mul_of_pos_left 42898 hpow_ge
  obtain ⟨B13, hB7_B13, hB13_div, hcovB13⟩ :=
    cover_scale_res (by norm_num) hC13_sub hC13_ndiv hC13_res hB7_div hcovB7 (e13 - 1)
  have hC19_sub : ({1, 3, 7, 9, 13, 27} : Finset ℕ) ⊆ B13 :=
    (((by decide : ({1, 3, 7, 9, 13, 27} : Finset ℕ) ⊆ {1, 3, 7, 9, 13, 21, 27}).trans hbase0).trans hA0_B7).trans hB7_B13
  have hC19_ndiv : ∀ c ∈ ({1, 3, 7, 9, 13, 27} : Finset ℕ), ¬ (19 ∣ c) := by decide
  have hC19_res : ∀ r < 19, ∃ s ⊆ ({1, 3, 7, 9, 13, 27} : Finset ℕ),
      (∑ i ∈ s, i) % 19 = r ∧ (∑ i ∈ s, i) + 19 * 19 ≤ 13 ^ (e13 - 1) * (7 ^ (e7 - 1) * 42898) := by
    have hdec : ∀ r ∈ Finset.range 19, ∃ s ∈ ({1, 3, 7, 9, 13, 27} : Finset ℕ).powerset,
        (∑ i ∈ s, i) % 19 = r ∧ (∑ i ∈ s, i) + 19 * 19 ≤ 42898 := by decide
    have hpow_ge : 1 ≤ 13 ^ (e13 - 1) * 7 ^ (e7 - 1) :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.one_le_pow _ _ (by norm_num))
    intro r hr
    obtain ⟨s, hs, h1, h2⟩ := hdec r (Finset.mem_range.mpr hr)
    refine ⟨s, Finset.mem_powerset.mp hs, h1, le_trans h2 ?_⟩
    have hmul : 13 ^ (e13 - 1) * (7 ^ (e7 - 1) * 42898) = (13 ^ (e13 - 1) * 7 ^ (e7 - 1)) * 42898 := by ring
    rw [hmul]
    exact Nat.le_mul_of_pos_left 42898 hpow_ge
  obtain ⟨B19, _, hB19_div, hcovB19⟩ :=
    cover_scale_res (by norm_num) hC19_sub hC19_ndiv hC19_res hB13_div hcovB13 (e19 - 1)
  have hM_eq : 46683 * 7 ^ (e7 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) = 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 := by
    have h7e : 7 * 7 ^ (e7 - 1) = 7 ^ e7 := by rw [← pow_succ', Nat.sub_add_cancel he7]
    have h13e : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by rw [← pow_succ', Nat.sub_add_cancel he13]
    have h19e : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by rw [← pow_succ', Nat.sub_add_cancel he19]
    calc 46683 * 7 ^ (e7 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1)
        = 3 ^ 3 * (7 * 7 ^ (e7 - 1)) * (13 * 13 ^ (e13 - 1)) * (19 * 19 ^ (e19 - 1)) := by ring
      _ = 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 := by rw [h7e, h13e, h19e]
  rw [hM_eq] at hB19_div
  set R0 := 19 ^ (e19 - 1) * (13 ^ (e13 - 1) * (7 ^ (e7 - 1) * 42898))
  have hR0_ge : 42898 ≤ R0 := by
    have h1 : 1 ≤ 19 ^ (e19 - 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 13 ^ (e13 - 1) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 1 ≤ 7 ^ (e7 - 1) := Nat.one_le_pow _ _ (by norm_num)
    calc 42898 = 1 * (1 * (1 * 42898)) := by ring
      _ ≤ 19 ^ (e19 - 1) * (13 ^ (e13 - 1) * (7 ^ (e7 - 1) * 42898)) := by gcongr
  have hs1_ge : 42 ≤ s1 := le_trans (by omega) (sum_divisors_prime_pow_ge hp1_prime he1)
  have hs2_ge : 44 ≤ s2 := le_trans (by omega) (sum_divisors_prime_pow_ge hp2_prime he2)
  have hs3_ge : 46 ≤ s3 := le_trans (by omega) (sum_divisors_prime_pow_ge hp3_prime he3)
  have hs4_ge : 48 ≤ s4 := le_trans (by omega) (sum_divisors_prime_pow_ge hp4_prime he4)
  have hnd1 : ¬ (p1 ∣ 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19) :=
    hp1_prime.coprime_iff_not_dvd.mp (hc_base p1 hp1_prime hp1_41).symm
  have hR1_bd : 19 * (p1 + 1) ≤ R0 := by omega
  obtain ⟨A1, hA1, hcov1⟩ := cover_prime_pow19 hp1_prime hnd1 hB19_div hR1_bd hcovB19 e1
  have hnd2 : ¬ (p2 ∣ 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1) :=
    hp2_prime.coprime_iff_not_dvd.mp ((hc_base p2 hp2_prime (by omega)).mul_left
      (coprime_prime_pow_of_ne hp1_prime hp2_prime (by omega))).symm
  have hR2_bd : 19 * (p2 + 1) ≤ s1 * R0 := calc
    19 * (p2 + 1) ≤ 19 * 8600 := by omega
    _ ≤ 42 * 42898 := by norm_num
    _ ≤ s1 * R0 := by gcongr
  obtain ⟨A2, hA2, hcov2⟩ := cover_prime_pow19 hp2_prime hnd2 hA1 hR2_bd hcov1 e2
  have hnd3 : ¬ (p3 ∣ 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2) :=
    hp3_prime.coprime_iff_not_dvd.mp (((hc_base p3 hp3_prime (by omega)).mul_left
      (coprime_prime_pow_of_ne hp1_prime hp3_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp2_prime hp3_prime (by omega))).symm
  have hR3_bd : 19 * (p3 + 1) ≤ s2 * (s1 * R0) := calc
    19 * (p3 + 1) ≤ 19 * 230000 := by omega
    _ ≤ 44 * (42 * 42898) := by norm_num
    _ ≤ s2 * (s1 * R0) := by gcongr
  obtain ⟨A3, hA3, hcov3⟩ := cover_prime_pow19 hp3_prime hnd3 hA2 hR3_bd hcov2 e3
  have hnd4 : ¬ (p4 ∣ 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) :=
    hp4_prime.coprime_iff_not_dvd.mp ((((hc_base p4 hp4_prime (by omega)).mul_left
      (coprime_prime_pow_of_ne hp1_prime hp4_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp2_prime hp4_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp3_prime hp4_prime (by omega))).symm
  have hR4_bd : 19 * (p4 + 1) ≤ s3 * (s2 * (s1 * R0)) := calc
    19 * (p4 + 1) ≤ 19 * 52000000 := by omega
    _ ≤ 46 * (44 * (42 * 42898)) := by norm_num
    _ ≤ s3 * (s2 * (s1 * R0)) := by gcongr
  obtain ⟨A4, hA4, hcov4⟩ := cover_prime_pow19 hp4_prime hnd4 hA3 hR4_bd hcov3 e4
  have hnd5 : ¬ (p5 ∣ 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :=
    hp5_prime.coprime_iff_not_dvd.mp (((((hc_base p5 hp5_prime (by omega)).mul_left
      (coprime_prime_pow_of_ne hp1_prime hp5_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp2_prime hp5_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp3_prime hp5_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp4_prime hp5_prime (by omega))).symm
  have hR5_bd : 19 * (p5 + 1) ≤ s4 * (s3 * (s2 * (s1 * R0))) := by
    have hR4_ge : 48 * (46 * (44 * (42 * 42898))) ≤ s4 * (s3 * (s2 * (s1 * R0))) := by gcongr
    have hp5_ub : p5 < 9210811028 := by
      by_contra h
      push Not at h
      have : 46683 * 41 * 43 * 45 * 47 * 9210811028 ≤ 46683 * p1 * p2 * p3 * p4 * p5 := by gcongr
      omega
    omega
  obtain ⟨A5, hA5, hcov5⟩ := cover_prime_pow19 hp5_prime hnd5 hA4 hR5_bd hcov4 e5
  have hb7 : 6 * s7 < 7 * 7 ^ e7 := sum_divisors_prime_pow_bound hp7
  have hb13 : 12 * s13 < 13 * 13 ^ e13 := sum_divisors_prime_pow_bound hp13
  have hb19 : 18 * s19 < 19 * 19 ^ e19 := sum_divisors_prime_pow_bound hp19
  have hb1 : 40 * s1 < 41 * p1 ^ e1 := sum_divisors_prime_pow_bound_ge (c := 41) hp1_prime (by norm_num) hp1_41
  have hb2 : 42 * s2 < 43 * p2 ^ e2 := sum_divisors_prime_pow_bound_ge (c := 43) hp2_prime (by norm_num) (by omega)
  have hb3 : 44 * s3 < 45 * p3 ^ e3 := sum_divisors_prime_pow_bound_ge (c := 45) hp3_prime (by norm_num) (by omega)
  have hb4 : 46 * s4 < 47 * p4 ^ e4 := sum_divisors_prime_pow_bound_ge (c := 47) hp4_prime (by norm_num) (by omega)
  have hb5 : 48 * s5 < 49 * p5 ^ e5 := sum_divisors_prime_pow_bound_ge (c := 49) hp5_prime (by norm_num) (by omega)
  set Rfin := s5 * (s4 * (s3 * (s2 * (s1 * R0))))
  have hRfin_lb : 1296 * 42898 * (∑ d ∈ n.divisors, d) ≤ 40 * 1729 * 1729 * Rfin := by
    have h7e : 7 * 7 ^ (e7 - 1) = 7 ^ e7 := by rw [← pow_succ', Nat.sub_add_cancel he7]
    have h13e : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by rw [← pow_succ', Nat.sub_add_cancel he13]
    have h19e : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by rw [← pow_succ', Nat.sub_add_cancel he19]
    have hmul : (6 * s7) * (12 * s13) * (18 * s19) ≤ (7 * 7 ^ e7) * (13 * 13 ^ e13) * (19 * 19 ^ e19) := by gcongr
    have hLHS : 1296 * 42898 * (∑ d ∈ n.divisors, d) =
        (40 * 42898 * (s1 * s2 * s3 * s4 * s5)) * ((6 * s7) * (12 * s13) * (18 * s19)) := by
      rw [hσn]; ring
    have hRHS : 40 * 1729 * 1729 * Rfin =
        (40 * 42898 * (s1 * s2 * s3 * s4 * s5)) * ((7 * 7 ^ e7) * (13 * 13 ^ e13) * (19 * 19 ^ e19)) := by
      dsimp only [Rfin, R0]
      rw [← h7e, ← h13e, ← h19e]; ring
    rw [hLHS, hRHS]
    exact Nat.mul_le_mul_left _ hmul
  have hσ_ub : 27 * 6 * 12 * 18 * 40 * 42 * 44 * 46 * 48 * (∑ d ∈ n.divisors, d) ≤
      40 * 7 * 13 * 19 * 41 * 43 * 45 * 47 * 49 * n := by
    have hmul : (6 * s7) * (12 * s13) * (18 * s19) * (40 * s1) * (42 * s2) * (44 * s3) * (46 * s4) * (48 * s5) ≤
        (7 * 7 ^ e7) * (13 * 13 ^ e13) * (19 * 19 ^ e19) * (41 * p1 ^ e1) * (43 * p2 ^ e2) *
        (45 * p3 ^ e3) * (47 * p4 ^ e4) * (49 * p5 ^ e5) := by
      gcongr
    have hLHS : 27 * 6 * 12 * 18 * 40 * 42 * 44 * 46 * 48 * (∑ d ∈ n.divisors, d) =
        27 * 40 * ((6 * s7) * (12 * s13) * (18 * s19) * (40 * s1) * (42 * s2) * (44 * s3) * (46 * s4) * (48 * s5)) := by
      rw [hσn]; ring
    have hRHS : 40 * 7 * 13 * 19 * 41 * 43 * 45 * 47 * 49 * n =
        27 * 40 * ((7 * 7 ^ e7) * (13 * 13 ^ e13) * (19 * 19 ^ e19) * (41 * p1 ^ e1) * (43 * p2 ^ e2) *
        (45 * p3 ^ e3) * (47 * p4 ^ e4) * (49 * p5 ^ e5)) := by
      dsimp only [n]; ring
    rw [hLHS, hRHS]
    exact Nat.mul_le_mul_left _ hmul
  have hδ_ub : δ ≤ Rfin := by
    have hlin : 63981832 * (∑ d ∈ n.divisors, d) ≤ 239155280 * n := by
      have h1 : (27 * 6 * 12 * 18 * 40 * 42 * 44 * 46 * 48) *
            (63981832 * (∑ d ∈ n.divisors, d)) ≤
          (27 * 6 * 12 * 18 * 40 * 42 * 44 * 46 * 48) * (239155280 * n) := by
        calc (27 * 6 * 12 * 18 * 40 * 42 * 44 * 46 * 48) *
              (63981832 * (∑ d ∈ n.divisors, d))
            = 63981832 *
                (27 * 6 * 12 * 18 * 40 * 42 * 44 * 46 * 48 * (∑ d ∈ n.divisors, d)) := by ring
          _ ≤ 63981832 *
                (40 * 7 * 13 * 19 * 41 * 43 * 45 * 47 * 49 * n) := Nat.mul_le_mul_left _ hσ_ub
          _ = (63981832 * (40 * 7 * 13 * 19 * 41 * 43 * 45 * 47 * 49)) * n := by ring
          _ ≤ ((27 * 6 * 12 * 18 * 40 * 42 * 44 * 46 * 48) * 239155280) * n :=
              Nat.mul_le_mul_right n (by norm_num)
          _ = (27 * 6 * 12 * 18 * 40 * 42 * 44 * 46 * 48) * (239155280 * n) := by ring
      exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
    have hlin2 : 40 * 1729 * 1729 * δ ≤ 1296 * 42898 * (∑ d ∈ n.divisors, d) := by
      have hsub : ∀ a b : ℕ, 63981832 * a ≤ 239155280 * b →
          40 * 1729 * 1729 * (a - 2 * b) ≤ 1296 * 42898 * a := by
        intro a b hab'; omega
      exact hsub _ _ hlin
    exact Nat.le_of_mul_le_mul_left (le_trans hlin2 hRfin_lb) (by norm_num)
  obtain ⟨t, htA5, ht_sum⟩ := hcov5 δ hδ_ge19 hδ_ub
  have ht_prop : t ⊆ n.properDivisors := by
    intro d hd
    have h1 := hA5 d (htA5 hd)
    exact Nat.mem_properDivisors.mpr h1
  apply hweird.2
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff ht_prop (f := fun i => i)
  rw [ht_sum] at hadd
  omega

private lemma close_lt_19_common
    {e7 e13 e19 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (he7 : 1 ≤ e7) (he13 : 1 ≤ e13) (_he19 : 1 ≤ e19)
    (_he1 : 1 ≤ e1) (_he2 : 1 ≤ e2) (_he3 : 1 ≤ e3) (_he4 : 1 ≤ e4) (_he5 : 1 ≤ e5)
    (hp1_prime : p1.Prime) (hp2_prime : p2.Prime) (hp3_prime : p3.Prime)
    (hp4_prime : p4.Prime) (hp5_prime : p5.Prime)
    (hweird : (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird)
    (hσn : ∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d =
      40 * (∑ d ∈ (7 ^ e7).divisors, d) * (∑ d ∈ (13 ^ e13).divisors, d) *
        (∑ d ∈ (19 ^ e19).divisors, d) * (∑ d ∈ (p1 ^ e1).divisors, d) *
        (∑ d ∈ (p2 ^ e2).divisors, d) * (∑ d ∈ (p3 ^ e3).divisors, d) *
        (∑ d ∈ (p4 ^ e4).divisors, d) * (∑ d ∈ (p5 ^ e5).divisors, d))
    (hδ_mod4 : ((∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d) -
      2 * (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)) % 4 = 2)
    (hδ19 : (∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d) -
      2 * (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) < 19) :
    ∃ k13 : ℕ, 1 ≤ k13 ∧ e13 = 2 * k13 ∧
      ((2 ≤ k13 ∧ ∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d =
          2 * (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + 2) ∨
        ∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d =
          2 * (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + 6 ∨
        ∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d =
          2 * (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + 18) := by
  set n := 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
  set s13 := ∑ d ∈ (13 ^ e13).divisors, d
  set δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hn_pos : 0 < n := by
    have hp1p : 0 < p1 := hp1_prime.pos
    have hp2p : 0 < p2 := hp2_prime.pos
    have hp3p : 0 < p3 := hp3_prime.pos
    have hp4p : 0 < p4 := hp4_prime.pos
    have hp5p : 0 < p5 := hp5_prime.pos
    positivity
  have hsum_split : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hab : n < ∑ d ∈ n.properDivisors, d := hweird.1
  have hδ_pos : 0 < δ := by omega
  have hδ_cases : δ = 2 ∨ δ = 6 ∨ δ = 10 ∨ δ = 14 ∨ δ = 18 := by omega
  have h1_dvd : 1 ∣ n := one_dvd n
  have h27_le_n : 27 ≤ n := by
    have hpos_rest : 0 < 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
        (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _))
        (pow_pos hp1_prime.pos _)) (pow_pos hp2_prime.pos _)) (pow_pos hp3_prime.pos _))
        (pow_pos hp4_prime.pos _)) (pow_pos hp5_prime.pos _)
    have h1 : 3 ^ 3 * 1 ≤ 3 ^ 3 * (7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) :=
      Nat.mul_le_mul_left _ hpos_rest
    have h2 : 3 ^ 3 * (7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) = n := by
      dsimp only [n]; ring
    omega
  have h1_lt : 1 < n := by omega
  have h_odd_excl : e13 % 2 = 1 → δ = 2 ∨ δ = 6 ∨ δ = 18 → False := by
    intro he13_odd hδs
    have h7σ : 7 ∣ s13 := by
      have hk : e13 = 2 * (e13 / 2) + 1 := by omega
      dsimp only [s13]; rw [hk]; exact seven_dvd_sigma_13_odd (e13 / 2)
    have h7n : 7 ∣ n := by
      dsimp only [n]
      have : 7 ∣ 7 ^ e7 := dvd_pow_self 7 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this _) _) _) _) _) _) _) _
    have h7σn : 7 ∣ ∑ d ∈ n.divisors, d := by
      rw [hσn]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h7σ _) _) _) _) _) _) _
    omega
  rcases hδ_cases with h2 | h6 | h10 | h14 | h18
  · by_cases he13_odd : e13 % 2 = 1
    · exact absurd (Or.inl h2) (h_odd_excl he13_odd)
    · have he13_eq : e13 = 2 * (e13 / 2) := by omega
      by_cases he13_2 : e13 = 2
      · exfalso
        have h3σ : 3 ∣ s13 := by dsimp only [s13]; rw [he13_2]; decide
        have h3n : 3 ∣ n := by
          dsimp only [n]
          have : 3 ∣ 3 ^ 3 := by decide
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _) _) _) _) _) _) _
        have h3σn : 3 ∣ ∑ d ∈ n.divisors, d := by
          rw [hσn]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3σ _) _) _) _) _) _) _
        omega
      · exact ⟨e13 / 2, by omega, he13_eq, Or.inl ⟨by omega, by omega⟩⟩
  · by_cases he13_odd : e13 % 2 = 1
    · exact absurd (Or.inr (Or.inl h6)) (h_odd_excl he13_odd)
    · exact ⟨e13 / 2, by omega, by omega, Or.inr (Or.inl (by omega))⟩
  · exfalso
    have h9_dvd : 9 ∣ n := by
      dsimp only [n]
      have : 9 ∣ 3 ^ 3 := by decide
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _) _) _) _) _) _) _
    have h9_lt : 9 < n := by omega
    exact hweird.2 (pseudoperfect_of_pair hn_pos hab h1_dvd h1_lt h9_dvd h9_lt (by omega) (by omega))
  · exfalso
    have h13_dvd : 13 ∣ n := by
      dsimp only [n]
      have : 13 ∣ 13 ^ e13 := dvd_pow_self 13 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this _) _) _) _) _) _) _
    have h13_lt : 13 < n := by omega
    exact hweird.2 (pseudoperfect_of_pair hn_pos hab h1_dvd h1_lt h13_dvd h13_lt (by omega) (by omega))
  · by_cases he13_odd : e13 % 2 = 1
    · exact absurd (Or.inr (Or.inr h18)) (h_odd_excl he13_odd)
    · exact ⟨e13 / 2, by omega, by omega, Or.inr (Or.inr (by omega))⟩

private lemma p1_lt_151_of_e7_1
    {e13 e19 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (hp1_prime : p1.Prime) (hp2_prime : p2.Prime) (hp3_prime : p3.Prime)
    (hp4_prime : p4.Prime) (hp5_prime : p5.Prime)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hweird : (3 ^ 3 * 7 ^ 1 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird)
    (hσn : ∑ d ∈ (3 ^ 3 * 7 ^ 1 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d =
      40 * (∑ d ∈ (7 ^ 1 : ℕ).divisors, d) * (∑ d ∈ (13 ^ e13).divisors, d) *
        (∑ d ∈ (19 ^ e19).divisors, d) * (∑ d ∈ (p1 ^ e1).divisors, d) *
        (∑ d ∈ (p2 ^ e2).divisors, d) * (∑ d ∈ (p3 ^ e3).divisors, d) *
        (∑ d ∈ (p4 ^ e4).divisors, d) * (∑ d ∈ (p5 ^ e5).divisors, d)) :
    p1 < 151 := by
  by_contra h151
  push Not at h151
  set n := 3 ^ 3 * 7 ^ 1 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
  set s13 := ∑ d ∈ (13 ^ e13).divisors, d
  set s19 := ∑ d ∈ (19 ^ e19).divisors, d
  set s1 := ∑ d ∈ (p1 ^ e1).divisors, d
  set s2 := ∑ d ∈ (p2 ^ e2).divisors, d
  set s3 := ∑ d ∈ (p3 ^ e3).divisors, d
  set s4 := ∑ d ∈ (p4 ^ e4).divisors, d
  set s5 := ∑ d ∈ (p5 ^ e5).divisors, d
  have hs7 : ∑ d ∈ (7 ^ 1 : ℕ).divisors, d = 8 := by decide
  have hp13 : Nat.Prime 13 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hb13 : 12 * s13 < 13 * 13 ^ e13 := sum_divisors_prime_pow_bound hp13
  have hb19 : 18 * s19 < 19 * 19 ^ e19 := sum_divisors_prime_pow_bound hp19
  have hb1 : 150 * s1 < 151 * p1 ^ e1 := sum_divisors_prime_pow_bound_ge (c := 151) hp1_prime (by norm_num) h151
  have hb2 : 152 * s2 < 153 * p2 ^ e2 := sum_divisors_prime_pow_bound_ge (c := 153) hp2_prime (by norm_num) (by omega)
  have hb3 : 154 * s3 < 155 * p3 ^ e3 := sum_divisors_prime_pow_bound_ge (c := 155) hp3_prime (by norm_num) (by omega)
  have hb4 : 156 * s4 < 157 * p4 ^ e4 := sum_divisors_prime_pow_bound_ge (c := 157) hp4_prime (by norm_num) (by omega)
  have hb5 : 158 * s5 < 159 * p5 ^ e5 := sum_divisors_prime_pow_bound_ge (c := 159) hp5_prime (by norm_num) (by omega)
  have hmul : (12 * s13) * (18 * s19) * (150 * s1) * (152 * s2) * (154 * s3) * (156 * s4) * (158 * s5) ≤
      (13 * 13 ^ e13) * (19 * 19 ^ e19) * (151 * p1 ^ e1) * (153 * p2 ^ e2) * (155 * p3 ^ e3) *
      (157 * p4 ^ e4) * (159 * p5 ^ e5) := by
    gcongr
  have hLHS : 27 * 7 * 12 * 18 * 150 * 152 * 154 * 156 * 158 * (∑ d ∈ n.divisors, d) =
      27 * 7 * 40 * 8 * ((12 * s13) * (18 * s19) * (150 * s1) * (152 * s2) * (154 * s3) * (156 * s4) * (158 * s5)) := by
    rw [hσn, hs7]; ring
  have hRHS : 40 * 8 * 13 * 19 * 151 * 153 * 155 * 157 * 159 * n =
      27 * 7 * 40 * 8 * ((13 * 13 ^ e13) * (19 * 19 ^ e19) * (151 * p1 ^ e1) * (153 * p2 ^ e2) * (155 * p3 ^ e3) *
      (157 * p4 ^ e4) * (159 * p5 ^ e5)) := by
    dsimp only [n]; ring
  have hσ_le : 27 * 7 * 12 * 18 * 150 * 152 * 154 * 156 * 158 * (∑ d ∈ n.divisors, d) ≤
      40 * 8 * 13 * 19 * 151 * 153 * 155 * 157 * 159 * n := by
    rw [hLHS, hRHS]
    exact Nat.mul_le_mul_left _ hmul
  have h2n_lt : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hab : n < ∑ d ∈ n.properDivisors, d := hweird.1
    rw [hsplit, two_mul]
    exact Nat.add_lt_add_right hab n
  have hcoef : 40 * 8 * 13 * 19 * 151 * 153 * 155 * 157 * 159 ≤
      2 * (27 * 7 * 12 * 18 * 150 * 152 * 154 * 156 * 158) := by norm_num
  have hposC : 0 < 27 * 7 * 12 * 18 * 150 * 152 * 154 * 156 * 158 := by norm_num
  have h1 : 2 * (27 * 7 * 12 * 18 * 150 * 152 * 154 * 156 * 158) * n <
      27 * 7 * 12 * 18 * 150 * 152 * 154 * 156 * 158 * (∑ d ∈ n.divisors, d) := by
    have hmul' := Nat.mul_lt_mul_of_pos_left h2n_lt hposC
    have heq : 2 * (27 * 7 * 12 * 18 * 150 * 152 * 154 * 156 * 158) * n =
        27 * 7 * 12 * 18 * 150 * 152 * 154 * 156 * 158 * (2 * n) := by ring
    rw [heq]
    exact hmul'
  have h2 : 40 * 8 * 13 * 19 * 151 * 153 * 155 * 157 * 159 * n ≤
      2 * (27 * 7 * 12 * 18 * 150 * 152 * 154 * 156 * 158) * n := Nat.mul_le_mul_right n hcoef
  exact lt_irrefl _ (lt_of_lt_of_le h1 (le_trans hσ_le h2))

private lemma close_common_core
    {e7 e13 e19 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (he7 : 1 ≤ e7) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp1_41 : 41 ≤ p1) (hp1_lt151 : p1 < 151)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hp1_prime : p1.Prime) (hp2_prime : p2.Prime) (hp3_prime : p3.Prime)
    (hp4_prime : p4.Prime) (hp5_prime : p5.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3) (hp4_odd : Odd p4) (hp5_odd : Odd p5)
    (hn_lt : 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21)
    (hweird : (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird) :
    ∃ k13 : ℕ, 1 ≤ k13 ∧ e13 = 2 * k13 ∧
      ((2 ≤ k13 ∧ ∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d =
          2 * (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + 2) ∨
        ∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d =
          2 * (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + 6 ∨
        ∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d =
          2 * (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + 18) := by
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  set n := 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
  have hc0 : Nat.Coprime (3 ^ 3) (7 ^ e7) := ((by decide : Nat.Coprime 3 7).pow_left 3).pow_right e7
  have hc1 : Nat.Coprime (3 ^ 3 * 7 ^ e7) (13 ^ e13) :=
    (((by decide : Nat.Coprime 3 13).pow_left 3).mul_left ((by decide : Nat.Coprime 7 13).pow_left e7)).pow_right e13
  have hc2 : Nat.Coprime (3 ^ 3 * 7 ^ e7 * 13 ^ e13) (19 ^ e19) :=
    ((((by decide : Nat.Coprime 3 19).pow_left 3).mul_left ((by decide : Nat.Coprime 7 19).pow_left e7)).mul_left
      ((by decide : Nat.Coprime 13 19).pow_left e13)).pow_right e19
  have hc_base : ∀ q : ℕ, q.Prime → 41 ≤ q → Nat.Coprime (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19) q := by
    intro q hq hq41
    have h1 := coprime_prime_pow_of_ne hp3 hq (e := 3) (by omega)
    have h2 := coprime_prime_pow_of_ne hp7 hq (e := e7) (by omega)
    have h3 := coprime_prime_pow_of_ne hp13 hq (e := e13) (by omega)
    have h4 := coprime_prime_pow_of_ne hp19 hq (e := e19) (by omega)
    exact ((h1.mul_left h2).mul_left h3).mul_left h4
  have hcp1 : Nat.Coprime (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19) (p1 ^ e1) :=
    (hc_base p1 hp1_prime hp1_41).pow_right e1
  have hcp2 : Nat.Coprime (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1) (p2 ^ e2) :=
    ((hc_base p2 hp2_prime (by omega)).mul_left (coprime_prime_pow_of_ne hp1_prime hp2_prime (by omega))).pow_right e2
  have hcp3 : Nat.Coprime (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2) (p3 ^ e3) :=
    (((hc_base p3 hp3_prime (by omega)).mul_left (coprime_prime_pow_of_ne hp1_prime hp3_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp2_prime hp3_prime (by omega))).pow_right e3
  have hcp4 : Nat.Coprime (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) (p4 ^ e4) :=
    ((((hc_base p4 hp4_prime (by omega)).mul_left (coprime_prime_pow_of_ne hp1_prime hp4_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp2_prime hp4_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp3_prime hp4_prime (by omega))).pow_right e4
  have hcp5 : Nat.Coprime (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) (p5 ^ e5) :=
    (((((hc_base p5 hp5_prime (by omega)).mul_left (coprime_prime_pow_of_ne hp1_prime hp5_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp2_prime hp5_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp3_prime hp5_prime (by omega))).mul_left
      (coprime_prime_pow_of_ne hp4_prime hp5_prime (by omega))).pow_right e5
  have hσ33 : ∑ d ∈ (3 ^ 3 : ℕ).divisors, d = 40 := by decide
  have hσn : ∑ d ∈ n.divisors, d =
      40 * (∑ d ∈ (7 ^ e7).divisors, d) * (∑ d ∈ (13 ^ e13).divisors, d) *
        (∑ d ∈ (19 ^ e19).divisors, d) * (∑ d ∈ (p1 ^ e1).divisors, d) *
        (∑ d ∈ (p2 ^ e2).divisors, d) * (∑ d ∈ (p3 ^ e3).divisors, d) *
        (∑ d ∈ (p4 ^ e4).divisors, d) * (∑ d ∈ (p5 ^ e5).divisors, d) := by
    show ∑ d ∈ (3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d = _
    rw [sum_divisors_mul_coprime hcp5, sum_divisors_mul_coprime hcp4,
      sum_divisors_mul_coprime hcp3, sum_divisors_mul_coprime hcp2,
      sum_divisors_mul_coprime hcp1, sum_divisors_mul_coprime hc2,
      sum_divisors_mul_coprime hc1, sum_divisors_mul_coprime hc0, hσ33]
  have hsum_split : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hab : n < ∑ d ∈ n.properDivisors, d := hweird.1
  set δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hn_odd : Odd n := by
    dsimp only [n]
    exact ((((((((Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 7))).mul
      (Odd.pow (by decide : Odd 13))).mul (Odd.pow (by decide : Odd 19))).mul
      (Odd.pow hp1_odd)).mul (Odd.pow hp2_odd)).mul
      (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd)).mul (Odd.pow hp5_odd)
  have h4_dvd_σ : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hσn]
    have : 4 ∣ 40 := by decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _) _) _) _) _) _) _
  have hδ_mod4 : δ % 4 = 2 := by
    rcases hn_odd with ⟨k, hk⟩
    rcases h4_dvd_σ with ⟨m, hm⟩
    omega
  by_cases hδ19 : δ < 19
  · exact close_lt_19_common he7 he13 he19 he1 he2 he3 he4 he5
      hp1_prime hp2_prime hp3_prime hp4_prime hp5_prime
      hweird hσn hδ_mod4 hδ19
  · exfalso
    exact close_ge_19 he7 he13 he19 he1 he2 he3 he4 he5
      hp1_41 hp1_lt151 hp12 hp23 hp34 hp45
      hp1_prime hp2_prime hp3_prime hp4_prime hp5_prime
      hn_lt hweird hσn hc_base (show 19 ≤ δ by omega)

end

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro hH1 hH2
  constructor
  · -- Branch 1: slots = [(3,3,true),(7,1,false),(13,1,false),(19,1,false),(41,1,false)], next = 43, remaining = 4
    intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n_orig hn_lt hweird _
    rcases xs with _ | ⟨x0, xs⟩; · cases hxs
    rcases xs with _ | ⟨x1, xs⟩; · cases hxs; rename_i _ h; cases h
    rcases xs with _ | ⟨x2, xs⟩; · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h
    rcases xs with _ | ⟨x3, xs⟩; · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h
    rcases xs with _ | ⟨x4, xs⟩; · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h
    rcases xs with _ | ⟨_, _⟩
    swap
    · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h
    rcases List.forall₂_cons.mp hxs with ⟨hx0, hxs1⟩
    rcases List.forall₂_cons.mp hxs1 with ⟨hx1, hxs2⟩
    rcases List.forall₂_cons.mp hxs2 with ⟨hx2, hxs3⟩
    rcases List.forall₂_cons.mp hxs3 with ⟨hx3, hxs4⟩
    rcases List.forall₂_cons.mp hxs4 with ⟨hx4, _⟩
    rcases x0 with ⟨p_3, e_3⟩
    rcases x1 with ⟨p_7, e7⟩
    rcases x2 with ⟨p_13, e13⟩
    rcases x3 with ⟨p_19, e19⟩
    rcases x4 with ⟨p_41, e1⟩
    have hp_3 : p_3 = 3 := hx0.2.1.symm
    have he_3 : e_3 = 3 := (hx0.2.2.2 rfl).symm
    have hp_7 : p_7 = 7 := hx1.2.1.symm
    have he7 : 1 ≤ e7 := hx1.2.2.1
    have hp_13 : p_13 = 13 := hx2.2.1.symm
    have he13 : 1 ≤ e13 := hx2.2.2.1
    have hp_19 : p_19 = 19 := hx3.2.1.symm
    have he19 : 1 ≤ e19 := hx3.2.2.1
    have hp_41 : p_41 = 41 := hx4.2.1.symm
    have he1 : 1 ≤ e1 := hx4.2.2.1
    subst hp_3 he_3 hp_7 hp_13 hp_19 hp_41
    rcases ys with _ | ⟨y2, ys⟩; · simp at hys_len
    rcases ys with _ | ⟨y3, ys⟩; · simp at hys_len
    rcases ys with _ | ⟨y4, ys⟩; · simp at hys_len
    rcases ys with _ | ⟨y5, ys⟩; · simp at hys_len
    rcases ys with _ | ⟨_, _⟩; swap; · simp at hys_len
    rcases y2 with ⟨p2, e2⟩
    rcases y3 with ⟨p3, e3⟩
    rcases y4 with ⟨p4, e4⟩
    rcases y5 with ⟨p5, e5⟩
    simp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp2_ge, _, hp2_prime, hp2_odd, he2_pos,
      hp3_ge, _, hp3_prime, hp3_odd, he3_pos,
      hp4_ge, _, hp4_prime, hp4_odd, he4_pos,
      hp5_ge, _, hp5_prime, hp5_odd, he5_pos, _⟩
    set n := 3 ^ 3 * 7 ^ e7 * 13 ^ e13 * 19 ^ e19 * 41 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
    have hn_eq : n_orig = n := by
      dsimp only [n_orig, n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      ring
    rw [hn_eq] at hn_lt hweird
    obtain ⟨k13, hk13, he13_eq, hres⟩ := close_common_core
      he7 he13 he19 he1 he2_pos he3_pos he4_pos he5_pos
      (by norm_num) (by norm_num) hp2_ge hp3_ge hp4_ge hp5_ge
      (by norm_num) hp2_prime hp3_prime hp4_prime hp5_prime
      (by decide) hp2_odd hp3_odd hp4_odd hp5_odd
      hn_lt hweird
    subst he13_eq
    exact hH1 e7 k13 e19 e1 p2 e2 p3 e3 p4 e4 p5 e5
      he7 hk13 he19 he1 he2_pos he3_pos he4_pos he5_pos
      hp2_ge (by omega) (by omega) (by omega)
      hp2_prime hp3_prime hp4_prime hp5_prime hn_lt hres
  · -- Branch 2: slots = [(3,3,true),(7,1,true),(13,1,false),(19,1,false)], next = 53, remaining = 5
    intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n_orig hn_lt hweird _
    rcases xs with _ | ⟨x0, xs⟩; · cases hxs
    rcases xs with _ | ⟨x1, xs⟩; · cases hxs; rename_i _ h; cases h
    rcases xs with _ | ⟨x2, xs⟩; · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h
    rcases xs with _ | ⟨x3, xs⟩; · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h
    rcases xs with _ | ⟨_, _⟩
    swap
    · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h
    rcases List.forall₂_cons.mp hxs with ⟨hx0, hxs1⟩
    rcases List.forall₂_cons.mp hxs1 with ⟨hx1, hxs2⟩
    rcases List.forall₂_cons.mp hxs2 with ⟨hx2, hxs3⟩
    rcases List.forall₂_cons.mp hxs3 with ⟨hx3, _⟩
    rcases x0 with ⟨p_3, e_3⟩
    rcases x1 with ⟨p_7, e_7⟩
    rcases x2 with ⟨p_13, e13⟩
    rcases x3 with ⟨p_19, e19⟩
    have hp_3 : p_3 = 3 := hx0.2.1.symm
    have he_3 : e_3 = 3 := (hx0.2.2.2 rfl).symm
    have hp_7 : p_7 = 7 := hx1.2.1.symm
    have he_7 : e_7 = 1 := (hx1.2.2.2 rfl).symm
    have hp_13 : p_13 = 13 := hx2.2.1.symm
    have he13 : 1 ≤ e13 := hx2.2.2.1
    have hp_19 : p_19 = 19 := hx3.2.1.symm
    have he19 : 1 ≤ e19 := hx3.2.2.1
    subst hp_3 he_3 hp_7 he_7 hp_13 hp_19
    rcases ys with _ | ⟨y1, ys⟩; · simp at hys_len
    rcases ys with _ | ⟨y2, ys⟩; · simp at hys_len
    rcases ys with _ | ⟨y3, ys⟩; · simp at hys_len
    rcases ys with _ | ⟨y4, ys⟩; · simp at hys_len
    rcases ys with _ | ⟨y5, ys⟩; · simp at hys_len
    rcases ys with _ | ⟨_, _⟩; swap; · simp at hys_len
    rcases y1 with ⟨p1, e1⟩
    rcases y2 with ⟨p2, e2⟩
    rcases y3 with ⟨p3, e3⟩
    rcases y4 with ⟨p4, e4⟩
    rcases y5 with ⟨p5, e5⟩
    simp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp1_ge, _, hp1_prime, hp1_odd, he1_pos,
      hp2_ge, _, hp2_prime, hp2_odd, he2_pos,
      hp3_ge, _, hp3_prime, hp3_odd, he3_pos,
      hp4_ge, _, hp4_prime, hp4_odd, he4_pos,
      hp5_ge, _, hp5_prime, hp5_odd, he5_pos, _⟩
    set n := 3 ^ 3 * 7 ^ 1 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
    have hn_eq : n_orig = n := by
      dsimp only [n_orig, n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      ring
    rw [hn_eq] at hn_lt hweird
    have hp3 : Nat.Prime 3 := by decide
    have hp7 : Nat.Prime 7 := by decide
    have hp13 : Nat.Prime 13 := by decide
    have hp19 : Nat.Prime 19 := by decide
    have hc0 : Nat.Coprime (3 ^ 3) (7 ^ 1) := by decide
    have hc1 : Nat.Coprime (3 ^ 3 * 7 ^ 1) (13 ^ e13) :=
      (((by decide : Nat.Coprime 3 13).pow_left 3).mul_left ((by decide : Nat.Coprime 7 13).pow_left 1)).pow_right e13
    have hc2 : Nat.Coprime (3 ^ 3 * 7 ^ 1 * 13 ^ e13) (19 ^ e19) :=
      ((((by decide : Nat.Coprime 3 19).pow_left 3).mul_left ((by decide : Nat.Coprime 7 19).pow_left 1)).mul_left
        ((by decide : Nat.Coprime 13 19).pow_left e13)).pow_right e19
    have hc_base : ∀ q : ℕ, q.Prime → 53 ≤ q → Nat.Coprime (3 ^ 3 * 7 ^ 1 * 13 ^ e13 * 19 ^ e19) q := by
      intro q hq hq53
      have h1 := coprime_prime_pow_of_ne hp3 hq (e := 3) (by omega)
      have h2 := coprime_prime_pow_of_ne hp7 hq (e := 1) (by omega)
      have h3 := coprime_prime_pow_of_ne hp13 hq (e := e13) (by omega)
      have h4 := coprime_prime_pow_of_ne hp19 hq (e := e19) (by omega)
      exact ((h1.mul_left h2).mul_left h3).mul_left h4
    have hcp1 : Nat.Coprime (3 ^ 3 * 7 ^ 1 * 13 ^ e13 * 19 ^ e19) (p1 ^ e1) :=
      (hc_base p1 hp1_prime hp1_ge).pow_right e1
    have hcp2 : Nat.Coprime (3 ^ 3 * 7 ^ 1 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1) (p2 ^ e2) :=
      ((hc_base p2 hp2_prime (by omega)).mul_left (coprime_prime_pow_of_ne hp1_prime hp2_prime (by omega))).pow_right e2
    have hcp3 : Nat.Coprime (3 ^ 3 * 7 ^ 1 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2) (p3 ^ e3) :=
      (((hc_base p3 hp3_prime (by omega)).mul_left (coprime_prime_pow_of_ne hp1_prime hp3_prime (by omega))).mul_left
        (coprime_prime_pow_of_ne hp2_prime hp3_prime (by omega))).pow_right e3
    have hcp4 : Nat.Coprime (3 ^ 3 * 7 ^ 1 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) (p4 ^ e4) :=
      ((((hc_base p4 hp4_prime (by omega)).mul_left (coprime_prime_pow_of_ne hp1_prime hp4_prime (by omega))).mul_left
        (coprime_prime_pow_of_ne hp2_prime hp4_prime (by omega))).mul_left
        (coprime_prime_pow_of_ne hp3_prime hp4_prime (by omega))).pow_right e4
    have hcp5 : Nat.Coprime (3 ^ 3 * 7 ^ 1 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) (p5 ^ e5) :=
      (((((hc_base p5 hp5_prime (by omega)).mul_left (coprime_prime_pow_of_ne hp1_prime hp5_prime (by omega))).mul_left
        (coprime_prime_pow_of_ne hp2_prime hp5_prime (by omega))).mul_left
        (coprime_prime_pow_of_ne hp3_prime hp5_prime (by omega))).mul_left
        (coprime_prime_pow_of_ne hp4_prime hp5_prime (by omega))).pow_right e5
    have hσ33 : ∑ d ∈ (3 ^ 3 : ℕ).divisors, d = 40 := by decide
    have hσn : ∑ d ∈ n.divisors, d =
        40 * (∑ d ∈ (7 ^ 1 : ℕ).divisors, d) * (∑ d ∈ (13 ^ e13).divisors, d) *
          (∑ d ∈ (19 ^ e19).divisors, d) * (∑ d ∈ (p1 ^ e1).divisors, d) *
          (∑ d ∈ (p2 ^ e2).divisors, d) * (∑ d ∈ (p3 ^ e3).divisors, d) *
          (∑ d ∈ (p4 ^ e4).divisors, d) * (∑ d ∈ (p5 ^ e5).divisors, d) := by
      show ∑ d ∈ (3 ^ 3 * 7 ^ 1 * 13 ^ e13 * 19 ^ e19 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).divisors, d = _
      rw [sum_divisors_mul_coprime hcp5, sum_divisors_mul_coprime hcp4,
        sum_divisors_mul_coprime hcp3, sum_divisors_mul_coprime hcp2,
        sum_divisors_mul_coprime hcp1, sum_divisors_mul_coprime hc2,
        sum_divisors_mul_coprime hc1, sum_divisors_mul_coprime hc0, hσ33]
    have hp1_lt151 : p1 < 151 := p1_lt_151_of_e7_1
      hp1_prime hp2_prime hp3_prime hp4_prime hp5_prime
      hp2_ge hp3_ge hp4_ge hp5_ge hweird hσn
    obtain ⟨k13, hk13, he13_eq, hres⟩ := close_common_core
      le_rfl he13 he19 he1_pos he2_pos he3_pos he4_pos he5_pos
      (by omega) hp1_lt151 hp2_ge hp3_ge hp4_ge hp5_ge
      hp1_prime hp2_prime hp3_prime hp4_prime hp5_prime
      hp1_odd hp2_odd hp3_odd hp4_odd hp5_odd
      hn_lt hweird
    subst he13_eq
    exact hH2 k13 e19 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5
      hk13 he19 he1_pos he2_pos he3_pos he4_pos he5_pos
      hp1_ge hp1_lt151 (by omega) (by omega) (by omega) (by omega)
      hp1_prime hp2_prime hp3_prime hp4_prime hp5_prime hn_lt hres

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R2
