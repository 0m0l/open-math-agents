import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H3_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H3.R1.H4.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H3.R1.H4
-- Credit: @lee-pedri

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H3_R1_H4_R1

def H1 : Prop :=
  ∀ p1 p2 p3 p4 : ℕ,
    195 ≤ p1 → p1 < p2 → p2 < p3 → p3 < p4 →
    p1.Prime → p2.Prime → p3.Prime → p4.Prime →
    p1 % 3 = 1 → p2 % 3 = 1 → p3 % 3 = 1 → p4 % 3 = 1 →
    600831 * 73 * p1 * p2 * p3 * p4 < 10 ^ 21 →
    1178880 * 74 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
      2 * (600831 * 73 * p1 * p2 * p3 * p4) + 6 → False

def H2 : Prop :=
  ∀ e0 p1 e1 p2 e2 p3 e3 p4 e4 : ℕ,
    1 ≤ e0 → 1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
    (2 ≤ e0 ∨ 2 ≤ e1 ∨ 2 ≤ e2 ∨ 2 ≤ e3 ∨ 2 ≤ e4) →
    195 ≤ p1 → p1 < p2 → p2 < p3 → p3 < p4 →
    p1.Prime → p2.Prime → p3.Prime → p4.Prime →
    let n := 600831 * 73 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
    n < 10 ^ 21 →
    (∑ d ∈ n.divisors, d) = 2 * n + 6 → False

section

private lemma foldl_and_false :
    ∀ (l : List ℕ) (r : ℕ),
      (l.foldl (fun (acc : ℕ × Bool) a => (acc.1 + a, acc.2 && decide (a + 6 ≤ acc.1))) (r, false)).2 = false
  | [], _ => rfl
  | _ :: t, r => by simp [List.foldl, foldl_and_false]

private lemma cover_insert {A : Finset ℕ} {R a : ℕ}
    (_hR : 7 ≤ R)
    (hcov : ∀ x, 7 ≤ x → x ≤ R → ∃ s ⊆ A, ∑ i ∈ s, i = x)
    (ha : a ∉ A) (hle : a + 6 ≤ R) :
    ∀ x, 7 ≤ x → x ≤ R + a → ∃ s ⊆ insert a A, ∑ i ∈ s, i = x := by
  intro x hx7 hxR
  by_cases hleR : x ≤ R
  · obtain ⟨s, hsA, hsum⟩ := hcov x hx7 hleR
    exact ⟨s, hsA.trans (Finset.subset_insert a A), hsum⟩
  · have hxa7 : 7 ≤ x - a := by omega
    have hxaR : x - a ≤ R := by omega
    obtain ⟨s, hsA, hsum⟩ := hcov (x - a) hxa7 hxaR
    refine ⟨insert a s, Finset.insert_subset_insert a hsA, ?_⟩
    rw [Finset.sum_insert (fun h => ha (hsA h)), hsum]
    omega

private lemma cover_append_list :
    ∀ (l : List ℕ) (A : Finset ℕ) (R : ℕ),
      7 ≤ R →
      (∀ x, 7 ≤ x → x ≤ R → ∃ s ⊆ A, ∑ i ∈ s, i = x) →
      l.Nodup →
      (∀ a ∈ l, a ∉ A) →
      (l.foldl (fun (acc : ℕ × Bool) a => (acc.1 + a, acc.2 && decide (a + 6 ≤ acc.1))) (R, true)).2 = true →
      ∀ x, 7 ≤ x → x ≤ R + l.sum → ∃ s ⊆ A ∪ l.toFinset, ∑ i ∈ s, i = x
  | [], A, R, _, hcov, _, _, _, x, hx7, hxR => by
    simp only [List.sum_nil, add_zero, List.toFinset_nil, Finset.union_empty] at hxR ⊢
    exact hcov x hx7 hxR
  | a :: t, A, R, hR, hcov, hnd, hdisj, hfold, x, hx7, hxR => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Bool.true_and] at hfold
    have ha_le : a + 6 ≤ R := by
      by_contra h
      have hf : decide (a + 6 ≤ R) = false := by simpa using h
      rw [hf, foldl_and_false] at hfold
      exact Bool.false_ne_true hfold
    have ht_true : decide (a + 6 ≤ R) = true := by simpa using ha_le
    rw [ht_true] at hfold
    have hcov' := cover_insert hR hcov (hdisj a (by simp)) ha_le
    have hdisj' : ∀ b ∈ t, b ∉ insert a A := by
      intro b hb hmem
      rcases Finset.mem_insert.mp hmem with rfl | hbA
      · exact hnd.1 hb
      · exact hdisj b (by simp [hb]) hbA
    have hR' : 7 ≤ R + a := by omega
    have hxR' : x ≤ (R + a) + t.sum := by
      simp only [List.sum_cons] at hxR
      omega
    obtain ⟨s, hs, hsum⟩ := cover_append_list t (insert a A) (R + a) hR' hcov' hnd.2 hdisj' hfold x hx7 hxR'
    refine ⟨s, hs.trans ?_, hsum⟩
    intro z hz
    simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hz ⊢
    tauto

private lemma base6_cover :
    ∀ x, 7 ≤ x → x ≤ 41 →
      ∃ s ⊆ ({1, 3, 7, 9, 11, 17} : Finset ℕ), ∑ i ∈ s, i = x := by
  have hdec : ∀ x ∈ Finset.Icc 7 41,
      ∃ s ∈ ({1, 3, 7, 9, 11, 17} : Finset ℕ).powerset, ∑ i ∈ s, i = x := by
    decide
  intro x hx7 hx41
  obtain ⟨s, hs, hsum⟩ := hdec x (Finset.mem_Icc.mpr ⟨hx7, hx41⟩)
  exact ⟨s, Finset.mem_powerset.mp hs, hsum⟩

private lemma cover_600831 :
    ∃ A : Finset ℕ,
      (∀ a ∈ A, a ∣ 600831 ∧ a < 600831) ∧
      ∀ x, 7 ≤ x → x ≤ 578042 → ∃ s ⊆ A, ∑ i ∈ s, i = x := by
  let base : Finset ℕ := {1, 3, 7, 9, 11, 17}
  let rem : List ℕ :=
    [21, 27, 33, 51, 63, 77, 99, 119, 153, 187, 189, 231, 289, 297, 357, 459, 561, 693, 867,
     1071, 1309, 1683, 2023, 2079, 2601, 3179, 3213, 3927, 5049, 6069, 7803, 9537, 11781,
     18207, 22253, 28611, 35343, 54621, 66759, 85833, 200277]
  refine ⟨base ∪ rem.toFinset, ?_, ?_⟩
  · have h1 : ∀ a ∈ base, a ∣ 600831 ∧ a < 600831 := by decide
    have h2 : ∀ a ∈ rem, a ∣ 600831 ∧ a < 600831 := by decide
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact h1 a h
    · exact h2 a (List.mem_toFinset.mp h)
  · have hnd : rem.Nodup := by decide
    have hdisj : ∀ a ∈ rem, a ∉ base := by decide
    have hfold :
        (rem.foldl (fun (acc : ℕ × Bool) a => (acc.1 + a, acc.2 && decide (a + 6 ≤ acc.1))) (41, true)).2 = true := by
      decide
    have hsum : 41 + rem.sum = 578042 := by decide
    intro x hx7 hxR
    rw [← hsum] at hxR
    exact cover_append_list rem base 41 (by omega) base6_cover hnd hdisj hfold x hx7 hxR

private lemma cover_mul_step {A B : Finset ℕ} {p R RB : ℕ}
    (hp : 0 < p) (hR : 7 * (p + 1) ≤ R) (hRB : R ≤ RB)
    (hdisj : ∀ a ∈ A, ¬ (p ∣ a))
    (hcovA : ∀ x, 7 ≤ x → x ≤ R → ∃ s ⊆ A, ∑ i ∈ s, i = x)
    (hcovB : ∀ x, 7 ≤ x → x ≤ RB → ∃ s ⊆ B, ∑ i ∈ s, i = x) :
    ∀ x, 7 ≤ x → x ≤ R + p * RB →
      ∃ s ⊆ A ∪ B.image (fun b => p * b), ∑ i ∈ s, i = x := by
  intro x hx7 hxR
  by_cases hleR : x ≤ R
  · obtain ⟨s, hsA, hsum⟩ := hcovA x hx7 hleR
    exact ⟨s, hsA.trans Finset.subset_union_left, hsum⟩
  · let q := min ((x - 7) / p) RB
    have hq7 : 7 ≤ q := by
      refine le_min ?_ (by omega)
      rw [Nat.le_div_iff_mul_le hp]
      omega
    have hqRB : q ≤ RB := min_le_right _ _
    have hpq_le : p * q ≤ x := by
      have h1 : q ≤ (x - 7) / p := min_le_left _ _
      have h2 : p * ((x - 7) / p) ≤ x - 7 := Nat.mul_div_le (x - 7) p
      have h3 : p * q ≤ x - 7 := le_trans (Nat.mul_le_mul_left p h1) h2
      omega
    have hz7 : 7 ≤ x - p * q := by
      have h1 : q ≤ (x - 7) / p := min_le_left _ _
      have h2 : p * ((x - 7) / p) ≤ x - 7 := Nat.mul_div_le (x - 7) p
      have h3 : p * q ≤ x - 7 := le_trans (Nat.mul_le_mul_left p h1) h2
      omega
    have hzR : x - p * q ≤ R := by
      by_cases hcmp : (x - 7) / p ≤ RB
      · have hqeq : q = (x - 7) / p := min_eq_left hcmp
        rw [hqeq]
        have hmod : p * ((x - 7) / p) + (x - 7) % p = x - 7 := Nat.div_add_mod (x - 7) p
        have hlt : (x - 7) % p < p := Nat.mod_lt (x - 7) hp
        omega
      · have hqeq : q = RB := min_eq_right (le_of_not_ge hcmp)
        rw [hqeq]
        omega
    obtain ⟨sB, hsB, hsumB⟩ := hcovB q hq7 hqRB
    obtain ⟨sA, hsA, hsumA⟩ := hcovA (x - p * q) hz7 hzR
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

private lemma cover_prime_pow {M p R : ℕ} {A : Finset ℕ}
    (hp : p.Prime) (hndiv : ¬ (p ∣ M))
    (hA : ∀ a ∈ A, a ∣ M ∧ a < M)
    (hR : 7 * (p + 1) ≤ R)
    (hcov : ∀ x, 7 ≤ x → x ≤ R → ∃ s ⊆ A, ∑ i ∈ s, i = x) :
    ∀ e : ℕ, ∃ B : Finset ℕ,
      (∀ b ∈ B, b ∣ M * p ^ e ∧ b < M * p ^ e) ∧
      ∀ x, 7 ≤ x → x ≤ (∑ d ∈ (p ^ e).divisors, d) * R → ∃ s ⊆ B, ∑ i ∈ s, i = x := by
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
        have hpge : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hpos
        exact ⟨dvd_mul_of_dvd_left h1.1 _, lt_of_lt_of_le h1.2 (Nat.le_mul_of_pos_right M (pow_pos hpos _))⟩
      · rcases Finset.mem_image.mp hbImg with ⟨c, hc, rfl⟩
        have h1 := hBk c hc
        constructor
        · rw [show M * p ^ (k + 1) = p * (M * p ^ k) by ring]
          exact mul_dvd_mul_left p h1.1
        · rw [pow_succ, ← mul_assoc, mul_comm (M * p ^ k) p]
          exact Nat.mul_lt_mul_of_pos_left h1.2 hpos
    · intro x hx7 hxR
      rw [hσ_eq, add_mul, one_mul, mul_assoc] at hxR
      exact cover_mul_step hpos hR hRB hdisjA hcov hcovBk x hx7 hxR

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


private lemma sum_divisors_prime_pow_bound_195 {p e : ℕ} (hp : p.Prime) (hge : 195 ≤ p) :
    194 * (∑ d ∈ (p ^ e).divisors, d) < 195 * p ^ e := by
  have h := sum_divisors_prime_pow_bound hp (e := e)
  have h2 : 194 * p ≤ 195 * (p - 1) := by omega
  have h3 : 194 * p * (∑ d ∈ (p ^ e).divisors, d) ≤ 195 * (p - 1) * (∑ d ∈ (p ^ e).divisors, d) :=
    Nat.mul_le_mul_right _ h2
  have h4 : 195 * ((p - 1) * (∑ d ∈ (p ^ e).divisors, d)) < 195 * (p * p ^ e) :=
    Nat.mul_lt_mul_of_pos_left h (by norm_num)
  have h5 : p * (194 * (∑ d ∈ (p ^ e).divisors, d)) < p * (195 * p ^ e) := by
    calc p * (194 * (∑ d ∈ (p ^ e).divisors, d))
        = 194 * p * (∑ d ∈ (p ^ e).divisors, d) := by ring
      _ ≤ 195 * (p - 1) * (∑ d ∈ (p ^ e).divisors, d) := h3
      _ = 195 * ((p - 1) * (∑ d ∈ (p ^ e).divisors, d)) := by ring
      _ < 195 * (p * p ^ e) := h4
      _ = p * (195 * p ^ e) := by ring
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

private lemma coprime_600831_of_ge_195 {p : ℕ} (hp : p.Prime) (hge : 195 ≤ p) :
    Nat.Coprime 600831 p := by
  rw [Nat.coprime_comm]
  refine hp.coprime_iff_not_dvd.mpr ?_
  intro hdvd
  have hfac : 600831 = 3 ^ 3 * 7 * 11 * 17 ^ 2 := by norm_num
  rw [hfac] at hdvd
  have h1 : p ∣ 3 ^ 3 * 7 * 11 ∨ p ∣ 17 ^ 2 := hp.dvd_mul.mp hdvd
  rcases h1 with h1 | h1
  · rcases hp.dvd_mul.mp h1 with h2 | h2
    · rcases hp.dvd_mul.mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega
      · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h2; omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h1); omega

private lemma coprime_prime_pow_of_ne {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p ^ e) q :=
  ((Nat.coprime_primes hp hq).mpr hne).pow_left e

end

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H3_R1.H4 := by
  intro hH1 hH2 xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨_, _⟩ n_orig hn_lt hweird _
  rcases xs with _ | ⟨x0, xs⟩; · cases hxs
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs; rename_i _ h; cases h
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h
  rcases List.forall₂_cons.mp hxs with ⟨hx0, hxs⟩
  rcases List.forall₂_cons.mp hxs with ⟨hx1, hxs⟩
  rcases List.forall₂_cons.mp hxs with ⟨hx2, hxs⟩
  rcases List.forall₂_cons.mp hxs with ⟨hx3, hxs⟩
  rcases List.forall₂_cons.mp hxs with ⟨hx4, _⟩
  rcases x0 with ⟨p_3, e_3⟩
  rcases x1 with ⟨p_7, e_7⟩
  rcases x2 with ⟨p_11, e_11⟩
  rcases x3 with ⟨p_17, e_17⟩
  rcases x4 with ⟨p_73, e0⟩
  have hp_3 : p_3 = 3 := hx0.2.1.symm
  have he_3 : e_3 = 3 := (hx0.2.2.2 rfl).symm
  have hp_7 : p_7 = 7 := hx1.2.1.symm
  have he_7 : e_7 = 1 := (hx1.2.2.2 rfl).symm
  have hp_11 : p_11 = 11 := hx2.2.1.symm
  have he_11 : e_11 = 1 := (hx2.2.2.2 rfl).symm
  have hp_17 : p_17 = 17 := hx3.2.1.symm
  have he_17 : e_17 = 2 := (hx3.2.2.2 rfl).symm
  have hp_73 : p_73 = 73 := hx4.2.1.symm
  have he0 : 1 ≤ e0 := hx4.2.2.1
  subst hp_3 he_3 hp_7 he_7 hp_11 he_11 hp_17 he_17 hp_73
  rcases ys with _ | ⟨y1, ys⟩; · simp at hys_len
  rcases ys with _ | ⟨y2, ys⟩; · simp at hys_len
  rcases ys with _ | ⟨y3, ys⟩; · simp at hys_len
  rcases ys with _ | ⟨y4, ys⟩; · simp at hys_len
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hys_len
  rcases y1 with ⟨p1, e1⟩
  rcases y2 with ⟨p2, e2⟩
  rcases y3 with ⟨p3, e3⟩
  rcases y4 with ⟨p4, e4⟩
  simp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hp1_ge, _, hp1_prime, _, he1_pos, hp2_ge, _, hp2_prime, _, he2_pos,
    hp3_ge, _, hp3_prime, _, he3_pos, hp4_ge, _, hp4_prime, _, he4_pos, _⟩
  have hp12 : p1 < p2 := by omega
  have hp23 : p2 < p3 := by omega
  have hp34 : p3 < p4 := by omega
  have he1 : 1 ≤ e1 := he1_pos
  have he2 : 1 ≤ e2 := he2_pos
  have he3 : 1 ≤ e3 := he3_pos
  have he4 : 1 ≤ e4 := he4_pos
  have hp73 : Nat.Prime 73 := by norm_num
  set n := 600831 * 73 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
  have hn_eq : n_orig = n := by
    dsimp only [n_orig, n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  rw [hn_eq] at hn_lt hweird
  have hn_pos : 0 < n := by
    positivity
  -- Coprimality chain
  have hc0 : Nat.Coprime 600831 (73 ^ e0) := (by decide : Nat.Coprime 600831 73).pow_right e0
  have hc1_a : Nat.Coprime 600831 p1 := coprime_600831_of_ge_195 hp1_prime hp1_ge
  have hc1_b : Nat.Coprime (73 ^ e0) p1 := coprime_prime_pow_of_ne hp73 hp1_prime (by omega)
  have hc1 : Nat.Coprime (600831 * 73 ^ e0) (p1 ^ e1) := (hc1_a.mul_left hc1_b).pow_right e1
  have hc2_a : Nat.Coprime 600831 p2 := coprime_600831_of_ge_195 hp2_prime (by omega)
  have hc2_b : Nat.Coprime (73 ^ e0) p2 := coprime_prime_pow_of_ne hp73 hp2_prime (by omega)
  have hc2_c : Nat.Coprime (p1 ^ e1) p2 := coprime_prime_pow_of_ne hp1_prime hp2_prime (by omega)
  have hc2 : Nat.Coprime (600831 * 73 ^ e0 * p1 ^ e1) (p2 ^ e2) :=
    ((hc2_a.mul_left hc2_b).mul_left hc2_c).pow_right e2
  have hc3_a : Nat.Coprime 600831 p3 := coprime_600831_of_ge_195 hp3_prime (by omega)
  have hc3_b : Nat.Coprime (73 ^ e0) p3 := coprime_prime_pow_of_ne hp73 hp3_prime (by omega)
  have hc3_c : Nat.Coprime (p1 ^ e1) p3 := coprime_prime_pow_of_ne hp1_prime hp3_prime (by omega)
  have hc3_d : Nat.Coprime (p2 ^ e2) p3 := coprime_prime_pow_of_ne hp2_prime hp3_prime (by omega)
  have hc3 : Nat.Coprime (600831 * 73 ^ e0 * p1 ^ e1 * p2 ^ e2) (p3 ^ e3) :=
    (((hc3_a.mul_left hc3_b).mul_left hc3_c).mul_left hc3_d).pow_right e3
  have hc4_a : Nat.Coprime 600831 p4 := coprime_600831_of_ge_195 hp4_prime (by omega)
  have hc4_b : Nat.Coprime (73 ^ e0) p4 := coprime_prime_pow_of_ne hp73 hp4_prime (by omega)
  have hc4_c : Nat.Coprime (p1 ^ e1) p4 := coprime_prime_pow_of_ne hp1_prime hp4_prime (by omega)
  have hc4_d : Nat.Coprime (p2 ^ e2) p4 := coprime_prime_pow_of_ne hp2_prime hp4_prime (by omega)
  have hc4_e : Nat.Coprime (p3 ^ e3) p4 := coprime_prime_pow_of_ne hp3_prime hp4_prime (by omega)
  have hc4 : Nat.Coprime (600831 * 73 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) (p4 ^ e4) :=
    ((((hc4_a.mul_left hc4_b).mul_left hc4_c).mul_left hc4_d).mul_left hc4_e).pow_right e4
  -- Divisor sum factorization
  have hσ_600831 : ∑ d ∈ (600831 : ℕ).divisors, d = 1178880 := by
    have h600 : (600831 : ℕ) = 3 ^ 3 * 7 * 11 * 17 ^ 2 := by norm_num
    rw [h600]
    rw [sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide),
      sum_divisors_mul_coprime (by decide)]
    decide
  set s0 := ∑ d ∈ (73 ^ e0).divisors, d
  set s1 := ∑ d ∈ (p1 ^ e1).divisors, d
  set s2 := ∑ d ∈ (p2 ^ e2).divisors, d
  set s3 := ∑ d ∈ (p3 ^ e3).divisors, d
  set s4 := ∑ d ∈ (p4 ^ e4).divisors, d
  have hσn : ∑ d ∈ n.divisors, d = 1178880 * s0 * s1 * s2 * s3 * s4 := by
    show ∑ d ∈ (600831 * 73 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).divisors, d = _
    rw [sum_divisors_mul_coprime hc4, sum_divisors_mul_coprime hc3,
      sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1,
      sum_divisors_mul_coprime hc0, hσ_600831]
  -- Split on whether sigma(n) = 2 * n + 6
  by_cases hσ_eq : ∑ d ∈ n.divisors, d = 2 * n + 6
  · by_cases hall1 : e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1
    · rcases hall1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hs0_eq : s0 = 74 := by
        simp only [s0, pow_one]
        decide
      have hs1_eq : s1 = p1 + 1 := by
        simp only [s1, pow_one, hp1_prime.divisors, Finset.sum_pair hp1_prime.ne_one.symm]
        omega
      have hs2_eq : s2 = p2 + 1 := by
        simp only [s2, pow_one, hp2_prime.divisors, Finset.sum_pair hp2_prime.ne_one.symm]
        omega
      have hs3_eq : s3 = p3 + 1 := by
        simp only [s3, pow_one, hp3_prime.divisors, Finset.sum_pair hp3_prime.ne_one.symm]
        omega
      have hs4_eq : s4 = p4 + 1 := by
        simp only [s4, pow_one, hp4_prime.divisors, Finset.sum_pair hp4_prime.ne_one.symm]
        omega
      have hn1 : n = 600831 * 73 * p1 * p2 * p3 * p4 := by
        simp only [n, pow_one]
      have hσ_eq' : 1178880 * 74 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
          2 * (600831 * 73 * p1 * p2 * p3 * p4) + 6 := by
        rw [← hn1, ← hσ_eq, hσn, hs0_eq, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
      have hnot9 : ¬ (9 ∣ 1178880 * 74 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by
        rw [hσ_eq']
        have h9n : 9 ∣ 600831 * 73 * p1 * p2 * p3 * p4 := by
          have : 9 ∣ 600831 := by decide
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _) _) _) _
        omega
      have hmod3 : ∀ q : ℕ, q.Prime → 195 ≤ q → ¬ (3 ∣ q + 1) → q % 3 = 1 := by
        intro q hq hqge hnd
        have hne0 : q % 3 ≠ 0 := by
          intro h0
          have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h3q
          omega
        omega
      have hp1_m3 : p1 % 3 = 1 := hmod3 p1 hp1_prime hp1_ge (fun h => hnot9 <| by
        have h3 : 3 ∣ 1178880 := by decide
        have h9 : 9 ∣ 1178880 * (p1 + 1) := mul_dvd_mul h3 h
        have : 1178880 * 74 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
            (1178880 * (p1 + 1)) * (74 * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
        rw [this]; exact dvd_mul_of_dvd_left h9 _)
      have hp2_m3 : p2 % 3 = 1 := hmod3 p2 hp2_prime (by omega) (fun h => hnot9 <| by
        have h3 : 3 ∣ 1178880 := by decide
        have h9 : 9 ∣ 1178880 * (p2 + 1) := mul_dvd_mul h3 h
        have : 1178880 * 74 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
            (1178880 * (p2 + 1)) * (74 * (p1 + 1) * (p3 + 1) * (p4 + 1)) := by ring
        rw [this]; exact dvd_mul_of_dvd_left h9 _)
      have hp3_m3 : p3 % 3 = 1 := hmod3 p3 hp3_prime (by omega) (fun h => hnot9 <| by
        have h3 : 3 ∣ 1178880 := by decide
        have h9 : 9 ∣ 1178880 * (p3 + 1) := mul_dvd_mul h3 h
        have : 1178880 * 74 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
            (1178880 * (p3 + 1)) * (74 * (p1 + 1) * (p2 + 1) * (p4 + 1)) := by ring
        rw [this]; exact dvd_mul_of_dvd_left h9 _)
      have hp4_m3 : p4 % 3 = 1 := hmod3 p4 hp4_prime (by omega) (fun h => hnot9 <| by
        have h3 : 3 ∣ 1178880 := by decide
        have h9 : 9 ∣ 1178880 * (p4 + 1) := mul_dvd_mul h3 h
        have : 1178880 * 74 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
            (1178880 * (p4 + 1)) * (74 * (p1 + 1) * (p2 + 1) * (p3 + 1)) := by ring
        rw [this]; exact dvd_mul_of_dvd_left h9 _)
      rw [hn1] at hn_lt
      exact hH1 p1 p2 p3 p4 hp1_ge hp12 hp23 hp34 hp1_prime hp2_prime hp3_prime hp4_prime
        hp1_m3 hp2_m3 hp3_m3 hp4_m3 hn_lt hσ_eq'
    · have hge2 : 2 ≤ e0 ∨ 2 ≤ e1 ∨ 2 ≤ e2 ∨ 2 ≤ e3 ∨ 2 ≤ e4 := by omega
      exact hH2 e0 p1 e1 p2 e2 p3 e3 p4 e4 he0 he1 he2 he3 he4 hge2
        hp1_ge hp12 hp23 hp34 hp1_prime hp2_prime hp3_prime hp4_prime hn_lt hσ_eq
  · -- Main case: sigma(n) != 2 * n + 6 => n is Pseudoperfect, contradicting hweird.2
    have hsum_split : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hab : n < ∑ d ∈ n.properDivisors, d := hweird.1
    set δ := (∑ d ∈ n.divisors, d) - 2 * n
    have hδ_pos : 0 < δ := by omega
    have hδ_div2 : 2 ∣ δ := by
      have h2σ : 2 ∣ ∑ d ∈ n.divisors, d := by
        rw [hσn]
        have : 2 ∣ 1178880 := by decide
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _) _) _) _
      omega
    have hδ_div3 : 3 ∣ δ := by
      have h3σ : 3 ∣ ∑ d ∈ n.divisors, d := by
        rw [hσn]
        have : 3 ∣ 1178880 := by decide
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _) _) _) _
      have h3n : 3 ∣ n := by
        have : 3 ∣ 600831 := by decide
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _) _) _) _
      omega
    have hδ_ge7 : 7 ≤ δ := by omega
    -- Prime upper bounds from n < 10^21
    have hp1_pow : p1 ≤ p1 ^ e1 := Nat.le_self_pow (by omega) p1
    have hp2_pow : p2 ≤ p2 ^ e2 := Nat.le_self_pow (by omega) p2
    have hp3_pow : p3 ≤ p3 ^ e3 := Nat.le_self_pow (by omega) p3
    have hp4_pow : p4 ≤ p4 ^ e4 := Nat.le_self_pow (by omega) p4
    have h73_pow : 73 ≤ 73 ^ e0 := Nat.le_self_pow (by omega) 73
    have hn_lb : 600831 * 73 * p1 * p2 * p3 * p4 ≤ n := by
      dsimp only [n]
      gcongr
    have hp1_ub : p1 < 2200 := by
      by_contra h
      push Not at h
      have : 600831 * 73 * 2200 * 2200 * 2200 * 2200 ≤ 600831 * 73 * p1 * p2 * p3 * p4 := by
        have h2 : 2200 ≤ p2 := by omega
        have h3 : 2200 ≤ p3 := by omega
        have h4 : 2200 ≤ p4 := by omega
        gcongr
      omega
    have hp2_ub : p2 < 5000 := by
      by_contra h
      push Not at h
      have : 600831 * 73 * 195 * 5000 * 5000 * 5000 ≤ 600831 * 73 * p1 * p2 * p3 * p4 := by
        have h3 : 5000 ≤ p3 := by omega
        have h4 : 5000 ≤ p4 := by omega
        gcongr
      omega
    have hp3_ub : p3 < 25000 := by
      by_contra h
      push Not at h
      have : 600831 * 73 * 195 * 197 * 25000 * 25000 ≤ 600831 * 73 * p1 * p2 * p3 * p4 := by
        have h2 : 197 ≤ p2 := by omega
        have h4 : 25000 ≤ p4 := by omega
        gcongr
      omega
    have hp4_ub : p4 < 3000000 := by
      by_contra h
      push Not at h
      have : 600831 * 73 * 195 * 197 * 199 * 3000000 ≤ 600831 * 73 * p1 * p2 * p3 * p4 := by
        have h2 : 197 ≤ p2 := by omega
        have h3 : 199 ≤ p3 := by omega
        gcongr
      omega
    -- Lower bounds on s0, s1, s2, s3
    have hs0_ge : 74 ≤ s0 := sum_divisors_prime_pow_ge hp73 he0
    have hs1_ge : 196 ≤ s1 := le_trans (by omega) (sum_divisors_prime_pow_ge hp1_prime he1)
    have hs2_ge : 198 ≤ s2 := le_trans (by omega) (sum_divisors_prime_pow_ge hp2_prime he2)
    have hs3_ge : 200 ≤ s3 := le_trans (by omega) (sum_divisors_prime_pow_ge hp3_prime he3)
    -- Build covering set for n via 5 prime-power steps
    obtain ⟨A0, hA0, hcov0⟩ := cover_600831
    have hnd0 : ¬ (73 ∣ 600831) := by decide
    obtain ⟨A1, hA1, hcov1⟩ := cover_prime_pow hp73 hnd0 hA0 (by omega) hcov0 e0
    have hnd1 : ¬ (p1 ∣ 600831 * 73 ^ e0) :=
      hp1_prime.coprime_iff_not_dvd.mp (hc1_a.mul_left hc1_b).symm
    have hR1 : 7 * (p1 + 1) ≤ s0 * 578042 := calc
      7 * (p1 + 1) ≤ 7 * 2200 := by omega
      _ ≤ 74 * 578042 := by norm_num
      _ ≤ s0 * 578042 := by gcongr
    obtain ⟨A2, hA2, hcov2⟩ := cover_prime_pow hp1_prime hnd1 hA1 hR1 hcov1 e1
    have hnd2 : ¬ (p2 ∣ 600831 * 73 ^ e0 * p1 ^ e1) :=
      hp2_prime.coprime_iff_not_dvd.mp ((hc2_a.mul_left hc2_b).mul_left hc2_c).symm
    have hR2 : 7 * (p2 + 1) ≤ s1 * (s0 * 578042) := calc
      7 * (p2 + 1) ≤ 7 * 5000 := by omega
      _ ≤ 196 * (74 * 578042) := by norm_num
      _ ≤ s1 * (s0 * 578042) := by gcongr
    obtain ⟨A3, hA3, hcov3⟩ := cover_prime_pow hp2_prime hnd2 hA2 hR2 hcov2 e2
    have hnd3 : ¬ (p3 ∣ 600831 * 73 ^ e0 * p1 ^ e1 * p2 ^ e2) :=
      hp3_prime.coprime_iff_not_dvd.mp (((hc3_a.mul_left hc3_b).mul_left hc3_c).mul_left hc3_d).symm
    have hR3 : 7 * (p3 + 1) ≤ s2 * (s1 * (s0 * 578042)) := calc
      7 * (p3 + 1) ≤ 7 * 25000 := by omega
      _ ≤ 198 * (196 * (74 * 578042)) := by norm_num
      _ ≤ s2 * (s1 * (s0 * 578042)) := by gcongr
    obtain ⟨A4, hA4, hcov4⟩ := cover_prime_pow hp3_prime hnd3 hA3 hR3 hcov3 e3
    have hnd4 : ¬ (p4 ∣ 600831 * 73 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) :=
      hp4_prime.coprime_iff_not_dvd.mp ((((hc4_a.mul_left hc4_b).mul_left hc4_c).mul_left hc4_d).mul_left hc4_e).symm
    have hR4 : 7 * (p4 + 1) ≤ s3 * (s2 * (s1 * (s0 * 578042))) := calc
      7 * (p4 + 1) ≤ 7 * 3000000 := by omega
      _ ≤ 200 * (198 * (196 * (74 * 578042))) := by norm_num
      _ ≤ s3 * (s2 * (s1 * (s0 * 578042))) := by gcongr
    obtain ⟨A5, hA5, hcov5⟩ := cover_prime_pow hp4_prime hnd4 hA4 hR4 hcov4 e4
    -- Show delta <= s4 * (s3 * (s2 * (s1 * (s0 * 578042))))
    have hb0 : 72 * s0 < 73 * 73 ^ e0 := sum_divisors_prime_pow_bound hp73
    have hb1 : 194 * s1 < 195 * p1 ^ e1 := sum_divisors_prime_pow_bound_195 hp1_prime hp1_ge
    have hb2 : 194 * s2 < 195 * p2 ^ e2 := sum_divisors_prime_pow_bound_195 hp2_prime (by omega)
    have hb3 : 194 * s3 < 195 * p3 ^ e3 := sum_divisors_prime_pow_bound_195 hp3_prime (by omega)
    have hb4 : 194 * s4 < 195 * p4 ^ e4 := sum_divisors_prime_pow_bound_195 hp4_prime (by omega)
    have hσ_ub : 600831 * 72 * 194 ^ 4 * (∑ d ∈ n.divisors, d) ≤
        1178880 * 73 * 195 ^ 4 * n := by
      have hmul : (72 * s0) * (194 * s1) * (194 * s2) * (194 * s3) * (194 * s4) ≤
          (73 * 73 ^ e0) * (195 * p1 ^ e1) * (195 * p2 ^ e2) * (195 * p3 ^ e3) * (195 * p4 ^ e4) := by
        gcongr
      have h1 : 600831 * 72 * 194 ^ 4 * (∑ d ∈ n.divisors, d) =
          600831 * 1178880 * ((72 * s0) * (194 * s1) * (194 * s2) * (194 * s3) * (194 * s4)) := by
        rw [hσn]; ring
      have h2 : 1178880 * 73 * 195 ^ 4 * n =
          600831 * 1178880 * ((73 * 73 ^ e0) * (195 * p1 ^ e1) * (195 * p2 ^ e2) * (195 * p3 ^ e3) * (195 * p4 ^ e4)) := by
        dsimp only [n]; ring
      rw [h1, h2]
      exact Nat.mul_le_mul_left _ hmul
    have hδ_ub : δ ≤ s4 * (s3 * (s2 * (s1 * (s0 * 578042)))) := by
      have hprod : 1178880 * (s4 * (s3 * (s2 * (s1 * (s0 * 578042))))) =
          578042 * (∑ d ∈ n.divisors, d) := by
        rw [hσn]; ring
      have hlin : 600838 * (∑ d ∈ n.divisors, d) ≤ 2357760 * n := by
        have h1 : 600831 * 72 * 194 ^ 4 * (600838 * (∑ d ∈ n.divisors, d)) ≤
            600831 * 72 * 194 ^ 4 * (2357760 * n) := by
          calc 600831 * 72 * 194 ^ 4 * (600838 * (∑ d ∈ n.divisors, d))
              = 600838 * (600831 * 72 * 194 ^ 4 * (∑ d ∈ n.divisors, d)) := by ring
            _ ≤ 600838 * (1178880 * 73 * 195 ^ 4 * n) := Nat.mul_le_mul_left _ hσ_ub
            _ = (600838 * (1178880 * 73 * 195 ^ 4)) * n := by ring
            _ ≤ (600831 * 72 * 194 ^ 4 * 2357760) * n := Nat.mul_le_mul_right n (by norm_num)
            _ = 600831 * 72 * 194 ^ 4 * (2357760 * n) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
      have hlin2 : 1178880 * δ ≤ 578042 * (∑ d ∈ n.divisors, d) := by
        have hsub : ∀ a b : ℕ, 600838 * a ≤ 2357760 * b → 1178880 * (a - 2 * b) ≤ 578042 * a := by
          intro a b hab'; omega
        exact hsub _ _ hlin
      rw [← hprod] at hlin2
      exact Nat.le_of_mul_le_mul_left hlin2 (by norm_num)
    -- Extract subset t of A5 summing to delta, then properDivisors n \ t sums to n
    obtain ⟨t, htA5, ht_sum⟩ := hcov5 δ hδ_ge7 hδ_ub
    have ht_prop : t ⊆ n.properDivisors := by
      intro d hd
      have h1 := hA5 d (htA5 hd)
      exact Nat.mem_properDivisors.mpr h1
    apply hweird.2
    refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
    have hadd := Finset.sum_sdiff ht_prop (f := fun i => i)
    rw [ht_sum] at hadd
    omega

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H3_R1_H4_R1
