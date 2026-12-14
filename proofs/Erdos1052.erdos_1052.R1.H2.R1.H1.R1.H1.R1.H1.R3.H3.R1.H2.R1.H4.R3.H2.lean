import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R3

/-!
A uniform product bound for closed prime sets not containing five.
-/

open scoped BigOperators

private noncomputable def fac (p : ℕ) : ℝ := ((p : ℝ) + 1) / p

private noncomputable def pot (p : ℕ) : ℝ :=
  if p % 3 = 2 then 2 * (p : ℝ) / (2 * (p : ℝ) - 1)
  else (p : ℝ) / ((p : ℝ) - 1)

private noncomputable def wt (p : ℕ) : ℝ := fac p * pot p

private lemma pot_ge (p : ℕ) (hp : 3 < p) : 1 ≤ pot p := by
  have h : (3 : ℝ) < p := by exact_mod_cast hp
  unfold pot
  split
  · apply (le_div_iff₀ (by linarith : 0 < 2 * (p : ℝ) - 1)).mpr
    linarith
  · apply (le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr
    linarith

private lemma wt_nonneg (p : ℕ) (hp : 3 < p) : 0 ≤ wt p := by
  have h : (3 : ℝ) < p := by exact_mod_cast hp
  unfold wt fac
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith [pot_ge p hp])

private lemma wt_form (p : ℕ) (hp : 3 < p) :
    wt p = if p % 3 = 2 then 2 * ((p : ℝ) + 1) / (2 * (p : ℝ) - 1)
      else ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
  have h : (3 : ℝ) < p := by exact_mod_cast hp
  have h0 : (p : ℝ) ≠ 0 := by linarith
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : 2 * (p : ℝ) - 1 ≠ 0 := by linarith
  unfold wt fac pot
  by_cases hm : p % 3 = 2 <;>
    simp only [hm, if_true, if_false] <;> field_simp [h0, h1, h2]

private lemma wt_upper (p : ℕ) (hp : 3 < p) :
    wt p ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
  have h : (3 : ℝ) < p := by exact_mod_cast hp
  rw [wt_form p hp]
  split
  · apply (div_le_div_iff₀ (by linarith : 0 < 2 * (p : ℝ) - 1)
      (by linarith : 0 < (p : ℝ) - 1)).mpr
    nlinarith only [h]
  · exact le_rfl

private lemma child_bounds (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 < p) (hq3 : 3 < q) (hd : q ∣ p + 1) :
    2 * q ≤ p + 1 ∧ (q % 3 = 2 → 4 * q ≤ p + 1) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 : 2 ∣ p + 1 := by omega
  have hdiv : 2 * q ∣ p + 1 :=
    Nat.Prime.dvd_mul_of_dvd_ne (by omega : 2 ≠ q) Nat.prime_two hq h2 hd
  refine ⟨Nat.le_of_dvd (by omega) hdiv, ?_⟩
  intro hqmod
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra hn
    have hz : k = 0 := by omega
    simp [hz] at hk
  have hk2 : 2 ≤ k := by
    by_contra hn
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    have h3 : 3 ∣ p := by omega
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    omega
  have hmul := Nat.mul_le_mul_left (2 * q) hk2
  calc
    4 * q = (2 * q) * 2 := by ring
    _ ≤ (2 * q) * k := hmul
    _ = p + 1 := hk.symm

private lemma wt_child (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 < p) (hq3 : 3 < q) (hd : q ∣ p + 1) : wt p ≤ pot q := by
  have hpR : (3 : ℝ) < p := by exact_mod_cast hp3
  have hqR : (3 : ℝ) < q := by exact_mod_cast hq3
  obtain ⟨h2, h4⟩ := child_bounds p q hp hq hp3 hq3 hd
  apply (wt_upper p hp3).trans
  unfold pot
  split
  · rename_i hmod
    have h : 4 * (q : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast (h4 hmod)
    apply (div_le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)
      (by linarith : 0 < 2 * (q : ℝ) - 1)).mpr
    nlinarith only [h]
  · have h : 2 * (q : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast h2
    apply (div_le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)
      (by linarith : 0 < (q : ℝ) - 1)).mpr
    nlinarith only [h]

private noncomputable def roots (Q : Finset ℕ) : Finset ℕ := by
  classical
  exact Q.filter (fun p => ¬ ∃ q ∈ Q, q ∣ p + 1)

private lemma roots_spec (Q : Finset ℕ) (p : ℕ) :
    p ∈ roots Q ↔ p ∈ Q ∧ ¬ ∃ q ∈ Q, q ∣ p + 1 := by
  classical
  unfold roots
  exact Finset.mem_filter

set_option maxHeartbeats 2000000 in
private lemma reduce_to_roots (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime)
    (hgt : ∀ p ∈ Q, 3 < p)
    (hsq : ∀ q ∈ Q, ¬ q ^ 2 ∣ ∏ p ∈ Q, (p + 1)) :
    (∏ p ∈ Q, fac p) ≤ ∏ p ∈ roots Q, wt p := by
  classical
  let N := Q.filter (fun p => ∃ q ∈ Q, q ∣ p + 1)
  have hNQ : ∀ p ∈ N, p ∈ Q := fun p h => (Finset.mem_filter.mp h).1
  have hex : ∀ p ∈ N, ∃ q ∈ Q, q ∣ p + 1 := fun p h => (Finset.mem_filter.mp h).2
  let f : ℕ → ℕ := fun p => if h : p ∈ N then Classical.choose (hex p h) else 0
  have hf : ∀ p ∈ N, f p ∈ Q ∧ f p ∣ p + 1 := by
    intro p hpN
    simp only [f, dif_pos hpN]
    exact Classical.choose_spec (hex p hpN)
  have hinj : Set.InjOn f (↑N : Set ℕ) := by
    intro p hpN r hrN heq
    change p ∈ N at hpN
    change r ∈ N at hrN
    by_contra hne
    have hqr : f p ∣ r + 1 := by rw [heq]; exact (hf r hrN).2
    have hdiv : (f p) ^ 2 ∣ (p + 1) * (r + 1) := by
      rw [pow_two]
      exact mul_dvd_mul (hf p hpN).2 hqr
    have hsub : ({p, r} : Finset ℕ) ⊆ Q := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxp | hxr
      · rw [hxp]
        exact hNQ p hpN
      · rw [hxr]
        exact hNQ r hrN
    have hdiv' := Finset.prod_dvd_prod_of_subset ({p, r} : Finset ℕ) Q
      (fun x => x + 1) hsub
    rw [Finset.prod_pair hne] at hdiv'
    exact hsq (f p) (hf p hpN).1 (dvd_trans hdiv hdiv')
  have himage : N.image f ⊆ Q := by
    intro q hq
    obtain ⟨p, hpN, rfl⟩ := Finset.mem_image.mp hq
    exact (hf p hpN).1
  have hN : (∏ p ∈ N, wt p) ≤ ∏ p ∈ Q, pot p := by
    calc
      (∏ p ∈ N, wt p) ≤ ∏ p ∈ N, pot (f p) := by
        apply Finset.prod_le_prod
        · exact fun p hpN => wt_nonneg p (hgt p (hNQ p hpN))
        · intro p hpN
          exact wt_child p (f p) (hp p (hNQ p hpN)) (hp _ (hf p hpN).1)
            (hgt p (hNQ p hpN)) (hgt _ (hf p hpN).1) (hf p hpN).2
      _ = ∏ q ∈ N.image f, pot q := (Finset.prod_image (f := pot) hinj).symm
      _ ≤ ∏ q ∈ Q, pot q := by
        apply Finset.prod_le_prod_of_subset_of_one_le himage
        · intro q hq
          exact le_trans zero_le_one (pot_ge q (hgt q (himage hq)))
        · exact fun q hq _ => pot_ge q (hgt q hq)
  have hL : 0 ≤ ∏ p ∈ roots Q, wt p :=
    Finset.prod_nonneg (fun p h => wt_nonneg p (hgt p ((roots_spec Q p).mp h).1))
  have hsplit : (∏ p ∈ N, wt p) * (∏ p ∈ roots Q, wt p) = ∏ p ∈ Q, wt p := by
    exact Finset.prod_filter_mul_prod_filter_not Q (fun p => ∃ q ∈ Q, q ∣ p + 1) wt
  have hleft : (∏ p ∈ Q, fac p) * (∏ p ∈ Q, pot p) = ∏ p ∈ Q, wt p := by
    rw [← Finset.prod_mul_distrib] <;> rfl
  have hpos : 0 < ∏ p ∈ Q, pot p :=
    Finset.prod_pos (fun p h => by linarith [pot_ge p (hgt p h)])
  have hmul : (∏ p ∈ Q, fac p) * (∏ p ∈ Q, pot p) ≤
      (∏ p ∈ roots Q, wt p) * (∏ p ∈ Q, pot p) := by
    rw [hleft, ← hsplit, mul_comm (∏ p ∈ roots Q, wt p) (∏ p ∈ Q, pot p)]
    exact mul_le_mul_of_nonneg_right hN hL
  by_contra h
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right (not_le.mp h) hpos)

private lemma mersenne_form (p : ℕ) (hp : p.Prime) (hgt : 3 < p)
    (h3 : ¬ 3 ∣ p + 1)
    (hcl : ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2 ∨ l = 3) :
    ∃ k : ℕ, p + 1 = 2 * 4 ^ (k + 1) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, p + 1 = 2 ^ a := by
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with h | ⟨l, hl, hd, ho⟩
    · exact h
    · rcases hcl l hl hd with rfl | rfl
      · obtain ⟨m, hm⟩ := ho
        omega
      · exact (h3 hd).elim
  have ha3 : 3 ≤ a := by
    by_contra h
    have : a < 3 := by omega
    interval_cases a <;> norm_num at ha <;> omega
  have hodd : a % 2 = 1 := by
    by_contra h
    have he : a = 2 * (a / 2) := by omega
    have hm : (2 ^ a : ℕ) % 3 = 1 := by
      rw [he, pow_mul, Nat.pow_mod]
      norm_num
    have hd : 3 ∣ p := by omega
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  have hae : a = 2 * (a / 2 - 1 + 1) + 1 := by omega
  refine ⟨a / 2 - 1, ?_⟩
  calc
    p + 1 = 2 ^ a := ha
    _ = 2 ^ (2 * (a / 2 - 1 + 1) + 1) := congrArg (fun n : ℕ => 2 ^ n) hae
    _ = 2 * 4 ^ (a / 2 - 1 + 1) := by rw [pow_succ, pow_mul]; norm_num; ring

private noncomputable def geom (k : ℕ) : ℝ := 1 - (1 / 4 : ℝ) ^ (k + 1)

private lemma geom_pos (k : ℕ) : 0 < geom k := by
  have h : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold geom
  rw [pow_succ]
  linarith

private lemma e1052_geom_le_one (k : ℕ) : geom k ≤ 1 := by
  unfold geom
  have h : 0 ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
  linarith

private lemma geom_tail (n : ℕ) :
    (47 / 48 : ℝ) + (1 / 48 : ℝ) * (1 / 4 : ℝ) ^ n ≤
      ∏ k ∈ Finset.range n, geom (k + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hg : geom (n + 2) = 1 - (1 / 4 : ℝ) ^ n / 64 := by
      unfold geom
      rw [show n + 2 + 1 = n + 3 by omega, pow_add]
      norm_num; ring
    have hmul := mul_le_mul_of_nonneg_right ih (geom_pos (n + 2)).le
    have ht : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
    have ht' : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsq := mul_nonneg ht (sub_nonneg.mpr ht')
    rw [hg] at hmul
    rw [pow_succ, hg]
    nlinarith only [hmul, hsq]

private lemma geom_range (n : ℕ) :
    (2115 / 3072 : ℝ) ≤ ∏ k ∈ Finset.range (n + 2), geom k := by
  rw [show n + 2 = (n + 1) + 1 by omega, Finset.prod_range_succ', Finset.prod_range_succ']
  change (2115 / 3072 : ℝ) ≤ (∏ k ∈ Finset.range n, geom (k + 2)) * geom 1 * geom 0
  have h0 : geom 0 = 3 / 4 := by norm_num [geom]
  have h1 : geom 1 = 15 / 16 := by norm_num [geom]
  rw [h0, h1]
  have ht : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  linarith [geom_tail n]

set_option maxHeartbeats 2000000 in
private lemma mersenne_product (M : Finset ℕ)
    (hM : ∀ p ∈ M, 3 < p ∧ p % 3 ≠ 2 ∧ ∃ k : ℕ, p + 1 = 2 * 4 ^ (k + 1)) :
    (∏ p ∈ M, wt p) ≤ (3072 / 2115 : ℝ) := by
  classical
  let k : ℕ → ℕ := fun p => if h : p ∈ M then Classical.choose (hM p h).2.2 else 0
  have hk : ∀ p ∈ M, p + 1 = 2 * 4 ^ (k p + 1) := by
    intro p hp
    simp only [k, dif_pos hp]
    exact Classical.choose_spec (hM p hp).2.2
  have hinj : Set.InjOn k (↑M : Set ℕ) := by
    intro p hp q hq heq
    change p ∈ M at hp
    change q ∈ M at hq
    have h1 := hk p hp
    have h2 := hk q hq
    rw [heq] at h1
    omega
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (M.image k)
  have hn' : M.image k ⊆ Finset.range (n + 2) := by
    intro x hx
    have h := Finset.mem_range.mp (hn hx)
    exact Finset.mem_range.mpr (by omega)
  have hgeom : (2115 / 3072 : ℝ) ≤ ∏ p ∈ M, geom (k p) := by
    calc
      (2115 / 3072 : ℝ) ≤ ∏ i ∈ Finset.range (n + 2), geom i := geom_range n
      _ ≤ ∏ i ∈ M.image k, geom i :=
        Finset.prod_le_prod_of_subset_of_le_one hn' (fun i _ => (geom_pos i).le)
          (fun i _ _ => e1052_geom_le_one i)
      _ = ∏ p ∈ M, geom (k p) := Finset.prod_image hinj
  have hpoint : ∀ p ∈ M, wt p * geom (k p) = 1 := by
    intro p hp
    have hpr : (3 : ℝ) < p := by exact_mod_cast (hM p hp).1
    have heq : (p : ℝ) + 1 = 2 * (4 : ℝ) ^ (k p + 1) := by exact_mod_cast hk p hp
    have hmul : (4 : ℝ) ^ (k p + 1) * (1 / 4 : ℝ) ^ (k p + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    have hmul' : ((p : ℝ) + 1) * (1 / 4 : ℝ) ^ (k p + 1) = 2 := by
      rw [heq, mul_assoc, hmul] <;> norm_num
    rw [wt_form p (hM p hp).1, if_neg (hM p hp).2.1, geom, div_mul_eq_mul_div]
    apply (div_eq_iff (by linarith : (p : ℝ) - 1 ≠ 0)).mpr
    nlinarith only [hmul']
  have hprod : (∏ p ∈ M, wt p) * (∏ p ∈ M, geom (k p)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hpoint
  have hnonneg : 0 ≤ ∏ p ∈ M, wt p :=
    Finset.prod_nonneg (fun p hp => wt_nonneg p (hM p hp).1)
  have h := mul_le_mul_of_nonneg_left hgeom hnonneg
  rw [hprod] at h
  linarith

private def cost (p : ℕ) : ℕ := if p = 17 then 2 else 1

private noncomputable def boost (p : ℕ) : ℝ :=
  if p = 11 then (8 / 7 : ℝ) / (23 / 22 : ℝ) else 1

private lemma cost_dvd (p : ℕ) (h3 : 3 ∣ p + 1) : 3 ^ cost p ∣ p + 1 := by
  by_cases h : p = 17
  · subst p
    norm_num [cost]
  · simpa [cost, h] using h3

set_option maxHeartbeats 2000000 in
private lemma three_point (p : ℕ) (hp : p.Prime) (hgt : 3 < p)
    (h5 : p ≠ 5) (h23 : p ≠ 23) (h3 : 3 ∣ p + 1) (h5d : ¬ 5 ∣ p + 1) :
    wt p ≤ boost p * (23 / 22 : ℝ) ^ cost p := by
  by_cases h11 : p = 11
  · subst p
    norm_num [wt, fac, pot, boost, cost]
  by_cases h17 : p = 17
  · subst p
    norm_num [wt, fac, pot, boost, cost]
  have hbig : 34 ≤ p := by
    by_contra h
    have hlt : p < 34 := by omega
    have hfinite : ∀ x : Fin 34, ¬ (x.val.Prime ∧ 3 < x.val ∧
        x.val ≠ 5 ∧ x.val ≠ 23 ∧ 3 ∣ x.val + 1 ∧ ¬ 5 ∣ x.val + 1 ∧
        x.val ≠ 11 ∧ x.val ≠ 17) := by decide
    exact hfinite ⟨p, hlt⟩ ⟨hp, hgt, h5, h23, h3, h5d, h11, h17⟩
  have hpmod : p % 3 = 2 := by omega
  have hR : (34 : ℝ) ≤ p := by exact_mod_cast hbig
  rw [wt_form p hgt, if_pos hpmod]
  simp only [boost, cost, if_neg h11, if_neg h17, pow_one, one_mul]
  apply (div_le_iff₀ (by linarith : 0 < 2 * (p : ℝ) - 1)).mpr
  linarith

private lemma pow_sum_dvd (T : Finset ℕ) (h : ∀ p ∈ T, 3 ^ cost p ∣ p + 1) :
    3 ^ (∑ p ∈ T, cost p) ∣ ∏ p ∈ T, (p + 1) := by
  classical
  have hh : (∏ p ∈ T, (3 : ℕ) ^ cost p) ∣ ∏ p ∈ T, (p + 1) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_dvd_mul (h a (Finset.mem_insert_self a s))
        (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
  rw [Finset.prod_pow_eq_pow_sum] at hh
  exact hh

private lemma boost_bound (T : Finset ℕ) :
    (∏ p ∈ T, boost p) ≤ (8 / 7 : ℝ) / (23 / 22 : ℝ) := by
  classical
  by_cases h : 11 ∈ T
  · have heq : (∏ p ∈ T, boost p) = boost 11 := by
      apply Finset.prod_eq_single_of_mem 11 h
      intro p hp hne
      simp [boost, hne]
    rw [heq]
    norm_num [boost]
  · have heq : (∏ p ∈ T, boost p) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have hne : p ≠ 11 := by rintro rfl; exact h hp
      simp [boost, hne]
    rw [heq]
    norm_num

set_option maxHeartbeats 2000000 in
private lemma three_product (T Q : Finset ℕ) (hsub : T ⊆ Q)
    (hT : ∀ p ∈ T, p.Prime ∧ 3 < p ∧ p ≠ 5 ∧ p ≠ 23 ∧ 3 ∣ p + 1 ∧ ¬ 5 ∣ p + 1)
    (h3 : ¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1)) :
    (∏ p ∈ T, wt p) ≤ (8 / 7 : ℝ) * (23 / 22 : ℝ) ^ 3 := by
  have hd := pow_sum_dvd T (fun p hp => cost_dvd p (hT p hp).2.2.2.2.1)
  have hbudget : (∑ p ∈ T, cost p) ≤ 4 := by
    by_contra h
    have hle : 5 ≤ ∑ p ∈ T, cost p := by omega
    exact h3 (dvd_trans (Nat.pow_dvd_pow 3 hle)
      (dvd_trans hd (Finset.prod_dvd_prod_of_subset T Q (fun p => p + 1) hsub)))
  have hpow : (23 / 22 : ℝ) ^ (∑ p ∈ T, cost p) ≤ (23 / 22 : ℝ) ^ 4 :=
    pow_le_pow_right₀ (by norm_num) hbudget
  calc
    (∏ p ∈ T, wt p) ≤ ∏ p ∈ T, boost p * (23 / 22 : ℝ) ^ cost p := by
      apply Finset.prod_le_prod
      · exact fun p hp => wt_nonneg p (hT p hp).2.1
      · intro p hp
        obtain ⟨hp', hgt, h5, h23, h3', h5d⟩ := hT p hp
        exact three_point p hp' hgt h5 h23 h3' h5d
    _ = (∏ p ∈ T, boost p) * (23 / 22 : ℝ) ^ (∑ p ∈ T, cost p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ ((8 / 7 : ℝ) / (23 / 22 : ℝ)) * (23 / 22 : ℝ) ^ 4 :=
      mul_le_mul (boost_bound T) hpow (by positivity) (by norm_num)
    _ = (8 / 7 : ℝ) * (23 / 22 : ℝ) ^ 3 := by norm_num

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R3.H2 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R3.H2
  intro Q h5 hQ hcl hsq h3 hlow _
  have hp : ∀ p ∈ Q, p.Prime := fun p h => (hQ p h).1
  have hgt : ∀ p ∈ Q, 3 < p := fun p h => (hQ p h).2.1
  let L := roots Q
  have hLQ : ∀ p ∈ L, p ∈ Q := fun p h => ((roots_spec Q p).mp h).1
  have hroot : ∀ p ∈ L, ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2 ∨ l = 3 := by
    intro p hL l hl hd
    rcases hcl p (hLQ p hL) l hl hd with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (((roots_spec Q p).mp hL).2 ⟨l, h, hd⟩).elim
  let T := L.filter (fun p => 3 ∣ p + 1)
  let M := L.filter (fun p => ¬ 3 ∣ p + 1)
  have hTQ : T ⊆ Q := fun p h => hLQ p (Finset.mem_filter.mp h).1
  have hT : ∀ p ∈ T, p.Prime ∧ 3 < p ∧ p ≠ 5 ∧ p ≠ 23 ∧ 3 ∣ p + 1 ∧ ¬ 5 ∣ p + 1 := by
    intro p h
    have hL := (Finset.mem_filter.mp h).1
    have hq := hTQ h
    refine ⟨hp p hq, hgt p hq, ?_, ?_, (Finset.mem_filter.mp h).2, ?_⟩
    · rintro rfl; exact h5 hq
    · rintro rfl; exact (hQ 23 hq).2.2 (by simp)
    · intro hd
      rcases hroot p hL 5 (by decide) hd with he | he <;> omega
  have hM : ∀ p ∈ M, 3 < p ∧ p % 3 ≠ 2 ∧ ∃ k : ℕ, p + 1 = 2 * 4 ^ (k + 1) := by
    intro p h
    have hL := (Finset.mem_filter.mp h).1
    have hq := hLQ p hL
    have hnot := (Finset.mem_filter.mp h).2
    refine ⟨hgt p hq, ?_, mersenne_form p (hp p hq) (hgt p hq) hnot (hroot p hL)⟩
    intro he
    exact hnot (by omega)
  have hmb := mersenne_product M hM
  have htb := three_product T Q hTQ hT h3
  have hsplit : (∏ p ∈ T, wt p) * (∏ p ∈ M, wt p) = ∏ p ∈ L, wt p := by
    exact Finset.prod_filter_mul_prod_filter_not L (fun p => 3 ∣ p + 1) wt
  have hmnonneg : 0 ≤ ∏ p ∈ M, wt p :=
    Finset.prod_nonneg (fun p h => wt_nonneg p (hM p h).1)
  have hbound : (∏ p ∈ Q, fac p) ≤ (12459008 / 6568485 : ℝ) := by
    calc
      (∏ p ∈ Q, fac p) ≤ ∏ p ∈ L, wt p := reduce_to_roots Q hp hgt hsq
      _ = (∏ p ∈ T, wt p) * (∏ p ∈ M, wt p) := hsplit.symm
      _ ≤ ((8 / 7 : ℝ) * (23 / 22 : ℝ) ^ 3) * (3072 / 2115 : ℝ) :=
        mul_le_mul htb hmb hmnonneg (by norm_num)
      _ = (12459008 / 6568485 : ℝ) := by norm_num
  let D : ℝ := ∏ p ∈ Q, (p : ℝ)
  let A : ℝ := ∏ p ∈ Q, ((p : ℝ) + 1)
  have hD : 0 < D := Finset.prod_pos (fun p h => by exact_mod_cast (hp p h).pos)
  have heq : (∏ p ∈ Q, fac p) = A / D := by
    dsimp [fac, A, D]
    rw [Finset.prod_div_distrib]
  rw [heq] at hbound
  have hupper := (div_le_iff₀ hD).mp hbound
  have hlower : (2 : ℝ) ^ 121 * 243 * D ≤ ((2 : ℝ) ^ 120 + 1) * 256 * A := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hlow
    simpa only [D, A, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod,
      Nat.cast_ofNat, Nat.cast_one] using hc
  norm_num at hlower hupper
  linarith only [hlower, hupper, hD]
