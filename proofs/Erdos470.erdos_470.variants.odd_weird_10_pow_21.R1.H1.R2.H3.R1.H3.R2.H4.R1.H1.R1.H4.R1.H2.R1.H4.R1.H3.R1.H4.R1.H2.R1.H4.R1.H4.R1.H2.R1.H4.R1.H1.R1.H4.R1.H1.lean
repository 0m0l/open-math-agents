import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1

namespace Erdos470Step1087

/- ### Part 1: Divisor-sum helpers -/

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sum_divisors_prime_eq {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ p.divisors, d = p + 1 := by
  have h : ∑ d ∈ (p ^ 1).divisors, d = ∑ i ∈ Finset.range (1 + 1), p ^ i :=
    Nat.sum_divisors_prime_pow hp
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  linarith

private lemma sum_divisors_26325 : ∑ d ∈ (26325 : ℕ).divisors, d = 52514 := by
  have h3 : ∑ d ∈ (3 ^ 4 : ℕ).divisors, d = 121 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_three]
    norm_num [Finset.sum_range_succ]
  have h5 : ∑ d ∈ (5 ^ 2 : ℕ).divisors, d = 31 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_five]
    norm_num [Finset.sum_range_succ]
  have h13 : ∑ d ∈ (13 : ℕ).divisors, d = 14 :=
    sum_divisors_prime_eq (by decide : Nat.Prime 13)
  have hc1 : Nat.Coprime (3 ^ 4) (5 ^ 2) := by decide
  have hc2 : Nat.Coprime (3 ^ 4 * 5 ^ 2) 13 := by decide
  rw [show (26325 : ℕ) = (3 ^ 4 * 5 ^ 2) * 13 by norm_num]
  rw [sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1, h3, h5, h13]

private lemma not_dvd_26325 {q : ℕ} (hq : q.Prime) (hgt : 13 < q) : ¬ q ∣ 26325 := by
  intro hdvd
  rw [show (26325 : ℕ) = (3 ^ 4 * 5 ^ 2) * 13 by norm_num] at hdvd
  rcases hq.dvd_mul.mp hdvd with h | h
  · rcases hq.dvd_mul.mp h with h3 | h5
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp (hq.dvd_of_dvd_pow h5)
      omega
  · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13)).mp h
    omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

/- ### Part 2: Verified divisor subset-sum coverage of `26325` -/

private def Covers (S : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pickSub : List ℕ → ℕ → Option (List ℕ)
  | [], t => if t == 0 then some [] else none
  | x :: xs, t =>
    if x ≤ t then
      match pickSub xs (t - x) with
      | some ys => some (x :: ys)
      | none => pickSub xs t
    else pickSub xs t

private lemma pickSub_sound : ∀ (xs : List ℕ) (t : ℕ) (ys : List ℕ),
    pickSub xs t = some ys → ys.Sublist xs ∧ ys.sum = t
  | [], t, ys, h => by
    simp only [pickSub] at h
    split_ifs at h with ht
    simp only [Option.some.injEq] at h
    subst h
    have ht0 : t = 0 := by simpa using ht
    exact ⟨List.Sublist.refl [], ht0.symm⟩
  | x :: xs, t, ys, h => by
    simp only [pickSub] at h
    split_ifs at h with hxt
    · cases hrec : pickSub xs (t - x) with
      | some zs =>
        rw [hrec] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hsub, hsum⟩ := pickSub_sound xs (t - x) zs hrec
        exact ⟨List.Sublist.cons_cons x hsub, by simp only [List.sum_cons]; omega⟩
      | none =>
        rw [hrec] at h
        obtain ⟨hsub, hsum⟩ := pickSub_sound xs t ys h
        exact ⟨List.Sublist.cons x hsub, hsum⟩
    · obtain ⟨hsub, hsum⟩ := pickSub_sound xs t ys h
      exact ⟨List.Sublist.cons x hsub, hsum⟩

private def checkRange (xs : List ℕ) (lo steps : ℕ) : Bool :=
  match steps with
  | 0 => true
  | k + 1 => (pickSub xs lo).isSome && checkRange xs (lo + 1) k

private lemma checkRange_sound (xs : List ℕ) : ∀ (steps lo : ℕ),
    checkRange xs lo steps = true →
    ∀ t, lo ≤ t → t < lo + steps → (pickSub xs t).isSome = true
  | 0, _, _, _, ht1, ht2 => by omega
  | k + 1, lo, h, t, ht1, ht2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
    · exact h.1
    · exact checkRange_sound xs k (lo + 1) h.2 t hlt (by omega)

private def base7 : List ℕ := [25, 15, 13, 9, 5, 3, 1]

private def rest22 : List ℕ :=
  [27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585, 675, 975, 1053,
   1755, 2025, 2925, 5265, 8775]

private lemma base7_check : checkRange base7 12 48 = true := by decide

private lemma base7_nodup : base7.Nodup := by decide

private lemma base7_covers : Covers base7.toFinset 12 59 := by
  intro t ht1 ht2
  have hsome : (pickSub base7 t).isSome = true :=
    checkRange_sound base7 48 12 base7_check t ht1 (by omega)
  obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hsub, hsum⟩ := pickSub_sound base7 t ys hys
  have hnd : ys.Nodup := hsub.nodup base7_nodup
  refine ⟨ys.toFinset, ?_, ?_⟩
  · intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact hsub.subset hx
  · rw [List.sum_toFinset _ hnd]
    simpa using hsum

private lemma covers_insert {S : Finset ℕ} {lo hi x : ℕ}
    (hcov : Covers S lo hi) (hx : x ∉ S) (hstep : lo + x ≤ hi + 1) :
    Covers (insert x S) lo (hi + x) := by
  intro t ht1 ht2
  by_cases hle : t ≤ hi
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 hle
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · obtain ⟨T, hT, hs⟩ := hcov (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]
    omega

private def foldCheck (lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (lo + d ≤ hi + 1) && foldCheck lo (hi + d) ds

private lemma foldCheck_covers : ∀ (ds : List ℕ) (S : Finset ℕ) (lo hi : ℕ),
    Covers S lo hi → foldCheck lo hi ds = true →
    (∀ d ∈ ds, d ∉ S) → ds.Nodup →
    Covers (S ∪ ds.toFinset) lo (hi + ds.sum)
  | [], S, lo, hi, hcov, _, _, _ => by
    simpa using hcov
  | d :: ds, S, lo, hi, hcov, hchk, hnot, hnd => by
    simp only [foldCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hd_nd, hds_nd⟩ := List.nodup_cons.mp hnd
    have hd_not : d ∉ S := hnot d (List.mem_cons_self ..)
    have hcov1 : Covers (insert d S) lo (hi + d) := covers_insert hcov hd_not hchk.1
    have hnot1 : ∀ x ∈ ds, x ∉ insert d S := by
      intro x hx hxmem
      rcases Finset.mem_insert.mp hxmem with rfl | hxS
      · exact hd_nd hx
      · exact hnot x (List.mem_cons_of_mem _ hx) hxS
    have ih := foldCheck_covers ds (insert d S) lo (hi + d) hcov1 hchk.2 hnot1 hds_nd
    have hset : S ∪ (d :: ds).toFinset = insert d S ∪ ds.toFinset := by
      ext y
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
      tauto
    rw [hset, List.sum_cons, ← Nat.add_assoc]
    exact ih

private def S0 : Finset ℕ := base7.toFinset ∪ rest22.toFinset

private lemma all29_nodup : (base7 ++ rest22).Nodup := by decide

private lemma all29_dvd_lt : ∀ d ∈ base7 ++ rest22, d ∣ 26325 ∧ d < 26325 := by decide

private lemma rest22_fold_ok : foldCheck 12 59 rest22 = true := by decide

private lemma S0_dvd_lt : ∀ d ∈ S0, d ∣ 26325 ∧ d < 26325 := by
  intro d hd
  simp only [S0, Finset.mem_union, List.mem_toFinset] at hd
  exact all29_dvd_lt d (List.mem_append.mpr hd)

private lemma S0_covers : Covers S0 12 26177 := by
  have hnd := List.nodup_append.mp all29_nodup
  have hsum : 59 + rest22.sum = 26177 := by decide
  have hcov := foldCheck_covers rest22 base7.toFinset 12 59 base7_covers rest22_fold_ok
    (fun d hd hmem => hnd.2.2 d (List.mem_toFinset.mp hmem) d hd rfl) hnd.2.1
  rwa [hsum] at hcov

private lemma S0_cov6 : ∃ T ⊆ S0, ∑ d ∈ T, d = 6 := by
  refine ⟨({1, 5} : Finset ℕ), ?_, by decide⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [S0, base7]

private lemma S0_cov10 : ∃ T ⊆ S0, ∑ d ∈ T, d = 10 := by
  refine ⟨({1, 9} : Finset ℕ), ?_, by decide⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [S0, base7]

/- ### Part 3: Multiplicative interval extension -/

private lemma covers_mul_prime {S : Finset ℕ} {M B q : ℕ}
    (hS : ∀ d ∈ S, d ∣ M ∧ d < M)
    (hcov : Covers S 12 B)
    (hq : q.Prime) (hnd : ¬ q ∣ M) (hqB : 12 * q + 11 ≤ B) :
    let S' := S ∪ S.image (· * q)
    (∀ d ∈ S', d ∣ M * q ∧ d < M * q) ∧ S ⊆ S' ∧ Covers S' 12 (B * (q + 1)) := by
  intro S'
  have hq_pos : 0 < q := hq.pos
  have hq2 : 2 ≤ q := hq.two_le
  have hS' : ∀ d ∈ S', d ∣ M * q ∧ d < M * q := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdS | hdIm
    · obtain ⟨hdvd, hlt⟩ := hS d hdS
      exact ⟨dvd_mul_of_dvd_left hdvd q, lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right M hq_pos)⟩
    · obtain ⟨d0, hd0, rfl⟩ := Finset.mem_image.mp hdIm
      obtain ⟨hdvd, hlt⟩ := hS d0 hd0
      exact ⟨Nat.mul_dvd_mul_right hdvd q, Nat.mul_lt_mul_of_pos_right hlt hq_pos⟩
  have hdisj : Disjoint S (S.image (· * q)) := by
    rw [Finset.disjoint_left]
    intro x hxS hxIm
    obtain ⟨d0, _, rfl⟩ := Finset.mem_image.mp hxIm
    exact hnd (dvd_trans ⟨d0, by ring⟩ (hS (d0 * q) hxS).1)
  refine ⟨hS', Finset.subset_union_left, ?_⟩
  intro t ht1 ht2
  by_cases hle : t ≤ B
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 hle
    exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
  · let a : ℕ := min B ((t - 12) / q)
    let b : ℕ := t - a * q
    have ha1 : 12 ≤ a := by
      refine le_min (by omega) ?_
      rw [Nat.le_div_iff_mul_le hq_pos]
      omega
    have ha2 : a ≤ B := min_le_left _ _
    have h_aq : a * q + 12 ≤ t := by
      by_cases hdiv : (t - 12) / q ≤ B
      · have ha_eq : a = (t - 12) / q := min_eq_right hdiv
        rw [ha_eq]
        have hdm := Nat.div_mul_le_self (t - 12) q
        omega
      · have ha_eq : a = B := min_eq_left (by omega)
        rw [ha_eq]
        have hdiv_ge : B + 1 ≤ (t - 12) / q := by omega
        rw [Nat.le_div_iff_mul_le hq_pos] at hdiv_ge
        have hmul : (B + 1) * q = B * q + q := by ring
        omega
    have hb1 : 12 ≤ b := by dsimp only [b]; omega
    have hb2 : b ≤ B := by
      dsimp only [b]
      by_cases hdiv : (t - 12) / q ≤ B
      · have ha_eq : a = (t - 12) / q := min_eq_right hdiv
        rw [ha_eq]
        have hlt := Nat.lt_mul_div_succ (t - 12) hq_pos
        have hq_le : q ≤ 12 * q := Nat.le_mul_of_pos_left q (by decide)
        have hmul : q * ((t - 12) / q + 1) = (t - 12) / q * q + q := by ring
        omega
      · have ha_eq : a = B := min_eq_left (by omega)
        rw [ha_eq]
        have hmul : B * (q + 1) = B * q + B := by ring
        omega
    obtain ⟨T1, hT1, hs1⟩ := hcov a ha1 ha2
    obtain ⟨T2, hT2, hs2⟩ := hcov b hb1 hb2
    have hdisjT : Disjoint T2 (T1.image (· * q)) :=
      hdisj.mono hT2 (Finset.image_subset_image hT1)
    refine ⟨T2 ∪ T1.image (· * q), ?_, ?_⟩
    · exact Finset.union_subset (hT2.trans Finset.subset_union_left)
        ((Finset.image_subset_image hT1).trans Finset.subset_union_right)
    · rw [Finset.sum_union hdisjT, Finset.sum_image, ← Finset.sum_mul, hs1, hs2]
      · omega
      · intro x _ y _ hxy
        exact Nat.eq_of_mul_eq_mul_right hq_pos hxy

/- ### Part 4: Core proof for `p0 = 1087` -/

private lemma core {e0 q1 f1 q2 f2 q3 f3 q4 f4 : ℕ}
    (he0 : 1 ≤ e0) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3) (hf4 : 1 ≤ f4)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h1089 : 1089 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (hn : 26325 * 1087 ^ e0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 < 10 ^ 21)
    (hW : (26325 * 1087 ^ e0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).Weird) : False := by
  have hp0 : Nat.Prime 1087 := by norm_num
  have h1087_1 : (1087 : ℕ) ≤ 1087 ^ e0 := Nat.le_self_pow (by omega) 1087
  have hq1_1 : q1 ≤ q1 ^ f1 := Nat.le_self_pow (by omega) q1
  have hq2_1 : q2 ≤ q2 ^ f2 := Nat.le_self_pow (by omega) q2
  have hq3_1 : q3 ≤ q3 ^ f3 := Nat.le_self_pow (by omega) q3
  have hq4_1 : q4 ≤ q4 ^ f4 := Nat.le_self_pow (by omega) q4
  have hq1_lb : 1089 ≤ q1 ^ f1 := le_trans h1089 hq1_1
  have hq2_lb : 1091 ≤ q2 ^ f2 := le_trans (by omega) hq2_1
  have hq3_lb : 1093 ≤ q3 ^ f3 := le_trans (by omega) hq3_1
  have hq4_lb : 1095 ≤ q4 ^ f4 := le_trans (by omega) hq4_1
  have he0_eq : e0 = 1 := by
    by_contra hne
    have hge2 : 2 ≤ e0 := by omega
    have hp2 : 1087 ^ 2 ≤ 1087 ^ e0 := Nat.pow_le_pow_right (by omega) hge2
    have hbig : 26325 * 1087 ^ 2 * 1089 * 1091 * 1093 * 1095 ≤
        26325 * 1087 ^ e0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
      have m1 := Nat.mul_le_mul_left 26325 hp2
      have m2 := Nat.mul_le_mul m1 hq1_lb
      have m3 := Nat.mul_le_mul m2 hq2_lb
      have m4 := Nat.mul_le_mul m3 hq3_lb
      exact Nat.mul_le_mul m4 hq4_lb
    have h1021 : (10 : ℕ) ^ 21 ≤ 26325 * 1087 ^ 2 * 1089 * 1091 * 1093 * 1095 := by norm_num
    omega
  have hf_all_1 : f1 = 1 ∧ f2 = 1 ∧ f3 = 1 ∧ f4 = 1 := by
    have hkill : ∀ q f (hq_ge : 1089 ≤ q) (hf_ge : 2 ≤ f),
        1089 * q ≤ q ^ f := by
      intro q f hq_ge hf_ge
      calc 1089 * q ≤ q * q := Nat.mul_le_mul_right q hq_ge
        _ = q ^ 2 := by ring
        _ ≤ q ^ f := Nat.pow_le_pow_right (by omega) hf_ge
    have hbase : (10 : ℕ) ^ 21 ≤ 26325 * 1087 * 1089 * (1089 * 1091 * 1093 * 1095) := by norm_num
    rw [he0_eq, pow_one] at hn
    have no_f1 : f1 = 1 := by
      by_contra hne
      have hge := hkill q1 f1 h1089 (by omega)
      have h1 : 1089 * 1089 ≤ q1 ^ f1 := le_trans (Nat.mul_le_mul_left 1089 h1089) hge
      have hbig : 26325 * 1087 * (1089 * 1089) * 1091 * 1093 * 1095 ≤
          26325 * 1087 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
        have m1 := Nat.mul_le_mul_left (26325 * 1087) h1
        have m2 := Nat.mul_le_mul m1 hq2_lb
        have m3 := Nat.mul_le_mul m2 hq3_lb
        exact Nat.mul_le_mul m3 hq4_lb
      omega
    have no_f2 : f2 = 1 := by
      by_contra hne
      have hge := hkill q2 f2 (by omega) (by omega)
      have h2 : 1089 * 1091 ≤ q2 ^ f2 := le_trans (Nat.mul_le_mul_left 1089 (by omega)) hge
      have hbig : 26325 * 1087 * 1089 * (1089 * 1091) * 1093 * 1095 ≤
          26325 * 1087 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
        have m1 := Nat.mul_le_mul_left (26325 * 1087) hq1_lb
        have m2 := Nat.mul_le_mul m1 h2
        have m3 := Nat.mul_le_mul m2 hq3_lb
        exact Nat.mul_le_mul m3 hq4_lb
      omega
    have no_f3 : f3 = 1 := by
      by_contra hne
      have hge := hkill q3 f3 (by omega) (by omega)
      have h3 : 1089 * 1093 ≤ q3 ^ f3 := le_trans (Nat.mul_le_mul_left 1089 (by omega)) hge
      have hbig : 26325 * 1087 * 1089 * 1091 * (1089 * 1093) * 1095 ≤
          26325 * 1087 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
        have m1 := Nat.mul_le_mul_left (26325 * 1087) hq1_lb
        have m2 := Nat.mul_le_mul m1 hq2_lb
        have m3 := Nat.mul_le_mul m2 h3
        exact Nat.mul_le_mul m3 hq4_lb
      omega
    have no_f4 : f4 = 1 := by
      by_contra hne
      have hge := hkill q4 f4 (by omega) (by omega)
      have h4 : 1089 * 1095 ≤ q4 ^ f4 := le_trans (Nat.mul_le_mul_left 1089 (by omega)) hge
      have hbig : 26325 * 1087 * 1089 * 1091 * 1093 * (1089 * 1095) ≤
          26325 * 1087 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
        have m1 := Nat.mul_le_mul_left (26325 * 1087) hq1_lb
        have m2 := Nat.mul_le_mul m1 hq2_lb
        have m3 := Nat.mul_le_mul m2 hq3_lb
        exact Nat.mul_le_mul m3 h4
      omega
    exact ⟨no_f1, no_f2, no_f3, no_f4⟩
  rcases hf_all_1 with ⟨rfl, rfl, rfl, rfl⟩
  subst he0_eq
  simp only [pow_one] at hn hW
  set n : ℕ := 26325 * 1087 * q1 * q2 * q3 * q4
  have hm1_pos : 0 < 26325 * 1087 := by decide
  have hm2_pos : 0 < 26325 * 1087 * q1 := Nat.mul_pos hm1_pos hq1.pos
  have hm3_pos : 0 < 26325 * 1087 * q1 * q2 := Nat.mul_pos hm2_pos hq2.pos
  have hm4_pos : 0 < 26325 * 1087 * q1 * q2 * q3 := Nat.mul_pos hm3_pos hq3.pos
  have hn_pos : 0 < n := Nat.mul_pos hm4_pos hq4.pos
  have hq4_ub : q4 ≤ 26910 := by
    by_contra hgt
    have hq4_ge : 26911 ≤ q4 := by omega
    have hbig : 26325 * 1087 * 1089 * 1091 * 1093 * 26911 ≤ n := by
      have m1 : 26325 * 1087 * 1089 ≤ 26325 * 1087 * q1 := Nat.mul_le_mul_left _ h1089
      have m2 : 26325 * 1087 * 1089 * 1091 ≤ 26325 * 1087 * q1 * q2 :=
        Nat.mul_le_mul m1 (by omega)
      have m3 : 26325 * 1087 * 1089 * 1091 * 1093 ≤ 26325 * 1087 * q1 * q2 * q3 :=
        Nat.mul_le_mul m2 (by omega)
      exact Nat.mul_le_mul m3 hq4_ge
    have h1021 : (10 : ℕ) ^ 21 ≤ 26325 * 1087 * 1089 * 1091 * 1093 * 26911 := by norm_num
    omega
  have hnd0 : ¬ 1087 ∣ 26325 := not_dvd_26325 hp0 (by norm_num)
  have hnd1 : ¬ q1 ∣ 26325 * 1087 := by
    intro hd
    rcases hq1.dvd_mul.mp hd with h | h
    · exact not_dvd_26325 hq1 (by omega) h
    · have := (Nat.prime_dvd_prime_iff_eq hq1 hp0).mp h; omega
  have hnd2 : ¬ q2 ∣ 26325 * 1087 * q1 := by
    intro hd
    rcases hq2.dvd_mul.mp hd with h | h
    · rcases hq2.dvd_mul.mp h with h26 | h0
      · exact not_dvd_26325 hq2 (by omega) h26
      · have := (Nat.prime_dvd_prime_iff_eq hq2 hp0).mp h0; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq2 hq1).mp h; omega
  have hnd3 : ¬ q3 ∣ 26325 * 1087 * q1 * q2 := by
    intro hd
    rcases hq3.dvd_mul.mp hd with h | h
    · rcases hq3.dvd_mul.mp h with h1 | hq1d
      · rcases hq3.dvd_mul.mp h1 with h26 | h0
        · exact not_dvd_26325 hq3 (by omega) h26
        · have := (Nat.prime_dvd_prime_iff_eq hq3 hp0).mp h0; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq3 hq1).mp hq1d; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq3 hq2).mp h; omega
  have hnd4 : ¬ q4 ∣ 26325 * 1087 * q1 * q2 * q3 := by
    intro hd
    rcases hq4.dvd_mul.mp hd with h | h
    · rcases hq4.dvd_mul.mp h with h1 | hq2d
      · rcases hq4.dvd_mul.mp h1 with h2 | hq1d
        · rcases hq4.dvd_mul.mp h2 with h26 | h0
          · exact not_dvd_26325 hq4 (by omega) h26
          · have := (Nat.prime_dvd_prime_iff_eq hq4 hp0).mp h0; omega
        · have := (Nat.prime_dvd_prime_iff_eq hq4 hq1).mp hq1d; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq4 hq2).mp hq2d; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq4 hq3).mp h; omega
  have hc0 : Nat.Coprime 26325 1087 := (hp0.coprime_iff_not_dvd.mpr hnd0).symm
  have hc1 : Nat.Coprime (26325 * 1087) q1 := (hq1.coprime_iff_not_dvd.mpr hnd1).symm
  have hc2 : Nat.Coprime (26325 * 1087 * q1) q2 := (hq2.coprime_iff_not_dvd.mpr hnd2).symm
  have hc3 : Nat.Coprime (26325 * 1087 * q1 * q2) q3 := (hq3.coprime_iff_not_dvd.mpr hnd3).symm
  have hc4 : Nat.Coprime (26325 * 1087 * q1 * q2 * q3) q4 := (hq4.coprime_iff_not_dvd.mpr hnd4).symm
  have hS_eq : ∑ d ∈ n.divisors, d =
      52514 * 1088 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime hc4, sum_divisors_mul_coprime hc3,
      sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1,
      sum_divisors_mul_coprime hc0, sum_divisors_26325,
      sum_divisors_prime_eq hp0, sum_divisors_prime_eq hq1,
      sum_divisors_prime_eq hq2, sum_divisors_prime_eq hq3,
      sum_divisors_prime_eq hq4]
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := by omega
  set e : ℕ := (∑ d ∈ n.divisors, d) - 2 * n
  have he_pos : 0 < e := by omega
  have hn_odd : Odd n := by
    have ho1 : Odd q1 := (hq1.eq_two_or_odd'.resolve_left (by omega))
    have ho2 : Odd q2 := (hq2.eq_two_or_odd'.resolve_left (by omega))
    have ho3 : Odd q3 := (hq3.eq_two_or_odd'.resolve_left (by omega))
    have ho4 : Odd q4 := (hq4.eq_two_or_odd'.resolve_left (by omega))
    exact ((((((by decide : Odd (26325 : ℕ)).mul (by decide : Odd (1087 : ℕ))).mul ho1).mul ho2).mul ho3).mul ho4)
  have he_mod4 : e % 4 = 2 := by
    have hsig4 : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hS_eq]
      exact ⟨14283808 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1), by ring⟩
    obtain ⟨m, hm⟩ := hsig4
    obtain ⟨k, hk⟩ := hn_odd
    have h2n : 2 * n = 4 * k + 2 := by omega
    have hdiff : e = 4 * m - (4 * k + 2) := by omega
    omega
  have he_mod3 : e % 3 ≠ 2 := by
    have h3n : 3 ∣ 2 * n := ⟨2 * 8775 * 1087 * q1 * q2 * q3 * q4, by dsimp only [n]; ring⟩
    have hmod3 : ∀ q : ℕ, q.Prime → 3 < q → (q + 1) % 3 = 0 ∨ (q + 1) % 3 = 2 := by
      intro q hq hgt
      have hnd3 : q % 3 ≠ 0 := by
        intro h0
        have hd3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd3
        omega
      omega
    have hm1 := hmod3 q1 hq1 (by omega)
    have hm2 := hmod3 q2 hq2 (by omega)
    have hm3 := hmod3 q3 hq3 (by omega)
    have hm4 := hmod3 q4 hq4 (by omega)
    have hprod3 : ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) % 3 ≠ 2 := by
      rw [Nat.mul_mod, Nat.mul_mod ((q1 + 1) * (q2 + 1)) (q3 + 1),
        Nat.mul_mod (q1 + 1) (q2 + 1)]
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;>
        rcases hm3 with h3 | h3 <;> rcases hm4 with h4 | h4 <;>
        simp [h1, h2, h3, h4]
    have hsig3 : (∑ d ∈ n.divisors, d) % 3 ≠ 2 := by
      rw [hS_eq, show 52514 * 1088 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        57135232 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) by ring]
      rw [Nat.mul_mod]
      have hc : (57135232 : ℕ) % 3 = 1 := by decide
      rw [hc, Nat.one_mul, Nat.mod_mod]
      exact hprod3
    obtain ⟨t, ht⟩ := h3n
    omega
  obtain ⟨hS1_dvd, hS0_1, hcov1⟩ := covers_mul_prime S0_dvd_lt S0_covers hp0 hnd0 (by decide)
  set S1 := S0 ∪ S0.image (· * 1087)
  have hq_le_B1 : ∀ q : ℕ, q ≤ 26910 → 12 * q + 11 ≤ 26177 * (1087 + 1) := by omega
  have hB1 : 12 * q1 + 11 ≤ 26177 * (1087 + 1) := hq_le_B1 q1 (by omega)
  obtain ⟨hS2_dvd, hS1_2, hcov2⟩ := covers_mul_prime hS1_dvd hcov1 hq1 hnd1 hB1
  set S2 := S1 ∪ S1.image (· * q1)
  have hB2_base : 26177 * (1087 + 1) ≤ 26177 * (1087 + 1) * (q1 + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos q1)
  have hB2 : 12 * q2 + 11 ≤ 26177 * (1087 + 1) * (q1 + 1) :=
    le_trans (hq_le_B1 q2 (by omega)) hB2_base
  obtain ⟨hS3_dvd, hS2_3, hcov3⟩ := covers_mul_prime hS2_dvd hcov2 hq2 hnd2 hB2
  set S3 := S2 ∪ S2.image (· * q2)
  have hB3_base : 26177 * (1087 + 1) ≤ 26177 * (1087 + 1) * (q1 + 1) * (q2 + 1) :=
    le_trans hB2_base (Nat.le_mul_of_pos_right _ (Nat.succ_pos q2))
  have hB3 : 12 * q3 + 11 ≤ 26177 * (1087 + 1) * (q1 + 1) * (q2 + 1) :=
    le_trans (hq_le_B1 q3 (by omega)) hB3_base
  obtain ⟨hS4_dvd, hS3_4, hcov4⟩ := covers_mul_prime hS3_dvd hcov3 hq3 hnd3 hB3
  set S4 := S3 ∪ S3.image (· * q3)
  have hB4_base : 26177 * (1087 + 1) ≤ 26177 * (1087 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
    le_trans hB3_base (Nat.le_mul_of_pos_right _ (Nat.succ_pos q3))
  have hB4 : 12 * q4 + 11 ≤ 26177 * (1087 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
    le_trans (hq_le_B1 q4 hq4_ub) hB4_base
  obtain ⟨hS5_dvd, hS4_5, hcov5⟩ := covers_mul_prime hS4_dvd hcov4 hq4 hnd4 hB4
  set S5 := S4 ∪ S4.image (· * q4)
  have hS5_prop : S5 ⊆ n.properDivisors := by
    intro d hd
    rw [Nat.mem_properDivisors]
    exact hS5_dvd d hd
  have hS0_5 : S0 ⊆ S5 := hS0_1.trans (hS1_2.trans (hS2_3.trans (hS3_4.trans hS4_5)))
  by_cases he12 : e < 12
  · have h610 : e = 6 ∨ e = 10 := by omega
    rcases h610 with he6 | he10
    · obtain ⟨T, hT, hsum⟩ := S0_cov6
      exact hW.2 (pseudoperfect_of_complement hn_pos hAb (hT.trans (hS0_5.trans hS5_prop))
        (by rw [hsum, ← he6]))
    · obtain ⟨T, hT, hsum⟩ := S0_cov10
      exact hW.2 (pseudoperfect_of_complement hn_pos hAb (hT.trans (hS0_5.trans hS5_prop))
        (by rw [hsum, ← he10]))
  · have he_ub : e ≤ 26177 * (1087 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
      set P : ℕ := 1088 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)
      set Q : ℕ := 1087 * q1 * q2 * q3 * q4
      have hcross : ∀ a b : ℕ, a ≤ b → (b + 1) * a ≤ b * (a + 1) := fun a b h => by nlinarith
      have h1 : (q1 + 1) * 1089 ≤ q1 * 1090 := hcross 1089 q1 h1089
      have h2 : (q2 + 1) * 1091 ≤ q2 * 1092 := hcross 1091 q2 (by omega)
      have h3 : (q3 + 1) * 1093 ≤ q3 * 1094 := hcross 1093 q3 (by omega)
      have h4 : (q4 + 1) * 1095 ≤ q4 * 1096 := hcross 1095 q4 (by omega)
      have hPQ : P * (1087 * 1089 * 1091 * 1093 * 1095) ≤
          Q * (1088 * 1090 * 1092 * 1094 * 1096) := by
        have m0 : 1088 * 1087 ≤ 1087 * 1088 := by decide
        have m1 := Nat.mul_le_mul m0 h1
        have m2 := Nat.mul_le_mul m1 h2
        have m3 := Nat.mul_le_mul m2 h3
        have m4 := Nat.mul_le_mul m3 h4
        calc P * (1087 * 1089 * 1091 * 1093 * 1095)
            = 1088 * 1087 * ((q1 + 1) * 1089) * ((q2 + 1) * 1091) *
                ((q3 + 1) * 1093) * ((q4 + 1) * 1095) := by ring
          _ ≤ 1087 * 1088 * (q1 * 1090) * (q2 * 1092) * (q3 * 1094) * (q4 * 1096) := m4
          _ = Q * (1088 * 1090 * 1092 * 1094 * 1096) := by ring
      set DEN : ℕ := 1088 * 1090 * 1092 * 1094 * 1096
      set NUM : ℕ := 1087 * 1089 * 1091 * 1093 * 1095
      have hDEN_pos : 0 < DEN := by norm_num [DEN]
      have hconst : 52514 * DEN ≤ 52650 * NUM + 26177 * DEN := by norm_num [DEN, NUM]
      have he_eq : e = 52514 * P - 52650 * Q := by
        dsimp only [e, P, Q, n]
        rw [hS_eq]
        have hlhs : 52514 * 1088 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
            52514 * (1088 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by ring
        have hrhs : 2 * (26325 * 1087 * q1 * q2 * q3 * q4) =
            52650 * (1087 * q1 * q2 * q3 * q4) := by ring
        rw [hlhs, hrhs]
      have hmul : e * DEN ≤ (26177 * P) * DEN := by
        have hsub_le : 52650 * Q ≤ 52514 * P := by
          have hq_eq : 2 * n = 52650 * Q := by dsimp only [n, Q]; ring
          have hp_eq : ∑ d ∈ n.divisors, d = 52514 * P := by
            rw [hS_eq]; dsimp only [P]; ring
          linarith [hAb.le]
        have he_le : e * DEN + 52650 * Q * DEN = 52514 * P * DEN := by
          calc e * DEN + 52650 * Q * DEN
              = (e + 52650 * Q) * DEN := by ring
            _ = (52514 * P) * DEN := by rw [he_eq, Nat.sub_add_cancel hsub_le]
            _ = 52514 * P * DEN := by ring
        have hQP : 52650 * NUM * P ≤ 52650 * Q * DEN := by
          calc 52650 * NUM * P = 52650 * (P * NUM) := by ring
            _ ≤ 52650 * (Q * DEN) := Nat.mul_le_mul_left 52650 hPQ
            _ = 52650 * Q * DEN := by ring
        have hPconst : 52514 * P * DEN ≤ 52650 * NUM * P + 26177 * P * DEN := by
          calc 52514 * P * DEN = (52514 * DEN) * P := by ring
            _ ≤ (52650 * NUM + 26177 * DEN) * P := Nat.mul_le_mul_right P hconst
            _ = 52650 * NUM * P + 26177 * P * DEN := by ring
        have hsum_le : e * DEN + 52650 * Q * DEN ≤ (26177 * P) * DEN + 52650 * Q * DEN := by
          calc e * DEN + 52650 * Q * DEN
              = 52514 * P * DEN := he_le
            _ ≤ 52650 * NUM * P + 26177 * P * DEN := hPconst
            _ ≤ 52650 * Q * DEN + 26177 * P * DEN := Nat.add_le_add_right hQP _
            _ = (26177 * P) * DEN + 52650 * Q * DEN := by ring
        exact Nat.le_of_add_le_add_right hsum_le
      have hleP : e ≤ 26177 * P := Nat.le_of_mul_le_mul_right hmul hDEN_pos
      calc e ≤ 26177 * P := hleP
        _ = 26177 * (1087 + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
          dsimp only [P]; ring
    obtain ⟨T, hT, hsum⟩ := hcov5 e (Nat.not_lt.mp he12) he_ub
    exact hW.2 (pseudoperfect_of_complement hn_pos hAb (hT.trans hS5_prop) hsum)

end Erdos470Step1087

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn hW _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5, e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13, e13⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p1087, e0⟩, xs4, h1087, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h13 with ⟨_, rfl, _, he13_eq⟩
  rcases h1087 with ⟨_, rfl, he0, _⟩
  have he3 : e3 = 4 := (he3_eq rfl).symm
  have he5 : e5 = 2 := (he5_eq rfl).symm
  have he13 : e13 = 1 := (he13_eq rfl).symm
  subst he3 he5 he13
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | _⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h1089, _, hq1, _, hf1, h12, _, hq2, _, hf2, h23, _, hq3, _, hf3, h34, _, hq4, _, hf4, _⟩
  have hn_eq : n = 26325 * 1087 ^ e0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn_eq] at hn hW
  exact Erdos470Step1087.core he0 hf1 hf2 hf3 hf4 hq1 hq2 hq3 hq4 h1089 h12 h23 h34 hn hW
