import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1

open Finset Nat ArithmeticFunction

namespace OMA_Erdos470_H4_R2_H3_R2_H2_R1_H1

private def Band3 (D : Finset ℕ) : Prop :=
  ∀ s, 3 ≤ s → s + 3 ≤ ∑ x ∈ D, x → ∃ T ⊆ D, ∑ x ∈ T, x = s

private lemma band3_insert {D : Finset ℕ} {x : ℕ} (hx : x ∉ D) (hB : Band3 D)
    (hstep : x + 5 ≤ ∑ d ∈ D, d) : Band3 (insert x D) := by
  intro s hs3 hsu
  rw [Finset.sum_insert hx] at hsu
  by_cases hle : s + 3 ≤ ∑ d ∈ D, d
  · obtain ⟨T, hTD, hTs⟩ := hB s hs3 hle
    exact ⟨T, hTD.trans (Finset.subset_insert x D), hTs⟩
  · have hsx : x + 3 ≤ s := by omega
    obtain ⟨T, hTD, hTs⟩ := hB (s - x) (by omega) (by omega)
    have hxT : x ∉ T := fun h => hx (hTD h)
    refine ⟨insert x T, Finset.insert_subset_insert x hTD, ?_⟩
    rw [Finset.sum_insert hxT, hTs]
    omega

private lemma band3_base4 : Band3 ({1, 3, 5, 7} : Finset ℕ) := by
  intro s hs3 hsu
  have hsum : ∑ x ∈ ({1, 3, 5, 7} : Finset ℕ), x = 16 := by decide
  rw [hsum] at hsu
  have hs13 : s ≤ 13 := by omega
  interval_cases s
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{1, 5}, by decide, by decide⟩
  · exact ⟨{7}, by decide, by decide⟩
  · exact ⟨{1, 7}, by decide, by decide⟩
  · exact ⟨{1, 3, 5}, by decide, by decide⟩
  · exact ⟨{3, 7}, by decide, by decide⟩
  · exact ⟨{1, 3, 7}, by decide, by decide⟩
  · exact ⟨{5, 7}, by decide, by decide⟩
  · exact ⟨{1, 5, 7}, by decide, by decide⟩

private def stepCheck : ℕ → List ℕ → Bool
  | _, [] => true
  | acc, x :: xs => decide (x + 5 ≤ acc) && stepCheck (acc + x) xs

private lemma band3_fold_list :
    ∀ {l : List ℕ} {D : Finset ℕ},
      l.Nodup → (∀ x ∈ l, x ∉ D) → stepCheck (∑ d ∈ D, d) l = true →
      Band3 D → Band3 (D ∪ l.toFinset)
  | [], D, _, _, _, hB => by simpa using hB
  | x :: xs, D, hnd, hdis, hchk, hB => by
    obtain ⟨hx_xs, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [stepCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hxD : x ∉ D := hdis x (by simp)
    have hB' : Band3 (insert x D) := band3_insert hxD hB hchk.1
    have hdis' : ∀ y ∈ xs, y ∉ insert x D := by
      intro y hy hm
      rcases Finset.mem_insert.mp hm with rfl | hD
      · exact hx_xs hy
      · exact hdis y (by simp [hy]) hD
    have hsum' : ∑ d ∈ insert x D, d = (∑ d ∈ D, d) + x := by
      rw [Finset.sum_insert hxD]; omega
    have hrec := band3_fold_list hnd' hdis' (hsum' ▸ hchk.2) hB'
    simpa [List.toFinset_cons, Finset.union_insert, Finset.insert_union] using hrec

private def coreDivs : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private lemma coreDivs_band3 : Band3 coreDivs.toFinset := by
  have heq : coreDivs.toFinset =
      ({1, 3, 5, 7} : Finset ℕ) ∪ ([11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385] : List ℕ).toFinset := by
    decide
  have hsum4 : ∑ d ∈ ({1, 3, 5, 7} : Finset ℕ), d = 16 := by decide
  rw [heq]
  exact band3_fold_list (by decide) (by decide) (by rw [hsum4]; decide) band3_base4

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero] at h
  omega

private lemma sigma_1155 : sigma 1 1155 = 2304 := by
  have hfac : (1155 : ℕ) = 3 * (5 * (7 * 11)) := rfl
  rw [hfac]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [sigma_one_prime (by decide), sigma_one_prime (by decide),
      sigma_one_prime (by decide), sigma_one_prime (by decide)]; rfl

private lemma sum_properDivisors_eq {m : ℕ} :
    ∑ d ∈ m.properDivisors, d + m = sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]

private lemma coreDivs_eq : coreDivs.toFinset = (1155 : ℕ).properDivisors := by
  have h1 : ∀ d ∈ coreDivs, d ∣ 1155 ∧ d < 1155 := by decide
  have hsub : coreDivs.toFinset ⊆ (1155 : ℕ).properDivisors := fun d hd =>
    Nat.mem_properDivisors.mpr (h1 d (List.mem_toFinset.mp hd))
  have hsum1 : ∑ d ∈ coreDivs.toFinset, d = 1149 := by decide
  have hsum2 : ∑ d ∈ (1155 : ℕ).properDivisors, d = 1149 := by
    have h := sum_properDivisors_eq (m := 1155)
    rw [sigma_1155] at h
    exact Nat.add_right_cancel h
  have hsdiff : ∑ d ∈ (1155 : ℕ).properDivisors \ coreDivs.toFinset, d = 0 := by
    have h := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
    rw [hsum1, hsum2] at h
    exact Nat.add_right_cancel (h.trans (zero_add 1149).symm)
  ext x
  refine ⟨fun hx => hsub hx, fun hx => ?_⟩
  by_contra hnx
  have hxm : x ∈ (1155 : ℕ).properDivisors \ coreDivs.toFinset := Finset.mem_sdiff.mpr ⟨hx, hnx⟩
  have hx0 : x ≤ 0 := by
    have h := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hxm
    rwa [hsdiff] at h
  have hpos : 0 < x := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hx).1 (by decide)
  omega

private lemma sigma_prime_pow_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ e * p := by
  have hp2 : 2 ≤ p := hp.two_le
  induction e with
  | zero => simp; omega
  | succ e ih =>
    have hrec : sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
          ArithmeticFunction.sigma_one_apply_prime_pow hp,
          Finset.sum_range_succ', pow_zero, Finset.sum_mul]
      simp_rw [pow_succ]
    rw [hrec, pow_succ]
    have h1 := congrArg (fun x => x * p) ih
    have hp1 : p - 1 + 1 = p := by omega
    nlinarith only [h1, hp1]

private lemma coprime_1155_of_gt11 {p : ℕ} (hp : p.Prime) (h11 : 11 < p) :
    Nat.Coprime 1155 p := by
  have hfac : (1155 : ℕ) = 3 * (5 * (7 * 11)) := rfl
  rw [hfac]
  exact ((Nat.coprime_primes (by decide) hp).2 (by omega)).mul_left
    (((Nat.coprime_primes (by decide) hp).2 (by omega)).mul_left
      (((Nat.coprime_primes (by decide) hp).2 (by omega)).mul_left
        ((Nat.coprime_primes (by decide) hp).2 (by omega))))

private def gap2Check : ℕ → List ℕ → Bool
  | _, [] => true
  | acc, d :: ds => decide (d ≤ acc + 2) && gap2Check (acc + d) ds

private lemma band3_scaled_gap2 {t : ℕ} (ht : 0 < t) :
    ∀ {ds : List ℕ} {acc : ℕ} {D : Finset ℕ},
      ds.Nodup → (∀ d ∈ ds, t * d ∉ D) → gap2Check acc ds = true →
      5 + t * (acc + 2) ≤ ∑ x ∈ D, x → Band3 D →
      Band3 (D ∪ ds.toFinset.image (t * ·))
  | [], _, _, _, _, _, _, hB => by simpa using hB
  | d :: ds, acc, D, hnd, hdis, hchk, hbd, hB => by
    obtain ⟨hd_ds, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [gap2Check, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have htd : t * d ∉ D := hdis d (by simp)
    have hstep : t * d + 5 ≤ ∑ x ∈ D, x := by
      have hm := Nat.mul_le_mul_left t hchk.1
      omega
    have hdis' : ∀ x ∈ ds, t * x ∉ insert (t * d) D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with he | hm
      · exact hd_ds ((Nat.eq_of_mul_eq_mul_left ht he) ▸ hx)
      · exact hdis x (by simp [hx]) hm
    have hbd' : 5 + t * (acc + d + 2) ≤ ∑ x ∈ insert (t * d) D, x := by
      rw [Finset.sum_insert htd, show acc + d + 2 = d + (acc + 2) by omega, Nat.mul_add]
      omega
    have hrec := band3_scaled_gap2 ht hnd' hdis' hchk.2 hbd' (band3_insert htd hB hstep)
    simpa only [List.toFinset_cons, Finset.image_insert, Finset.union_insert, Finset.insert_union] using hrec

private lemma properDivisors_mul_prime_pow_succ {A p : ℕ} (hA : 0 < A) (hp : p.Prime)
    (hcop : Nat.Coprime p A) (k : ℕ) :
    (A * p ^ (k + 1)).properDivisors =
      insert (A * p ^ k) (A * p ^ k).properDivisors ∪
        A.properDivisors.image (p ^ (k + 1) * ·) := by
  ext x
  simp only [Nat.mem_properDivisors, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hdvd, hlt⟩
    rcases Nat.dvd_mul.mp hdvd with ⟨u, v, hu, hv, rfl⟩
    rcases (Nat.dvd_prime_pow hp).mp hv with ⟨j, hj, rfl⟩
    by_cases hjk : j ≤ k
    · left
      have hdv : u * p ^ j ∣ A * p ^ k := Nat.mul_dvd_mul hu (Nat.pow_dvd_pow p hjk)
      rcases lt_or_eq_of_le (Nat.le_of_dvd (Nat.mul_pos hA (pow_pos hp.pos k)) hdv) with hl | he
      · exact Or.inr ⟨hdv, hl⟩
      · exact Or.inl he
    · right
      have hjeq : j = k + 1 := by omega
      subst hjeq
      have hult : u < A := by
        by_contra hge
        have h1 : A * p ^ (k + 1) ≤ u * p ^ (k + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_of_not_lt hge)
        omega
      exact ⟨u, ⟨hu, hult⟩, by ring⟩
  · rintro ((rfl | ⟨hdvd, hlt⟩) | ⟨u, ⟨hu, hult⟩, rfl⟩)
    · refine ⟨⟨p, by rw [pow_succ]; ring⟩, ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact lt_mul_of_one_lt_right (Nat.mul_pos hA (pow_pos hp.pos k)) hp.one_lt
    · refine ⟨dvd_trans hdvd ⟨p, by rw [pow_succ]; ring⟩, ?_⟩
      calc x < A * p ^ k := hlt
        _ < A * p ^ (k + 1) := by
          rw [pow_succ, ← mul_assoc]
          exact lt_mul_of_one_lt_right (Nat.mul_pos hA (pow_pos hp.pos k)) hp.one_lt
    · refine ⟨by rw [mul_comm]; exact Nat.mul_dvd_mul hu dvd_rfl, ?_⟩
      rw [mul_comm]
      exact Nat.mul_lt_mul_of_pos_right hult (pow_pos hp.pos _)

private lemma not_dvd_mul_pow {A p k d : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p A) :
    ¬ (p ^ (k + 1) * d ∣ A * p ^ k) := by
  intro h
  have h1 : p ^ (k + 1) ∣ A * p ^ k := dvd_trans (dvd_mul_right _ _) h
  rw [pow_succ, mul_comm (p ^ k) p, mul_comm A (p ^ k)] at h1
  have h2 : p ∣ A := by
    have := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos k) (by simpa [mul_comm] using h1)
    exact this
  exact (hp.coprime_iff_not_dvd.mp hcop) h2

private lemma band3_1155_pow {p : ℕ} (hp : p.Prime) (hlo : 441 ≤ p) (hhi : p ≤ 1144) (e : ℕ) :
    Band3 (1155 * p ^ e).properDivisors := by
  have hcop : Nat.Coprime p 1155 := (coprime_1155_of_gt11 hp (by omega)).symm
  induction e with
  | zero =>
    simpa [← coreDivs_eq] using coreDivs_band3
  | succ k ih =>
    set m := 1155 * p ^ k
    set t := p ^ (k + 1)
    set D := m.properDivisors
    have ht : 0 < t := pow_pos hp.pos _
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    have hsig_pe : p ^ k ≤ sigma 1 (p ^ k) := by
      have := sum_properDivisors_eq (m := p ^ k); omega
    have hsig_m : sigma 1 m = 2304 * sigma 1 (p ^ k) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.symm.pow_right k), sigma_1155]
    have hsumD : ∑ x ∈ D, x + m = sigma 1 m := sum_properDivisors_eq
    have hm_eq : m = 1155 * p ^ k := rfl
    have hDlo : 1149 * p ^ k ≤ ∑ x ∈ D, x := by nlinarith only [hsig_pe, hsig_m, hsumD, hm_eq]
    have htp : t = p ^ k * p := pow_succ p k
    have htD : t ∉ D := fun h => not_dvd_mul_pow (d := 1) hp hcop (by simpa [t, m] using (Nat.mem_properDivisors.mp h).1)
    have hmD : m ∉ D := fun h => (Nat.mem_properDivisors.mp h).2.false
    have htm : t ≠ m := fun h => not_dvd_mul_pow (k := k) (d := 1) hp hcop (by
      rw [mul_one]; exact show t ∣ m by rw [h])
    have hm_tD : m ∉ insert t D := by simp [htm.symm, hmD]
    have hBt : Band3 (insert t D) := band3_insert htD ih (by nlinarith only [hDlo, hhi, hpk, htp])
    have hBm : Band3 (insert m (insert t D)) := band3_insert hm_tD hBt (by
      rw [Finset.sum_insert htD]; nlinarith only [hDlo, hlo, hpk, htp, hm_eq])
    have hdis : ∀ d ∈ coreDivs.drop 1, t * d ∉ insert m (insert t D) := by
      intro d hd hm
      rcases Finset.mem_insert.mp hm with he | hm
      · exact not_dvd_mul_pow hp hcop (by rw [he])
      · rcases Finset.mem_insert.mp hm with he | hD
        · have hd1 : d = 1 := Nat.eq_of_mul_eq_mul_left ht (he.trans (mul_one t).symm)
          exact (by decide : 1 ∉ coreDivs.drop 1) (hd1 ▸ hd)
        · exact not_dvd_mul_pow hp hcop (Nat.mem_properDivisors.mp hD).1
    have hbd : 5 + t * (1 + 2) ≤ ∑ x ∈ insert m (insert t D), x := by
      rw [Finset.sum_insert hm_tD, Finset.sum_insert htD]
      nlinarith only [hsumD, hsig_m, hsig_pe, hhi, hpk, htp]
    have hres := band3_scaled_gap2 ht (by decide) hdis (by decide) hbd hBm
    have hset : insert m (insert t D) ∪ (coreDivs.drop 1).toFinset.image (t * ·) =
        (1155 * p ^ (k + 1)).properDivisors := by
      rw [properDivisors_mul_prime_pow_succ (by decide) hp hcop k, ← coreDivs_eq]
      have him : coreDivs.toFinset.image (t * ·) = insert t ((coreDivs.drop 1).toFinset.image (t * ·)) := by
        change (1 :: coreDivs.drop 1).toFinset.image (t * ·) = _
        rw [List.toFinset_cons, Finset.image_insert, mul_one]
      rw [him, Finset.insert_comm m t D, Finset.insert_union_comm]
    rwa [hset] at hres

private def Gap2 : ℕ → List ℕ → Prop
  | _, [] => True
  | acc, d :: ds => d ≤ acc + 2 ∧ Gap2 (acc + d) ds

private lemma band3_scaled_prop {t : ℕ} (ht : 0 < t) :
    ∀ {ds : List ℕ} {acc : ℕ} {D : Finset ℕ},
      ds.Nodup → (∀ d ∈ ds, t * d ∉ D) → Gap2 acc ds →
      5 + t * (acc + 2) ≤ ∑ x ∈ D, x → Band3 D →
      Band3 (D ∪ ds.toFinset.image (t * ·))
  | [], _, _, _, _, _, _, hB => by simpa using hB
  | d :: ds, acc, D, hnd, hdis, hgap, hbd, hB => by
    obtain ⟨hd_ds, hnd'⟩ := List.nodup_cons.mp hnd
    have htd : t * d ∉ D := hdis d (by simp)
    have hstep : t * d + 5 ≤ ∑ x ∈ D, x := by
      have hm := Nat.mul_le_mul_left t hgap.1; omega
    have hdis' : ∀ x ∈ ds, t * x ∉ insert (t * d) D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with he | hm
      · exact hd_ds ((Nat.eq_of_mul_eq_mul_left ht he) ▸ hx)
      · exact hdis x (by simp [hx]) hm
    have hbd' : 5 + t * (acc + d + 2) ≤ ∑ x ∈ insert (t * d) D, x := by
      rw [Finset.sum_insert htd, show acc + d + 2 = d + (acc + 2) by omega, Nat.mul_add]
      omega
    have hrec := band3_scaled_prop ht hnd' hdis' hgap.2 hbd' (band3_insert htd hB hstep)
    simpa only [List.toFinset_cons, Finset.image_insert, Finset.union_insert, Finset.insert_union] using hrec

private lemma gap2_suffix_of_band3 {D : Finset ℕ} (hB : Band3 D)
    (h1 : 1 ∈ D) (h3 : 3 ∈ D) :
    ∀ (pref suf : List ℕ),
      (pref ++ suf).Pairwise (· < ·) → (pref ++ suf).toFinset = D →
      Gap2 pref.sum suf
  | _, [], _, _ => trivial
  | pref, d :: rest, hpw, htoF => by
    have hnd : (pref ++ d :: rest).Nodup := hpw.imp ne_of_lt
    have hsumD : ∑ x ∈ D, x = pref.sum + d + rest.sum := by
      rw [← htoF, List.sum_toFinset _ hnd]
      simp only [List.map_id', List.sum_append, List.sum_cons]
      omega
    have hd_le : d ≤ pref.sum + 2 := by
      by_cases hlt3 : pref.sum < 3
      · by_cases h0 : pref.sum = 0
        · have h1m : 1 ∈ pref ++ d :: rest := List.mem_toFinset.mp (htoF.symm ▸ h1)
          have h1p : 1 ∉ pref := fun h => by
            have := List.single_le_sum (fun _ _ => Nat.zero_le _) 1 h; omega
          have h1s : 1 ∈ d :: rest := (List.mem_append.mp h1m).resolve_left h1p
          rcases List.mem_cons.mp h1s with rfl | hr
          · omega
          · have hpw_s := (List.pairwise_append.mp hpw).2.1
            have := (List.pairwise_cons.mp hpw_s).1 1 hr; omega
        · have h3m : 3 ∈ pref ++ d :: rest := List.mem_toFinset.mp (htoF.symm ▸ h3)
          have h3p : 3 ∉ pref := fun h => by
            have := List.single_le_sum (fun _ _ => Nat.zero_le _) 3 h; omega
          have h3s : 3 ∈ d :: rest := (List.mem_append.mp h3m).resolve_left h3p
          rcases List.mem_cons.mp h3s with rfl | hr
          · omega
          · have hpw_s := (List.pairwise_append.mp hpw).2.1
            have := (List.pairwise_cons.mp hpw_s).1 3 hr; omega
      · by_contra hgt
        have hbd : (pref.sum + 1) + 3 ≤ ∑ x ∈ D, x := by rw [hsumD]; omega
        obtain ⟨T, hTD, hTs⟩ := hB (pref.sum + 1) (by omega) hbd
        have hTsub : T ⊆ pref.toFinset := by
          intro x hx
          have hxD : x ∈ pref ++ d :: rest := List.mem_toFinset.mp (htoF.symm ▸ hTD hx)
          have hxle : x ≤ pref.sum + 1 :=
            hTs ▸ Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hx
          rcases List.mem_append.mp hxD with hp | hs
          · exact List.mem_toFinset.mpr hp
          · rcases List.mem_cons.mp hs with rfl | hr
            · omega
            · have hpw_s := (List.pairwise_append.mp hpw).2.1
              have := (List.pairwise_cons.mp hpw_s).1 x hr; omega
        have hle1 : ∑ x ∈ T, x ≤ ∑ x ∈ pref.toFinset, x :=
          Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => Nat.zero_le _)
        have hnd_p : pref.Nodup := (List.nodup_append.mp hnd).1
        rw [List.sum_toFinset _ hnd_p] at hle1
        simp only [List.map_id'] at hle1
        omega
    refine ⟨hd_le, ?_⟩
    have hrec := gap2_suffix_of_band3 hB h1 h3 (pref ++ [d]) rest
      (by simpa [List.append_assoc] using hpw) (by simpa [List.append_assoc] using htoF)
    simpa [List.sum_append] using hrec

private lemma band3_mul_prime_pow {A p : ℕ} (hA : 10 ≤ A) (h3A : 3 ∣ A)
    (hsigA : A < 2 * ∑ d ∈ A.properDivisors, d) (hBA : Band3 A.properDivisors)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hcop : Nat.Coprime p A)
    (hstep : 2 * p + 5 ≤ ∑ d ∈ A.properDivisors, d) (e : ℕ) :
    Band3 (A * p ^ e).properDivisors := by
  set l := A.properDivisors.sort (· ≤ ·)
  have hnd : l.Nodup := A.properDivisors.sort_nodup (· ≤ ·)
  have hpw_le : l.Pairwise (· ≤ ·) := Finset.pairwise_sort A.properDivisors (· ≤ ·)
  have hpw : l.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hpw_le i j hi hj hij)
        (List.pairwise_iff_getElem.mp hnd i j hi hj hij)
  have htoF : l.toFinset = A.properDivisors := by
    ext x; simp only [List.mem_toFinset]; exact Finset.mem_sort (· ≤ ·)
  have h1A : 1 ∈ A.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
  have h3mem : 3 ∈ A.properDivisors := Nat.mem_properDivisors.mpr ⟨h3A, by omega⟩
  have hgap : Gap2 0 l := by
    simpa using gap2_suffix_of_band3 hBA h1A h3mem [] l (by simpa using hpw) (by simpa using htoF)
  have hsumA_eq : ∑ d ∈ A.properDivisors, d + A = sigma 1 A := sum_properDivisors_eq
  induction e with
  | zero => simpa using hBA
  | succ k ih =>
    set m := A * p ^ k
    set t := p ^ (k + 1)
    set D := m.properDivisors
    have ht : 0 < t := pow_pos hp.pos _
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    have htp : t = p ^ k * p := pow_succ p k
    have hsig_pk : p ^ k ≤ sigma 1 (p ^ k) := by
      have := sum_properDivisors_eq (m := p ^ k); omega
    have hsig_m : sigma 1 m = sigma 1 A * sigma 1 (p ^ k) :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.symm.pow_right k)
    have hsumD : ∑ x ∈ D, x + m = sigma 1 m := sum_properDivisors_eq
    have hm_eq : m = A * p ^ k := rfl
    have hDlo : p ^ k * ∑ d ∈ A.properDivisors, d ≤ ∑ x ∈ D, x := by
      have hmul : sigma 1 A * p ^ k ≤ sigma 1 A * sigma 1 (p ^ k) := Nat.mul_le_mul_left _ hsig_pk
      have hmulA : (∑ d ∈ A.properDivisors, d + A) * p ^ k = sigma 1 A * p ^ k :=
        congrArg (· * p ^ k) hsumA_eq
      nlinarith only [hmul, hmulA, hsig_m, hsumD, hm_eq]
    have hdis : ∀ d ∈ l, t * d ∉ D := fun d _ hm =>
      not_dvd_mul_pow hp hcop (Nat.mem_properDivisors.mp hm).1
    have hbd : 5 + t * (0 + 2) ≤ ∑ x ∈ D, x := by
      have h1 : (2 * p + 5) * p ^ k ≤ (∑ d ∈ A.properDivisors, d) * p ^ k :=
        Nat.mul_le_mul_right _ hstep
      nlinarith only [h1, hDlo, hpk, htp]
    have hB1 : Band3 (D ∪ l.toFinset.image (t * ·)) :=
      band3_scaled_prop ht hnd hdis hgap hbd ih
    have hm_not : m ∉ D ∪ l.toFinset.image (t * ·) := by
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact (Nat.mem_properDivisors.mp h1).2.false
      · rcases Finset.mem_image.mp h2 with ⟨d, _, heq⟩
        exact not_dvd_mul_pow hp hcop (by rw [heq])
    have hdis_union : Disjoint D (l.toFinset.image (t * ·)) := by
      rw [Finset.disjoint_right]
      intro x hx hxD
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      exact hdis d (List.mem_toFinset.mp hd) hxD
    have hsum_im : ∑ x ∈ l.toFinset.image (t * ·), x = t * ∑ d ∈ A.properDivisors, d := by
      rw [htoF, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left ht h), Finset.mul_sum]
    have hm_step : m + 5 ≤ ∑ x ∈ D ∪ l.toFinset.image (t * ·), x := by
      rw [Finset.sum_union hdis_union, hsum_im]
      have h1 : 3 * (p ^ k * A) < 2 * (3 * (p ^ k * ∑ d ∈ A.properDivisors, d)) := by
        nlinarith only [hsigA, hpk]
      have h2 : 3 * (p ^ k * ∑ d ∈ A.properDivisors, d) ≤ t * ∑ d ∈ A.properDivisors, d := by
        rw [htp, mul_comm (p ^ k) p, mul_assoc]
        exact Nat.mul_le_mul_right _ hp3
      have hm10 : 10 ≤ m := by nlinarith only [hA, hpk, hm_eq]
      have hm_eq' : m = p ^ k * A := mul_comm A (p ^ k)
      rw [← hm_eq'] at h1
      omega
    have hB2 := band3_insert hm_not hB1 hm_step
    have hset : insert m (D ∪ l.toFinset.image (t * ·)) = (A * p ^ (k + 1)).properDivisors := by
      rw [properDivisors_mul_prime_pow_succ (by omega) hp hcop k, htoF, Finset.insert_union]
    rwa [hset] at hB2

private lemma properDivisors_sum_1155_mul {m : ℕ} (hcop : Nat.Coprime 1155 m) :
    1149 * m ≤ ∑ d ∈ (1155 * m).properDivisors, d := by
  have h1 : m ≤ sigma 1 m := by have := sum_properDivisors_eq (m := m); omega
  have h2 : sigma 1 (1155 * m) = 2304 * sigma 1 m := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_1155]
  have h3 := sum_properDivisors_eq (m := 1155 * m)
  nlinarith only [h1, h2, h3]

private lemma ratio_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have hb : 1 ≤ b := by omega
  zify [ha, hb]
  nlinarith

private lemma p6_lt_100000 {p5 p6 p7 p8 p9 e5 e6 e7 e8 e9 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (h441 : 441 ≤ p5) (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9)
    (hab : (1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))))).Abundant) :
    p6 < 100000 := by
  by_contra hge
  have h100 : 100000 ≤ p6 := Nat.le_of_not_lt hge
  have hsig_gt : 2 * (1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))))) <
      sigma 1 (1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))))) := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hab
  have c5 : Nat.Coprime 1155 (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))) :=
    ((coprime_1155_of_gt11 hp5 (by omega)).pow_right _).mul_right
      (((coprime_1155_of_gt11 hp6 (by omega)).pow_right _).mul_right
        (((coprime_1155_of_gt11 hp7 (by omega)).pow_right _).mul_right
          (((coprime_1155_of_gt11 hp8 (by omega)).pow_right _).mul_right
            ((coprime_1155_of_gt11 hp9 (by omega)).pow_right _))))
  have cp (a b ea eb : ℕ) (ha : a.Prime) (hb : b.Prime) (hlt : a < b) :
      Nat.Coprime (a ^ ea) (b ^ eb) := ((Nat.coprime_primes ha hb).2 (by omega)).pow _ _
  have c56 : Nat.Coprime (p5 ^ e5) (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))) :=
    (cp p5 p6 e5 e6 hp5 hp6 h56).mul_right ((cp p5 p7 e5 e7 hp5 hp7 (by omega)).mul_right
      ((cp p5 p8 e5 e8 hp5 hp8 (by omega)).mul_right (cp p5 p9 e5 e9 hp5 hp9 (by omega))))
  have c67 : Nat.Coprime (p6 ^ e6) (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)) :=
    (cp p6 p7 e6 e7 hp6 hp7 h67).mul_right ((cp p6 p8 e6 e8 hp6 hp8 (by omega)).mul_right
      (cp p6 p9 e6 e9 hp6 hp9 (by omega)))
  have c78 : Nat.Coprime (p7 ^ e7) (p8 ^ e8 * p9 ^ e9) :=
    (cp p7 p8 e7 e8 hp7 hp8 h78).mul_right (cp p7 p9 e7 e9 hp7 hp9 (by omega))
  have c89 : Nat.Coprime (p8 ^ e8) (p9 ^ e9) := cp p8 p9 e8 e9 hp8 hp9 h89
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c5,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c56,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c67,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c78,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c89, sigma_1155] at hsig_gt
  have b5 : sigma 1 (p5 ^ e5) * (p5 - 1) < p5 ^ e5 * p5 := by have := sigma_prime_pow_bound hp5 e5; omega
  have b6 : sigma 1 (p6 ^ e6) * (p6 - 1) < p6 ^ e6 * p6 := by have := sigma_prime_pow_bound hp6 e6; omega
  have b7 : sigma 1 (p7 ^ e7) * (p7 - 1) < p7 ^ e7 * p7 := by have := sigma_prime_pow_bound hp7 e7; omega
  have b8 : sigma 1 (p8 ^ e8) * (p8 - 1) < p8 ^ e8 * p8 := by have := sigma_prime_pow_bound hp8 e8; omega
  have b9 : sigma 1 (p9 ^ e9) * (p9 - 1) < p9 ^ e9 * p9 := by have := sigma_prime_pow_bound hp9 e9; omega
  have hP := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt b5 b6) b7)
    (Nat.mul_lt_mul_of_lt_of_lt b8 b9)
  set M := p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))
  set D := (p5 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) * (p9 - 1)
  have hDpos : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
  have h1 : 385 * M * D < 384 * M * (p5 * p6 * p7 * p8 * p9) := by
    have hmul : 6 * (385 * M) < 6 * (384 * (sigma 1 (p5 ^ e5) * (sigma 1 (p6 ^ e6) *
        (sigma 1 (p7 ^ e7) * (sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9)))))) := by
      calc 6 * (385 * M) = 2 * (1155 * M) := by ring
        _ < 2304 * (sigma 1 (p5 ^ e5) * (sigma 1 (p6 ^ e6) *
            (sigma 1 (p7 ^ e7) * (sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9))))) := hsig_gt
        _ = _ := by ring
    have hlt1 := Nat.lt_of_mul_lt_mul_left hmul
    have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 hDpos
    have hlt3 := Nat.mul_lt_mul_of_pos_left hP (by decide : 0 < 384)
    calc 385 * M * D < 384 * (sigma 1 (p5 ^ e5) * (sigma 1 (p6 ^ e6) *
            (sigma 1 (p7 ^ e7) * (sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9))))) * D := hlt2
      _ = 384 * (sigma 1 (p5 ^ e5) * (p5 - 1) * (sigma 1 (p6 ^ e6) * (p6 - 1)) *
            (sigma 1 (p7 ^ e7) * (p7 - 1)) * (sigma 1 (p8 ^ e8) * (p8 - 1) * (sigma 1 (p9 ^ e9) * (p9 - 1)))) := by
          dsimp only [D]; ring
      _ < 384 * (p5 ^ e5 * p5 * (p6 ^ e6 * p6) * (p7 ^ e7 * p7) * (p8 ^ e8 * p8 * (p9 ^ e9 * p9))) := hlt3
      _ = 384 * M * (p5 * p6 * p7 * p8 * p9) := by dsimp only [M]; ring
  have h2 : 385 * D < 384 * (p5 * p6 * p7 * p8 * p9) := by
    have hMpos : 0 < M := Nat.mul_pos (pow_pos hp5.pos _) (Nat.mul_pos (pow_pos hp6.pos _)
      (Nat.mul_pos (pow_pos hp7.pos _) (Nat.mul_pos (pow_pos hp8.pos _) (pow_pos hp9.pos _))))
    have h1' : M * (385 * D) < M * (384 * (p5 * p6 * p7 * p8 * p9)) := by
      calc M * (385 * D) = 385 * M * D := by ring
        _ < 384 * M * (p5 * p6 * p7 * p8 * p9) := h1
        _ = M * (384 * (p5 * p6 * p7 * p8 * p9)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1'
  have r5 : p5 * 440 ≤ 441 * (p5 - 1) := ratio_mono (a := 441) (by decide) h441
  have r6 : p6 * 99999 ≤ 100000 * (p6 - 1) := ratio_mono (a := 100000) (by decide) h100
  have r7 : p7 * 99999 ≤ 100000 * (p7 - 1) := ratio_mono (a := 100000) (by decide) (by omega)
  have r8 : p8 * 99999 ≤ 100000 * (p8 - 1) := ratio_mono (a := 100000) (by decide) (by omega)
  have r9 : p9 * 99999 ≤ 100000 * (p9 - 1) := ratio_mono (a := 100000) (by decide) (by omega)
  have hR := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r5 r6) r7) (Nat.mul_le_mul r8 r9)
  have hnum : 384 * 441 * 100000 ^ 4 ≤ 385 * 440 * 99999 ^ 4 := by decide
  have hPpos : 0 < p5 * p6 * p7 * p8 * p9 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp5.pos hp6.pos) hp7.pos) hp8.pos) hp9.pos
  have hcontr : (p5 * p6 * p7 * p8 * p9) * (385 * 440 * 99999 ^ 4) <
      (p5 * p6 * p7 * p8 * p9) * (384 * 441 * 100000 ^ 4) := by
    calc (p5 * p6 * p7 * p8 * p9) * (385 * 440 * 99999 ^ 4)
        = 385 * (p5 * 440 * (p6 * 99999) * (p7 * 99999) * (p8 * 99999 * (p9 * 99999))) := by ring
      _ ≤ 385 * (441 * (p5 - 1) * (100000 * (p6 - 1)) * (100000 * (p7 - 1)) *
            (100000 * (p8 - 1) * (100000 * (p9 - 1)))) := Nat.mul_le_mul_left 385 hR
      _ = (441 * 100000 ^ 4) * (385 * D) := by dsimp only [D]; ring
      _ < (441 * 100000 ^ 4) * (384 * (p5 * p6 * p7 * p8 * p9)) :=
          Nat.mul_lt_mul_of_pos_left h2 (by decide)
      _ = (p5 * p6 * p7 * p8 * p9) * (384 * 441 * 100000 ^ 4) := by ring
  exact Nat.not_lt.mpr hnum (Nat.lt_of_mul_lt_mul_left hcontr)

private lemma close_five_primes {p5 p6 p7 p8 p9 e5 e6 e7 e8 e9 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (h441 : 441 ≤ p5) (h1144 : p5 ≤ 1144)
    (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hn_lt : 1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))) < 10 ^ 21)
    (hweird : (1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))))).Weird) :
    False := by
  have cp (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hlt : a < b) (e : ℕ) :
      Nat.Coprime b (a ^ e) := ((Nat.coprime_primes hb ha).2 (by omega)).pow_right e
  have hp6_lt : p6 < 100000 :=
    p6_lt_100000 hp5 hp6 hp7 hp8 hp9 h441 h56 h67 h78 h89 hweird.1
  have l5 : p5 ≤ p5 ^ e5 := Nat.le_self_pow (by omega) p5
  have l6 : p6 ≤ p6 ^ e6 := Nat.le_self_pow (by omega) p6
  have l7 : p7 ≤ p7 ^ e7 := Nat.le_self_pow (by omega) p7
  have l8 : p8 ≤ p8 ^ e8 := Nat.le_self_pow (by omega) p8
  have l9 : p9 ≤ p9 ^ e9 := Nat.le_self_pow (by omega) p9
  set q5 := p5 ^ e5; set q6 := p6 ^ e6; set q7 := p7 ^ e7; set q8 := p8 ^ e8; set q9 := p9 ^ e9
  have hq5_lo : 441 ≤ q5 := le_trans h441 l5
  have hq6_lo : 442 ≤ q6 := le_trans (by omega) l6
  have hq7_lo : 443 ≤ q7 := le_trans (by omega) l7
  have hq8_lo : 444 ≤ q8 := le_trans (by omega) l8
  have hq9_lo : 445 ≤ q9 := le_trans (by omega) l9
  set A1 := 1155 * q5
  have hB1 : Band3 A1.properDivisors := band3_1155_pow hp5 h441 h1144 e5
  have hc1155_5 : Nat.Coprime 1155 q5 := (coprime_1155_of_gt11 hp5 (by omega)).pow_right _
  have hS1 : 1149 * q5 ≤ ∑ d ∈ A1.properDivisors, d := properDivisors_sum_1155_mul hc1155_5
  have hc6_1 : Nat.Coprime p6 A1 :=
    (coprime_1155_of_gt11 hp6 (by omega)).symm.mul_right (cp p5 p6 hp5 hp6 h56 e5)
  have hB2 : Band3 (A1 * q6).properDivisors :=
    band3_mul_prime_pow (by omega) ⟨385 * q5, by dsimp [A1]; ring⟩ (by omega) hB1
      hp6 (by omega) hc6_1 (by omega) e6
  set A2 := A1 * q6
  have hA2_eq : A2 = 1155 * (q5 * q6) := by dsimp [A2, A1]; ring
  have hc1155_56 : Nat.Coprime 1155 (q5 * q6) :=
    hc1155_5.mul_right ((coprime_1155_of_gt11 hp6 (by omega)).pow_right _)
  have hS2 : 1149 * (q5 * q6) ≤ ∑ d ∈ A2.properDivisors, d := by
    rw [hA2_eq]; exact properDivisors_sum_1155_mul hc1155_56
  have hq56_lo : 441 * 442 ≤ q5 * q6 := Nat.mul_le_mul hq5_lo hq6_lo
  have hp7_bd : 2 * p7 + 5 ≤ ∑ d ∈ A2.properDivisors, d := by
    by_contra hgt
    have hp7_big : 100000000 ≤ p7 := by omega
    have h789 : 100000000 ^ 3 ≤ q7 * (q8 * q9) := by
      have a7 : 100000000 ≤ q7 := le_trans hp7_big l7
      have a8 : 100000000 ≤ q8 := le_trans (by omega) l8
      have a9 : 100000000 ≤ q9 := le_trans (by omega) l9
      calc 100000000 ^ 3 = 100000000 * (100000000 * 100000000) := by ring
        _ ≤ q7 * (q8 * q9) := Nat.mul_le_mul a7 (Nat.mul_le_mul a8 a9)
    have hbig : 1155 * (441 * 442) * 100000000 ^ 3 ≤
        1155 * (q5 * (q6 * (q7 * (q8 * q9)))) := by
      have hm := Nat.mul_le_mul hq56_lo h789
      calc 1155 * (441 * 442) * 100000000 ^ 3 = 1155 * (441 * 442 * 100000000 ^ 3) := by ring
        _ ≤ 1155 * (q5 * q6 * (q7 * (q8 * q9))) := Nat.mul_le_mul_left 1155 hm
        _ = 1155 * (q5 * (q6 * (q7 * (q8 * q9)))) := by ring
    have hcap : 10 ^ 21 ≤ 1155 * (441 * 442) * 100000000 ^ 3 := by decide
    omega
  have hc7_2 : Nat.Coprime p7 A2 :=
    ((coprime_1155_of_gt11 hp7 (by omega)).symm.mul_right (cp p5 p7 hp5 hp7 (by omega) e5)).mul_right
      (cp p6 p7 hp6 hp7 h67 e6)
  have hB3 : Band3 (A2 * q7).properDivisors :=
    band3_mul_prime_pow (by omega) ⟨385 * (q5 * q6), by rw [hA2_eq]; ring⟩
      (by omega) hB2 hp7 (by omega) hc7_2 hp7_bd e7
  set A3 := A2 * q7
  have hA3_eq : A3 = 1155 * (q5 * q6 * q7) := by dsimp [A3, A2, A1]; ring
  have hc1155_57 : Nat.Coprime 1155 (q5 * q6 * q7) :=
    hc1155_56.mul_right ((coprime_1155_of_gt11 hp7 (by omega)).pow_right _)
  have hS3 : 1149 * (q5 * q6 * q7) ≤ ∑ d ∈ A3.properDivisors, d := by
    rw [hA3_eq]; exact properDivisors_sum_1155_mul hc1155_57
  have hq57_lo : 441 * 442 * 443 ≤ q5 * q6 * q7 := Nat.mul_le_mul hq56_lo hq7_lo
  have hp8_bd : 2 * p8 + 5 ≤ ∑ d ∈ A3.properDivisors, d := by
    by_contra hgt
    have hp8_big : 40000000000 ≤ p8 := by omega
    have h89' : 40000000000 ^ 2 ≤ q8 * q9 := by
      calc 40000000000 ^ 2 = 40000000000 * 40000000000 := by ring
        _ ≤ q8 * q9 := Nat.mul_le_mul (le_trans hp8_big l8) (le_trans (by omega) l9)
    have hbig : 1155 * (441 * 442 * 443) * 40000000000 ^ 2 ≤
        1155 * (q5 * (q6 * (q7 * (q8 * q9)))) := by
      have hm := Nat.mul_le_mul hq57_lo h89'
      calc 1155 * (441 * 442 * 443) * 40000000000 ^ 2 = 1155 * (441 * 442 * 443 * 40000000000 ^ 2) := by ring
        _ ≤ 1155 * (q5 * q6 * q7 * (q8 * q9)) := Nat.mul_le_mul_left 1155 hm
        _ = 1155 * (q5 * (q6 * (q7 * (q8 * q9)))) := by ring
    have hcap : 10 ^ 21 ≤ 1155 * (441 * 442 * 443) * 40000000000 ^ 2 := by decide
    omega
  have hc8_3 : Nat.Coprime p8 A3 :=
    (((coprime_1155_of_gt11 hp8 (by omega)).symm.mul_right (cp p5 p8 hp5 hp8 (by omega) e5)).mul_right
      (cp p6 p8 hp6 hp8 (by omega) e6)).mul_right (cp p7 p8 hp7 hp8 h78 e7)
  have hB4 : Band3 (A3 * q8).properDivisors :=
    band3_mul_prime_pow (by omega) ⟨385 * (q5 * q6 * q7), by rw [hA3_eq]; ring⟩
      (by omega) hB3 hp8 (by omega) hc8_3 hp8_bd e8
  set A4 := A3 * q8
  have hA4_eq : A4 = 1155 * (q5 * q6 * q7 * q8) := by dsimp [A4, A3, A2, A1]; ring
  have hc1155_58 : Nat.Coprime 1155 (q5 * q6 * q7 * q8) :=
    hc1155_57.mul_right ((coprime_1155_of_gt11 hp8 (by omega)).pow_right _)
  have hS4 : 1149 * (q5 * q6 * q7 * q8) ≤ ∑ d ∈ A4.properDivisors, d := by
    rw [hA4_eq]; exact properDivisors_sum_1155_mul hc1155_58
  have hq58_lo : 441 * 442 * 443 * 444 ≤ q5 * q6 * q7 * q8 := Nat.mul_le_mul hq57_lo hq8_lo
  have hp9_bd : 2 * p9 + 5 ≤ ∑ d ∈ A4.properDivisors, d := by
    by_contra hgt
    have hp9_big : 1000000000 ≤ p9 := by omega
    have hbig : 1155 * (441 * 442 * 443 * 444) * 1000000000 ≤
        1155 * (q5 * (q6 * (q7 * (q8 * q9)))) := by
      have hm := Nat.mul_le_mul hq58_lo (le_trans hp9_big l9)
      calc 1155 * (441 * 442 * 443 * 444) * 1000000000 = 1155 * (441 * 442 * 443 * 444 * 1000000000) := by ring
        _ ≤ 1155 * (q5 * q6 * q7 * q8 * q9) := Nat.mul_le_mul_left 1155 hm
        _ = 1155 * (q5 * (q6 * (q7 * (q8 * q9)))) := by ring
    have hcap : 10 ^ 21 ≤ 1155 * (441 * 442 * 443 * 444) * 1000000000 := by decide
    omega
  have hc9_4 : Nat.Coprime p9 A4 :=
    ((((coprime_1155_of_gt11 hp9 (by omega)).symm.mul_right (cp p5 p9 hp5 hp9 (by omega) e5)).mul_right
      (cp p6 p9 hp6 hp9 (by omega) e6)).mul_right (cp p7 p9 hp7 hp9 (by omega) e7)).mul_right
      (cp p8 p9 hp8 hp9 h89 e8)
  have hB5 : Band3 (A4 * q9).properDivisors :=
    band3_mul_prime_pow (by omega) ⟨385 * (q5 * q6 * q7 * q8), by rw [hA4_eq]; ring⟩
      (by omega) hB4 hp9 (by omega) hc9_4 hp9_bd e9
  set m := q5 * (q6 * (q7 * (q8 * q9)))
  set n := 1155 * m
  have hA5_eq : A4 * q9 = n := by dsimp [n, m, A4, A3, A2, A1]; ring
  rw [hA5_eq] at hB5
  have hcm : Nat.Coprime 1155 m :=
    ((coprime_1155_of_gt11 hp5 (by omega)).pow_right _).mul_right
      (((coprime_1155_of_gt11 hp6 (by omega)).pow_right _).mul_right
        (((coprime_1155_of_gt11 hp7 (by omega)).pow_right _).mul_right
          (((coprime_1155_of_gt11 hp8 (by omega)).pow_right _).mul_right
            ((coprime_1155_of_gt11 hp9 (by omega)).pow_right _))))
  have hsig_n : sigma 1 n = 2304 * sigma 1 m := by
    dsimp only [n]; rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcm, sigma_1155]
  have hab : 2 * n < sigma 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hweird.1
  have hsum_n : ∑ d ∈ n.properDivisors, d + n = sigma 1 n := sum_properDivisors_eq
  have hE_ge : 3 ≤ sigma 1 n - 2 * n := by
    have : 2 * n = 2310 * m := by dsimp only [n]; ring
    omega
  have hn_ge3 : 3 ≤ n := by
    have hm1 : 1 ≤ m := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))))
    dsimp only [n]; omega
  obtain ⟨T, hTn, hTs⟩ := hB5 (sigma 1 n - 2 * n) hE_ge (by omega)
  have hpp : n.Pseudoperfect := by
    refine ⟨by omega, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
    have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hTn
    omega
  exact hweird.2 hpp

end OMA_Erdos470_H4_R2_H3_R2_H2_R1_H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1.H1 := by
  intro xs ys hup ⟨hfa, hfold, hlen⟩ _ n hlt hweird _
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩
  · cases hfa
  · cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · rcases hfa with _ | ⟨h0, hfa⟩
    rcases hfa with _ | ⟨h1, hfa⟩
    rcases hfa with _ | ⟨h2, hfa⟩
    rcases hfa with _ | ⟨h3, _⟩
    rcases x0 with ⟨a0, b0⟩; rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩; rcases x3 with ⟨a3, b3⟩
    have ha0 : a0 = 3 := h0.2.1.symm; have hb0 : b0 = 1 := (h0.2.2.2 rfl).symm
    have ha1 : a1 = 5 := h1.2.1.symm; have hb1 : b1 = 1 := (h1.2.2.2 rfl).symm
    have ha2 : a2 = 7 := h2.2.1.symm; have hb2 : b2 = 1 := (h2.2.2.2 rfl).symm
    have ha3 : a3 = 11 := h3.2.1.symm; have hb3 : b3 = 1 := (h3.2.2.2 rfl).symm
    subst ha0; subst hb0; subst ha1; subst hb1; subst ha2; subst hb2; subst ha3; subst hb3
    rcases ys with _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | ⟨y8, _ | ⟨y9, _ | _⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases y5 with ⟨p5, e5⟩; rcases y6 with ⟨p6, e6⟩; rcases y7 with ⟨p7, e7⟩
      rcases y8 with ⟨p8, e8⟩; rcases y9 with ⟨p9, e9⟩
      simp only [List.foldr_cons, List.foldr_nil] at hfold
      rcases hfold with ⟨h441, _, hp5, _, he5, h56, _, hp6, _, he6, h67, _, hp7, _, he7,
        h78, _, hp8, _, he8, h89, _, hp9, _, he9, _⟩
      have hp5_lt : p5 < 1145 := by
        rcases hup with h0 | hup
        · omega
        · exact hup (p5, e5) (by simp)
      have hprod_eq : n = 1155 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))) := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, pow_one, mul_one]
        ring
      rw [hprod_eq] at hlt hweird
      exact OMA_Erdos470_H4_R2_H3_R2_H2_R1_H1.close_five_primes hp5 hp6 hp7 hp8 hp9
        h441 (by omega) (by omega) (by omega) (by omega) (by omega)
        he5 he6 he7 he8 he9 hlt hweird
    · simp at hlen
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
