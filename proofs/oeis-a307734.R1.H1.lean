import OMAReductions.R_oeis_a307734_R1

open OMA.S_oeis_a307734

private noncomputable def exps (m : ℕ) : Multiset ℕ :=
  m.primeFactors.val.map fun p => m.factorization p

private noncomputable def mu (s : Multiset ℕ) : Multiset ℕ :=
  s.toFinset.val.map fun x => s.count x

private lemma exps_pos {m x : ℕ} (hx : x ∈ exps m) : 0 < x := by
  simp only [exps, Multiset.mem_map, Finset.mem_val, Nat.mem_primeFactors] at hx
  obtain ⟨p, ⟨hp, _, hm0⟩, rfl⟩ := hx
  exact hp.factorization_pos_of_dvd hm0 (by assumption)

private lemma exps_nonempty {m : ℕ} (hm : 1 < m) : exps m ≠ 0 := by
  obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, by omega⟩
  exact Multiset.card_pos.mp (by
    rw [exps, Multiset.card_map]
    exact Finset.card_pos.mpr ⟨p, hmem⟩)

private lemma mu_pos {s : Multiset ℕ} {x : ℕ} (hx : x ∈ mu s) : 0 < x := by
  simp only [mu, Multiset.mem_map, Finset.mem_val, Multiset.mem_toFinset] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact Multiset.count_pos.mpr hy

private lemma mu_nonempty {s : Multiset ℕ} (hs : s ≠ 0) : mu s ≠ 0 := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hs
  intro h0
  have hmem : s.count x ∈ mu s := by
    simp only [mu, Multiset.mem_map, Finset.mem_val, Multiset.mem_toFinset]
    exact ⟨x, hx, rfl⟩
  rw [h0] at hmem
  exact Multiset.notMem_zero _ hmem

private lemma mu_sum (s : Multiset ℕ) : (mu s).sum = s.card := by
  simp only [mu]
  exact Multiset.toFinset_sum_count_eq s

private lemma finset_pos_sum_bound (t : Finset ℕ) (ht : ∀ y ∈ t, 0 < y) :
    t.card * (t.card + 1) ≤ 2 * ∑ y ∈ t, y := by
  induction hn : t.card using Nat.strong_induction_on generalizing t with
  | h k ih =>
    rcases k with _ | k
    · simp [Finset.card_eq_zero.mp hn]
    · have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      set m := t.max' hne
      have hm_mem : m ∈ t := t.max'_mem hne
      have hsub : t ⊆ Finset.Icc 1 m := fun y hy =>
        Finset.mem_Icc.mpr ⟨ht y hy, t.le_max' y hy⟩
      have hcard_le : k + 1 ≤ m := by
        calc k + 1 = t.card := hn.symm
          _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
          _ = m := by simp
      have herase_card : (t.erase m).card = k := by
        rw [Finset.card_erase_of_mem hm_mem, hn]; omega
      have hih := ih k (by omega) (t.erase m) (fun y hy => ht y (Finset.mem_of_mem_erase hy)) herase_card
      have hsum : ∑ y ∈ t, y = ∑ y ∈ t.erase m, y + m :=
        (Finset.add_sum_erase t _ hm_mem).symm.trans (add_comm _ _)
      rw [hsum]
      nlinarith

private lemma mu_two_bound (s : Multiset ℕ) :
    (mu (mu s)).card * ((mu (mu s)).card + 1) ≤ 2 * s.card := by
  have hcard : (mu (mu s)).card = (mu s).toFinset.card := Multiset.card_map _ _
  rw [hcard]
  have hbound := finset_pos_sum_bound (mu s).toFinset (fun y hy =>
    mu_pos (Multiset.mem_toFinset.mp hy))
  have hsum_le : ∑ y ∈ (mu s).toFinset, y ≤ (mu s).sum := by
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le (mu s))
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
    conv_rhs => rw [ht, Multiset.sum_add]
    exact Nat.le_add_right _ _
  rw [mu_sum] at hsum_le
  omega

private lemma frequencyStep_gt_one {m : ℕ} (hm : 1 < m) : 1 < frequencyStep m := by
  obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, by omega⟩
  have hpos : ∀ q ∈ m.primeFactors, 0 < Nat.nth Nat.Prime (m.factorization q - 1) :=
    fun q _ => (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos
  have hge : Nat.nth Nat.Prime (m.factorization p - 1) ≤ frequencyStep m := by
    unfold frequencyStep
    exact Finset.single_le_prod' (fun q hq => Nat.succ_le_of_lt (hpos q hq)) hmem
  have hp2 : 2 ≤ Nat.nth Nat.Prime (m.factorization p - 1) :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).two_le
  omega

private lemma frequencyStep_iter_gt_one {m : ℕ} (hm : 1 < m) (j : ℕ) :
    1 < frequencyStep^[j] m := by
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact frequencyStep_gt_one ih

private lemma exps_frequencyStep (m : ℕ) : exps (frequencyStep m) = mu (exps m) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [exps, mu, frequencyStep]
  by_cases hm1 : m = 1
  · subst hm1; simp [exps, mu, frequencyStep]
  let g : ℕ → ℕ := fun e => Nat.nth Nat.Prime (e - 1)
  have hg_prime : ∀ e, (g e).Prime := fun e => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hg_ne : ∀ p ∈ m.primeFactors, g (m.factorization p) ≠ 0 :=
    fun p _ => (hg_prime _).ne_zero
  have hg_inj : Set.InjOn g (exps m).toFinset := by
    intro a ha b hb hab
    have ha1 : 1 ≤ a := exps_pos (Multiset.mem_toFinset.mp ha)
    have hb1 : 1 ≤ b := exps_pos (Multiset.mem_toFinset.mp hb)
    have hsub : a - 1 = b - 1 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hab
    omega
  have hfac : (frequencyStep m).factorization =
      ∑ p ∈ m.primeFactors, Finsupp.single (g (m.factorization p)) 1 := by
    unfold frequencyStep
    rw [Nat.factorization_prod hg_ne]
    exact Finset.sum_congr rfl fun p _ => (hg_prime _).factorization
  have hfs_ne : frequencyStep m ≠ 0 := by
    unfold frequencyStep
    exact Finset.prod_ne_zero_iff.mpr hg_ne
  have hpf : (frequencyStep m).primeFactors = (exps m).toFinset.image g := by
    ext q
    rw [Nat.mem_primeFactors, Finset.mem_image]
    constructor
    · rintro ⟨hq, hqd, _⟩
      unfold frequencyStep at hqd
      obtain ⟨p, hp_mem, hqp⟩ :=
        (hq.prime.dvd_finsetProd_iff (fun p => g (m.factorization p))).mp hqd
      have hq_eq : g (m.factorization p) = q :=
        ((Nat.dvd_prime (hg_prime _)).mp hqp).resolve_left hq.ne_one |>.symm
      refine ⟨m.factorization p, Multiset.mem_toFinset.mpr ?_, hq_eq⟩
      simp only [exps, Multiset.mem_map, Finset.mem_val]
      exact ⟨p, hp_mem, rfl⟩
    · rintro ⟨e, he, rfl⟩
      have he_mem : e ∈ exps m := Multiset.mem_toFinset.mp he
      simp only [exps, Multiset.mem_map, Finset.mem_val] at he_mem
      obtain ⟨p, hp_mem, hpe⟩ := he_mem
      refine ⟨hg_prime e, ?_, hfs_ne⟩
      unfold frequencyStep
      rw [← hpe]
      exact Finset.dvd_prod_of_mem _ hp_mem
  have hcount : ∀ e ∈ (exps m).toFinset,
      (frequencyStep m).factorization (g e) = (exps m).count e := by
    intro e he
    rw [hfac, Finsupp.finsetSum_apply]
    have he1 : 1 ≤ e := exps_pos (Multiset.mem_toFinset.mp he)
    have hsum1 : ∑ p ∈ m.primeFactors, (Finsupp.single (g (m.factorization p)) 1) (g e) =
        ∑ p ∈ m.primeFactors, if m.factorization p = e then 1 else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finsupp.single_apply]
      have hp1 : 1 ≤ m.factorization p := by
        have hmem : m.factorization p ∈ exps m := by
          simp only [exps, Multiset.mem_map, Finset.mem_val]
          exact ⟨p, hp, rfl⟩
        exact exps_pos hmem
      by_cases hpe : m.factorization p = e
      · rw [if_pos hpe, if_pos (by rw [hpe])]
      · have hgne : g (m.factorization p) ≠ g e := by
          intro hgg
          have hsub : m.factorization p - 1 = e - 1 :=
            (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hgg
          omega
        rw [if_neg hpe, if_neg hgne]
    rw [hsum1, Finset.sum_boole, Nat.cast_id]
    simp only [exps, Multiset.count_map]
    change (Multiset.filter (fun p => m.factorization p = e) m.primeFactors.val).card = _
    congr 1
    ext p
    simp [eq_comm]
  rw [exps, hpf, Finset.image_val_of_injOn hg_inj, Multiset.map_map]
  unfold mu
  refine Multiset.map_congr rfl fun e he => ?_
  exact hcount e (Finset.mem_val.mp he)

private lemma exps_iter (m j : ℕ) : exps (frequencyStep^[j] m) = mu^[j] (exps m) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', exps_frequencyStep, ih]

private lemma prime_iff_exps {k : ℕ} (hk : 1 < k) : k.Prime ↔ exps k = {1} := by
  constructor
  · intro hp
    simp [exps, hp.primeFactors, hp.factorization]
  · intro hex
    have hcard : k.primeFactors.card = 1 := by
      have := congrArg Multiset.card hex
      simpa [exps, Multiset.card_map] using this
    obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp hcard
    have hp_mem : p ∈ k.primeFactors := by rw [hp_set]; exact Finset.mem_singleton_self p
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hfac1 : k.factorization p = 1 := by
      have hex' : ({k.factorization p} : Multiset ℕ) = {1} := by
        simpa [exps, hp_set] using hex
      simpa using hex'
    have hprod : k.factorization.prod (fun q e => q ^ e) = k :=
      Nat.prod_factorization_pow_eq_self (by omega : k ≠ 0)
    have hsupp : k.factorization.support = {p} := by
      rw [Nat.support_factorization, hp_set]
    rw [Finsupp.prod, hsupp, Finset.prod_singleton, hfac1, pow_one] at hprod
    rw [← hprod]
    exact hp_prime

private lemma mu_singleton (c : ℕ) : mu {c} = {1} := by
  simp [mu]

private lemma mu_card_eq_one_iff {s : Multiset ℕ} (_hs : s ≠ 0) (h1 : (mu s).card = 1) :
    mu s = {s.card} := by
  have htf : s.toFinset.card = 1 := by
    rw [mu, Multiset.card_map] at h1
    exact h1
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp htf
  have hsum : s.count c = s.card := by
    have := mu_sum s
    simpa [mu, hc] using this
  simp [mu, hc, hsum]

theorem OMA.solution : OMA.R_oeis_a307734_R1.H1 := by
  intro m hm
  let w : ℕ → ℕ := fun j => (mu^[j] (exps m)).card
  have hbound : ∀ j, w (j + 2) * (w (j + 2) + 1) ≤ 2 * w j := by
    intro j
    change (mu^[j + 2] (exps m)).card * ((mu^[j + 2] (exps m)).card + 1) ≤ 2 * (mu^[j] (exps m)).card
    rw [show j + 2 = 2 + j by omega, Function.iterate_add_apply]
    exact mu_two_bound (mu^[j] (exps m))
  refine ⟨hbound, ?_⟩
  have hne : ∀ j, mu^[j] (exps m) ≠ 0 := by
    intro j
    induction j with
    | zero => exact exps_nonempty hm
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact mu_nonempty ih
  have hw_pos : ∀ j, 1 ≤ w j := fun j => Multiset.card_pos.mpr (hne j)
  have hw_stay : ∀ j, w j = 1 → w (j + 1) = 1 := by
    intro j hj
    obtain ⟨c, hc⟩ := Multiset.card_eq_one.mp hj
    change (mu^[j + 1] (exps m)).card = 1
    rw [Function.iterate_succ_apply', hc, mu_singleton]
    simp
  have hw_mono_ge : ∀ a b, a ≤ b → w a = 1 → w b = 1 := by
    intro a b hab ha
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simpa using ha
    | succ d ih =>
      rw [← Nat.add_assoc]
      exact hw_stay _ (ih (by omega))
  have hw_drop : ∀ j, 1 < w j → w (j + 2) < w j := by
    intro j hj
    have hb := hbound j
    by_contra! hge
    have hmul : w j * (w j + 1) ≤ w (j + 2) * (w (j + 2) + 1) := by nlinarith
    nlinarith
  have hex_one : ∃ j, w j = 1 := by
    by_contra! hall
    have hge2 : ∀ j, 2 ≤ w j := fun j => by have := hall j; have := hw_pos j; omega
    have hdec : ∀ v, ∀ j, w j ≤ v → False := by
      intro v
      induction v using Nat.strong_induction_on with
      | h v ih =>
        intro j hjv
        exact ih (w (j + 2)) (lt_of_lt_of_le (hw_drop j (hge2 j)) hjv) (j + 2) le_rfl
    exact hdec (w 0) 0 le_rfl
  classical
  let j0 := Nat.find hex_one
  have hj0_eq : w j0 = 1 := Nat.find_spec hex_one
  have hj0_lt : ∀ j < j0, 1 < w j := by
    intro j hj
    have hne1 : w j ≠ 1 := Nat.find_min hex_one hj
    have := hw_pos j
    omega
  have hnot_prime_of_gt : ∀ j, 1 < w j → ¬ (frequencyStep^[j] m).Prime := by
    intro j hj hp
    have hex1 := (prime_iff_exps (frequencyStep_iter_gt_one hm j)).mp hp
    rw [exps_iter] at hex1
    have hc : w j = 1 := by change (mu^[j] (exps m)).card = 1; rw [hex1]; simp
    omega
  by_cases hj0_zero : j0 = 0
  · have hw_all : ∀ j, w j = 1 := fun j => hw_mono_ge 0 j (Nat.zero_le j) (hj0_zero ▸ hj0_eq)
    by_cases hmp : m.Prime
    · refine ⟨1, Or.inr ⟨hm, 0, rfl, hmp, fun i hi => by omega⟩, ?_⟩
      intro j
      change 1 < w j ↔ j + 2 < 1
      have := hw_all j
      omega
    · obtain ⟨c, hc⟩ := Multiset.card_eq_one.mp (hw_all 0)
      change exps m = {c} at hc
      have hex1 : exps (frequencyStep^[1] m) = {1} := by
        rw [exps_iter, Function.iterate_one, hc, mu_singleton]
      have hp1 : (frequencyStep^[1] m).Prime :=
        (prime_iff_exps (frequencyStep_iter_gt_one hm 1)).mpr hex1
      refine ⟨2, Or.inr ⟨hm, 1, rfl, hp1, fun i hi => ?_⟩, fun j => ?_⟩
      · obtain rfl : i = 0 := by omega
        simpa using hmp
      · change 1 < w j ↔ j + 2 < 2
        have := hw_all j
        omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0_zero
    have hwk : 1 < w k := hj0_lt k (by omega)
    have hwk1 : (mu (mu^[k] (exps m))).card = 1 := by
      rw [← Function.iterate_succ_apply' mu k (exps m), ← hk]
      exact hj0_eq
    have hex_k1 : exps (frequencyStep^[k + 1] m) = {w k} := by
      rw [exps_iter, Function.iterate_succ_apply']
      exact mu_card_eq_one_iff (hne k) hwk1
    have hnot_k1 : ¬ (frequencyStep^[k + 1] m).Prime := by
      intro hp
      have h1 := (prime_iff_exps (frequencyStep_iter_gt_one hm (k + 1))).mp hp
      rw [hex_k1] at h1
      have h2 : w k = 1 := by simpa using h1
      omega
    have hex_k2 : exps (frequencyStep^[k + 2] m) = {1} := by
      rw [exps_iter, show k + 2 = (k + 1) + 1 by omega, Function.iterate_succ_apply',
        ← exps_iter, hex_k1, mu_singleton]
    have hp_k2 : (frequencyStep^[k + 2] m).Prime :=
      (prime_iff_exps (frequencyStep_iter_gt_one hm (k + 2))).mpr hex_k2
    refine ⟨k + 3, Or.inr ⟨hm, k + 2, rfl, hp_k2, fun i hi => ?_⟩, fun j => ?_⟩
    · by_cases hik : i = k + 1
      · subst hik; exact hnot_k1
      · exact hnot_prime_of_gt i (hj0_lt i (by omega))
    · change 1 < w j ↔ j + 2 < k + 3
      constructor
      · intro hgt
        by_contra! hge
        have hw1 := hw_mono_ge j0 j (by omega) hj0_eq
        omega
      · intro hlt
        exact hj0_lt j (by omega)
