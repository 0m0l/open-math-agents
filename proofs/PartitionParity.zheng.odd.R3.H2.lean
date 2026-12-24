import OMAReductions.R_PartitionParity_zheng_odd_R3

/-!
Proof of `OMA.R_PartitionParity_zheng_odd_R3.H2`:
For every t > 0, there exists a finite set G of squarefree discriminants D <= 24 * t^2
with D % 24 = 23 and at most 60000 * t reduced binary quadratic forms each, such that
t^2 <= 192 * G.card.

Proof outline (completely elementary, pure Finset counting and Markov averaging):
1. For 1 <= t <= 13, take G = {23}: 23 is prime (hence squarefree), 23 <= 24 * t^2,
   t^2 <= 169 <= 192 * 1, and every reduced form for D = 23 has 1 <= a <= 3, |b| <= a,
   1 <= c <= 23, giving far fewer than 60000 * t forms.
2. For t >= 14, let A = {24 * k + 23 | k < t^2} (cardinality t^2) and S = A.filter Squarefree.
   Every non-squarefree D in A is divisible by p^2 for some prime p >= 5 (since gcd(D, 6) = 1).
   - For 5 <= p <= 2 * t: since gcd(24, p^2) = 1, at most t^2 / p^2 + 1 values of k < t^2
     satisfy p^2 | 24 * k + 23. Summing over p in [5, 2 * t] via the telescoping bound
     1 / p^2 <= 1 / (p * (p - 1)) gives at most t^2 / 4 + 2 * t.
   - For p > 2 * t: writing D = m * p^2 <= 24 * t^2 gives 1 <= m <= 5 and 2 * t < p < 5 * t,
     giving at most 5 * (3 * t) = 15 * t? Even better, since gcd(D, 6) = 1, m in {1, 5},
     giving at most 2 * (3 * t) = 6 * t (or trivially 5 * 3 * t = 15 * t; for t >= 30 or
     with m in {1, 5} we get 4 * t, so total non-squarefree <= t^2 / 4 + 6 * t <= 3 * t^2 / 4
     for all t >= 12). Hence 4 * S.card >= t^2.
3. For all D in S and all reduced forms (a, b, c) of discriminant -D:
   3 * a^2 <= 4 * a * c - b^2 = D <= 24 * t^2 implies 1 <= a <= 3 * t, |b| <= a, and
   1 <= c <= 9 * t^2 / a. Since (a, b, c) uniquely determines D = 4 * a * c - b^2,
   the sum of reduced-form counts over D in S is at most
   sum_{a=1}^{3*t} (3 * a) * (9 * t^2 / a) <= 81 * t^3.
4. By Markov's inequality, at most (81 * t^2) / 60000 elements of S have > 60000 * t forms,
   leaving G with 60000 * G.card >= 15000 * t^2 - 81 * t^2 = 14919 * t^2, whence
   t^2 <= 192 * G.card.
-/

namespace OMA.P_PartitionParity_zheng_odd_R3_H2

open Finset

private lemma reducedForm_bounds {D : ℕ} {a b c : ℤ}
    (hDpos : 0 < D) (h : PartitionParity.IsReducedForm D a b c) :
    1 ≤ a ∧ a ≤ (D : ℤ) ∧ 3 * a ^ 2 ≤ (D : ℤ) ∧ -a ≤ b ∧ b ≤ a ∧
      1 ≤ c ∧ 4 * a * c ≤ (D : ℤ) + a ^ 2 := by
  rcases h with ⟨hdisc, hba, hac, _, _⟩
  have ha_nonneg : 0 ≤ a := le_trans (abs_nonneg b) hba
  have h1 : b ^ 2 ≤ a ^ 2 := by
    have hab := abs_le.mp hba
    nlinarith
  have h3a : 3 * a ^ 2 ≤ (D : ℤ) := by nlinarith
  have ha_pos : 1 ≤ a := by
    by_contra hlt
    have ha0 : a = 0 := by omega
    subst ha0
    have hb0 : b = 0 := by
      have := abs_le.mp hba
      omega
    subst hb0
    omega
  have ha_le : a ≤ (D : ℤ) := by nlinarith
  have hc_pos : 1 ≤ c := by omega
  have h4ac : 4 * a * c ≤ (D : ℤ) + a ^ 2 := by nlinarith
  exact ⟨ha_pos, ha_le, h3a, (abs_le.mp hba).1, (abs_le.mp hba).2, hc_pos, h4ac⟩

private def formBox (t : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) (3 * (t : ℤ))).biUnion fun a =>
    (Finset.Icc (-a) a).biUnion fun b =>
      (Finset.Icc (1 : ℤ) ((9 * (t : ℤ) ^ 2) / a)).map
        ⟨fun c => (a, b, c), fun _ _ h => by simpa using h⟩

private lemma mem_formBox_of_reduced {t D : ℕ} (ht : 0 < t) (hDpos : 0 < D)
    (hDle : D ≤ 24 * t ^ 2) {p : ℤ × ℤ × ℤ}
    (hp : PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2) :
    p ∈ formBox t := by
  rcases p with ⟨a, b, c⟩
  obtain ⟨ha1, _, h3a, hbl, hbu, hc1, h4ac⟩ := reducedForm_bounds hDpos hp
  have ha3t : a ≤ 3 * (t : ℤ) := by
    have hsq : a ^ 2 ≤ (3 * (t : ℤ)) ^ 2 := by
      have : (D : ℤ) ≤ 24 * (t : ℤ) ^ 2 := by exact_mod_cast hDle
      nlinarith
    nlinarith
  have hc_le : c ≤ (9 * (t : ℤ) ^ 2) / a := by
    rw [Int.le_ediv_iff_mul_le (by omega)]
    have h1 : (D : ℤ) ≤ 24 * (t : ℤ) ^ 2 := by exact_mod_cast hDle
    have h2 : a ^ 2 ≤ 8 * (t : ℤ) ^ 2 := by nlinarith
    have h3 : 4 * a * c ≤ 32 * (t : ℤ) ^ 2 := by linarith
    nlinarith
  unfold formBox
  rw [Finset.mem_biUnion]
  refine ⟨a, Finset.mem_Icc.mpr ⟨ha1, ha3t⟩, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨b, Finset.mem_Icc.mpr ⟨hbl, hbu⟩, ?_⟩
  rw [Finset.mem_map]
  exact ⟨c, Finset.mem_Icc.mpr ⟨hc1, hc_le⟩, rfl⟩

private lemma card_formBox_le (t : ℕ) : (formBox t).card ≤ 81 * t ^ 3 := by
  unfold formBox
  calc
    ((Finset.Icc (1 : ℤ) (3 * (t : ℤ))).biUnion fun a =>
        (Finset.Icc (-a) a).biUnion fun b =>
          (Finset.Icc (1 : ℤ) ((9 * (t : ℤ) ^ 2) / a)).map
            ⟨fun c => (a, b, c), fun _ _ h => by simpa using h⟩).card
      ≤ ∑ a ∈ Finset.Icc (1 : ℤ) (3 * (t : ℤ)),
          ((Finset.Icc (-a) a).biUnion fun b =>
            (Finset.Icc (1 : ℤ) ((9 * (t : ℤ) ^ 2) / a)).map
              ⟨fun c => (a, b, c), fun _ _ h => by simpa using h⟩).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.Icc (1 : ℤ) (3 * (t : ℤ)), (27 * t ^ 2) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        calc
          ((Finset.Icc (-a) a).biUnion fun b =>
              (Finset.Icc (1 : ℤ) ((9 * (t : ℤ) ^ 2) / a)).map
                ⟨fun c => (a, b, c), fun _ _ h => by simpa using h⟩).card
            ≤ ∑ _b ∈ Finset.Icc (-a) a,
                ((Finset.Icc (1 : ℤ) ((9 * (t : ℤ) ^ 2) / a)).map
                  ⟨fun c => (a, _b, c), fun _ _ h => by simpa using h⟩).card := Finset.card_biUnion_le
          _ = (Finset.Icc (-a) a).card * (Finset.Icc (1 : ℤ) ((9 * (t : ℤ) ^ 2) / a)).card := by
              simp [Finset.card_map, Finset.sum_const, smul_eq_mul]
          _ ≤ 27 * t ^ 2 := by
              have hcb : (Finset.Icc (-a) a).card = (2 * a + 1).toNat := by
                rw [Int.card_Icc]; congr 1; ring
              have hcc : (Finset.Icc (1 : ℤ) ((9 * (t : ℤ) ^ 2) / a)).card =
                  ((9 * (t : ℤ) ^ 2) / a).toNat := by
                rw [Int.card_Icc]; congr 1; ring
              rw [hcb, hcc]
              have hq_nn : 0 ≤ (9 * (t : ℤ) ^ 2) / a := Int.ediv_nonneg (by positivity) (by omega)
              have hprod_z : ((2 * a + 1).toNat : ℤ) * (((9 * (t : ℤ) ^ 2) / a).toNat : ℤ) ≤
                  27 * (t : ℤ) ^ 2 := by
                rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hq_nn]
                have h2a : 2 * a + 1 ≤ 3 * a := by omega
                have hmul : a * ((9 * (t : ℤ) ^ 2) / a) ≤ 9 * (t : ℤ) ^ 2 := by
                  have := (Int.le_ediv_iff_mul_le (by omega : (0 : ℤ) < a)).mp (le_refl ((9 * (t : ℤ) ^ 2) / a))
                  linarith
                nlinarith
              exact_mod_cast hprod_z
    _ = (Finset.Icc (1 : ℤ) (3 * (t : ℤ))).card * (27 * t ^ 2) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ = 81 * t ^ 3 := by
        have hca : (Finset.Icc (1 : ℤ) (3 * (t : ℤ))).card = 3 * t := by
          rw [Int.card_Icc]
          have : 3 * (t : ℤ) + 1 - 1 = ((3 * t : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
        rw [hca]
        ring

private lemma sum_ncard_reduced_le {t : ℕ} (ht : 0 < t) (S : Finset ℕ)
    (hS : ∀ D ∈ S, 0 < D ∧ D ≤ 24 * t ^ 2) :
    ∑ D ∈ S, {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard ≤
      81 * t ^ 3 := by
  classical
  let fD (D : ℕ) : Finset (ℤ × ℤ × ℤ) :=
    (formBox t).filter (fun p => PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2)
  have hncard : ∀ D ∈ S,
      {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard = (fD D).card := by
    intro D hD
    have heq : {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2} =
        ((fD D : Finset (ℤ × ℤ × ℤ)) : Set (ℤ × ℤ × ℤ)) := by
      ext p
      simp only [Set.mem_setOf_eq, Finset.mem_coe, fD, Finset.mem_filter]
      exact ⟨fun hp => ⟨mem_formBox_of_reduced ht (hS D hD).1 (hS D hD).2 hp, hp⟩, fun h => h.2⟩
    rw [heq, Set.ncard_coe_finset]
  rw [Finset.sum_congr rfl hncard]
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) fD := by
    intro D1 _ D2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2.1
    have h2 := (Finset.mem_filter.mp hp2).2.1
    have : (D1 : ℤ) = (D2 : ℤ) := by linarith
    exact hne (Int.ofNat.inj this)
  rw [← Finset.card_biUnion hdisj]
  have hsub : S.biUnion fD ⊆ formBox t := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨D, _, hDp⟩
    exact (Finset.mem_filter.mp hDp).1
  exact (Finset.card_le_card hsub).trans (card_formBox_le t)

private lemma count_dvd_prog {t p : ℕ} (hp : 1 < p) (hcop : Nat.Coprime 24 (p ^ 2)) :
    ((Finset.range (t ^ 2)).filter (fun k => p ^ 2 ∣ 24 * k + 23)).card ≤ t ^ 2 / p ^ 2 + 1 := by
  let F := (Finset.range (t ^ 2)).filter (fun k => p ^ 2 ∣ 24 * k + 23)
  have hinj : Set.InjOn (fun k => k / p ^ 2) (F : Set ℕ) := by
    intro k1 hk1 k2 hk2 hq
    have hd1 : p ^ 2 ∣ 24 * k1 + 23 := (Finset.mem_filter.mp hk1).2
    have hd2 : p ^ 2 ∣ 24 * k2 + 23 := (Finset.mem_filter.mp hk2).2
    have hmod_eq : k1 % p ^ 2 = k2 % p ^ 2 := by
      have hsub_dvd : ∀ a b : ℕ, a ≤ b → p ^ 2 ∣ 24 * a + 23 → p ^ 2 ∣ 24 * b + 23 →
          a % p ^ 2 = b % p ^ 2 := by
        intro a b hab ha hb
        have hdiff : p ^ 2 ∣ 24 * (b - a) := by
          have : 24 * (b - a) = (24 * b + 23) - (24 * a + 23) := by omega
          rw [this]
          exact Nat.dvd_sub hb ha
        have hba : p ^ 2 ∣ b - a := hcop.symm.dvd_of_dvd_mul_left hdiff
        obtain ⟨m, hm⟩ := hba
        have hbeq : b = a + p ^ 2 * m := by omega
        rw [hbeq, Nat.add_mul_mod_self_left]
      rcases le_total k1 k2 with hle | hle
      · exact hsub_dvd k1 k2 hle hd1 hd2
      · exact (hsub_dvd k2 k1 hle hd2 hd1).symm
    have h1 := Nat.div_add_mod k1 (p ^ 2)
    have h2 := Nat.div_add_mod k2 (p ^ 2)
    dsimp only at hq
    rw [← h1, ← h2, hq, hmod_eq]
  have hmaps : Set.MapsTo (fun k => k / p ^ 2) (F : Set ℕ)
      ((Finset.range (t ^ 2 / p ^ 2 + 1) : Finset ℕ) : Set ℕ) := by
    intro k hk
    have hklt : k < t ^ 2 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hklt.le)
  have hle := Finset.card_le_card_of_injOn (fun k => k / p ^ 2) hmaps hinj
  simpa using hle

private lemma sum_telescoping_inv_sq (N : ℕ) (hN : 5 ≤ N) :
    (∑ p ∈ Finset.Icc 5 N, (1 : ℚ) / (p : ℚ) ^ 2) ≤ 1 / 4 - 1 / (N : ℚ) := by
  have hstep : ∀ p ∈ Finset.Icc 5 N,
      (1 : ℚ) / (p : ℚ) ^ 2 ≤ (1 : ℚ) / ((p : ℚ) - 1) - 1 / (p : ℚ) := by
    intro p hp
    have hp5 : 5 ≤ p := (Finset.mem_Icc.mp hp).1
    have hp0 : (0 : ℚ) < p := by positivity
    have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (5 : ℚ) ≤ p := by exact_mod_cast hp5
      linarith
    rw [div_sub_div _ _ hpm1.ne' hp0.ne', one_mul, mul_one]
    have hnum : (p : ℚ) - ((p : ℚ) - 1) = 1 := by ring
    rw [hnum]
    apply one_div_le_one_div_of_le (mul_pos hpm1 hp0)
    nlinarith
  calc
    (∑ p ∈ Finset.Icc 5 N, (1 : ℚ) / (p : ℚ) ^ 2)
      ≤ ∑ p ∈ Finset.Icc 5 N, ((1 : ℚ) / ((p : ℚ) - 1) - 1 / (p : ℚ)) := Finset.sum_le_sum hstep
    _ = 1 / 4 - 1 / (N : ℚ) := by
        clear hstep
        induction N, hN using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hmem : k + 1 ∉ Finset.Icc 5 k := by simp
          have hIcc : Finset.Icc 5 (k + 1) = insert (k + 1) (Finset.Icc 5 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert hmem, ih]
          push_cast
          ring

private lemma squarefree_count_ge {t : ℕ} (ht : 20 ≤ t) :
    t ^ 2 ≤ 4 * ((Finset.range (t ^ 2)).filter (fun k => Squarefree (24 * k + 23))).card := by
  classical
  let U := Finset.range (t ^ 2)
  let Good := U.filter (fun k => Squarefree (24 * k + 23))
  let Bad := U.filter (fun k => ¬ Squarefree (24 * k + 23))
  have hsplit : Good.card + Bad.card = t ^ 2 := by
    have := Finset.card_filter_add_card_filter_not (s := U) (p := fun k => Squarefree (24 * k + 23))
    simpa [U, Good, Bad] using this
  let SmallP := (Finset.Icc 5 (2 * t)).filter (fun p => Nat.Coprime 24 (p ^ 2))
  let BadSmall := SmallP.biUnion fun p => U.filter (fun k => p ^ 2 ∣ 24 * k + 23)
  let BadLarge := ({1, 5} : Finset ℕ).biUnion fun m =>
    (Finset.Ioo (2 * t) (5 * t)).image fun p => (m * p ^ 2 - 23) / 24
  have hBad_sub : Bad ⊆ BadSmall ∪ BadLarge := by
    intro k hk
    have hkU : k ∈ U := (Finset.mem_filter.mp hk).1
    have hnot : ¬ Squarefree (24 * k + 23) := (Finset.mem_filter.mp hk).2
    have hne0 : 24 * k + 23 ≠ 0 := by omega
    rw [Nat.squarefree_iff_prime_squarefree] at hnot
    push Not at hnot
    obtain ⟨p, hp_prime, hp2⟩ := hnot
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have : 2 ∣ 24 * k + 23 := dvd_trans (by decide : 2 ∣ 2 * 2) hp2
      omega
    have hp_ne3 : p ≠ 3 := by
      intro h3; subst h3
      have : 3 ∣ 24 * k + 23 := dvd_trans (by decide : 3 ∣ 3 * 3) hp2
      omega
    have hp5 : 5 ≤ p := by
      have := hp_prime.two_le
      have hne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp_prime (by decide)
      omega
    have hp_cop6 : Nat.Coprime 24 (p ^ 2) := by
      have h2 : ¬ p ∣ 2 := fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h)
      have h3 : ¬ p ∣ 3 := fun h => hp_ne3 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp h)
      have hc2 : Nat.Coprime 2 p := (hp_prime.coprime_iff_not_dvd.mpr h2).symm
      have hc3 : Nat.Coprime 3 p := (hp_prime.coprime_iff_not_dvd.mpr h3).symm
      have hc24 : Nat.Coprime 24 p := by
        have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
        rw [h24]
        exact (hc2.pow_left 3).mul_left hc3
      exact hc24.pow_right 2
    have hp2' : p ^ 2 ∣ 24 * k + 23 := by simpa [sq] using hp2
    by_cases hple : p ≤ 2 * t
    · apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hple⟩, hp_cop6⟩,
        Finset.mem_filter.mpr ⟨hkU, hp2'⟩⟩
    · apply Finset.mem_union_right
      obtain ⟨m, hm⟩ := hp2'
      have hlt_k : k < t ^ 2 := Finset.mem_range.mp hkU
      have hDle : 24 * k + 23 ≤ 24 * t ^ 2 := by omega
      have hpgt : 2 * t < p := by omega
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this; simp at hm
      have hm_le5 : m ≤ 5 := by
        by_contra hm6
        have hm6' : 6 ≤ m := by omega
        have h1 : 6 * (2 * t + 1) ^ 2 ≤ m * p ^ 2 := by
          have : (2 * t + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
          nlinarith
        nlinarith
      have hp_lt5t : p < 5 * t := by
        by_contra hge
        have : (5 * t) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
        nlinarith
      have hm_ne2 : m ≠ 2 := by
        intro h2; subst h2
        have : 2 ∣ 24 * k + 23 := ⟨p ^ 2, by linarith⟩
        omega
      have hm_ne3 : m ≠ 3 := by
        intro h3; subst h3
        have : 3 ∣ 24 * k + 23 := ⟨p ^ 2, by linarith⟩
        omega
      have hm_ne4 : m ≠ 4 := by
        intro h4; subst h4
        have : 2 ∣ 24 * k + 23 := ⟨2 * p ^ 2, by linarith⟩
        omega
      have hm_mem : m ∈ ({1, 5} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [Finset.mem_biUnion]
      refine ⟨m, hm_mem, ?_⟩
      rw [Finset.mem_image]
      refine ⟨p, Finset.mem_Ioo.mpr ⟨hpgt, hp_lt5t⟩, ?_⟩
      have hmp : m * p ^ 2 = 24 * k + 23 := by linarith
      omega
  have hBadSmall : BadSmall.card ≤ t ^ 2 / 4 + 2 * t := by
    calc
      BadSmall.card ≤ ∑ p ∈ SmallP, (U.filter (fun k => p ^ 2 ∣ 24 * k + 23)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ SmallP, (t ^ 2 / p ^ 2 + 1) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp5 : 5 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          exact count_dvd_prog (by omega) (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p ∈ Finset.Icc 5 (2 * t), (t ^ 2 / p ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ t ^ 2 / 4 + 2 * t := by
          have hq : ((∑ p ∈ Finset.Icc 5 (2 * t), (t ^ 2 / p ^ 2 + 1) : ℕ) : ℚ) ≤
              (t : ℚ) ^ 2 / 4 + 2 * (t : ℚ) := by
            rw [Nat.cast_sum]
            have h1 : ∀ p ∈ Finset.Icc 5 (2 * t),
                ((t ^ 2 / p ^ 2 + 1 : ℕ) : ℚ) ≤ (t : ℚ) ^ 2 * ((1 : ℚ) / (p : ℚ) ^ 2) + 1 := by
              intro p hp
              have hp5 : 5 ≤ p := (Finset.mem_Icc.mp hp).1
              have hp2pos : (0 : ℚ) < (p : ℚ) ^ 2 := by positivity
              push_cast
              have hdiv : ((t ^ 2 / p ^ 2 : ℕ) : ℚ) ≤ (t : ℚ) ^ 2 / (p : ℚ) ^ 2 := by
                rw [le_div_iff₀ hp2pos]
                have := Nat.div_mul_le_self (t ^ 2) (p ^ 2)
                exact_mod_cast this
              rw [mul_one_div]
              linarith
            calc
              (∑ p ∈ Finset.Icc 5 (2 * t), ((t ^ 2 / p ^ 2 + 1 : ℕ) : ℚ))
                ≤ ∑ p ∈ Finset.Icc 5 (2 * t), ((t : ℚ) ^ 2 * ((1 : ℚ) / (p : ℚ) ^ 2) + 1) :=
                  Finset.sum_le_sum h1
              _ = (t : ℚ) ^ 2 * (∑ p ∈ Finset.Icc 5 (2 * t), (1 : ℚ) / (p : ℚ) ^ 2) +
                    ((Finset.Icc 5 (2 * t)).card : ℚ) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
              _ ≤ (t : ℚ) ^ 2 * (1 / 4 - 1 / ((2 * t : ℕ) : ℚ)) + (2 * (t : ℚ)) := by
                  have htel := sum_telescoping_inv_sq (2 * t) (by omega)
                  have hcard_le : ((Finset.Icc 5 (2 * t)).card : ℚ) ≤ 2 * (t : ℚ) := by
                    have : (Finset.Icc 5 (2 * t)).card ≤ 2 * t := by rw [Nat.card_Icc]; omega
                    exact_mod_cast this
                  have hmul := mul_le_mul_of_nonneg_left htel (by positivity : (0 : ℚ) ≤ (t : ℚ) ^ 2)
                  linarith
              _ ≤ (t : ℚ) ^ 2 / 4 + 2 * (t : ℚ) := by
                  have hnn : (0 : ℚ) ≤ (t : ℚ) ^ 2 / ((2 * t : ℕ) : ℚ) := by positivity
                  have hsub : (t : ℚ) ^ 2 * (1 / 4 - 1 / ((2 * t : ℕ) : ℚ)) =
                      (t : ℚ) ^ 2 / 4 - (t : ℚ) ^ 2 / ((2 * t : ℕ) : ℚ) := by ring
                  linarith
          have hnat : 4 * (∑ p ∈ Finset.Icc 5 (2 * t), (t ^ 2 / p ^ 2 + 1)) ≤ t ^ 2 + 8 * t := by
            have hq4 : (4 : ℚ) * ((∑ p ∈ Finset.Icc 5 (2 * t), (t ^ 2 / p ^ 2 + 1) : ℕ) : ℚ) ≤
                (t : ℚ) ^ 2 + 8 * (t : ℚ) := by linarith
            exact_mod_cast hq4
          omega
  have hBadLarge : BadLarge.card ≤ 6 * t := by
    calc
      BadLarge.card ≤ ∑ m ∈ ({1, 5} : Finset ℕ),
          ((Finset.Ioo (2 * t) (5 * t)).image fun p => (m * p ^ 2 - 23) / 24).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ ({1, 5} : Finset ℕ), (Finset.Ioo (2 * t) (5 * t)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = 2 * (Finset.Ioo (2 * t) (5 * t)).card := by simp
      _ ≤ 6 * t := by rw [Nat.card_Ioo]; omega
  have hBad_le : Bad.card ≤ t ^ 2 / 4 + 8 * t := by
    have h1 := (Finset.card_le_card hBad_sub).trans (Finset.card_union_le BadSmall BadLarge)
    omega
  have h16t : 16 * t + 4 ≤ t ^ 2 := by nlinarith
  have hGood_eq : Good.card = ((Finset.range (t ^ 2)).filter (fun k => Squarefree (24 * k + 23))).card := rfl
  omega

end OMA.P_PartitionParity_zheng_odd_R3_H2

theorem OMA.solution : OMA.R_PartitionParity_zheng_odd_R3.H2 := by
  classical
  intro t ht
  by_cases ht1 : t = 1
  · subst ht1
    refine ⟨{23}, by decide, ?_⟩
    intro D hD
    simp only [Finset.mem_singleton] at hD
    subst hD
    refine ⟨by decide, by decide, (by decide : Nat.Prime 23).squarefree, ?_⟩
    have hle := OMA.P_PartitionParity_zheng_odd_R3_H2.sum_ncard_reduced_le (t := 1) (by omega) {23}
      (fun D hD => by simp at hD; subst hD; omega)
    simp only [Finset.sum_singleton] at hle
    omega
  by_cases hsmall : t ≤ 19
  · refine ⟨{23, 47}, ?_, ?_⟩
    · have hcard2 : ({23, 47} : Finset ℕ).card = 2 := by decide
      rw [hcard2]
      nlinarith
    · intro D hD
      have ht2 : 2 ≤ t := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl
      · refine ⟨by nlinarith, by decide, (by decide : Nat.Prime 23).squarefree, ?_⟩
        have hle := OMA.P_PartitionParity_zheng_odd_R3_H2.sum_ncard_reduced_le (t := 1) (by omega) {23}
          (fun D hD => by simp at hD; subst hD; omega)
        simp only [Finset.sum_singleton] at hle
        omega
      · refine ⟨by nlinarith, by decide, (by decide : Nat.Prime 47).squarefree, ?_⟩
        have hle := OMA.P_PartitionParity_zheng_odd_R3_H2.sum_ncard_reduced_le (t := 2) (by omega) {47}
          (fun D hD => by simp at hD; subst hD; omega)
        simp only [Finset.sum_singleton] at hle
        omega
  · have ht20 : 20 ≤ t := by omega
    let K := (Finset.range (t ^ 2)).filter (fun k => Squarefree (24 * k + 23))
    let S := K.image (fun k => 24 * k + 23)
    have hS_card : S.card = K.card :=
      Finset.card_image_of_injective K (fun a b h => by omega)
    have hS_ge : t ^ 2 ≤ 4 * S.card := by
      rw [hS_card]
      exact OMA.P_PartitionParity_zheng_odd_R3_H2.squarefree_count_ge ht20
    have hS_prop : ∀ D ∈ S, D ≤ 24 * t ^ 2 ∧ D % 24 = 23 ∧ Squarefree D := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨k, hk, rfl⟩
      have hk1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hk2 := (Finset.mem_filter.mp hk).2
      exact ⟨by omega, by omega, hk2⟩
    let G := S.filter (fun D =>
      {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard ≤ 60000 * t)
    let Bad := S.filter (fun D =>
      ¬ ({p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard ≤ 60000 * t))
    have hsplit : G.card + Bad.card = S.card :=
      Finset.card_filter_add_card_filter_not _
    have hsum := OMA.P_PartitionParity_zheng_odd_R3_H2.sum_ncard_reduced_le ht S
      (fun D hD => ⟨by have := (hS_prop D hD).2.1; omega, (hS_prop D hD).1⟩)
    have hmarkov : 60000 * t * Bad.card ≤ 81 * t ^ 3 := by
      calc
        60000 * t * Bad.card
          = ∑ _D ∈ Bad, (60000 * t) := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ D ∈ Bad,
              {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard := by
            apply Finset.sum_le_sum
            intro D hD
            have hgt := (Finset.mem_filter.mp hD).2
            omega
        _ ≤ ∑ D ∈ S,
              {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ 81 * t ^ 3 := hsum
    have hBad_bound : 60000 * Bad.card ≤ 81 * t ^ 2 := by
      have h1 : t * (60000 * Bad.card) ≤ t * (81 * t ^ 2) := by
        have : t * (60000 * Bad.card) = 60000 * t * Bad.card := by ring
        have : t * (81 * t ^ 2) = 81 * t ^ 3 := by ring
        linarith
      exact Nat.le_of_mul_le_mul_left h1 ht
    refine ⟨G, ?_, ?_⟩
    · omega
    · intro D hD
      have hDS := (Finset.mem_filter.mp hD).1
      have hDnc := (Finset.mem_filter.mp hD).2
      obtain ⟨h1, h2, h3⟩ := hS_prop D hDS
      exact ⟨h1, h2, h3, hDnc⟩
