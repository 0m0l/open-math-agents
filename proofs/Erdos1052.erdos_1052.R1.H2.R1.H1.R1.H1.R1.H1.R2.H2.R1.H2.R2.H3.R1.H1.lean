import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R1

/-!
# A nine-bit gap for three missing-supplier cases

Remove the already known primes from the successor forest. Charge each new leaf
to an unspent ordinary predecessor or to one unit of the remaining ternary
valuation. The Mersenne leaves have a separate geometric product bound. This
gives an inequality at any lower bound for the undiscovered primes. For each of
the three cases, rerun the dyadic search until that inequality gives the gap.
Composite hints and all branch certificates are checked by the Lean kernel.

The elementary Graham and Mersenne bounds follow the merged ancestor's proof.
The window completeness argument specializes the successor-closure argument
to the residual ternary budget of this problem.
-/

namespace OMA.P_Erdos1052_ternary_frontier
open Finset

-- The elementary leaf and Mersenne bounds are from the proof of the parent reduction.
private lemma label_facts {P : Finset ℕ}
    (h : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) :
    (∀ p ∈ P, r ∣ p + 1 → r ∈ P) ∧
    (∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q) := by
  have hb := h r hr3
  have cap : (∑ p ∈ P, (p + 1).factorization r) ≤ 1 := hb.trans (by split_ifs <;> decide)
  have pos : ∀ {p : ℕ}, r ∣ p + 1 → 0 < (p + 1).factorization r := fun hd =>
    hr.factorization_pos_of_dvd (by omega) hd
  refine ⟨?_, ?_⟩
  · intro p hp hd
    by_contra hn
    rw [if_neg hn] at hb
    have hle := single_le_sum (f := fun t : ℕ => (t + 1).factorization r) (fun _ _ => Nat.zero_le _) hp
    have := pos hd
    omega
  · intro p hp q hq hdp hdq
    by_contra hne
    have hsub : ({p, q} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := (sum_le_sum_of_subset_of_nonneg (f := fun t => (t + 1).factorization r) hsub
      (fun _ _ _ => Nat.zero_le _)).trans cap
    rw [sum_pair hne] at hc
    have := pos hdp
    have := pos hdq
    omega

private lemma two_mul_le_succ {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ p + 1) : 2 * r ≤ p + 1 := by
  have hp2 : p ≠ 2 := by omega
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hd)

private lemma graham_leaf_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p + 1 → r ∣ q + 1 → p = q) :
    (∏ p ∈ T, (((p : ℚ) + 1) / p)) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1), (((p : ℚ) + 1) / (p - 1)) := by
  classical
  let L := T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1)
  let U := T \ L
  have hLT : L ⊆ T := filter_subset _ _
  have hUT : U ⊆ T := sdiff_subset
  have hchoice : ∀ p, ∃ r, p ∈ U → r ∈ T ∧ r ∣ p + 1 := by
    intro p
    by_cases h : p ∈ U
    · obtain ⟨hT, hnotL⟩ := mem_sdiff.mp h
      have hn : ¬ ∀ r ∈ T, ¬ r ∣ p + 1 := fun H => hnotL (mem_filter.mpr ⟨hT, H⟩)
      push Not at hn
      obtain ⟨r, hr, hd⟩ := hn
      exact ⟨r, fun _ => ⟨hr, hd⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using hchoice
  have hinj : Set.InjOn f (U : Set ℕ) := by
    intro p hpu q hqu heq
    exact uniq (f p) (hf p hpu).1 p (hUT hpu) q (hUT hqu) (hf p hpu).2 (heq ▸ (hf q hqu).2)
  have himg : U.image f ⊆ T := by
    intro r hr
    obtain ⟨p, hpu, rfl⟩ := mem_image.mp hr
    exact (hf p hpu).1
  have hstep : ∀ p ∈ U, (((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)) ≤ (f p : ℚ) / ((f p : ℚ) - 1) := by
    intro p hpu
    have hpT := hUT hpu
    have hrT := (hf p hpu).1
    have h2r := two_mul_le_succ (hp p hpT).1 (hp p hpT).2 (hp (f p) hrT).1 (hp (f p) hrT).2 (hf p hpu).2
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p hpT).2
    have hr3 : (3 : ℚ) < f p := by exact_mod_cast (hp (f p) hrT).2
    have h2rq : 2 * (f p : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast h2r
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    have hr1 : (0 : ℚ) < (f p : ℚ) - 1 := by linarith
    rw [show (((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)) = ((p : ℚ) + 1) / (p - 1) by field_simp]
    rw [div_le_div_iff₀ hp1 hr1]
    nlinarith
  have hA1 : ∀ r ∈ T, (1 : ℚ) ≤ (r : ℚ) / (r - 1) := by
    intro r hr
    have hr3 : (3 : ℚ) < r := by exact_mod_cast (hp r hr).2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hApos : ∀ r ∈ T, (0 : ℚ) < (r : ℚ) / (r - 1) := fun r hr =>
    lt_of_lt_of_le zero_lt_one (hA1 r hr)
  have hU_nonneg : ∀ p ∈ U, (0 : ℚ) ≤ (((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)) := by
    intro p hpu
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p (hUT hpu)).2
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  have hprod1 : (∏ p ∈ U, (((p : ℚ) + 1) / p)) * (∏ p ∈ U, ((p : ℚ) / (p - 1))) ≤
      ∏ r ∈ T, ((r : ℚ) / (r - 1)) := by
    rw [← prod_mul_distrib]
    calc ∏ p ∈ U, ((((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)))
        ≤ ∏ p ∈ U, ((f p : ℚ) / (f p - 1)) := prod_le_prod hU_nonneg hstep
      _ = ∏ r ∈ U.image f, ((r : ℚ) / (r - 1)) :=
          (prod_image (f := fun r : ℕ => (r : ℚ) / (r - 1)) fun a ha b hb h => hinj ha hb h).symm
      _ ≤ ∏ r ∈ T, ((r : ℚ) / (r - 1)) := by
          rw [← prod_sdiff himg]
          have hrest : (1 : ℚ) ≤ ∏ r ∈ T \ U.image f, ((r : ℚ) / (r - 1)) :=
            one_le_prod fun r hr => hA1 r (sdiff_subset hr)
          have himg0 : (0 : ℚ) ≤ ∏ r ∈ U.image f, ((r : ℚ) / (r - 1)) :=
            prod_nonneg fun r hr => le_of_lt (hApos r (himg hr))
          nlinarith
  have hsplitA : (∏ p ∈ U, ((p : ℚ) / (p - 1))) * (∏ p ∈ L, ((p : ℚ) / (p - 1))) =
      ∏ r ∈ T, ((r : ℚ) / (r - 1)) := prod_sdiff hLT
  have hsplitP : (∏ p ∈ U, (((p : ℚ) + 1) / p)) * (∏ p ∈ L, (((p : ℚ) + 1) / p)) =
      ∏ r ∈ T, (((r : ℚ) + 1) / r) := prod_sdiff hLT
  have hAU_pos : (0 : ℚ) < ∏ p ∈ U, ((p : ℚ) / (p - 1)) := prod_pos fun p hpU => hApos p (hUT hpU)
  have hU_le : ∏ p ∈ U, (((p : ℚ) + 1) / p) ≤ ∏ p ∈ L, ((p : ℚ) / (p - 1)) := by
    rw [← hsplitA, mul_comm (∏ p ∈ U, ((p : ℚ) / (p - 1)))] at hprod1
    exact le_of_mul_le_mul_right hprod1 hAU_pos
  have hL_nonneg : (0 : ℚ) ≤ ∏ p ∈ L, (((p : ℚ) + 1) / p) := prod_nonneg fun p hpL => by
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p (hLT hpL)).2
    exact div_nonneg (by linarith) (by linarith)
  have hL_eq : (∏ p ∈ L, ((p : ℚ) / (p - 1))) * (∏ p ∈ L, (((p : ℚ) + 1) / p)) =
      ∏ p ∈ L, (((p : ℚ) + 1) / (p - 1)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hpL => ?_
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p (hLT hpL)).2
    field_simp
  rw [← hsplitP, ← hL_eq]
  exact mul_le_mul_of_nonneg_right hU_le hL_nonneg

private lemma B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (((b : ℚ) + 1) / (b - 1)) ≤ ((a : ℚ) + 1) / (a - 1) := by
  have haq : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma B_ge_one {a : ℕ} (ha : 2 ≤ a) : (1 : ℚ) ≤ ((a : ℚ) + 1) / (a - 1) := by
  have haq : (2 : ℚ) ≤ a := by exact_mod_cast ha
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma mersenne_tail_aux :
    ∀ (n : ℕ) (S : Finset ℕ) (M : ℕ), S.card = n → 5 ≤ M →
      (∀ p ∈ S, M ≤ p ∧ ∃ k : ℕ, p + 1 = 2 ^ k) →
      (∏ p ∈ S, (((p : ℚ) + 1) / (p - 1))) ≤ ((M : ℚ) + 1) / (M - 3)
  | 0, S, M, hcard, hM, _ => by
      rw [Finset.card_eq_zero.mp hcard, prod_empty]
      have hMq : (5 : ℚ) ≤ M := by exact_mod_cast hM
      rw [le_div_iff₀ (by linarith)]
      linarith
  | n + 1, S, M, hcard, hM, hS => by
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.min' hne
      have hmS : m ∈ S := min'_mem S hne
      obtain ⟨hMm, km, hkm⟩ := hS m hmS
      have hcard' : (S.erase m).card = n := by
        rw [card_erase_of_mem hmS, hcard]
        omega
      have hS' : ∀ q ∈ S.erase m, 2 * m + 1 ≤ q ∧ ∃ k : ℕ, q + 1 = 2 ^ k := by
        intro q hq
        have hqS := mem_of_mem_erase hq
        have hne_qm : q ≠ m := ne_of_mem_erase hq
        have hmq : m < q := lt_of_le_of_ne (min'_le S q hqS) hne_qm.symm
        obtain ⟨_, kq, hkq⟩ := hS q hqS
        have hlt_k : km < kq := by
          by_contra hge
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hge)
          omega
        have hpow : 2 ^ (km + 1) ≤ 2 ^ kq := Nat.pow_le_pow_right (by decide : 0 < 2) hlt_k
        rw [pow_succ'] at hpow
        exact ⟨by omega, kq, hkq⟩
      have ih := mersenne_tail_aux n (S.erase m) (2 * m + 1) hcard' (by omega) hS'
      rw [← mul_prod_erase S _ hmS]
      have hmq : (5 : ℚ) ≤ m := by exact_mod_cast le_trans hM hMm
      have hMq : (5 : ℚ) ≤ M := by exact_mod_cast hM
      have hMmq : (M : ℚ) ≤ m := by exact_mod_cast hMm
      have hm_pos : (0 : ℚ) ≤ ((m : ℚ) + 1) / (m - 1) := div_nonneg (by linarith) (by linarith)
      have h1 : (((m : ℚ) + 1) / (m - 1)) * (∏ q ∈ S.erase m, (((q : ℚ) + 1) / (q - 1))) ≤
          (((m : ℚ) + 1) / (m - 1)) * ((((2 * m + 1 : ℕ) : ℚ) + 1) / (((2 * m + 1 : ℕ) : ℚ) - 3)) :=
        mul_le_mul_of_nonneg_left ih hm_pos
      have h2 : (((m : ℚ) + 1) / (m - 1)) * ((((2 * m + 1 : ℕ) : ℚ) + 1) / (((2 * m + 1 : ℕ) : ℚ) - 3)) ≤
          ((m : ℚ) + 1) / (m - 3) := by
        push_cast
        have e : (2 * (m : ℚ) + 1 + 1) / (2 * (m : ℚ) + 1 - 3) = ((m : ℚ) + 1) / (m - 1) := by
          rw [div_eq_div_iff (by linarith) (by linarith)]
          ring
        rw [e, div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
      have h3 : ((m : ℚ) + 1) / (m - 3) ≤ ((M : ℚ) + 1) / (M - 3) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact h1.trans (h2.trans h3)

private lemma two_pow_of_only_two {n : ℕ} (hn : 0 < n)
    (h : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ n) : ∃ k : ℕ, n = 2 ^ k := by
  have hord : ordCompl[2] n = 1 := by
    by_contra hne
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hr2 : r ≠ 2 := fun h2 => Nat.not_dvd_ordCompl Nat.prime_two hn.ne' (h2 ▸ hrd)
    exact h r hrp hr2 (hrd.trans (Nat.ordCompl_dvd n 2))
  refine ⟨n.factorization 2, ?_⟩
  have hmul := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [hord, mul_one] at hmul
  exact hmul.symm


private lemma frontier_weight (P A O : Finset ℕ) (b : ℕ) (hb : 5 ≤ b)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h3 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 4)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    (hAP' : A ⊆ P) (high : ∀ p ∈ P \ A, b ≤ p)
    (avail : ∀ p ∈ P \ A, ∀ a ∈ A, a ∣ p+1 → a ∈ O) :
    (∏ p ∈ P \ A, (((p : ℚ) + 1) / p)) ≤
      (((b : ℚ)+1)/(b-1)) ^ (O.card + (4 - ∑ p ∈ A, (p+1).factorization 3)) *
      (((b : ℚ)+1)/(b-3)) := by
  classical
  let T : Finset ℕ := P \ A
  have hAP : A ⊆ P := hAP'
  have hTP : T ⊆ P := sdiff_subset
  have huniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p + 1 → r ∣ q + 1 → p = q := fun r hr p hp q hq =>
    (label_facts hlab (hP r (hTP hr)).1 (hP r (hTP hr)).2).2 p (hTP hp) q (hTP hq)
  have hT_le := graham_leaf_bound T (fun p hp => hP p (hTP hp)) huniq
  let L := T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1)
  let N := L.filter (fun p => ∃ a ∈ A, a ∣ p + 1)
  let R := L \ N
  let M := R.filter (fun p => ¬ 3 ∣ p + 1)
  let L3 := R.filter (fun p => 3 ∣ p + 1)
  have hL_split : (∏ p ∈ L, (((p : ℚ) + 1) / (p - 1))) =
      (∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) *
      (∏ p ∈ M, (((p : ℚ) + 1) / (p - 1))) *
      (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) := by
    have h1 : (∏ p ∈ R, (((p : ℚ) + 1) / (p - 1))) * (∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) =
        ∏ p ∈ L, (((p : ℚ) + 1) / (p - 1)) := prod_sdiff (filter_subset _ _)
    have h2 : (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) * (∏ p ∈ M, (((p : ℚ) + 1) / (p - 1))) =
        ∏ p ∈ R, (((p : ℚ) + 1) / (p - 1)) := prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p + 1) _
    rw [← h1, ← h2]
    ring
  have hchoice : ∀ p, ∃ a, p ∈ N → a ∈ A ∧ a ∣ p + 1 := by
    intro p
    by_cases h : p ∈ N
    · obtain ⟨a, haA, had⟩ := (mem_filter.mp h).2
      exact ⟨a, fun _ => ⟨haA, had⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose g hg using hchoice
  have hginj : Set.InjOn g (N : Set ℕ) := by
    intro p hp q hq heq
    have haA := (hg p hp).1
    have hpT : p ∈ T := (mem_filter.mp (mem_filter.mp hp).1).1
    have hqT : q ∈ T := (mem_filter.mp (mem_filter.mp hq).1).1
    exact (label_facts hlab (hP _ (hAP haA)).1 (hP _ (hAP haA)).2).2 p (hTP hpT) q (hTP hqT)
      (hg p hp).2 (heq ▸ (hg q hq).2)
  have himg : N.image g ⊆ O := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact avail p (mem_filter.mp (mem_filter.mp hp).1).1 (g p) (hg p hp).1 (hg p hp).2
  have hNcard : N.card ≤ O.card := by
    rw [← card_image_of_injOn hginj]
    exact card_le_card himg
  -- Every p ∈ R has no prime divisor r > 3 of p + 1!
  have hR_no : ∀ p ∈ R, ∀ r : ℕ, r.Prime → 3 < r → ¬ r ∣ p + 1 := by
    intro p hpR r hrp hr3 hrd
    obtain ⟨hpL, hpnotN⟩ := mem_sdiff.mp hpR
    obtain ⟨hpT, hpnoT⟩ := mem_filter.mp hpL
    have hrP : r ∈ P := (label_facts hlab hrp hr3).1 p (hTP hpT) hrd
    by_cases hrA : r ∈ A
    · exact hpnotN (mem_filter.mpr ⟨hpL, r, hrA, hrd⟩)
    · exact hpnoT r (mem_sdiff.mpr ⟨hrP, hrA⟩) hrd
  -- Bound on M: Mersenne primes.
  have hM_spec : ∀ p ∈ M, p.Prime ∧ 3 < p ∧ ∃ k : ℕ, p + 1 = 2 ^ k := by
    intro p hpM
    obtain ⟨hpR, hno3⟩ := mem_filter.mp hpM
    have hpP : p ∈ P := hTP (mem_filter.mp (mem_sdiff.mp hpR).1).1
    refine ⟨(hP p hpP).1, (hP p hpP).2, two_pow_of_only_two (by omega) fun r hrp hr2 hrd => ?_⟩
    by_cases hr3 : r = 3
    · exact hno3 (hr3 ▸ hrd)
    · have := hrp.two_le
      exact hR_no p hpR r hrp (by omega) hrd
  have hMle := mersenne_tail_aux M.card M b rfl hb (fun p hp =>
    ⟨high p (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1, (hM_spec p hp).2.2⟩)
  have hL3sub : L3 ⊆ T := fun p hp => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1
  have hdisj : Disjoint L3 A := disjoint_left.mpr fun p hp => (mem_sdiff.mp (hL3sub hp)).2
  have hsub : L3 ∪ A ⊆ P := union_subset (hL3sub.trans hTP) hAP
  have hsum := (sum_le_sum_of_subset_of_nonneg (f := fun p => (p+1).factorization 3) hsub
    (fun _ _ _ => Nat.zero_le _)).trans h3
  rw [sum_union hdisj] at hsum
  have hL3card : L3.card ≤ 4 - ∑ p ∈ A, (p+1).factorization 3 := by
    have hc : L3.card ≤ ∑ p ∈ L3, (p+1).factorization 3 := by
      calc
        L3.card = ∑ _p ∈ L3, 1 := by simp
        _ ≤ _ := sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd
          (by omega) (mem_filter.mp hp).2
    omega
  let B := ((b : ℚ)+1)/(b-1)
  have hB : 1 ≤ B := B_ge_one (by omega)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hp0 (p : ℕ) (hp : p ∈ T) : 0 ≤ (((p : ℚ)+1)/(p-1)) :=
    zero_le_one.trans (B_ge_one (by have := (hP p (hTP hp)).2; omega))
  have bound (s : Finset ℕ) (hs : s ⊆ T) (k : ℕ) (hk : s.card ≤ k) :
      (∏ p ∈ s, (((p : ℚ)+1)/(p-1))) ≤ B^k := by
    have h : (∏ p ∈ s, (((p : ℚ)+1)/(p-1))) ≤ ∏ _p ∈ s, B :=
      prod_le_prod (fun p hp => hp0 p (hs hp)) (fun p hp => B_anti (by omega) (high p (hs hp)))
    rw [prod_const] at h
    exact h.trans (pow_le_pow_right₀ hB hk)
  have nsub : N ⊆ T := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have msub : M ⊆ T := fun _ hp => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1
  have hN := bound N nsub _ hNcard
  have hL3 := bound L3 hL3sub _ hL3card
  have nonM := prod_nonneg (s:=M) (fun p hp => hp0 p (msub hp))
  have non3 := prod_nonneg (s:=L3) (fun p hp => hp0 p (hL3sub hp))
  have n0 := pow_nonneg hB0 O.card
  have m0 : 0 ≤ (((b : ℚ)+1)/(b-3)) := by
    have : (5 : ℚ) ≤ b := by exact_mod_cast hb
    exact div_nonneg (by linarith) (by linarith)
  refine hT_le.trans ?_
  rw [hL_split, pow_add]
  exact (mul_le_mul (mul_le_mul hN hMle nonM n0) hL3 non3 (mul_nonneg n0 m0)).trans_eq (by ring)

structure Ctx (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ 3 < p
  three : (∑ p ∈ P, (p+1).factorization 3) ≤ 4
  labels : ∀ r, 3 < r → (∑ p ∈ P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0

private theorem Ctx.hP {P : Finset ℕ} (C : Ctx P) (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 :=
  ⟨(C.primes p hp).1,by have := (C.primes p hp).2; omega⟩

private theorem Ctx.s1 {P : Finset ℕ} (C : Ctx P) (c : ℕ) (hc : c.Prime) (ht : c ≠ 2)
    (hz : c ≠ 3) : ∀ p ∈ P, c ∣ p+1 → c ∈ P :=
  (label_facts C.labels hc (by have := hc.two_le; omega)).1

private theorem Ctx.s3 {P : Finset ℕ} (C : Ctx P) (c : ℕ) (hc : c.Prime) (ht : c ≠ 2)
    (hz : c ≠ 3) : ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q :=
  (label_facts C.labels hc (by have := hc.two_le; omega)).2

private theorem Ctx.s6 {P : Finset ℕ} (C : Ctx P) (c : ℕ) (hc : c.Prime) (ht : c ≠ 2)
    (hz : c ≠ 3) (p : ℕ) (hp : p ∈ P) (hd : c*c ∣ p+1) : False := by
  have lim := C.labels c (by have := hc.two_le; omega)
  have total : (∑ x ∈ P, (x+1).factorization c) ≤ 1 := lim.trans (by split_ifs <;> decide)
  have one := (single_le_sum (f:=fun x : ℕ => (x+1).factorization c) (fun _ _ => Nat.zero_le _) hp).trans total
  have two := (hc.pow_dvd_iff_le_factorization (n:=p+1) (by omega)).mp
    (show c^2 ∣ p+1 by simpa only [pow_two] using hd)
  omega

def cost (p : ℕ) : ℕ :=
  if 81 ∣ p+1 then 4 else if 27 ∣ p+1 then 3 else if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0

private theorem Ctx.cost_eq {P : Finset ℕ} (C : Ctx P) (p : ℕ) (hp : p ∈ P) :
    cost p = (p+1).factorization 3 := by
  have bound := (single_le_sum (f:=fun x : ℕ => (x+1).factorization 3) (fun _ _ => Nat.zero_le _) hp).trans C.three
  have dv (k : ℕ) := Nat.prime_three.pow_dvd_iff_le_factorization (k:=k) (n:=p+1) (by omega)
  have h1 := dv 1
  have h2 := dv 2
  have h3 := dv 3
  have h4 := dv 4
  norm_num1 at h1 h2 h3 h4
  unfold cost
  split_ifs <;> omega

def spent (X : List ℕ) := (X.map cost).sum

private theorem Ctx.sum_known {P : Finset ℕ} (C : Ctx P) {X : List ℕ}
    (xp : ∀ x ∈ X, x ∈ P) (nod : X.Nodup) :
    (∑ x ∈ X.toFinset, (x+1).factorization 3) = spent X := by
  calc
    _ = ∑ x ∈ X.toFinset, cost x := sum_congr rfl
      (fun x hx => (C.cost_eq x (xp x (List.mem_toFinset.mp hx))).symm)
    _ = _ := List.sum_toFinset _ nod

private theorem Ctx.remaining {P : Finset ℕ} (C : Ctx P) {X : List ℕ}
    (xp : ∀ x ∈ X, x ∈ P) (nod : X.Nodup) (p : ℕ)
    (hp : p ∈ P) (hx : p ∉ X) {j : ℕ} (hd : 3^j ∣ p+1) : j ≤ 4-spent X := by
  have sub : insert p X.toFinset ⊆ P := insert_subset hp (fun x hx => xp x (List.mem_toFinset.mp hx))
  have h := (sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => (x+1).factorization 3) sub
    (fun _ _ _ => Nat.zero_le _)).trans C.three
  rw [sum_insert (by simpa using hx), C.sum_known xp nod] at h
  have val := (Nat.prime_three.pow_dvd_iff_le_factorization (n:=p+1) (by omega)).mp hd
  omega

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++
      (if c ≤ N then (subProdsLe (N / c) t).map (fun v => c*v) else [])

def chooseDivisor (v : ℕ) : ℕ :=
  if v % 3 = 0 then 3 else if v % 5 = 0 then 5 else if v % 7 = 0 then 7 else if v % 11 = 0 then 11 else if v % 13 = 0 then 13 else if v % 17 = 0 then 17 else if v % 19 = 0 then 19 else (if v < 4183 then (if v < 3007 then (if v < 2047 then 29 else 23) else (if v < 3071 then 31 else 37)) else (if v < 10921 then (if v < 6583 then 47 else 29) else (if v < 12013 then 67 else (if v < 32761 then 41 else 181))))

def comp (v : ℕ) : Bool :=
  let d := chooseDivisor v
  Nat.blt 1 d && Nat.blt d v && Nat.beq (v % d) 0

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j ≤ N` and `d` a product of distinct open members of
`X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (jMax : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
  (((List.range (jMax+1)).filter (fun j => Nat.ble (3 ^ j) N)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (4-spent X) (opens X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

private theorem posProd : ∀ l : List ℕ, (∀ c ∈ l, c.Prime) → 0 < l.prod
  | [], _ => by decide
  | x::t, h => Nat.mul_pos (h x List.mem_cons_self).pos (posProd t (fun c hc => h c (List.mem_cons_of_mem x hc)))

theorem mem_subProdsLe : ∀ (N : ℕ) (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | _, [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | N, c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have dp : 0 < d := Nat.pos_of_dvd_of_pos hd (posProd _ hl)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    apply List.mem_append.mpr
    by_cases cd : c ∣ d
    · have low := (Nat.le_of_dvd dp cd).trans hdN
      obtain ⟨j,rfl⟩ := cd
      right
      rw [if_pos low,List.mem_map]
      exact ⟨j,mem_subProdsLe (N/c) t ht j (Nat.dvd_of_mul_dvd_mul_left hc.pos hd)
        ((Nat.le_div_iff_mul_le hc.pos).mpr (by simpa only [Nat.mul_comm] using hdN)),rfl⟩
    · have co : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr cd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right co hd) hdN)
termination_by _ l => l.length

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := by
  cases h : comp p with
  | false => rfl
  | true =>
    simp only [comp, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with he | he <;> omega

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

private theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (h : ∀ x ∈ X, ¬ c ∣ x+1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [List.all_eq_true,bne_iff_ne,ne_eq]
  exact fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)

private theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons,List.filter_filter]
  have hrest : List.filter (fun c => (y :: X).all (fun x => (x+1)%c != 0)) X =
      List.filter (fun c => (y+1)%c != 0 && X.all (fun x => (x+1)%c != 0)) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {P : Finset ℕ} (C : Ctx P) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hz1 : 3 ≠ 1 := by decide
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 hz1
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le_succ hpp (C.primes p hp).2 hc (by have := hc.two_le; omega) hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_mul] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hzjN : 3 ^ j ≤ N := (Nat.le_mul_of_pos_right _ hd0).trans hwN
  have hjlt : j < 4 - spent X + 1 := Nat.lt_succ_of_le (C.remaining hXP hXn p hp hpX hjdvd)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Nat.ble_eq]
    exact hzjN
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {P : Finset ℕ} (C : Ctx P) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega


def lowA (O : List ℕ) (j S K n : ℕ) : Bool :=
  Nat.ble 5 n && Nat.blt (513*128*S*(n+1)^(O.length+j+1)) (512*243*K*(n-1)^(O.length+j)*(n-3))

private theorem numeric_low (S K n k : ℕ) (hn : 5 ≤ n) (hK : 0 < K)
    (h : 513*128*S*(n+1)^(k+1) < 512*243*K*(n-1)^k*(n-3)) :
    ((S:ℚ)/K)*((((n:ℚ)+1)/(n-1))^k * (((n:ℚ)+1)/(n-3))) < (512*243:ℚ)/(513*128) := by
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  have h1 : 1 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h3] at hq
  have hnq : (5:ℚ) ≤ n := by exact_mod_cast hn
  have d1 : (0:ℚ) < n-1 := by linarith
  have d3 : (0:ℚ) < n-3 := by linarith
  have dK : (0:ℚ) < K := by exact_mod_cast hK
  rw [div_pow,div_mul_div_comm,div_mul_div_comm,div_lt_div_iff₀ (by positivity) (by norm_num)]
  rw [pow_succ] at hq
  linarith only [hq]

private def Bad (P : Finset ℕ) : Prop := 512*(243*∏ p ∈ P, p) ≤ 513*(128*∏ p ∈ P, (p+1))

private theorem low_kill {P : Finset ℕ} (C : Ctx P) (bad : Bad P) {X Y : List ℕ} {n : ℕ}
    (h : St P X Y n) (chk : lowA (opens X) (4-spent X) (succProd X) X.prod n = true) : False := by
  classical
  obtain ⟨hn,cmp⟩ := Bool.and_eq_true_iff.mp chk
  rw [Nat.ble_eq] at hn
  rw [Nat.blt_eq] at cmp
  obtain ⟨xp,nod,_,below⟩ := h
  have sub : X.toFinset ⊆ P := fun x hx => xp x (List.mem_toFinset.mp hx)
  have high (p : ℕ) (hp : p ∈ P \ X.toFinset) : n ≤ p := by
    by_contra! ge
    exact (mem_sdiff.mp hp).2 (List.mem_toFinset.mpr (below p (mem_sdiff.mp hp).1 ge))
  have avail (p : ℕ) (hp : p ∈ P \ X.toFinset) (a : ℕ) (ha : a ∈ X.toFinset) (d : a ∣ p+1) :
      a ∈ (opens X).toFinset := by
    refine List.mem_toFinset.mpr (mem_opens (List.mem_toFinset.mp ha) (fun x hx dx => ?_))
    have ap := C.primes a (sub ha)
    have eq := (label_facts C.labels ap.1 ap.2).2 p (mem_sdiff.mp hp).1 x (xp x hx) d dx
    exact (mem_sdiff.mp hp).2 (eq ▸ List.mem_toFinset.mpr hx)
  have weight := frontier_weight P X.toFinset (opens X).toFinset n hn C.primes C.three C.labels sub high avail
  have openNod : (opens X).Nodup := nod.filter _
  rw [List.toFinset_card_of_nodup openNod,C.sum_known xp nod] at weight
  have kpos : 0 < X.prod := List.prod_pos (fun x hx => (C.primes x (xp x hx)).1.pos)
  have fin := numeric_low (succProd X) X.prod n _ hn kpos cmp
  let W : ℕ → ℚ := fun p => ((p:ℚ)+1)/p
  have weight_id (A : Finset ℕ) : (∏ p ∈ A, W p) = ((∏ p ∈ A, (p+1) : ℕ):ℚ)/((∏ p ∈ A, p : ℕ):ℚ) := by
    dsimp only [W]
    rw [prod_div_distrib]
    push_cast
    rfl
  have split : (∏ p ∈ P, W p) = (∏ p ∈ X.toFinset, W p)*(∏ p ∈ P \ X.toFinset, W p) := by
    rw [mul_comm, prod_sdiff sub]
  have known := weight_id X.toFinset
  rw [succProd_eq nod, prod_eq nod] at known
  rw [known] at split
  have known0 : (0:ℚ) ≤ (succProd X:ℚ)/X.prod := by positivity
  have total := (mul_le_mul_of_nonneg_left weight known0).trans_lt fin
  change (succProd X:ℚ)/X.prod*(∏ p ∈ P \ X.toFinset, W p) < _ at total
  rw [←split,weight_id] at total
  have Ppos : 0 < ∏ p ∈ P, p := prod_pos (fun p hp => (C.primes p hp).1.pos)
  have pq : (0:ℚ) < ((∏ p ∈ P, p : ℕ):ℚ) := by exact_mod_cast Ppos
  rw [div_lt_div_iff₀ pq (by norm_num)] at total
  have bq := (Nat.cast_le (α:=ℚ)).mpr bad
  push_cast at bq total
  linarith only [bq,total]

def quickPick (X Y l : List ℕ) : Option (ℕ × List ℕ) :=
  let live := l.filter (fun v => !dead X Y v)
  (minOpt live).map (fun y => (y,live.filter (fun v => v != y)))

theorem quickPick_some (X Y l : List ℕ) (y : ℕ) (rest : List ℕ)
    (h : quickPick X Y l = some (y,rest)) :
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
    (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ rest) ∧ ∀ v ∈ rest, v ∈ l := by
  let live := l.filter (fun v => !dead X Y v)
  have alive : ∀ v, v ∈ live ↔ v ∈ l ∧ dead X Y v = false := by
    intro v
    simp [live]
  change (minOpt live).map _ = _ at h
  cases he : minOpt live with
  | none => simp [he] at h
  | some q =>
    rw [he] at h
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨mem,least⟩ := minOpt_some live q he
    exact ⟨((alive q).mp mem).1, ((alive q).mp mem).2,
      fun v hv hd => least v ((alive v).mpr ⟨hv,hd⟩),
      fun v hv hd hneq => List.mem_filter.mpr ⟨(alive v).mpr ⟨hv,hd⟩, by simpa using hneq⟩,
      fun v hv => ((alive v).mp (List.mem_filter.mp hv).1).1⟩

def guided (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | fuel+1, code, X,Y,N,O,S,P,l =>
    match code % 8 with
    | 0 => false
    | 1 => lowA O (4-spent X) S P N
    | 2 => match holes[(code / 8) % 8192]? with
      | none => false
      | some row => row.1 == X && row.2.1 == Y && row.2.2 == N
    | 3 => l.all (dead X Y) &&
        guided holes fuel (code / 8) X Y (2*N-1) O S P (candsA (4-spent X) O (2*N-1))
    | 4 => match quickPick X Y l with
      | none => false
      | some (y,rest) =>
        guided holes fuel (code / 524288) (y::X) Y y (opensCons y X O) ((y+1)*S) (y*P)
          (candsA (4-spent (y::X)) (opensCons y X O) y) &&
        guided holes fuel ((code / 524288) >>> ((code / 8) % 65536)) X (y::Y) N O S P rest
    | _ => false

theorem guided_sound {P : Finset ℕ} (C : Ctx P) (bad : Bad P) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ f code X Y N O S Pi l, O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      guided holes f code X Y N O S Pi l = true → St P X Y N → False
  | 0, _,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_ => by cases h
  | f+1,code,X,Y,N,O,S,Pi,l,hO,hS,hPi,hN,hI,hII,h,hs => by
    subst hO hS hPi
    unfold guided at h
    split at h
    · exact by contradiction
    · exact low_kill C bad hs h
    · split at h
      · contradiction
      · rename_i row present
        obtain ⟨x,y,n⟩ := row
        rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,beq_iff_eq] at h
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
        exact hh _ _ _ (List.mem_of_getElem? present) hs
    · obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp h
      refine guided_sound C bad holes hh f _ X Y (2*N-1) _ _ _ _ rfl rfl rfl (by omega)
        (fun _ hv _ => hv) (fun _ hv => hv) hr (extend C hs (by omega) fun v hv hd => ?_)
      have e := List.all_eq_true.mp ha v (hI v hv hd)
      rw [e] at hd
      contradiction
    · split at h
      · contradiction
      · rename_i y rest hsome
        obtain ⟨hy,hyd,hymin,hrest,hsub⟩ := quickPick_some X Y _ y rest hsome
        have hylt : y+1 < 2*N := by
          have c := hII y hy
          unfold cands candsA at c
          have e := (List.mem_filter.mp c).2
          rwa [Nat.blt_eq] at e
        have d := hyd
        unfold dead at d
        rw [Bool.or_eq_false_iff,Bool.or_eq_false_iff,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at d
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at d
          exact absurd d.1.2 (by simp)
        obtain ⟨inclCase,exclCase⟩ := Bool.and_eq_true_iff.mp h
        have ht : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        by_cases hp : y ∈ P
        · have hl : candsA (4-spent (y::X)) (opensCons y X (opens X)) y = cands (y::X) y := by
            unfold cands
            rw [opens_cons]
          exact guided_sound C bad holes hh f _ (y::X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl
            (Nat.pos_of_ne_zero d.1.1.1) (fun _ hv _ => hl ▸ hv) (fun _ hv => hl ▸ hv) inclCase (incl ht hp hyX)
        · exact guided_sound C bad holes hh f _ X (y::Y) N _ _ _ _ rfl rfl rfl hN
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) exclCase (excl hs hp)
    · contradiction


abbrev Row := List ℕ × List ℕ × ℕ

structure CheckCell where
  row : Row
  fuel : ℕ
  code : ℕ

def checkCell (holes : List Row) (c : CheckCell) : Bool :=
  let X := c.row.1
  let Y := c.row.2.1
  let n := c.row.2.2
  Nat.ble 1 n && guided holes c.fuel c.code X Y n (opens X) (succProd X) X.prod (cands X n)

theorem consChecks {α} (p : α → Bool) {x : α} {xs : List α}
    (h : p x = true) (t : xs.all p = true) : (x::xs).all p = true := by
  simp only [List.all_cons,h,t,Bool.true_and]

theorem appendChecks {α} (p : α → Bool) {xs ys : List α} (h : xs.all p = true)
    (t : ys.all p = true) : (xs++ys).all p = true := by
  simp only [List.all_append,h,t,Bool.true_and]

def holes (work : List CheckCell) : List Row := work.map CheckCell.row
def root0 : CheckCell := ⟨([],[17,23,19],5),19,0x90808e808c800420019c022a0222021a0212020a0010800670080800423007c8c07e807c807a8004200f100ed000840033803a403940021000ce005fc01c201ba001080067180d900d50008401a2019a001080067006480628004200c100084017a017200108596000d0b2c001a000fc0051802d402c40021000ce00ad0008401008c0548004200a500a1009d000840033802640254024402340021000ce002b400798022400210041600850081007d000840033801e40021003a803880368034800420019c00568019401840021000ce005fc00ba001080164015401440021000ce004d004900450041000840033800f400e400d400c40021001680042002b40079801390041600944005200108036900cd602f7c004a0042003a00108c00c8004200150011000d00084003380024001400040021000ce002b400bf802570053a307df8123b0274a04fac⟩
def root1 : CheckCell := ⟨([],[17,23,31],5),20,0x1e101dd01d901d501d1300138006d181cd01c901c501c100084037a0010800ad1803e40372036a0010806c406b40021000ce01a90008460694068400211819d000840332001080654064400211818d000840312030a00108c00da00514030202fa02f2001080067181750008402e202da02d20010800670015a01650161015d00084003380564002100aa80a880a6800420019c605240514050404f40021009c80042013500084604c404b404a4049400211b0039800b91804140111802690055e00e1c024f8068f182474054080be50198603424⟩
def root2 : CheckCell := ⟨([],[17,23,37,43],5),23,0x3a503a1039d039900084072a0722071a00108006701c4800423070a070206fa06f20010800670015a003cc01088c1ba81b881b680042036900084005680d94002118361035d0359035500084003380d440d340021000ce004e400bf80d240d14002101a0819e80042033900084066a066200108596000d0b2c001a000fc005180cb40ca40021000ce03250008401008c19080042031d0319031500084003380c440c340c240c140021000ce002b4007980c040021004160153c05fa05f205ea00108c17880042002cc007c8c176817480042305ca001080b840021182dd02d90008460b540021016881668004202c900084005680b1400210160815e815c8004202b50008400568c1588004202ad02a900084054a0542001080a740a640021000ce003cc052a0010801c501488146800420019c01da8c14481428004216cb60013000960281027d0008404f20010800ad1827502710008404da04d200108c1328004202610008404ba04b20010809540021012880042003cc049a0010802571824900084048a04820010808f408e40021000ce02350231000840033808b408a408940021011080042002b4043a0010808640021010a800423042200108083400210104810280042020100084607f4002100fc8004201f50008400c2807c407b40021181e9000840059804d900f28004201b0c050b80beb0237604b7c0d0181d0b03fa608064⟩

private theorem checked_dead {P : Finset ℕ} (C : Ctx P) (bad : Bad P) (xs : List Row)
    (closed : ∀ X Y n, (X,Y,n) ∈ xs → St P X Y n → False) {c : CheckCell}
    (hc : checkCell xs c = true) : St P c.row.1 c.row.2.1 c.row.2.2 → False := by
  obtain ⟨hn,hh⟩ := Bool.and_eq_true_iff.mp hc
  exact guided_sound C bad xs closed _ _ _ _ _ _ _ _ _ rfl rfl rfl (Nat.ble_eq.mp hn)
    (fun _ hv _ => hv) (fun _ hv => hv) hh

private theorem work_closed (work : List CheckCell) (workOK : work.all (checkCell []) = true) {P : Finset ℕ} (C : Ctx P) (bad : Bad P) :
    ∀ X Y n, (X,Y,n) ∈ holes work → St P X Y n → False := by
  intro X Y n hm
  obtain ⟨c,mem,eq⟩ := List.mem_map.mp hm
  have h := checked_dead C bad [] (fun _ _ _ h => by cases h) (List.all_eq_true.mp workOK c mem)
  rwa [eq] at h

private theorem empty_start {P : Finset ℕ} (C : Ctx P) (Y : List ℕ)
    (miss : ∀ y ∈ Y, y ∉ P) : St P [] Y 5 := by
  refine ⟨?_,List.nodup_nil,miss,?_⟩
  · simp
  intro p hp small
  obtain ⟨prime,large⟩ := C.primes p hp
  have eq : p = 4 := by omega
  exact False.elim ((by decide : ¬Nat.Prime 4) (eq ▸ prime))

private theorem final_step (work : List CheckCell) (workOK : work.all (checkCell []) = true) (rootOK0 : checkCell (holes work) root0 = true) (rootOK1 : checkCell (holes work) root1 = true) (rootOK2 : checkCell (holes work) root2 = true) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R1.H1 := by
  classical
  intro P hyp no17 no23 bans
  dsimp only
  intro _
  by_contra! h
  let C : Ctx P := ⟨hyp.1,hyp.2.1,hyp.2.2⟩
  have bad : Bad P := h
  have dead := work_closed work workOK C bad
  rcases bans with h19 | h31 | ⟨h37,h43⟩
  · apply checked_dead C bad (holes work) dead rootOK0
    apply empty_start C
    intro y hy
    change y ∈ [17,23,19] at hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> assumption
  · apply checked_dead C bad (holes work) dead rootOK1
    apply empty_start C
    intro y hy
    change y ∈ [17,23,31] at hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> assumption
  · apply checked_dead C bad (holes work) dead rootOK2
    apply empty_start C
    intro y hy
    change y ∈ [17,23,37,43] at hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> assumption

def state0 : Row := ([103,61,47,43,31,29,13,11,7,5],[17,23,19],103)
def state1 : Row := ([61,47,43,31,29,13,11,7,5],[103,17,23,19],61)
def state2 : Row := ([47,43,31,29,13,11,7,5],[61,17,23,19],47)
def state3 : Row := ([103,61,43,31,29,13,11,7,5],[47,17,23,19],103)
def state4 : Row := ([61,43,31,29,13,11,7,5],[103,47,17,23,19],61)
def state5 : Row := ([43,31,29,13,11,7,5],[61,47,17,23,19],43)
def state6 : Row := ([47,31,29,13,11,7,5],[43,17,23,19],47)
def state7 : Row := ([61,31,29,13,11,7,5],[47,43,17,23,19],61)
def state8 : Row := ([31,29,13,11,7,5],[61,47,43,17,23,19],61)
def state9 : Row := ([29,13,11,7,5],[31,17,23,19],29)
def state10 : Row := ([59,47,43,31,13,11,7,5],[29,17,23,19],59)
def state11 : Row := ([191,157,127,103,79,61,47,43,31,13,11,7,5],[59,29,17,23,19],191)
def state12 : Row := ([257,157,127,103,79,61,47,43,31,13,11,7,5],[191,59,29,17,23,19],257)
def state13 : Row := ([157,127,103,79,61,47,43,31,13,11,7,5],[257,191,59,29,17,23,19],157)
def state14 : Row := ([127,103,79,61,47,43,31,13,11,7,5],[157,59,29,17,23,19],127)
def state15 : Row := ([103,79,61,47,43,31,13,11,7,5],[127,59,29,17,23,19],103)
def state16 : Row := ([157,127,79,61,47,43,31,13,11,7,5],[103,59,29,17,23,19],157)
def state17 : Row := ([127,79,61,47,43,31,13,11,7,5],[157,103,59,29,17,23,19],127)
def state18 : Row := ([79,61,47,43,31,13,11,7,5],[127,103,59,29,17,23,19],79)
def state19 : Row := ([61,47,43,31,13,11,7,5],[79,59,29,17,23,19],61)
def state20 : Row := ([103,79,47,43,31,13,11,7,5],[61,59,29,17,23,19],103)
def state21 : Row := ([79,47,43,31,13,11,7,5],[103,61,59,29,17,23,19],79)
def state22 : Row := ([47,43,31,13,11,7,5],[79,61,59,29,17,23,19],47)
def state23 : Row := ([59,43,31,13,11,7,5],[47,29,17,23,19],59)
def state24 : Row := ([79,71,61,43,31,13,11,7,5],[59,47,29,17,23,19],79)
def state25 : Row := ([71,61,43,31,13,11,7,5],[79,59,47,29,17,23,19],71)
def state26 : Row := ([127,103,79,61,43,31,13,11,7,5],[71,59,47,29,17,23,19],127)
def state27 : Row := ([103,79,61,43,31,13,11,7,5],[127,71,59,47,29,17,23,19],103)
def state28 : Row := ([79,61,43,31,13,11,7,5],[103,71,59,47,29,17,23,19],79)
def state29 : Row := ([61,43,31,13,11,7,5],[79,71,59,47,29,17,23,19],61)
def state30 : Row := ([71,43,31,13,11,7,5],[61,59,47,29,17,23,19],71)
def state31 : Row := ([103,79,43,31,13,11,7,5],[71,61,59,47,29,17,23,19],103)
def state32 : Row := ([79,43,31,13,11,7,5],[103,71,61,59,47,29,17,23,19],79)
def state33 : Row := ([43,31,13,11,7,5],[79,71,61,59,47,29,17,23,19],43)
def state34 : Row := ([59,47,31,13,11,7,5],[43,29,17,23,19],59)
def state35 : Row := ([127,103,79,61,47,31,13,11,7,5],[59,43,29,17,23,19],127)
def state36 : Row := ([103,79,61,47,31,13,11,7,5],[127,59,43,29,17,23,19],103)
def state37 : Row := ([79,61,47,31,13,11,7,5],[103,59,43,29,17,23,19],79)
def state38 : Row := ([61,47,31,13,11,7,5],[79,59,43,29,17,23,19],61)
def state39 : Row := ([103,79,47,31,13,11,7,5],[61,59,43,29,17,23,19],103)
def state40 : Row := ([79,47,31,13,11,7,5],[103,61,59,43,29,17,23,19],79)
def state41 : Row := ([47,31,13,11,7,5],[79,61,59,43,29,17,23,19],47)
def state42 : Row := ([59,31,13,11,7,5],[47,43,29,17,23,19],59)
def state43 : Row := ([71,61,31,13,11,7,5],[59,47,43,29,17,23,19],71)
def state44 : Row := ([103,79,61,31,13,11,7,5],[71,59,47,43,29,17,23,19],103)
def state45 : Row := ([79,61,31,13,11,7,5],[103,71,59,47,43,29,17,23,19],79)
def state46 : Row := ([103,61,31,13,11,7,5],[89,79,71,59,47,43,29,17,23,19],103)
def state47 : Row := ([61,31,13,11,7,5],[103,89,79,71,59,47,43,29,17,23,19],61)
def state48 : Row := ([71,31,13,11,7,5],[61,59,47,43,29,17,23,19],71)
def state49 : Row := ([79,31,13,11,7,5],[71,61,59,47,43,29,17,23,19],79)
def state50 : Row := ([31,13,11,7,5],[79,71,61,59,47,43,29,17,23,19],61)
def state51 : Row := ([47,43,13,11,7,5],[31,29,17,23,19],47)
def state52 : Row := ([43,13,11,7,5],[47,31,29,17,23,19],43)
def state53 : Row := ([47,13,11,7,5],[43,31,29,17,23,19],47)
def state54 : Row := ([13,11,7,5],[47,43,31,29,17,23,19],25)
def state55 : Row := ([31,29,11,7,5],[13,17,23,19],31)
def state56 : Row := ([29,11,7,5],[31,13,17,23,19],29)
def state57 : Row := ([43,41,31,11,7,5],[29,13,17,23,19],43)
def state58 : Row := ([41,31,11,7,5],[43,29,13,17,23,19],41)
def state59 : Row := ([47,43,31,11,7,5],[41,29,13,17,23,19],47)
def state60 : Row := ([43,31,11,7,5],[47,41,29,13,17,23,19],43)
def state61 : Row := ([47,31,11,7,5],[43,41,29,13,17,23,19],47)
def state62 : Row := ([31,11,7,5],[47,43,41,29,13,17,23,19],31)
def state63 : Row := ([11,7,5],[31,29,13,17,23,19],21)
def state64 : Row := ([29,13,7,5],[11,17,23,19],29)
def state65 : Row := ([47,31,13,7,5],[29,11,17,23,19],47)
def state66 : Row := ([31,13,7,5],[47,29,11,17,23,19],31)
def state67 : Row := ([13,7,5],[31,29,11,17,23,19],25)
def state68 : Row := ([7,5],[13,11,17,23,19],13)
def state69 : Row := ([5],[7,17,23,19],5)
def state70 : Row := ([11,7],[5,17,23,19],11)
def state71 : Row := ([7],[11,5,17,23,19],7)
def state72 : Row := ([],[7,5,17,23,19],5)
def state73 : Row := ([5503,823,751,191,127,103,73,47,43,37,19,13,11,7,5],[17,23,31],5503)
def state74 : Row := ([823,751,191,127,103,73,47,43,37,19,13,11,7,5],[5503,17,23,31],3289)
def state75 : Row := ([751,191,127,103,73,47,43,37,19,13,11,7,5],[823,17,23,31],751)
def state76 : Row := ([191,127,103,73,47,43,37,19,13,11,7,5],[751,17,23,31],381)
def state77 : Row := ([257,127,103,73,47,43,37,19,13,11,7,5],[191,17,23,31],257)
def state78 : Row := ([281,127,103,73,47,43,37,19,13,11,7,5],[257,191,17,23,31],281)
def state79 : Row := ([383,127,103,73,47,43,37,19,13,11,7,5],[281,257,191,17,23,31],383)
def state80 : Row := ([127,103,73,47,43,37,19,13,11,7,5],[383,281,257,191,17,23,31],253)
def state81 : Row := ([103,73,47,43,37,19,13,11,7,5],[127,17,23,31],103)
def state82 : Row := ([73,47,43,37,19,13,11,7,5],[103,17,23,31],73)
def state83 : Row := ([127,103,47,43,37,19,13,11,7,5],[73,17,23,31],127)
def state84 : Row := ([103,47,43,37,19,13,11,7,5],[127,73,17,23,31],103)
def state85 : Row := ([47,43,37,19,13,11,7,5],[103,73,17,23,31],93)
def state86 : Row := ([71,43,37,19,13,11,7,5],[47,17,23,31],71)
def state87 : Row := ([103,73,43,37,19,13,11,7,5],[71,47,17,23,31],103)
def state88 : Row := ([73,43,37,19,13,11,7,5],[103,71,47,17,23,31],73)
def state89 : Row := ([43,37,19,13,11,7,5],[73,71,47,17,23,31],43)
def state90 : Row := ([103,73,47,37,19,13,11,7,5],[43,17,23,31],103)
def state91 : Row := ([73,47,37,19,13,11,7,5],[103,43,17,23,31],73)
def state92 : Row := ([47,37,19,13,11,7,5],[73,43,17,23,31],47)
def state93 : Row := ([71,37,19,13,11,7,5],[47,43,17,23,31],71)
def state94 : Row := ([103,73,37,19,13,11,7,5],[71,47,43,17,23,31],103)
def state95 : Row := ([73,37,19,13,11,7,5],[103,71,47,43,17,23,31],73)
def state96 : Row := ([37,19,13,11,7,5],[73,71,47,43,17,23,31],73)
def state97 : Row := ([103,47,43,19,13,11,7,5],[37,17,23,31],103)
def state98 : Row := ([47,43,19,13,11,7,5],[103,37,17,23,31],93)
def state99 : Row := ([71,43,19,13,11,7,5],[47,37,17,23,31],71)
def state100 : Row := ([103,43,19,13,11,7,5],[71,47,37,17,23,31],103)
def state101 : Row := ([43,19,13,11,7,5],[103,71,47,37,17,23,31],85)
def state102 : Row := ([47,19,13,11,7,5],[43,37,17,23,31],47)
def state103 : Row := ([71,19,13,11,7,5],[47,43,37,17,23,31],71)
def state104 : Row := ([103,19,13,11,7,5],[71,47,43,37,17,23,31],103)
def state105 : Row := ([19,13,11,7,5],[103,71,47,43,37,17,23,31],73)
def state106 : Row := ([29,13,11,7,5],[19,17,23,31],29)
def state107 : Row := ([47,43,13,11,7,5],[29,19,17,23,31],47)
def state108 : Row := ([43,13,11,7,5],[47,29,19,17,23,31],43)
def state109 : Row := ([47,13,11,7,5],[43,29,19,17,23,31],47)
def state110 : Row := ([13,11,7,5],[47,43,29,19,17,23,31],25)
def state111 : Row := ([41,37,19,11,7,5],[13,17,23,31],41)
def state112 : Row := ([43,37,19,11,7,5],[41,13,17,23,31],43)
def state113 : Row := ([37,19,11,7,5],[43,41,13,17,23,31],37)
def state114 : Row := ([19,11,7,5],[37,13,17,23,31],37)
def state115 : Row := ([11,7,5],[19,13,17,23,31],11)
def state116 : Row := ([19,13,7,5],[11,17,23,31],37)
def state117 : Row := ([13,7,5],[19,11,17,23,31],13)
def state118 : Row := ([7,5],[13,11,17,23,31],13)
def state119 : Row := ([5],[7,17,23,31],5)
def state120 : Row := ([],[5,17,23,31],5)
def state121 : Row := ([113,103,61,47,31,19,13,11,7,5],[17,23,37,43],113)
def state122 : Row := ([151,131,127,103,61,47,31,19,13,11,7,5],[113,17,23,37,43],151)
def state123 : Row := ([487,131,127,103,61,47,31,19,13,11,7,5],[151,113,17,23,37,43],487)
def state124 : Row := ([131,127,103,61,47,31,19,13,11,7,5],[487,151,113,17,23,37,43],261)
def state125 : Row := ([191,151,127,103,61,47,31,19,13,11,7,5],[131,113,17,23,37,43],191)
def state126 : Row := ([263,151,127,103,61,47,31,19,13,11,7,5],[191,131,113,17,23,37,43],263)
def state127 : Row := ([281,151,127,103,61,47,31,19,13,11,7,5],[263,191,131,113,17,23,37,43],281)
def state128 : Row := ([383,151,127,103,61,47,31,19,13,11,7,5],[281,263,191,131,113,17,23,37,43],383)
def state129 : Row := ([487,151,127,103,61,47,31,19,13,11,7,5],[383,281,263,191,131,113,17,23,37,43],487)
def state130 : Row := ([151,127,103,61,47,31,19,13,11,7,5],[487,383,281,263,191,131,113,17,23,37,43],301)
def state131 : Row := ([191,127,103,61,47,31,19,13,11,7,5],[151,131,113,17,23,37,43],191)
def state132 : Row := ([227,127,103,61,47,31,19,13,11,7,5],[191,151,131,113,17,23,37,43],227)
def state133 : Row := ([263,127,103,61,47,31,19,13,11,7,5],[227,191,151,131,113,17,23,37,43],263)
def state134 : Row := ([281,127,103,61,47,31,19,13,11,7,5],[263,227,191,151,131,113,17,23,37,43],281)
def state135 : Row := ([383,127,103,61,47,31,19,13,11,7,5],[281,263,227,191,151,131,113,17,23,37,43],383)
def state136 : Row := ([563,487,127,103,61,47,31,19,13,11,7,5],[383,281,263,227,191,151,131,113,17,23,37,43],563)
def state137 : Row := ([607,487,127,103,61,47,31,19,13,11,7,5],[563,383,281,263,227,191,151,131,113,17,23,37,43],607)
def state138 : Row := ([487,127,103,61,47,31,19,13,11,7,5],[607,563,383,281,263,227,191,151,131,113,17,23,37,43],487)
def state139 : Row := ([127,103,61,47,31,19,13,11,7,5],[487,383,281,263,227,191,151,131,113,17,23,37,43],253)
def state140 : Row := ([151,131,103,61,47,31,19,13,11,7,5],[127,113,17,23,37,43],151)
def state141 : Row := ([131,103,61,47,31,19,13,11,7,5],[151,127,113,17,23,37,43],131)
def state142 : Row := ([191,151,103,61,47,31,19,13,11,7,5],[131,127,113,17,23,37,43],191)
def state143 : Row := ([151,103,61,47,31,19,13,11,7,5],[191,131,127,113,17,23,37,43],151)
def state144 : Row := ([191,103,61,47,31,19,13,11,7,5],[151,131,127,113,17,23,37,43],191)
def state145 : Row := ([103,61,47,31,19,13,11,7,5],[191,151,131,127,113,17,23,37,43],103)
def state146 : Row := ([113,61,47,31,19,13,11,7,5],[103,17,23,37,43],113)
def state147 : Row := ([131,127,61,47,31,19,13,11,7,5],[113,103,17,23,37,43],131)
def state148 : Row := ([191,151,127,61,47,31,19,13,11,7,5],[131,113,103,17,23,37,43],191)
def state149 : Row := ([263,151,127,61,47,31,19,13,11,7,5],[191,131,113,103,17,23,37,43],263)
def state150 : Row := ([281,151,127,61,47,31,19,13,11,7,5],[263,191,131,113,103,17,23,37,43],281)
def state151 : Row := ([151,127,61,47,31,19,13,11,7,5],[281,263,191,131,113,103,17,23,37,43],151)
def state152 : Row := ([191,127,61,47,31,19,13,11,7,5],[151,131,113,103,17,23,37,43],191)
def state153 : Row := ([227,127,61,47,31,19,13,11,7,5],[191,151,131,113,103,17,23,37,43],227)
def state154 : Row := ([263,127,61,47,31,19,13,11,7,5],[227,191,151,131,113,103,17,23,37,43],263)
def state155 : Row := ([127,61,47,31,19,13,11,7,5],[263,227,191,151,131,113,103,17,23,37,43],253)
def state156 : Row := ([131,61,47,31,19,13,11,7,5],[127,113,103,17,23,37,43],131)
def state157 : Row := ([61,47,31,19,13,11,7,5],[131,127,113,103,17,23,37,43],121)
def state158 : Row := ([113,103,47,31,19,13,11,7,5],[61,17,23,37,43],113)
def state159 : Row := ([127,103,47,31,19,13,11,7,5],[113,61,17,23,37,43],127)
def state160 : Row := ([103,47,31,19,13,11,7,5],[127,113,61,17,23,37,43],103)
def state161 : Row := ([127,47,31,19,13,11,7,5],[113,103,61,17,23,37,43],127)
def state162 : Row := ([47,31,19,13,11,7,5],[127,113,103,61,17,23,37,43],93)
def state163 : Row := ([103,71,61,31,19,13,11,7,5],[47,17,23,37,43],103)
def state164 : Row := ([71,61,31,19,13,11,7,5],[103,47,17,23,37,43],71)
def state165 : Row := ([113,103,61,31,19,13,11,7,5],[71,47,17,23,37,43],113)
def state166 : Row := ([151,131,127,103,61,31,19,13,11,7,5],[113,71,47,17,23,37,43],151)
def state167 : Row := ([131,127,103,61,31,19,13,11,7,5],[151,113,71,47,17,23,37,43],131)
def state168 : Row := ([151,127,103,61,31,19,13,11,7,5],[131,113,71,47,17,23,37,43],151)
def state169 : Row := ([127,103,61,31,19,13,11,7,5],[151,131,113,71,47,17,23,37,43],127)
def state170 : Row := ([131,103,61,31,19,13,11,7,5],[127,113,71,47,17,23,37,43],131)
def state171 : Row := ([103,61,31,19,13,11,7,5],[131,127,113,71,47,17,23,37,43],103)
def state172 : Row := ([113,61,31,19,13,11,7,5],[103,71,47,17,23,37,43],113)
def state173 : Row := ([131,127,61,31,19,13,11,7,5],[113,103,71,47,17,23,37,43],131)
def state174 : Row := ([151,127,61,31,19,13,11,7,5],[131,113,103,71,47,17,23,37,43],151)
def state175 : Row := ([127,61,31,19,13,11,7,5],[151,131,113,103,71,47,17,23,37,43],127)
def state176 : Row := ([61,31,19,13,11,7,5],[127,113,103,71,47,17,23,37,43],121)
def state177 : Row := ([71,31,19,13,11,7,5],[61,47,17,23,37,43],71)
def state178 : Row := ([113,103,31,19,13,11,7,5],[71,61,47,17,23,37,43],113)
def state179 : Row := ([127,103,31,19,13,11,7,5],[113,71,61,47,17,23,37,43],127)
def state180 : Row := ([103,31,19,13,11,7,5],[127,113,71,61,47,17,23,37,43],103)
def state181 : Row := ([113,31,19,13,11,7,5],[103,71,61,47,17,23,37,43],113)
def state182 : Row := ([127,31,19,13,11,7,5],[113,103,71,61,47,17,23,37,43],127)
def state183 : Row := ([31,19,13,11,7,5],[127,113,103,71,61,47,17,23,37,43],121)
def state184 : Row := ([47,19,13,11,7,5],[31,17,23,37,43],47)
def state185 : Row := ([71,19,13,11,7,5],[47,31,17,23,37,43],71)
def state186 : Row := ([103,19,13,11,7,5],[71,47,31,17,23,37,43],103)
def state187 : Row := ([19,13,11,7,5],[103,71,47,31,17,23,37,43],73)
def state188 : Row := ([47,31,29,13,11,7,5],[19,17,23,37,43],47)
def state189 : Row := ([61,31,29,13,11,7,5],[47,19,17,23,37,43],61)
def state190 : Row := ([31,29,13,11,7,5],[61,47,19,17,23,37,43],61)
def state191 : Row := ([29,13,11,7,5],[31,19,17,23,37,43],29)
def state192 : Row := ([59,47,31,13,11,7,5],[29,19,17,23,37,43],59)
def state193 : Row := ([127,103,79,61,47,31,13,11,7,5],[59,29,19,17,23,37,43],127)
def state194 : Row := ([103,79,61,47,31,13,11,7,5],[127,59,29,19,17,23,37,43],103)
def state195 : Row := ([79,61,47,31,13,11,7,5],[103,59,29,19,17,23,37,43],79)
def state196 : Row := ([61,47,31,13,11,7,5],[79,59,29,19,17,23,37,43],61)
def state197 : Row := ([103,79,47,31,13,11,7,5],[61,59,29,19,17,23,37,43],103)
def state198 : Row := ([79,47,31,13,11,7,5],[103,61,59,29,19,17,23,37,43],79)
def state199 : Row := ([47,31,13,11,7,5],[79,61,59,29,19,17,23,37,43],47)
def state200 : Row := ([59,31,13,11,7,5],[47,29,19,17,23,37,43],59)
def state201 : Row := ([71,61,31,13,11,7,5],[59,47,29,19,17,23,37,43],71)
def state202 : Row := ([103,79,61,31,13,11,7,5],[71,59,47,29,19,17,23,37,43],103)
def state203 : Row := ([79,61,31,13,11,7,5],[103,71,59,47,29,19,17,23,37,43],79)
def state204 : Row := ([103,61,31,13,11,7,5],[89,79,71,59,47,29,19,17,23,37,43],103)
def state205 : Row := ([61,31,13,11,7,5],[103,89,79,71,59,47,29,19,17,23,37,43],61)
def state206 : Row := ([71,31,13,11,7,5],[61,59,47,29,19,17,23,37,43],71)
def state207 : Row := ([79,31,13,11,7,5],[71,61,59,47,29,19,17,23,37,43],79)
def state208 : Row := ([31,13,11,7,5],[79,71,61,59,47,29,19,17,23,37,43],61)
def state209 : Row := ([47,13,11,7,5],[31,29,19,17,23,37,43],47)
def state210 : Row := ([13,11,7,5],[47,31,29,19,17,23,37,43],25)
def state211 : Row := ([47,41,31,19,11,7,5],[13,17,23,37,43],47)
def state212 : Row := ([41,31,19,11,7,5],[47,13,17,23,37,43],41)
def state213 : Row := ([61,47,31,19,11,7,5],[41,13,17,23,37,43],61)
def state214 : Row := ([47,31,19,11,7,5],[61,41,13,17,23,37,43],47)
def state215 : Row := ([31,19,11,7,5],[47,41,13,17,23,37,43],31)
def state216 : Row := ([19,11,7,5],[31,13,17,23,37,43],19)
def state217 : Row := ([29,11,7,5],[19,13,17,23,37,43],29)
def state218 : Row := ([41,31,11,7,5],[29,19,13,17,23,37,43],41)
def state219 : Row := ([47,31,11,7,5],[41,29,19,13,17,23,37,43],47)
def state220 : Row := ([31,11,7,5],[47,41,29,19,13,17,23,37,43],31)
def state221 : Row := ([11,7,5],[31,29,19,13,17,23,37,43],21)
def state222 : Row := ([61,47,31,19,13,7,5],[11,17,23,37,43],61)
def state223 : Row := ([47,31,19,13,7,5],[61,11,17,23,37,43],47)
def state224 : Row := ([31,19,13,7,5],[47,11,17,23,37,43],31)
def state225 : Row := ([19,13,7,5],[31,11,17,23,37,43],19)
def state226 : Row := ([29,13,7,5],[19,11,17,23,37,43],29)
def state227 : Row := ([47,31,13,7,5],[29,19,11,17,23,37,43],47)
def state228 : Row := ([31,13,7,5],[47,29,19,11,17,23,37,43],31)
def state229 : Row := ([13,7,5],[31,29,19,11,17,23,37,43],25)
def state230 : Row := ([19,7,5],[13,11,17,23,37,43],19)
def state231 : Row := ([7,5],[19,13,11,17,23,37,43],13)
def state232 : Row := ([5],[7,17,23,37,43],5)
def state233 : Row := ([],[5,17,23,37,43],5)

def compactRows : List Row := [state0,state1,state2,state3,state4,state5,state6,state7,state8,state9,state10,state11,state12,state13,state14,state15,state16,state17,state18,state19,state20,state21,state22,state23,state24,state25,state26,state27,state28,state29,state30,state31,state32,state33,state34,state35,state36,state37,state38,state39,state40,state41,state42,state43,state44,state45,state46,state47,state48,state49,state50,state51,state52,state53,state54,state55,state56,state57,state58,state59,state60,state61,state62,state63,state64,state65,state66,state67,state68,state69,state70,state71,state72,state73,state74,state75,state76,state77,state78,state79,state80,state81,state82,state83,state84,state85,state86,state87,state88,state89,state90,state91,state92,state93,state94,state95,state96,state97,state98,state99,state100,state101,state102,state103,state104,state105,state106,state107,state108,state109,state110,state111,state112,state113,state114,state115,state116,state117,state118,state119,state120,state121,state122,state123,state124,state125,state126,state127,state128,state129,state130,state131,state132,state133,state134,state135,state136,state137,state138,state139,state140,state141,state142,state143,state144,state145,state146,state147,state148,state149,state150,state151,state152,state153,state154,state155,state156,state157,state158,state159,state160,state161,state162,state163,state164,state165,state166,state167,state168,state169,state170,state171,state172,state173,state174,state175,state176,state177,state178,state179,state180,state181,state182,state183,state184,state185,state186,state187,state188,state189,state190,state191,state192,state193,state194,state195,state196,state197,state198,state199,state200,state201,state202,state203,state204,state205,state206,state207,state208,state209,state210,state211,state212,state213,state214,state215,state216,state217,state218,state219,state220,state221,state222,state223,state224,state225,state226,state227,state228,state229,state230,state231,state232,state233]

set_option maxRecDepth 16384 in
theorem rootOK0 : checkCell compactRows root0 = true := by decide +kernel



set_option maxRecDepth 16384 in
theorem rootOK1 : checkCell compactRows root1 = true := by decide +kernel



set_option maxRecDepth 16384 in
theorem rootOK2 : checkCell compactRows root2 = true := by decide +kernel


def group0 : List CheckCell := [⟨state0,9,0x590003859000384000e001942c8001c200070b2000708001c0032800ef1b2cb00068596000d0007e32cb00068596000d0007e0028c2d96000d0b2c001a000fc2d96000d0b2c001a000fc005480177180c4c⟩,⟨state1,9,0x2c8001c65900038cb2000700072164000e164000e000e4004b8c02be3⟩,⟨state2,9,0x16cb200071800fc2d9659000384000e001946009d001aa3⟩,⟨state3,11,0x2c8001c200070b2000708001c00328cb000685800342c8001c200070b2000708001c00328590003800390b2000708001c00328cb2c8001c001c85900038590003800390012e3009685900038c007e00e4c⟩,⟨state4,13,0x59000384000e1000384000e100038cb000685800342c8001c2000708001c2000708001c2c8001c20007000ca32c001a16000d003ba3⟩,⟨state5,12,0x2c8001c200070b000685800346596000d0b0006800710b2000708001c20007196000d0b0006859000384000e10003859000380039196000d0b000680159004f23⟩,⟨state6,9,0x16cb000685b2c8001c6003f000ee32cb2000708001c6006b196cb2000708001c6006b00146005ac⟩,⟨state7,13,0x164000e1000385800342cb000685800342c001a0028c6596000d0b000685800342c8001c2000708001c2000708001c65800342c001a16000d0030a00934⟩]
theorem groupOK0 : group0.all (checkCell []) = true := by decide +kernel

def group1 : List CheckCell := [⟨state8,8,0x59000384000e16000d0b2c001a100038580034004e8cb2000708001c2c001a165800342c001a16000d001460057c⟩,⟨state9,9,0x2c8001c6596000d0b2c001a000fc600a90b2c8001c20007000ca164000e10003859000384000e0019400778cb2c001a16580034001f8c0152009fc⟩,⟨state10,8,0x2cb60013196cb600130009616cb200071800fc65b2c8001c6003f000ee00464⟩,⟨state11,7,0xb200070b2000708001c00328cb200070b200070007232c8001c2cb00068003f0013a0057c⟩,⟨state12,7,0x2c8001c200071964000e10003800650b2c8001c20007000ca0025c⟩,⟨state13,13,0x164000e10003859000384000e1000384000e1000384000e004542c8001c2c8001c20007000ca0030c2c8001c200070b2000708001c2000708001c2c8001c001c8011b0b200070b2000708001c0032800c30051a32cb20007000721659000380039000d6003ec⟩,⟨state14,11,0x2c8001c2c8001c200070b2000708001c20007001220046c2c8001c001c8590003800391964000e10003859000384000e1000380091180484⟩,⟨state15,12,0x164000e164000e000e42c8001c001c8cb0006859000384000e10003859000384000e001942c8001c2000708001c2c8001c20007000ca0046c65900038590003800390012e164000e164000e000e4004b859000384000e32cb2000708001c0032800970024e01494⟩]
theorem groupOK1 : group1.all (checkCell []) = true := by decide +kernel

def group2 : List CheckCell := [⟨state16,11,0x2c8001c200070b2000708001c0032859000384000e164000e164000e000e4004b801211964000e164000e000e4004b85900038590003800390012e164000e164000e000e4004b859000385900038003919659000380039000d6004b4⟩,⟨state17,9,0x2c8001c200070b2000700072164000e000e42c8001c001c8cb2000708001c2000718025c⟩,⟨state18,13,0x2c8001c200070b200070007216000d0b2000708001c200070b2000708001c20007001223200070b200070b20007000720025c2c8001c2c8001c001c800970b2c8001c001c8006b007023⟩,⟨state19,15,0x164000e16000d0b2000708001c2000708001c2000708001c2c8001c001c8cb0006858003400ee8cb2000708001c200070b00068cb0006859000384000e100038590003800390b200070007232c001a16000d0036e00b5c⟩,⟨state20,12,0xb2000708001c20007196000d0b200070b200070007216580034001f800fb0b200070b0006858003465800342c8001c2000708001c2c8001c200070b20007000720030c6596000d0007e16580034001f85900038cb000680071005ba00f5c⟩,⟨state21,10,0x59000384000e1000385800342c8001c2000708001c2c8001c001c800ef1964000e1000384000e16000d196000d0b200070b2000700072164000e000e42cb00068003f002b2009e4⟩,⟨state22,12,0x2c8001c2000708001c200070b00068cb200070b00068006b0b2000708001c2000708001c65800342c8001c2000708001c20007196000d0b000680127004823⟩,⟨state23,11,0xb200070b2c001a000fc65900038596000d0007e002742cb00068596000d0007e32c8001c2000708001c65800342c8001c2000708001c2c8001c001c8cb0006801270042a00b8c⟩]
theorem groupOK2 : group2.all (checkCell []) = true := by decide +kernel

def group3 : List CheckCell := [⟨state24,9,0x2c8001c2c8001c001c8cb200070b200070007232c8001c2c8001c001c8cb200070b20007000720025c00ac8021b0b200071965900038590003800390012e003242c8001c2c8001c001c8cb200070b200070007232c8001c2cb2000700072001ac00648018b0049a00e7c⟩,⟨state25,7,0x5b2c001a164000e32c8001c2c8001c001c8c013a00404⟩,⟨state26,10,0xb2000708001c2c8001c20007000ca32cb2000700072001ac2c8001c2000708001c2c8001c2000708001c00488cb2000708001c2c8001c2000708001c00488011b0b2c8001c200070b20007000720030c2c8001c2c8001c001c80097003620118c⟩,⟨state27,7,0x164000e100038cb2000700072164000e164000e164000e10003800650018600484⟩,⟨state28,12,0x2c8001c2000708001c2c8001c20007000ca164000e1000384000e164000e1000384000e0024400a38cb2000708001c2000708001c2000719000385900038590003800390012e164000e164000e1000384000e10003800bd0b20007000721659000384000e00194200070b2000708001c00328014d005d60139c⟩,⟨state29,11,0xb2000708001c2000708001c2c8001c200070b2000708001c200070012216000d0029a32cb2000708001c003284000e164000e164000e16000d000d616000d001f60078c2cb00068596000d0007e0028c⟩,⟨state30,8,0xb65800342cb00068003f0b200070b200070007232cb2000700072001ac2cb2000700072164000e32cb2c001a000fc0038800d5002ca00adc⟩,⟨state31,7,0xb2c8001c001c8590003859000384000e00194006185964000e000e42c8001c2c8001c2c8001c001c80097001ea00614⟩]
theorem groupOK3 : group3.all (checkCell []) = true := by decide +kernel

def group4 : List CheckCell := [⟨state32,9,0x59000384000e1000384000e164000e1000384000e164000e1000384000e0024400a38cb200070b2000708001c0032859000384000e10003859000384000e10003800910028e008bc⟩,⟨state33,11,0xb2c8001c200070b2000708001c200070012210003801470b2000708001c2c8001c2c8001c20007000ca10003800ef002f2165800342cb00068003f001463⟩,⟨state34,7,0x165800346596000d0007e1658003465b2c8001c6003f000ee00384⟩,⟨state35,13,0x164000e1000384000e164000e000e465800342c8001c2000708001c200070b2000708001c2000708001c005e8cb200070b20007000720025c2c8001c2c8001c001c800970b2c8001c001c8006b0075a164000e32c8001c200070b2000708001c00328c01ea00564⟩,⟨state36,9,0xb2000708001c20007196000d0b2000708001c2c8001c001c800c30b2c001a000fc⟩,⟨state37,10,0xb2000708001c200070b0006859000384000e10003859000380039001de32cb00068003f0b2c001a164000e1000384000e164000e000e400778596000d0007e006dc⟩,⟨state38,9,0x2c8001c200070b0006859000385800342c001a0027465900038596000d0007e002742cb000685800342c8001c2c001a16000d0013a165800342cb00068003f00146007ec⟩,⟨state39,8,0x596000d0b2000708001c2c8001c001c800c30b2c001a000fc2cb0006859000384000e164000e000e400618596000d0007e0062c⟩]
theorem groupOK4 : group4.all (checkCell []) = true := by decide +kernel

def group5 : List CheckCell := [⟨state40,10,0xb2000708001c2000708001c2c8001c2000708001c200070017a32cb00068003f0b2c001a164000e1000384000e164000e000e400778596000d0007e006dc⟩,⟨state41,9,0x2cb0006859000384000e16000d0012e164000e164000e000e4004b859000385800342c8001c2c001a16000d0013a164000e16580034001f8009d003de3⟩,⟨state42,8,0x2c8001c200070b200070b00068006b1964000e10003859000385800340035800f50b200070b00068590003858003400358cb200070b00068596000d0b000680071002020089c⟩,⟨state43,8,0xb2c001a16580034001f8596000d0b2c001a000fc0051859000385900038003919659000380039000d616590003800390b2c8001c001c8006b001f600934⟩,⟨state44,8,0x59000384000e164000e10003859000384000e001940077859000385964000e000e40035800c90b200070b2000700072164000e10003859000384000e0019400778596000d0b2c8001c001c8006b0019e00a7c⟩,⟨state45,11,0x2c8001c2000708001c2000708001c2c8001c2000708001c2000708001c00748cb200070b2000708001c0032800c30b2000708001c2c8001c20007000ca164000e1000384000e10003859000384000e1000380091002e6165800342c8001c2c8001c001c80097001f600e9c⟩,⟨state46,9,0xb2000708001c200070b2000708001c0032859000384000e164000e100038006508001c2c8001c2c001a001ac00d585900038596000d0007e00274⟩,⟨state47,11,0x2c8001c2000708001c2000708001c2c8001c20007000ca164000e1000384000e1000384000e164000e1000380065002e632c8001c2c8001c20007000ca0030c⟩]
theorem groupOK5 : group5.all (checkCell []) = true := by decide +kernel

def group6 : List CheckCell := [⟨state48,7,0xb2c001a16580034001f8596000d0b2c001a000fc0051859659000380039000d616590003800390b2c8001c001c8006b001f6006f4⟩,⟨state49,11,0x590003859000384000e10003859000384000e1000384000e10003800e90b200070b2000708001c0032800c30050e164000e10003859000384000e10003800910b2000708001c0032859000384000e164000e10003859000384000e001940077859000385964000e000e40035800c9004ce010c4⟩,⟨state50,13,0x164000e1000384000e1000384000e10003859000384000e1000384000e10003859000384000e0019400b98cb200070b2000708001c0032800c30b2000708001c2000708001c2c8001c2000708001c200070b2000708001c0032801470b200070b20007000720025c017285900038596000d0007e00274⟩,⟨state51,11,0x5964000e10003800650b200070b2000708001c0032800c3196590003859000384000e1000384000e002f4008d859000384000e165800342c8001c200070b20007000720030c0093801b100646165800346596000d0007e002a4⟩,⟨state52,12,0xb200070b2000708001c2c8001c2000708001c00488011b08001c65964000e1000384000e002442c8001c200070b2000708001c0032800ef003ae164000e16580034001f85964000e000e42c8001c2cb2000700072001ac00648015900436165900038590003800390012e00324⟩,⟨state53,11,0x59000384000e10003859000384000e164000e1000384000e00244200070028e32c8001c2c8001c2000708001c0048859000384000e10003859000384000e164000e000e40061801790051a16596000d0007e001c4⟩,⟨state54,9,0x590003859000384000e10003800910b2000708001c200070b2000708001c00328011b0b20007000723⟩,⟨state55,10,0x59000385964000e000e400358cb20007196000d000e2164000e100038cb20007000721659000380039000d616590003800391964000e164000e000e46009d0026600ac42c8001c65800342c8001c20007196000d0013a004cc⟩]
theorem groupOK6 : group6.all (checkCell []) = true := by decide +kernel

def group7 : List CheckCell := [⟨state56,7,0xb20007196000d0b200070b00068006b0b2c001a000fc⟩,⟨state57,10,0x59000384000e32c8001c001c859659000384000e100038009100186003d42cb00068003f0b2000708001c65964000e10003800650012e165965800342cb2000700072001ac00678010100266009fc⟩,⟨state58,8,0xb2c8001c20007000ca164000e164000e10003800650018616580034001f85964000e000e42c8001c2cb2000708001c003280097001ea00614⟩,⟨state59,11,0xb2000708001c200071964000e000e42cb2000708001c2000708001c005e859000384000e0019400bc8596580034001f85964000e1000384000e10003800bd0b200070b20007000720025c00d5802410b2c001a000fc⟩,⟨state60,12,0x2c8001c2000708001c200071900038590003859000384000e001940061859000384000e164000e000e4006185900038590003800390b200070b2000708001c0032800c30b2000708001c2c8001c001c800c3004ce164000e1659000380039000d600324⟩,⟨state61,8,0xb200070b2000708001c2c8001c20007000ca003bc2c8001c2c8001c20007000ca164000e10003859000384000e001940077801d70b2c001a000fc⟩,⟨state62,11,0xb2000708001c200070b2000708001c2000700122164000e1000384000e10003800bd0b2000708001c200070b2000708001c2c8001c2000708001c00488011b0b2000708001c200070b2000700072003bc01728cb200070b20007000720025c⟩,⟨state63,10,0x59000384000e10003859000384000e16000d0012e164000e1000384000e164000e000e42c8001c200070b00068009700356164000e100038590003800390b2000708001c2c8001c001c800c3003563⟩]
theorem groupOK7 : group7.all (checkCell []) = true := by decide +kernel

def group8 : List CheckCell := [⟨state64,9,0xb2c001a164000e164000e10003800650b200070b2000708001c0032800c319659000380039000d600904⟩,⟨state65,8,0x590003859000384000e001942c8001c200070b2000708001c0032800ef0b2000708001c2c8001c20007000ca164000e10003859000384000e001940077802030b200070b20007000720025c⟩,⟨state66,11,0x164000e1000384000e1000384000e164000e1000384000e164000e1000384000e002442c8001c200070b2000708001c0032800ef004b632c8001c200070b2000708001c0032800ef0b2000708001c2c8001c20007000ca003bc⟩,⟨state67,9,0x2c8001c2000708001c2000708001c659000384000e1000384000e002f4⟩,⟨state68,13,0x2c8001c200070b2000708001c2c8001c2000708001c200070b2000708001c2000708001c005e84000e0072c2c8001c2000708001c200070b200070b200070007210003800c30034a0107c2c8001c200070b2c8001c2c8001c001c800970b200070b2c001a000fc004e8018b0042a3⟩,⟨state69,13,0x1659000384000e100038009108001c65964000e10003859000384000e1000384000e164000e1000384000e0024400b9801fd0b2000708001c2c8001c2c8001c20007000ca0030c00a68c074e3⟩,⟨state70,12,0x1659000384000e164000e1000384000e1000384000e003a4200070033e32c8001c2c8001c2000708001c00488590003859000384000e001942c8001c2000708001c2c8001c2c8001c20007000ca0030c00bc80261180dec⟩,⟨state71,9,0xb2000708001c2c8001c2000708001c00488cb200070b2000708001c00328c01923⟩]
theorem groupOK8 : group8.all (checkCell []) = true := by decide +kernel

def group9 : List CheckCell := [⟨state72,6,0x2c8001c65900038c007e3⟩,⟨state73,8,0x164000e32c001a164000e16580034001f8cb658003400228010d0b20007196c0026165800342cb00068003f196cb00068004500226006bc⟩,⟨state74,10,0x596000d0b2cb00068003f000e232cb00068cb2c001a32cb00068003f001520044c2c8001c65800342c8001c200070b200070b00068006b196cb000680045002ca165800346596000d196580034001f800a90022600ccc⟩,⟨state75,11,0x164000e1000384000e164000e164000e10003800650b2000700072004846590003859000384000e001942c8001c2c8001c2c8001c20007000ca0030c0090802091b⟩,⟨state76,9,0x164000e36590003859000384000e001946c019e3⟩,⟨state77,12,0x2db2c8001c6c008a164000e365900038590003859000384000e1000380091001de360159003863⟩,⟨state78,9,0xb65b00098cb2000708001c6cb60013001523⟩,⟨state79,12,0x2cb00068cb6590003859000380039180274006a8cb200071964000e10003859000384000e00194600f51964000e1000384000e3659000384000e164000e164000e10003859000384000e001942c8001c200070b2000708001c0032800ef0040600984602f100766014dc⟩]
theorem groupOK9 : group9.all (checkCell []) = true := by decide +kernel

def group10 : List CheckCell := [⟨state80,12,0x596000d0b00068cb20007196000d0b0006800a30b65b00098004b0b200070b00068cb600130b2c001a32c001a16c0026002bc2d96c00260012c00f685b2cb00068c008a001f42d9658003460045000fa3⟩,⟨state81,14,0x5900038590003800391964000e164000e000e4004b8596000d0007e16580034001f8cb2c8001c001c8cb2c8001c001c8006b0020216590003800391801c42cb00068596000d0007e300548cb2c001a32cb00068003f1802bc⟩,⟨state82,15,0x2c8001c2c8001c001c858003465800342c8001c6003f0b200071800fc65964000e000e42c8001c200070b20007000720030c2c8001c001c8cb200071964000e000e4004e8596000d1801142c8001c6003f0b2c001a300228cb20007196580034001f8c015201214⟩,⟨state83,16,0x59000384000e10003859000384000e1000384000e002f42c8001c001c8590003800391964000e10003800650b2c8001c001c8cb2c8001c001c8006b00202164000e3001f85900038596000d0007e300518cb2c001a32cb00068003f1802bc⟩,⟨state84,12,0x164000e1000384000e100038cb200070007216000d0b00068cb200071800fc⟩,⟨state85,11,0x596000d0b000685800342c8001c6003f196590003800390b200070007216000d0b0006858003465900038c007e00724⟩,⟨state86,9,0x16cb2c001a300228596000d196580034600450015e16cb00068cb65900038c007e3003e85b2c8001c6003f1965800346596000d180114600b5002ae009a4⟩,⟨state87,12,0x16590003800390b200070007232c8001c2c001a32c001a0028c2c8001c2000708001c200071964000e10003800650b2000708001c20007196000d0019232c8001c2c001a32c8001c6003f001aa00cec⟩]
theorem groupOK10 : group10.all (checkCell []) = true := by decide +kernel

def group11 : List CheckCell := [⟨state88,11,0x164000e1000384000e32c8001c20007000ca100038590003858003400358cb200070b200070007216580034001f8596000d0b000680071196000d0b2c001a32c001a16000d0015200a5c⟩,⟨state89,13,0x2c8001c2000708001c2c8001c20007000ca32c8001c2000708001c200070b2000708001c200070012232c001a165800342c001a001c40120859000384000e32cb00068003f0b200070b2000708001c2000700122164000e10003800651964000e1000385800346580034006780273006ce3⟩,⟨state90,10,0xb200070b0006858003465900038c007e16c002616590003800390b0006858003465900038c007e164000e10003859000384000e001946c01f600964⟩,⟨state91,12,0xb2000708001c2c001a32d8004c2cb2000708001c003285800342c001a16000d1964000e100038c00d616c0026007ec⟩,⟨state92,13,0x59000384000e10003858003465800342c8001c2000708001c200070b00068cb000685b00098015f0b2000708001c20007196000d0b600130b2000708001c2c001a16000d1964000e3001f85b00098016b005223⟩,⟨state93,7,0xb65800342cb2c001a30022800770b20007196580034600450b200071965800346004500152005dc⟩,⟨state94,9,0x164000e100038c8001c2c8001c001c8596000d0007e164000e164000e000e465800342cb00068003f0b20007196000d000e200724⟩,⟨state95,12,0x2c8001c2000708001c2c8001c20007000ca32cb00068003f0b2000708001c2000708001c64000e16000d0b2000708001c00328596000d0007e0083c⟩]
theorem groupOK11 : group11.all (checkCell []) = true := by decide +kernel

def group12 : List CheckCell := [⟨state96,10,0x2c8001c2000708001c200071964000e000e42c8001c200070b2000708001c00328596000d0007e0054c2c8001c2c8001c001c8596000d0007e164000e164000e000e42cb00068003f001f60086c⟩,⟨state97,11,0x59000384000e10003858003465800342c8001c2c001a16000d0013a164000e16000d0b00068cb000685800342c8001c2c8001c001c8cb000685800342c8001c6003f002ca00a442d96c00260012c⟩,⟨state98,12,0x2c8001c2000708001c200070b00068cb2000708001c2c001a0025c2c8001c2000708001c20007196000d0b0006859000384000e100038cb000685800342c001a004b4013c8596c002600114⟩,⟨state99,7,0x165900038003919659000380039000d616590003800390b2cb00068003f000e200404⟩,⟨state100,8,0x1659000384000e001942c8001c2c8001c001c800970b200070b200070b00068006b0b200070b20007000720025c00c285900038596000d0007e00274⟩,⟨state101,9,0x2cb2000708001c2000700122164000e10003859000384000e10003800910b2000708001c2c8001c20007000ca003bc011785900038596000d0007e00274⟩,⟨state102,11,0x5964000e1000384000e002442cb00068003f0b200070b0006859000384000e16000d0012e16580034001f8018b0b2c001a000fc2c8001c2c8001c200070b0006800970b2c001a000fc2c8001c2c001a164000e100038580034004b8596000d0007e0062c2cb00068003f006da3⟩,⟨state103,6,0x59659000380039000d6164000e1659000380039000d600324⟩]
theorem groupOK12 : group12.all (checkCell []) = true := by decide +kernel

def group13 : List CheckCell := [⟨state104,9,0xb2000708001c2000708001c2c8001c2000708001c2c8001c200070b20007000720030c2c8001c200070b20007000720030c0130859000384000e164000e16000d000d6003d4⟩,⟨state105,10,0x164000e164000e1000384000e10003859000384000e1000384000e002f42c8001c200070b20007000720030c0143859000384000e164000e16000d000d6003d4⟩,⟨state106,9,0x2c8001c6596000d0b2c001a000fc600a90b2c8001c20007000ca164000e10003859000384000e0019400778cb2c001a16580034001f8c0152009fc⟩,⟨state107,11,0x5964000e10003800650b200070b2000708001c0032800c3196590003859000384000e1000384000e002f4008d859000384000e165800342c8001c200070b20007000720030c0093801b100646165800346596000d0007e002a4⟩,⟨state108,12,0xb200070b2000708001c2c8001c2000708001c00488011b08001c65964000e1000384000e002442c8001c200070b2000708001c0032800ef003ae164000e16580034001f85964000e000e42c8001c2cb2000700072001ac00648015900436165900038590003800390012e00324⟩,⟨state109,11,0x59000384000e10003859000384000e164000e1000384000e00244200070028e32c8001c2c8001c2000708001c0048859000384000e10003859000384000e164000e000e40061801790051a16596000d0007e001c4⟩,⟨state110,9,0x590003859000384000e10003800910b2000708001c200070b2000708001c00328011b0b20007000723⟩,⟨state111,9,0x59000384000e32c8001c20007000ca164000e164000e000e46596580034001f8007100266164000e164000e1000380065196590003859000384000e001940061800f50b200070b2c001a000fc6596000d196580034001f800a9002e200de4⟩]
theorem groupOK13 : group13.all (checkCell []) = true := by decide +kernel

def group14 : List CheckCell := [⟨state112,11,0xb2000708001c6590003800390b2c8001c2000708001c200070017a1659000380039000d6005fc2c8001c2cb2000700072001ac00648590003859000384000e1000380091196580034001f85964000e1000384000e002442cb00068003f0024e00a94⟩,⟨state113,10,0xb2000708001c200070b2000708001c2c8001c20007000ca003bc65900038590003800390012e164000e1000384000e32c8001c001c8590003859000384000e1000384000e002f42cb00068003f002fe00a64⟩,⟨state114,12,0x164000e1000384000e100038c8001c2c8001c001c859000384000e1000384000e3200070b2000700072164000e1000384000e100038cb2000708001c00328014d0057e165800342c8001c2000708001c200071964000e10003859000384000e00194600f5003ba00904⟩,⟨state115,12,0x59000384000e10003859000384000e16000d0012e164000e1000384000e164000e000e42c8001c200070b00068009700356164000e100038590003800390b2000708001c2c8001c001c800c30035632c8001c65800342c8001c2c001a001ac2cb00068003f002ca3⟩,⟨state116,11,0x2c8001c2c8001c001c85964000e10003800650012e164000e1000384000e164000e1000384000e00244659000384000e164000e1000380065001de164000e10003800650b2000708001c659000385900038590003800390012e003d42c8001c200070b200070b2c001a000fc004e80127005a201784⟩,⟨state117,11,0x59000384000e1000384000e100038cb2000708001c2000708001c005e8596000d0007e3⟩,⟨state118,10,0x164000e10003859000384000e00194659000384000e164000e10003800650b200070b00068006b0b2000708001c2c8001c2000708001c0048859000384000e164000e000e4006180203180eb4⟩,⟨state119,11,0x164000e16000d19659000384000e00194659000384000e10003859000384000e164000e10003859000380039001860053460209005963⟩]
theorem groupOK14 : group14.all (checkCell []) = true := by decide +kernel

def group15 : List CheckCell := [⟨state120,10,0xb65b00098cb2000708001c65900038c007e32d964000e164000e1000384000e00244600f50025a0089c⟩,⟨state121,11,0xb2000708001c2c8001c20007000ca3659000384000e32cb2000700072001ac2cb00068003f1965800346596000d0007e16580034001f8010d180a74⟩,⟨state122,11,0x164000e32c8001c6003f0b2c001a32cb00068c008a002bc6596000d196580034600450b2c001a32cb00068c008a002bc00c185b65b000985b2d8004c002585b65b000985900038d964000e100038d801c4006d801510046e3⟩,⟨state123,8,0x16cb00068596000d0007e165800346596000d0007e165800342cb00068003f00146005c42d96000d0b2c001a000fc2cb00068cb2c001a000fc2d96000d0b65800340022800af002fa0092c⟩,⟨state124,10,0x165800342cb00068003f0b2cb2000700072001ac2cb20007000721659000380039000d6003ec00de85900038cb00068596000d0007e164000e164000e000e465964000e000e4003585964000e000e42cb2000700072001ac007d8024d0068e3⟩,⟨state125,9,0x5964000e000e42cb2000700072001ac659000384000e32c8001c200071801ac007d8596000d196cb0006800450b65b00098004b0023e3⟩,⟨state126,9,0xb200070b200070007232cb2000700072001ac2cb20007000721659000380039000d6003ec6596000d196580034001f85b2c001a16cb0006800450015e005f4⟩,⟨state127,8,0x2c8001c2c8001c001c8cb2c8001c001c8006b1965800346596000d0007e002a4⟩]
theorem groupOK15 : group15.all (checkCell []) = true := by decide +kernel

def group16 : List CheckCell := [⟨state128,9,0x5964000e10003800650b200070b2000708001c0032800c319659000380039000d6164000e164000e000e46596000d0b2c001a000fc00518596000d196cb0006800450015e008e4⟩,⟨state129,11,0x2c8001c200070b2000708001c00328cb200070b2000708001c0032800c30b2c001a16580034001f800a30b2c8001c001c8596000d0007e0033c2cb00068580034003885b2c001a00114⟩,⟨state130,12,0x164000e164000e164000e1000384000e00244007785900038590003800390012e16590003800390b2c001a000fc00678590003858003400358cb2c001a000fc⟩,⟨state131,10,0x164000e164000e000e46596000d0007e164000e164000e164000e100038006500186164000e1659000380039000d600324010785900038cb2c001a000fc2cb00068003f0b2c8001c001c8596000d0b2c001a000fc00518596000d0b2c001a000fc0051801fb0064e3⟩,⟨state132,8,0x5964000e164000e000e4004b8596000d0b2c001a000fc005185964000e000e42c8001c2c8001c001c800970b2c001a16580034001f800a3003de3⟩,⟨state133,9,0x5964000e000e42c8001c2c8001c001c800970b200070b2000708001c0032859000384000e164000e1000380065001de0075c65964000e000e42c8001c2cb00068003f0013a164000e164000e164000e000e4004b85900038590003800390b200070b2c001a000fc004e80159004e600f14⟩,⟨state134,8,0x164000e164000e164000e10003800650018632cb2000700072164000e164000e1000380065001860054c⟩,⟨state135,9,0x164000e164000e100038006519659000380039000d6164000e164000e1000384000e002442c8001c2c8001c20007000ca0030c00eb85964000e10003800650b2c8001c001c8006b0b200070b2000708001c2000700122164000e164000e164000e000e4004b800f50041200d54⟩]
theorem groupOK16 : group16.all (checkCell []) = true := by decide +kernel

def group17 : List CheckCell := [⟨state136,5,0x165800342cb2000700072001ac⟩,⟨state137,9,0x164000e164000e1000384000e002442c8001c200070b2000708001c0032800ef0b200070b2000708001c003285900038590003800390012e005fc2c8001c200070b20007000720030c⟩,⟨state138,9,0xb200070b2000708001c2000700122164000e10003800650b200070b2000708001c00328596000d0007e0049c2c8001c2c001a001ac⟩,⟨state139,12,0x59000384000e100038590003859000384000e0019420007001de164000e16000d000d6164000e164000e1000384000e00244200070b200070b2000708001c003285900038590003800390012e005fc2c8001c200070b20007000720030c01d385900038590003800390012e3⟩,⟨state140,8,0x165800342cb00068003f1965800342cb00068003f00146165800342cb00068003f0b2c001a16580034001f800a3002d63⟩,⟨state141,9,0x164000e10003859000384000e001942c8001c200070b2000708001c0032800ef1964000e10003859000384000e001942c8001c200070b200070b200070b20007000720025c007a8017f005263⟩,⟨state142,8,0x590003859000380039196580034001f85964000e000e42cb00068003f0019e3⟩,⟨state143,13,0x164000e1000384000e100038cb2000700072164000e10003859000384000e001942c8001c001c8014d0b200070b200070b2c8001c001c8006b001920049c65900038cb2000700072002742c8001c200071964000e164000e1000380065001860054c⟩]
theorem groupOK17 : group17.all (checkCell []) = true := by decide +kernel

def group18 : List CheckCell := [⟨state144,8,0xb200070b2000708001c2000700122164000e10003859000384000e1000380091002363⟩,⟨state145,15,0x164000e1000384000e10003859000384000e1000384000e1000384000e00454659000384000e164000e10003859000384000e100038009100236006942cb2000708001c0032800970b2c8001c2000708001c0048800c30b2000708001c2c8001c2000708001c00488c02423⟩,⟨state146,8,0x16cb200070b200070007232c8001c2c8001c001c8009718057c⟩,⟨state147,9,0xb200070b2000700072164000e164000e000e4004b8cb200070b2c8001c001c8006b0b2c001a1659000380039000d60033c00de8cb2c001a32cb00068003f0b2c001a16580034001f800a31805dc⟩,⟨state148,8,0x5900038cb00068596000d0007e165800342cb00068003f001463⟩,⟨state149,5,0x164000e32cb2000700072001ac⟩,⟨state150,6,0x2cb200070007232cb2000700072001ac⟩,⟨state151,13,0x164000e1000384000e100038cb2000708001c00328596000d0007e164000e10003859000384000e001942c8001c20007000ca16580034001f801dd0b2c001a164000e000e42cb00068596000d0007e0028c00b2859000384000e32cb00068003f0019e3⟩]
theorem groupOK18 : group18.all (checkCell []) = true := by decide +kernel

def group19 : List CheckCell := [⟨state152,8,0x590003859000384000e001942c8001c2c8001c001c800970b200070b200070b20007000720025c2c8001c2c8001c001c80097003623⟩,⟨state153,7,0x2c8001c200070b2000708001c20007001223⟩,⟨state154,6,0xb2000708001c659000384000e00194⟩,⟨state155,14,0x2c8001c2000708001c2000708001c2000708001c659000384000e1000384000e1000384000e10003801410b200070b2000708001c003284000e164000e164000e10003800650b200070b20007000720025c00bf802930b200070b2000708001c0032800c30b2c8001c20007000ca0025c⟩,⟨state156,7,0x2c8001c65964000e000e42c8001c2c8001c001c800971804b4⟩,⟨state157,14,0x2cb2000708001c2000708001c005e859000384000e001942c8001c001c859000380039196000d0b2000708001c2000708001c600c30b2000708001c200070b2000708001c2c8001c20007000ca003bc2c8001c001c8cb2000700072164000e000e42c8001c200070b2000708001c00328c01ea00f7c⟩,⟨state158,8,0xb659000384000e100038d80274⟩,⟨state159,12,0x1659000384000e001942c001a16000d196000d0b2000708001c6006b0b200070b200070007232c001a164000e1000384000e3004b85900038c007e007bc2d964000e1000384000e32c8001c2000708001c00488c02a60062c⟩]
theorem groupOK19 : group19.all (checkCell []) = true := by decide +kernel

def group20 : List CheckCell := [⟨state160,10,0xb200070b000685800342c001a32c001a164000e164000e000e465800342c001a164000e3001f801650b65900038c007e001dc⟩,⟨state161,12,0x5900038590003800390b0006858003465800342c8001c2000708001c600970b2000708001c2c8001c20007000ca16000d196000d0b0006859000384000e300358021b0b65900038c007e001dc⟩,⟨state162,12,0xb2000708001c200070b00068580034659000384000e1000384000e32c001a16000d0b0006801590b65900038c007e001dc⟩,⟨state163,10,0x5964000e000e465900038cb2c8001c001c8006b0019e164000e100038cb2000708001c003285900038590003800391964000e164000e000e4004b801591964000e32c8001c001c8cb20007196580034001f800a3002d601024⟩,⟨state164,9,0xb200070b200070007232c8001c200071964000e000e400648cb200070b200070007232c8001c2c8001c001c8cb2c8001c001c8006b0025a007bc⟩,⟨state165,10,0x164000e164000e000e465800342c8001c6003f0b200070b2c8001c001c8006b0b200070007232cb20007000723003885964000e164000e000e4004b8c019e00adc⟩,⟨state166,10,0x5964000e1000384000e002442c8001c2000708001c2c8001c2000708001c0048801470b2c8001c001c85900038590003800390012e0049c65964000e000e42c8001c2c8001c001c800971804b4⟩,⟨state167,9,0x2c8001c2c8001c2000708001c00488cb00068590003859000384000e001942c8001c200070b2000708001c0032800ef180774⟩]
theorem groupOK20 : group20.all (checkCell []) = true := by decide +kernel

def group21 : List CheckCell := [⟨state168,11,0x2cb2000708001c2000700122164000e10003859000384000e10003800910023632cb2000708001c20007001221659000380039000d60054c2c8001c6003f0b200070b2000708001c20007001221659000380039000d632c8001c6590003800390013a0091c⟩,⟨state169,12,0xb200070b2000708001c2000708001c005e8590003859000384000e0019400618cb2c8001c001c8590003800390019216000d0b2000708001c200070b200070b2000708001c0032800c31964000e000e42c001a0083c⟩,⟨state170,8,0x2c8001c20007196000d0b0006859000384000e164000e10003800651964000e100038c00d600614⟩,⟨state171,10,0x2c8001c2c8001c20007000ca164000e164000e000e4004b8cb000685964000e000e42c001a002742c8001c200071964000e10003800650b0006859000384000e164000e000e46590003800390024e009cc⟩,⟨state172,10,0x59000384000e100038cb000685800342c8001c200070b2000700072164000e000e4659000384000e3003585900038c007e0086c⟩,⟨state173,10,0x2c8001c200070b2000708001c200070012232c001a16000d0b2000708001c2c8001c20007000ca164000e10003800651964000e100038c00d60083c⟩,⟨state174,12,0x2c8001c2000708001c2c8001c2000708001c0048859000384000e00194659000384000e164000e000e4006185800342c001a164000e10003859000384000e001946590003800390b2000700072006c4⟩,⟨state175,12,0x2c8001c2000708001c200070b2000708001c200070012232c001a164000e100038590003800390018616000d0b2c8001c20007000ca164000e000e42c001a0049c⟩]
theorem groupOK21 : group21.all (checkCell []) = true := by decide +kernel

def group22 : List CheckCell := [⟨state176,13,0x164000e1000384000e100038c8001c2c8001c2000708001c004885800342c8001c200070b0006800970b2c8001c2000708001c004884000e16000d0b200070b20007000720025c00ee8596000d0b00068596000d0007e00354⟩,⟨state177,8,0xb2c8001c001c8cb2c001a32c8001c65800340038800db0b20007196580034001f8596000d196cb0006800450015e005dc⟩,⟨state178,8,0x164000e100038cb000685800342c8001c2c001a32c001a16c00260036c⟩,⟨state179,10,0xb200070b200070007232c8001c20007000ca16000d0b2c001a16000d000e2164000e100038cb200070007216000d0b2c001a000fc00af85900038cb000685800342c8001c20007196000d0013a00594⟩,⟨state180,10,0xb2000708001c20007190003859000385800340035859000385800342c8001c001c800c90b200070b00068596000d0007e0033c⟩,⟨state181,9,0x2cb000685800342c8001c2000708001c65800342c001a003ec⟩,⟨state182,10,0x2c8001c2c8001c2000708001c004885800342c8001c200070b0006800970b2c8001c20007000ca1000385800342c8001c2c001a001ac00c28596000d0b00068596000d0007e00354⟩,⟨state183,8,0x59000384000e10003859000384000e10003800910b2000708001c200070b2000708001c00328011b0b200070b00068596000d0007e0033c⟩]
theorem groupOK22 : group22.all (checkCell []) = true := by decide +kernel

def group23 : List CheckCell := [⟨state184,11,0x5964000e1000384000e002442cb00068003f0b200070b0006859000384000e16000d0012e16580034001f8018b0b2c001a000fc2c8001c2c8001c200070b0006800970b2c001a000fc2c8001c2c001a164000e100038580034004b8596000d0007e0062c2cb00068003f006da3⟩,⟨state185,6,0x59659000380039000d6164000e1659000380039000d600324⟩,⟨state186,9,0xb2000708001c2000708001c2c8001c2000708001c2c8001c200070b20007000720030c2c8001c200070b20007000720030c0130859000384000e164000e16000d000d6003d4⟩,⟨state187,10,0x164000e164000e1000384000e10003859000384000e1000384000e002f42c8001c200070b20007000720030c0143859000384000e164000e16000d000d6003d4⟩,⟨state188,9,0x16cb000685b2c8001c6003f000ee32cb2000708001c6006b196cb2000708001c6006b00146005ac⟩,⟨state189,13,0x164000e1000385800342cb000685800342c001a0028c6596000d0b000685800342c8001c2000708001c2000708001c65800342c001a16000d0030a00934⟩,⟨state190,8,0x59000384000e16000d0b2c001a100038580034004e8cb2000708001c2c001a165800342c001a16000d001460057c⟩,⟨state191,6,0xb200071965800342cb00068003f1802a4⟩]
theorem groupOK23 : group23.all (checkCell []) = true := by decide +kernel

def group24 : List CheckCell := [⟨state192,7,0x165800346596000d0007e1658003465b2c8001c6003f000ee00384⟩,⟨state193,13,0x164000e1000384000e164000e000e465800342c8001c2000708001c200070b2000708001c2000708001c005e8cb200070b20007000720025c2c8001c2c8001c001c800970b2c8001c001c8006b0075a164000e32c8001c200070b2000708001c00328c01ea00564⟩,⟨state194,9,0xb2000708001c20007196000d0b2000708001c2c8001c001c800c30b2c001a000fc⟩,⟨state195,10,0xb2000708001c200070b0006859000384000e10003859000380039001de32cb00068003f0b2c001a164000e1000384000e164000e000e400778596000d0007e006dc⟩,⟨state196,9,0x2c8001c200070b0006859000385800342c001a0027465900038596000d0007e002742cb000685800342c8001c2c001a16000d0013a165800342cb00068003f00146007ec⟩,⟨state197,8,0x596000d0b2000708001c2c8001c001c800c30b2c001a000fc2cb0006859000384000e164000e000e400618596000d0007e0062c⟩,⟨state198,10,0xb2000708001c2000708001c2c8001c2000708001c200070017a32cb00068003f0b2c001a164000e1000384000e164000e000e400778596000d0007e006dc⟩,⟨state199,9,0x2cb0006859000384000e16000d0012e164000e164000e000e4004b859000385800342c8001c2c001a16000d0013a164000e16580034001f8009d003de3⟩]
theorem groupOK24 : group24.all (checkCell []) = true := by decide +kernel

def group25 : List CheckCell := [⟨state200,8,0x2c8001c200070b200070b00068006b1964000e10003859000385800340035800f50b200070b00068590003858003400358cb200070b00068596000d0b000680071002020089c⟩,⟨state201,8,0xb2c001a16580034001f8596000d0b2c001a000fc0051859000385900038003919659000380039000d616590003800390b2c8001c001c8006b001f600934⟩,⟨state202,8,0x59000384000e164000e10003859000384000e001940077859000385964000e000e40035800c90b200070b2000700072164000e10003859000384000e0019400778596000d0b2c8001c001c8006b0019e00a7c⟩,⟨state203,11,0x2c8001c2000708001c2000708001c2c8001c2000708001c2000708001c00748cb200070b2000708001c0032800c30b2000708001c2c8001c20007000ca164000e1000384000e10003859000384000e1000380091002e6165800342c8001c2c8001c001c80097001f600e9c⟩,⟨state204,9,0xb2000708001c200070b2000708001c0032859000384000e164000e100038006508001c2c8001c2c001a001ac00d585900038596000d0007e00274⟩,⟨state205,11,0x2c8001c2000708001c2000708001c2c8001c20007000ca164000e1000384000e1000384000e164000e1000380065002e632c8001c2c8001c20007000ca0030c⟩,⟨state206,7,0xb2c001a16580034001f8596000d0b2c001a000fc0051859659000380039000d616590003800390b2c8001c001c8006b001f6006f4⟩,⟨state207,11,0x590003859000384000e10003859000384000e1000384000e10003800e90b200070b2000708001c0032800c30050e164000e10003859000384000e10003800910b2000708001c0032859000384000e164000e10003859000384000e001940077859000385964000e000e40035800c9004ce010c4⟩]
theorem groupOK25 : group25.all (checkCell []) = true := by decide +kernel

def group26 : List CheckCell := [⟨state208,13,0x164000e1000384000e1000384000e10003859000384000e1000384000e10003859000384000e0019400b98cb200070b2000708001c0032800c30b2000708001c2000708001c2c8001c2000708001c200070b2000708001c0032801470b200070b20007000720025c017285900038596000d0007e00274⟩,⟨state209,11,0x59000384000e10003859000384000e164000e1000384000e00244200070028e32c8001c2c8001c2000708001c0048859000384000e10003859000384000e164000e000e40061801790051a16596000d0007e001c4⟩,⟨state210,9,0x590003859000384000e10003800910b2000708001c200070b2000708001c00328011b0b20007000723⟩,⟨state211,7,0x2c8001c200070b2c001a16580034001f800a31965800342cb00068003f0b2c001a16580034001f800a31805c4⟩,⟨state212,11,0x2c8001c200070b2000708001c2000708001c20007001d2100038cb2000708001c2000708001c200070b2000708001c200070b2000708001c2c8001c20007000ca003bc2c8001c2cb00068003f0013a0099c65900038590003800390012e010dc⟩,⟨state213,13,0x59000384000e1000384000e1000384000e164000e1000384000e10003859000384000e1000384000e16000d001de164000e164000e000e4004b8028d1964000e164000e000e4004b85900038596000d0007e00274⟩,⟨state214,13,0x164000e1000384000e164000e1000384000e10003859000384000e1000384000e10003800e90b2000708001c0032802550b200070b20007000720025c65900038596000d0007e00274⟩,⟨state215,12,0x2c8001c2c8001c2000708001c200070017a164000e000e42c8001c2c8001c200070b2000708001c2000708001c005e84000e005cc2cb2000708001c0032800970051a3⟩]
theorem groupOK26 : group26.all (checkCell []) = true := by decide +kernel

def group27 : List CheckCell := [⟨state216,11,0x164000e1000384000e100038c8001c2c8001c001c8596000d0007e3⟩,⟨state217,9,0x5900038cb000685800342c8001c2cb2000700072001ac65900038cb0006800710b20007196000d000e2007ec⟩,⟨state218,8,0xb2c8001c20007000ca164000e164000e10003800650018616580034001f85964000e000e42c8001c2cb2000708001c003280097001ea00614⟩,⟨state219,8,0xb200070b2000708001c2c8001c20007000ca003bc2c8001c2c8001c20007000ca164000e10003859000384000e001940077801d70b2c001a000fc⟩,⟨state220,11,0xb2000708001c200070b2000708001c2000700122164000e1000384000e10003800bd0b2000708001c200070b2000708001c2c8001c2000708001c00488011b0b2000708001c200070b2000700072003bc01728cb200070b20007000720025c⟩,⟨state221,8,0x59000384000e10003859000384000e16000d0012e164000e10003859000380039001863⟩,⟨state222,11,0xb2000708001c2000708001c2c8001c2000708001c2c8001c2000708001c0048801471964000e164000e000e4004b859000384000e164000e10003859000384000e00194007785900038590003800390012e008d42cb2c8001c001c8006b0b200070b2c8001c001c8006b001920062c⟩,⟨state223,11,0xb200070b2000708001c2000708001c005e84000e164000e10003859000384000e100038009108001c00a38cb2c8001c001c85900038590003800390012e0049c⟩]
theorem groupOK27 : group27.all (checkCell []) = true := by decide +kernel

def group28 : List CheckCell := [⟨state224,13,0x2c8001c2000708001c2c8001c2000708001c0048859000384000e164000e10003859000384000e100038009108001c20007002e6164000e10003859000384000e164000e1000384000e00244200070028e0074401f98cb200070b20007000720025c⟩,⟨state225,7,0x2c8001c2c8001c001c85964000e10003800650012e3⟩,⟨state226,9,0xb2c001a164000e164000e10003800650b200070b2000708001c0032800c319659000380039000d600904⟩,⟨state227,8,0x590003859000384000e001942c8001c200070b2000708001c0032800ef0b2000708001c2c8001c20007000ca164000e10003859000384000e001940077802030b200070b20007000720025c⟩,⟨state228,11,0x164000e1000384000e1000384000e164000e1000384000e164000e1000384000e002442c8001c200070b2000708001c0032800ef004b632c8001c200070b2000708001c0032800ef0b2000708001c2c8001c20007000ca003bc⟩,⟨state229,9,0x2c8001c2000708001c2000708001c659000384000e1000384000e002f4⟩,⟨state230,12,0x164000e10003859000384000e001942c8001c2c001a001ac659000384000e1000384000e164000e1000384000e10003800bd1964000e000e42c8001c200070b2000708001c2c8001c001c800c30029a164000e164000e10003800650b2c8001c001c8006b002a6013b4⟩,⟨state231,13,0x2c8001c200070b2000708001c2c8001c2000708001c200070b2000708001c2000708001c005e84000e0072c2c8001c2000708001c200070b200070b200070007210003800c30034a0107c2c8001c200070b2c8001c2c8001c001c800970b200070b2c001a000fc004e8018b0042a3⟩]
theorem groupOK28 : group28.all (checkCell []) = true := by decide +kernel

def group29 : List CheckCell := [⟨state232,11,0xb2c8001c2000708001c004884000e1659000384000e00194004b8cb2c8001c20007000ca164000e164000e000e4004b8cb2000708001c65964000e000e40035800fb004f23⟩,⟨state233,11,0xb200071964000e3001f8cb2000708001c2c8001c2000708001c00488cb200070b2000708001c00328c019232cb2000708001c200070012232c8001c2c8001c2c8001c20007000ca0030c601270042a0113c⟩]
theorem groupOK29 : group29.all (checkCell []) = true := by decide +kernel

def work : List CheckCell := group0 ++ (group1 ++ (group2 ++ (group3 ++ (group4 ++ (group5 ++ (group6 ++ (group7 ++ (group8 ++ (group9 ++ (group10 ++ (group11 ++ (group12 ++ (group13 ++ (group14 ++ (group15 ++ (group16 ++ (group17 ++ (group18 ++ (group19 ++ (group20 ++ (group21 ++ (group22 ++ (group23 ++ (group24 ++ (group25 ++ (group26 ++ (group27 ++ (group28 ++ (group29 ++ ([]))))))))))))))))))))))))))))))
theorem workOK : work.all (checkCell []) = true := appendChecks _ groupOK0 (appendChecks _ groupOK1 (appendChecks _ groupOK2 (appendChecks _ groupOK3 (appendChecks _ groupOK4 (appendChecks _ groupOK5 (appendChecks _ groupOK6 (appendChecks _ groupOK7 (appendChecks _ groupOK8 (appendChecks _ groupOK9 (appendChecks _ groupOK10 (appendChecks _ groupOK11 (appendChecks _ groupOK12 (appendChecks _ groupOK13 (appendChecks _ groupOK14 (appendChecks _ groupOK15 (appendChecks _ groupOK16 (appendChecks _ groupOK17 (appendChecks _ groupOK18 (appendChecks _ groupOK19 (appendChecks _ groupOK20 (appendChecks _ groupOK21 (appendChecks _ groupOK22 (appendChecks _ groupOK23 (appendChecks _ groupOK24 (appendChecks _ groupOK25 (appendChecks _ groupOK26 (appendChecks _ groupOK27 (appendChecks _ groupOK28 (appendChecks _ groupOK29 (rfl))))))))))))))))))))))))))))))






set_option maxRecDepth 8192 in
private theorem rowAgreement : holes work = compactRows := by rfl

end OMA.P_Erdos1052_ternary_frontier

open OMA.P_Erdos1052_ternary_frontier in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R1.H1 := by
  apply final_step work workOK
  · rw [rowAgreement]; exact rootOK0
  · rw [rowAgreement]; exact rootOK1
  · rw [rowAgreement]; exact rootOK2
