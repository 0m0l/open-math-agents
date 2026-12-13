-- Credit: @longvvy
import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R1_H2_R1
import Mathlib

open scoped BigOperators

private noncomputable def primeBand (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime

private noncomputable def sophieBand (q j : ℕ) : Finset ℕ := by
  classical
  exact (primeBand j).filter (fun r => (2 * q * r + 1).Prime)

private lemma prime_dvd_prod {a : ℕ} (ha : a.Prime) {s : Finset ℕ} (h : a ∣ ∏ p ∈ s, p) :
    ∃ p ∈ s, a ∣ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact absurd h ha.not_dvd_one
  | @insert b t hbt ih =>
    rw [Finset.prod_insert hbt] at h
    rcases ha.dvd_mul.mp h with hab | hat
    · exact ⟨b, Finset.mem_insert_self b t, hab⟩
    · obtain ⟨p, hp, hap⟩ := ih hat
      exact ⟨p, Finset.mem_insert_of_mem hp, hap⟩

private noncomputable def largeProdSet (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (4 ^ j) (4 ^ (j + 1))).filter fun p =>
    p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧
      2 ^ j ≤ q ∧ 2 ^ j ≤ r ∧ q * r ∣ p - 1

private lemma primeFactors_prod_primes (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    (∏ p ∈ A, p).primeFactors = A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := hA a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hA p (Finset.mem_insert_of_mem hp)
    have hpos : ∏ p ∈ s, p ≠ 0 := (Finset.prod_pos fun p hp => (hs p hp).pos).ne'
    rw [Finset.prod_insert has, Nat.primeFactors_mul ha.ne_zero hpos, ha.primeFactors,
      ih hs, Finset.singleton_union]

private lemma squarefree_prod_primes (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    Squarefree (∏ p ∈ A, p) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := hA a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hA p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [ha.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨p, hp, hap⟩ := prime_dvd_prod ha hdvd
      have hpeq := (Nat.prime_dvd_prime_iff_eq ha (hs p hp)).mp hap
      subst hpeq
      exact has hp
    rw [Finset.prod_insert has]
    exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, ih hs⟩

private lemma card_primesWithLargeProduct_le {j : ℕ} (hj : 2 ≤ j) :
    (largeProdSet j).card ≤ ∑ q ∈ primeBand j, (sophieBand q j).card := by
  classical
  let T := (primeBand j).biUnion (fun q => (sophieBand q j).image (fun r => 2 * q * r + 1))
  have hsub : largeProdSet j ⊆ T := by
    intro p hp
    simp only [largeProdSet, Finset.mem_filter, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨hp_lo, hp_hi⟩, hp_pr, q, r, hq_pr, hr_pr, hq_lo, hr_lo, hdvd⟩
    have h4j : 16 ≤ 4 ^ j := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hj
    have h2j : 4 ≤ 2 ^ j := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    have hp_odd : p % 2 = 1 := by
      rcases hp_pr.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have hq_odd : q % 2 = 1 := by
      rcases hq_pr.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have hr_odd : r % 2 = 1 := by
      rcases hr_pr.eq_two_or_odd with rfl | h
      · omega
      · exact h
    rcases hdvd with ⟨k, hk⟩
    have hqr_lo : 4 ^ j ≤ q * r := by
      calc 4 ^ j = (2 * 2) ^ j := by norm_num
        _ = 2 ^ j * 2 ^ j := mul_pow 2 2 j
        _ ≤ q * r := Nat.mul_le_mul hq_lo hr_lo
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hk_lt : k < 4 := by
      have h1 : k * 4 ^ j ≤ q * r * k := by
        rw [mul_comm k (4 ^ j)]
        exact Nat.mul_le_mul_right k hqr_lo
      have h2 : q * r * k < 4 * 4 ^ j := by
        rw [← hk, show 4 * 4 ^ j = 4 ^ (j + 1) by rw [pow_succ]; ring]
        omega
      nlinarith [pow_pos (by decide : 0 < 4) j]
    have hk_even : k % 2 = 0 := by
      have hmod := congrArg (· % 2) hk
      rw [Nat.mul_mod, Nat.mul_mod q r, hq_odd, hr_odd] at hmod
      omega
    have hk2 : k = 2 := by omega
    rw [hk2] at hk
    have hp_sub : p - 1 = 2 * q * r := by linarith
    have hp_eq : p = 2 * q * r + 1 := by omega
    have hq_hi : q < 2 ^ (j + 1) := by
      by_contra hge
      push_neg at hge
      have : 4 ^ (j + 1) ≤ 2 * q * r := by
        calc 4 ^ (j + 1) = 2 * 2 ^ (j + 1) * 2 ^ j := by
              rw [pow_succ, pow_succ]
              have h4 : (2 : ℕ) ^ j * 2 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
              nlinarith
          _ ≤ 2 * q * r := by
              have := Nat.mul_le_mul hge hr_lo
              nlinarith
      omega
    have hr_hi : r < 2 ^ (j + 1) := by
      by_contra hge
      push_neg at hge
      have : 4 ^ (j + 1) ≤ 2 * q * r := by
        calc 4 ^ (j + 1) = 2 * 2 ^ j * 2 ^ (j + 1) := by
              rw [pow_succ, pow_succ]
              have h4 : (2 : ℕ) ^ j * 2 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
              nlinarith
          _ ≤ 2 * q * r := by
              have := Nat.mul_le_mul hq_lo hge
              nlinarith
      omega
    refine Finset.mem_biUnion.mpr ⟨q, ?_, Finset.mem_image.mpr ⟨r, ?_, hp_eq.symm⟩⟩
    · simp only [primeBand, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hq_lo, hq_hi⟩, hq_pr⟩
    · simp only [sophieBand, primeBand, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨⟨hr_lo, hr_hi⟩, hr_pr⟩, hp_eq ▸ hp_pr⟩
  calc (largeProdSet j).card
      ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ primeBand j, ((sophieBand q j).image (fun r => 2 * q * r + 1)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ q ∈ primeBand j, (sophieBand q j).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le

private lemma card_primeBand_le {j : ℕ} (hj : 2 ≤ j) :
    ((primeBand j).card : ℝ) ≤ 4 * (2 : ℝ) ^ j / (j : ℝ) := by
  classical
  have hjpos : (0 : ℝ) < j := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : primeBand j ⊆ Nat.primesLE (2 ^ (j + 1)) := by
    intro q hq
    simp only [primeBand, Finset.mem_filter, Finset.mem_Ico] at hq
    exact Nat.mem_primesLE.mpr ⟨hq.1.2.le, hq.2⟩
  have hsum_lo : ((primeBand j).card : ℝ) * ((j : ℝ) * Real.log 2) ≤
      ∑ q ∈ primeBand j, Real.log (q : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q hq => ?_
    simp only [primeBand, Finset.mem_filter, Finset.mem_Ico] at hq
    have hq_ge : ((2 ^ j : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1.1
    calc (j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ j) := by rw [Real.log_pow]
      _ = Real.log ((2 ^ j : ℕ) : ℝ) := by norm_cast
      _ ≤ Real.log (q : ℝ) := Real.log_le_log (by positivity) hq_ge
  have hsum_hi : ∑ q ∈ primeBand j, Real.log (q : ℝ) ≤ 4 * Real.log 2 * (2 : ℝ) ^ j := by
    calc ∑ q ∈ primeBand j, Real.log (q : ℝ)
        ≤ ∑ q ∈ Nat.primesLE (2 ^ (j + 1)), Real.log (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
      _ = Chebyshev.theta (2 ^ (j + 1) : ℕ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = 4 * Real.log 2 * (2 : ℝ) ^ j := by
          have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
          push_cast
          rw [h4, pow_succ]
          ring
  have hmul : ((primeBand j).card : ℝ) * (j : ℝ) * Real.log 2 ≤ 4 * (2 : ℝ) ^ j * Real.log 2 := by
    linarith [hsum_lo.trans hsum_hi]
  have hmul2 : ((primeBand j).card : ℝ) * (j : ℝ) ≤ 4 * (2 : ℝ) ^ j :=
    le_of_mul_le_mul_right hmul hlog2
  exact (le_div_iff₀ hjpos).mpr hmul2

private noncomputable def polyRootsMod (q m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun x => m ∣ x * (2 * q * x + 1))

private lemma card_polyRootsMod_prime {q p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : ¬ p ∣ q) :
    (polyRootsMod q p).card = 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have := hp.two_le
    omega
  have hq_ne : (q : ZMod p) ≠ 0 := by
    intro h
    exact hpq ((ZMod.natCast_eq_zero_iff q p).mp h)
  have h2q_ne : (2 * (q : ZMod p)) ≠ 0 := mul_ne_zero h2_ne hq_ne
  let a : ZMod p := -(2 * (q : ZMod p))⁻¹
  have ha_ne : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2q_ne)
  have ha_val_ne : a.val ≠ 0 := by
    intro h
    apply ha_ne
    rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero]
  have hset : polyRootsMod q p = {0, a.val} := by
    ext x
    simp only [polyRootsMod, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx_lt, hdvd⟩
      have h0 : ((x : ZMod p)) * (2 * (q : ZMod p) * (x : ZMod p) + 1) = 0 := by
        have := (ZMod.natCast_eq_zero_iff (x * (2 * q * x + 1)) p).mpr hdvd
        simpa [Nat.cast_mul, Nat.cast_add] using this
      rcases mul_eq_zero.mp h0 with hx0 | hlin
      · left
        have hd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp hx0
        exact Nat.eq_zero_of_dvd_of_lt hd hx_lt
      · right
        have hx_eq : (x : ZMod p) = a := by
          dsimp only [a]
          apply eq_neg_of_add_eq_zero_left
          calc (x : ZMod p) + (2 * (q : ZMod p))⁻¹
              = (2 * (q : ZMod p))⁻¹ * (2 * (q : ZMod p) * (x : ZMod p) + 1) := by
                  field_simp [h2q_ne]
            _ = 0 := by rw [hlin, mul_zero]
        have := congrArg ZMod.val hx_eq
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt] using this
    · rintro (rfl | rfl)
      · exact ⟨hp.pos, by simp⟩
      · refine ⟨ZMod.val_lt a, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val]
        have hlin : 2 * (q : ZMod p) * a + 1 = 0 := by
          dsimp only [a]
          field_simp [h2q_ne]
          ring
        rw [hlin, mul_zero]
  rw [hset, Finset.card_pair ha_val_ne.symm]

private lemma card_polyRootsMod_mul {q a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (polyRootsMod q (a * b)).card = (polyRootsMod q a).card * (polyRootsMod q b).card := by
  classical
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  let P (m : ℕ) (x : ZMod m) : Prop := x * (((2 : ℕ) : ZMod m) * (q : ZMod m) * x + 1) = 0
  have hcard : ∀ m : ℕ, [NeZero m] →
      (polyRootsMod q m).card = Fintype.card {x : ZMod m // P m x} := by
    intro m _
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨
      fun ⟨x, hx⟩ => ⟨(x : ZMod m), by
        simp only [polyRootsMod, Finset.mem_filter, Finset.mem_range] at hx
        have h0 := (ZMod.natCast_eq_zero_iff _ m).mpr hx.2
        simpa [P, Nat.cast_mul, Nat.cast_add] using h0⟩,
      fun ⟨x, hx⟩ => ⟨x.val, by
        simp only [polyRootsMod, Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt x, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        simpa [P, ZMod.natCast_zmod_val] using hx⟩,
      fun ⟨x, hx⟩ => by
        simp only [polyRootsMod, Finset.mem_filter, Finset.mem_range] at hx
        ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt hx.1],
      fun ⟨x, hx⟩ => by ext; simp [ZMod.natCast_zmod_val]⟩
  rw [hcard (a * b), hcard a, hcard b, ← Fintype.card_prod]
  let e := ZMod.chineseRemainder hcop
  have he2 : e (2 : ZMod (a * b)) = ((2 : ZMod a), (2 : ZMod b)) := by
    rw [show (2 : ZMod (a * b)) = 1 + 1 by norm_num, map_add, map_one]
    ext <;> dsimp <;> norm_num
  have he2_1 : (e 2).1 = (2 : ZMod a) := congrArg Prod.fst he2
  have he2_2 : (e 2).2 = (2 : ZMod b) := congrArg Prod.snd he2
  refine Fintype.card_congr ⟨
    fun ⟨x, hx⟩ => (⟨(e x).1, by
      have h1 := congrArg (fun z : ZMod a × ZMod b => z.1) (congrArg e hx)
      simpa [P, map_mul, map_add, map_natCast, map_one, map_zero, he2_1] using h1⟩,
      ⟨(e x).2, by
      have h2 := congrArg (fun z : ZMod a × ZMod b => z.2) (congrArg e hx)
      simpa [P, map_mul, map_add, map_natCast, map_one, map_zero, he2_2] using h2⟩),
    fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ => ⟨e.symm (y, z), by
      apply e.injective
      ext
      · simpa [P, map_mul, map_add, map_natCast, map_one, map_zero, he2_1] using hy
      · simpa [P, map_mul, map_add, map_natCast, map_one, map_zero, he2_2] using hz⟩,
    fun ⟨x, hx⟩ => by ext; simp [e.symm_apply_apply],
    fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ => by ext <;> simp [e.apply_symm_apply]⟩

private lemma card_polyRootsMod_eq_of_squarefree {q m : ℕ} (hm : Squarefree m)
    (hodd : ¬ 2 ∣ m) (hcop : Nat.Coprime m q) :
    (polyRootsMod q m).card = 2 ^ m.primeFactors.card := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
    by_cases hm1 : m = 1
    · subst hm1
      simp [polyRootsMod]
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      rcases hpm with ⟨k, rfl⟩
      have hk_pos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        simp at hm_pos
      have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
      have hnpk : ¬ p ∣ k := by
        intro hpk
        have hp2dvd : p * p ∣ p * k := Nat.mul_dvd_mul_left p hpk
        exact hp.ne_one (Nat.isUnit_iff.mp (hm p hp2dvd))
      have hcop_pk : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hnpk
      have hk_sf : Squarefree k := hm.squarefree_of_dvd (dvd_mul_left k p)
      have hk_odd : ¬ 2 ∣ k := fun h => hodd (h.trans (dvd_mul_left k p))
      have hp_odd : p ≠ 2 := by
        intro hp2
        apply hodd
        rw [hp2]
        exact dvd_mul_right 2 k
      have hp_q : ¬ p ∣ q := fun h =>
        hp.not_dvd_one ((Nat.dvd_gcd (dvd_mul_right p k) h).trans (by rw [hcop]))
      have hk_cop : Nat.Coprime k q := hcop.coprime_dvd_left (dvd_mul_left k p)
      rw [card_polyRootsMod_mul hp.pos hk_pos hcop_pk, card_polyRootsMod_prime hp hp_odd hp_q,
        ih k hk_lt hk_sf hk_odd hk_cop]
      rw [Nat.primeFactors_mul hp.ne_zero hk_pos.ne', hp.primeFactors]
      have hnp_mem : p ∉ k.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact fun h => hnpk h.2.1
      rw [Finset.singleton_union, Finset.card_insert_of_notMem hnp_mem, pow_succ']

private lemma mod_dvd_poly {q m r : ℕ} :
    m ∣ r * (2 * q * r + 1) ↔ m ∣ (r % m) * (2 * q * (r % m) + 1) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  have h1 : (r * (2 * q * r + 1)) % m = ((r % m) * (2 * q * (r % m) + 1)) % m := by
    conv_lhs => rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod (2 * q) r]
    conv_rhs => rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod (2 * q) (r % m)]
    simp
  rw [h1]

private lemma count_interval_poly_bound {q m N : ℕ} (hm : 0 < m) :
    let cnt := ((Finset.Icc 1 N).filter (fun r => m ∣ r * (2 * q * r + 1))).card
    |((cnt : ℝ) - (N : ℝ) * ((polyRootsMod q m).card : ℝ) / (m : ℝ))| ≤
      ((polyRootsMod q m).card : ℝ) := by
  classical
  intro cnt
  set R := (polyRootsMod q m).card
  set K := N / m
  have hdiv : N = K * m + N % m := by rw [mul_comm, Nat.div_add_mod]
  have hmod_lt : N % m < m := Nat.mod_lt N hm
  have hK_le : K * m ≤ N := by omega
  have hsplit : Finset.Icc 1 N =
      Finset.Ico 1 (K * m + 1) ∪ Finset.Ico (K * m + 1) (N + 1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico 1 (K * m + 1)) (Finset.Ico (K * m + 1) (N + 1)) :=
    Finset.Ico_disjoint_Ico_consecutive 1 (K * m + 1) (N + 1)
  have hmain_blocks :
      ((Finset.Ico 1 (K * m + 1)).filter (fun r => m ∣ r * (2 * q * r + 1))).card = K * R := by
    have hbi : Finset.Ico 1 (K * m + 1) =
        (Finset.range K).biUnion (fun t => Finset.Ico (t * m + 1) ((t + 1) * m + 1)) := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro ⟨hr1, hrhi⟩
        refine ⟨(r - 1) / m, ?_, ?_⟩
        · have h1 : r - 1 < K * m := by omega
          exact (Nat.div_lt_iff_lt_mul hm).mpr h1
        · have hdm := Nat.div_add_mod (r - 1) m
          have hm1 : (r - 1) % m < m := Nat.mod_lt _ hm
          have hdm' : (r - 1) / m * m + (r - 1) % m = r - 1 := by linarith
          constructor
          · omega
          · have : (r - 1) / m * m + m = ((r - 1) / m + 1) * m := by ring
            omega
      · rintro ⟨t, ht, hlo, hhi⟩
        have h1 : (t + 1) * m ≤ K * m := Nat.mul_le_mul_right m ht
        omega
    rw [hbi, Finset.filter_biUnion, Finset.card_biUnion]
    · have hblk : ∀ t ∈ Finset.range K,
          ((Finset.Ico (t * m + 1) ((t + 1) * m + 1)).filter
            (fun r => m ∣ r * (2 * q * r + 1))).card = R := by
        intro t _
        rw [← Finset.card_image_of_injOn (f := fun r => r % m)]
        · congr 1
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, polyRootsMod, Finset.mem_range]
          constructor
          · rintro ⟨r, ⟨⟨hr1, hr2⟩, hdvd⟩, rfl⟩
            exact ⟨Nat.mod_lt r hm, mod_dvd_poly.mp hdvd⟩
          · rintro ⟨hx, hdvd⟩
            by_cases hx0 : x = 0
            · refine ⟨(t + 1) * m, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
              · have : 0 < m := hm; nlinarith
              · omega
              · rw [mod_dvd_poly, Nat.mul_mod_left]; simpa [hx0] using hdvd
              · simp [hx0]
            · refine ⟨t * m + x, ⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
              · rw [add_mul, one_mul]; omega
              · rw [mod_dvd_poly, mul_comm t m, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]; exact hdvd
              · rw [mul_comm t m, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
        · intro r1 hr1 r2 hr2 hmod
          dsimp only at hmod
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr1 hr2
          have ha1 := hr1.1.1
          have hb1 := hr1.1.2
          have ha2 := hr2.1.1
          have hb2 := hr2.1.2
          have hq1 : r1 / m = if r1 = (t + 1) * m then t + 1 else t := by
            split_ifs with heq
            · subst heq; exact Nat.mul_div_left (t + 1) hm
            · apply Nat.div_eq_of_lt_le <;> omega
          have hq2 : r2 / m = if r2 = (t + 1) * m then t + 1 else t := by
            split_ifs with heq
            · subst heq; exact Nat.mul_div_left (t + 1) hm
            · apply Nat.div_eq_of_lt_le <;> omega
          have hd1 := Nat.div_add_mod r1 m
          have hd2 := Nat.div_add_mod r2 m
          by_cases e1 : r1 = (t + 1) * m
          · by_cases e2 : r2 = (t + 1) * m
            · rw [e1, e2]
            · have hm0 : r2 % m = 0 := by rw [← hmod, e1, Nat.mul_mod_left]
              rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨s, hs⟩
              have hlt2 : r2 < (t + 1) * m := by omega
              have : t < s ∧ s < t + 1 := by constructor <;> nlinarith
              omega
          · by_cases e2 : r2 = (t + 1) * m
            · have hm0 : r1 % m = 0 := by rw [hmod, e2, Nat.mul_mod_left]
              rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨s, hs⟩
              have hlt1 : r1 < (t + 1) * m := by omega
              have : t < s ∧ s < t + 1 := by constructor <;> nlinarith
              omega
            · rw [if_neg e1] at hq1
              rw [if_neg e2] at hq2
              rw [hq1] at hd1; rw [hq2] at hd2; linarith
      rw [Finset.sum_congr rfl hblk, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hr1 hr2
      have : i < j ∨ j < i := Nat.lt_or_gt_of_ne hij
      rcases this with h | h
      · have : (i + 1) * m ≤ j * m := Nat.mul_le_mul_right m h
        omega
      · have : (j + 1) * m ≤ i * m := Nat.mul_le_mul_right m h
        omega
  have htail_le :
      ((Finset.Ico (K * m + 1) (N + 1)).filter (fun r => m ∣ r * (2 * q * r + 1))).card ≤ R := by
    apply Finset.card_le_card_of_injOn (fun r => r % m)
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr
      simp only [Finset.mem_coe, polyRootsMod, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt r hm, mod_dvd_poly.mp hr.2⟩
    · intro r1 hr1 r2 hr2 hmod
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr1 hr2
      have h1a := hr1.1.1
      have h1b := hr1.1.2
      have h2a := hr2.1.1
      have h2b := hr2.1.2
      have hr1_mod : r1 % m = r1 - K * m := by
        have hlt : r1 - K * m < m := by omega
        have heq : r1 = (r1 - K * m) + K * m := by omega
        conv_lhs => rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hr2_mod : r2 % m = r2 - K * m := by
        have hlt : r2 - K * m < m := by omega
        have heq : r2 = (r2 - K * m) + K * m := by omega
        conv_lhs => rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hmeq : r1 % m = r2 % m := hmod
      omega
  have hcnt_eq : cnt =
      ((Finset.Ico 1 (K * m + 1)).filter (fun r => m ∣ r * (2 * q * r + 1))).card +
      ((Finset.Ico (K * m + 1) (N + 1)).filter (fun r => m ∣ r * (2 * q * r + 1))).card := by
    dsimp only [cnt]
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
    exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hmain_blocks] at hcnt_eq
  have hlo_nat : K * R ≤ cnt := by omega
  have hhi_nat : cnt ≤ K * R + R := by omega
  have hlo : ((K : ℝ) * (R : ℝ)) ≤ (cnt : ℝ) := by exact_mod_cast hlo_nat
  have hhi : (cnt : ℝ) ≤ (K : ℝ) * (R : ℝ) + (R : ℝ) := by exact_mod_cast hhi_nat
  have hm_pos_r : (0 : ℝ) < m := by positivity
  have hK_lo : (N : ℝ) / m - 1 < (K : ℝ) := by
    have h1 : (N : ℝ) = (K : ℝ) * m + (N % m : ℕ) := by exact_mod_cast hdiv
    have h2 : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast hmod_lt
    nlinarith [div_mul_cancel₀ (N : ℝ) hm_pos_r.ne']
  have hK_hi : (K : ℝ) ≤ (N : ℝ) / m := by
    have h1 : (K : ℝ) * m ≤ (N : ℝ) := by exact_mod_cast hK_le
    exact (le_div_iff₀ hm_pos_r).mpr h1
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  rw [abs_le]
  constructor
  · have : (N : ℝ) * (R : ℝ) / m - (R : ℝ) ≤ (K : ℝ) * (R : ℝ) := by
      have : ((N : ℝ) / m - 1) * (R : ℝ) ≤ (K : ℝ) * (R : ℝ) :=
        mul_le_mul_of_nonneg_right hK_lo.le hR_nn
      linarith [show ((N : ℝ) / m - 1) * (R : ℝ) = (N : ℝ) * (R : ℝ) / m - (R : ℝ) by ring]
    linarith
  · have : (K : ℝ) * (R : ℝ) ≤ (N : ℝ) * (R : ℝ) / m := by
      have := mul_le_mul_of_nonneg_right hK_hi hR_nn
      linarith [show (N : ℝ) / m * (R : ℝ) = (N : ℝ) * (R : ℝ) / m by ring]
    linarith

private lemma harmonic_two_pow_ge (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hsub : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hle : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [hsub, Finset.sum_union hdisj]
    have hblock : (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
      have hle_sum :
          ((Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))).card : ℝ) * ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) ≤
            ∑ k ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Ioc] at hk
        have hkpos : (0 : ℝ) < k := by
          have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk.1
          exact_mod_cast hk0
        exact one_div_le_one_div_of_le hkpos (by exact_mod_cast hk.2)
      have hcard : (Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Ioc, pow_succ]
        omega
      rw [hcard] at hle_sum
      have hhalf : ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) = 1 / 2 := by
        push_cast
        rw [pow_succ]
        have hp : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hp]
      linarith
    push_cast
    linarith

private lemma sum_divisors_div_ge_harmonic_sq (M : ℕ) :
    (∑ a ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / (a : ℝ)) ^ 2 ≤
      ∑ n ∈ Finset.Icc (1 : ℕ) (M * M), ((n.divisors.card : ℝ) / (n : ℝ)) := by
  classical
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hpart : ∀ n ∈ Finset.Icc (1 : ℕ) (M * M),
      ∑ x ∈ (Finset.Icc (1 : ℕ) M ×ˢ Finset.Icc (1 : ℕ) M).filter (fun x => x.1 * x.2 = n),
        ((1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2 : ℝ))) ≤
      (n.divisors.card : ℝ) / (n : ℝ) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn_pos : 0 < n := hn.1
    have hterm : ∀ x ∈ (Finset.Icc (1 : ℕ) M ×ˢ Finset.Icc (1 : ℕ) M).filter (fun x => x.1 * x.2 = n),
        (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2 : ℝ)) = 1 / (n : ℝ) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hxeq : (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := by exact_mod_cast hx.2
      rw [one_div_mul_one_div, hxeq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_le :
        ((Finset.Icc (1 : ℕ) M ×ˢ Finset.Icc (1 : ℕ) M).filter (fun x => x.1 * x.2 = n)).card ≤
          n.divisors.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter] at hx
        exact Nat.mem_divisors.mpr ⟨⟨x.2, hx.2.symm⟩, hn_pos.ne'⟩
      · intro x1 hx1 x2 hx2 hfst
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx1 hx2
        have hx1pos : 0 < x1.1 := hx1.1.1.1
        have hmul : x1.1 * x1.2 = x1.1 * x2.2 := by rw [hx1.2, ← hx2.2, hfst]
        have hsnd : x1.2 = x2.2 := Nat.eq_of_mul_eq_mul_left hx1pos hmul
        exact Prod.ext hfst hsnd
    rw [show (n.divisors.card : ℝ) / (n : ℝ) = (n.divisors.card : ℝ) * (1 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  calc ∑ x ∈ Finset.Icc (1 : ℕ) M ×ˢ Finset.Icc (1 : ℕ) M,
        (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2 : ℝ))
      = ∑ n ∈ Finset.Icc (1 : ℕ) (M * M),
          ∑ x ∈ (Finset.Icc (1 : ℕ) M ×ˢ Finset.Icc (1 : ℕ) M).filter (fun x => x.1 * x.2 = n),
            (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2 : ℝ)) := by
        have hmaps : ∀ x ∈ Finset.Icc (1 : ℕ) M ×ˢ Finset.Icc (1 : ℕ) M,
            x.1 * x.2 ∈ Finset.Icc (1 : ℕ) (M * M) := by
          intro x hx
          simp only [Finset.mem_product, Finset.mem_Icc] at hx ⊢
          exact ⟨Nat.mul_pos hx.1.1 hx.2.1, Nat.mul_le_mul hx.1.2 hx.2.2⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (M * M), (n.divisors.card : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum hpart

private lemma sum_pow_two_le (M : ℕ) :
    ∑ a ∈ Finset.range (M + 1), ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ a ≤ 4 := by
  have hid : ∀ m : ℕ,
      (∑ a ∈ Finset.range (m + 1), ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ a) +
        ((m + 3 : ℕ) : ℝ) / (2 : ℝ) ^ m = 4 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hdiff : ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) + ((m + 4 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) =
          ((m + 3 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
        push_cast
        rw [pow_succ]
        have hp : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hp]
        ring
      linarith
  have h0 := hid M
  have hnn : (0 : ℝ) ≤ ((M + 3 : ℕ) : ℝ) / (2 : ℝ) ^ M := by positivity
  linarith

private lemma sum_pow_prime_le {p : ℕ} (hp : 3 ≤ p) (M : ℕ) :
    ∑ e ∈ Finset.Icc (1 : ℕ) M, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e ≤ 2 / ((p : ℝ) - 2) := by
  have hp_r : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hid : ∀ m : ℕ,
      (1 - 1 / (p : ℝ)) ^ 2 *
        (∑ e ∈ Finset.Icc (1 : ℕ) m, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) =
      2 / (p : ℝ) - 1 / (p : ℝ) ^ 2 -
        ((m + 2 : ℕ) : ℝ) / (p : ℝ) ^ (m + 1) +
        ((m + 1 : ℕ) : ℝ) / (p : ℝ) ^ (m + 2) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
      push_cast
      rw [show (m : ℝ) + 1 + 2 = (m : ℝ) + 3 by ring]
      have hpm1 : (p : ℝ) ^ (m + 1) ≠ 0 := by positivity
      rw [pow_succ (p : ℝ) (m + 2), pow_succ (p : ℝ) (m + 1)]
      field_simp [hp_pos.ne', hpm1]
      ring
  have hM := hid M
  have htail : ((M + 1 : ℕ) : ℝ) / (p : ℝ) ^ (M + 2) ≤
      ((M + 2 : ℕ) : ℝ) / (p : ℝ) ^ (M + 1) := by
    rw [pow_succ (p : ℝ) (M + 1)]
    have hpm : (0 : ℝ) < (p : ℝ) ^ (M + 1) := by positivity
    rw [div_le_div_iff₀ (by positivity) hpm]
    push_cast
    have hle1 : ((M : ℝ) + 1) ≤ ((M : ℝ) + 2) * (p : ℝ) := by nlinarith
    exact mul_le_mul_of_nonneg_right hle1 hpm.le |>.trans_eq (by ring)
  have h1 : (1 - 1 / (p : ℝ)) ^ 2 *
      (∑ e ∈ Finset.Icc (1 : ℕ) M, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) ≤
      2 / (p : ℝ) - 1 / (p : ℝ) ^ 2 := by
    linarith
  have hsq_eq : (1 - 1 / (p : ℝ)) ^ 2 = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by
    field_simp [hp_pos.ne']
  have hrhs_eq : 2 / (p : ℝ) - 1 / (p : ℝ) ^ 2 = (2 * (p : ℝ) - 1) / (p : ℝ) ^ 2 := by
    field_simp [hp_pos.ne']
  rw [hsq_eq, hrhs_eq] at h1
  have h2 : (∑ e ∈ Finset.Icc (1 : ℕ) M, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) * ((p : ℝ) - 1) ^ 2 ≤
      2 * (p : ℝ) - 1 := by
    have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    nlinarith [div_mul_cancel₀ (((p : ℝ) - 1) ^ 2 * (∑ e ∈ Finset.Icc (1 : ℕ) M, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e)) hp2_pos.ne',
      div_mul_cancel₀ (2 * (p : ℝ) - 1) hp2_pos.ne',
      show ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 * (∑ e ∈ Finset.Icc (1 : ℕ) M, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) =
        (((p : ℝ) - 1) ^ 2 * (∑ e ∈ Finset.Icc (1 : ℕ) M, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e)) / (p : ℝ) ^ 2 by ring]
  have h3 : (∑ e ∈ Finset.Icc (1 : ℕ) M, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) ≤
      (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := (le_div_iff₀ (sq_pos_of_pos hp1)).mpr h2
  have h4 : (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 ≤ 2 / ((p : ℝ) - 2) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hp1) hp2]
    nlinarith
  exact h3.trans h4

private noncomputable def selbergG (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

private lemma selbergG_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    selbergG (a * b) = selbergG a * selbergG b := by
  dsimp only [selbergG]
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]

private lemma selbergG_pos {d : ℕ} (hodd : ¬ 2 ∣ d) : 0 < selbergG d := by
  dsimp only [selbergG]
  refine Finset.prod_pos fun p hp => ?_
  have hp_pr := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd := (Nat.mem_primeFactors.mp hp).2.1
  have hp2 : p ≠ 2 := fun h => hodd (h ▸ hp_dvd)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (by have := hp_pr.two_le; omega : 3 ≤ p)
  have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  positivity

private lemma sum_divisors_div_le_four_mul_V (D : ℕ)
    (P : ℕ) (hP : P = ∏ p ∈ (Finset.Icc 3 D).filter Nat.Prime, p) :
    let S := (Finset.Icc 1 D).filter (· ∣ P)
    ∑ n ∈ Finset.Icc 1 D, ((n.divisors.card : ℝ) / (n : ℝ)) ≤ 4 * ∑ d ∈ S, selbergG d := by
  classical
  intro S
  let oddRad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (2 < ·), p
  have hoddRad_mem : ∀ n ∈ Finset.Icc 1 D, oddRad n ∈ S := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn_pos : 0 < n := hn.1
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    have hdvd_n : oddRad n ∣ n := by
      calc oddRad n = ∏ p ∈ n.primeFactors.filter (2 < ·), p ^ 1 := by simp [oddRad]
        _ ∣ ∏ p ∈ n.primeFactors.filter (2 < ·), p ^ (n.factorization p) := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
          apply pow_dvd_pow
          exact Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
            hn_pos.ne' (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
        _ ∣ ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
        _ = n := by
          rw [← Nat.support_factorization]
          exact Nat.prod_factorization_pow_eq_self hn_pos.ne'
    have hpos : 0 < oddRad n := Finset.prod_pos fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
    refine ⟨⟨hpos, (Nat.le_of_dvd hn_pos hdvd_n).trans hn.2⟩, ?_⟩
    rw [hP]
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.2, (Nat.le_of_dvd hn_pos hp.1.2.1).trans hn.2⟩, hp.1.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hoddRad_mem]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
  have hd_odd : ¬ 2 ∣ d := by
    intro h2d
    have h2P : 2 ∣ P := h2d.trans hd.2
    rw [hP] at h2P
    obtain ⟨p, hp, h2p⟩ := prime_dvd_prod Nat.prime_two h2P
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp h2p
    omega
  have hd_ge3 : ∀ p ∈ d.primeFactors, 3 ≤ p := by
    intro p hp
    have hp_pr := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd := (Nat.mem_primeFactors.mp hp).2.1
    have hp2 : p ≠ 2 := fun h => hd_odd (h ▸ hp_dvd)
    have := hp_pr.two_le
    omega
  let F := (Finset.Icc 1 D).filter (fun n => oddRad n = d)
  let T := (Finset.range (D + 1)) ×ˢ (d.primeFactors.pi (fun _ => Finset.Icc 1 D))
  let φ : ℕ → ℕ × (∀ p ∈ d.primeFactors, ℕ) :=
    fun n => (n.factorization 2, fun p _ => n.factorization p)
  have hφ_maps : ∀ n ∈ F, φ n ∈ T := by
    intro n hn
    simp only [F, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnD⟩, hrad⟩
    have hn_ne : n ≠ 0 := by omega
    simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_pi, Finset.mem_Icc, φ]
    refine ⟨?_, ?_⟩
    · have hpow : 2 ^ (n.factorization 2) ∣ n := Nat.ordProj_dvd n 2
      have hle : n.factorization 2 < 2 ^ (n.factorization 2) := Nat.lt_pow_self (by decide : 1 < 2)
      have hle2 : 2 ^ (n.factorization 2) ≤ n := Nat.le_of_dvd hn1 hpow
      omega
    · intro p hp
      have hp_pr := (Nat.mem_primeFactors.mp hp).1
      have hdp : d.primeFactors = n.primeFactors.filter (2 < ·) := by
        rw [← hrad]
        exact primeFactors_prod_primes _ fun q hq =>
          (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
      rw [hdp] at hp
      have hp_n := (Finset.mem_filter.mp hp).1
      have hpn : p ∣ n := (Nat.mem_primeFactors.mp hp_n).2.1
      have hfpos : 1 ≤ n.factorization p := hp_pr.factorization_pos_of_dvd hn_ne hpn
      have hpow : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have hle : n.factorization p < p ^ (n.factorization p) := Nat.lt_pow_self hp_pr.one_lt
      have hle2 : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd hn1 hpow
      omega
  have hφ_inj : Set.InjOn φ (F : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
    have hn1_ne : n1 ≠ 0 := by omega
    have hn2_ne : n2 ≠ 0 := by omega
    have hf1 : d.primeFactors = n1.primeFactors.filter (2 < ·) := by
      rw [← hn1.2]
      exact primeFactors_prod_primes _ fun q hq =>
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
    have hf2 : d.primeFactors = n2.primeFactors.filter (2 < ·) := by
      rw [← hn2.2]
      exact primeFactors_prod_primes _ fun q hq =>
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
    apply Nat.factorization_inj hn1_ne hn2_ne
    ext p
    by_cases hp2 : p = 2
    · subst hp2
      have hfst := congrArg Prod.fst heq
      dsimp only [φ] at hfst
      exact hfst
    · by_cases hmem : p ∈ d.primeFactors
      · have hs := congrArg Prod.snd heq
        exact congrFun (congrFun hs p) hmem
      · have h1 : p ∉ n1.factorization.support := by
          rw [Nat.support_factorization]
          intro h
          apply hmem
          rw [hf1, Finset.mem_filter]
          have hp_pr := (Nat.mem_primeFactors.mp h).1
          exact ⟨h, by have := hp_pr.two_le; omega⟩
        have h2 : p ∉ n2.factorization.support := by
          rw [Nat.support_factorization]
          intro h
          apply hmem
          rw [hf2, Finset.mem_filter]
          have hp_pr := (Nat.mem_primeFactors.mp h).1
          exact ⟨h, by have := hp_pr.two_le; omega⟩
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
  have hval : ∀ n ∈ F, ((n.divisors.card : ℝ) / (n : ℝ)) =
      (((n.factorization 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n.factorization 2)) *
      ∏ p ∈ d.primeFactors, (((n.factorization p + 1 : ℕ) : ℝ) / (p : ℝ) ^ (n.factorization p)) := by
    intro n hn
    simp only [F, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn_ne : n ≠ 0 := by omega
    have hf_eq : d.primeFactors = n.primeFactors.filter (2 < ·) := by
      rw [← hn.2]
      exact primeFactors_prod_primes _ fun q hq =>
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
    have hsplit_pf : n.primeFactors =
        (if 2 ∈ n.primeFactors then {2} else ∅) ∪ d.primeFactors := by
      ext p
      rw [Finset.mem_union, hf_eq, Finset.mem_filter]
      by_cases hp2 : p = 2
      · subst hp2
        split_ifs with h2 <;> simp [h2]
      · split_ifs with h2
        · simp only [Finset.mem_singleton, hp2, false_or, Finset.mem_filter,
            Nat.mem_primeFactors]
          refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
          have hpr : p.Prime := h.1
          have := hpr.two_le
          omega
        · simp only [Finset.notMem_empty, false_or, Finset.mem_filter,
            Nat.mem_primeFactors]
          refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
          have hpr : p.Prime := h.1
          have := hpr.two_le
          omega
    have hdisj_pf : Disjoint (if 2 ∈ n.primeFactors then ({2} : Finset ℕ) else ∅) d.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      split_ifs at hp1 with h2
      · rw [Finset.mem_singleton] at hp1
        subst hp1
        exact hd_odd (Nat.mem_primeFactors.mp hp2).2.1
      · simp at hp1
    have hdiv_card : (n.divisors.card : ℝ) =
        ((n.factorization 2 + 1 : ℕ) : ℝ) * ∏ p ∈ d.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
      have hc := Nat.card_divisors hn_ne
      rw [hc]
      push_cast
      rw [hsplit_pf, Finset.prod_union hdisj_pf]
      split_ifs with h2
      · simp
      · have hns : 2 ∉ n.factorization.support := by rwa [Nat.support_factorization]
        have hz : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp hns
        simp [hz]
    have hn_prod : (n : ℝ) =
        (2 : ℝ) ^ (n.factorization 2) * ∏ p ∈ d.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have hp := Nat.prod_factorization_pow_eq_self hn_ne
      conv_lhs => rw [← hp]
      change ((∏ p ∈ n.factorization.support, p ^ n.factorization p : ℕ) : ℝ) = _
      rw [Nat.support_factorization]
      push_cast
      rw [hsplit_pf, Finset.prod_union hdisj_pf]
      split_ifs with h2
      · simp
      · have hns : 2 ∉ n.factorization.support := by rwa [Nat.support_factorization]
        have hz : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp hns
        simp [hz]
    rw [hdiv_card, hn_prod, Finset.prod_div_distrib]
    field_simp
  have hsum_F_le : ∑ n ∈ F, ((n.divisors.card : ℝ) / (n : ℝ)) ≤
      (∑ a ∈ Finset.range (D + 1), ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ a) *
      ∏ p ∈ d.primeFactors, (∑ e ∈ Finset.Icc 1 D, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) := by
    let G (y : ℕ × (∀ p ∈ d.primeFactors, ℕ)) : ℝ :=
      (((y.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ y.1) *
      ∏ p ∈ d.primeFactors.attach, (((y.2 p.1 p.2 + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ (y.2 p.1 p.2))
    have hsum_eq_img : ∑ n ∈ F, ((n.divisors.card : ℝ) / (n : ℝ)) = ∑ y ∈ F.image φ, G y := by
      rw [Finset.sum_image (fun n1 hn1 n2 hn2 heq => hφ_inj hn1 hn2 heq)]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hval n hn]
      dsimp only [G, φ]
      congr 1
      exact (Finset.prod_attach d.primeFactors fun p =>
        ((n.factorization p + 1 : ℕ) : ℝ) / (p : ℝ) ^ (n.factorization p)).symm
    have hsub_img : F.image φ ⊆ T := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
      exact hφ_maps n hn
    have hsum_le_T : ∑ n ∈ F, ((n.divisors.card : ℝ) / (n : ℝ)) ≤ ∑ y ∈ T, G y := by
      rw [hsum_eq_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun y _ _ => by dsimp only [G]; positivity
    have hT_eq : ∑ y ∈ T, G y =
        (∑ a ∈ Finset.range (D + 1), ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ a) *
        ∏ p ∈ d.primeFactors, (∑ e ∈ Finset.Icc 1 D, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) := by
      dsimp only [T, G]
      rw [Finset.sum_product]
      have hpull : ∀ a ∈ Finset.range (D + 1),
          ∑ b ∈ d.primeFactors.pi (fun _ => Finset.Icc 1 D),
            (((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ a) *
            ∏ p ∈ d.primeFactors.attach, (((b p.1 p.2 + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ (b p.1 p.2)) =
          (((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ a) *
            ∑ b ∈ d.primeFactors.pi (fun _ => Finset.Icc 1 D),
            ∏ p ∈ d.primeFactors.attach, (((b p.1 p.2 + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ (b p.1 p.2)) :=
        fun a _ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl hpull, ← Finset.sum_mul]
      congr 1
      exact (Finset.prod_sum d.primeFactors (fun _ => Finset.Icc 1 D)
        (fun p e => ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e)).symm
    exact hsum_le_T.trans_eq hT_eq
  calc ∑ n ∈ F, ((n.divisors.card : ℝ) / (n : ℝ))
      ≤ (∑ a ∈ Finset.range (D + 1), ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ a) *
        ∏ p ∈ d.primeFactors, (∑ e ∈ Finset.Icc 1 D, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) := hsum_F_le
    _ ≤ 4 * ∏ p ∈ d.primeFactors, (2 / ((p : ℝ) - 2)) := by
        apply mul_le_mul (sum_pow_two_le D)
        · refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp =>
            sum_pow_prime_le (hd_ge3 p hp) D
        · exact Finset.prod_nonneg fun p _ => by positivity
        · norm_num

private lemma divisors_eq_powerset_image {d : ℕ} (hsf : Squarefree d) :
    d.divisors = d.primeFactors.powerset.image (fun A => ∏ p ∈ A, p) := by
  have hd_ne : d ≠ 0 := hsf.ne_zero
  ext u
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hud, _⟩
    refine ⟨u.primeFactors, Nat.primeFactors_mono hud hd_ne, ?_⟩
    exact Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd hud)
  · rintro ⟨A, hA, rfl⟩
    refine ⟨?_, hd_ne⟩
    calc ∏ p ∈ A, p ∣ ∏ p ∈ d.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hA
      _ = d := Nat.prod_primeFactors_of_squarefree hsf

private lemma prod_powerset_sum_of_squarefree {d : ℕ} (hsf : Squarefree d) (w : ℕ → ℝ) :
    ∑ u ∈ d.divisors, (∏ p ∈ u.primeFactors, w p) = ∏ p ∈ d.primeFactors, (1 + w p) := by
  rw [divisors_eq_powerset_image hsf, Finset.sum_image]
  · rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.mem_powerset] at hA
    have hpf : (∏ p ∈ A, p).primeFactors = A :=
      primeFactors_prod_primes A fun p hp => (Nat.mem_primeFactors.mp (hA hp)).1
    rw [hpf]
  · intro A hA B hB hEq
    rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
    have hpfA : (∏ p ∈ A, p).primeFactors = A :=
      primeFactors_prod_primes A fun p hp => (Nat.mem_primeFactors.mp (hA hp)).1
    have hpfB : (∏ p ∈ B, p).primeFactors = B :=
      primeFactors_prod_primes B fun p hp => (Nat.mem_primeFactors.mp (hB hp)).1
    rw [← hpfA, ← hpfB]
    exact congrArg Nat.primeFactors hEq

private lemma selberg_sieve_upper {q N D : ℕ} (hq : q.Prime) (hDq : D < q) (hD1 : 1 ≤ D) (hN1 : 1 ≤ N) :
    let P := ∏ p ∈ (Finset.Icc 3 D).filter Nat.Prime, p
    let S := (Finset.Icc 1 D).filter (· ∣ P)
    let V := ∑ d ∈ S, selbergG d
    let cnt := ((Finset.Icc 1 N).filter (fun r => Nat.Coprime (r * (2 * q * r + 1)) P)).card
    (cnt : ℝ) ≤ (N : ℝ) / V + (D : ℝ) ^ 4 := by
  classical
  intro P S V cnt
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hP_sf : Squarefree P := squarefree_prod_primes _ fun p hp => (Finset.mem_filter.mp hp).2
  have hP_odd : ¬ 2 ∣ P := by
    intro h2P
    obtain ⟨p, hp, h2p⟩ := prime_dvd_prod Nat.prime_two h2P
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp h2p
    omega
  have hP_cop_q : Nat.Coprime P q := by
    apply Nat.Coprime.symm
    rw [hq.coprime_iff_not_dvd]
    intro hqP
    obtain ⟨p, hp, hqp⟩ := prime_dvd_prod hq hqP
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have := (Nat.prime_dvd_prime_iff_eq hq hp.2).mp hqp
    omega
  have hS_props : ∀ d ∈ S, 1 ≤ d ∧ d ≤ D ∧ d ∣ P ∧ Squarefree d ∧ ¬ 2 ∣ d ∧ Nat.Coprime d q := by
    intro d hd
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2, hP_sf.squarefree_of_dvd hd.2,
      fun h => hP_odd (h.trans hd.2), hP_cop_q.coprime_dvd_left hd.2⟩
  have h1S : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hD1⟩, one_dvd P⟩
  have hg_one : selbergG 1 = 1 := by simp [selbergG]
  have hV_ge1 : 1 ≤ V := by
    calc (1 : ℝ) = selbergG 1 := hg_one.symm
      _ ≤ ∑ d ∈ S, selbergG d :=
          Finset.single_le_sum (fun d hd => (selbergG_pos (hS_props d hd).2.2.2.2.1).le) h1S
  have hV_pos : 0 < V := by linarith
  let f (d : ℕ) : ℝ := (2 : ℝ) ^ d.primeFactors.card / (d : ℝ)
  have hf_pos : ∀ d : ℕ, 0 < d → 0 < f d := by
    intro d hd; dsimp only [f]; positivity
  have hf_eq_prod : ∀ d : ℕ, Squarefree d → f d = ∏ p ∈ d.primeFactors, (2 : ℝ) / (p : ℝ) := by
    intro d hsf
    dsimp only [f]
    rw [Finset.prod_div_distrib, Finset.prod_const]
    congr 1
    have hprod : (∏ p ∈ d.primeFactors, p) = d := Nat.prod_primeFactors_of_squarefree hsf
    have hprod_r : ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) = (d : ℝ) := by rw [hprod]
    simpa [Nat.cast_prod] using hprod_r.symm
  have hinv_f : ∀ d : ℕ, Squarefree d → ¬ 2 ∣ d →
      1 / f d = ∑ e ∈ d.divisors, 1 / selbergG e := by
    intro d hsf hodd
    have h1g : ∀ u : ℕ, 1 / selbergG u = ∏ p ∈ u.primeFactors, ((p : ℝ) - 2) / 2 := by
      intro u
      dsimp only [selbergG]
      rw [one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => by rw [inv_div]
    simp_rw [h1g]
    rw [prod_powerset_sum_of_squarefree hsf, hf_eq_prod d hsf, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => by
      rw [inv_div]
      ring
  have hg_div_f : ∀ d : ℕ, Squarefree d → ¬ 2 ∣ d →
      selbergG d / f d = ∑ u ∈ d.divisors, selbergG u := by
    intro d hsf hodd
    dsimp only [selbergG]
    rw [prod_powerset_sum_of_squarefree hsf, hf_eq_prod d hsf, div_eq_mul_inv,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pr := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd := (Nat.mem_primeFactors.mp hp).2.1
    have hp2 : p ≠ 2 := fun h => hodd (h ▸ hp_dvd)
    have : (3 : ℝ) ≤ p := by exact_mod_cast (by have := hp_pr.two_le; omega : 3 ≤ p)
    have hpm2 : (p : ℝ) - 2 ≠ 0 := by linarith
    rw [inv_div]
    field_simp [hpm2]
    ring
  let lam (d : ℕ) : ℝ :=
    (-1 : ℝ) ^ d.primeFactors.card * (selbergG d / f d) *
      (∑ k ∈ S.filter (fun k => k ≤ D / d ∧ Nat.Coprime k d), selbergG k) / V
  have hlam1 : lam 1 = 1 := by
    have hfilt : S.filter (fun k => k ≤ D / 1 ∧ Nat.Coprime k 1) = S := by
      ext k
      simp only [Finset.mem_filter, Nat.div_one, Nat.coprime_one_right_eq_true, and_true]
      exact ⟨fun h => h.1, fun h => ⟨h, (hS_props k h).2.1⟩⟩
    have hf1 : f 1 = 1 := by simp [f]
    dsimp only [lam]
    rw [Nat.primeFactors_one, Finset.card_empty, pow_zero, hg_one, hf1, hfilt]
    change (1 * (1 / 1) * V) / V = 1
    field_simp [hV_pos.ne']
  have hlam_abs : ∀ d ∈ S, |lam d| ≤ 1 := by
    intro d hd
    have hdp := hS_props d hd
    dsimp only [lam]
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hV_pos]
    have hgf_pos : 0 < selbergG d / f d := div_pos (selbergG_pos hdp.2.2.2.2.1) (hf_pos d hdp.1)
    have hsum_nn : 0 ≤ ∑ k ∈ S.filter (fun k => k ≤ D / d ∧ Nat.Coprime k d), selbergG k :=
      Finset.sum_nonneg fun k hk => (selbergG_pos (hS_props k (Finset.mem_filter.mp hk).1).2.2.2.2.1).le
    rw [abs_of_pos hgf_pos, abs_of_nonneg hsum_nn, div_le_one hV_pos, hg_div_f d hdp.2.2.2.1 hdp.2.2.2.2.1]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    let dom := d.divisors ×ˢ S.filter (fun k => k ≤ D / d ∧ Nat.Coprime k d)
    have hmaps : ∀ x ∈ dom, x.1 * x.2 ∈ S := by
      rintro ⟨u, k⟩ hmem
      simp only [dom, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hmem
      rcases hmem with ⟨⟨hud, _⟩, ⟨hkS, hkD, hkcop⟩⟩
      have hkp := hS_props k hkS
      have hupos : 0 < u := Nat.pos_of_dvd_of_pos hud hdp.1
      have huk_cop : Nat.Coprime u k := hkcop.symm.coprime_dvd_left hud
      have huk_le : u * k ≤ D := by
        calc u * k ≤ d * (D / d) := Nat.mul_le_mul (Nat.le_of_dvd hdp.1 hud) hkD
          _ ≤ D := Nat.mul_div_le D d
      have huk_dvd : u * k ∣ P := huk_cop.mul_dvd_of_dvd_of_dvd (hud.trans hdp.2.2.1) hkp.2.2.1
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hupos hkp.1, huk_le⟩, huk_dvd⟩
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (dom : Set (ℕ × ℕ)) := by
      rintro ⟨u1, k1⟩ h1 ⟨u2, k2⟩ h2 heq
      simp only [Finset.mem_coe, dom, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at h1 h2
      have hcop1 : Nat.Coprime k1 d := h1.2.2.2
      have hcop2 : Nat.Coprime k2 d := h2.2.2.2
      have hu1_eq : Nat.gcd (u1 * k1) d = u1 := by
        apply Nat.dvd_antisymm
        · have hdv1 : Nat.gcd (u1 * k1) d ∣ u1 * k1 := Nat.gcd_dvd_left _ _
          have hdv2 : Nat.gcd (u1 * k1) d ∣ d := Nat.gcd_dvd_right _ _
          have hcop_gk : Nat.Coprime (Nat.gcd (u1 * k1) d) k1 := hcop1.symm.coprime_dvd_left hdv2
          exact hcop_gk.dvd_of_dvd_mul_right hdv1
        · exact Nat.dvd_gcd (dvd_mul_right u1 k1) h1.1.1
      have hu2_eq : Nat.gcd (u2 * k2) d = u2 := by
        apply Nat.dvd_antisymm
        · have hdv1 : Nat.gcd (u2 * k2) d ∣ u2 * k2 := Nat.gcd_dvd_left _ _
          have hdv2 : Nat.gcd (u2 * k2) d ∣ d := Nat.gcd_dvd_right _ _
          have hcop_gk : Nat.Coprime (Nat.gcd (u2 * k2) d) k2 := hcop2.symm.coprime_dvd_left hdv2
          exact hcop_gk.dvd_of_dvd_mul_right hdv1
        · exact Nat.dvd_gcd (dvd_mul_right u2 k2) h2.1.1
      have hu : u1 = u2 := by
        dsimp only at heq
        rw [← hu1_eq, ← hu2_eq, heq]
      have hu1_pos : 0 < u1 := Nat.pos_of_dvd_of_pos h1.1.1 hdp.1
      have hk : k1 = k2 := Nat.eq_of_mul_eq_mul_left hu1_pos (by rw [← hu] at heq; exact heq)
      exact Prod.ext hu hk
    have hsum_eq : ∑ x ∈ dom, selbergG x.1 * selbergG x.2 =
        ∑ m ∈ dom.image (fun x : ℕ × ℕ => x.1 * x.2), selbergG m := by
      rw [Finset.sum_image (fun x1 hx1 x2 hx2 heq => hinj hx1 hx2 heq)]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [dom, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hx
      have hupos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx.1.1 hdp.1
      have hkpos : 0 < x.2 := (hS_props x.2 hx.2.1).1
      have hcop : Nat.Coprime x.1 x.2 := hx.2.2.2.symm.coprime_dvd_left hx.1.1
      exact (selbergG_mul hupos.ne' hkpos.ne' hcop).symm
    have hsub_S : dom.image (fun x : ℕ × ℕ => x.1 * x.2) ⊆ S := by
      intro m hm
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
      exact hmaps x hx
    rw [hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_S fun m hm _ =>
      (selbergG_pos (hS_props m hm).2.2.2.2.1).le
  have hy_eval : ∀ e ∈ S,
      ∑ d ∈ S with e ∣ d, lam d * f d = (-1 : ℝ) ^ e.primeFactors.card * selbergG e / V := by
    intro e he
    have hep := hS_props e he
    have he_ne : e ≠ 0 := by omega
    have hterm : ∀ d ∈ S.filter (e ∣ ·),
        lam d * f d =
          ((-1 : ℝ) ^ d.primeFactors.card * selbergG d *
            (∑ k ∈ S.filter (fun k => k ≤ D / d ∧ Nat.Coprime k d), selbergG k)) / V := by
      intro d hd
      have hdp := hS_props d (Finset.mem_filter.mp hd).1
      have hfd_ne : f d ≠ 0 := (hf_pos d hdp.1).ne'
      dsimp only [lam]
      field_simp [hfd_ne, hV_pos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    congr 1
    have hsum_dk :
        ∑ d ∈ S.filter (e ∣ ·), (-1 : ℝ) ^ d.primeFactors.card * selbergG d *
            (∑ k ∈ S.filter (fun k => k ≤ D / d ∧ Nat.Coprime k d), selbergG k) =
        ∑ m ∈ S.filter (e ∣ ·), selbergG m *
            ∑ d ∈ S.filter (fun d => e ∣ d ∧ d ∣ m), (-1 : ℝ) ^ d.primeFactors.card := by
      let pairSet := (S.filter (e ∣ ·)).sigma (fun d => S.filter (fun k => k ≤ D / d ∧ Nat.Coprime k d))
      have hL : ∑ d ∈ S.filter (e ∣ ·), ∑ k ∈ S.filter (fun k => k ≤ D / d ∧ Nat.Coprime k d),
          (-1 : ℝ) ^ d.primeFactors.card * selbergG d * selbergG k =
          ∑ x ∈ pairSet, (-1 : ℝ) ^ x.1.primeFactors.card * selbergG (x.1 * x.2) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [pairSet, Finset.mem_sigma, Finset.mem_filter] at hx
        have h1p := hS_props x.1 hx.1.1
        have h2p := hS_props x.2 hx.2.1
        have hx1_ne : x.1 ≠ 0 := by omega
        have hx2_ne : x.2 ≠ 0 := by omega
        rw [mul_assoc, selbergG_mul hx1_ne hx2_ne hx.2.2.2.symm]
      have hL' :
          ∑ d ∈ S.filter (e ∣ ·), (-1 : ℝ) ^ d.primeFactors.card * selbergG d *
              (∑ k ∈ S.filter (fun k => k ≤ D / d ∧ Nat.Coprime k d), selbergG k) =
            ∑ d ∈ S.filter (e ∣ ·), ∑ k ∈ S.filter (fun k => k ≤ D / d ∧ Nat.Coprime k d),
              (-1 : ℝ) ^ d.primeFactors.card * selbergG d * selbergG k := by
        refine Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
      have hR : ∑ m ∈ S.filter (e ∣ ·), selbergG m *
          ∑ d ∈ S.filter (fun d => e ∣ d ∧ d ∣ m), (-1 : ℝ) ^ d.primeFactors.card =
          ∑ m ∈ S.filter (e ∣ ·),
            ∑ x ∈ pairSet.filter (fun x => x.1 * x.2 = m),
              (-1 : ℝ) ^ x.1.primeFactors.card * selbergG (x.1 * x.2) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmp := hS_props m (Finset.mem_filter.mp hm).1
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun d _ => ⟨d, m / d⟩) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter] at hd
          have hdp := hS_props d hd.1
          have hkd_eq : d * (m / d) = m := Nat.mul_div_cancel' hd.2.2
          have hk_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hmp.1 hd.2.2) hdp.1
          have hk_le_m : m / d ≤ m := Nat.div_le_self m d
          have hk_dvd_P : m / d ∣ P := (Nat.div_dvd_of_dvd hd.2.2).trans hmp.2.2.1
          have hk_cop : Nat.Coprime (m / d) d := by
            by_contra hnc
            obtain ⟨p, hp, hpk, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
            have hp2 : p * p ∣ m := by
              rw [← hkd_eq]
              exact mul_dvd_mul hpd hpk
            exact hp.ne_one (Nat.isUnit_iff.mp (hmp.2.2.2.1 p hp2))
          have hk_le_D : m / d ≤ D / d := Nat.div_le_div_right hmp.2.1
          simp only [pairSet, Finset.mem_filter, Finset.mem_sigma, S, Finset.mem_Icc]
          exact ⟨⟨⟨⟨⟨hdp.1, hdp.2.1⟩, hdp.2.2.1⟩, hd.2.1⟩,
            ⟨⟨⟨hk_pos, hk_le_m.trans hmp.2.1⟩, hk_dvd_P⟩, hk_le_D, hk_cop⟩⟩, hkd_eq⟩
        · intro d1 _ d2 _ heq
          exact congrArg Sigma.fst heq
        · rintro ⟨d, k⟩ hdk
          simp only [pairSet, Finset.mem_filter, Finset.mem_sigma] at hdk
          rcases hdk with ⟨⟨⟨hdS, hed⟩, ⟨hkS, _, _⟩⟩, hmul⟩
          have hdp := hS_props d hdS
          refine ⟨d, Finset.mem_filter.mpr ⟨hdS, hed, ⟨k, hmul.symm⟩⟩, ?_⟩
          have hkd : m / d = k := by
            rw [← hmul]
            exact Nat.mul_div_cancel_left k hdp.1
          ext <;> simp [hkd]
        · intro d hd
          simp only [Finset.mem_filter] at hd
          rw [Nat.mul_div_cancel' hd.2.2]
          ring
      have hfib :
          ∑ x ∈ pairSet, (-1 : ℝ) ^ x.1.primeFactors.card * selbergG (x.1 * x.2) =
          ∑ m ∈ S.filter (e ∣ ·),
            ∑ x ∈ pairSet.filter (fun x => x.1 * x.2 = m),
              (-1 : ℝ) ^ x.1.primeFactors.card * selbergG (x.1 * x.2) := by
        have hmaps : ∀ x ∈ pairSet, x.1 * x.2 ∈ S.filter (e ∣ ·) := by
          rintro ⟨d, k⟩ hdk
          simp only [pairSet, Finset.mem_sigma, Finset.mem_filter] at hdk
          rcases hdk with ⟨⟨hdS, hed⟩, ⟨hkS, hkD, hkcop⟩⟩
          have hdp := hS_props d hdS
          have hkp := hS_props k hkS
          simp only [Finset.mem_filter, S, Finset.mem_Icc]
          refine ⟨⟨⟨Nat.mul_pos hdp.1 hkp.1, ?_⟩, ?_⟩, hed.trans (dvd_mul_right d k)⟩
          · calc d * k ≤ d * (D / d) := Nat.mul_le_mul_left d hkD
              _ ≤ D := Nat.mul_div_le D d
          · exact hkcop.symm.mul_dvd_of_dvd_of_dvd hdp.2.2.1 hkp.2.2.1
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      rw [hL', hL, hfib, ← hR]
    rw [hsum_dk]
    have hinner : ∀ m ∈ S.filter (e ∣ ·),
        selbergG m * ∑ d ∈ S.filter (fun d => e ∣ d ∧ d ∣ m), (-1 : ℝ) ^ d.primeFactors.card =
        if m = e then (-1 : ℝ) ^ e.primeFactors.card * selbergG e else 0 := by
      intro m hm
      simp only [Finset.mem_filter] at hm
      have hmp := hS_props m hm.1
      have hem : e ∣ m := hm.2
      let t := m / e
      have hmt : e * t = m := Nat.mul_div_cancel' hem
      have ht_sf : Squarefree t := hmp.2.2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hem)
      have ht_ne : t ≠ 0 := ht_sf.ne_zero
      have hsum_u :
          ∑ d ∈ S.filter (fun d => e ∣ d ∧ d ∣ m), (-1 : ℝ) ^ d.primeFactors.card =
          (-1 : ℝ) ^ e.primeFactors.card * ∑ u ∈ t.divisors, (-1 : ℝ) ^ u.primeFactors.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun d _ => d / e) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter] at hd
          have hdm := hd.2.2
          have hde := hd.2.1
          rw [Nat.mem_divisors]
          refine ⟨?_, ht_ne⟩
          rcases hdm with ⟨k, hk⟩
          have : e * (d / e * k) = e * t := by
            calc e * (d / e * k) = (e * (d / e)) * k := by ring
              _ = d * k := by rw [Nat.mul_div_cancel' hde]
              _ = m := hk.symm
              _ = e * t := hmt.symm
          exact ⟨k, Nat.eq_of_mul_eq_mul_left hep.1 this |>.symm⟩
        · intro d1 hd1 d2 hd2 heq
          simp only [Finset.mem_filter] at hd1 hd2
          rw [← Nat.mul_div_cancel' hd1.2.1, ← Nat.mul_div_cancel' hd2.2.1, heq]
        · intro u hu
          rw [Nat.mem_divisors] at hu
          have hd_dvd_m : e * u ∣ m := hmt ▸ mul_dvd_mul_left e hu.1
          have hd_pos : 0 < e * u := Nat.pos_of_dvd_of_pos hd_dvd_m hmp.1
          have hd_mem : e * u ∈ S.filter (fun d => e ∣ d ∧ d ∣ m) := by
            simp only [Finset.mem_filter, S, Finset.mem_Icc]
            exact ⟨⟨⟨hd_pos, (Nat.le_of_dvd hmp.1 hd_dvd_m).trans hmp.2.1⟩,
              hd_dvd_m.trans hmp.2.2.1⟩, dvd_mul_right e u, hd_dvd_m⟩
          exact ⟨e * u, hd_mem, Nat.mul_div_cancel_left u hep.1⟩
        · intro d hd
          simp only [Finset.mem_filter] at hd
          have hde := hd.2.1
          have hdu_pos : 0 < d / e := Nat.div_pos (Nat.le_of_dvd (hS_props d hd.1).1 hde) hep.1
          have hcop_eu : Nat.Coprime e (d / e) := by
            have hd_sf := (hS_props d hd.1).2.2.2.1
            by_contra hnc
            obtain ⟨p, hp, hpe, hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
            have hp2 : p * p ∣ d := by
              rw [← Nat.mul_div_cancel' hde]; exact mul_dvd_mul hpe hpu
            exact hp.ne_one (Nat.isUnit_iff.mp (hd_sf p hp2))
          conv_lhs => rw [← Nat.mul_div_cancel' hde]
          rw [Nat.primeFactors_mul he_ne hdu_pos.ne',
            Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop_eu), pow_add]
      rw [hsum_u]
      have hmob : ∑ u ∈ t.divisors, (-1 : ℝ) ^ u.primeFactors.card = if t = 1 then 1 else 0 := by
        have hpow_eq : ∀ u : ℕ, (-1 : ℝ) ^ u.primeFactors.card = ∏ _p ∈ u.primeFactors, (-1 : ℝ) :=
          fun u => by simp
        simp_rw [hpow_eq]
        rw [prod_powerset_sum_of_squarefree ht_sf]
        simp_rw [show (1 + (-1 : ℝ)) = 0 by norm_num]
        split_ifs with ht1
        · rw [ht1]; simp
        · obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd ht1
          exact Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp, hpt, ht_ne⟩) rfl
      rw [hmob]
      by_cases ht1 : t = 1
      · have hme : m = e := by rw [← hmt, ht1, mul_one]
        simp [ht1, hme]; ring
      · have hme : m ≠ e := by
          intro heq
          apply ht1
          have h1 : e * t = e * 1 := by rw [hmt, heq, mul_one]
          exact Nat.eq_of_mul_eq_mul_left hep.1 h1
        simp [ht1, hme]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    have hmem : e ∈ S.filter (e ∣ ·) := Finset.mem_filter.mpr ⟨he, dvd_rfl⟩
    simp [hmem]
  have hquad :
      ∑ d1 ∈ S, ∑ d2 ∈ S, lam d1 * lam d2 * f (Nat.lcm d1 d2) = 1 / V := by
    have hlcm_eq : ∀ d1 ∈ S, ∀ d2 ∈ S,
        f (Nat.lcm d1 d2) = f d1 * f d2 * ∑ e ∈ S.filter (fun e => e ∣ d1 ∧ e ∣ d2), 1 / selbergG e := by
      intro d1 hd1 d2 hd2
      have h1p := hS_props d1 hd1
      have h2p := hS_props d2 hd2
      have hd1_ne : d1 ≠ 0 := by omega
      have hd2_ne : d2 ≠ 0 := by omega
      have hgcd_sf : Squarefree (Nat.gcd d1 d2) := h1p.2.2.2.1.squarefree_of_dvd (Nat.gcd_dvd_left d1 d2)
      have hgcd_odd : ¬ 2 ∣ Nat.gcd d1 d2 := fun h => h1p.2.2.2.2.1 (h.trans (Nat.gcd_dvd_left d1 d2))
      have hlcm_pos : 0 < Nat.lcm d1 d2 := Nat.lcm_pos h1p.1 h2p.1
      have hgcd_pos : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 h1p.1
      have hprod_eq : Nat.lcm d1 d2 * Nat.gcd d1 d2 = d1 * d2 := Nat.lcm_mul_gcd d1 d2
      have hpf_lcm : (Nat.lcm d1 d2).primeFactors = d1.primeFactors ∪ d2.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, hlcm_pos.ne', hd1_ne, hd2_ne,
          not_false_eq_true, and_true]
        constructor
        · rintro ⟨hp, hpl⟩
          have : p ∣ d1 * d2 := hpl.trans (hprod_eq ▸ dvd_mul_right _ _)
          rcases hp.dvd_mul.mp this with h | h
          · left; exact ⟨hp, h⟩
          · right; exact ⟨hp, h⟩
        · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
          · exact ⟨hp, h.trans (Nat.dvd_lcm_left d1 d2)⟩
          · exact ⟨hp, h.trans (Nat.dvd_lcm_right d1 d2)⟩
      have hpf_gcd : (Nat.gcd d1 d2).primeFactors = d1.primeFactors ∩ d2.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_inter, ne_eq, hgcd_pos.ne', hd1_ne, hd2_ne,
          not_false_eq_true, and_true]
        constructor
        · rintro ⟨hp, hpg⟩
          exact ⟨⟨hp, hpg.trans (Nat.gcd_dvd_left d1 d2)⟩, ⟨hp, hpg.trans (Nat.gcd_dvd_right d1 d2)⟩⟩
        · rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩
          exact ⟨hp, Nat.dvd_gcd h1 h2⟩
      have hcard_add :
          (Nat.lcm d1 d2).primeFactors.card + (Nat.gcd d1 d2).primeFactors.card =
          d1.primeFactors.card + d2.primeFactors.card := by
        rw [hpf_lcm, hpf_gcd, Finset.card_union_add_card_inter]
      have hf_lcm : f (Nat.lcm d1 d2) = f d1 * f d2 / f (Nat.gcd d1 d2) := by
        dsimp only [f]
        have h1ne : (d1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_ne
        have h2ne : (d2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd2_ne
        have hlne : ((Nat.lcm d1 d2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlcm_pos.ne'
        have hgne : ((Nat.gcd d1 d2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hgcd_pos.ne'
        have hpe : ((Nat.lcm d1 d2 : ℕ) : ℝ) * ((Nat.gcd d1 d2 : ℕ) : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
          exact_mod_cast hprod_eq
        have h2e : (2 : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card *
            (2 : ℝ) ^ (Nat.gcd d1 d2).primeFactors.card =
            (2 : ℝ) ^ d1.primeFactors.card * (2 : ℝ) ^ d2.primeFactors.card := by
          rw [← pow_add, ← pow_add, hcard_add]
        have hal : (2 : ℝ) ^ (d1.lcm d2).primeFactors.card *
            ((↑d1 * ↑d2) * (2 : ℝ) ^ (d1.gcd d2).primeFactors.card) =
            (2 : ℝ) ^ d1.primeFactors.card * (2 : ℝ) ^ d2.primeFactors.card *
              ↑(d1.gcd d2) * ↑(d1.lcm d2) := by
          calc (2 : ℝ) ^ (d1.lcm d2).primeFactors.card *
                ((↑d1 * ↑d2) * (2 : ℝ) ^ (d1.gcd d2).primeFactors.card)
              = ((2 : ℝ) ^ (d1.lcm d2).primeFactors.card * (2 : ℝ) ^ (d1.gcd d2).primeFactors.card) *
                  (↑d1 * ↑d2) := by ring
            _ = ((2 : ℝ) ^ d1.primeFactors.card * (2 : ℝ) ^ d2.primeFactors.card) *
                  (↑(d1.lcm d2) * ↑(d1.gcd d2)) := by rw [h2e, hpe]
            _ = (2 : ℝ) ^ d1.primeFactors.card * (2 : ℝ) ^ d2.primeFactors.card *
                  ↑(d1.gcd d2) * ↑(d1.lcm d2) := by ring
        field_simp [h1ne, h2ne, hlne, hgne]
        linear_combination hal
      have hdiv_eq : (Nat.gcd d1 d2).divisors = S.filter (fun e => e ∣ d1 ∧ e ∣ d2) := by
        ext e
        simp only [Nat.mem_divisors, Finset.mem_filter, S, Finset.mem_Icc, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨he1, he2⟩, hne⟩
          have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he1 h1p.1
          exact ⟨⟨⟨he_pos, (Nat.le_of_dvd h1p.1 he1).trans h1p.2.1⟩, he1.trans h1p.2.2.1⟩, he1, he2⟩
        · rintro ⟨⟨⟨_, _⟩, _⟩, he1, he2⟩
          exact ⟨⟨he1, he2⟩, hgcd_pos.ne'⟩
      rw [hf_lcm, div_eq_mul_inv, ← one_div, hinv_f _ hgcd_sf hgcd_odd, hdiv_eq]
    calc ∑ d1 ∈ S, ∑ d2 ∈ S, lam d1 * lam d2 * f (Nat.lcm d1 d2)
        = ∑ d1 ∈ S, ∑ d2 ∈ S, ∑ e ∈ S.filter (fun e => e ∣ d1 ∧ e ∣ d2),
            (lam d1 * f d1) * (lam d2 * f d2) * (1 / selbergG e) := by
          refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
          rw [hlcm_eq d1 hd1 d2 hd2, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e ∈ S, (1 / selbergG e) *
            ((∑ d1 ∈ S.filter (e ∣ ·), lam d1 * f d1) *
             (∑ d2 ∈ S.filter (e ∣ ·), lam d2 * f d2)) := by
          have hL : ∑ d1 ∈ S, ∑ d2 ∈ S, ∑ e ∈ S.filter (fun e => e ∣ d1 ∧ e ∣ d2),
              lam d1 * f d1 * (lam d2 * f d2) * (1 / selbergG e) =
              ∑ d1 ∈ S, ∑ d2 ∈ S, ∑ e ∈ S,
                (if e ∣ d1 ∧ e ∣ d2 then (1 / selbergG e) * (lam d1 * f d1) * (lam d2 * f d2) else 0) := by
            refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
          have hR : ∑ e ∈ S, (1 / selbergG e) *
                ((∑ d1 ∈ S.filter (e ∣ ·), lam d1 * f d1) *
                 (∑ d2 ∈ S.filter (e ∣ ·), lam d2 * f d2)) =
              ∑ e ∈ S, ∑ d1 ∈ S, ∑ d2 ∈ S,
                (if e ∣ d1 ∧ e ∣ d2 then (1 / selbergG e) * (lam d1 * f d1) * (lam d2 * f d2) else 0) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d1 _ => ?_
            rw [Finset.sum_filter]
            by_cases h1 : e ∣ d1
            · simp only [h1, ↓reduceIte, true_and]
              refine Finset.sum_congr rfl fun d2 _ => ?_
              by_cases h2 : e ∣ d2
              · simp [h2]; ring
              · simp [h2]
            · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
          rw [hL, hR]
          have hswap : ∑ d1 ∈ S, ∑ d2 ∈ S, ∑ e ∈ S,
                (if e ∣ d1 ∧ e ∣ d2 then (1 / selbergG e) * (lam d1 * f d1) * (lam d2 * f d2) else 0) =
              ∑ d1 ∈ S, ∑ e ∈ S, ∑ d2 ∈ S,
                (if e ∣ d1 ∧ e ∣ d2 then (1 / selbergG e) * (lam d1 * f d1) * (lam d2 * f d2) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hswap, Finset.sum_comm]
      _ = ∑ e ∈ S, (1 / selbergG e) * ((-1 : ℝ) ^ e.primeFactors.card * selbergG e / V) ^ 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [hy_eval e he, sq]
      _ = ∑ e ∈ S, selbergG e / V ^ 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hgne : selbergG e ≠ 0 := (selbergG_pos (hS_props e he).2.2.2.2.1).ne'
          have hsign : ((-1 : ℝ) ^ e.primeFactors.card) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
          calc (1 / selbergG e) * ((-1 : ℝ) ^ e.primeFactors.card * selbergG e / V) ^ 2
              = ((-1 : ℝ) ^ e.primeFactors.card) ^ 2 * (selbergG e ^ 2 / selbergG e) / V ^ 2 := by ring
            _ = selbergG e / V ^ 2 := by rw [hsign, one_mul, sq, mul_div_cancel_right₀ _ hgne]
      _ = 1 / V := by
          rw [← Finset.sum_div]
          change V / V ^ 2 = 1 / V
          field_simp [hV_pos.ne']
  have hcnt_le_sq' :
      (cnt : ℝ) ≤ ∑ r ∈ Finset.Icc 1 N,
        (∑ d ∈ S with d ∣ r * (2 * q * r + 1), lam d) ^ 2 := by
    calc (cnt : ℝ)
        = ∑ r ∈ (Finset.Icc 1 N).filter (fun r => Nat.Coprime (r * (2 * q * r + 1)) P),
            (∑ d ∈ S with d ∣ r * (2 * q * r + 1), lam d) ^ 2 := by
          rw [show (cnt : ℝ) = ∑ r ∈ (Finset.Icc 1 N).filter
            (fun r => Nat.Coprime (r * (2 * q * r + 1)) P), (1 : ℝ) by simp [cnt]]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hcop := (Finset.mem_filter.mp hr).2
          have hfilt : S.filter (fun d => d ∣ r * (2 * q * r + 1)) = {1} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hdS, hdr⟩
              have hdP := (hS_props d hdS).2.2.1
              have hdgcd : d ∣ Nat.gcd (r * (2 * q * r + 1)) P := Nat.dvd_gcd hdr hdP
              rw [hcop.gcd_eq_one] at hdgcd
              exact Nat.eq_one_of_dvd_one hdgcd
            · rintro rfl
              exact ⟨h1S, one_dvd _⟩
          rw [hfilt, Finset.sum_singleton, hlam1, one_pow]
      _ ≤ ∑ r ∈ Finset.Icc 1 N, (∑ d ∈ S with d ∣ r * (2 * q * r + 1), lam d) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hexpand :
      ∑ r ∈ Finset.Icc 1 N, (∑ d ∈ S with d ∣ r * (2 * q * r + 1), lam d) ^ 2 =
      ∑ d1 ∈ S, ∑ d2 ∈ S, lam d1 * lam d2 *
        (((Finset.Icc 1 N).filter (fun r => Nat.lcm d1 d2 ∣ r * (2 * q * r + 1))).card : ℝ) := by
    calc ∑ r ∈ Finset.Icc 1 N, (∑ d ∈ S with d ∣ r * (2 * q * r + 1), lam d) ^ 2
        = ∑ r ∈ Finset.Icc 1 N, ∑ d1 ∈ S, ∑ d2 ∈ S,
            (if d1 ∣ r * (2 * q * r + 1) ∧ d2 ∣ r * (2 * q * r + 1) then lam d1 * lam d2 else 0) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          split_ifs with h1
          · refine Finset.sum_congr rfl fun d2 _ => by simp [h1]
          · simp [h1]
      _ = ∑ d1 ∈ S, ∑ d2 ∈ S, ∑ r ∈ Finset.Icc 1 N,
            (if Nat.lcm d1 d2 ∣ r * (2 * q * r + 1) then lam d1 * lam d2 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d2 _ => ?_
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Nat.lcm_dvd_iff]
      _ = ∑ d1 ∈ S, ∑ d2 ∈ S, lam d1 * lam d2 *
            (((Finset.Icc 1 N).filter (fun r => Nat.lcm d1 d2 ∣ r * (2 * q * r + 1))).card : ℝ) := by
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have herr_bd :
      ∑ d1 ∈ S, ∑ d2 ∈ S, lam d1 * lam d2 *
        (((Finset.Icc 1 N).filter (fun r => Nat.lcm d1 d2 ∣ r * (2 * q * r + 1))).card : ℝ) -
      (N : ℝ) * (∑ d1 ∈ S, ∑ d2 ∈ S, lam d1 * lam d2 * f (Nat.lcm d1 d2)) ≤ (D : ℝ) ^ 4 := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ d1 ∈ S, ∀ d2 ∈ S,
        lam d1 * lam d2 * (((Finset.Icc 1 N).filter (fun r => Nat.lcm d1 d2 ∣ r * (2 * q * r + 1))).card : ℝ) -
        (N : ℝ) * (lam d1 * lam d2 * f (Nat.lcm d1 d2)) ≤ (D : ℝ) ^ 2 := by
      intro d1 hd1 d2 hd2
      have h1p := hS_props d1 hd1
      have h2p := hS_props d2 hd2
      have hd1_ne : d1 ≠ 0 := by omega
      have hd2_ne : d2 ≠ 0 := by omega
      set m := Nat.lcm d1 d2
      have hm_pos : 0 < m := Nat.lcm_pos h1p.1 h2p.1
      have hm_P : m ∣ P := Nat.lcm_dvd h1p.2.2.1 h2p.2.2.1
      have hm_sf : Squarefree m := hP_sf.squarefree_of_dvd hm_P
      have hm_odd : ¬ 2 ∣ m := fun h => hP_odd (h.trans hm_P)
      have hm_cop : Nat.Coprime m q := hP_cop_q.coprime_dvd_left hm_P
      have hroots := card_polyRootsMod_eq_of_squarefree hm_sf hm_odd hm_cop
      have hbd := count_interval_poly_bound (q := q) (m := m) (N := N) hm_pos
      rw [hroots] at hbd
      have hdiff_eq :
          lam d1 * lam d2 * (((Finset.Icc 1 N).filter (fun r => m ∣ r * (2 * q * r + 1))).card : ℝ) -
          (N : ℝ) * (lam d1 * lam d2 * f m) =
          (lam d1 * lam d2) *
            ((((Finset.Icc 1 N).filter (fun r => m ∣ r * (2 * q * r + 1))).card : ℝ) -
              (N : ℝ) * ((2 ^ m.primeFactors.card : ℕ) : ℝ) / (m : ℝ)) := by
        dsimp only [f]
        push_cast
        ring
      rw [hdiff_eq]
      have h2_le_m : 2 ^ m.primeFactors.card ≤ m := by
        calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ m.primeFactors, p := by
              refine Finset.prod_le_prod (fun _ _ => by decide) fun p hp =>
                (Nat.mem_primeFactors.mp hp).1.two_le
          _ = m := Nat.prod_primeFactors_of_squarefree hm_sf
      have hm_le_D2 : m ≤ D * D := by
        calc m ≤ d1 * d2 :=
              Nat.le_of_dvd (Nat.mul_pos h1p.1 h2p.1) (Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
          _ ≤ D * D := Nat.mul_le_mul h1p.2.1 h2p.2.1
      have hlam_prod : |lam d1 * lam d2| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (hlam_abs d1 hd1) (abs_nonneg _) (hlam_abs d2 hd2)
      have hbd_r :
          |((((Finset.Icc 1 N).filter (fun r => m ∣ r * (2 * q * r + 1))).card : ℝ) -
            (N : ℝ) * ((2 ^ m.primeFactors.card : ℕ) : ℝ) / (m : ℝ))| ≤ (D : ℝ) ^ 2 := by
        refine hbd.trans ?_
        have : (2 ^ m.primeFactors.card : ℝ) ≤ (D : ℝ) ^ 2 := by
          exact_mod_cast (h2_le_m.trans hm_le_D2).trans_eq (by ring)
        simpa using this
      calc (lam d1 * lam d2) * _ ≤ |lam d1 * lam d2| * |_| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ 1 * (D : ℝ) ^ 2 := mul_le_mul hlam_prod hbd_r (abs_nonneg _) zero_le_one
        _ = (D : ℝ) ^ 2 := one_mul _
    have hS_card : S.card ≤ D := by
      calc S.card ≤ (Finset.Icc 1 D).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = D := by simp
    calc ∑ d1 ∈ S, ∑ d2 ∈ S, _ ≤ ∑ _d1 ∈ S, ∑ _d2 ∈ S, (D : ℝ) ^ 2 :=
          Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hterm d1 hd1 d2 hd2
      _ = (S.card : ℝ) * (S.card : ℝ) * (D : ℝ) ^ 2 := by simp [mul_assoc]
      _ ≤ (D : ℝ) * (D : ℝ) * (D : ℝ) ^ 2 := by
          have hSr : (S.card : ℝ) ≤ D := by exact_mod_cast hS_card
          gcongr
      _ = (D : ℝ) ^ 4 := by ring
  rw [hquad] at herr_bd
  calc (cnt : ℝ)
      ≤ ∑ r ∈ Finset.Icc 1 N, (∑ d ∈ S with d ∣ r * (2 * q * r + 1), lam d) ^ 2 := hcnt_le_sq'
    _ = ∑ d1 ∈ S, ∑ d2 ∈ S, lam d1 * lam d2 *
          (((Finset.Icc 1 N).filter (fun r => Nat.lcm d1 d2 ∣ r * (2 * q * r + 1))).card : ℝ) := hexpand
    _ ≤ (N : ℝ) * (1 / V) + (D : ℝ) ^ 4 := by linarith [herr_bd]
    _ = (N : ℝ) / V + (D : ℝ) ^ 4 := by rw [mul_one_div]

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_i_R1_H2_R1.H2 := by
  classical
  refine ⟨1500000, fun j hj => ?_⟩
  change j ^ 3 * (largeProdSet j).card ≤ 1500000 * 4 ^ j
  by_cases hj70 : j < 70
  · have hsub : largeProdSet j ⊆ Finset.Ico (4 ^ j) (4 ^ (j + 1)) := by
      dsimp only [largeProdSet]
      exact Finset.filter_subset _ _
    have hcard : (largeProdSet j).card ≤ 4 ^ (j + 1) := by
      calc (largeProdSet j).card
          ≤ (Finset.Ico (4 ^ j) (4 ^ (j + 1))).card := Finset.card_le_card hsub
        _ ≤ 4 ^ (j + 1) := by simp
    have hj3 : j ^ 3 ≤ 70 ^ 3 := Nat.pow_le_pow_left hj70.le 3
    calc j ^ 3 * (largeProdSet j).card
        ≤ 70 ^ 3 * 4 ^ (j + 1) := Nat.mul_le_mul hj3 hcard
      _ = 70 ^ 3 * 4 * 4 ^ j := by rw [pow_succ]; ring
      _ ≤ 1500000 * 4 ^ j := Nat.mul_le_mul_right _ (by norm_num)
  · push_neg at hj70
    set D := 2 ^ (j / 5)
    set N := 2 ^ (j + 1)
    set P := ∏ p ∈ (Finset.Icc 3 D).filter Nat.Prime, p
    set S := (Finset.Icc 1 D).filter (· ∣ P)
    set V := ∑ d ∈ S, selbergG d
    have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
    have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
    have hD_lt_2j : D < 2 ^ j := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hM_sq : 2 ^ (j / 10) * 2 ^ (j / 10) ≤ D := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hV_lo : (j : ℝ) ^ 2 / 1600 ≤ V := by
      have hharm : (j : ℝ) / 20 ≤ ∑ a ∈ Finset.Icc (1 : ℕ) (2 ^ (j / 10)), (1 : ℝ) / (a : ℝ) := by
        have h1 := harmonic_two_pow_ge (j / 10)
        have hj_div : (j : ℝ) ≤ 10 * ((j / 10 : ℕ) : ℝ) + 9 := by
          exact_mod_cast (by omega : j ≤ 10 * (j / 10) + 9)
        linarith
      have hj_nn : 0 ≤ (j : ℝ) / 20 := by positivity
      have hsq : ((j : ℝ) / 20) ^ 2 ≤
          (∑ a ∈ Finset.Icc (1 : ℕ) (2 ^ (j / 10)), (1 : ℝ) / (a : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hj_nn hharm 2
      have hdiv_ge := sum_divisors_div_ge_harmonic_sq (2 ^ (j / 10))
      have hsub_Icc : Finset.Icc (1 : ℕ) (2 ^ (j / 10) * 2 ^ (j / 10)) ⊆ Finset.Icc 1 D :=
        Finset.Icc_subset_Icc_right hM_sq
      have hdiv_mono :
          ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (j / 10) * 2 ^ (j / 10)), ((n.divisors.card : ℝ) / (n : ℝ)) ≤
          ∑ n ∈ Finset.Icc (1 : ℕ) D, ((n.divisors.card : ℝ) / (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ => by positivity
      have h4V := sum_divisors_div_le_four_mul_V D P rfl
      linarith [show ((j : ℝ) / 20) ^ 2 = (j : ℝ) ^ 2 / 400 by ring]
    have hV_pos : 0 < V := by
      have : (0 : ℝ) < (j : ℝ) ^ 2 / 1600 := by positivity
      linarith
    have hPair_le : ∀ q ∈ primeBand j, ((sophieBand q j).card : ℝ) ≤ 3201 * (2 : ℝ) ^ j / (j : ℝ) ^ 2 := by
      intro q hq
      have hq' := hq
      simp only [primeBand, Finset.mem_filter, Finset.mem_Ico] at hq'
      have hDq : D < q := lt_of_lt_of_le hD_lt_2j hq'.1.1
      have hsub : sophieBand q j ⊆ (Finset.Icc 1 N).filter (fun r => Nat.Coprime (r * (2 * q * r + 1)) P) := by
        intro r hr
        simp only [sophieBand, primeBand, Finset.mem_filter, Finset.mem_Ico] at hr
        rcases hr with ⟨⟨⟨hr_lo, hr_hi⟩, hr_pr⟩, h2qr_pr⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨(Nat.one_le_pow _ _ (by decide)).trans hr_lo, hr_hi.le⟩, ?_⟩
        rw [Nat.coprime_comm]
        apply Nat.Coprime.symm
        rw [Nat.Coprime]
        by_contra hgcd
        have hne : Nat.gcd (r * (2 * q * r + 1)) P ≠ 1 := hgcd
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hpr_dvd : p ∣ r * (2 * q * r + 1) := hpd.trans (Nat.gcd_dvd_left _ _)
        have hpP_dvd : p ∣ P := hpd.trans (Nat.gcd_dvd_right _ _)
        have hp_le_D : p ≤ D := by
          dsimp only [P] at hpP_dvd
          obtain ⟨p', hp', hpp'⟩ := prime_dvd_prod hp hpP_dvd
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp'
          rw [(Nat.prime_dvd_prime_iff_eq hp hp'.2).mp hpp']
          exact hp'.1.2
        have hp_lt_2j : p < 2 ^ j := lt_of_le_of_lt hp_le_D hD_lt_2j
        rcases hp.dvd_mul.mp hpr_dvd with hpr | hp2qr
        · rw [(Nat.prime_dvd_prime_iff_eq hp hr_pr).mp hpr] at hp_lt_2j; omega
        · have : p = 2 * q * r + 1 := (Nat.prime_dvd_prime_iff_eq hp h2qr_pr).mp hp2qr
          have : 2 ^ j ≤ 2 * q * r + 1 := by
            calc 2 ^ j ≤ r := hr_lo
              _ ≤ 2 * q * r + 1 := by nlinarith [hq'.2.pos]
          omega
      have hcnt_le : ((sophieBand q j).card : ℝ) ≤ (N : ℝ) / V + (D : ℝ) ^ 4 := by
        have h1 : (sophieBand q j).card ≤
            ((Finset.Icc 1 N).filter (fun r => Nat.Coprime (r * (2 * q * r + 1)) P)).card :=
          Finset.card_le_card hsub
        exact (by exact_mod_cast h1 : ((sophieBand q j).card : ℝ) ≤ _).trans
          (selberg_sieve_upper hq'.2 hDq hD1 hN1)
      have hNV : (N : ℝ) / V ≤ 3200 * (2 : ℝ) ^ j / (j : ℝ) ^ 2 := by
        have hN_eq : (N : ℝ) = 2 * (2 : ℝ) ^ j := by
          dsimp only [N]; push_cast; rw [pow_succ]; ring
        rw [hN_eq]
        have hj2_pos : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
        rw [div_le_div_iff₀ hV_pos hj2_pos]
        calc 2 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 = 3200 * (2 : ℝ) ^ j * ((j : ℝ) ^ 2 / 1600) := by ring
          _ ≤ 3200 * (2 : ℝ) ^ j * V := by gcongr
      have hD4 : (D : ℝ) ^ 4 ≤ (2 : ℝ) ^ j / (j : ℝ) ^ 2 := by
        have hind : ∀ n : ℕ, 14 ≤ n → (5 * n + 4) ^ 2 ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            calc (5 * (k + 1) + 4) ^ 2 ≤ 2 * (5 * k + 4) ^ 2 := by nlinarith
              _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
              _ = 2 ^ (k + 1) := by rw [pow_succ']
        have hj5 : 14 ≤ j / 5 := by omega
        have hj_le : j ≤ 5 * (j / 5) + 4 := by omega
        have hj2_le : j ^ 2 ≤ 2 ^ (j / 5) :=
          (Nat.pow_le_pow_left hj_le 2).trans (hind (j / 5) hj5)
        have hj_exp : j / 5 + 4 * (j / 5) ≤ j := by omega
        have hnat : j ^ 2 * D ^ 4 ≤ 2 ^ j := by
          dsimp only [D]
          calc j ^ 2 * (2 ^ (j / 5)) ^ 4
              = j ^ 2 * 2 ^ (4 * (j / 5)) := by rw [← pow_mul]; ring_nf
            _ ≤ 2 ^ (j / 5) * 2 ^ (4 * (j / 5)) := Nat.mul_le_mul_right _ hj2_le
            _ = 2 ^ (j / 5 + 4 * (j / 5)) := by rw [← pow_add]
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj_exp
        have hreal : (j : ℝ) ^ 2 * (D : ℝ) ^ 4 ≤ (2 : ℝ) ^ j := by exact_mod_cast hnat
        have hj2_pos : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
        exact (le_div_iff₀ hj2_pos).mpr (by linarith)
      calc ((sophieBand q j).card : ℝ) ≤ (N : ℝ) / V + (D : ℝ) ^ 4 := hcnt_le
        _ ≤ 3200 * (2 : ℝ) ^ j / (j : ℝ) ^ 2 + (2 : ℝ) ^ j / (j : ℝ) ^ 2 := add_le_add hNV hD4
        _ = 3201 * (2 : ℝ) ^ j / (j : ℝ) ^ 2 := by ring
    have hsum_le : (largeProdSet j).card ≤ ∑ q ∈ primeBand j, (sophieBand q j).card :=
      card_primesWithLargeProduct_le (by omega)
    have hsum_real : ((largeProdSet j).card : ℝ) ≤
        ((primeBand j).card : ℝ) * (3201 * (2 : ℝ) ^ j / (j : ℝ) ^ 2) := by
      calc ((largeProdSet j).card : ℝ) ≤ ∑ q ∈ primeBand j, ((sophieBand q j).card : ℝ) := by
            exact_mod_cast hsum_le
        _ ≤ ∑ _q ∈ primeBand j, (3201 * (2 : ℝ) ^ j / (j : ℝ) ^ 2) := Finset.sum_le_sum hPair_le
        _ = ((primeBand j).card : ℝ) * (3201 * (2 : ℝ) ^ j / (j : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hP_le := card_primeBand_le (by omega : 2 ≤ j)
    have h4_eq : ((4 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
      push_cast
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    have hbound_real : ((j ^ 3 * (largeProdSet j).card : ℕ) : ℝ) ≤ ((1500000 * 4 ^ j : ℕ) : ℝ) := by
      push_cast
      have h1 : ((largeProdSet j).card : ℝ) ≤
          (4 * (2 : ℝ) ^ j / (j : ℝ)) * (3201 * (2 : ℝ) ^ j / (j : ℝ) ^ 2) :=
        hsum_real.trans (mul_le_mul_of_nonneg_right hP_le (by positivity))
      have h2 : (4 * (2 : ℝ) ^ j / (j : ℝ)) * (3201 * (2 : ℝ) ^ j / (j : ℝ) ^ 2) =
          12804 * ((4 ^ j : ℕ) : ℝ) / (j : ℝ) ^ 3 := by
        rw [h4_eq]
        ring
      have h3 : (j : ℝ) ^ 3 * ((largeProdSet j).card : ℝ) ≤ 12804 * ((4 ^ j : ℕ) : ℝ) := by
        have hj3_pos : (0 : ℝ) < (j : ℝ) ^ 3 := by positivity
        have h12 : ((largeProdSet j).card : ℝ) ≤ 12804 * ((4 ^ j : ℕ) : ℝ) / (j : ℝ) ^ 3 :=
          h1.trans_eq h2
        calc (j : ℝ) ^ 3 * ((largeProdSet j).card : ℝ)
            ≤ (j : ℝ) ^ 3 * (12804 * ((4 ^ j : ℕ) : ℝ) / (j : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left h12 hj3_pos.le
          _ = 12804 * ((4 ^ j : ℕ) : ℝ) := by
              rw [← mul_div_assoc, mul_comm ((j : ℝ) ^ 3), mul_div_cancel_right₀ _ hj3_pos.ne']
      have h4 : 12804 * ((4 ^ j : ℕ) : ℝ) ≤ 1500000 * ((4 ^ j : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ ((4 ^ j : ℕ) : ℝ) := by positivity
        nlinarith
      push_cast at h3 h4
      exact h3.trans h4
    exact_mod_cast hbound_real
