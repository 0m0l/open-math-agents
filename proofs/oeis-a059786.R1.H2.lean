import OMAReductions.R_oeis_a059786_R1

namespace OMA.P_oeis_a059786_R1_H2

open Finset

private noncomputable def gFun (m : ℕ) : ℝ :=
  (4 : ℝ) ^ m.primeFactors.card / (m : ℝ)

private noncomputable def hFun (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (4 : ℝ) / ((p : ℝ) - 4)

private noncomputable def muFun (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m.primeFactors.card

private lemma sqfree_prod_primeFactors {m : ℕ} (hm : Squarefree m) :
    ∏ p ∈ m.primeFactors, p = m :=
  Nat.prod_primeFactors_of_squarefree hm

private lemma gFun_eq_prod {m : ℕ} (hm : Squarefree m) :
    gFun m = ∏ p ∈ m.primeFactors, (4 : ℝ) / (p : ℝ) := by
  unfold gFun
  rw [Finset.prod_div_distrib, Finset.prod_const]
  congr 1
  have hprod := sqfree_prod_primeFactors hm
  rw [← Nat.cast_prod, hprod]

private lemma gFun_pos {m : ℕ} (hm : 0 < m) : 0 < gFun m := by
  unfold gFun
  positivity

private lemma hFun_pos {m : ℕ} (hgt : ∀ p ∈ m.primeFactors, 4 < p) : 0 < hFun m := by
  unfold hFun
  apply Finset.prod_pos
  intro p hp
  have hp4 : (4 : ℝ) < (p : ℝ) := by exact_mod_cast hgt p hp
  have hsub : (0 : ℝ) < (p : ℝ) - 4 := by linarith
  positivity

private lemma gFun_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    gFun (a * b) = gFun a * gFun b := by
  unfold gFun
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hab.disjoint_primeFactors,
    pow_add, Nat.cast_mul, mul_div_mul_comm]

private lemma hFun_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    hFun (a * b) = hFun a * hFun b := by
  unfold hFun
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]

private lemma muFun_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    muFun (a * b) = muFun a * muFun b := by
  unfold muFun
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hab.disjoint_primeFactors,
    pow_add]

private lemma muFun_sq (m : ℕ) : muFun m * muFun m = 1 := by
  unfold muFun
  rw [← mul_pow]
  norm_num

private lemma gFun_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    gFun (Nat.lcm a b) = gFun a * gFun b / gFun (Nat.gcd a b) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hg0 : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha0
  have hl0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  have hmul : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  have hpf_union : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, hl0, ha0, hb0, not_false_eq_true,
      and_true]
    constructor
    · rintro ⟨hp, hd⟩
      rcases hp.dvd_mul.mp (hd.trans (hmul ▸ dvd_mul_left _ _)) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b)⟩
      · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b)⟩
  have hpf_inter : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, ne_eq, hg0, ha0, hb0, not_false_eq_true,
      and_true]
    exact ⟨fun ⟨hp, h⟩ => ⟨⟨hp, h.trans (Nat.gcd_dvd_left a b)⟩, ⟨hp, h.trans (Nat.gcd_dvd_right a b)⟩⟩,
      fun ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩ => ⟨hp, Nat.dvd_gcd h1 h2⟩⟩
  have hcard : (Nat.lcm a b).primeFactors.card + (Nat.gcd a b).primeFactors.card =
      a.primeFactors.card + b.primeFactors.card := by
    rw [hpf_union, hpf_inter, Finset.card_union_add_card_inter]
  have hgl : gFun (Nat.gcd a b) ≠ 0 := ne_of_gt (gFun_pos (Nat.pos_of_ne_zero hg0))
  rw [eq_div_iff hgl]
  unfold gFun
  rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, hcard]
  have hcast : ((Nat.lcm a b : ℝ) * (Nat.gcd a b : ℝ)) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast (mul_comm (Nat.lcm a b) (Nat.gcd a b) ▸ hmul)
  rw [hcast]

private lemma sqfree_primeFactors_prod_subset {r : ℕ} (hr : Squarefree r)
    {S : Finset ℕ} (hS : S ⊆ r.primeFactors) :
    (∏ p ∈ S, p).primeFactors = S := by
  have hpr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  have hne : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hpr p hp).ne_zero
  ext q
  simp only [Nat.mem_primeFactors, ne_eq, hne, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hq, hd⟩
    obtain ⟨p, hpS, hqp⟩ := (Prime.dvd_finset_prod_iff hq.prime id).mp hd
    rwa [← ((hpr p hpS).dvd_iff_eq hq.ne_one).mp hqp]
  · intro hq
    exact ⟨hpr q hq, Finset.dvd_prod_of_mem _ hq⟩

private lemma sqfree_sum_divisors_eq_prod {r : ℕ} (hr : Squarefree r) (f : ℕ → ℝ) :
    ∑ d ∈ r.divisors, (∏ p ∈ d.primeFactors, f p) = ∏ p ∈ r.primeFactors, (1 + f p) := by
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_nbij (fun S => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hr.ne_zero⟩
    rw [← sqfree_prod_primeFactors hr]
    exact Finset.prod_dvd_prod_of_subset S r.primeFactors id hS
  · intro S₁ hS₁ S₂ hS₂ heq
    dsimp at heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    have h1 := sqfree_primeFactors_prod_subset hr hS₁
    have h2 := sqfree_primeFactors_prod_subset hr hS₂
    rw [← h1, ← h2, heq]
  · intro d hd
    rw [Finset.mem_coe, Nat.mem_divisors] at hd
    have hdsq : Squarefree d := hr.squarefree_of_dvd hd.1
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.1 hd.2), ?_⟩
    exact sqfree_prod_primeFactors hdsq
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [sqfree_primeFactors_prod_subset hr hS]

private lemma inv_gFun_eq_sum_inv_hFun {r : ℕ} (hr : Squarefree r)
    (hgt : ∀ p ∈ r.primeFactors, 4 < p) :
    (gFun r)⁻¹ = ∑ s ∈ r.divisors, (hFun s)⁻¹ := by
  have h1 : ∀ s ∈ r.divisors, (hFun s)⁻¹ = ∏ p ∈ s.primeFactors, ((p : ℝ) - 4) / 4 := by
    intro s _
    unfold hFun
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => inv_div _ _
  rw [Finset.sum_congr rfl h1, sqfree_sum_divisors_eq_prod hr, gFun_eq_prod hr,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [inv_div]
  ring

private lemma hFun_div_gFun_eq_sum_hFun {r : ℕ} (hr : Squarefree r)
    (hgt : ∀ p ∈ r.primeFactors, 4 < p) :
    hFun r / gFun r = ∑ e ∈ r.divisors, hFun e := by
  have h1 : ∑ e ∈ r.divisors, hFun e =
      ∏ p ∈ r.primeFactors, (1 + (4 : ℝ) / ((p : ℝ) - 4)) :=
    sqfree_sum_divisors_eq_prod hr (fun p => (4 : ℝ) / ((p : ℝ) - 4))
  rw [h1, gFun_eq_prod hr]
  unfold hFun
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp4 : (4 : ℝ) < (p : ℝ) := by exact_mod_cast hgt p hp
  have hsub : (p : ℝ) - 4 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

private lemma sum_muFun_divisors {r : ℕ} (hr : Squarefree r) :
    ∑ e ∈ r.divisors, muFun e = if r = 1 then 1 else 0 := by
  have h1 : ∀ e ∈ r.divisors, muFun e = ∏ _p ∈ e.primeFactors, (-1 : ℝ) := by
    intro e _
    unfold muFun
    rw [Finset.prod_const]
  rw [Finset.sum_congr rfl h1, sqfree_sum_divisors_eq_prod hr]
  have hzero : ∏ _p ∈ r.primeFactors, ((1 : ℝ) + (-1 : ℝ)) = ∏ _p ∈ r.primeFactors, (0 : ℝ) := by
    refine Finset.prod_congr rfl fun _ _ => by norm_num
  rw [hzero]
  by_cases hr1 : r = 1
  · subst hr1; simp
  · rw [if_neg hr1]
    have hne : r.primeFactors.Nonempty := by
      have hr0 : r ≠ 0 := hr.ne_zero
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hr1
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hr0⟩⟩
    obtain ⟨p, hp⟩ := hne
    exact Finset.prod_eq_zero hp rfl

private def Dset (p0 z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun s => Squarefree s ∧ ∀ p ∈ s.primeFactors, p0 < p)

private lemma mem_Dset {p0 z s : ℕ} :
    s ∈ Dset p0 z ↔ 0 < s ∧ s ≤ z ∧ Squarefree s ∧ ∀ p ∈ s.primeFactors, p0 < p := by
  simp only [Dset, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by omega, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by omega, h2, h3, h4⟩

private lemma one_mem_Dset {p0 z : ℕ} (hz : 1 ≤ z) : 1 ∈ Dset p0 z := by
  rw [mem_Dset]
  exact ⟨Nat.one_pos, hz, squarefree_one, by simp⟩

private lemma dvd_mem_Dset {p0 z s d : ℕ} (hs : s ∈ Dset p0 z) (hd : d ∣ s) :
    d ∈ Dset p0 z := by
  rw [mem_Dset] at hs ⊢
  have hs0 : s ≠ 0 := by omega
  have hd0 : d ≠ 0 := fun h => hs0 (by rw [h] at hd; exact zero_dvd_iff.mp hd)
  refine ⟨Nat.pos_of_ne_zero hd0, (Nat.le_of_dvd (by omega) hd).trans hs.2.1,
    hs.2.2.1.squarefree_of_dvd hd, fun p hp => hs.2.2.2 p (Nat.primeFactors_mono hd hs0 hp)⟩

private lemma sqfree_coprime_div {s d : ℕ} (hs : Squarefree s) (hd : d ∣ s) :
    Nat.Coprime d (s / d) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ d := hpg.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ s / d := hpg.trans (Nat.gcd_dvd_right _ _)
  have hmul : p * p ∣ d * (s / d) := mul_dvd_mul hp1 hp2
  rw [Nat.mul_div_cancel' hd] at hmul
  exact hp.not_isUnit (hs p hmul)

private noncomputable def Sval (p0 z : ℕ) : ℝ :=
  ∑ s ∈ Dset p0 z, hFun s

private lemma Sval_pos {p0 z : ℕ} (hp0 : 4 ≤ p0) (hz : 1 ≤ z) : 0 < Sval p0 z := by
  unfold Sval
  have h1 : 1 ∈ Dset p0 z := one_mem_Dset hz
  have hnonneg : ∀ s ∈ Dset p0 z, 0 ≤ hFun s := fun s hs =>
    le_of_lt (hFun_pos fun p hp => lt_of_le_of_lt hp0 ((mem_Dset.mp hs).2.2.2 p hp))
  have hpos1 : (0 : ℝ) < hFun 1 := by unfold hFun; simp
  exact lt_of_lt_of_le hpos1 (Finset.single_le_sum hnonneg h1)

private noncomputable def lamFun (p0 z d : ℕ) : ℝ :=
  (1 / (Sval p0 z * gFun d)) *
    ∑ s ∈ (Dset p0 z).filter (d ∣ ·), muFun (s / d) * muFun s * hFun s

private lemma sum_lamFun_mul_gFun {p0 z s : ℕ} (hp0 : 4 ≤ p0) (hz : 1 ≤ z)
    (hs : s ∈ Dset p0 z) :
    ∑ d ∈ (Dset p0 z).filter (s ∣ ·), lamFun p0 z d * gFun d =
      muFun s * hFun s / Sval p0 z := by
  have hS : Sval p0 z ≠ 0 := ne_of_gt (Sval_pos hp0 hz)
  have hterm : ∀ d ∈ (Dset p0 z).filter (s ∣ ·),
      lamFun p0 z d * gFun d =
        (1 / Sval p0 z) * ∑ u ∈ (Dset p0 z).filter (d ∣ ·), muFun (u / d) * muFun u * hFun u := by
    intro d hd
    have hdD : d ∈ Dset p0 z := (Finset.mem_filter.mp hd).1
    have hg : gFun d ≠ 0 := ne_of_gt (gFun_pos (mem_Dset.mp hdD).1)
    unfold lamFun
    field_simp [hS, hg]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hswap :
      ∑ d ∈ (Dset p0 z).filter (s ∣ ·),
        ∑ u ∈ (Dset p0 z).filter (d ∣ ·), muFun (u / d) * muFun u * hFun u =
      ∑ u ∈ (Dset p0 z).filter (s ∣ ·),
        (muFun u * hFun u) * ∑ d ∈ (Dset p0 z).filter (fun d => s ∣ d ∧ d ∣ u), muFun (u / d) := by
    trans ∑ d ∈ Dset p0 z, ∑ u ∈ Dset p0 z,
        if s ∣ d ∧ d ∣ u then muFun (u / d) * muFun u * hFun u else 0
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hsd : s ∣ d
      · simp [hsd, Finset.sum_filter]
      · simp [hsd]
    · rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hsu : s ∣ u
      · rw [if_pos hsu, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hcond : s ∣ d ∧ d ∣ u
        · simp [hcond]; ring
        · simp [hcond]
      · rw [if_neg hsu]
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [if_neg]
        rintro ⟨hsd, hdu⟩
        exact hsu (hsd.trans hdu)
  rw [hswap]
  have hinner : ∀ u ∈ (Dset p0 z).filter (s ∣ ·),
      (muFun u * hFun u) * ∑ d ∈ (Dset p0 z).filter (fun d => s ∣ d ∧ d ∣ u), muFun (u / d) =
        if u = s then muFun s * hFun s else 0 := by
    intro u hu
    obtain ⟨huD, hsu⟩ := Finset.mem_filter.mp hu
    have hu_sq : Squarefree u := (mem_Dset.mp huD).2.2.1
    have hq_sq : Squarefree (u / s) := hu_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hsu)
    have hbij : ∑ d ∈ (Dset p0 z).filter (fun d => s ∣ d ∧ d ∣ u), muFun (u / d) =
        ∑ e ∈ (u / s).divisors, muFun e := by
      refine Finset.sum_nbij (fun d => u / d) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨_, hsd, hdu⟩ := Finset.mem_filter.mp hd
        rw [Nat.mem_divisors]
        refine ⟨?_, Nat.div_ne_zero_iff.mpr ⟨(mem_Dset.mp hs).1.ne', Nat.le_of_dvd (mem_Dset.mp huD).1 hsu⟩⟩
        obtain ⟨k, rfl⟩ := hsd
        obtain ⟨m, hm⟩ := hdu
        have hs0 : s ≠ 0 := (mem_Dset.mp hs).1.ne'
        have hk0 : k ≠ 0 := by
          intro hk0; rw [hk0, mul_zero, zero_mul] at hm; exact (mem_Dset.mp huD).1.ne' hm
        have hud : u / (s * k) = m := by
          rw [hm]; exact Nat.mul_div_cancel_left m (Nat.mul_pos (Nat.pos_of_ne_zero hs0) (Nat.pos_of_ne_zero hk0))
        have hus : u / s = k * m := by
          rw [hm, mul_assoc]; exact Nat.mul_div_cancel_left (k * m) (Nat.pos_of_ne_zero hs0)
        rw [hud, hus]
        exact dvd_mul_left m k
      · intro d1 hd1 d2 hd2 heq
        dsimp at heq
        obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hd1
        obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hd2
        have h1' := Nat.mul_div_cancel' h1
        have h2' := Nat.mul_div_cancel' h2
        have hu0 : u ≠ 0 := (mem_Dset.mp huD).1.ne'
        have hdiv0 : u / d2 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at h2'; exact hu0 h2'.symm
        rw [heq] at h1'
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hdiv0) (h1'.trans h2'.symm)
      · intro e he
        rw [Finset.mem_coe, Nat.mem_divisors] at he
        have he_dvd_u : e ∣ u := he.1.trans (Nat.div_dvd_of_dvd hsu)
        refine ⟨u / e, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨dvd_mem_Dset huD (Nat.div_dvd_of_dvd he_dvd_u), ?_, Nat.div_dvd_of_dvd he_dvd_u⟩
          obtain ⟨q, hq⟩ := he.1
          have hs0 : s ≠ 0 := (mem_Dset.mp hs).1.ne'
          have he0 : e ≠ 0 := fun h => he.2 (by rw [h] at he; exact zero_dvd_iff.mp he.1)
          have hu_eq : u = e * (s * q) := by
            have := Nat.mul_div_cancel' hsu
            rw [hq] at this
            linarith [this, mul_comm s e, mul_assoc s e q]
          have hdiv : u / e = s * q := by
            rw [hu_eq]; exact Nat.mul_div_cancel_left (s * q) (Nat.pos_of_ne_zero he0)
          rw [hdiv]
          exact dvd_mul_right s q
        · exact Nat.div_div_self he_dvd_u (mem_Dset.mp huD).1.ne'
      · intro _ _; rfl
    rw [hbij, sum_muFun_divisors hq_sq]
    have hiff : u / s = 1 ↔ u = s := by
      constructor
      · intro h1; have := Nat.mul_div_cancel' hsu; rw [h1, mul_one] at this; exact this.symm
      · intro heq; rw [heq]; exact Nat.div_self (mem_Dset.mp hs).1
    by_cases hus : u = s
    · rw [if_pos (hiff.mpr hus), if_pos hus, hus, mul_one]
    · rw [if_neg (mt hiff.mp hus), if_neg hus, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  have hs_mem : s ∈ (Dset p0 z).filter (s ∣ ·) := Finset.mem_filter.mpr ⟨hs, dvd_refl s⟩
  rw [Finset.sum_ite_eq' _ s, if_pos hs_mem]
  ring

private lemma lamFun_one {p0 z : ℕ} (hp0 : 4 ≤ p0) (hz : 1 ≤ z) :
    lamFun p0 z 1 = 1 := by
  have hS : Sval p0 z ≠ 0 := ne_of_gt (Sval_pos hp0 hz)
  have hg1 : gFun 1 = 1 := by unfold gFun; simp
  have hfilter : (Dset p0 z).filter (1 ∣ ·) = Dset p0 z := by
    ext s; simp
  unfold lamFun
  rw [hg1, mul_one, hfilter]
  have hterm : ∀ s ∈ Dset p0 z, muFun (s / 1) * muFun s * hFun s = hFun s := by
    intro s _
    rw [Nat.div_one, muFun_sq, one_mul]
  rw [Finset.sum_congr rfl hterm]
  change (1 / Sval p0 z) * Sval p0 z = 1
  field_simp [hS]

private lemma abs_lamFun_le_one {p0 z d : ℕ} (hp0 : 4 ≤ p0) (hz : 1 ≤ z)
    (hd : d ∈ Dset p0 z) : |lamFun p0 z d| ≤ 1 := by
  have hSpos : 0 < Sval p0 z := Sval_pos hp0 hz
  have hd_mem := mem_Dset.mp hd
  have hd_gt4 : ∀ p ∈ d.primeFactors, 4 < p := fun p hp => lt_of_le_of_lt hp0 (hd_mem.2.2.2 p hp)
  have hgpos : 0 < gFun d := gFun_pos hd_mem.1
  have hhpos : 0 < hFun d := hFun_pos hd_gt4
  let R : Finset ℕ := (Dset p0 z).filter (fun r => Nat.Coprime d r ∧ d * r ≤ z)
  have hsum_eq :
      ∑ s ∈ (Dset p0 z).filter (d ∣ ·), muFun (s / d) * muFun s * hFun s =
        muFun d * hFun d * ∑ r ∈ R, hFun r := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun s => s / d) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsD, hds⟩ := Finset.mem_filter.mp hs
      have hcop : Nat.Coprime d (s / d) := sqfree_coprime_div (mem_Dset.mp hsD).2.2.1 hds
      refine Finset.mem_filter.mpr ⟨dvd_mem_Dset hsD (Nat.div_dvd_of_dvd hds), hcop, ?_⟩
      rw [Nat.mul_div_cancel' hds]
      exact (mem_Dset.mp hsD).2.1
    · intro s1 hs1 s2 hs2 heq
      dsimp at heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hs1).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hs2).2
      rw [← h1, ← h2, heq]
    · intro r hr
      obtain ⟨hrD, hcop, hle⟩ := Finset.mem_filter.mp hr
      have hr_mem := mem_Dset.mp hrD
      refine ⟨d * r, ?_, Nat.mul_div_cancel_left r hd_mem.1⟩
      refine Finset.mem_filter.mpr ⟨?_, dvd_mul_right d r⟩
      rw [mem_Dset]
      refine ⟨Nat.mul_pos hd_mem.1 hr_mem.1, hle,
        (Nat.squarefree_mul hcop).mpr ⟨hd_mem.2.2.1, hr_mem.2.2.1⟩, ?_⟩
      intro p hp
      rw [Nat.primeFactors_mul hd_mem.1.ne' hr_mem.1.ne', Finset.mem_union] at hp
      rcases hp with h | h
      · exact hd_mem.2.2.2 p h
      · exact hr_mem.2.2.2 p h
    · intro s hs
      obtain ⟨hsD, hds⟩ := Finset.mem_filter.mp hs
      have hs_mem := mem_Dset.mp hsD
      have hcop : Nat.Coprime d (s / d) := sqfree_coprime_div hs_mem.2.2.1 hds
      have hrd0 : s / d ≠ 0 := by
        intro h0; have := Nat.mul_div_cancel' hds; rw [h0, mul_zero] at this; exact hs_mem.1.ne' this.symm
      have hs_eq : s = d * (s / d) := (Nat.mul_div_cancel' hds).symm
      conv_lhs => rw [hs_eq]
      rw [Nat.mul_div_cancel_left (s / d) hd_mem.1,
        muFun_mul_coprime hd_mem.1.ne' hrd0 hcop, hFun_mul_coprime hd_mem.1.ne' hrd0 hcop]
      have hmsq : muFun (s / d) * (muFun d * muFun (s / d)) = muFun d := by
        calc muFun (s / d) * (muFun d * muFun (s / d))
            = muFun d * (muFun (s / d) * muFun (s / d)) := by ring
          _ = muFun d * 1 := by rw [muFun_sq]
          _ = muFun d := mul_one _
      calc muFun (s / d) * (muFun d * muFun (s / d)) * (hFun d * hFun (s / d))
          = muFun d * (hFun d * hFun (s / d)) := by rw [hmsq]
        _ = muFun d * hFun d * hFun (s / d) := by ring
  have hlam : lamFun p0 z d = muFun d * ((hFun d / gFun d) * (∑ r ∈ R, hFun r) / Sval p0 z) := by
    unfold lamFun
    rw [hsum_eq]
    ring
  rw [hlam, abs_mul]
  have habs_mu : |muFun d| = 1 := by
    unfold muFun
    rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [habs_mu, one_mul]
  have hR_nonneg : 0 ≤ ∑ r ∈ R, hFun r := Finset.sum_nonneg fun r hr =>
    le_of_lt (hFun_pos fun p hp => lt_of_le_of_lt hp0 ((mem_Dset.mp (Finset.mem_filter.mp hr).1).2.2.2 p hp))
  have hfrac_nonneg : 0 ≤ (hFun d / gFun d) * (∑ r ∈ R, hFun r) / Sval p0 z := by positivity
  rw [abs_of_nonneg hfrac_nonneg, div_le_one hSpos]
  rw [hFun_div_gFun_eq_sum_hFun hd_mem.2.2.1 hd_gt4, Finset.sum_mul_sum, ← Finset.sum_product']
  have hprod_le : ∑ p ∈ d.divisors ×ˢ R, hFun p.1 * hFun p.2 ≤ ∑ m ∈ Dset p0 z, hFun m := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(d.divisors ×ˢ R) := by
      rintro ⟨e1, r1⟩ h1 ⟨e2, r2⟩ h2 heq
      dsimp at heq
      rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at h1 h2
      have he1 : Nat.gcd (e1 * r1) d = e1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel e1 h1.2.2.1.symm, Nat.gcd_eq_left h1.1.1]
      have he2 : Nat.gcd (e2 * r2) d = e2 := by
        rw [Nat.Coprime.gcd_mul_right_cancel e2 h2.2.2.1.symm, Nat.gcd_eq_left h2.1.1]
      have hee : e1 = e2 := by rw [← he1, heq, he2]
      have he1_pos : 0 < e1 := Nat.pos_of_ne_zero fun h0 => h1.1.2 (by rw [h0] at h1; exact zero_dvd_iff.mp h1.1.1)
      have hrr : r1 = r2 := Nat.eq_of_mul_eq_mul_left he1_pos (by rwa [← hee] at heq)
      exact Prod.ext hee hrr
    have hmul_eq : ∑ p ∈ d.divisors ×ˢ R, hFun p.1 * hFun p.2 =
        ∑ m ∈ (d.divisors ×ˢ R).image (fun p => p.1 * p.2), hFun m := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hp
      have hp1_ne : p.1 ≠ 0 := fun h0 => hp.1.2 (by rw [h0] at hp; exact zero_dvd_iff.mp hp.1.1)
      have hp2_ne : p.2 ≠ 0 := (mem_Dset.mp hp.2.1).1.ne'
      have hcop : Nat.Coprime p.1 p.2 := hp.2.2.1.coprime_dvd_left hp.1.1
      exact (hFun_mul_coprime hp1_ne hp2_ne hcop).symm
    rw [hmul_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro m hm
      obtain ⟨⟨e, r⟩, her, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at her
      have heD : e ∈ Dset p0 z := dvd_mem_Dset hd her.1.1
      have he_mem := mem_Dset.mp heD
      have hr_mem := mem_Dset.mp her.2.1
      have hcop : Nat.Coprime e r := her.2.2.1.coprime_dvd_left her.1.1
      rw [mem_Dset]
      refine ⟨Nat.mul_pos he_mem.1 hr_mem.1,
        (Nat.mul_le_mul_right r (Nat.le_of_dvd hd_mem.1 her.1.1)).trans her.2.2.2,
        (Nat.squarefree_mul hcop).mpr ⟨he_mem.2.2.1, hr_mem.2.2.1⟩, ?_⟩
      intro p hp
      rw [Nat.primeFactors_mul he_mem.1.ne' hr_mem.1.ne', Finset.mem_union] at hp
      rcases hp with h | h
      · exact he_mem.2.2.2 p h
      · exact hr_mem.2.2.2 p h
    · intro s hs _
      exact le_of_lt (hFun_pos fun p hp => lt_of_le_of_lt hp0 ((mem_Dset.mp hs).2.2.2 p hp))
  exact hprod_le

private lemma selberg_main_sum {p0 z : ℕ} (hp0 : 4 ≤ p0) (hz : 1 ≤ z) :
    ∑ d1 ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z,
      lamFun p0 z d1 * lamFun p0 z d2 * gFun (Nat.lcm d1 d2) = 1 / Sval p0 z := by
  have hS : Sval p0 z ≠ 0 := ne_of_gt (Sval_pos hp0 hz)
  have h1 : ∀ d1 ∈ Dset p0 z, ∀ d2 ∈ Dset p0 z,
      lamFun p0 z d1 * lamFun p0 z d2 * gFun (Nat.lcm d1 d2) =
        ∑ s ∈ (Dset p0 z).filter (fun s => s ∣ d1 ∧ s ∣ d2),
          (hFun s)⁻¹ * (lamFun p0 z d1 * gFun d1) * (lamFun p0 z d2 * gFun d2) := by
    intro d1 hd1 d2 hd2
    have h1m := mem_Dset.mp hd1
    have h2m := mem_Dset.mp hd2
    rw [gFun_lcm h1m.2.2.1 h2m.2.2.1]
    have hgcd_dvd : Nat.gcd d1 d2 ∣ d1 := Nat.gcd_dvd_left d1 d2
    have hgcdD : Nat.gcd d1 d2 ∈ Dset p0 z := dvd_mem_Dset hd1 hgcd_dvd
    have hgcd_sq : Squarefree (Nat.gcd d1 d2) := (mem_Dset.mp hgcdD).2.2.1
    have hgcd_gt4 : ∀ p ∈ (Nat.gcd d1 d2).primeFactors, 4 < p :=
      fun p hp => lt_of_le_of_lt hp0 ((mem_Dset.mp hgcdD).2.2.2 p hp)
    have hdiv_eq : (Dset p0 z).filter (fun s => s ∣ d1 ∧ s ∣ d2) = (Nat.gcd d1 d2).divisors := by
      ext s
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, hsd1, hsd2⟩
        exact ⟨⟨hsd1, hsd2⟩, (mem_Dset.mp hgcdD).1.ne'⟩
      · rintro ⟨⟨hsd1, hsd2⟩, _⟩
        exact ⟨dvd_mem_Dset hd1 hsd1, hsd1, hsd2⟩
    rw [hdiv_eq, ← Finset.sum_mul, ← Finset.sum_mul, ← inv_gFun_eq_sum_inv_hFun hgcd_sq hgcd_gt4]
    ring
  calc ∑ d1 ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z,
          lamFun p0 z d1 * lamFun p0 z d2 * gFun (Nat.lcm d1 d2)
      = ∑ d1 ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z,
          ∑ s ∈ (Dset p0 z).filter (fun s => s ∣ d1 ∧ s ∣ d2),
            (hFun s)⁻¹ * (lamFun p0 z d1 * gFun d1) * (lamFun p0 z d2 * gFun d2) := by
        refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => h1 d1 hd1 d2 hd2
    _ = ∑ s ∈ Dset p0 z, (hFun s)⁻¹ *
          (∑ d ∈ (Dset p0 z).filter (s ∣ ·), lamFun p0 z d * gFun d) ^ 2 := by
        trans ∑ d1 ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z, ∑ s ∈ Dset p0 z,
            if s ∣ d1 ∧ s ∣ d2 then
              (hFun s)⁻¹ * (lamFun p0 z d1 * gFun d1) * (lamFun p0 z d2 * gFun d2)
            else 0
        · refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => Finset.sum_filter _ _
        · trans ∑ d1 ∈ Dset p0 z, ∑ s ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z,
              if s ∣ d1 ∧ s ∣ d2 then
                (hFun s)⁻¹ * (lamFun p0 z d1 * gFun d1) * (lamFun p0 z d2 * gFun d2)
              else 0
          · refine Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d1 _ => ?_
            by_cases h1d : s ∣ d1
            · rw [if_pos h1d, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d2 _ => ?_
              by_cases h2d : s ∣ d2 <;> simp [h1d, h2d] <;> ring
            · rw [if_neg h1d]
              simp [h1d]
    _ = ∑ s ∈ Dset p0 z, hFun s / (Sval p0 z) ^ 2 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [sum_lamFun_mul_gFun hp0 hz hs]
        have hh : hFun s ≠ 0 := ne_of_gt (hFun_pos fun p hp => lt_of_le_of_lt hp0 ((mem_Dset.mp hs).2.2.2 p hp))
        have hmsq : (muFun s) ^ 2 = 1 := by rw [sq, muFun_sq]
        calc (hFun s)⁻¹ * (muFun s * hFun s / Sval p0 z) ^ 2
            = (muFun s) ^ 2 * hFun s / (Sval p0 z) ^ 2 := by field_simp [hh, hS]
          _ = hFun s / (Sval p0 z) ^ 2 := by rw [hmsq, one_mul]
    _ = 1 / Sval p0 z := by
        rw [← Finset.sum_div]
        change Sval p0 z / (Sval p0 z) ^ 2 = 1 / Sval p0 z
        field_simp [hS]


private def poly4 (k j x : ℕ) : ℕ :=
  (x + 2) * (2 * x + 1) * (2 * x + 1 + k) * (2 * x + 1 + j)

private lemma poly4_mod_eq (k j x y m : ℕ) (h : x % m = y % m) :
    poly4 k j x % m = poly4 k j y % m := by
  have hm : x ≡ y [MOD m] := h
  unfold poly4
  exact (((hm.add_right 2).mul ((hm.mul_left 2).add_right 1)).mul
    (((hm.mul_left 2).add_right 1).add_right k)).mul
    (((hm.mul_left 2).add_right 1).add_right j)

private lemma zmod_nat_ne_zero_of_pos_lt {p a : ℕ} [Fact p.Prime] (h1 : 0 < a) (h2 : a < p) :
    (a : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h
  exact absurd (Nat.le_of_dvd h1 hd) (not_le.mpr h2)

private lemma roots_prime_card {k j p : ℕ} (hk : Even k) (hj : Even j)
    (hj0 : 0 < j) (hjk : j < k) (hp : p.Prime) (hpk : k + 4 < p) :
    ((Finset.range p).filter (fun x => p ∣ poly4 k j x)).card = 4 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hj2 : 2 ≤ j := by rcases hj with ⟨t, rfl⟩; omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have := zmod_nat_ne_zero_of_pos_lt (p := p) (a := 2) (by omega) (by omega)
    simpa using this
  let r1 : ZMod p := -(2 : ZMod p)
  let r2 : ZMod p := -(1 : ZMod p) * (2 : ZMod p)⁻¹
  let r3 : ZMod p := -((1 + k : ℕ) : ZMod p) * (2 : ZMod p)⁻¹
  let r4 : ZMod p := -((1 + j : ℕ) : ZMod p) * (2 : ZMod p)⁻¹
  have h2mul : ∀ (c : ZMod p), (2 : ZMod p) * (-c * (2 : ZMod p)⁻¹) = -c := by
    intro c; rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have h12 : r1 ≠ r2 := by
    intro h
    have h' : (2 : ZMod p) * r1 = (2 : ZMod p) * r2 := congrArg ((2 : ZMod p) * ·) h
    simp only [r1, r2, h2mul] at h'
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast; linear_combination -h'
    exact zmod_nat_ne_zero_of_pos_lt (p := p) (a := 3) (by omega) (by omega) h3
  have h13 : r1 ≠ r3 := by
    intro h
    have h' : (2 : ZMod p) * r1 = (2 : ZMod p) * r3 := congrArg ((2 : ZMod p) * ·) h
    simp only [r1, r3, h2mul] at h'
    rcases hk with ⟨m, rfl⟩
    have hm2 : 2 ≤ m := by omega
    have hdiff : ((2 * m - 3 : ℕ) : ZMod p) = 0 := by
      have hcast : ((2 * m - 3 : ℕ) : ZMod p) = ((1 + (m + m) : ℕ) : ZMod p) - 4 := by
        have : (2 * m - 3) + 4 = 1 + (m + m) := by omega
        have hc : (((2 * m - 3) + 4 : ℕ) : ZMod p) = ((1 + (m + m) : ℕ) : ZMod p) := by rw [this]
        push_cast at hc ⊢
        linear_combination hc
      rw [hcast]
      linear_combination h'
    exact zmod_nat_ne_zero_of_pos_lt (p := p) (a := 2 * m - 3) (by omega) (by omega) hdiff
  have h14 : r1 ≠ r4 := by
    intro h
    have h' : (2 : ZMod p) * r1 = (2 : ZMod p) * r4 := congrArg ((2 : ZMod p) * ·) h
    simp only [r1, r4, h2mul] at h'
    rcases hj with ⟨m, rfl⟩
    by_cases hm1 : m = 1
    · subst hm1
      have h1 : ((1 : ℕ) : ZMod p) = 0 := by
        push_cast at h' ⊢; linear_combination -h'
      exact zmod_nat_ne_zero_of_pos_lt (p := p) (a := 1) (by omega) (by omega) h1
    · have hm2 : 2 ≤ m := by omega
      have hdiff : ((2 * m - 3 : ℕ) : ZMod p) = 0 := by
        have hcast : ((2 * m - 3 : ℕ) : ZMod p) = ((1 + (m + m) : ℕ) : ZMod p) - 4 := by
          have : (2 * m - 3) + 4 = 1 + (m + m) := by omega
          have hc : (((2 * m - 3) + 4 : ℕ) : ZMod p) = ((1 + (m + m) : ℕ) : ZMod p) := by rw [this]
          push_cast at hc ⊢
          linear_combination hc
        rw [hcast]
        linear_combination h'
      exact zmod_nat_ne_zero_of_pos_lt (p := p) (a := 2 * m - 3) (by omega) (by omega) hdiff
  have h23 : r2 ≠ r3 := by
    intro h
    have h' : (2 : ZMod p) * r2 = (2 : ZMod p) * r3 := congrArg ((2 : ZMod p) * ·) h
    simp only [r2, r3, h2mul] at h'
    have hk0 : (k : ZMod p) = 0 := by push_cast at h'; linear_combination h'
    exact zmod_nat_ne_zero_of_pos_lt (p := p) (a := k) (by omega) (by omega) hk0
  have h24 : r2 ≠ r4 := by
    intro h
    have h' : (2 : ZMod p) * r2 = (2 : ZMod p) * r4 := congrArg ((2 : ZMod p) * ·) h
    simp only [r2, r4, h2mul] at h'
    have hj0' : (j : ZMod p) = 0 := by push_cast at h'; linear_combination h'
    exact zmod_nat_ne_zero_of_pos_lt (p := p) (a := j) (by omega) (by omega) hj0'
  have h34 : r3 ≠ r4 := by
    intro h
    have h' : (2 : ZMod p) * r3 = (2 : ZMod p) * r4 := congrArg ((2 : ZMod p) * ·) h
    simp only [r3, r4, h2mul] at h'
    have hkj : ((k - j : ℕ) : ZMod p) = 0 := by
      have : (k - j) + j = k := by omega
      have hc : (((k - j) + j : ℕ) : ZMod p) = (k : ZMod p) := by rw [this]
      push_cast at hc h' ⊢
      linear_combination hc - h'
    exact zmod_nat_ne_zero_of_pos_lt (p := p) (a := k - j) (by omega) (by omega) hkj
  have hcard_set : ({r1, r2, r3, r4} : Finset (ZMod p)).card = 4 := by
    simp [h12, h13, h14, h23, h24, h34]
  rw [← hcard_set]
  refine Finset.card_nbij (fun x => (x : ZMod p)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hpd⟩ := Finset.mem_filter.mp hx
    have hz : ((poly4 k j x : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpd
    unfold poly4 at hz
    push_cast at hz
    simp only [mul_eq_zero] at hz
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rcases hz with ((h | h) | h) | h
    · left; linear_combination h
    · right; left
      have : (2 : ZMod p) * (x : ZMod p) = -1 := by linear_combination h
      calc (x : ZMod p) = (2 : ZMod p) * (x : ZMod p) * (2 : ZMod p)⁻¹ := by
            rw [mul_comm (2 : ZMod p), mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
        _ = r2 := by rw [this]
    · right; right; left
      have : (2 : ZMod p) * (x : ZMod p) = -((1 + k : ℕ) : ZMod p) := by
        push_cast; linear_combination h
      calc (x : ZMod p) = (2 : ZMod p) * (x : ZMod p) * (2 : ZMod p)⁻¹ := by
            rw [mul_comm (2 : ZMod p), mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
        _ = r3 := by rw [this]
    · right; right; right
      have : (2 : ZMod p) * (x : ZMod p) = -((1 + j : ℕ) : ZMod p) := by
        push_cast; linear_combination h
      calc (x : ZMod p) = (2 : ZMod p) * (x : ZMod p) * (2 : ZMod p)⁻¹ := by
            rw [mul_comm (2 : ZMod p), mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
        _ = r4 := by rw [this]
  · intro x1 hx1 x2 hx2 heq
    rw [Finset.mem_coe] at hx1 hx2
    have h1lt : x1 < p := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
    have h2lt : x2 < p := Finset.mem_range.mp (Finset.mem_filter.mp hx2).1
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv
  · intro r hr
    refine ⟨r.val, ?_, ZMod.natCast_zmod_val r⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.val_lt, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    unfold poly4
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [r1]
    · have : (2 : ZMod p) * r2 + 1 = 0 := by dsimp [r2]; rw [h2mul]; ring
      simp [this]
    · have : (2 : ZMod p) * r3 + 1 + (k : ZMod p) = 0 := by
        dsimp [r3]; rw [h2mul]; push_cast; ring
      simp [this]
    · have : (2 : ZMod p) * r4 + 1 + (j : ZMod p) = 0 := by
        dsimp [r4]; rw [h2mul]; push_cast; ring
      simp [this]

private lemma roots_mul_coprime {k j a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ((Finset.range (a * b)).filter (fun x => a * b ∣ poly4 k j x)).card =
      ((Finset.range a).filter (fun x => a ∣ poly4 k j x)).card *
      ((Finset.range b).filter (fun x => b ∣ poly4 k j x)).card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij (fun x => (x % a, x % b)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hxd⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_coe, Finset.mem_product]
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x ha), ?_⟩
      rw [Nat.dvd_iff_mod_eq_zero, ← poly4_mod_eq k j x (x % a) a (Nat.mod_mod x a).symm,
        ← Nat.dvd_iff_mod_eq_zero]
      exact (dvd_mul_right a b).trans hxd
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hb), ?_⟩
      rw [Nat.dvd_iff_mod_eq_zero, ← poly4_mod_eq k j x (x % b) b (Nat.mod_mod x b).symm,
        ← Nat.dvd_iff_mod_eq_zero]
      exact (dvd_mul_left b a).trans hxd
  · intro x1 hx1 x2 hx2 heq
    dsimp at heq
    rw [Finset.mem_coe] at hx1 hx2
    have h1lt : x1 < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
    have h2lt : x2 < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hx2).1
    have hma : x1 ≡ x2 [MOD a] := congrArg Prod.fst heq
    have hmb : x1 ≡ x2 [MOD b] := congrArg Prod.snd heq
    have hmab : x1 ≡ x2 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨hma, hmb⟩
    change x1 % (a * b) = x2 % (a * b) at hmab
    rwa [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmab
  · rintro ⟨u, v⟩ huv
    rw [Finset.mem_coe, Finset.mem_product] at huv
    obtain ⟨hu_lt, hud⟩ := Finset.mem_filter.mp huv.1
    obtain ⟨hv_lt, hvd⟩ := Finset.mem_filter.mp huv.2
    rw [Finset.mem_range] at hu_lt hv_lt
    let cr := Nat.chineseRemainder hab u v
    let x := cr.val % (a * b)
    have hxa : x % a = u := by
      have h1 : x % a = cr.val % a := Nat.mod_mod_of_dvd cr.val (dvd_mul_right a b)
      have h2 : cr.val % a = u % a := cr.property.1
      rw [h1, h2, Nat.mod_eq_of_lt hu_lt]
    have hxb : x % b = v := by
      have h1 : x % b = cr.val % b := Nat.mod_mod_of_dvd cr.val (dvd_mul_left b a)
      have h2 : cr.val % b = v % b := cr.property.2
      rw [h1, h2, Nat.mod_eq_of_lt hv_lt]
    refine ⟨x, ?_, Prod.ext hxa hxb⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos ha hb)), ?_⟩
    apply hab.mul_dvd_of_dvd_of_dvd
    · rw [Nat.dvd_iff_mod_eq_zero, poly4_mod_eq k j x u a (hxa.trans (Nat.mod_eq_of_lt hu_lt).symm),
        ← Nat.dvd_iff_mod_eq_zero]
      exact hud
    · rw [Nat.dvd_iff_mod_eq_zero, poly4_mod_eq k j x v b (hxb.trans (Nat.mod_eq_of_lt hv_lt).symm),
        ← Nat.dvd_iff_mod_eq_zero]
      exact hvd

private lemma roots_sqfree_card {k j : ℕ} (hk : Even k) (hj : Even j)
    (hj0 : 0 < j) (hjk : j < k) :
    ∀ m : ℕ, Squarefree m → (∀ p ∈ m.primeFactors, k + 4 < p) →
      ((Finset.range m).filter (fun x => m ∣ poly4 k j x)).card = 4 ^ m.primeFactors.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hsq hgt
    have hm0 : 0 < m := Nat.pos_of_ne_zero hsq.ne_zero
    by_cases hm1 : m = 1
    · subst hm1; simp
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0.ne'⟩
      have hpk : k + 4 < p := hgt p hp_mem
      have hcop : Nat.Coprime p (m / p) := sqfree_coprime_div hsq hpm
      have hq_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm0 hpm) hp.pos
      have hq_lt : m / p < m := Nat.div_lt_self hm0 hp.one_lt
      have hq_sq : Squarefree (m / p) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpm)
      have hq_gt : ∀ q ∈ (m / p).primeFactors, k + 4 < q := fun q hq =>
        hgt q (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpm) hm0.ne' hq)
      have hm_eq : m = p * (m / p) := (Nat.mul_div_cancel' hpm).symm
      conv_lhs => rw [hm_eq]
      rw [roots_mul_coprime hp.pos hq_pos hcop,
        roots_prime_card hk hj hj0 hjk hp hpk,
        ih (m / p) hq_lt hq_sq hq_gt]
      conv_rhs => rw [hm_eq]
      rw [Nat.primeFactors_mul hp.ne_zero hq_pos.ne',
        Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
        hp.primeFactors, Finset.card_singleton, pow_add, pow_one]

private lemma residue_count_Ioc (N m a : ℕ) (hm : 0 < m) (ha : a < m) :
    N / m ≤ ((Finset.Ioc N (2 * N)).filter (fun x => x % m = a)).card ∧
    ((Finset.Ioc N (2 * N)).filter (fun x => x % m = a)).card ≤ N / m + 1 := by
  let q := N / m
  let r := N % m
  have hN : N = q * m + r := by
    have := Nat.div_add_mod N m
    rw [mul_comm] at this
    exact this.symm
  let s := (a + m - (N + 1) % m) % m
  have hs_lt : s < m := Nat.mod_lt _ hm
  have hs_mod : (N + 1 + s) % m = a := by
    have h1 : (N + 1) % m < m := Nat.mod_lt _ hm
    have h2 : (N + 1) % m + (a + m - (N + 1) % m) = a + m := by omega
    calc (N + 1 + s) % m
        = ((N + 1) % m + s % m) % m := Nat.add_mod (N + 1) s m
      _ = ((N + 1) % m + (a + m - (N + 1) % m) % m) % m := by rw [Nat.mod_mod]
      _ = ((N + 1) % m + (a + m - (N + 1) % m)) % m := by rw [Nat.add_mod_mod]
      _ = (a + m) % m := by rw [h2]
      _ = a := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  constructor
  · have hinj : Function.Injective (fun i : ℕ => N + 1 + s + i * m) := by
      intro i1 i2 h
      dsimp at h
      have : i1 * m = i2 * m := by omega
      exact Nat.eq_of_mul_eq_mul_right hm this
    have hsub : (Finset.range q).image (fun i => N + 1 + s + i * m) ⊆
        (Finset.Ioc N (2 * N)).filter (fun x => x % m = a) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, ?_⟩
      · have : (i + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
        nlinarith
      · rw [Nat.add_mul_mod_self_right, hs_mod]
    calc q = ((Finset.range q).image (fun i => N + 1 + s + i * m)).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      _ ≤ ((Finset.Ioc N (2 * N)).filter (fun x => x % m = a)).card := Finset.card_le_card hsub
  · have hsub : (Finset.Ioc N (2 * N)).filter (fun x => x % m = a) ⊆
        (Finset.range (q + 1)).image (fun i => N + 1 + s + i * m) := by
      intro x hx
      obtain ⟨hxI, hxmod⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_Ioc] at hxI
      have hle : N + 1 + s ≤ x := by
        by_contra hlt
        push_neg at hlt
        have hdiff_pos : 0 < N + 1 + s - x := by omega
        have hdiff_lt : N + 1 + s - x < m := by omega
        have hmod_eq : (N + 1 + s) % m = x % m := hs_mod.trans hxmod.symm
        have hadd : x + (N + 1 + s - x) = N + 1 + s := by omega
        have h1 : (x % m + (N + 1 + s - x)) % m = x % m := by
          rw [Nat.mod_add_mod, hadd, hmod_eq]
        have hxm : x % m < m := Nat.mod_lt _ hm
        by_cases hsum : x % m + (N + 1 + s - x) < m
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hdvd : m ∣ (x - (N + 1 + s)) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have hmod_eq : x % m = (N + 1 + s) % m := hxmod.trans hs_mod.symm
        have hadd : (N + 1 + s) + (x - (N + 1 + s)) = x := by omega
        have h1 : (x % m + (x - (N + 1 + s)) % m) % m = x % m := by
          rw [hmod_eq, ← Nat.add_mod, hadd, hmod_eq]
        have hxm : x % m < m := Nat.mod_lt _ hm
        have hrem : (x - (N + 1 + s)) % m < m := Nat.mod_lt _ hm
        by_contra hne
        by_cases hsum : x % m + (x - (N + 1 + s)) % m < m
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      let i := (x - (N + 1 + s)) / m
      have hi_eq : N + 1 + s + i * m = x := by
        have hmul : i * m = x - (N + 1 + s) := Nat.div_mul_cancel hdvd
        omega
      have hi_lt : i < q + 1 := by
        have hr_lt : r < m := Nat.mod_lt N hm
        have hbound : i * m < (q + 1) * m := by nlinarith
        exact Nat.lt_of_mul_lt_mul_right hbound
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt, hi_eq⟩
    calc ((Finset.Ioc N (2 * N)).filter (fun x => x % m = a)).card
        ≤ ((Finset.range (q + 1)).image (fun i => N + 1 + s + i * m)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (q + 1)).card := Finset.card_image_le
      _ = q + 1 := Finset.card_range _

private lemma interval_count_error {k j N m : ℕ} (hk : Even k) (hj : Even j)
    (hj0 : 0 < j) (hjk : j < k) (hsq : Squarefree m) (hgt : ∀ p ∈ m.primeFactors, k + 4 < p) :
    |(((Finset.Ioc N (2 * N)).filter (fun x => m ∣ poly4 k j x)).card : ℝ) -
      (N : ℝ) * gFun m| ≤ (4 : ℝ) ^ m.primeFactors.card := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero hsq.ne_zero
  let R := (Finset.range m).filter (fun a => m ∣ poly4 k j a)
  have hR_card : R.card = 4 ^ m.primeFactors.card := roots_sqfree_card hk hj hj0 hjk m hsq hgt
  have hpart : ((Finset.Ioc N (2 * N)).filter (fun x => m ∣ poly4 k j x)).card =
      ∑ a ∈ R, ((Finset.Ioc N (2 * N)).filter (fun x => x % m = a)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, R, Finset.mem_range]
      constructor
      · rintro ⟨hxI, hxd⟩
        refine ⟨x % m, ⟨Nat.mod_lt x hm0, ?_⟩, hxI, rfl⟩
        rw [Nat.dvd_iff_mod_eq_zero, ← poly4_mod_eq k j x (x % m) m (Nat.mod_mod x m).symm,
          ← Nat.dvd_iff_mod_eq_zero]
        exact hxd
      · rintro ⟨a, ⟨ha_lt, had⟩, hxI, hxmod⟩
        refine ⟨hxI, ?_⟩
        rw [Nat.dvd_iff_mod_eq_zero,
          poly4_mod_eq k j x a m (hxmod.trans (Nat.mod_eq_of_lt ha_lt).symm),
          ← Nat.dvd_iff_mod_eq_zero]
        exact had
    · intro a1 _ a2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hlo : R.card * (N / m) ≤
      ((Finset.Ioc N (2 * N)).filter (fun x => m ∣ poly4 k j x)).card := by
    rw [hpart]
    calc R.card * (N / m) = ∑ _a ∈ R, (N / m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ R, ((Finset.Ioc N (2 * N)).filter (fun x => x % m = a)).card :=
          Finset.sum_le_sum fun a ha => (residue_count_Ioc N m a hm0 (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)).1
  have hhi : ((Finset.Ioc N (2 * N)).filter (fun x => m ∣ poly4 k j x)).card ≤
      R.card * (N / m + 1) := by
    rw [hpart]
    calc ∑ a ∈ R, ((Finset.Ioc N (2 * N)).filter (fun x => x % m = a)).card
        ≤ ∑ _a ∈ R, (N / m + 1) :=
          Finset.sum_le_sum fun a ha => (residue_count_Ioc N m a hm0 (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)).2
      _ = R.card * (N / m + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hloR : (R.card : ℝ) * ((N / m : ℕ) : ℝ) ≤
      (((Finset.Ioc N (2 * N)).filter (fun x => m ∣ poly4 k j x)).card : ℝ) := by exact_mod_cast hlo
  have hhiR : (((Finset.Ioc N (2 * N)).filter (fun x => m ∣ poly4 k j x)).card : ℝ) ≤
      (R.card : ℝ) * (((N / m : ℕ) : ℝ) + 1) := by exact_mod_cast hhi
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hdiv_lo : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hmR]
    exact_mod_cast Nat.div_mul_le_self N m
  have hdiv_hi : (N : ℝ) / (m : ℝ) ≤ ((N / m : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hmR]
    have : N ≤ (N / m + 1) * m := by
      have := Nat.div_add_mod N m
      have := Nat.mod_lt N hm0
      nlinarith
    exact_mod_cast this
  have hNg : (N : ℝ) * gFun m = (R.card : ℝ) * ((N : ℝ) / (m : ℝ)) := by
    unfold gFun
    rw [hR_card]
    push_cast
    ring
  have hRcast : (R.card : ℝ) = (4 : ℝ) ^ m.primeFactors.card := by
    rw [hR_card]; push_cast; rfl
  rw [hNg, ← hRcast, abs_le]
  have hR_nonneg : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
  constructor <;> nlinarith

private lemma four_pow_le_self {m : ℕ} (hm : Squarefree m) (hgt : ∀ p ∈ m.primeFactors, 4 < p) :
    4 ^ m.primeFactors.card ≤ m := by
  calc 4 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 4 := (Finset.prod_const 4).symm
    _ ≤ ∏ p ∈ m.primeFactors, p := Finset.prod_le_prod' fun p hp => le_of_lt (hgt p hp)
    _ = m := sqfree_prod_primeFactors hm


private lemma geom_fourth_sub_one_le {p L : ℕ} (hp : 4 < p) :
    (∑ e ∈ Finset.range (L + 1), (1 / (p : ℝ)) ^ e) ^ 4 - 1 ≤
      (4 : ℝ) / ((p : ℝ) - 4) := by
  have hpR : (4 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have h1m : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    rw [sub_pos, div_lt_one hp0]; linarith
  have h1m4 : (0 : ℝ) < 1 - 4 / (p : ℝ) := by
    rw [sub_pos, div_lt_one hp0]; exact hpR
  have hgeom : ∑ e ∈ Finset.range (L + 1), (1 / (p : ℝ)) ^ e ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    rw [geom_sum_eq (ne_of_lt (by rw [div_lt_one hp0]; linarith))]
    have hnum : 1 - (1 / (p : ℝ)) ^ (L + 1) ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (L + 1) := by positivity
      linarith
    have hneg : ((1 / (p : ℝ)) ^ (L + 1) - 1) / (1 / (p : ℝ) - 1) =
        (1 - (1 / (p : ℝ)) ^ (L + 1)) / (1 - 1 / (p : ℝ)) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [hneg, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hnum (le_of_lt h1m)
  have hsum_nonneg : 0 ≤ ∑ e ∈ Finset.range (L + 1), (1 / (p : ℝ)) ^ e :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hpow4 : (∑ e ∈ Finset.range (L + 1), (1 / (p : ℝ)) ^ e) ^ 4 ≤
      ((1 - 1 / (p : ℝ))⁻¹) ^ 4 :=
    pow_le_pow_left₀ hsum_nonneg hgeom 4
  have hbern : 1 - 4 / (p : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ 4 := by
    set x : ℝ := 1 / (p : ℝ)
    have hx0 : 0 < x := by positivity
    have hx1 : x < 1 := by rw [div_lt_one hp0]; linarith
    have hdiff : (1 - x) ^ 4 - (1 - 4 * x) = x ^ 2 * (6 - 4 * x + x ^ 2) := by ring
    have hquad : 0 ≤ 6 - 4 * x + x ^ 2 := by nlinarith
    have hge : 0 ≤ x ^ 2 * (6 - 4 * x + x ^ 2) := mul_nonneg (sq_nonneg x) hquad
    have h4x : 4 / (p : ℝ) = 4 * x := by simp [x]; ring
    linarith
  have hinv_le : ((1 - 1 / (p : ℝ))⁻¹) ^ 4 ≤ (1 - 4 / (p : ℝ))⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ h1m4 hbern
  have hfrac : (1 - 4 / (p : ℝ))⁻¹ - 1 = (4 : ℝ) / ((p : ℝ) - 4) := by
    have hsub : (p : ℝ) - 4 ≠ 0 := by linarith
    field_simp [ne_of_gt hp0, hsub]
    ring
  linarith

private def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

private lemma rad_primeFactors {m : ℕ} (hm : m ≠ 0) :
    (rad m).primeFactors = m.primeFactors := by
  unfold rad
  have hne : ∏ p ∈ m.primeFactors, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  ext q
  simp only [Nat.mem_primeFactors, ne_eq, hne, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hq, hd⟩
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hd
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpeq : p = q := (hpr.dvd_iff_eq hq.ne_one).mp hqp
    rw [← hpeq]
    exact ⟨hpr, Nat.dvd_of_mem_primeFactors hp, hm⟩
  · rintro ⟨hq, hqm, _⟩
    exact ⟨hq, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hqm, hm⟩)⟩

private lemma rad_squarefree {m : ℕ} : Squarefree (rad m) := by
  unfold rad
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hpr_mem : ∀ q ∈ m.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hpmem : p ∈ m.primeFactors := by
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime id).mp ((dvd_mul_right p p).trans hd)
    rwa [← ((hpr_mem q hq).dvd_iff_eq hp.ne_one).mp hpq]
  rw [← Finset.mul_prod_erase _ _ hpmem] at hd
  have hd' : p ∣ ∏ q ∈ m.primeFactors.erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime id).mp hd'
  have hq_mem : q ∈ m.primeFactors := Finset.mem_of_mem_erase hq
  have hqp : q = p := ((hpr_mem q hq_mem).dvd_iff_eq hp.ne_one).mp hpq
  exact (Finset.ne_of_mem_erase hq) hqp

private lemma rad_le_self {m : ℕ} (hm : 0 < m) : rad m ≤ m := by
  apply Nat.le_of_dvd hm
  unfold rad
  exact Nat.prod_primeFactors_dvd m

private lemma factorization_lt_succ {n p M : ℕ} (hn0 : 0 < n) (hnM : n ≤ M) :
    n.factorization p < M + 1 := by
  by_cases hp : p.Prime
  · have h1 : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
    have h2 : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd hn0 h1
    have h3 : n.factorization p < p ^ (n.factorization p) :=
      Nat.lt_pow_self hp.one_lt
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    omega

private lemma prod_factorization_eq_of_subset {n : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hsub : n.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ (n.factorization p) = n := by
  rw [← Finset.prod_subset hsub]
  · exact (Nat.prod_primeFactors_pow_factorization hn).symm
  · intro p _ hp
    have h0 : n.factorization p = 0 := by
      by_contra hne
      have hp_supp : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hp_supp
      exact hp hp_supp
    rw [h0, pow_zero]

private def Aset (p0 M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun n => ∀ p ∈ n.primeFactors, p0 < p)

private lemma mem_Aset {p0 M n : ℕ} :
    n ∈ Aset p0 M ↔ 1 ≤ n ∧ n ≤ M ∧ ∀ p ∈ n.primeFactors, p0 < p := by
  simp [Aset, and_assoc]

private lemma sum_inv_fourth_le_Sval {p0 M z : ℕ} (hp0 : 4 ≤ p0) (hMz : M ^ 4 ≤ z) :
    (∑ n ∈ Aset p0 M, (1 : ℝ) / (n : ℝ)) ^ 4 ≤ Sval p0 z := by
  let A := Aset p0 M
  let A4 := (A ×ˢ A) ×ˢ (A ×ˢ A)
  have hpow4 : (∑ n ∈ A, (1 : ℝ) / (n : ℝ)) ^ 4 =
      ∑ q ∈ A4, (1 : ℝ) / ((q.1.1 * q.1.2 * q.2.1 * q.2.2 : ℕ) : ℝ) := by
    have h2 : (∑ n ∈ A, (1 : ℝ) / (n : ℝ)) ^ 2 =
        ∑ p ∈ A ×ˢ A, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    have h4 : (∑ n ∈ A, (1 : ℝ) / (n : ℝ)) ^ 4 =
        ((∑ n ∈ A, (1 : ℝ) / (n : ℝ)) ^ 2) ^ 2 := by ring
    rw [h4, h2, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast; ring
  rw [hpow4]
  let rad4 : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun q => rad (q.1.1 * q.1.2 * q.2.1 * q.2.2)
  have hmaps : ∀ q ∈ A4, rad4 q ∈ Dset p0 z := by
    intro q hq
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hq
    have h1 := mem_Aset.mp hq.1.1
    have h2 := mem_Aset.mp hq.1.2
    have h3 := mem_Aset.mp hq.2.1
    have h4 := mem_Aset.mp hq.2.2
    set m := q.1.1 * q.1.2 * q.2.1 * q.2.2
    have hm0 : 0 < m := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1.1 h2.1) h3.1) h4.1
    have hm_le : m ≤ z := by
      have hmM : m ≤ M ^ 4 := by
        have h12 : q.1.1 * q.1.2 ≤ M * M := Nat.mul_le_mul h1.2.1 h2.2.1
        have h34 : q.2.1 * q.2.2 ≤ M * M := Nat.mul_le_mul h3.2.1 h4.2.1
        have h1234 : (q.1.1 * q.1.2) * (q.2.1 * q.2.2) ≤ (M * M) * (M * M) :=
          Nat.mul_le_mul h12 h34
        have : m = (q.1.1 * q.1.2) * (q.2.1 * q.2.2) := by ring
        have : M ^ 4 = (M * M) * (M * M) := by ring
        omega
      exact hmM.trans hMz
    have hrad_pos : 1 ≤ rad m := by
      unfold rad
      exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).ne_zero)
    rw [mem_Dset]
    refine ⟨hrad_pos, (rad_le_self hm0).trans hm_le, rad_squarefree, ?_⟩
    intro p hp
    rw [rad_primeFactors hm0.ne'] at hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ q.1.1 * q.1.2 * q.2.1 * q.2.2 := Nat.dvd_of_mem_primeFactors hp
    rcases hpr.dvd_mul.mp hpd with h123 | h4d
    · rcases hpr.dvd_mul.mp h123 with h12 | h3d
      · rcases hpr.dvd_mul.mp h12 with h1d | h2d
        · exact h1.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h1d, by omega⟩)
        · exact h2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h2d, by omega⟩)
      · exact h3.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h3d, by omega⟩)
    · exact h4.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h4d, by omega⟩)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold Sval
  refine Finset.sum_le_sum fun s hs => ?_
  let B := A4.filter (fun q => rad4 q = s)
  let R := Finset.range (M + 1)
  let T := ((R ×ˢ R) ×ˢ (R ×ˢ R)).erase ((0, 0), (0, 0))
  let F := Fintype.piFinset (fun _ : s.primeFactors => T)
  let evalF : (s.primeFactors → (ℕ × ℕ) × (ℕ × ℕ)) → ℝ := fun E =>
    ∏ p : s.primeFactors, (1 / (p.1 : ℝ)) ^ ((E p).1.1 + (E p).1.2 + (E p).2.1 + (E p).2.2)
  let toF : (ℕ × ℕ) × (ℕ × ℕ) → (s.primeFactors → (ℕ × ℕ) × (ℕ × ℕ)) := fun q p =>
    ((q.1.1.factorization p.1, q.1.2.factorization p.1),
     (q.2.1.factorization p.1, q.2.2.factorization p.1))
  have hB_le : ∑ q ∈ B, (1 : ℝ) / ((q.1.1 * q.1.2 * q.2.1 * q.2.2 : ℕ) : ℝ) ≤
      ∑ E ∈ F, evalF E := by
    have hmapsF : ∀ q ∈ B, toF q ∈ F := by
      intro q hq
      obtain ⟨hqA, hqrad⟩ := Finset.mem_filter.mp hq
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hqA
      have h1 := mem_Aset.mp hqA.1.1
      have h2 := mem_Aset.mp hqA.1.2
      have h3 := mem_Aset.mp hqA.2.1
      have h4 := mem_Aset.mp hqA.2.2
      rw [Fintype.mem_piFinset]
      intro p
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hzero
        have he1 : q.1.1.factorization p.1 = 0 := congrArg (fun x => x.1.1) hzero
        have he2 : q.1.2.factorization p.1 = 0 := congrArg (fun x => x.1.2) hzero
        have he3 : q.2.1.factorization p.1 = 0 := congrArg (fun x => x.2.1) hzero
        have he4 : q.2.2.factorization p.1 = 0 := congrArg (fun x => x.2.2) hzero
        set m := q.1.1 * q.1.2 * q.2.1 * q.2.2
        have hm0 : m ≠ 0 := (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1.1 h2.1) h3.1) h4.1).ne'
        have hp_mem : p.1 ∈ m.primeFactors := by
          have hspf : s.primeFactors = m.primeFactors := by
            rw [← hqrad]; exact rad_primeFactors hm0
          exact hspf ▸ p.2
        have hpos : 0 < m.factorization p.1 :=
          (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp_mem) hm0).mp
            (Nat.dvd_of_mem_primeFactors hp_mem)
        have h120 : q.1.1 * q.1.2 ≠ 0 := (Nat.mul_pos h1.1 h2.1).ne'
        have h1230 : q.1.1 * q.1.2 * q.2.1 ≠ 0 := (Nat.mul_pos (Nat.mul_pos h1.1 h2.1) h3.1).ne'
        have hsum0 : m.factorization p.1 = 0 := by
          change (q.1.1 * q.1.2 * q.2.1 * q.2.2).factorization p.1 = 0
          rw [Nat.factorization_mul h1230 (by omega), Nat.factorization_mul h120 (by omega),
            Nat.factorization_mul (by omega) (by omega),
            Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, he1, he2, he3, he4]
        omega
      · rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨Finset.mem_range.mpr (factorization_lt_succ h1.1 h1.2.1),
                Finset.mem_range.mpr (factorization_lt_succ h2.1 h2.2.1)⟩,
               ⟨Finset.mem_range.mpr (factorization_lt_succ h3.1 h3.2.1),
                Finset.mem_range.mpr (factorization_lt_succ h4.1 h4.2.1)⟩⟩
    have hinjF : Set.InjOn toF ↑B := by
      intro q1 hq1 q2 hq2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hq1 hq2
      have hpf_sub : ∀ (q : (ℕ × ℕ) × (ℕ × ℕ)), q ∈ A4 → rad4 q = s →
          q.1.1.primeFactors ⊆ s.primeFactors ∧ q.1.2.primeFactors ⊆ s.primeFactors ∧
          q.2.1.primeFactors ⊆ s.primeFactors ∧ q.2.2.primeFactors ⊆ s.primeFactors := by
        intro q hqA hqrad
        rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hqA
        have h1 := mem_Aset.mp hqA.1.1; have h2 := mem_Aset.mp hqA.1.2
        have h3 := mem_Aset.mp hqA.2.1; have h4 := mem_Aset.mp hqA.2.2
        have hm0 : q.1.1 * q.1.2 * q.2.1 * q.2.2 ≠ 0 :=
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1.1 h2.1) h3.1) h4.1).ne'
        have hspf : s.primeFactors = (q.1.1 * q.1.2 * q.2.1 * q.2.2).primeFactors := by
          rw [← hqrad]; exact rad_primeFactors hm0
        rw [hspf]
        exact ⟨Nat.primeFactors_mono (by exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) hm0,
               Nat.primeFactors_mono (by exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) hm0,
               Nat.primeFactors_mono (by exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hm0,
               Nat.primeFactors_mono (dvd_mul_left _ _) hm0⟩
      have hsub1 := hpf_sub q1 hq1.1 hq1.2
      have hsub2 := hpf_sub q2 hq2.1 hq2.2
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hq1 hq2
      have eq_of_fact : ∀ (a b : ℕ), a ≠ 0 → b ≠ 0 →
          a.primeFactors ⊆ s.primeFactors → b.primeFactors ⊆ s.primeFactors →
          (∀ p : s.primeFactors, a.factorization p.1 = b.factorization p.1) → a = b := by
        intro a b ha hb hsa hsb hf
        rw [← prod_factorization_eq_of_subset ha hsa, ← prod_factorization_eq_of_subset hb hsb]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [hf ⟨p, hp⟩]
      have h11 : q1.1.1 = q2.1.1 := eq_of_fact _ _
        (by have := (mem_Aset.mp hq1.1.1.1).1; omega) (by have := (mem_Aset.mp hq2.1.1.1).1; omega)
        hsub1.1 hsub2.1 (fun p => congrArg (fun f => (f p).1.1) heq)
      have h12 : q1.1.2 = q2.1.2 := eq_of_fact _ _
        (by have := (mem_Aset.mp hq1.1.1.2).1; omega) (by have := (mem_Aset.mp hq2.1.1.2).1; omega)
        hsub1.2.1 hsub2.2.1 (fun p => congrArg (fun f => (f p).1.2) heq)
      have h21 : q1.2.1 = q2.2.1 := eq_of_fact _ _
        (by have := (mem_Aset.mp hq1.1.2.1).1; omega) (by have := (mem_Aset.mp hq2.1.2.1).1; omega)
        hsub1.2.2.1 hsub2.2.2.1 (fun p => congrArg (fun f => (f p).2.1) heq)
      have h22 : q1.2.2 = q2.2.2 := eq_of_fact _ _
        (by have := (mem_Aset.mp hq1.1.2.2).1; omega) (by have := (mem_Aset.mp hq2.1.2.2).1; omega)
        hsub1.2.2.2 hsub2.2.2.2 (fun p => congrArg (fun f => (f p).2.2) heq)
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    have hval : ∀ q ∈ B, (1 : ℝ) / ((q.1.1 * q.1.2 * q.2.1 * q.2.2 : ℕ) : ℝ) = evalF (toF q) := by
      intro q hq
      obtain ⟨hqA, hqrad⟩ := Finset.mem_filter.mp hq
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hqA
      have h1 := mem_Aset.mp hqA.1.1; have h2 := mem_Aset.mp hqA.1.2
      have h3 := mem_Aset.mp hqA.2.1; have h4 := mem_Aset.mp hqA.2.2
      set m := q.1.1 * q.1.2 * q.2.1 * q.2.2
      have hm0 : m ≠ 0 := (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1.1 h2.1) h3.1) h4.1).ne'
      have hspf : s.primeFactors = m.primeFactors := by
        rw [← hqrad]; exact rad_primeFactors hm0
      have hm_prod : m = ∏ p ∈ s.primeFactors, p ^ (m.factorization p) := by
        rw [hspf]; exact Nat.prod_primeFactors_pow_factorization hm0
      unfold evalF toF
      rw [Finset.prod_coe_sort s.primeFactors
        (fun p => (1 / (p : ℝ)) ^ (q.1.1.factorization p + q.1.2.factorization p +
          q.2.1.factorization p + q.2.2.factorization p))]
      have h120 : q.1.1 * q.1.2 ≠ 0 := (Nat.mul_pos h1.1 h2.1).ne'
      have h1230 : q.1.1 * q.1.2 * q.2.1 ≠ 0 := (Nat.mul_pos (Nat.mul_pos h1.1 h2.1) h3.1).ne'
      have hexp : ∀ p ∈ s.primeFactors,
          q.1.1.factorization p + q.1.2.factorization p +
            q.2.1.factorization p + q.2.2.factorization p = m.factorization p := by
        intro p _
        symm
        change (q.1.1 * q.1.2 * q.2.1 * q.2.2).factorization p = _
        rw [Nat.factorization_mul h1230 (by omega), Nat.factorization_mul h120 (by omega),
          Nat.factorization_mul (by omega) (by omega),
          Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
      rw [Finset.prod_congr rfl fun p hp => by rw [hexp p hp, one_div, inv_pow]]
      rw [Finset.prod_inv_distrib, one_div]
      congr 1
      conv_lhs => rw [hm_prod]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hval, ← Finset.sum_image (f := evalF) hinjF]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro E hE
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hE
      exact hmapsF q hq
    · intro E _ _
      unfold evalF
      exact Finset.prod_nonneg fun p _ => by positivity
  have hF_eq : ∑ E ∈ F, evalF E =
      ∏ p ∈ s.primeFactors, ((∑ e ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ e) ^ 4 - 1) := by
    unfold F evalF
    have hpus := (Finset.prod_univ_sum (t := fun _ : s.primeFactors => T)
      (f := fun (p : s.primeFactors) (t : (ℕ × ℕ) × (ℕ × ℕ)) =>
        (1 / (p.1 : ℝ)) ^ (t.1.1 + t.1.2 + t.2.1 + t.2.2))).symm
    rw [hpus]
    rw [Finset.prod_coe_sort s.primeFactors
      (fun p => ∑ t ∈ T, (1 / (p : ℝ)) ^ (t.1.1 + t.1.2 + t.2.1 + t.2.2))]
    refine Finset.prod_congr rfl fun p _ => ?_
    have h0mem : ((0, 0), (0, 0)) ∈ (R ×ˢ R) ×ˢ (R ×ˢ R) := by
      simp [R]
    have hsum_T : ∑ t ∈ T, (1 / (p : ℝ)) ^ (t.1.1 + t.1.2 + t.2.1 + t.2.2) =
        (∑ t ∈ (R ×ˢ R) ×ˢ (R ×ˢ R), (1 / (p : ℝ)) ^ (t.1.1 + t.1.2 + t.2.1 + t.2.2)) - 1 := by
      have := Finset.add_sum_erase ((R ×ˢ R) ×ˢ (R ×ˢ R))
        (fun t => (1 / (p : ℝ)) ^ (t.1.1 + t.1.2 + t.2.1 + t.2.2)) h0mem
      simp only [add_zero, pow_zero] at this
      linarith
    rw [hsum_T]
    congr 1
    have h2 : (∑ e ∈ R, (1 / (p : ℝ)) ^ e) ^ 2 =
        ∑ u ∈ R ×ˢ R, (1 / (p : ℝ)) ^ (u.1 + u.2) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun u _ => by rw [← pow_add]
    have h4 : (∑ e ∈ R, (1 / (p : ℝ)) ^ e) ^ 4 = ((∑ e ∈ R, (1 / (p : ℝ)) ^ e) ^ 2) ^ 2 := by ring
    rw [h4, h2, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun t _ => by rw [← pow_add, add_assoc]
  have hprod_le : ∏ p ∈ s.primeFactors,
        ((∑ e ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ e) ^ 4 - 1) ≤ hFun s := by
    unfold hFun
    refine Finset.prod_le_prod ?_ ?_
    · intro p _
      have hge1 : (1 : ℝ) ≤ ∑ e ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ e := by
        have h0 : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
        calc (1 : ℝ) = (1 / (p : ℝ)) ^ 0 := by simp
          _ ≤ ∑ e ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ e :=
            Finset.single_le_sum (fun _ _ => by positivity) h0
      have hpow : (1 : ℝ) ≤ (∑ e ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ e) ^ 4 :=
        one_le_pow₀ hge1
      linarith
    · intro p hp
      exact geom_fourth_sub_one_le (lt_of_le_of_lt hp0 ((mem_Dset.mp hs).2.2.2 p hp))
  exact (hB_le.trans_eq hF_eq).trans hprod_le

private lemma harmonic_dyadic (r : ℕ) :
    1 + (r : ℝ) / 2 ≤ ∑ q ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / (q : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (r + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ r) ∪ Finset.Ioc (2 ^ r) (2 ^ (r + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hpow : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ r)) (Finset.Ioc (2 ^ r) (2 ^ (r + 1))) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 : ℝ) / 2 ≤ ∑ q ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / (q : ℝ) := by
      have hcard : (Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1))).card = 2 ^ r := by
        rw [Nat.card_Ioc, pow_succ]
        omega
      have hterm : ∀ q ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1)),
          (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (q : ℝ) := by
        intro q hq
        rw [Finset.mem_Ioc] at hq
        have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hq.1)
        exact one_div_le_one_div_of_le hq0 (by exact_mod_cast hq.2)
      calc (1 : ℝ) / 2 = ((2 ^ r : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) := by
            push_cast [pow_succ]; field_simp
        _ = ∑ _q ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ q ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / (q : ℝ) :=
            Finset.sum_le_sum hterm
    push_cast
    linarith

private lemma sum_inv_Aset_lower {p0 M r : ℕ}
    (hQ : (∏ p ∈ (Finset.range (p0 + 1)).filter Nat.Prime, p) * 2 ^ r ≤ M) :
    ((r : ℝ) / 2) / ((∏ p ∈ (Finset.range (p0 + 1)).filter Nat.Prime, p : ℕ) : ℝ) ≤
      ∑ n ∈ Aset p0 M, (1 : ℝ) / (n : ℝ) := by
  let Q := ∏ p ∈ (Finset.range (p0 + 1)).filter Nat.Prime, p
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Finset.mem_filter.mp hp).2.ne_zero)
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  let f : ℕ → ℕ := fun q => Q * (q - 1) + 1
  have hinj : Set.InjOn f ↑(Finset.Icc 1 (2 ^ r)) := by
    intro q1 h1 q2 h2 heq
    rw [Finset.mem_coe, Finset.mem_Icc] at h1 h2
    have hmul : Q * (q1 - 1) = Q * (q2 - 1) := by dsimp [f] at heq; omega
    have hsub := Nat.eq_of_mul_eq_mul_left hQpos hmul
    omega
  have hmaps : (Finset.Icc 1 (2 ^ r)).image f ⊆ Aset p0 M := by
    intro n hn
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_Icc] at hq
    rw [mem_Aset]
    refine ⟨by dsimp [f]; omega, ?_, ?_⟩
    · have : Q * (q - 1) + 1 ≤ Q * q := by
        have : q - 1 + 1 = q := by omega
        nlinarith
      exact this.trans ((Nat.mul_le_mul_left Q hq.2).trans hQ)
    · intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ Q * (q - 1) + 1 := Nat.dvd_of_mem_primeFactors hp
      by_contra hle
      push_neg at hle
      have hpQ : p ∣ Q := Finset.dvd_prod_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
      have hp1 : p ∣ 1 := (Nat.dvd_add_right (hpQ.trans (dvd_mul_right Q (q - 1)))).mp hpd
      exact hpr.not_dvd_one hp1
  have hle1 : ∑ q ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / ((Q * q : ℕ) : ℝ) ≤
      ∑ n ∈ (Finset.Icc (1 : ℕ) (2 ^ r)).image f, (1 : ℝ) / (n : ℝ) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mem_Icc] at hq
    have hfpos : (0 : ℝ) < (f q : ℝ) := by exact_mod_cast (by dsimp [f]; omega : 0 < f q)
    apply one_div_le_one_div_of_le hfpos
    have hfq : f q ≤ Q * q := by
      dsimp [f]
      have : q - 1 + 1 = q := by omega
      nlinarith
    exact_mod_cast hfq
  have hle2 : ∑ n ∈ (Finset.Icc (1 : ℕ) (2 ^ r)).image f, (1 : ℝ) / (n : ℝ) ≤
      ∑ n ∈ Aset p0 M, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
  have hharm := harmonic_dyadic r
  have hdiv : (1 + (r : ℝ) / 2) / (Q : ℝ) ≤
      ∑ q ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / ((Q * q : ℕ) : ℝ) := by
    have heq : ∑ q ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / ((Q * q : ℕ) : ℝ) =
        (∑ q ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / (q : ℝ)) / (Q : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      push_cast; ring
    rw [heq]
    exact div_le_div_of_nonneg_right hharm (le_of_lt hQR)
  have hstep : ((r : ℝ) / 2) / (Q : ℝ) ≤ (1 + (r : ℝ) / 2) / (Q : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hQR)
    linarith
  exact hstep.trans (hdiv.trans (hle1.trans hle2))

private lemma linear_le_two_pow (k : ℕ) (hk : 6 ≤ k) : 8 * k + 8 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h6 : 6 ≤ k
    · have := ih h6
      rw [pow_succ]
      omega
    · have hk5 : k = 5 := by omega
      subst hk5
      norm_num

theorem main : OMA.R_oeis_a059786_R1.H2 := by
  intro k hk2 hk
  let p0 := k + 4
  have hp0 : 4 ≤ p0 := by omega
  let Q := ∏ p ∈ (Finset.range (p0 + 1)).filter Nat.Prime, p
  have hQpos : 1 ≤ Q := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Finset.mem_filter.mp hp).2.ne_zero)
  refine ⟨(200 * Q) ^ 4 + 1, 80 * Q + 200, ?_⟩
  intro t ht j hj0 hjk
  let P4 := (Finset.Ioc (2 ^ t) (2 ^ (t + 1))).filter (fun x : ℕ =>
    (x + 2).Prime ∧ (2 * x + 1).Prime ∧ (2 * x + 1 + k).Prime ∧ (2 * x + 1 + j).Prime)
  by_cases hj_even : Even j
  · let N := 2 ^ t
    let m := t / 40
    let M := 2 ^ m
    let z := M ^ 4
    have hz1 : 1 ≤ z := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    have h4m_le : 4 * m ≤ t := by omega
    have hz_le_N : z ≤ N := by
      have : z = 2 ^ (4 * m) := by dsimp [z, M]; rw [← pow_mul]; ring_nf
      rw [this]
      exact Nat.pow_le_pow_right (by omega) h4m_le
    -- Step 1: Every x ∈ P4 has no prime factor in (p0, z] dividing poly4 k j x, so sum lam = 1
    have hcard_le_sq : (P4.card : ℝ) ≤
        ∑ x ∈ Finset.Ioc N (2 * N),
          (∑ d ∈ (Dset p0 z).filter (fun d => d ∣ poly4 k j x), lamFun p0 z d) ^ 2 := by
      have h2N : 2 ^ (t + 1) = 2 * N := by dsimp [N]; rw [pow_succ]; ring
      have hP4_sub : P4 ⊆ Finset.Ioc N (2 * N) := by
        intro x hx; rw [← h2N]; exact (Finset.mem_filter.mp hx).1
      calc (P4.card : ℝ) = ∑ _x ∈ P4, (1 : ℝ) := by simp
        _ ≤ ∑ x ∈ P4, (∑ d ∈ (Dset p0 z).filter (fun d => d ∣ poly4 k j x), lamFun p0 z d) ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            obtain ⟨hxI, hp1, hp2, hp3, hp4⟩ := Finset.mem_filter.mp hx
            rw [Finset.mem_Ioc] at hxI
            have honly1 : (Dset p0 z).filter (fun d => d ∣ poly4 k j x) = {1} := by
              ext d
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hdD, hdd⟩
                by_contra hd1
                obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
                have hp_le_z : p ≤ z :=
                  (Nat.le_of_dvd (mem_Dset.mp hdD).1 hpd).trans (mem_Dset.mp hdD).2.1
                have hpf : p ∣ poly4 k j x := hpd.trans hdd
                unfold poly4 at hpf
                have hcases : p ∣ (x + 2) ∨ p ∣ (2 * x + 1) ∨ p ∣ (2 * x + 1 + k) ∨ p ∣ (2 * x + 1 + j) := by
                  rcases hp.dvd_mul.mp hpf with h123 | h4
                  · rcases hp.dvd_mul.mp h123 with h12 | h3
                    · rcases hp.dvd_mul.mp h12 with h1 | h2
                      · exact Or.inl h1
                      · exact Or.inr (Or.inl h2)
                    · exact Or.inr (Or.inr (Or.inl h3))
                  · exact Or.inr (Or.inr (Or.inr h4))
                rcases hcases with h1 | h2 | h3 | h4
                · have heq := (hp1.dvd_iff_eq hp.ne_one).mp h1; omega
                · have heq := (hp2.dvd_iff_eq hp.ne_one).mp h2; omega
                · have heq := (hp3.dvd_iff_eq hp.ne_one).mp h3; omega
                · have heq := (hp4.dvd_iff_eq hp.ne_one).mp h4; omega
              · rintro rfl
                exact ⟨one_mem_Dset hz1, one_dvd _⟩
            rw [honly1, Finset.sum_singleton, lamFun_one hp0 hz1, one_pow]
        _ ≤ ∑ x ∈ Finset.Ioc N (2 * N),
              (∑ d ∈ (Dset p0 z).filter (fun d => d ∣ poly4 k j x), lamFun p0 z d) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hP4_sub fun _ _ _ => sq_nonneg _
    -- Step 2: Expand the square and swap sums
    have hexpand : ∑ x ∈ Finset.Ioc N (2 * N),
          (∑ d ∈ (Dset p0 z).filter (fun d => d ∣ poly4 k j x), lamFun p0 z d) ^ 2 =
        ∑ d1 ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z,
          lamFun p0 z d1 * lamFun p0 z d2 *
            (((Finset.Ioc N (2 * N)).filter (fun x => Nat.lcm d1 d2 ∣ poly4 k j x)).card : ℝ) := by
      have h1 : ∀ x ∈ Finset.Ioc N (2 * N),
          (∑ d ∈ (Dset p0 z).filter (fun d => d ∣ poly4 k j x), lamFun p0 z d) ^ 2 =
            ∑ d1 ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z,
              if Nat.lcm d1 d2 ∣ poly4 k j x then lamFun p0 z d1 * lamFun p0 z d2 else 0 := by
        intro x _
        rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        by_cases h1d : d1 ∣ poly4 k j x
        · rw [if_pos h1d, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d2 _ => ?_
          by_cases h2d : d2 ∣ poly4 k j x
          · rw [if_pos h2d, if_pos (Nat.lcm_dvd h1d h2d)]
          · rw [if_neg h2d, if_neg (fun h => h2d ((Nat.dvd_lcm_right d1 d2).trans h))]
        · rw [if_neg h1d]
          symm
          refine Finset.sum_eq_zero fun d2 _ => ?_
          rw [if_neg (fun h => h1d ((Nat.dvd_lcm_left d1 d2).trans h))]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Step 3: Split into main term N / Sval + error term <= z^4
    have hselberg : (P4.card : ℝ) ≤ (N : ℝ) / Sval p0 z + (z : ℝ) ^ 4 := by
      have hdiff :
          ∑ d1 ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z,
            lamFun p0 z d1 * lamFun p0 z d2 *
              (((Finset.Ioc N (2 * N)).filter (fun x => Nat.lcm d1 d2 ∣ poly4 k j x)).card : ℝ) -
          (N : ℝ) * ∑ d1 ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z,
            lamFun p0 z d1 * lamFun p0 z d2 * gFun (Nat.lcm d1 d2) =
          ∑ d1 ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z,
            lamFun p0 z d1 * lamFun p0 z d2 *
              ((((Finset.Ioc N (2 * N)).filter (fun x => Nat.lcm d1 d2 ∣ poly4 k j x)).card : ℝ) -
                (N : ℝ) * gFun (Nat.lcm d1 d2)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d2 _ => by ring
      have herr :
          ∑ d1 ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z,
            lamFun p0 z d1 * lamFun p0 z d2 *
              ((((Finset.Ioc N (2 * N)).filter (fun x => Nat.lcm d1 d2 ∣ poly4 k j x)).card : ℝ) -
                (N : ℝ) * gFun (Nat.lcm d1 d2)) ≤ (z : ℝ) ^ 4 := by
        have hterm_le : ∀ d1 ∈ Dset p0 z, ∀ d2 ∈ Dset p0 z,
            lamFun p0 z d1 * lamFun p0 z d2 *
              ((((Finset.Ioc N (2 * N)).filter (fun x => Nat.lcm d1 d2 ∣ poly4 k j x)).card : ℝ) -
                (N : ℝ) * gFun (Nat.lcm d1 d2)) ≤ (z : ℝ) ^ 2 := by
          intro d1 hd1 d2 hd2
          have h1m := mem_Dset.mp hd1
          have h2m := mem_Dset.mp hd2
          have hl_sq : Squarefree (Nat.lcm d1 d2) := by
            rw [Nat.squarefree_iff_prime_squarefree]
            intro p hp hpp
            have hp_dvd : p * p ∣ d1 ∨ p * p ∣ d2 := by
              have hd1ne : d1 ≠ 0 := by omega
              have hd2ne : d2 ≠ 0 := by omega
              have h1 := hp.pow_dvd_iff_le_factorization (k := 2) (Nat.lcm_ne_zero hd1ne hd2ne)
              rw [sq] at h1
              have hle2 := h1.mp hpp
              rw [Nat.factorization_lcm hd1ne hd2ne, Finsupp.sup_apply] at hle2
              rcases le_max_iff.mp hle2 with h | h
              · left
                have := (hp.pow_dvd_iff_le_factorization (k := 2) hd1ne).mpr h
                rwa [sq] at this
              · right
                have := (hp.pow_dvd_iff_le_factorization (k := 2) hd2ne).mpr h
                rwa [sq] at this
            rcases hp_dvd with h | h
            · exact hp.not_isUnit (h1m.2.2.1 p h)
            · exact hp.not_isUnit (h2m.2.2.1 p h)
          have hl_gt : ∀ p ∈ (Nat.lcm d1 d2).primeFactors, k + 4 < p := by
            intro p hp
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hpd := Nat.dvd_of_mem_primeFactors hp
            have hmul := Nat.gcd_mul_lcm d1 d2
            rcases hpr.dvd_mul.mp (hpd.trans (hmul ▸ dvd_mul_left _ _)) with h | h
            · exact h1m.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h, by omega⟩)
            · exact h2m.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h, by omega⟩)
          have hl_gt4 : ∀ p ∈ (Nat.lcm d1 d2).primeFactors, 4 < p :=
            fun p hp => lt_of_le_of_lt hp0 (hl_gt p hp)
          have h4_le : (4 : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card ≤ (z : ℝ) ^ 2 := by
            have h1 : 4 ^ (Nat.lcm d1 d2).primeFactors.card ≤ Nat.lcm d1 d2 :=
              four_pow_le_self hl_sq hl_gt4
            have h2 : Nat.lcm d1 d2 ≤ d1 * d2 :=
              Nat.le_of_dvd (Nat.mul_pos h1m.1 h2m.1) (Nat.lcm_dvd_mul d1 d2)
            have h3 : d1 * d2 ≤ z * z := Nat.mul_le_mul h1m.2.1 h2m.2.1
            have h4 : 4 ^ (Nat.lcm d1 d2).primeFactors.card ≤ z ^ 2 := by
              rw [sq]; exact h1.trans (h2.trans h3)
            exact_mod_cast h4
          have habs1 := abs_lamFun_le_one hp0 hz1 hd1
          have habs2 := abs_lamFun_le_one hp0 hz1 hd2
          have herr1 := interval_count_error (N := N) hk hj_even hj0 hjk hl_sq hl_gt
          calc lamFun p0 z d1 * lamFun p0 z d2 *
                ((((Finset.Ioc N (2 * N)).filter (fun x => Nat.lcm d1 d2 ∣ poly4 k j x)).card : ℝ) -
                  (N : ℝ) * gFun (Nat.lcm d1 d2))
              ≤ |lamFun p0 z d1 * lamFun p0 z d2 *
                  ((((Finset.Ioc N (2 * N)).filter (fun x => Nat.lcm d1 d2 ∣ poly4 k j x)).card : ℝ) -
                    (N : ℝ) * gFun (Nat.lcm d1 d2))| := le_abs_self _
            _ = |lamFun p0 z d1| * |lamFun p0 z d2| *
                  |(((Finset.Ioc N (2 * N)).filter (fun x => Nat.lcm d1 d2 ∣ poly4 k j x)).card : ℝ) -
                    (N : ℝ) * gFun (Nat.lcm d1 d2)| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * 1 * (4 : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card := by
                have hmul12 : |lamFun p0 z d1| * |lamFun p0 z d2| ≤ 1 * 1 :=
                  mul_le_mul habs1 habs2 (abs_nonneg _) zero_le_one
                exact mul_le_mul hmul12 herr1 (abs_nonneg _) (by positivity)
            _ = (4 : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card := by ring
            _ ≤ (z : ℝ) ^ 2 := h4_le
        have hD_card : ((Dset p0 z).card : ℝ) ≤ (z : ℝ) := by
          have hsub : Dset p0 z ⊆ Finset.Icc 1 z := Finset.filter_subset _ _
          have hle : (Dset p0 z).card ≤ z := (Finset.card_le_card hsub).trans (by simp)
          exact_mod_cast hle
        calc ∑ d1 ∈ Dset p0 z, ∑ d2 ∈ Dset p0 z,
              lamFun p0 z d1 * lamFun p0 z d2 *
                ((((Finset.Ioc N (2 * N)).filter (fun x => Nat.lcm d1 d2 ∣ poly4 k j x)).card : ℝ) -
                  (N : ℝ) * gFun (Nat.lcm d1 d2))
            ≤ ∑ _d1 ∈ Dset p0 z, ∑ _d2 ∈ Dset p0 z, (z : ℝ) ^ 2 :=
              Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hterm_le d1 hd1 d2 hd2
          _ = ((Dset p0 z).card : ℝ) * (((Dset p0 z).card : ℝ) * (z : ℝ) ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 2) := by
              have h1 : ((Dset p0 z).card : ℝ) * (z : ℝ) ^ 2 ≤ (z : ℝ) * (z : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hD_card (sq_nonneg _)
              exact mul_le_mul hD_card h1 (by positivity) (by positivity)
          _ = (z : ℝ) ^ 4 := by ring
      have hmain := selberg_main_sum hp0 hz1
      rw [hmain] at hdiff
      have : (N : ℝ) * (1 / Sval p0 z) = (N : ℝ) / Sval p0 z := by ring
      linarith [hcard_le_sq, hexpand, hdiff, herr, this]
    -- Step 4: Lower bound Sval p0 z and upper bound (t+1)^4 * z^4 <= N
    let r := m - Q
    have hQr_le : Q * 2 ^ r ≤ M := by
      have hQlt : Q < 2 ^ Q := Nat.lt_two_pow_self
      have hmQ : Q + r = m := by omega
      calc Q * 2 ^ r ≤ 2 ^ Q * 2 ^ r := Nat.mul_le_mul_right _ (le_of_lt hQlt)
        _ = 2 ^ (Q + r) := (pow_add 2 Q r).symm
        _ = M := by rw [hmQ]
    have htr : t + 1 ≤ 100 * r := by omega
    have htrR : (t + 1 : ℝ) ≤ 100 * (r : ℝ) := by exact_mod_cast htr
    have hA_lo := sum_inv_Aset_lower hQr_le
    have hS_lo := sum_inv_fourth_le_Sval (M := M) (z := z) hp0 le_rfl
    have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
    have hfrac_lo : (t + 1 : ℝ) / (200 * (Q : ℝ)) ≤ ∑ n ∈ Aset p0 M, (1 : ℝ) / (n : ℝ) := by
      have h1 : (t + 1 : ℝ) / (200 * (Q : ℝ)) ≤ ((r : ℝ) / 2) / (Q : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hQR]
        nlinarith
      exact h1.trans hA_lo
    have hS_bound : ((t + 1 : ℝ) / (200 * (Q : ℝ))) ^ 4 ≤ Sval p0 z := by
      exact (pow_le_pow_left₀ (by positivity) hfrac_lo 4).trans hS_lo
    have hN_div_S : (t + 1 : ℝ) ^ 4 * ((N : ℝ) / Sval p0 z) ≤ ((200 * Q : ℝ) ^ 4) * (N : ℝ) := by
      have hSpos : 0 < Sval p0 z := Sval_pos hp0 hz1
      rw [mul_div_assoc', div_le_iff₀ hSpos]
      have h1 : (t + 1 : ℝ) ^ 4 ≤ ((200 * (Q : ℝ)) ^ 4) * Sval p0 z := by
        rw [div_pow] at hS_bound
        have := (div_le_iff₀ (by positivity)).mp hS_bound
        linarith
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      have h2 := mul_le_mul_of_nonneg_right h1 hN0
      push_cast at h2 ⊢
      linarith
    have hz4_bound : (t + 1) ^ 4 * z ^ 4 ≤ N := by
      have hk6 : 6 ≤ t / 8 := by omega
      have hlin : t + 1 ≤ 2 ^ (t / 8) := (show t + 1 ≤ 8 * (t / 8) + 8 by omega).trans (linear_le_two_pow (t / 8) hk6)
      have hpow4 : (t + 1) ^ 4 ≤ 2 ^ (4 * (t / 8)) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left hlin 4
      have hz4_eq : z ^ 4 = 2 ^ (16 * m) := by
        dsimp [z, M]
        rw [← pow_mul, ← pow_mul]
        ring_nf
      rw [hz4_eq]
      calc (t + 1) ^ 4 * 2 ^ (16 * m)
          ≤ 2 ^ (4 * (t / 8)) * 2 ^ (16 * m) := Nat.mul_le_mul_right _ hpow4
        _ = 2 ^ (4 * (t / 8) + 16 * m) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    have hz4R : (t + 1 : ℝ) ^ 4 * (z : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hz4_bound
    have hfinalR : ((t + 1 : ℝ) ^ 4) * (P4.card : ℝ) ≤
        ((((200 * Q) ^ 4 + 1 : ℕ) : ℝ) * (2 ^ t : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hselberg (by positivity : (0 : ℝ) ≤ (t + 1 : ℝ) ^ 4)
      push_cast at h1 ⊢
      have hNcast : (N : ℝ) = (2 : ℝ) ^ t := by dsimp [N]; push_cast; rfl
      rw [hNcast] at hN_div_S hz4R h1
      linarith
    exact_mod_cast hfinalR
  · -- Odd j: 2 * x + 1 + j is even and > 2, so never prime!
    have hempty : P4 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxI, _, _, _, hp4⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_Ioc] at hxI
      have h2dvd : 2 ∣ 2 * x + 1 + j := by
        rw [Nat.even_iff] at hj_even
        omega
      have hgt2 : 2 < 2 * x + 1 + j := by omega
      have heq := (hp4.dvd_iff_eq (by omega)).mp h2dvd
      omega
    change (t + 1) ^ 4 * P4.card ≤ _
    rw [hempty, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

end OMA.P_oeis_a059786_R1_H2

theorem OMA.solution : OMA.R_oeis_a059786_R1.H2 :=
  OMA.P_oeis_a059786_R1_H2.main
