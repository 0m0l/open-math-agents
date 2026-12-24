import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2

-- Reduction Erdos929.erdos_929.parts.ii.R2.H2.R2 of step Erdos929.erdos_929.parts.ii.R2.H2
-- Credit: @Falcury

namespace OMA.R_Erdos929_erdos_929_parts_ii_R2_H2_R2

open Filter Erdos929
open scoped Topology

/- The periodicity and minimum-attainment argument below is due to @William7743. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7e2240bc37d4ccc61a41b932d8614aae50ec659/reductions/Erdos929.erdos_929.parts.ii.R2.H2.R1.lean#L32-L101 (via LTS Wiki)
private theorem periodic_hasDensity (P : ℕ → Prop) [DecidablePred P] {d : ℕ}
    (hd : 0 < d) (hP : Function.Periodic P d) :
    {n : ℕ | P n}.HasDensity ((Nat.count P d : ℝ) / (d : ℝ)) := by
  have countMul (q : ℕ) : Nat.count P (d * q) = Nat.count P d * q := by
    induction q with
    | zero => simp
    | succ q ih =>
      have shift : Nat.count (fun n => P (n + d)) (d * q) = Nat.count P (d * q) := by
        apply le_antisymm
        · exact Nat.count_mono_left (fun n _ hn => (hP n).mp hn)
        · exact Nat.count_mono_left (fun n _ hn => (hP n).mpr hn)
      rw [Nat.mul_succ, Nat.count_add', shift, ih, Nat.mul_succ]
  have bounds (n : ℕ) :
      Nat.count P d * (n / d) ≤ Nat.count P n ∧
      Nat.count P n ≤ Nat.count P d * (n / d + 1) := by
    constructor
    · rw [← countMul]
      apply Nat.count_monotone
      exact Nat.mul_div_le n d
    · rw [← countMul]
      apply Nat.count_monotone
      have hm := Nat.mod_lt n hd
      have he := Nat.mod_add_div n d
      rw [Nat.mul_succ]
      omega
  have hcard (n : ℕ) :
      ({n : ℕ | P n} ∩ Set.Iio n).ncard = Nat.count P n := by
    have hfin : ({n : ℕ | P n} ∩ Set.Iio n).Finite :=
      (Set.finite_Iio n).subset Set.inter_subset_right
    rw [Set.ncard_eq_toFinset_card _ hfin, Nat.count_eq_card_filter_range]
    congr 1
    ext m
    simp [and_comm]
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Nat.ncard_Iio, hcard]
  have hzero := tendsto_const_div_atTop_nhds_zero_nat (Nat.count P d : ℝ)
  have hlo : Tendsto (fun n : ℕ => (Nat.count P d : ℝ) / d - (Nat.count P d : ℝ) / n)
      atTop (𝓝 ((Nat.count P d : ℝ) / d)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (Nat.count P d : ℝ) / d)).sub hzero
  have hhi : Tendsto (fun n : ℕ => (Nat.count P d : ℝ) / d + (Nat.count P d : ℝ) / n)
      atTop (𝓝 ((Nat.count P d : ℝ) / d)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (Nat.count P d : ℝ) / d)).add hzero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  all_goals
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    have hmod : (n % d : ℕ) ≤ d := (Nat.mod_lt n hd).le
    have hnat := Nat.mod_add_div n d
    have hcast : ((n % d : ℕ) : ℝ) + (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by
      exact_mod_cast hnat
    have hmodR : ((n % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hmod
    have hc : 0 ≤ (Nat.count P d : ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_left hmodR hc
    have b := bounds n
    have blo : (Nat.count P d : ℝ) * ((n / d : ℕ) : ℝ) ≤ Nat.count P n := by
      exact_mod_cast b.1
    have bhi : (Nat.count P n : ℝ) ≤ (Nat.count P d : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by
      exact_mod_cast b.2
    have he := congrArg (fun r : ℝ => (Nat.count P d : ℝ) * r) hcast
    first
    | have h := mul_le_mul_of_nonneg_right blo hdR.le
      field_simp [ne_of_gt hnR, ne_of_gt hdR]
      nlinarith only [he, hm, h]
    | have h := mul_le_mul_of_nonneg_right bhi hdR.le
      have hm0 : 0 ≤ (Nat.count P d : ℝ) * ((n % d : ℕ) : ℝ) := by positivity
      field_simp [ne_of_gt hnR, ne_of_gt hdR]
      nlinarith only [he, hm0, h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7e2240bc37d4ccc61a41b932d8614aae50ec659/reductions/Erdos929.erdos_929.parts.ii.R2.H2.R1.lean#L103-L128 (via LTS Wiki)
private theorem positiveDensity_of_witness {k x n : ℕ}
    (hn : AllHaveSmallPrimeFactor x k n) :
    {m : ℕ | AllHaveSmallPrimeFactor x k m}.HasPosDensity := by
  classical
  let P := AllHaveSmallPrimeFactor x k
  let d := x.factorial
  have hd : 0 < d := Nat.factorial_pos x
  have hP : Function.Periodic P d := by
    intro m
    apply propext
    have key (i p : ℕ) (hp : p.Prime) (hpx : p ≤ x) :
        p ∣ m + d + i ↔ p ∣ m + i := by
      have hpd : p ∣ d := Nat.dvd_factorial hp.pos hpx
      rw [show m + d + i = d + (m + i) by ac_rfl]
      exact (Nat.dvd_add_iff_right hpd).symm
    constructor
    · intro h i hi
      obtain ⟨p, hp, hpx, hpdiv⟩ := h i hi
      exact ⟨p, hp, hpx, (key i p hp hpx).mp hpdiv⟩
    · intro h i hi
      obtain ⟨p, hp, hpx, hpdiv⟩ := h i hi
      exact ⟨p, hp, hpx, (key i p hp hpx).mpr hpdiv⟩
  have hcount : Nat.count P d ≠ 0 :=
    Nat.count_ne_iff_exists.mpr ⟨n % d, Nat.mod_lt _ hd, (hP.map_mod_nat n).mpr hn⟩
  exact ⟨_, div_pos (by exact_mod_cast Nat.pos_of_ne_zero hcount) (by exact_mod_cast hd),
    periodic_hasDensity P hd hP⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/402bb1a3c5c9f6fc61e988e5aa4cf72cecb5eff4/reductions/Erdos929.erdos_929.parts.ii.R2.H2.R1.lean#L130-L145 (via LTS Wiki)
private theorem witness_at_S (k : ℕ) : ∃ n, AllHaveSmallPrimeFactor (S k) k n := by
  have hadmissible : AllHaveSmallPrimeFactor (k + 1) k 1 := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi₁, hi₂⟩
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := 1 + i) (by omega)
    exact ⟨p, hp, (Nat.le_of_dvd (by omega) hpd).trans (by omega), hpd⟩
  have hne : {x : ℕ | {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity}.Nonempty :=
    ⟨k + 1, positiveDensity_of_witness hadmissible⟩
  have hS : {n : ℕ | AllHaveSmallPrimeFactor (S k) k n}.HasPosDensity := Nat.sInf_mem hne
  by_contra! h
  have hempty : {n : ℕ | AllHaveSmallPrimeFactor (S k) k n} = ∅ := by
    ext n
    simpa using h n
  obtain ⟨a, ha, hd⟩ := hS
  rw [hempty] at hd
  exact (ne_of_gt ha) (tendsto_nhds_unique hd (Set.HasDensity.empty Set.univ))

/-- A relative loss of at most 1/(4m) preserves three quarters of the mth power.
The auxiliary induction keeps all the arithmetic in naturals. -/
private lemma power_loss (a b r m : ℕ) (hba : b ≤ a) (hab : a ≤ b + r)
    (hr : 4 * m * r < a) : 3 * a ^ m ≤ 4 * b ^ m := by
  have aux (d : ℕ) : a ^ d * a ≤ b ^ d * a + d * r * a ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h := Nat.mul_le_mul_right a ih
      have h' := Nat.mul_le_mul_left (b ^ d * a) hab
      have h'' := Nat.mul_le_mul_right (r * a) (Nat.pow_le_pow_left hba d)
      rw [pow_succ, pow_succ]
      nlinarith only [h, h', h'']
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
  nlinarith only [aux m, Nat.mul_le_mul_right (a ^ m) hr.le]

/-- At the first bad scale the earlier population is at least the new cutoff.
This keeps the diagonal in the square sum from becoming an obstruction. -/
private lemma many_survivors {k x a C m : ℕ} (hm : 0 < m) (hx : 2 ≤ x)
    (hkpos : 0 < k) (hk : (C ^ m) ^ m ≤ k) (hsmall : x ^ m < k ^ (m - 1))
    (hprev : k ^ m ≤ (x / 2 + 1) * (C * a) ^ m) : x ≤ a := by
  have hpow : (C ^ m * x) ^ m ≤ k ^ m := by
    rw [mul_pow]
    calc
      _ ≤ k * k ^ (m - 1) := Nat.mul_le_mul hk hsmall.le
      _ = k ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have hcx : C ^ m * x ≤ k := le_of_pow_le_pow_left₀ hm.ne' (by omega) hpow
  by_contra! h
  apply (not_lt_of_ge hprev)
  rw [mul_pow]
  calc
    _ ≤ (C ^ m * x) * x ^ m := by
      have ht := Nat.mul_le_mul (show x / 2 + 1 ≤ x by omega)
        (Nat.mul_le_mul_left (C ^ m) (Nat.pow_le_pow_left h.le m))
      exact ht.trans_eq (by ring)
    _ ≤ k * x ^ m := Nat.mul_le_mul_right _ hcx
    _ < k * k ^ (m - 1) := Nat.mul_lt_mul_of_pos_left hsmall hkpos
    _ = k ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]

/-- Sifted sets only lose points hit by one of the newly admitted primes. -/
private lemma band_cover (n k x : ℕ) :
    let F := fun t : ℕ => (Finset.Icc 1 k).filter fun i =>
      ∀ p ∈ Finset.Icc 2 t, Nat.Prime p → ¬ p ∣ n + i
    let B := (Finset.Ioc (x / 2) x).filter Nat.Prime
    (F (x / 2)).card ≤ (F x).card +
      ∑ p ∈ B, ((F (x / 2)).filter fun i => p ∣ n + i).card := by
  intro F B
  let G := fun p : ℕ => (F (x / 2)).filter fun i => p ∣ n + i
  have h : F (x / 2) ⊆ F x ∪ B.biUnion G := by
    intro i hi
    obtain ⟨hik, hfree⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_union.mpr
    by_cases h : i ∈ F x
    · exact .inl h
    right
    have bad : ¬ ∀ p ∈ Finset.Icc 2 x, Nat.Prime p → ¬ p ∣ n + i :=
      fun hh => h (Finset.mem_filter.mpr ⟨hik, hh⟩)
    push Not at bad
    obtain ⟨p, hp, hpr, hd⟩ := bad
    obtain ⟨hp2, hpx⟩ := Finset.mem_Icc.mp hp
    have hpgt : x / 2 < p := by
      exact lt_of_not_ge fun he => hfree p (Finset.mem_Icc.mpr ⟨hp2, he⟩) hpr hd
    exact Finset.mem_biUnion.mpr ⟨p,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpgt, hpx⟩, hpr⟩,
      Finset.mem_filter.mpr ⟨hi, hd⟩⟩
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le) _))

/-- Lower sieve estimate in the range of interval lengths at least the fourth
power of the cutoff. The constant may depend on the desired exponent. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n x : ℕ, x ^ 4 ≤ k →
    let A := (Finset.Icc 1 k).filter fun i =>
      ∀ p ∈ Finset.Icc 2 x, Nat.Prime p → ¬ p ∣ n + i
    k ^ m ≤ (x + 1) * (C * A.card) ^ m

/-- A second moment estimate in a single band, only for populations with at
least x survivors. Counts are taken before removing any primes in this band. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop, ∀ n x : ℕ, k < x ^ 4 → x ^ m < k ^ (m - 1) →
    let A := (Finset.Icc 1 k).filter fun i =>
      ∀ p ∈ Finset.Icc 2 (x / 2), Nat.Prime p → ¬ p ∣ n + i
    let B := (Finset.Ioc (x / 2) x).filter Nat.Prime
    x ≤ A.card → (4 * m) ^ 2 * (B.card *
      ∑ p ∈ B, (A.filter fun i => p ∣ n + i).card ^ 2) < A.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos929_erdos_929_parts_ii_R2.H2 := by
  intro base moment m hm
  obtain ⟨C, hbase⟩ := base m hm
  filter_upwards [hbase, moment m hm, eventually_ge_atTop ((C ^ m) ^ m),
    eventually_ge_atTop (1 : ℕ)] with k hbase hmoment hk hk1
  by_contra! hbad
  obtain ⟨n, hn⟩ := witness_at_S k
  let F := fun t : ℕ => (Finset.Icc 1 k).filter fun i =>
    ∀ p ∈ Finset.Icc 2 t, Nat.Prime p → ¬ p ∣ n + i
  have hzero : F (S k) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hik, hs⟩ := Finset.mem_filter.mp hi
    obtain ⟨p, hp, hpx, hd⟩ := hn i hik
    exact hs p (Finset.mem_Icc.mpr ⟨hp.two_le, hpx⟩) hp hd
  have lower (x : ℕ) (hxs : x ≤ S k) : k ^ m ≤ (x + 1) * (C * (F x).card) ^ m := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hsmall : x ^ 4 ≤ k
      · exact hbase n x hsmall
      have hx : 2 ≤ x := by
        by_contra! hh
        interval_cases x <;> simp_all
      have hprev := ih (x / 2) (by omega) (by omega)
      have hpow := lt_of_le_of_lt (Nat.pow_le_pow_left hxs m) hbad
      let B := (Finset.Ioc (x / 2) x).filter Nat.Prime
      let r := fun p : ℕ => ((F (x / 2)).filter fun i => p ∣ n + i).card
      have hcount := many_survivors hm hx hk1 hk hpow hprev
      have hmom := hmoment n x (lt_of_not_ge hsmall) hpow hcount
      have hcs : (∑ p ∈ B, r p) ^ 2 ≤ B.card * ∑ p ∈ B, r p ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) B (fun _ => 1) r
      have hr : 4 * m * (∑ p ∈ B, r p) < (F (x / 2)).card := by
        apply lt_of_pow_lt_pow_left₀ 2 (by omega)
        rw [mul_pow]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hcs) hmom
      have hsub : F x ⊆ F (x / 2) := by
        intro i hi
        obtain ⟨hik, hs⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hik, fun p hp => hs p
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2.trans
            (Nat.div_le_self _ _)⟩)⟩
      have hl := power_loss _ _ _ m (Finset.card_le_card hsub) (band_cover n k x) hr
      have hscale : 4 * (x / 2 + 1) ≤ 3 * (x + 1) := by omega
      apply hprev.trans
      rw [mul_pow, mul_pow]
      have h1 := Nat.mul_le_mul_left ((x / 2 + 1) * C ^ m) hl
      have h2 := Nat.mul_le_mul_right (C ^ m * (F x).card ^ m) hscale
      nlinarith only [h1, h2]
  have h := lower (S k) le_rfl
  rw [hzero, Finset.card_empty, mul_zero, zero_pow hm.ne', mul_zero] at h
  exact (Nat.not_lt_of_ge h) (pow_pos hk1 _)

end OMA.R_Erdos929_erdos_929_parts_ii_R2_H2_R2
