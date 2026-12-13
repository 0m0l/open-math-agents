import OMAReductions.R_Erdos208_erdos_208_parts_i_R2
/-!
# Prime-square divisors in short intervals, on the cofactor side

The parent counts bad positions in (x,x+32L]. We remove every fixed multiple of
the interval scale through the zero-indexed prime of rank ⌊L/4⌋. For the rest
the cofactor is forced by division, so only isolated lattice points remain.
The two ranges vanish respectively at the fourth-root and cube-root scales.
A finite transfer using 19 disjoint squarefree shells disposes of all intervals
passing a short-interval density check and applies to both sides of the parent.

The connection to squarefree interval densities is motivated by M. Pandey,
"Squarefree numbers in short intervals: explicit and formalized",
https://arxiv.org/abs/2608.06682. No result from that paper is assumed here.

Credit: @i-qedaudit.
-/
namespace OMA.R_Erdos208_erdos_208_parts_i_R2_H1_R1

open Finset Filter Classical

theorem prime_budget (L : ℕ) :
    ((range ((Nat.nth Nat.Prime (L / 4)))).filter Nat.Prime).card = L/4 := by
  rw [← Nat.count_eq_card_filter_range]
  exact Nat.primeCounting'_nth_eq _

theorem cutoff_superlinear (C : ℕ) :
    ∀ᶠ L : ℕ in atTop, C*L < (Nat.nth Nat.Prime (L / 4)) := by
  let B : ℕ := C+1
  have hB : 0 < (B : ℝ) := by dsimp [B]; positivity
  have ht : Tendsto (fun L : ℕ => (B : ℝ)*(L : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hB tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one),
    hlog.eventually (eventually_ge_atTop (8*(Real.log 4+1)*B)),
    eventually_ge_atTop 8] with L hp hl hL
  change 8*(Real.log 4+1)*(B : ℝ) ≤ Real.log ((B : ℝ)*(L : ℝ)) at hl
  have hlog4 : 0 < Real.log 4 + 1 := by positivity
  have hlogpos : 0 < Real.log ((B : ℝ)*(L : ℝ)) :=
    lt_of_lt_of_le (by positivity) hl
  have h8 : 8 * (Nat.primeCounting (B*L) : ℝ) ≤ L := by
    change (Nat.primeCounting ⌊(B : ℝ)*(L : ℝ)⌋₊ : ℝ) ≤ _ at hp
    rw [← Nat.cast_mul, Nat.floor_natCast, Nat.cast_mul] at hp
    calc
      _ ≤ 8*((Real.log 4 + 1)*((B : ℝ)*(L : ℝ))/Real.log ((B : ℝ)*(L : ℝ))) := by linarith
      _ ≤ L := by
        rw [← mul_div_assoc, div_le_iff₀ hlogpos]
        nlinarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have h8n : 8 * Nat.primeCounting (B*L) ≤ L := by exact_mod_cast h8
  by_contra! h
  have hh : (Nat.nth Nat.Prime (L / 4)) ≤ B*L+1 := by
    have : C*L ≤ B*L := Nat.mul_le_mul_right L (by dsimp [B]; omega)
    omega
  have hm := Nat.monotone_primeCounting' hh
  change Nat.primeCounting' ((Nat.nth Nat.Prime (L / 4))) ≤ Nat.primeCounting (B*L) at hm
  rw [Nat.primeCounting'_nth_eq] at hm
  omega

theorem interval_scale_tends {ε : ℝ} (h : 0 < ε) :
    Tendsto (fun x : ℕ => ⌈(x : ℝ)^ε⌉₊) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop)

theorem pow_scale {x n : ℕ} {ε : ℝ} (hx : 1 ≤ x) (hn : 0 < n)
    (hε : 1 / (n : ℝ) ≤ ε) :
    x ≤ ⌈(x : ℝ)^ε⌉₊ ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have he : (1 : ℝ) ≤ ε * (n : ℝ) := (div_le_iff₀ hn').mp hε
  have ha := Real.rpow_le_rpow_of_exponent_le h1 he
  have hb : (0 : ℝ) ≤ (x : ℝ)^ε := Real.rpow_nonneg (by positivity) _
  rw [Real.rpow_one, Real.rpow_mul (by positivity), Real.rpow_natCast] at ha
  have hc := ha.trans (pow_le_pow_left₀ hb (Nat.le_ceil _) n)
  exact_mod_cast hc

theorem forced_multiple {x L y d k : ℕ} (hL : 2 ≤ L)
    (hx : x < y) (hy : y ≤ x+32*L) (hd : 4*L < d) (he : y = k*(d*d)) :
    k = x/(d*d) + 1 ∧ y = ((x / (d*d) + 1) * (d*d)) := by
  have hq : 32*L < d*d := by
    have h₁ := Nat.mul_self_le_mul_self (show 4*L+1 ≤ d by omega)
    have h₂ := Nat.mul_le_mul_left L hL
    nlinarith
  cases k with
  | zero => simp_all
  | succ t =>
    have hdv : x/(d*d) = t := Nat.div_eq_of_lt_le (by
      rw [he, Nat.succ_mul] at hy
      omega) (by simpa [he] using hx)
    simp [hdv, he]

theorem square_part_unique {t u m n : ℕ} (ht : t ≠ 0) (hu : u ≠ 0)
    (hm : Squarefree m) (hn : Squarefree n) (h : t^2*m = u^2*n) : t = u := by
  apply Nat.eq_of_factorization_eq ht hu
  intro p
  have e := congrArg (fun a : ℕ => a.factorization p) h
  simp only [Nat.factorization_mul (pow_ne_zero _ ht) hm.ne_zero,
    Nat.factorization_mul (pow_ne_zero _ hu) hn.ne_zero, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at e
  have h₁ := hm.natFactorization_le_one p
  have h₂ := hn.natFactorization_le_one p
  omega

theorem card_shell {x h t : ℕ} (ht : 0 < t) : (((((Ioc (x / t^2) ((x+h) / t^2)).filter Squarefree)).image (fun m => t^2*m))).card = (((Ioc (x / t^2) ((x+h) / t^2)).filter Squarefree)).card := by
  apply card_image_of_injOn
  intro m _ n _ he
  exact Nat.eq_of_mul_eq_mul_left (pow_pos ht 2) he

theorem shell_in_interval {x h t : ℕ} (ht : 0 < t) :
    ((((Ioc (x / t^2) ((x+h) / t^2)).filter Squarefree)).image (fun m => t^2*m)) ⊆ Ioc x (x+h) := by
  intro y hy
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hy
  have hs := mem_Ioc.mp (mem_filter.mp hm).1
  exact mem_Ioc.mpr ⟨by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (pow_pos ht 2)).mp hs.1,
    by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (pow_pos ht 2)).mp hs.2⟩

theorem distinct_shells (x h T : ℕ) :
    (↑(Icc 1 T) : Set ℕ).PairwiseDisjoint ((fun (t : ℕ) => (((Ioc (x / t^2) ((x+h) / t^2)).filter Squarefree)).image (fun m => t^2*m))) := by
  intro t ht u hu hne
  apply disjoint_left.mpr
  intro y hy hz
  obtain ⟨m, hm, hmy⟩ := mem_image.mp hy
  obtain ⟨n, hn, hny⟩ := mem_image.mp hz
  exact hne (square_part_unique (by have := (mem_Icc.mp ht).1; omega)
    (by have := (mem_Icc.mp hu).1; omega)
    (mem_filter.mp hm).2 (mem_filter.mp hn).2 (hmy.trans hny.symm))

theorem disjoint_bad_shell {x h T t : ℕ} (ht : t ∈ Icc 1 T) :
    Disjoint (((Ioc x (x+h)).filter (fun y => ∃ d ∈ y.primeFactors, T < d ∧ d*d ∣ y))) (((((Ioc (x / t^2) ((x+h) / t^2)).filter Squarefree)).image (fun m => t^2*m))) := by
  apply disjoint_left.mpr
  intro y hy hz
  obtain ⟨_, d, hp, hd, hdvd⟩ := mem_filter.mp hy
  obtain ⟨m, hm, hmy⟩ := mem_image.mp hz
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have hpos := (mem_Icc.mp ht).1
  have hupper := (mem_Icc.mp ht).2
  have hcop : d.Coprime t := hprime.coprime_iff_not_dvd.mpr fun hdiv => by
    have := Nat.le_of_dvd hpos hdiv
    omega
  have hcop2 : (d^2).Coprime (t^2) := hcop.pow 2 2
  have hdiv2 : d^2 ∣ t^2*m := by rw [hmy, pow_two]; exact hdvd
  have hdm := hcop2.dvd_of_dvd_mul_left hdiv2
  exact (Nat.squarefree_iff_prime_squarefree.mp (mem_filter.mp hm).2 d hprime) (by simpa [pow_two] using hdm)

theorem squarefree_mass_bound (x h T : ℕ) :
    (((Ioc x (x+h)).filter (fun y => ∃ d ∈ y.primeFactors, T < d ∧ d*d ∣ y))).card + ∑ t ∈ Icc 1 T, (((Ioc (x / t^2) ((x+h) / t^2)).filter Squarefree)).card ≤ h := by
  let U := (Icc 1 T).biUnion ((fun (t : ℕ) => (((Ioc (x / t^2) ((x+h) / t^2)).filter Squarefree)).image (fun m => t^2*m)))
  have hi : ((Ioc x (x+h)).filter (fun y => ∃ d ∈ y.primeFactors, T < d ∧ d*d ∣ y)) ∪ U ⊆ Ioc x (x+h) := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact (mem_filter.mp hy).1
    · obtain ⟨t, ht, hy⟩ := mem_biUnion.mp hy
      exact shell_in_interval (mem_Icc.mp ht).1 hy
  have hdis : Disjoint (((Ioc x (x+h)).filter (fun y => ∃ d ∈ y.primeFactors, T < d ∧ d*d ∣ y))) U := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨t, ht, hz⟩ := mem_biUnion.mp hz
    exact disjoint_left.mp (disjoint_bad_shell ht) hy hz
  have hu : U.card = ∑ t ∈ Icc 1 T, (((Ioc (x / t^2) ((x+h) / t^2)).filter Squarefree)).card := by
    rw [show U = (Icc 1 T).biUnion ((fun (t : ℕ) => (((Ioc (x / t^2) ((x+h) / t^2)).filter Squarefree)).image (fun m => t^2*m))) from rfl, card_biUnion (distinct_shells x h T)]
    exact sum_congr rfl (fun t ht => card_shell (mem_Icc.mp ht).1)
  have hb := card_le_card hi
  rw [card_union_of_disjoint hdis, hu, Nat.card_Ioc] at hb
  omega

theorem nineteen_weights : ∑ t ∈ Icc 1 19, 607900 / t^2 = (968780 : ℕ) := by decide

theorem weight_below_density : (6079 : ℝ)/10000 < 6/Real.pi^2 := by
  apply (lt_div_iff₀ (by positivity : (0 : ℝ) < Real.pi^2)).mpr
  nlinarith [mul_pos (sub_pos.mpr Real.pi_lt_d4) (show 0 < 3.1416 + Real.pi by positivity)]

theorem nineteen_shells {x L : ℕ} (hd : (∀ t ∈ Icc 1 19, (607900 / t^2) * (32*L) ≤ 1000000 * (((Ioc (x / t^2) ((x+(32*L)) / t^2)).filter Squarefree)).card)) : (((Ioc x (x+(32*L))).filter (fun y => ∃ d ∈ y.primeFactors, 19 < d ∧ d*d ∣ y))).card ≤ L := by
  have hs := sum_le_sum hd
  rw [← sum_mul, ← mul_sum, nineteen_weights] at hs
  have hb := squarefree_mass_bound x (32*L) 19
  omega

/-- The smaller denominators vanish already at the fourth-root interval scale. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/4 → ∀ᶠ x : ℕ in atTop,
    let L := ⌈(x : ℝ)^ε⌉₊
    let D := Nat.nth Nat.Prime (L / 4)
    let primes := (Icc D (x + 32*L)).filter (fun d =>
      let k := x / (d*d) + 1
      d.Prime ∧ d ≤ k ∧ k*(d*d) ≤ x + 32*L)
    let dense := ∀ t ∈ Icc 1 19,
      let J := Ioc (x / t^2) ((x + 32*L) / t^2)
      (607900 / t^2) * (32*L) ≤ 1000000 * (J.filter Squarefree).card
    ¬ dense → 8 * (primes.filter (fun d => d^4 ≤ x)).card ≤ 3*L

/-- The complementary denominators vanish at the cube-root interval scale. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/3 → ∀ᶠ x : ℕ in atTop,
    let L := ⌈(x : ℝ)^ε⌉₊
    let D := Nat.nth Nat.Prime (L / 4)
    let primes := (Icc D (x + 32*L)).filter (fun d =>
      let k := x / (d*d) + 1
      d.Prime ∧ d ≤ k ∧ k*(d*d) ≤ x + 32*L)
    let dense := ∀ t ∈ Icc 1 19,
      let J := Ioc (x / t^2) ((x + 32*L) / t^2)
      (607900 / t^2) * (32*L) ≤ 1000000 * (J.filter Squarefree).card
    ¬ dense → 8 * (primes.filter (fun d => x < d^4)).card ≤ 3*L

theorem positions_in_bad {x L : ℕ} (hL : 19 ≤ 4*L) :
    ((Ioc x (x + 32*L)).filter (fun y => ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ 4*L < d ∧ d ≤ max (32*L) k)) ⊆ ((Ioc x (x+(32*L))).filter (fun y => ∃ d ∈ y.primeFactors, 19 < d ∧ d*d ∣ y)) := by
  intro y hy
  simp only [mem_filter] at hy
  obtain ⟨hi, d, hp, k, _, he, hd, _⟩ := hy
  exact mem_filter.mpr ⟨hi, d, hp, by omega, ⟨k, by simpa [Nat.mul_comm] using he⟩⟩

theorem position_bound {x L : ℕ} (hL : 2 ≤ L) (hcut : 32*L < (Nat.nth Nat.Prime (L / 4))) :
    (((Ioc x (x + 32*L)).filter (fun y => ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ 4*L < d ∧ d ≤ max (32*L) k))).card ≤ L/4 + (((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L))).card := by
  let P := (range ((Nat.nth Nat.Prime (L / 4)))).filter Nat.Prime
  have hsub : ((Ioc x (x + 32*L)).filter (fun y => ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ 4*L < d ∧ d ≤ max (32*L) k)) ⊆ (P ∪ ((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L))).image ((fun (d : ℕ) => (x / (d*d) + 1) * (d*d))) := by
    intro y hy
    simp only [mem_filter, mem_Ioc] at hy
    obtain ⟨⟨hxy, hyu⟩, d, hp, k, _, he, hd, hk⟩ := hy
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hh := forced_multiple hL hxy hyu hd he
    apply mem_image.mpr
    refine ⟨d, ?_, hh.2.symm⟩
    by_cases h : d < (Nat.nth Nat.Prime (L / 4))
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h, hprime⟩)
    · apply mem_union_right _
      have hdy : d ≤ y := Nat.le_of_dvd (by omega) hdvd
      have hdk : d ≤ k := by omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        hprime, hh.1 ▸ hdk, hh.2 ▸ hyu⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ ≤ _ := card_union_le P (((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L)))
    _ = _ := by rw [show P.card = L/4 from prime_budget L]

theorem candidate_cube {x L d : ℕ} (hd : d ∈ ((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L))) :
    d^3 ≤ x + 32*L := by
  obtain ⟨_, _, hk, hy⟩ := mem_filter.mp hd
  calc
    _ = d * (d*d) := by ring
    _ ≤ (x/(d*d) + 1) * (d*d) := Nat.mul_le_mul_right _ hk
    _ ≤ _ := hy

theorem empty_quartic {x L : ℕ} (hc : 32*L < (Nat.nth Nat.Prime (L / 4))) (hx : x ≤ L^4) :
    ((((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L))).filter (fun d => d^4 ≤ x)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hmem, hpow⟩ := mem_filter.mp hd
  have hlow := (mem_Icc.mp (mem_filter.mp hmem).1).1
  have hp : L^4 < d^4 := by gcongr; omega
  omega

theorem empty_cubic {x L : ℕ} (hc : 32*L < (Nat.nth Nat.Prime (L / 4))) (hx : x ≤ L^3) :
    ((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  have hlow := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hpow : (32*L+1)^3 ≤ d^3 := by gcongr; omega
  have hupper := candidate_cube hd
  nlinarith [Nat.zero_le (L^3), Nat.zero_le (L^2)]

/-- A finite cube test can also be used below the fixed exponent 1/3. -/
theorem prime_cube_test {x L : ℕ} (hL : 2 ≤ L) (hc : 32*L < (Nat.nth Nat.Prime (L / 4)))
    (h : x+32*L < ((Nat.nth Nat.Prime (L / 4)))^3) : (((Ioc x (x + 32*L)).filter (fun y => ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ 4*L < d ∧ d ≤ max (32*L) k))).card ≤ L/4 := by
  have he : ((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hlow := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hpow : ((Nat.nth Nat.Prime (L / 4)))^3 ≤ d^3 := by gcongr
    have := candidate_cube hd
    omega
  simpa [he] using position_bound (x := x) hL hc

theorem range_at_one_third {ε : ℝ} (hε : 1/3 ≤ ε) :
    ∀ᶠ x : ℕ in atTop, (((Ioc x (x + 32*⌈(x : ℝ)^ε⌉₊)).filter (fun y => ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ 4*⌈(x : ℝ)^ε⌉₊ < d ∧ d ≤ max (32*⌈(x : ℝ)^ε⌉₊) k))).card ≤ ⌈(x : ℝ)^ε⌉₊ / 4 := by
  have hεpos : 0 < ε := by linarith
  have ht := interval_scale_tends hεpos
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 2),
    ht.eventually (cutoff_superlinear 32)] with x hx hL hc
  let L := ⌈(x : ℝ)^ε⌉₊
  have hpow : x ≤ L^3 := pow_scale hx (by decide) (by simpa using hε)
  simpa [empty_cubic hc hpow] using (position_bound (x := x) hL hc)

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R2.H1 := by
  intro hsmall hlarge
  suffices hall : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((Ioc x (x + 32*⌈(x : ℝ)^ε⌉₊)).filter (fun y => ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ 4*⌈(x : ℝ)^ε⌉₊ < d ∧ d ≤ max (32*⌈(x : ℝ)^ε⌉₊) k))).card ≤ ⌈(x : ℝ)^ε⌉₊ by
    intro ε hε
    filter_upwards [hall ε hε] with x hx
    dsimp only
    refine (card_le_card ?_).trans hx
    intro y hy
    simpa only [mem_filter, mem_Ioc] using hy
  intro ε hε
  by_cases hthird : 1/3 ≤ ε
  · filter_upwards [range_at_one_third hthird] with x hx
    exact hx.trans (Nat.div_le_self _ _)
  have hε3 : ε < 1/3 := lt_of_not_ge hthird
  have ht := interval_scale_tends hε
  have hs : ∀ᶠ x : ℕ in atTop,
      let L := ⌈(x : ℝ)^ε⌉₊
      ¬ (∀ t ∈ Icc 1 19, (607900 / t^2) * (32*L) ≤ 1000000 * (((Ioc (x / t^2) ((x+(32*L)) / t^2)).filter Squarefree)).card) → 8 * ((((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L))).filter (fun d => d^4 ≤ x)).card ≤ 3*L := by
    by_cases h : ε < 1/4
    · exact hsmall ε hε h
    · filter_upwards [eventually_ge_atTop 1, ht.eventually (cutoff_superlinear 32)] with x hx hc
      let L := ⌈(x : ℝ)^ε⌉₊
      have hpow : x ≤ L^4 := pow_scale hx (by decide) (by push_cast; linarith)
      simp [empty_quartic hc hpow]
  filter_upwards [hs, hlarge ε hε hε3, ht.eventually (eventually_ge_atTop 5),
    ht.eventually (cutoff_superlinear 32)] with x hlo hhi hL hc
  let L := ⌈(x : ℝ)^ε⌉₊
  change (((Ioc x (x + 32*L)).filter (fun y => ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ 4*L < d ∧ d ≤ max (32*L) k))).card ≤ L
  by_cases hd : (∀ t ∈ Icc 1 19, (607900 / t^2) * (32*L) ≤ 1000000 * (((Ioc (x / t^2) ((x+(32*L)) / t^2)).filter Squarefree)).card)
  · exact (card_le_card (positions_in_bad (by change 5 ≤ L at hL; omega))).trans (nineteen_shells hd)
  specialize hlo hd
  specialize hhi hd
  change 8 * ((((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L))).filter (fun d => d^4 ≤ x)).card ≤ 3*L at hlo
  change 8 * ((((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L))).filter (fun d => x < d^4)).card ≤ 3*L at hhi
  have h := (((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L))).card_filter_add_card_filter_not (fun d => d^4 ≤ x)
  simp only [not_le] at h
  have hh := position_bound (x := x) (show 2 ≤ L by change 5 ≤ L at hL; omega) hc
  change (((Ioc x (x + 32*L)).filter (fun y => ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ 4*L < d ∧ d ≤ max (32*L) k))).card ≤ L/4 + (((Icc ((Nat.nth Nat.Prime (L / 4))) (x + 32*L)).filter (fun d => d.Prime ∧ d ≤ x / (d*d) + 1 ∧ ((x / (d*d) + 1) * (d*d)) ≤ x + 32*L))).card at hh
  omega

end OMA.R_Erdos208_erdos_208_parts_i_R2_H1_R1

