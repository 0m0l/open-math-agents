import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1

/-! The Fermat-7 repeated-prime kernel has size at most eleven, or seven in the absence
of simple 16381. The chain estimate first limits the case without simple 8191 to kernels
of size three and four. In those two cases, the parity of the allowed successors and
compositeness certificates give a strict deficit in the abundancy product. -/

namespace FermatSeven

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1

theorem card_ge_three_of_two_large_members {S : Finset ℕ} {x y : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hxg : 100000 ≤ x) (hyg : 100000 ≤ y)
    (hthick : (5001 : ℚ) / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : 3 ≤ S.card := by
  have hsub : ({x, y} : Finset ℕ) ⊆ S := Finset.insert_subset_iff.mpr
    ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
  have hc : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hne
  by_contra! hsmall
  have heq : {x, y} = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq, Finset.prod_pair hne] at hthick
  have bound (z : ℕ) (hz : 100000 ≤ z) : (1 : ℚ) + 5 / (z : ℚ) ≤ 1 + 5 / 100000 := by
    have hzq : (100000 : ℚ) ≤ z := by exact_mod_cast hz
    gcongr
  have hh := mul_le_mul (bound x hxg) (bound y hyg) (by positivity) (by norm_num)
  norm_num at hh
  linarith

theorem kernel_card_lower {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq1 : 59649589127497217 ^ 16 ∣ n) (hq2 : 5704689200685129054721 ^ 8 ∣ n)
    (hthick : (5001 : ℚ) / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : 3 ≤ S.card := by
  have hq1S : 59649589127497217 ∈ S := (hS _).mpr
    ⟨prime_59649589127497217, by norm_num, (pow_dvd_pow _ (by decide : 2 ≤ 16)).trans hq1⟩
  have hq2S : 5704689200685129054721 ∈ S := (hS _).mpr
    ⟨prime_5704689200685129054721, by norm_num, (pow_dvd_pow _ (by decide : 2 ≤ 8)).trans hq2⟩
  exact card_ge_three_of_two_large_members hq1S hq2S (by norm_num) (by norm_num) (by norm_num) hthick

theorem kernel_floor_linear {S : Finset ℕ}
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) : 2101 * S.card + 6299 ≤ 4 * z := by
  let f (w : ℕ) : ℚ := ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))
  have hpos (w : ℕ) (hw : w ∈ S) : 0 < (w : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hadm w hw
    linarith
  have hf (w : ℕ) (hw : w ∈ S) : 1 ≤ f w := by
    dsimp [f]
    rw [one_le_div (hpos w hw)]
    have h : 0 ≤ (S.card : ℚ) := by positivity
    linarith
  have hle := Finset.prod_le_prod_of_subset_of_one_le
    (f := f) (Finset.singleton_subset_iff.mpr hz)
    (fun w hw => zero_le_one.trans (hf w (Finset.singleton_subset_iff.mpr hz hw)))
    (fun w hw _ => hf w hw)
  rw [Finset.prod_singleton] at hle
  have hbound : f z ≤ (2101 : ℚ) / 2097 := hle.trans hcap
  dsimp [f] at hbound
  rw [div_le_iff₀ (hpos z hz)] at hbound
  have h : (2101 : ℚ) * S.card + 6299 ≤ 4 * z := by linarith
  exact_mod_cast h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem small_prime_certificate : ∀ q ∈ Finset.Icc 2100 6300,
    Nat.Prime q → q ≠ 3967 → ∃ p ∈ (q + 1).primeFactors,
      p ≠ 2 ∧ ((p < 2100 ∧ p ≠ 31 ∧ p ≠ 223 ∧ p ≠ 607) ∨ p ^ 2 ∣ q + 1 ∨
        (2100 ≤ p ∧ p ≤ 3150 ∧ p < q)) := by
  let witness (q : ℕ) : ℕ :=
    let oddPart := (q + 1) / Nat.gcd (q + 1) 8192
    Nat.minFac (oddPart / Nat.gcd oddPart (31 * 223 * 607))
  let valid (q : ℕ) : Prop :=
    let p := witness q
    p.minFac = p ∧ 1 < p ∧ p ∣ q + 1 ∧ p ≠ 2 ∧
      ((p < 2100 ∧ p ≠ 31 ∧ p ≠ 223 ∧ p ≠ 607) ∨ p ^ 2 ∣ q + 1 ∨
        (2100 ≤ p ∧ p ≤ 3150 ∧ p < q))
  let inst (q : ℕ) : Decidable (q.minFac ≠ q ∨ q = 3967 ∨ valid q) := by
    unfold valid
    infer_instance
  let test (q : ℕ) : Bool := @decide _ (inst q)
  have checked : (List.range' 2100 4201).all test = true := by decide +kernel
  intro q hq hqp hqx
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hq
  have h := List.all_eq_true.mp checked q (List.mem_range'_1.mpr ⟨hlo, by omega⟩)
  change @decide _ (inst q) = true at h
  rcases of_decide_eq_true h with h | h | h
  · exact False.elim (h hqp.minFac_eq)
  · exact False.elim (hqx h)
  · obtain ⟨hmin, hpos, hdvd, hp2, hbad⟩ := h
    have hp : (witness q).Prime := Nat.prime_def_minFac.mpr ⟨hpos, hmin⟩
    exact ⟨witness q, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩, hp2, hbad⟩

theorem small_simple_excluded {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 3151 ≤ z)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (h3967 : ¬3967 ∣ n) :
    ∀ q : ℕ, 2100 ≤ q → q ≤ 6300 → q.Prime → q ∣ n → q ^ 2 ∣ n := by
  have not_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 3151) : ¬p ^ 2 ∣ n := by
    intro hpq
    exact (not_le_of_gt hlt) (hfloor p ((hS p).mpr ⟨hp, hp2, hpq⟩))
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro hqlo hqhi hq hqn
    by_contra hqsq
    have hq3967 : q ≠ 3967 := by rintro rfl; exact h3967 hqn
    obtain ⟨p, hp, hp2, hbad⟩ :=
      small_prime_certificate q (Finset.mem_Icc.mpr ⟨hqlo, hqhi⟩) hq hq3967
    obtain ⟨hpprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hfq := simple_fact hn.2.ne' hq hqn hqsq
    have hprod := ufactor_dvd hn hq hqn
    rw [hfq, pow_one] at hprod
    have hpn := odd_prime_dvd hpprime hp2 (hpd.trans hprod)
    rcases hbad with ⟨hplt, hn31, hn223, hn607⟩ | hpsq | ⟨hplo, hphi, hpq⟩
    · have blocked {c v : ℕ} (hpc : p = c) (hcsmall : c < 128) (hvp : v.Prime) (hv2 : v ≠ 2)
          (hvsmall : v < 2100) (hvn : v ∣ n) (hcv : c ∣ v + 1) : False := by
        have hcv' : p ∣ v + 1 := hpc ▸ hcv
        have hp128 : p < 128 := hpc ▸ hcsmall
        have hv3151 : v < 3151 := hvsmall.trans (by decide)
        have hqv : q ≠ v := (hvsmall.trans_le hqlo).ne'
        have h := dup_layer (n := n) (z := q) (c := p) (p := v) (d := 1)
          hn hS hadm hpprime hp2 hp128 hvp hvn (not_sq hvp hv2 hv3151)
          hcv' hq hqv hqn (by simpa using hpd)
        exact h (by simp [hfq])
      rcases hw p hpprime hpn hplt with e | e | e | e | e | e | e | e
      · exact hp2 e
      · exact blocked e (by decide) (by norm_num) (by decide) (by decide) h5 (by decide)
      · exact blocked e (by decide) (by norm_num) (by decide) (by decide) h19 (by decide)
      · exact blocked e (by decide) (by norm_num) (by decide) (by decide) h223 (by decide)
      · exact blocked e (by decide) (by norm_num) (by decide) (by decide) h607 (by decide)
      · exact hn31 e
      · exact hn223 e
      · exact hn607 e
    · have hc : Nat.Coprime p 2 := (Nat.coprime_primes hpprime Nat.prime_two).mpr hp2
      have hs : p ^ 2 ∣ n := (hc.pow_left 2).dvd_of_dvd_mul_left (hpsq.trans hprod)
      have hlt : p < 3151 := by
        by_contra! hpge
        have hle := Nat.le_of_dvd (Nat.succ_pos q) hpsq
        have hh := (Nat.pow_le_pow_left hpge 2).trans (hle.trans (Nat.succ_le_succ hqhi))
        exact (by decide : ¬3151 ^ 2 ≤ 6301) hh
      exact not_sq hpprime hp2 hlt hs
    · exact not_sq hpprime hp2 (hphi.trans_lt (by decide))
        (ih p hpq hplo (hphi.trans (by decide)) hpprime hpn)

theorem no_prime_2100_to_3150 {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, 3151 ≤ z)
    (hsmall : ∀ q : ℕ, 2100 ≤ q → q ≤ 6300 → q.Prime → q ∣ n → q ^ 2 ∣ n)
    {q : ℕ} (hlo : 2100 ≤ q) (hhi : q ≤ 3150) (hq : q.Prime) : ¬q ∣ n := by
  intro hqn
  have := hfloor q ((hS q).mpr ⟨hq, by omega, hsmall q hlo (by omega) hq hqn⟩)
  omega

theorem one_add_sum_le_prod {S : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ z ∈ S, 0 ≤ f z) :
    1 + ∑ z ∈ S, f z ≤ ∏ z ∈ S, (1 + f z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hfa := hf a (Finset.mem_insert_self a T)
    have hft : ∀ z ∈ T, 0 ≤ f z := fun z hz => hf z (Finset.mem_insert_of_mem hz)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      1 + (f a + ∑ z ∈ T, f z) ≤ (1 + f a) * (1 + ∑ z ∈ T, f z) := by
        nlinarith [mul_nonneg hfa (Finset.sum_nonneg hft)]
      _ ≤ (1 + f a) * ∏ z ∈ T, (1 + f z) := by
        gcongr
        exact ih hft

theorem prod_le_inv_one_sub_sum {S : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ z ∈ S, 0 ≤ f z) (hs : ∑ z ∈ S, f z < 1) :
    ∏ z ∈ S, (1 + f z) ≤ 1 / (1 - ∑ z ∈ S, f z) := by
  apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hfa := hf a (Finset.mem_insert_self a T)
    have hft : ∀ z ∈ T, 0 ≤ f z := fun z hz => hf z (Finset.mem_insert_of_mem hz)
    rw [Finset.sum_insert ha] at hs
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hpt : 0 ≤ ∏ z ∈ T, (1 + f z) := Finset.prod_nonneg fun z hz => by linarith [hft z hz]
    have hstep : (1 + f a) * (1 - (f a + ∑ z ∈ T, f z)) ≤ 1 - ∑ z ∈ T, f z := by
      nlinarith [sq_nonneg (f a), mul_nonneg hfa (Finset.sum_nonneg hft)]
    calc
      (1 + f a) * (∏ z ∈ T, (1 + f z)) * (1 - (f a + ∑ z ∈ T, f z))
          = (∏ z ∈ T, (1 + f z)) * ((1 + f a) * (1 - (f a + ∑ z ∈ T, f z))) := by ring
      _ ≤ (∏ z ∈ T, (1 + f z)) * (1 - ∑ z ∈ T, f z) := mul_le_mul_of_nonneg_left hstep hpt
      _ ≤ 1 := ih hft (by linarith)

theorem kernel_reciprocal_sum_bound {S : Finset ℕ}
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∑ z ∈ S, 1 / (z : ℚ) ≤ 4 / (2097 * ((S.card : ℚ) + 3)) := by
  let f (z : ℕ) : ℚ := (S.card + 3 : ℚ) / ((z : ℚ) - 2 - S.card)
  have hc : (0 : ℚ) ≤ S.card := by positivity
  have hpos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hadm z hz
    linarith
  have hprod : ∏ z ∈ S, (1 + f z) ≤ (2101 : ℚ) / 2097 := by
    convert hcap using 1
    apply Finset.prod_congr rfl
    intro z hz
    dsimp [f]
    field_simp [(hpos z hz).ne']
    ring
  have hsum := (one_add_sum_le_prod (S := S) (f := f)
    (fun z hz => div_nonneg (by positivity) (hpos z hz).le)).trans hprod
  have hcomp : (S.card + 3 : ℚ) * (∑ z ∈ S, 1 / (z : ℚ)) ≤ ∑ z ∈ S, f z := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (hpos z hz) (by linarith)
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

theorem smooth_reciprocal_sum_bound {S U : Finset ℕ}
    (hS : ∀ z ∈ S, 2 ≤ z)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u.primeFactors ⊆ S) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹ := by
  classical
  let M := U.sup (fun u => S.sup u.factorization) + 1
  let decode (a : S → Fin M) : ℕ := ∏ z : S, (z : ℕ) ^ (a z : ℕ)
  have hsub : U ⊆ (Finset.univ : Finset (S → Fin M)).image decode := by
    intro u hu
    let a (z : S) : Fin M := ⟨u.factorization z,
      Nat.lt_succ_of_le ((Finset.le_sup (f := u.factorization) z.property).trans
        (Finset.le_sup (f := fun v => S.sup v.factorization) hu))⟩
    apply Finset.mem_image.mpr
    refine ⟨a, Finset.mem_univ _, ?_⟩
    have hf := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self (hU u hu).1
    have hp : (∏ z ∈ u.primeFactors, z ^ u.factorization z) = ∏ z ∈ S, z ^ u.factorization z := by
      apply Finset.prod_subset (hU u hu).2
      intro z _ hz
      have hz' : z ∉ u.factorization.support := by simpa only [Nat.support_factorization] using hz
      simp [Finsupp.notMem_support_iff.mp hz']
    rw [hp] at hf
    exact (Finset.prod_coe_sort S (fun z : ℕ => z ^ u.factorization z)).trans hf
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun u : ℕ => (1 : ℚ) / u)
    hsub (fun _ _ _ => by positivity)).trans
      (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity))
  refine hsum.trans ?_
  have hval (a : S → Fin M) : (1 : ℚ) / (decode a : ℚ) =
      ∏ z : S, (1 / ((z : ℕ) : ℚ)) ^ (a z : ℕ) := by
    simp only [decode, Nat.cast_prod, Nat.cast_pow, div_pow, one_pow]
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  simp_rw [hval]
  rw [← Fintype.prod_sum (fun (z : S) (j : Fin M) => (1 / ((z : ℕ) : ℚ)) ^ (j : ℕ)),
    ← Finset.prod_coe_sort S (fun z => (1 - 1 / (z : ℚ))⁻¹)]
  apply Finset.prod_le_prod
  · intro z _
    exact Finset.sum_nonneg fun i _ => by positivity
  · intro z _
    rw [Fin.sum_univ_eq_sum_range (fun i => ((1 : ℚ) / z) ^ i)]
    have hzq : (2 : ℚ) ≤ (z : ℕ) := by exact_mod_cast hS z z.property
    have hlt : (1 : ℚ) / (z : ℕ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    simpa only [Nat.Ico_zero_eq_range, pow_zero, one_div] using
      geom_sum_Ico_le_of_lt_one (m := 0) (n := M) (div_nonneg zero_le_one (by positivity)) hlt

theorem geometric_successor_sum_bound_at {Q : Finset ℕ} {u b : ℕ}
    (hQ : ∀ q ∈ Q, ∃ k : ℕ, q + 1 = 2 ^ (2 * k + b) * u) :
    ∑ q ∈ Q, 1 / ((q : ℚ) + 1) ≤ (1 / (2 ^ b * (u : ℚ))) * (4 / 3) := by
  classical
  let k (q : Q) := (hQ q q.property).choose
  have hk (q : Q) : (q : ℕ) + 1 = 2 ^ (2 * k q + b) * u := (hQ q q.property).choose_spec
  have hkinj : Function.Injective k := by
    intro q q' he
    apply Subtype.ext
    exact Nat.add_right_cancel ((hk q).trans (by rw [he, ← hk q']))
  let T := Finset.univ.image k
  let M := T.sup id + 1
  have hT : T ⊆ Finset.range M := fun t ht => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))
  have hpow : ∑ t ∈ T, ((1 : ℚ) / 4) ^ t ≤ 4 / 3 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans ?_
    have hgeo := geom_sum_Ico_le_of_lt_one (x := (1 : ℚ) / 4) (m := 0) (n := M)
      (by norm_num) (by norm_num)
    rw [Nat.Ico_zero_eq_range, pow_zero] at hgeo
    exact hgeo.trans_eq (by norm_num)
  let C : ℚ := 1 / (2 ^ b * (u : ℚ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have heval (q : Q) : 1 / ((q : ℕ) + (1 : ℚ)) = C * ((1 : ℚ) / 4) ^ k q := by
    have hq : ((q : ℕ) : ℚ) + 1 = 2 ^ (2 * k q + b) * (u : ℚ) := by exact_mod_cast hk q
    rw [hq, pow_add, pow_mul]
    change (1 : ℚ) / (4 ^ k q * 2 ^ b * ↑u) = C * (1 / 4) ^ k q
    simp [C, mul_assoc, mul_comm]
  rw [← Finset.sum_coe_sort Q (fun q : ℕ => 1 / ((q : ℚ) + 1))]
  calc
    ∑ q : Q, 1 / ((q : ℕ) + (1 : ℚ)) = ∑ t ∈ T, C * ((1 : ℚ) / 4) ^ t := by
      rw [show T = Finset.univ.image k from rfl, Finset.sum_image hkinj.injOn]
      exact Finset.sum_congr rfl fun q _ => heval q
    _ = C * ∑ t ∈ T, ((1 : ℚ) / 4) ^ t := by rw [Finset.mul_sum]
    _ ≤ C * (4 / 3) := mul_le_mul_of_nonneg_left hpow hC

theorem geometric_successor_sum_bound {Q : Finset ℕ} {u b : ℕ}
    (hu : 0 < u) (hb : 1 ≤ b)
    (hQ : ∀ q ∈ Q, ∃ k : ℕ, q + 1 = 2 ^ (2 * k + b) * u) :
    ∑ q ∈ Q, 1 / ((q : ℚ) + 1) ≤ 2 / (3 * (u : ℚ)) := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ b := by
    simpa using pow_le_pow_right₀ (show (1 : ℚ) ≤ 2 by norm_num) hb
  refine (geometric_successor_sum_bound_at hQ).trans ?_
  calc
    (1 / ((2 : ℚ) ^ b * u)) * (4 / 3) ≤ (1 / (2 * (u : ℚ))) * (4 / 3) := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right h2 huq.le)
    _ = 2 / (3 * (u : ℚ)) := by
      field_simp
      norm_num

theorem two_pow_mod_three (a : ℕ) : 2 ^ a % 3 = 1 + a % 2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod, ih, show 2 % 3 = 2 by decide]
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h | h <;> rw [h] <;> omega

theorem successor_exponent_parity {q u : ℕ} (hEven : 2 ∣ q + 1) (hmod : (q + 1) % 3 = 2)
    (he : (q + 1) / 2 ^ (q + 1).factorization 2 = u) :
    ∃ k : ℕ, q + 1 = 2 ^ (2 * k + (if u % 3 = 1 then 1 else 2)) * u := by
  let a := (q + 1).factorization 2
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) hEven
  have hqeq : q + 1 = 2 ^ a * u := by
    rw [← he]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm
  have hm : ((1 + a % 2) * (u % 3)) % 3 = 2 := by
    rw [← two_pow_mod_three, ← Nat.mul_mod, ← hqeq]
    exact hmod
  have hpar : a % 2 = 0 ∨ a % 2 = 1 := by omega
  obtain ha0 | ha1 := hpar
  · rw [ha0, add_zero, one_mul, Nat.mod_mod] at hm
    have hsplit : a = 2 * ((a - 2) / 2) + 2 := by omega
    refine ⟨(a - 2) / 2, ?_⟩
    rw [if_neg (by omega), ← hsplit]
    exact hqeq
  · rw [ha1, show 1 + 1 = 2 by decide] at hm
    have hu1 : u % 3 = 1 := by omega
    have hsplit : a = 2 * (a / 2) + 1 := by omega
    refine ⟨a / 2, ?_⟩
    rw [if_pos hu1, ← hsplit]
    exact hqeq

theorem smooth_root_successor_sum_bound {S L : Finset ℕ} (hS : ∀ z ∈ S, 2 ≤ z)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ((q + 1) / 2 ^ (q + 1).factorization 2).primeFactors ⊆ S) :
    ∑ q ∈ L, 1 / ((q : ℚ) + 1) ≤ (2 / 3 : ℚ) * ((∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹) - 1) := by
  let odd (q : ℕ) := (q + 1) / 2 ^ (q + 1).factorization 2
  let W := L.image odd
  have hW1 : 1 ∉ W := by
    rintro h
    obtain ⟨q, hq, hq1⟩ := Finset.mem_image.mp h
    exact (hL q hq).2.2.1 hq1
  have hW0 (u : ℕ) (hu : u ∈ W) : 0 < u := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu
    exact Nat.ordCompl_pos 2 (Nat.succ_ne_zero q)
  have hfactors (u : ℕ) (hu : u ∈ W) : u.primeFactors ⊆ S := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    exact (hL q hq).2.2.2
  have hsum := smooth_reciprocal_sum_bound (S := S) (U := insert 1 W) hS (by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp
    · exact ⟨(hW0 u hu).ne', hfactors u hu⟩)
  rw [Finset.sum_insert hW1] at hsum
  simp only [Nat.cast_one, div_one] at hsum
  have hfiber (u : ℕ) (q : ℕ) (hq : q ∈ L.filter (fun q => odd q = u)) :
      ∃ k : ℕ, q + 1 = 2 ^ (2 * k + (if u % 3 = 1 then 1 else 2)) * u := by
    obtain ⟨hqL, he⟩ := Finset.mem_filter.mp hq
    exact successor_exponent_parity (hL q hqL).1 (hL q hqL).2.1 he
  rw [← Finset.sum_fiberwise_of_maps_to (g := odd) (t := W)
    (fun q hq => Finset.mem_image_of_mem odd hq)]
  calc
    ∑ u ∈ W, ∑ q ∈ L.filter (fun q => odd q = u), 1 / ((q : ℚ) + 1) ≤
        ∑ u ∈ W, 2 / (3 * (u : ℚ)) := by
      apply Finset.sum_le_sum
      intro u hu
      exact geometric_successor_sum_bound (hW0 u hu) (by split <;> decide) (hfiber u)
    _ = (2 / 3 : ℚ) * ∑ u ∈ W, 1 / (u : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

theorem remaining_abundancy_le {S L : Finset ℕ} {s m : ℕ} (e : ℕ → ℕ)
    (hs : s ≤ S.card) (hm : 2 ≤ m) (hfloor : ∀ z ∈ S, m ≤ z)
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (he : ∀ z ∈ S, 2 ≤ e z) (hdisj : Disjoint S L)
    (hL : ∀ q ∈ L, 6301 ≤ q ∧ 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
      (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧ ((q + 1) / 2 ^ (q + 1).factorization 2).primeFactors ⊆ S) :
    let H : ℚ := 4 / (2097 * ((s : ℚ) + 3))
    let μ : ℚ := ((m : ℚ) / (m - 1 : ℚ)) * H
    let b : ℚ := (4 / 3) * (6302 / 6300) * μ / (1 - μ) + H / m
    μ < 1 → b < 1 →
    (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ e z)) * (∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - b) := by
  intro H μ b hμ hb
  have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m : ℚ) - 1 := by linarith
  have hH : ∑ z ∈ S, 1 / (z : ℚ) ≤ H := (kernel_reciprocal_sum_bound hadm hcap).trans (by
    dsimp [H]
    have hsq : (s : ℚ) ≤ S.card := by exact_mod_cast hs
    gcongr)
  have hzm (z : ℕ) (hz : z ∈ S) : (m : ℚ) ≤ z := by exact_mod_cast hfloor z hz
  have hmu : ∑ z ∈ S, 1 / ((z : ℚ) - 1) ≤ μ := by
    dsimp [μ]
    calc
      ∑ z ∈ S, 1 / ((z : ℚ) - 1) ≤ ∑ z ∈ S, ((m : ℚ) / (m - 1 : ℚ)) * (1 / (z : ℚ)) := by
        apply Finset.sum_le_sum
        intro z hz
        have hzq := hzm z hz
        rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (mul_pos hm1 (by linarith))]
        nlinarith
      _ = ((m : ℚ) / (m - 1 : ℚ)) * ∑ z ∈ S, 1 / (z : ℚ) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (div_nonneg (by positivity) hm1.le)
  have heuler : ∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹ ≤ 1 / (1 - μ) := by
    calc
      ∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹ = ∏ z ∈ S, (1 + 1 / ((z : ℚ) - 1)) := by
        apply Finset.prod_congr rfl
        intro z hz
        have hzq : (2 : ℚ) ≤ z := hmq.trans (hzm z hz)
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        have hdiff : 1 - 1 / (z : ℚ) = ((z : ℚ) - 1) / (z : ℚ) := by
          field_simp [hz0]
        rw [hdiff, inv_div]
        field_simp [hz1]
        ring
      _ ≤ 1 / (1 - ∑ z ∈ S, 1 / ((z : ℚ) - 1)) :=
        prod_le_inv_one_sub_sum
          (fun z hz => div_nonneg zero_le_one (by linarith [hzm z hz])) (hmu.trans_lt hμ)
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hμ) (by linarith)
  have hrepeated : ∑ z ∈ S, 1 / (z : ℚ) ^ e z ≤ H / m := by
    have hc : ∑ z ∈ S, 1 / (z : ℚ) ^ e z ≤ (1 / (m : ℚ)) * ∑ z ∈ S, 1 / (z : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z hz
      have hzq := hzm z hz
      have hzpos : (0 : ℚ) < z := by linarith
      have hzpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ e z := pow_le_pow_right₀ (by linarith) (he z hz)
      rw [div_mul_div_comm, one_mul]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact (mul_le_mul_of_nonneg_right hzq hzpos.le).trans (by simpa [pow_two] using hzpow)
    refine hc.trans ((mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℚ) ≤ 1 / m)).trans_eq ?_)
    ring
  have hroots : ∑ q ∈ L, 2 / ((q : ℚ) - 1) ≤ (4 / 3 : ℚ) * (6302 / 6300) * μ / (1 - μ) := by
    let C : ℚ := 2 * (6302 / 6300)
    have hC : 0 ≤ C := by norm_num [C]
    have hraw := smooth_root_successor_sum_bound (S := S) (L := L)
      (fun z hz => hm.trans (hfloor z hz)) (fun q hq => (hL q hq).2)
    calc
      ∑ q ∈ L, 2 / ((q : ℚ) - 1) ≤ C * ∑ q ∈ L, 1 / ((q : ℚ) + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro q hq
        have hq' : (6301 : ℚ) ≤ q := by exact_mod_cast (hL q hq).1
        dsimp [C]
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
        linarith
      _ ≤ C * ((2 / 3 : ℚ) * (1 / (1 - μ) - 1)) :=
        mul_le_mul_of_nonneg_left (hraw.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))) hC
      _ = _ := by
        dsimp [C]
        field_simp [(sub_pos.mpr hμ).ne']
        ring
  classical
  let f (p : ℕ) : ℚ := if p ∈ S then 1 / (p : ℚ) ^ e p else 2 / ((p : ℚ) - 1)
  have hfs (p : ℕ) (hp : p ∈ S) : f p = 1 / (p : ℚ) ^ e p := if_pos hp
  have hfl (p : ℕ) (hp : p ∈ L) : f p = 2 / ((p : ℚ) - 1) :=
    if_neg (fun hp' => Finset.disjoint_left.mp hdisj hp' hp)
  have hf (p : ℕ) (hp : p ∈ S ∪ L) : 0 ≤ f p := by
    rcases Finset.mem_union.mp hp with hp | hp
    · rw [hfs p hp]; positivity
    · have hp' : (6301 : ℚ) ≤ p := by exact_mod_cast (hL p hp).1
      rw [hfl p hp]
      exact div_nonneg (by norm_num) (by linarith)
  have hsum : ∑ p ∈ S ∪ L, f p ≤ b := by
    rw [Finset.sum_union hdisj, Finset.sum_congr rfl hfs, Finset.sum_congr rfl hfl]
    dsimp [b]
    linarith
  have hprod := prod_le_inv_one_sub_sum hf (hsum.trans_lt hb)
  rw [Finset.prod_union hdisj] at hprod
  have hps : ∏ p ∈ S, (1 + f p) = ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p) :=
    Finset.prod_congr rfl (fun p hp => by rw [hfs p hp])
  have hpl : ∏ p ∈ L, (1 + f p) = ∏ p ∈ L, ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : (6301 : ℚ) ≤ p := by exact_mod_cast (hL p hp).1
    rw [hfl p hp]
    field_simp [show (p : ℚ) - 1 ≠ 0 by linarith]
    ring
  rw [hps, hpl] at hprod
  exact hprod.trans (div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hb) (by linarith))

theorem simple_shift_dvd {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hqn : q ∣ n) (hqsq : ¬q ^ 2 ∣ n) : q + 1 ∣ 2 * n := by
  simpa only [simple_fact hn.2.ne' hq hqn hqsq, pow_one] using ufactor_dvd hn hq hqn

theorem simple_shift_no_square {n q c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hqn : q ∣ n) (hqsq : ¬q ^ 2 ∣ n) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcsq : ¬c ^ 2 ∣ n) : ¬c ^ 2 ∣ q + 1 := by
  intro h
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  exact hcsq ((hcop.pow_left 2).dvd_of_dvd_mul_left (h.trans (simple_shift_dvd hn hq hqn hqsq)))

theorem simple_source_unique {n c p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcsq : ¬c ^ 2 ∣ n)
    (hp : p.Prime) (hpn : p ∣ n) (hpsq : ¬p ^ 2 ∣ n) (hcp : c ∣ p + 1)
    (hq : q.Prime) (hqn : q ∣ n) (hqsq : ¬q ^ 2 ∣ n) (hcq : c ∣ q + 1) : p = q := by
  by_contra hne
  rw [pow_two] at hcsq
  have hp' := simple_fact hn.2.ne' hp hpn hpsq
  have hq' := simple_fact hn.2.ne' hq hqn hqsq
  have hd := two_sources hn hp hq hne hpn hqn (by simpa only [hp', pow_one] using hcp)
    (by simpa only [hq', pow_one] using hcq)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  exact hcsq ((hcop.mul_left hcop).dvd_of_dvd_mul_left hd)

theorem simple_shift_mod_three {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, 3151 ≤ z) (h5 : 5 ∣ n)
    (hq : q.Prime) (hqn : q ∣ n) (hqsq : ¬q ^ 2 ∣ n) (hql : 2100 ≤ q) : (q + 1) % 3 = 2 := by
  have small (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 3151) : ¬p ^ 2 ∣ n := by
    intro hsq
    exact hlt.not_ge (hfloor p ((hS p).mpr ⟨hp, hp2, hsq⟩))
  have hd : ¬3 ∣ q + 1 := by
    intro h
    have hq5 : q = 5 := simple_source_unique hn (by norm_num) (by decide)
      (small 3 (by norm_num) (by decide) (by decide)) hq hqn hqsq h
      (by norm_num) h5 (small 5 (by norm_num) (by decide) (by decide)) (by decide)
    exact (by decide : ¬2100 ≤ 5) (hq5 ▸ hql)
  have hq3 : ¬3 ∣ q := fun h => (by decide : ¬2100 ≤ 3)
    (((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hq).mp h).symm ▸ hql)
  rw [Nat.dvd_iff_mod_eq_zero] at hd hq3
  clear h5 hqn hqsq
  omega

theorem classify_small_parent {n q c : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hfloor : ∀ z ∈ S, 3151 ≤ z)
    (hw : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (hno : ∀ p : ℕ, 2100 ≤ p → p ≤ 3150 → p.Prime → ¬p ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hqsq : ¬q ^ 2 ∣ n)
    (hc : c.Prime) (hc31 : 31 ≤ c) (hcsq : ¬ c ^ 2 ∣ n) (hcd : c ∣ q + 1)
    (hmin : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ S → p ∣ q + 1 → c ≤ p)
    (hqhi : q + 1 ≤ 6300 * c) :
    ∃ a v : ℕ, 1 ≤ a ∧ (v = 1 ∨ (v = 223 ∧ c < 223) ∨ (v = 607 ∧ c < 607)) ∧
      q + 1 = 2 ^ a * c * v := by
  let a := (q + 1).factorization 2
  let u := (q + 1) / 2 ^ a
  have hqpos : q + 1 ≠ 0 := Nat.succ_ne_zero q
  have hc2 : c ≠ 2 := (lt_of_lt_of_le (by decide : 2 < 31) hc31).ne'
  have h2dvd : 2 ∣ q + 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact False.elim (hq2 h)
    · rw [Nat.dvd_iff_mod_eq_zero]
      clear hqn hqsq hcd hcsq
      omega
  have ha : 1 ≤ a := Nat.prime_two.factorization_pos_of_dvd hqpos h2dvd
  have hqeq : q + 1 = 2 ^ a * u := (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm
  have hcu : c ∣ u := by
    rw [hqeq] at hcd
    rcases hc.dvd_mul.mp hcd with h | h
    · exact False.elim (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)))
    · exact h
  obtain ⟨v, hv⟩ := hcu
  have hqv : q + 1 = 2 ^ a * c * v := by rw [hqeq, hv, mul_assoc]
  have hvpos : 0 < v := Nat.pos_of_ne_zero (fun h => by simp [h] at hqv)
  have hvu : v ∣ u := ⟨c, by rw [hv, mul_comm]⟩
  have hvq : v ∣ q + 1 := hvu.trans (Nat.ordCompl_dvd (q + 1) 2)
  have hvhi : v ≤ 3150 := by
    have h2 : 2 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right Nat.zero_lt_two ha
    have hle : v * (2 * c) ≤ 3150 * (2 * c) := calc
      v * (2 * c) = (2 * c) * v := by ring
      _ ≤ (2 ^ a * c) * v := Nat.mul_le_mul_right v (Nat.mul_le_mul_right c h2)
      _ = q + 1 := hqv.symm
      _ ≤ 6300 * c := hqhi
      _ = 3150 * (2 * c) := by ring
    exact Nat.le_of_mul_le_mul_right hle (by positivity)
  have hvc : ¬c ∣ v := by
    intro h
    have hsq : c ^ 2 ∣ u := by rw [hv, pow_two]; exact Nat.mul_dvd_mul_left c h
    exact simple_shift_no_square hn hq hqn hqsq hc hc2 hcsq (hsq.trans (Nat.ordCompl_dvd (q + 1) 2))
  have allowed (p : ℕ) (hp : p.Prime) (hpd : p ∣ v) : (p = 223 ∨ p = 607) ∧ c < p := by
    have hp2 : p ≠ 2 := by
      intro h
      have hd := hpd.trans hvu
      rw [h] at hd
      exact Nat.not_dvd_ordCompl Nat.prime_two hqpos hd
    have hpc : p ≠ c := fun h => hvc (h ▸ hpd)
    have hpv : p ≤ v := Nat.le_of_dvd hvpos hpd
    have hpn := odd_prime_dvd hp hp2 (hpd.trans (hvq.trans (simple_shift_dvd hn hq hqn hqsq)))
    have hpS : p ∉ S := fun h => (by decide : ¬3151 ≤ 3150) ((hfloor p h).trans (hpv.trans hvhi))
    have hcp : c < p := lt_of_le_of_ne (hmin p hp hp2 hpS (hpd.trans hvq)) hpc.symm
    have hplt : p < 2100 := lt_of_not_ge (fun h => hno p h (hpv.trans hvhi) hp hpn)
    refine ⟨?_, hcp⟩
    have h31p := hc31.trans_lt hcp
    rcases hw p hp hpn hplt with h | h | h | h | h | h | h | h
    all_goals first | exact Or.inl h | exact Or.inr h | rw [h] at h31p; norm_num at h31p
  refine ⟨a, v, ha, ?_, hqv⟩
  by_cases hv1 : v = 1
  · exact Or.inl hv1
  have hprime : v.Prime := by
    by_contra h
    have hmf := (allowed v.minFac (Nat.minFac_prime hv1) (Nat.minFac_dvd v)).1
    have hm := (Nat.minFac_sq_le_self hvpos h).trans hvhi
    rcases hmf with hmf | hmf <;> rw [hmf] at hm <;> norm_num at hm
  have ⟨h, hc'⟩ := allowed v hprime dvd_rfl
  rcases h with rfl | rfl
  · exact Or.inr (Or.inl ⟨rfl, hc'⟩)
  · exact Or.inr (Or.inr ⟨rfl, hc'⟩)

-- Parent candidates below the cutoffs used in the path estimate.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem parent_values :
    let Check (c v cutoff : ℕ) (values : List ℕ) :=
      ∀ a q : ℕ, 1 ≤ a → 6301 ≤ q → q ≤ cutoff → q.Prime → (q + 1) % 3 = 2 →
        q + 1 = 2 ^ a * c * v → q ∈ values
    Check 31 1 118000 [63487] ∧ Check 31 223 118000 [63487] ∧
    Check 223 1 1000000 [] ∧ Check 223 607 1000000 [] ∧
    Check 607 1 34000 [19423] ∧ Check 19423 1 270000 [155383] ∧
    Check 155383 1 2000000 [] ∧ Check 63487 1 1650000 [] ∧
    Check 8191 1 300000 [16381, 262111] ∧ Check 16381 1 500000 [] ∧
    Check 262111 1 750000 [524221] ∧ Check 524221 1 3000000 [] ∧
    Check 131071 1 4000000 [] ∧ Check 524287 1 3000000 [1048573] ∧ Check 1048573 1 8000000 [] ∧
    Check 6361 1 50886 [12721] ∧ Check 12721 1 407070 [] ∧ Check 6661 1 53286 [] ∧
    Check 6781 1 54246 [] ∧ Check 7417 1 59334 [] ∧ Check 12301 1 98406 [] := by
  intro Check
  let valid (c v cutoff : ℕ) (values : List ℕ) (a : Fin 23) : Prop :=
    let q := 2 ^ (a : ℕ) * c * v - 1
    1 ≤ (a : ℕ) → 6301 ≤ q → q ≤ cutoff → (q + 1) % 3 = 2 → q.minFac = q → q ∈ values
  have transfer {c v cutoff : ℕ} {values : List ℕ} (hcv : 1 ≤ c * v) (hmax : cutoff ≤ 8000000)
      (hv : ∀ a : Fin 23, valid c v cutoff values a) : Check c v cutoff values := by
    intro a q hapos hqlo hqhi hq hmod heq
    have ha : a < 23 := by
      by_contra! h
      have hpow : 2 ^ 23 ≤ 2 ^ a := Nat.pow_le_pow_right Nat.zero_lt_two h
      have hmul : 2 ^ a ≤ 2 ^ a * c * v := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_right _ hcv
      have htop : q + 1 ≤ 8000001 := Nat.succ_le_succ (hqhi.trans hmax)
      exact (by decide : ¬2 ^ 23 ≤ 8000001) (hpow.trans (hmul.trans (heq ▸ htop)))
    have htest := hv ⟨a, ha⟩
    change (1 ≤ a → 6301 ≤ 2 ^ a * c * v - 1 → 2 ^ a * c * v - 1 ≤ cutoff →
      (2 ^ a * c * v - 1 + 1) % 3 = 2 → (2 ^ a * c * v - 1).minFac = 2 ^ a * c * v - 1 →
      2 ^ a * c * v - 1 ∈ values) at htest
    rw [← heq, Nat.add_sub_cancel] at htest
    exact htest hapos hqlo hqhi hmod hq.minFac_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply transfer (by norm_num) (by norm_num)
    dsimp only [valid]
    decide +kernel

theorem large_parent {n q c : ℕ} (hql : 31 ≤ c) (hc : c.Prime) (hcd : c ∣ q + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hqsq : ¬q ^ 2 ∣ n)
    (hw : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (hsmall : ∀ q : ℕ, 2100 ≤ q → q ≤ 6300 → q.Prime → q ∣ n → q ^ 2 ∣ n) : 6301 ≤ q := by
  have hlow : 2100 ≤ q := by
    by_contra! hh
    have not_dvd_two_pow (a : ℕ) : ¬c ∣ 2 ^ a := fun h =>
      (lt_of_lt_of_le (by decide : 2 < 31) hql).ne'
        ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h))
    have not_dvd_small {r : ℕ} (hr : r.Prime) (hr31 : r < 31) : ¬c ∣ r := fun h =>
      (hr31.trans_le hql).ne' ((Nat.prime_dvd_prime_iff_eq hc hr).mp h)
    rcases hw q hq hqn hh with h | h | h | h | h | h | h | h
    · exact hq2 h
    · rw [h] at hcd
      exact not_dvd_two_pow 2 hcd
    · rw [h] at hcd
      exact (hc.dvd_mul.mp (show c ∣ 2 ^ 1 * 3 from hcd)).elim (not_dvd_two_pow 1) (not_dvd_small (by norm_num) (by decide))
    · rw [h] at hcd
      exact not_dvd_two_pow 3 hcd
    · rw [h] at hcd
      exact (hc.dvd_mul.mp (show c ∣ 2 ^ 2 * 5 from hcd)).elim (not_dvd_two_pow 2) (not_dvd_small (by norm_num) (by decide))
    · rw [h] at hcd
      exact not_dvd_two_pow 5 hcd
    · rw [h] at hcd
      exact (hc.dvd_mul.mp (show c ∣ 2 ^ 5 * 7 from hcd)).elim (not_dvd_two_pow 5) (not_dvd_small (by norm_num) (by decide))
    · rw [h] at hcd
      exact (hc.dvd_mul.mp (show c ∣ 2 ^ 5 * 19 from hcd)).elim (not_dvd_two_pow 5) (not_dvd_small (by norm_num) (by decide))
  exact lt_of_not_ge (fun h => hqsq (hsmall q hlow h hq hqn))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem mersenne_below_power {q k : ℕ} (hq : q.Prime) (he : q + 1 = 2 ^ k) (hlt : q < 2 ^ 31 - 1) :
    q ∈ ([3, 7, 31, 127, 8191, 131071, 524287] : List ℕ) := by
  have hk : k < 31 := by
    by_contra! hh
    have hpow : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hh
    rw [← he] at hpow
    omega
  have checked : ∀ k : Fin 31,
      let r := 2 ^ (k : ℕ) - 1
      2 ≤ r → r.minFac = r → r ∈ ([3, 7, 31, 127, 8191, 131071, 524287] : List ℕ) := by
    decide +kernel
  have h := checked ⟨k, hk⟩
  change 2 ≤ 2 ^ k - 1 → (2 ^ k - 1).minFac = _ → 2 ^ k - 1 ∈ _ at h
  rw [← he, Nat.add_sub_cancel] at h
  exact h hq.two_le hq.minFac_eq

theorem non_mersenne_bottom {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, 3151 ≤ z) (h5 : 5 ∣ n)
    (hw : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (hsmall : ∀ q : ℕ, 2100 ≤ q → q ≤ 6300 → q.Prime → q ∣ n → q ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hqsq : ¬q ^ 2 ∣ n)
    (hne : (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1)
    (hbot : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S) :
    6301 ≤ q ∧ 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ((q + 1) / 2 ^ (q + 1).factorization 2).primeFactors ⊆ S := by
  have hql : 2100 ≤ q := by
    by_contra! hnq
    have hm {k : ℕ} (he : q + 1 = 2 ^ k) : False := by
      apply hne
      rw [he, Nat.factorization_pow_self Nat.prime_two, Nat.div_self (by positivity)]
    have hb {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcl : c < 3151) (hcd : c ∣ q + 1) : False :=
      hcl.not_ge (hfloor c (hbot c hc hc2 hcd))
    rcases hw q hq hqn hnq with h | h | h | h | h | h | h | h
    · exact hq2 h
    · exact hm (k := 2) (by rw [h]; decide)
    · exact hb (c := 3) (by norm_num) (by decide) (by decide) (by rw [h]; decide)
    · exact hm (k := 3) (by rw [h]; decide)
    · exact hb (c := 5) (by norm_num) (by decide) (by decide) (by rw [h]; decide)
    · exact hm (k := 5) (by rw [h]; decide)
    · exact hb (c := 7) (by norm_num) (by decide) (by decide) (by rw [h]; decide)
    · exact hb (c := 19) (by norm_num) (by decide) (by decide) (by rw [h]; decide)
  have hqhi : 6301 ≤ q := lt_of_not_ge fun h => hqsq (hsmall q hql h hq hqn)
  refine ⟨hqhi, ?_, simple_shift_mod_three hn hS hfloor h5 hq hqn hqsq hql, hne, ?_⟩
  · rcases hq.eq_two_or_odd with h | h
    · exact False.elim (hq2 h)
    · rw [Nat.dvd_iff_mod_eq_zero]
      clear h5 hqn hqsq hne
      omega
  · intro p hp
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := by
      intro h
      rw [h] at hpd
      exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q) hpd
    exact hbot p hp hp2 (hpd.trans (Nat.ordCompl_dvd (q + 1) 2))

theorem mersenne_tail_prod_le {L : Finset ℕ} (hL : ∀ q ∈ L, 2 ^ 31 - 1 ≤ q ∧ ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (2 ^ 31 : ℚ) / (2 ^ 31 - 4) := by
  have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound L.card L (2 ^ 31 - 1) rfl
    (by decide) (fun q hq => (hL q hq).1) (by
      intro q hq p hp hl
      obtain ⟨k, hk⟩ := (hL q hq).2
      obtain ⟨j, hj⟩ := (hL p hp).2
      have hkj : k + 1 ≤ j := by
        by_contra! hh
        have hh' : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        rw [← hk, ← hj] at hh'
        omega
      have hd : 2 * (q + 1) ≤ p + 1 := by
        rw [hk, hj]
        simpa [pow_succ, mul_comm] using Nat.pow_le_pow_right Nat.zero_lt_two hkj
      omega)
  norm_num at h ⊢
  exact h

theorem simple_prime_mem {n p : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ S) ↔
      p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n := by
  simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp2, hp, hpn, _⟩, hpS⟩
    exact ⟨hp, hp2, hpn, fun h => hpS ((hS p).mpr ⟨hp, hp2, h⟩)⟩
  · rintro ⟨hp, hp2, hpn, hpsq⟩
    exact ⟨⟨hp2, hp, hpn, hn⟩, fun h => hpsq ((hS p).mp h).2.2⟩

theorem simple_prime_graph {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ S)
    ∃ g : ℕ → ℕ,
      (∀ p ∈ P, g p ∣ p + 1) ∧
      (∀ p ∈ P, g p ≠ 1 → g p ∈ P) ∧
      (∀ p ∈ P, g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ S) ∧
      (∀ p ∈ P, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → c ∣ p + 1 → g p ≤ c) := by
  intro P
  obtain ⟨g, hg⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_child S
  refine ⟨g, fun p _ => (hg p).1, ?_, fun p _ => (hg p).2.1, fun p _ => (hg p).2.2.2⟩
  intro p hp hne
  obtain ⟨hp, _, hpn, hpsq⟩ := (simple_prime_mem hn.2.ne' hS).mp hp
  obtain ⟨hc, hc2, hcS⟩ := (hg p).2.2.1 hne
  have hcn := odd_prime_dvd hc hc2 ((hg p).1.trans (simple_shift_dvd hn hp hpn hpsq))
  exact (simple_prime_mem hn.2.ne' hS).mpr ⟨hc, hc2, hcn, fun h => hcS ((hS _).mpr ⟨hc, hc2, h⟩)⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti B_step one_add_le_B path_bound two_mul_le)

set_option maxHeartbeats 8000000 in
theorem fixed_chain_majorants {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, 3151 ≤ z) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hw : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (h3967 : ¬3967 ∣ n) (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) :
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ S)
    ∃ (g : ℕ → ℕ) (β : ℕ → ℚ), (∀ q ∈ P.filter (fun p => g p ∉ P), ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S) ∧
      (∀ p, 2 ≤ p → 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) ≤ (∏ q ∈ P.filter (fun q => g q ∉ P), β q) ∧
      β 3 * β 7 * β 31 ≤ (8388608 / 4196191 : ℚ) * (1 + 7801 / 100000000) ∧
      β 8191 ≤ (1 + 1872 / 10000000 : ℚ) ∧
      (16381 ∉ P → β 8191 ≤ (1 + 1288 / 10000000 : ℚ)) ∧
      β 131071 * β 524287 * ((2 ^ 31 : ℚ) / (2 ^ 31 - 4)) ≤ (1 + 113 / 10000000 : ℚ) ∧
      β 6361 ≤ (1 + 1 / 6361 : ℚ) * (1 + 1 / 12721) * (407072 / 407070) ∧
      β 6661 ≤ (1 + 1 / 6661 : ℚ) * (53288 / 53286) ∧
      β 6781 ≤ (1 + 1 / 6781 : ℚ) * (54248 / 54246) ∧
      β 7417 ≤ (1 + 1 / 7417 : ℚ) * (59336 / 59334) ∧
      β 12301 ≤ (1 + 1 / 12301 : ℚ) * (98408 / 98406) := by
  classical
  intro P
  obtain ⟨g, hgd, hgP, hbottom, hmin⟩ := simple_prime_graph hn hS
  have hsimple (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ ¬p ^ 2 ∣ n :=
    (simple_prime_mem hn.2.ne' hS).mp hp
  have hsmall := small_simple_excluded hn hS hadm hfloor hw h5 h19 h223 h607 h3967
  have hno (p : ℕ) (hlo : 2100 ≤ p) (hhi : p ≤ 3150) (hp : p.Prime) : ¬p ∣ n :=
    no_prime_2100_to_3150 hS hfloor hsmall hlo hhi hp
  have pr (p : ℕ) (hp : p ∈ P) : p.Prime := (hsimple p hp).1
  have hne2 (p : ℕ) (hp : p ∈ P) : p ≠ 2 := (hsimple p hp).2.1
  have hd (p : ℕ) (hp : p ∈ P) : p ∣ n := (hsimple p hp).2.2.1
  have hsq (p : ℕ) (hp : p ∈ P) : ¬p ^ 2 ∣ n := (hsimple p hp).2.2.2
  have unique {p p' c : ℕ} (hc : c ∈ P) (hp : p ∈ P) (hp' : p' ∈ P)
      (hcp : c ∣ p + 1) (hcp' : c ∣ p' + 1) : p = p' :=
    simple_source_unique hn (pr c hc) (hne2 c hc) (hsq c hc) (pr p hp) (hd p hp) (hsq p hp) hcp
      (pr p' hp') (hd p' hp') (hsq p' hp') hcp'
  have fixed {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ n) (hpl : p < 3151) : p ∈ P :=
    (simple_prime_mem hn.2.ne' hS).mpr ⟨hp, hp2, hpd, fun h => hpl.not_ge (hfloor p ((hS p).mpr ⟨hp, hp2, h⟩))⟩
  have p3 : 3 ∈ P := fixed (by norm_num) (by decide) h3 (by decide)
  have p5 : 5 ∈ P := fixed (by norm_num) (by decide) h5 (by decide)
  have p7 : 7 ∈ P := fixed (by norm_num) (by decide) h7 (by decide)
  have p19 : 19 ∈ P := fixed (by norm_num) (by decide) h19 (by decide)
  have p31 : 31 ∈ P := fixed (by norm_num) (by decide) h31 (by decide)
  have p223 : 223 ∈ P := fixed (by norm_num) (by decide) h223 (by decide)
  have p607 : 607 ∈ P := fixed (by norm_num) (by decide) h607 (by decide)
  have hparent {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (he : g p = c) (hcl : 31 ≤ c)
      (hpu : p + 1 ≤ 6300 * c) :
      ∃ a v : ℕ, 1 ≤ a ∧ (v = 1 ∨ (v = 223 ∧ c < 223) ∨ (v = 607 ∧ c < 607)) ∧
        p + 1 = 2 ^ a * c * v ∧ 6301 ≤ p ∧ (p + 1) % 3 = 2 := by
    have hcd : c ∣ p + 1 := he ▸ hgd p hp
    have hpl := large_parent hcl (pr c hc) hcd (pr p hp) (hne2 p hp) (hd p hp) (hsq p hp) hw hsmall
    obtain ⟨a, v, ha, hv, heq⟩ := classify_small_parent hn hfloor hw hno (pr p hp) (hne2 p hp)
      (hd p hp) (hsq p hp) (pr c hc) hcl (hsq c hc) hcd (by rw [← he]; exact hmin p hp) hpu
    exact ⟨a, v, ha, hv, heq, hpl,
      simple_shift_mod_three hn hS hfloor h5 (pr p hp) (hd p hp) (hsq p hp) (le_trans (by decide) hpl)⟩
  obtain ⟨tab31, tab31', tab223, tab223', tab607, tab19423, tab155383, tab63487, tab8191,
    tab16381, tab262111, tab524221, tab131071, tab524287, tab1048573,
    tab6361, tab12721, tab6661, tab6781, tab7417, tab12301⟩ := parent_values
  let collision := ∃ p ∈ P, g p = 31 ∧ 607 ∣ p + 1
  let α (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let c607 : ℚ := if collision then 1 else 1 + 59 / 1000000
  let C (p : ℕ) : ℚ :=
    if p = 3 then α 5 * (α 19 * (α 607 * c607))
    else if p = 5 then α 19 * (α 607 * c607)
    else if p = 7 then α 223 * (1 + 2 / 1000000)
    else if p = 19 then α 607 * c607
    else if p = 31 then if collision then 1 + 54 / 1000000 else 1 + 17 / 1000000
    else if p = 223 then 1 + 2 / 1000000
    else if p = 607 then c607
    else if p = 8191 then if 16381 ∈ P then 1 + 651 / 10000000 else 1 + 67 / 10000000
    else if p = 63487 then B 1650001
    else if p = 19423 then 1 + 745 / 100000000
    else if p = 155383 then B 2000001
    else if p = 16381 then B 500001
    else if p = 262111 then 1 + 267 / 100000000
    else if p = 524221 then B 3000001
    else if p = 131071 then B 4000001
    else if p = 524287 then 1 + 121 / 100000000
    else if p = 1048573 then B 8000001
    else if p = 6361 then α 12721 * B 407071
    else if p = 12721 then B 407071
    else if p = 6661 then B 53287
    else if p = 6781 then B 54247
    else if p = 7417 then B 59335
    else if p = 12301 then B 98407
    else B p
  let β (p : ℕ) := min (B p) (α p * C p)
  have ite_ge {p : Prop} [Decidable p] {x y : ℚ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ if p then x else y := by
    split <;> assumption
  have le_ite_of_imp {p : Prop} [Decidable p] {x y z : ℚ} (hx : p → x ≤ y) (hy : ¬p → x ≤ z) :
      x ≤ if p then y else z := by
    split <;> solve_by_elim
  have hC (p : ℕ) (hp : 2 ≤ p) : 1 ≤ C p := by
    have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
    dsimp only [C]
    repeat' apply ite_ge
    all_goals first
      | (by_cases h : collision <;> norm_num [α, B, c607, h] <;> done)
      | (unfold B; rw [le_div_iff₀ (by linarith)]; linarith)
  have ha1 (p : ℕ) : 1 ≤ α p := le_add_of_nonneg_right (by positivity)
  have hβlow (p : ℕ) (hp : 2 ≤ p) : α p ≤ β p :=
    le_min (one_add_le_B hp) (le_mul_of_one_le_right ((zero_le_one).trans (ha1 p)) (hC p hp))
  have hβB (p : ℕ) : β p ≤ B p := min_le_left ..
  have hβC (p : ℕ) : β p ≤ α p * C p := min_le_right ..
  have beyond (p cut : ℕ) (hcut : 2 ≤ cut) (hp : cut ≤ p) : β p ≤ B cut :=
    (hβB p).trans (B_anti hcut hp)
  have bound {p cut : ℕ} {r : ℚ} (hcut : 2 ≤ cut + 1) (hB : B (cut + 1) ≤ r)
      (hsmall : p ≤ cut → β p ≤ r) : β p ≤ r := by
    rcases le_or_gt p cut with h | h
    · exact hsmall h
    · exact (beyond p (cut + 1) hcut h).trans hB
  have cutoff {p c cut : ℕ} (hp : p ∈ P) (hc : c ∈ P) (he : g p = c) (hcl : 31 ≤ c)
      (hc607 : 607 ≤ c) (hcut : cut + 1 ≤ 6300 * c) (hpl : p ≤ cut) :
      ∃ a : ℕ, 1 ≤ a ∧ p + 1 = 2 ^ a * c * 1 ∧ 6301 ≤ p ∧ (p + 1) % 3 = 2 := by
    obtain ⟨a, v, ha, hv, heq, hlo, hmod⟩ := hparent hp hc he hcl ((Nat.succ_le_succ hpl).trans hcut)
    rcases hv with rfl | ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨a, ha, heq, hlo, hmod⟩
    · exact False.elim ((lt_of_lt_of_le (by decide : 223 < 607) hc607).not_ge h.le)
    · exact False.elim (h.not_ge hc607)
  have small_value {p c cut : ℕ} {values : List ℕ} (hp : p ∈ P) (hc : c ∈ P) (he : g p = c)
      (hc607 : 607 ≤ c) (hcut : cut + 1 ≤ 6300 * c) (hpl : p ≤ cut)
      (table : ∀ a q : ℕ, 1 ≤ a → 6301 ≤ q → q ≤ cut → q.Prime → (q + 1) % 3 = 2 →
        q + 1 = 2 ^ a * c * 1 → q ∈ values) : p ∈ values := by
    obtain ⟨a, ha, hprod, hlo, hm⟩ := cutoff hp hc he ((by decide : 31 ≤ 607).trans hc607) hc607 hcut hpl
    exact table a p ha hlo hpl (pr p hp) hm hprod
  have no_small_value {p c cut : ℕ} (hp : p ∈ P) (hc : c ∈ P) (he : g p = c)
      (hc607 : 607 ≤ c) (hcut : cut + 1 ≤ 6300 * c) (hc2 : 2 ≤ cut + 1)
      (table : ∀ a q : ℕ, 1 ≤ a → 6301 ≤ q → q ≤ cut → q.Prime → (q + 1) % 3 = 2 →
        q + 1 = 2 ^ a * c * 1 → q ∈ ([] : List ℕ)) : β p ≤ B (cut + 1) := by
    apply beyond p _ hc2
    change cut < p
    apply lt_of_not_ge
    intro hi
    exact List.not_mem_nil (small_value hp hc he hc607 hcut hi table)
  have edge_cap {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (he : g p = c) : β p ≤ C c := by
    have hcd : c ∣ p + 1 := he ▸ hgd p hp
    dsimp only [C]
    repeat' (apply le_ite_of_imp <;> intro)
    · have hcval : c = 3 := ‹c = 3›
      subst hcval
      rw [unique p3 hp p5 hcd (by decide)]
      exact (hβC 5).trans_eq (by simp [C])
    · have hcval : c = 5 := ‹c = 5›
      subst hcval
      rw [unique p5 hp p19 hcd (by decide)]
      exact (hβC 19).trans_eq (by simp [C])
    · have hcval : c = 7 := ‹c = 7›
      subst hcval
      rw [unique p7 hp p223 hcd (by decide)]
      exact (hβC 223).trans_eq (by simp [C])
    · have hcval : c = 19 := ‹c = 19›
      subst hcval
      rw [unique p19 hp p607 hcd (by decide)]
      exact (hβC 607).trans_eq (by simp [C])
    · have hcval : c = 31 := ‹c = 31›
      subst hcval
      obtain ⟨q, hq, hgq, h607q⟩ := ‹collision›
      have hq31 : 31 ∣ q + 1 := hgq ▸ hgd q hq
      have hp607 : 607 ∣ p + 1 := (unique p31 hp hq hcd hq31).symm ▸ h607q
      have hp2 : 2 ∣ p + 1 := even_iff_two_dvd.mp ((pr p hp).odd_of_ne_two (hne2 p hp)).add_one
      have hsmall : 2 * 31 ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hp2 hcd
      have htot : (2 * 31) * 607 ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hsmall hp607
      have hlo : 37633 ≤ p := Nat.le_of_succ_le_succ (Nat.le_of_dvd (Nat.succ_pos p) htot)
      exact (beyond p 37633 (by decide) hlo).trans (by norm_num [B])
    · have hcval : c = 31 := ‹c = 31›
      subst hcval
      apply bound (cut := 118000) (by decide) (by norm_num [B])
      intro hi
      obtain ⟨a, v, ha, hv, hprod, hlo, hm⟩ := hparent hp hc he (by decide)
        ((Nat.succ_le_succ hi).trans (by decide))
      have hval : p ∈ ([63487] : List ℕ) := by
        rcases hv with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact tab31 a p ha hlo hi (pr p hp) hm hprod
        · exact tab31' a p ha hlo hi (pr p hp) hm hprod
        · have hd607 : 607 ∣ p + 1 := by rw [hprod]; exact Nat.dvd_mul_left _ _
          exact False.elim (‹¬collision› ⟨p, hp, he, hd607⟩)
      have heq : p = 63487 := by simpa using hval
      rw [heq]
      exact (hβC 63487).trans (by norm_num [α, C, B])
    · have hcval : c = 223 := ‹c = 223›
      subst hcval
      apply bound (cut := 1000000) (by decide) (by norm_num [B])
      intro hi
      obtain ⟨a, v, ha, hv, hprod, hlo, hm⟩ := hparent hp hc he (by decide)
        ((Nat.succ_le_succ hi).trans (by decide))
      rcases hv with rfl | ⟨_, h⟩ | ⟨rfl, _⟩
      · exact False.elim (List.not_mem_nil (tab223 a p ha hlo hi (pr p hp) hm hprod))
      · exact False.elim ((lt_irrefl _) h)
      · exact False.elim (List.not_mem_nil (tab223' a p ha hlo hi (pr p hp) hm hprod))
    · have hcval : c = 607 := ‹c = 607›
      subst hcval
      obtain ⟨q, hq, hgq, h607q⟩ := ‹collision›
      have hpq := unique p607 hp hq hcd h607q
      rw [← hpq, he] at hgq
      norm_num at hgq
    · have hcval : c = 607 := ‹c = 607›
      subst hcval
      apply bound (cut := 34000) (by decide) (by norm_num [B])
      intro hi
      have hval := small_value hp hc he (by decide) (by decide) hi tab607
      have heq : p = 19423 := by simpa using hval
      rw [heq]
      exact (hβC 19423).trans (by norm_num [α, C])
    · have hcval : c = 8191 := ‹c = 8191›
      subst hcval
      apply bound (cut := 300000) (by decide) (by norm_num [B])
      intro hi
      have hval := small_value hp hc he (by decide) (by decide) hi tab8191
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hval
      rcases hval with rfl | rfl
      · exact (hβC 16381).trans (by norm_num [α, C, B])
      · exact (hβC 262111).trans (by norm_num [α, C, B])
    · have hcval : c = 8191 := ‹c = 8191›
      subst hcval
      apply bound (cut := 300000) (by decide) (by norm_num [B])
      intro hi
      have hval := small_value hp hc he (by decide) (by decide) hi tab8191
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hval
      rcases hval with rfl | rfl
      · exact False.elim (‹16381 ∉ P› hp)
      · exact (hβC 262111).trans (by norm_num [α, C, B])
    · have hcval : c = 63487 := ‹c = 63487›
      subst hcval
      exact no_small_value hp hc he (by decide) (by decide) (by decide) tab63487
    · have hcval : c = 19423 := ‹c = 19423›
      subst hcval
      apply bound (cut := 270000) (by decide) (by norm_num [B])
      intro hi
      have hval := small_value hp hc he (by decide) (by decide) hi tab19423
      have heq : p = 155383 := by simpa using hval
      rw [heq]
      exact (hβC 155383).trans (by norm_num [α, C, B])
    · have hcval : c = 155383 := ‹c = 155383›
      subst hcval
      exact no_small_value hp hc he (by decide) (by decide) (by decide) tab155383
    · have hcval : c = 16381 := ‹c = 16381›
      subst hcval
      exact no_small_value hp hc he (by decide) (by decide) (by decide) tab16381
    · have hcval : c = 262111 := ‹c = 262111›
      subst hcval
      apply bound (cut := 750000) (by decide) (by norm_num [B])
      intro hi
      have hval := small_value hp hc he (by decide) (by decide) hi tab262111
      have heq : p = 524221 := by simpa using hval
      rw [heq]
      exact (hβC 524221).trans (by norm_num [α, C, B])
    · have hcval : c = 524221 := ‹c = 524221›
      subst hcval
      exact no_small_value hp hc he (by decide) (by decide) (by decide) tab524221
    · have hcval : c = 131071 := ‹c = 131071›
      subst hcval
      exact no_small_value hp hc he (by decide) (by decide) (by decide) tab131071
    · have hcval : c = 524287 := ‹c = 524287›
      subst hcval
      apply bound (cut := 3000000) (by decide) (by norm_num [B])
      intro hi
      have hval := small_value hp hc he (by decide) (by decide) hi tab524287
      have heq : p = 1048573 := by simpa using hval
      rw [heq]
      exact (hβC 1048573).trans (by norm_num [α, C, B])
    · have hcval : c = 1048573 := ‹c = 1048573›
      subst hcval
      exact no_small_value hp hc he (by decide) (by decide) (by decide) tab1048573
    · have hcval : c = 6361 := ‹c = 6361›
      subst hcval
      apply bound (cut := 50886) (by decide) (by norm_num [α, B])
      intro hi
      have hval := small_value hp hc he (by decide) (by decide) hi tab6361
      have heq : p = 12721 := by simpa using hval
      rw [heq]
      exact (hβC 12721).trans_eq (by norm_num [C])
    · have hcval : c = 12721 := ‹c = 12721›
      subst hcval
      exact no_small_value hp hc he (by decide) (by decide) (by decide) tab12721
    · have hcval : c = 6661 := ‹c = 6661›
      subst hcval
      exact no_small_value hp hc he (by decide) (by decide) (by decide) tab6661
    · have hcval : c = 6781 := ‹c = 6781›
      subst hcval
      exact no_small_value hp hc he (by decide) (by decide) (by decide) tab6781
    · have hcval : c = 7417 := ‹c = 7417›
      subst hcval
      exact no_small_value hp hc he (by decide) (by decide) (by decide) tab7417
    · have hcval : c = 12301 := ‹c = 12301›
      subst hcval
      exact no_small_value hp hc he (by decide) (by decide) (by decide) tab12301
    · have h := two_mul_le (pr c hc) (hne2 c hc) (pr p hp) (hne2 p hp) hcd
      have hc2 := (pr c hc).two_le
      have hcp : c ≤ p := by clear h3 h5 h7 h19 h31 h223 h607; omega
      exact beyond p c hc2 hcp
  refine ⟨g, β, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqP, hgn⟩ := Finset.mem_filter.mp hq
    exact hbottom q hqP (not_not.mp (fun h => hgn (hgP q hqP h)))
  · intro p hp
    exact ⟨(ha1 p).trans (hβlow p hp), hβB p⟩
  · apply path_bound g β P.card P rfl (fun p hp => (pr p hp).pos)
    · intro p hp hc
      have h := two_mul_le (pr _ hc) (hne2 _ hc) (pr p hp) (hne2 p hp) (hgd p hp)
      have h2 := (pr _ hc).two_le
      clear h3 h5 h7 h19 h31 h223 h607
      omega
    · intro p hp p' hp' hc he
      exact unique hc hp hp' (hgd p hp) (he ▸ hgd p' hp')
    · exact fun p hp => hβlow p (pr p hp).two_le
    · intro p hp hc
      have h := two_mul_le (pr _ hc) (hne2 _ hc) (pr p hp) (hne2 p hp) (hgd p hp)
      apply le_min
      · exact (mul_le_mul_of_nonneg_left (hβB p) ((zero_le_one).trans (ha1 _))).trans
          (B_step (pr _ hc).two_le h)
      · exact mul_le_mul_of_nonneg_left (edge_cap hp hc rfl) ((zero_le_one).trans (ha1 _))
  · have hp (p : ℕ) (h : 2 ≤ p) : 0 ≤ β p := zero_le_one.trans ((ha1 p).trans (hβlow p h))
    have hr (p : ℕ) (h : 2 ≤ p) : 0 ≤ α p * C p :=
      mul_nonneg (zero_le_one.trans (ha1 p)) (zero_le_one.trans (hC p h))
    have hh := mul_le_mul (mul_le_mul (hβC 3) (hβC 7) (hp 7 (by decide)) (hr 3 (by decide)))
      (hβC 31) (hp 31 (by decide)) (mul_nonneg (hr 3 (by decide)) (hr 7 (by decide)))
    refine hh.trans ?_
    by_cases h : collision <;> norm_num [α, C, c607, h]
  · refine (hβC 8191).trans ?_
    by_cases h : 16381 ∈ P <;> norm_num [α, C, h]
  · intro h
    exact (hβC 8191).trans (by norm_num [α, C, h])
  · have h0 : 0 ≤ β 524287 := zero_le_one.trans ((ha1 _).trans (hβlow _ (by decide)))
    have h1 : 0 ≤ α 131071 * C 131071 := by norm_num [α, C, B]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (hβC 131071) (hβC 524287) h0 h1) (by norm_num)).trans ?_
    norm_num [α, C, B]
  · exact (hβC 6361).trans_eq (by norm_num [α, C, B])
  · exact (hβC 6661).trans_eq (by norm_num [α, C, B])
  · exact (hβC 6781).trans_eq (by norm_num [α, C, B])
  · exact (hβC 7417).trans_eq (by norm_num [α, C, B])
  · exact (hβC 12301).trans_eq (by norm_num [α, C, B])

theorem mersenne_root_weight {P M : Finset ℕ} {β : ℕ → ℚ} (hMP : M ⊆ P)
    (hM : ∀ q ∈ M, q.Prime ∧ q ≠ 127 ∧ ∃ k, q + 1 = 2 ^ k)
    (hβ : ∀ p, 2 ≤ p → 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hF : β 3 * β 7 * β 31 ≤ (8388608 / 4196191 : ℚ) * (1 + 7801 / 100000000))
    (h8 : β 8191 ≤ (1 + 1872 / 10000000 : ℚ))
    (h8' : 16381 ∉ P → β 8191 ≤ (1 + 1288 / 10000000 : ℚ))
    (hT : β 131071 * β 524287 * ((2 ^ 31 : ℚ) / (2 ^ 31 - 4)) ≤ (1 + 113 / 10000000 : ℚ)) :
    ∏ q ∈ M, β q ≤ (8388608 / 4196191 : ℚ) * (1 + 7801 / 100000000) * (1 + 113 / 10000000) *
      (if 8191 ∈ P then if 16381 ∈ P then 1 + 1872 / 10000000 else 1 + 1288 / 10000000 else 1) := by
  let T := (2 ^ 31 : ℚ) / (2 ^ 31 - 4)
  let K : Finset ℕ := {3, 7, 31, 131071, 524287}
  let I : Finset ℕ := if 8191 ∈ P then {8191} else ∅
  let D : ℚ := if 8191 ∈ P then if 16381 ∈ P then 1 + 1872 / 10000000 else 1 + 1288 / 10000000 else 1
  have hK : M.filter (fun q => q < 2 ^ 31 - 1) ⊆ K ∪ I := by
    intro q hq
    obtain ⟨hqM, hql⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqP, hq127, k, he⟩ := hM q hqM
    have hv := mersenne_below_power hqP he hql
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [K]
    · simp [K]
    · simp [K]
    · exact False.elim (hq127 rfl)
    · simp [I, hMP hqM]
    · simp [K]
    · simp [K]
  have hpos (q : ℕ) (hq : 2 ≤ q) : 0 ≤ β q := zero_le_one.trans (hβ q hq).1
  have hKI (q : ℕ) (hq : q ∈ K ∪ I) : 2 ≤ q := by
    rcases Finset.mem_union.mp hq with hq | hq
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    · by_cases h : 8191 ∈ P <;> simp [I, h] at hq
      simp [hq]
  have hleft := Finset.prod_le_prod_of_subset_of_one_le (f := β) hK
    (fun q hq => hpos q (hKI q (hK hq))) (fun q hq _ => (hβ q (hKI q hq)).1)
  have hright : ∏ q ∈ M.filter (fun q => ¬q < 2 ^ 31 - 1), β q ≤ T := by
    refine (Finset.prod_le_prod (fun q hq => hpos q (hM q (Finset.mem_filter.mp hq).1).1.two_le)
      (fun q hq => (hβ q (hM q (Finset.mem_filter.mp hq).1).1.two_le).2)).trans ?_
    exact mersenne_tail_prod_le (fun q hq => ⟨le_of_not_gt (Finset.mem_filter.mp hq).2, (hM q (Finset.mem_filter.mp hq).1).2.2⟩)
  have hdisj : Disjoint K I := by
    by_cases h : 8191 ∈ P <;> simp [K, I, h, Finset.disjoint_right]
  have hI : ∏ q ∈ I, β q ≤ D := by
    by_cases h : 8191 ∈ P
    · by_cases h' : 16381 ∈ P
      · simpa [I, D, h, h'] using h8
      · simpa [I, D, h, h'] using h8' h'
    · simp [I, D, h]
  have hKprod : (∏ q ∈ K, β q) = (β 3 * β 7 * β 31) * (β 131071 * β 524287) := by
    norm_num [K, Finset.prod_insert]
    ring
  have hIpos : 0 ≤ ∏ q ∈ I, β q := Finset.prod_nonneg fun q hq => hpos q (hKI q (Finset.mem_union_right _ hq))
  have hLpos : 0 ≤ ∏ q ∈ M.filter (fun q => q < 2 ^ 31 - 1), β q :=
    Finset.prod_nonneg fun q hq => hpos q (hM q (Finset.mem_filter.mp hq).1).1.two_le
  rw [← Finset.prod_filter_mul_prod_filter_not M (fun q => q < 2 ^ 31 - 1) β]
  calc
    _ ≤ (∏ q ∈ K ∪ I, β q) * T :=
      mul_le_mul hleft hright
        (Finset.prod_nonneg fun q hq => hpos q (hM q (Finset.mem_filter.mp hq).1).1.two_le)
        (Finset.prod_nonneg fun q hq => hpos q (hKI q hq))
    _ = (β 3 * β 7 * β 31) * (β 131071 * β 524287 * T) * (∏ q ∈ I, β q) := by
      rw [Finset.prod_union hdisj, hKprod]
      ring
    _ ≤ _ := by
      have hf0 : 0 ≤ (8388608 / 4196191 : ℚ) * (1 + 7801 / 100000000) := by norm_num
      have ht0 : 0 ≤ β 131071 * β 524287 * T := by
        have h1 := hpos 131071 (by decide)
        have h2 := hpos 524287 (by decide)
        positivity
      exact mul_le_mul (mul_le_mul hF hT ht0 hf0) hI hIpos (by norm_num)

theorem unitary_abundancy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  have hp : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) = (n : ℚ) := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
  have hprod : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  calc
    _ = ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp'
      have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.mem_primeFactors.mp hp').1.pos
      field_simp [(pow_pos hp0 (n.factorization p)).ne']
      ring
    _ = 2 := by
      rw [Finset.prod_div_distrib, hprod, hp]
      field_simp [hn0]

theorem odd_part_two_pow_mul_prime {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 ^ a * p) / 2 ^ (2 ^ a * p).factorization 2 = p := by
  have hp' : ¬2 ∣ p := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  rw [Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hp', add_zero]
  exact Nat.mul_div_cancel_left p (Nat.pow_pos Nat.zero_lt_two)

theorem smooth_root_sum_with_missing_successor {S L : Finset ℕ} {p a q₀ : ℕ}
    (hS : ∀ z ∈ S, 2 ≤ z) (hp : p.Prime) (hp2 : p ≠ 2) (hpS : p ∈ S) (ha : 1 ≤ a)
    (hq₀ : q₀ ∉ L) (he : q₀ + 1 = 2 ^ a * p) (hmod : (q₀ + 1) % 3 = 2)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ((q + 1) / 2 ^ (q + 1).factorization 2).primeFactors ⊆ S) :
    (∑ q ∈ L, 1 / ((q : ℚ) + 1)) + 1 / ((q₀ : ℚ) + 1) ≤
      (2 / 3 : ℚ) * ((∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹) - 1) := by
  have h := smooth_root_successor_sum_bound (L := insert q₀ L) hS (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · refine ⟨?_, hmod, ?_, ?_⟩
      · rw [he]
        exact (dvd_pow_self 2 (Nat.ne_of_gt ha)).mul_right p
      · rw [he, odd_part_two_pow_mul_prime hp hp2]
        exact hp.ne_one
      · rw [he, odd_part_two_pow_mul_prime hp hp2, hp.primeFactors]
        exact Finset.singleton_subset_iff.mpr hpS
    · exact hL q hq)
  rw [Finset.sum_insert hq₀, add_comm] at h
  exact h

theorem smooth_root_weight_with_exception {S L : Finset ℕ} {β : ℕ → ℚ} {p a q₀ : ℕ} {K : ℚ}
    (hS : ∀ z ∈ S, 2 ≤ z) (hp : p.Prime) (hp2 : p ≠ 2) (hpS : p ∈ S) (ha : 1 ≤ a)
    (he : q₀ + 1 = 2 ^ a * p) (hmod : (q₀ + 1) % 3 = 2) (hK : 1 ≤ K) (hq₀ : q₀ ∈ L → β q₀ ≤ K)
    (hL : ∀ q ∈ L, 6301 ≤ q ∧ 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
      (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧ ((q + 1) / 2 ^ (q + 1).factorization 2).primeFactors ⊆ S)
    (hβ : ∀ q ∈ L, β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) :
    let C : ℚ := 2 * (6302 / 6300)
    (∑ q ∈ L, (β q - 1)) + C / ((q₀ : ℚ) + 1) - (K - 1) ≤
      C * ((2 / 3 : ℚ) * ((∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹) - 1)) := by
  intro C
  have hc : 0 ≤ C := by norm_num [C]
  have gap := smooth_root_sum_with_missing_successor (L := L.erase q₀) hS hp hp2 hpS ha
    (Finset.notMem_erase _ _) he hmod (fun q hq => (hL q (Finset.mem_of_mem_erase hq)).2)
  have hrest : ∑ q ∈ L.erase q₀, (β q - 1) ≤ C * ∑ q ∈ L.erase q₀, 1 / ((q : ℚ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hqL := Finset.mem_of_mem_erase hq
    have hq' : (6301 : ℚ) ≤ q := by exact_mod_cast (hL q hqL).1
    have hq1 : 0 < (q : ℚ) - 1 := by linarith
    calc
      β q - 1 ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) - 1 := sub_le_sub_right (hβ q hqL) _
      _ = 2 / ((q : ℚ) - 1) := by field_simp [hq1.ne']; ring
      _ ≤ C * (1 / ((q : ℚ) + 1)) := by
        dsimp [C]
        rw [mul_one_div, div_le_div_iff₀ hq1 (by positivity)]
        linarith
  have hsplit : ∑ q ∈ L, (β q - 1) ≤ (K - 1) + ∑ q ∈ L.erase q₀, (β q - 1) := by
    by_cases hm : q₀ ∈ L
    · rw [← Finset.add_sum_erase _ (fun q => β q - 1) hm]
      exact add_le_add_left (sub_le_sub_right (hq₀ hm) 1) _
    · rw [Finset.erase_eq_of_notMem hm]
      linarith
  have hg := mul_le_mul_of_nonneg_left gap hc
  rw [mul_add, mul_one_div] at hg
  linarith

theorem smooth_root_sum_with_even_fiber {S L : Finset ℕ} {p : ℕ}
    (hS : ∀ z ∈ S, 2 ≤ z) (hp : p.Prime) (hpS : p ∈ S) (hpmod : p % 3 = 2)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ((q + 1) / 2 ^ (q + 1).factorization 2).primeFactors ⊆ S) :
    (∑ q ∈ L, 1 / ((q : ℚ) + 1)) + 1 / (3 * (p : ℚ)) ≤
      (2 / 3 : ℚ) * ((∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹) - 1) := by
  let odd (q : ℕ) := (q + 1) / 2 ^ (q + 1).factorization 2
  let W := insert p (L.image odd)
  have hpW : p ∈ W := Finset.mem_insert_self _ _
  have hW (u : ℕ) (hu : u ∈ W) : 0 < u ∧ u ≠ 1 ∧ u.primeFactors ⊆ S := by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨hp.pos, hp.ne_one, by rw [hp.primeFactors]; exact Finset.singleton_subset_iff.mpr hpS⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨Nat.ordCompl_pos 2 (Nat.succ_ne_zero q), (hL q hq).2.2⟩
  have hW1 : 1 ∉ W := fun h => (hW 1 h).2.1 rfl
  have hsum := smooth_reciprocal_sum_bound (S := S) (U := insert 1 W) hS (by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp
    · exact ⟨(hW u hu).1.ne', (hW u hu).2.2⟩)
  rw [Finset.sum_insert hW1] at hsum
  simp only [Nat.cast_one, div_one] at hsum
  let f (u : ℕ) : ℚ := if u = p then 1 / (3 * (u : ℚ)) else 2 / (3 * (u : ℚ))
  have hg (u : ℕ) (hu : u ∈ W) :
      ∑ q ∈ L.filter (fun q => odd q = u), 1 / ((q : ℚ) + 1) ≤ f u := by
    have hpar (q : ℕ) (hq : q ∈ L.filter (fun q => odd q = u)) :
        ∃ k : ℕ, q + 1 = 2 ^ (2 * k + (if u % 3 = 1 then 1 else 2)) * u := by
      obtain ⟨hqL, he⟩ := Finset.mem_filter.mp hq
      exact successor_exponent_parity (hL q hqL).1 (hL q hqL).2.1 he
    by_cases hup : u = p
    · subst u
      have hpar' : ∀ q ∈ L.filter (fun q => odd q = p), ∃ k : ℕ, q + 1 = 2 ^ (2 * k + 2) * p := by
        intro q hq
        simpa [hpmod] using hpar q hq
      have hgeo := geometric_successor_sum_bound_at hpar'
      refine hgeo.trans_eq ?_
      simp only [f, if_pos rfl]
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp [hpq]
      norm_num
    · simp only [f, if_neg hup]
      exact geometric_successor_sum_bound (hW u hu).1 (by split <;> decide) hpar
  have hraw : ∑ q ∈ L, 1 / ((q : ℚ) + 1) ≤ ∑ u ∈ W, f u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := odd) (t := W)
      (fun q hq => Finset.mem_insert_of_mem (Finset.mem_image_of_mem odd hq))]
    exact Finset.sum_le_sum hg
  have hf : (∑ u ∈ W, f u) + 1 / (3 * (p : ℚ)) = (2 / 3 : ℚ) * ∑ u ∈ W, 1 / (u : ℚ) := by
    rw [← Finset.add_sum_erase W f hpW, ← Finset.add_sum_erase W (fun u => 1 / (u : ℚ)) hpW]
    have hrest : (∑ u ∈ W.erase p, f u) = (2 / 3 : ℚ) * ∑ u ∈ W.erase p, 1 / (u : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [show f u = 2 / (3 * (u : ℚ)) from if_neg (Finset.ne_of_mem_erase hu)]
      ring
    rw [hrest]
    simp only [f, if_pos rfl]
    ring
  linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem small_kernel_prime_cases :
    let Check (lo hi : ℕ) (ks exceptional : List ℕ) :=
      ∀ p : ℕ, lo ≤ p → p < hi → p.Prime → p % 3 = 1 →
        (∃ k ∈ ks, ¬(2 ^ k * p - 1).Prime) ∨ p ∈ exceptional
    Check 3151 3709 [1, 3] [3181, 3331, 3391] ∧
    Check 3676 8000 [1, 3, 5] [3709, 6151] := by
  intro Check
  let test (ks exceptional : List ℕ) (p : ℕ) : Bool :=
    decide (p.minFac ≠ p ∨ p % 3 ≠ 1) ||
      ks.any (fun k => let q := 2 ^ k * p - 1; decide (q.minFac ≠ q)) || decide (p ∈ exceptional)
  have transfer {lo hi : ℕ} {ks exceptional : List ℕ}
      (hc : (List.range' lo (hi - lo)).all (test ks exceptional) = true) : Check lo hi ks exceptional := by
    intro p hl hh hp hm
    have hp' : p ∈ List.range' lo (hi - lo) := List.mem_range'_1.mpr ⟨hl, by omega⟩
    have h := List.all_eq_true.mp hc p hp'
    change (decide (p.minFac ≠ p ∨ p % 3 ≠ 1) ||
      ks.any (fun k => let q := 2 ^ k * p - 1; decide (q.minFac ≠ q)) || decide (p ∈ exceptional)) = true at h
    rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact False.elim (h.elim (fun h => h hp.minFac_eq) (fun h => h hm))
    · obtain ⟨k, hk, hq⟩ := List.any_eq_true.mp h
      exact Or.inl ⟨k, hk, fun hprime => of_decide_eq_true hq hprime.minFac_eq⟩
    · exact Or.inr h
  exact ⟨transfer (by decide +kernel), transfer (by decide +kernel)⟩

theorem root_excess_from_successor_sum {L : Finset ℕ} {β : ℕ → ℚ} {loss bound : ℚ}
    (hL : ∀ q ∈ L, 6301 ≤ q) (hβ : ∀ q ∈ L, β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hsum : (∑ q ∈ L, 1 / ((q : ℚ) + 1)) + loss ≤ bound) :
    let C : ℚ := 2 * (6302 / 6300)
    (∑ q ∈ L, (β q - 1)) + C * loss ≤ C * bound := by
  intro C
  have hrest : ∑ q ∈ L, (β q - 1) ≤ C * ∑ q ∈ L, 1 / ((q : ℚ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hq' : (6301 : ℚ) ≤ q := by exact_mod_cast hL q hq
    have hq1 : 0 < (q : ℚ) - 1 := by linarith
    calc
      β q - 1 ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) - 1 := sub_le_sub_right (hβ q hq) _
      _ = 2 / ((q : ℚ) - 1) := by field_simp [hq1.ne']; ring
      _ ≤ C * (1 / ((q : ℚ) + 1)) := by
        dsimp [C]
        rw [mul_one_div, div_le_div_iff₀ hq1 (by positivity)]
        linarith
  have h := mul_le_mul_of_nonneg_left hsum (by norm_num [C] : 0 ≤ C)
  rw [mul_add] at h
  exact (add_le_add_left hrest _).trans h

theorem remaining_weighted_abundancy_le {S L : Finset ℕ} {m : ℕ} {H δ : ℚ} (e : ℕ → ℕ) (β : ℕ → ℚ)
    (hm : 2 ≤ m) (hfloor : ∀ z ∈ S, m ≤ z) (hH : ∑ z ∈ S, 1 / (z : ℚ) ≤ H)
    (he : ∀ z ∈ S, 2 ≤ e z) (hdisj : Disjoint S L) (hβ : ∀ q ∈ L, 1 ≤ β q)
    (hroots : (∑ q ∈ L, (β q - 1)) + δ ≤
      (4 / 3 : ℚ) * (6302 / 6300) * ((∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹) - 1)) :
    let μ : ℚ := ((m : ℚ) / (m - 1 : ℚ)) * H
    let b : ℚ := (4 / 3) * (6302 / 6300) * μ / (1 - μ) + H / m - δ
    μ < 1 → b < 1 → (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ e z)) * (∏ q ∈ L, β q) ≤ 1 / (1 - b) := by
  intro μ b hμ hb
  have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m : ℚ) - 1 := by linarith
  have hzm (z : ℕ) (hz : z ∈ S) : (m : ℚ) ≤ z := by exact_mod_cast hfloor z hz
  have hmu : ∑ z ∈ S, 1 / ((z : ℚ) - 1) ≤ μ := by
    dsimp [μ]
    calc
      ∑ z ∈ S, 1 / ((z : ℚ) - 1) ≤ ∑ z ∈ S, ((m : ℚ) / (m - 1 : ℚ)) * (1 / (z : ℚ)) := by
        apply Finset.sum_le_sum
        intro z hz
        have hzq := hzm z hz
        rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (mul_pos hm1 (by linarith))]
        nlinarith
      _ = ((m : ℚ) / (m - 1 : ℚ)) * ∑ z ∈ S, 1 / (z : ℚ) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (div_nonneg (by positivity) hm1.le)
  have heuler : ∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹ ≤ 1 / (1 - μ) := by
    calc
      ∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹ = ∏ z ∈ S, (1 + 1 / ((z : ℚ) - 1)) := by
        apply Finset.prod_congr rfl
        intro z hz
        have hzq : (2 : ℚ) ≤ z := hmq.trans (hzm z hz)
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        have hdiff : 1 - 1 / (z : ℚ) = ((z : ℚ) - 1) / (z : ℚ) := by field_simp [hz0]
        rw [hdiff, inv_div]
        field_simp [hz1]
        ring
      _ ≤ 1 / (1 - ∑ z ∈ S, 1 / ((z : ℚ) - 1)) :=
        prod_le_inv_one_sub_sum (fun z hz => div_nonneg zero_le_one (by linarith [hzm z hz])) (hmu.trans_lt hμ)
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hμ) (by linarith)
  have hrepeated : ∑ z ∈ S, 1 / (z : ℚ) ^ e z ≤ H / m := by
    have hc : ∑ z ∈ S, 1 / (z : ℚ) ^ e z ≤ (1 / (m : ℚ)) * ∑ z ∈ S, 1 / (z : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z hz
      have hzq := hzm z hz
      have hzpos : (0 : ℚ) < z := by linarith
      have hzpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ e z := pow_le_pow_right₀ (by linarith) (he z hz)
      rw [div_mul_div_comm, one_mul]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact (mul_le_mul_of_nonneg_right hzq hzpos.le).trans (by simpa [pow_two] using hzpow)
    refine hc.trans ((mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℚ) ≤ 1 / m)).trans_eq ?_)
    ring
  have hsumL : ∑ q ∈ L, (β q - 1) ≤ (4 / 3 : ℚ) * (6302 / 6300) * μ / (1 - μ) - δ := by
    have hl := hroots.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right heuler 1) (by norm_num))
    have heq : (4 / 3 : ℚ) * (6302 / 6300) * (1 / (1 - μ) - 1) =
        (4 / 3 : ℚ) * (6302 / 6300) * μ / (1 - μ) := by
      field_simp [(sub_pos.mpr hμ).ne']
      ring
    rw [heq] at hl
    linarith
  classical
  let f (p : ℕ) : ℚ := if p ∈ S then 1 / (p : ℚ) ^ e p else β p - 1
  have hfs (p : ℕ) (hp : p ∈ S) : f p = 1 / (p : ℚ) ^ e p := if_pos hp
  have hfl (p : ℕ) (hp : p ∈ L) : f p = β p - 1 := if_neg (fun hp' => Finset.disjoint_left.mp hdisj hp' hp)
  have hf (p : ℕ) (hp : p ∈ S ∪ L) : 0 ≤ f p := by
    rcases Finset.mem_union.mp hp with hp | hp
    · rw [hfs p hp]; positivity
    · rw [hfl p hp]; exact sub_nonneg.mpr (hβ p hp)
  have hsum : ∑ p ∈ S ∪ L, f p ≤ b := by
    rw [Finset.sum_union hdisj, Finset.sum_congr rfl hfs, Finset.sum_congr rfl hfl]
    dsimp [b]
    linarith
  have hprod := prod_le_inv_one_sub_sum hf (hsum.trans_lt hb)
  rw [Finset.prod_union hdisj] at hprod
  have hps : ∏ p ∈ S, (1 + f p) = ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p) :=
    Finset.prod_congr rfl (fun p hp => by rw [hfs p hp])
  have hpl : ∏ p ∈ L, (1 + f p) = ∏ p ∈ L, β p :=
    Finset.prod_congr rfl (fun p hp => by rw [hfl p hp]; ring)
  rw [hps, hpl] at hprod
  exact hprod.trans (div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hb) (by linarith))

theorem reciprocal_sum_of_complement {S T : Finset ℕ} {m N : ℕ} (hT : T ⊆ S)
    (hm : 0 < m) (hN : 0 < N) (hLarge : ∀ z ∈ T, N ≤ z) (hRest : ∀ z ∈ S \ T, m ≤ z) :
    ∑ z ∈ S, 1 / (z : ℚ) ≤ ((S \ T).card : ℚ) / m + (T.card : ℚ) / N := by
  have hc (U : Finset ℕ) (a : ℕ) (ha : 0 < a) (hU : ∀ z ∈ U, a ≤ z) :
      ∑ z ∈ U, 1 / (z : ℚ) ≤ (U.card : ℚ) / a := by
    have haq : (0 : ℚ) < a := by exact_mod_cast ha
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℚ) / a) ?_).trans_eq ?_
    · intro z hz
      exact div_le_div_of_nonneg_left zero_le_one haq (by exact_mod_cast hU z hz)
    · simp [div_eq_mul_inv]
  rw [← Finset.sum_sdiff hT]
  exact add_le_add (hc _ _ hm hRest) (hc _ _ hN hLarge)

set_option maxHeartbeats 3000000 in
theorem fermat_seven_kernel {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h3967 : ¬3967 ∣ n) (hthick : (5001 : ℚ) / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (ha : 128 ≤ padicValNat 2 n)
    (hq1 : 59649589127497217 ^ 16 ∣ n) (hq2 : 5704689200685129054721 ^ 8 ∣ n) :
    3 ≤ S.card ∧ S.card ≤ 11 ∧ 8191 ∣ n ∧ ¬8191 ^ 2 ∣ n ∧
      (¬ (16381 ∣ n ∧ ¬16381 ^ 2 ∣ n) → S.card ≤ 7) := by
  classical
  have hs3 := kernel_card_lower hS hq1 hq2 hthick
  have floor_at {s m : ℕ} (hs : s ≤ S.card) (hm : 4 * m ≤ 2101 * s + 6302) : ∀ z ∈ S, m ≤ z := by
    intro z hz
    have hz' := kernel_floor_linear (fun z hz => (hadm z hz).2) hcap hz
    have hs' := Nat.mul_le_mul_left 2101 hs
    clear hq1 hq2 h3 h5 h7 h19 h31 h223 h607 h3967
    omega
  have h3151 : ∀ z ∈ S, 3151 ≤ z := floor_at hs3 (by decide)
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ S)
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ ¬q ^ 2 ∣ n :=
    (simple_prime_mem hn.2.ne' hS).mp hq
  obtain ⟨g, β, hbot, hβ, hpath, hF, h8191, h8191', hT, h6361, h6661, h6781, h7417, h12301⟩ :=
    fixed_chain_majorants hn hS h3151 h3 h5 h7 h19 h31 h223 h607 hw h3967 hadm
  let Q := P.filter (fun q => g q ∉ P)
  let isM (q : ℕ) : Prop := (q + 1) / 2 ^ (q + 1).factorization 2 = 1
  let M := Q.filter isM
  let L := Q.filter (fun q => ¬isM q)
  have mp (q : ℕ) (hq : q ∈ M) : q ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have lp (q : ℕ) (hq : q ∈ L) : q ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  let A : ℚ := 1 + 1 / 2 ^ (128 : ℕ)
  let W : ℚ := (8388608 / 4196191) * (1 + 7801 / 100000000) * (1 + 113 / 10000000)
  let D : ℚ := if 8191 ∈ P then if 16381 ∈ P then 1 + 1872 / 10000000 else 1 + 1288 / 10000000 else 1
  let G : ℚ := ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ n.factorization z)
  let J : ℚ := ∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hD0 : 0 ≤ D := by
    dsimp only [D]
    by_cases h : 8191 ∈ P <;> by_cases h' : 16381 ∈ P <;> norm_num [h, h']
  have hm : ∏ q ∈ M, β q ≤ W * D := by
    apply mersenne_root_weight (P := P) (fun q hq => mp q hq) ?_ hβ hF h8191 h8191' hT
    intro q hq
    have hqP := hP q (mp q hq)
    refine ⟨hqP.1, ?_, (q + 1).factorization 2, ?_⟩
    · intro he
      rcases he with rfl
      have hbad := hw 127 hqP.1 hqP.2.2.1 (by decide)
      norm_num at hbad
    · have hodd := (Finset.mem_filter.mp hq).2
      have he := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
      change (q + 1) / 2 ^ (q + 1).factorization 2 = 1 at hodd
      change 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) = q + 1 at he
      rwa [hodd, mul_one, eq_comm] at he
  have hl : ∏ q ∈ L, β q ≤ J := Finset.prod_le_prod
    (fun q hq => zero_le_one.trans (hβ q (hP q (lp q hq)).1.two_le).1)
    (fun q hq => (hβ q (hP q (lp q hq)).1.two_le).2)
  have hl0 : 0 ≤ ∏ q ∈ L, β q := Finset.prod_nonneg
    (fun q hq => zero_le_one.trans (hβ q (hP q (lp q hq)).1.two_le).1)
  have hj0 : 0 ≤ J := hl0.trans hl
  have hW0 : 0 ≤ W := by norm_num [W]
  have hsimp : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ W * D * J := by
    refine hpath.trans ?_
    change ∏ q ∈ Q, β q ≤ W * D * J
    rw [← Finset.prod_filter_mul_prod_filter_not Q isM β]
    exact mul_le_mul hm hl hl0 (mul_nonneg hW0 hD0)
  have h2 : 2 ∣ n := by
    have hd : 2 ^ 1 ∣ 2 ^ padicValNat 2 n := pow_dvd_pow 2 ((by decide : 1 ≤ 128).trans ha)
    simpa only [pow_one] using hd.trans pow_padicValNat_dvd
  have hmem2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩
  have hSset : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
    ext p
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
    obtain ⟨hp, hp2, hpd⟩ := (hS p).mp h
    have hpn : p ∣ n := by
      simpa only [pow_one] using (pow_dvd_pow p (by decide : 1 ≤ 2)).trans hpd
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩, h⟩
  have hA : (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) ≤ A := by
    have hp : (2 : ℚ) ^ (128 : ℕ) ≤ (2 : ℚ) ^ padicValNat 2 n :=
      pow_le_pow_right₀ (by norm_num) ha
    simpa only [A, add_comm] using add_le_add_left
      (div_le_div_of_nonneg_left (show (0 : ℚ) ≤ 1 from zero_le_one) (by positivity) hp) (1 : ℚ)
  have hPprod : (∏ p ∈ P, (1 + 1 / (p : ℚ) ^ n.factorization p)) = ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hpr, _, hpd, hpsq⟩ := hP p hp
    rw [simple_fact hn.2.ne' hpr hpd hpsq, pow_one]
  have hab := unitary_abundancy hn
  rw [← Finset.mul_prod_erase _ _ hmem2,
    ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun p => p ∈ S), hSset,
    Nat.factorization_def n Nat.prime_two] at hab
  change (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (G * ∏ p ∈ P, (1 + 1 / (p : ℚ) ^ n.factorization p)) = 2 at hab
  rw [hPprod] at hab
  have hg0 : 0 ≤ G := Finset.prod_nonneg fun p _ => by positivity
  have hp0 : 0 ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hA0 : 0 ≤ A := by norm_num [A]
  have hupper : 2 ≤ A * W * D * (G * J) := by
    calc
      2 = (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (G * ∏ p ∈ P, (1 + 1 / (p : ℚ))) := hab.symm
      _ ≤ A * (G * (W * D * J)) := mul_le_mul hA (mul_le_mul_of_nonneg_left hsimp hg0) (mul_nonneg hg0 hp0) hA0
      _ = _ := by ring
  have hL : ∀ q ∈ L, 6301 ≤ q ∧ 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
      (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧ ((q + 1) / 2 ^ (q + 1).factorization 2).primeFactors ⊆ S := by
    intro q hq
    obtain ⟨hqQ, hnM⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpr, hq2, hqd, hqsq⟩ := hP q (lp q hq)
    exact non_mersenne_bottom hn hS h3151 h5 hw
      (small_simple_excluded hn hS hadm h3151 hw h5 h19 h223 h607 h3967) hpr hq2 hqd hqsq hnM (hbot q hqQ)
  have hSL : Disjoint S L := Finset.disjoint_left.mpr (fun p hp hL => (Finset.mem_filter.mp (lp p hL)).2 hp)
  have he (z : ℕ) (hz : z ∈ S) : 2 ≤ n.factorization z :=
    ((hS z).mp hz).1.pow_dvd_iff_le_factorization hn.2.ne' |>.mp ((hS z).mp hz).2.2
  let H (s : ℕ) : ℚ := 4 / (2097 * ((s : ℚ) + 3))
  let μ (s m : ℕ) : ℚ := ((m : ℚ) / (m - 1 : ℚ)) * H s
  let b (s m : ℕ) : ℚ := (4 / 3) * (6302 / 6300) * μ s m / (1 - μ s m) + H s / m
  have impossible {s m : ℕ} {d : ℚ} (hs : s ≤ S.card) (hm : 2 ≤ m) (hfm : 4 * m ≤ 2101 * s + 6302)
      (hd : D ≤ d) (hμ : μ s m < 1) (hb : b s m < 1) (hnumerical : A * W * d * (1 / (1 - b s m)) < 2) : False := by
    have hr := remaining_abundancy_le n.factorization hs hm (floor_at hs hfm) (fun z hz => (hadm z hz).2) hcap he hSL hL hμ hb
    have hF0 := mul_nonneg hA0 hW0
    have hd0 := hD0.trans hd
    have hb' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hF0) (mul_nonneg hg0 hj0)
    exact hnumerical.not_ge (hupper.trans (hb'.trans (mul_le_mul_of_nonneg_left hr (mul_nonneg hF0 hd0))))
  have h11 : S.card ≤ 11 := by
    by_contra! h
    have hd : D ≤ 1 + 1872 / 10000000 := by
      by_cases h₈ : 8191 ∈ P <;> by_cases h₁₆ : 16381 ∈ P <;> norm_num [D, h₈, h₁₆]
    exact impossible (s := 12) (m := 7878) h (by decide) (by decide) hd
      (by norm_num [μ, H]) (by norm_num [b, μ, H]) (by norm_num [A, W, b, μ, H])
  have h7' : ¬ (16381 ∣ n ∧ ¬16381 ^ 2 ∣ n) → S.card ≤ 7 := by
    intro h16
    by_contra! h
    have h16' : 16381 ∉ P := fun hp => h16 ⟨(hP _ hp).2.2.1, (hP _ hp).2.2.2⟩
    have hd : D ≤ 1 + 1288 / 10000000 := by
      by_cases h₈ : 8191 ∈ P <;> norm_num [D, h₈, h16']
    exact impossible (s := 8) (m := 5777) h (by decide) (by decide) hd
      (by norm_num [μ, H]) (by norm_num [b, μ, H]) (by norm_num [A, W, b, μ, H])
  have h4' : 8191 ∉ P → S.card ≤ 4 := by
    intro h8'
    by_contra! h
    have hd : D ≤ 1 := by simp [D, h8']
    exact impossible (s := 5) (m := 4201) h (by decide) (by decide) hd
      (by norm_num [μ, H]) (by norm_num [b, μ, H]) (by norm_num [A, W, b, μ, H])
  have h8 : 8191 ∣ n ∧ ¬8191 ^ 2 ∣ n := by
    by_contra hNo
    have h8191not : 8191 ∉ P := fun hp => hNo ⟨(hP _ hp).2.2.1, (hP _ hp).2.2.2⟩
    have h4 := h4' h8191not
    have hcard : S.card = 3 ∨ S.card = 4 := by
      clear hq1 hq2 h3 h5 h7 h19 h31 h223 h607 h3967 hNo
      omega
    -- With no 8191 chain, use the actual root weights in the two small kernels.
    let V : ℚ := ∏ q ∈ L, β q
    have hsimple : ∏ q ∈ P, (1 + 1 / (q : ℚ)) ≤ W * V := by
      refine hpath.trans ?_
      change ∏ q ∈ Q, β q ≤ W * V
      rw [← Finset.prod_filter_mul_prod_filter_not Q isM β]
      exact mul_le_mul_of_nonneg_right (by simpa [D, h8191not] using hm) hl0
    have hwhole : 2 ≤ A * W * (G * V) := by
      calc
        2 = (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (G * ∏ q ∈ P, (1 + 1 / (q : ℚ))) := hab.symm
        _ ≤ A * (G * (W * V)) := mul_le_mul hA (mul_le_mul_of_nonneg_left hsimple hg0) (mul_nonneg hg0 hp0) hA0
        _ = _ := by ring
    let C : ℚ := 2 * (6302 / 6300)
    let E : ℚ := (2 / 3 : ℚ) * ((∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹) - 1)
    let X : ℚ := ∑ q ∈ L, (β q - 1)
    have hprimeS (p : ℕ) (hp : p ∈ S) : p.Prime := ((hS p).mp hp).1
    have hSL0 (q : ℕ) (hq : q ∈ L) : 6301 ≤ q := (hL q hq).1
    have hSL1 (q : ℕ) (hq : q ∈ L) : 1 ≤ β q := (hβ q (hP q (lp q hq)).1.two_le).1
    have hSL2 (q : ℕ) (hq : q ∈ L) : β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
      (hβ q (hP q (lp q hq)).1.two_le).2
    have hbase : X + 0 ≤ C * E := by
      have hr := smooth_root_successor_sum_bound (S := S) (L := L)
        (fun p hp => (hprimeS p hp).two_le) (fun q hq => (hL q hq).2)
      simpa only [mul_zero] using root_excess_from_successor_sum hSL0 hSL2 (loss := 0) (by rw [add_zero]; exact hr)
    have even_saving {p : ℕ} (hp : p ∈ S) (hmod : p % 3 = 2) : X + C * (1 / (3 * (p : ℚ))) ≤ C * E :=
      root_excess_from_successor_sum hSL0 hSL2
        (smooth_root_sum_with_even_fiber (fun p hp => (hprimeS p hp).two_le)
          (hprimeS p hp) hp hmod (fun q hq => (hL q hq).2))
    have root_saving {p k : ℕ} {K : ℚ} (hp : p ∈ S) (hpmod : p % 3 = 1) (hk : 1 ≤ k)
        (hkodd : k % 2 = 1) (hK : 1 ≤ K) (hr : 2 ^ k * p - 1 ∈ L → β (2 ^ k * p - 1) ≤ K) :
        X + (C / ((2 : ℚ) ^ k * p) - (K - 1)) ≤ C * E := by
      let q := 2 ^ k * p - 1
      have hprod : q + 1 = 2 ^ k * p := Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprimeS p hp).pos)
      have hmod : (q + 1) % 3 = 2 := by rw [hprod, Nat.mul_mod, two_pow_mod_three, hkodd, hpmod]
      have hh := smooth_root_weight_with_exception (S := S) (L := L) (β := β)
        (fun p hp => (hprimeS p hp).two_le) (hprimeS p hp) ((hS p).mp hp).2.1 hp hk hprod hmod hK hr hL hSL2
      have hcast : (q : ℚ) + 1 = (2 : ℚ) ^ k * (p : ℚ) := by exact_mod_cast hprod
      change X + C / ((q : ℚ) + 1) - (K - 1) ≤ C * E at hh
      simpa only [hcast, add_sub_assoc] using hh
    have composite_saving {p k : ℕ} (hp : p ∈ S) (hpmod : p % 3 = 1) (hk : 1 ≤ k) (hkodd : k % 2 = 1)
        (hnprime : ¬(2 ^ k * p - 1).Prime) : X + C / ((2 : ℚ) ^ k * p) ≤ C * E := by
      have hh := root_saving hp hpmod hk hkodd (K := 1) le_rfl
        (fun h => False.elim (hnprime (hP _ (lp _ h)).1))
      simpa only [sub_self, sub_zero] using hh
    have weaken {d d' : ℚ} (hle : d ≤ d') (hs : X + d' ≤ C * E) : X + d ≤ C * E := by linarith
    have compare_loss {p k u v : ℕ} (hp : p ∈ S) (hpu : p ≤ u) (hkv : k ≤ v) :
        C / ((2 : ℚ) ^ v * u) ≤ C / ((2 : ℚ) ^ k * p) := by
      have hpq : (0 : ℚ) < p := by exact_mod_cast (hprimeS p hp).pos
      apply div_le_div_of_nonneg_left (by norm_num [C]) (by positivity)
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hkv) (by exact_mod_cast hpu) hpq.le (by positivity)
    have compare_even_loss {p u v : ℕ} (hp : p ∈ S) (hpu : p ≤ u) (hv : 3 ≤ 2 ^ v) :
        C / ((2 : ℚ) ^ v * u) ≤ C * (1 / (3 * (p : ℚ))) := by
      rw [mul_one_div]
      have hpq : (0 : ℚ) < p := by exact_mod_cast (hprimeS p hp).pos
      apply div_le_div_of_nonneg_left (by norm_num [C]) (by positivity)
      exact mul_le_mul (by exact_mod_cast hv) (by exact_mod_cast hpu) hpq.le (by positivity)
    let μ' (m : ℕ) (h : ℚ) := ((m : ℚ) / (m - 1 : ℚ)) * h
    let b' (m : ℕ) (h δ : ℚ) := (4 / 3 : ℚ) * (6302 / 6300) * μ' m h / (1 - μ' m h) + h / m - δ
    have close {m : ℕ} {h δ : ℚ} (hm : 2 ≤ m) (hf : ∀ z ∈ S, m ≤ z)
        (hSum : ∑ z ∈ S, 1 / (z : ℚ) ≤ h) (hroot : X + δ ≤ C * E)
        (hμ : μ' m h < 1) (hb : b' m h δ < 1) (hnum : A * W * (1 / (1 - b' m h δ)) < 2) : False := by
      have hroot' : X + δ ≤ (4 / 3 : ℚ) * (6302 / 6300) * ((∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹) - 1) := by
        refine hroot.trans_eq ?_
        dsimp only [C, E]
        ring
      have hrem := remaining_weighted_abundancy_le n.factorization β hm hf hSum he hSL hSL1 hroot' hμ hb
      exact hnum.not_ge (hwhole.trans (mul_le_mul_of_nonneg_left hrem (mul_nonneg hA0 hW0)))
    -- The two giant Fermat factors are already in S. Work with the least remaining prime.
    let T : Finset ℕ := {59649589127497217, 5704689200685129054721}
    have hq1S : 59649589127497217 ∈ S := (hS _).mpr
      ⟨prime_59649589127497217, by norm_num, (pow_dvd_pow _ (by decide : 2 ≤ 16)).trans hq1⟩
    have hq2S : 5704689200685129054721 ∈ S := (hS _).mpr
      ⟨prime_5704689200685129054721, by norm_num, (pow_dvd_pow _ (by decide : 2 ≤ 8)).trans hq2⟩
    have hTS : T ⊆ S := Finset.insert_subset_iff.mpr ⟨hq1S, Finset.singleton_subset_iff.mpr hq2S⟩
    have hTc : T.card = 2 := Finset.card_pair (by norm_num)
    have hTlarge (z : ℕ) (hz : z ∈ T) : 1000000000000 ≤ z := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> norm_num
    have hEc : (S \ T).card = S.card - 2 := by rw [Finset.card_sdiff_of_subset hTS, hTc]
    have hEn : (S \ T).Nonempty := by
      apply Finset.card_pos.mp
      rw [hEc]
      exact Nat.sub_pos_of_lt hs3
    let p := (S \ T).min' hEn
    have hpE : p ∈ S \ T := Finset.min'_mem _ _
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hpE).1
    have hmin (z : ℕ) (hz : z ∈ S \ T) : p ≤ z := Finset.min'_le _ _ hz
    have hpf (m : ℕ) (hmp : m ≤ p) (hmT : m ≤ 1000000000000) : ∀ z ∈ S, m ≤ z := by
      intro z hz
      by_cases hz' : z ∈ T
      · exact hmT.trans (hTlarge z hz')
      · exact hmp.trans (hmin z (Finset.mem_sdiff.mpr ⟨hz, hz'⟩))
    have hSum (m : ℕ) (hm : 0 < m) (hmp : m ≤ p) :
        ∑ z ∈ S, 1 / (z : ℚ) ≤ ((S.card - 2 : ℕ) : ℚ) / m + 2 / 1000000000000 := by
      have hh := reciprocal_sum_of_complement hTS hm (by decide : 0 < 1000000000000) hTlarge
        (fun z hz => hmp.trans (hmin z hz))
      have h2 : ((2 : ℕ) : ℚ) = 2 := by norm_num
      have hN : ((1000000000000 : ℕ) : ℚ) = 1000000000000 := by norm_num
      simpa only [hTc, hEc, h2, hN] using hh
    have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have hpLo := h3151 p hpS
      have hpNot : ¬3 ∣ p := fun hd => (by decide : ¬3151 ≤ 3)
        (((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hprimeS p hpS)).mp hd).symm ▸ hpLo)
      rw [Nat.dvd_iff_mod_eq_zero] at hpNot
      clear hq1 hq2 h3 h5 h7 h19 h31 h223 h607 h3967 hNo
      omega
    obtain ⟨check3, check4⟩ := small_kernel_prime_cases
    rcases hcard with hcard3 | hcard4
    · by_cases hbig : 3709 ≤ p
      · have hsum := hSum 3709 (by decide) hbig
        rw [hcard3] at hsum
        exact close (m := 3709) (by decide) (hpf 3709 hbig (by decide)) hsum hbase
          (by norm_num [μ']) (by norm_num [b', μ']) (by norm_num [A, W, b', μ'])
      · have hpHi : p < 3709 := lt_of_not_ge hbig
        by_cases hp3181 : p = 3181
        · have hp' : 3181 ∈ S := hp3181 ▸ hpS
          let cap : ℚ := (1 + 1 / 6361) * (1 + 1 / 12721) * (407072 / 407070)
          have hsave := root_saving (k := 1) hp' (by decide) (by decide) (by decide) (K := cap)
            (by norm_num [cap]) (fun _ => h6361)
          have hsum := hSum 3181 (by decide) hp3181.ge
          rw [hcard3] at hsum
          exact close (m := 3181) (by decide) (hpf 3181 hp3181.ge (by decide)) hsum hsave
            (by norm_num [μ']) (by norm_num [b', μ', C, cap]) (by norm_num [A, W, b', μ', C, cap])
        · have hsave : X + C / ((2 : ℚ) ^ (3 : ℕ) * 3709) ≤ C * E := by
            rcases hp3 with hmod | hmod
            · have hh := check3 p (h3151 p hpS) hpHi (hprimeS p hpS) hmod
              rcases hh with ⟨k, hk, hnp⟩ | hcases
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                obtain rfl | rfl := hk
                · exact weaken (compare_loss hpS hpHi.le (by decide)) (composite_saving hpS hmod (by decide) (by decide) hnp)
                · exact weaken (compare_loss hpS hpHi.le (by decide)) (composite_saving hpS hmod (by decide) (by decide) hnp)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
                rcases hcases with hh | hh | hh
                · exact False.elim (hp3181 hh)
                · have hp' : 3331 ∈ S := hh ▸ hpS
                  have hr := root_saving (k := 1) hp' (by decide) (by decide) (by decide)
                    (by norm_num : (1 : ℚ) ≤ (1 + 1 / 6661) * (53288 / 53286)) (fun _ => h6661)
                  exact weaken (by norm_num [C]) hr
                · have hp' : 3391 ∈ S := hh ▸ hpS
                  have hr := root_saving (k := 1) hp' (by decide) (by decide) (by decide)
                    (by norm_num : (1 : ℚ) ≤ (1 + 1 / 6781) * (54248 / 54246)) (fun _ => h6781)
                  exact weaken (by norm_num [C]) hr
            · exact weaken (compare_even_loss hpS hpHi.le (by decide)) (even_saving hpS hmod)
          have hsum := kernel_reciprocal_sum_bound (fun z hz => (hadm z hz).2) hcap
          rw [hcard3] at hsum
          exact close (m := 3151) (by decide) h3151 hsum hsave
            (by norm_num [μ']) (by norm_num [b', μ', C]) (by norm_num [A, W, b', μ', C])
    · by_cases hbig : 8000 ≤ p
      · have hsum := hSum 8000 (by decide) hbig
        rw [hcard4] at hsum
        exact close (m := 8000) (by decide) (hpf 8000 hbig (by decide)) hsum hbase
          (by norm_num [μ']) (by norm_num [b', μ']) (by norm_num [A, W, b', μ'])
      · have hpHi : p < 8000 := lt_of_not_ge hbig
        have h3676 : ∀ z ∈ S, 3676 ≤ z := floor_at (s := 4) hcard4.ge (by decide)
        have hsave : X + C / ((2 : ℚ) ^ (5 : ℕ) * 8000) ≤ C * E := by
          rcases hp3 with hmod | hmod
          · have hh := check4 p (h3676 p hpS) hpHi (hprimeS p hpS) hmod
            rcases hh with ⟨k, hk, hnp⟩ | hcases
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              obtain rfl | rfl | rfl := hk
              · exact weaken (compare_loss hpS hpHi.le (by decide)) (composite_saving hpS hmod (by decide) (by decide) hnp)
              · exact weaken (compare_loss hpS hpHi.le (by decide)) (composite_saving hpS hmod (by decide) (by decide) hnp)
              · exact weaken (compare_loss hpS hpHi.le (by decide)) (composite_saving hpS hmod (by decide) (by decide) hnp)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
              rcases hcases with hh | hh
              · have hp' : 3709 ∈ S := hh ▸ hpS
                have hr := root_saving (k := 1) hp' (by decide) (by decide) (by decide)
                  (by norm_num : (1 : ℚ) ≤ (1 + 1 / 7417) * (59336 / 59334)) (fun _ => h7417)
                exact weaken (by norm_num [C]) hr
              · have hp' : 6151 ∈ S := hh ▸ hpS
                have hr := root_saving (k := 1) hp' (by decide) (by decide) (by decide)
                  (by norm_num : (1 : ℚ) ≤ (1 + 1 / 12301) * (98408 / 98406)) (fun _ => h12301)
                exact weaken (by norm_num [C]) hr
          · exact weaken (compare_even_loss hpS hpHi.le (by decide)) (even_saving hpS hmod)
        have hsum := kernel_reciprocal_sum_bound (fun z hz => (hadm z hz).2) hcap
        rw [hcard4] at hsum
        exact close (m := 3676) (by decide) h3676 hsum hsave
          (by norm_num [μ']) (by norm_num [b', μ', C]) (by norm_num [A, W, b', μ', C])
  exact ⟨hs3, h11, h8.1, h8.2, h7'⟩

end FermatSeven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1.H1 := by
  intro n hn S hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hw h3967 hthick _ _ _ ha hq1 hq2
  exact FermatSeven.fermat_seven_kernel hn hS hadm hcap h3 h5 h7 h19 h31 h223 h607
    hw h3967 hthick ha hq1 hq2
