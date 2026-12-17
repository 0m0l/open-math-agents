import OMAStatements.S_oeis_a097144
open OMA.S_oeis_a097144
open Filter Topology
namespace OMA.R_oeis_a097144_R1

/-- Cancellation over primes examined at nonsquare indices of the greedy Jacobi walk. -/
def H1 : Prop := by
  classical
  let C := Nat.count (fun p => p.Prime ∧ p ∈ Set.range chosenPrime)
  exact Tendsto (fun x : ℕ => ((∑ p ∈ Finset.range x,
    if p.Prime ∧ (C p + 1).sqrt ^ 2 ≠ C p + 1 then jacobiSym (C p + 1 : ℕ) p else 0 : ℤ) : ℝ) /
    Nat.primeCounting' x) atTop (𝓝 0)

/-- The usual prime number theorem in its nth-prime form (zero-based indexing). -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) / ((n : ℝ) * Real.log n))
    atTop (𝓝 1)

theorem admissible (n b : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ b < p ∧ jacobiSym (n : ℤ) p = 1 := by
  obtain ⟨p, hp, hgt, hmod⟩ :=
    Nat.exists_prime_gt_modEq_one (k := 4 * n) (max 2 b) (by omega)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  change p % (4*n) = 1 % (4*n) at hmod
  rw [Nat.mod_eq_of_lt (by omega : 1 < 4*n)] at hmod
  exact ⟨p, hp, by omega, by rw [jacobiSym.mod_right' n hodd, hmod]; simp⟩

theorem step_spec (n : ℕ) :
    (chosenPrime (n+2)).Prime ∧ chosenPrime (n+1) < chosenPrime (n+2) ∧
    jacobiSym (n+2 : ℕ) (chosenPrime (n+2)) = 1 := by
  exact Nat.sInf_mem (admissible (n+2) (chosenPrime (n+1)) (by omega))

theorem chosen_strict : StrictMono chosenPrime := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => decide +revert
  | succ k => exact (step_spec k).2.1

theorem chosen_prime (n : ℕ) : (chosenPrime (n+1)).Prime := by
  cases n with
  | zero => exact Nat.prime_two
  | succ k => exact (step_spec k).1

theorem chosen_enumeration :
    (fun n => chosenPrime (n+1)) =
      Nat.nth (fun p => p.Prime ∧ p ∈ Set.range chosenPrime) := by
  let f := fun n => chosenPrime (n+1)
  have hf : StrictMono f := chosen_strict.comp (strictMono_id.add_const 1)
  have hr : Set.range f = Set.ofPred (fun p => p.Prime ∧ p ∈ Set.range chosenPrime) := by
    ext p
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨chosen_prime n, n+1, rfl⟩
    · rintro ⟨hp,n,rfl⟩
      cases n with
      | zero => exact (Nat.not_prime_zero hp).elim
      | succ k => exact ⟨k,rfl⟩
  have hi : (Set.ofPred (fun p => p.Prime ∧ p ∈ Set.range chosenPrime)).Infinite := hr ▸ Set.infinite_range_of_injective hf.injective
  funext k
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f (by
    intro x hx
    obtain ⟨n,rfl⟩ := hr.symm.subset hx
    exact ⟨n, fun h => False.elim (hi h), rfl⟩)
    (fun n _ => hr.subset ⟨n,rfl⟩) (hf.strictMonoOn _)
  exact fun h => False.elim (hi h)

theorem count_partition (x : ℕ) : (by
    classical
    exact Nat.count (fun p => p.Prime ∧ p ∈ Set.range chosenPrime) x +
    Nat.count (fun p => p.Prime ∧ p ∉ Set.range chosenPrime) x = Nat.primeCounting' x) := by
  classical
  change _ + _ = Nat.count Nat.Prime x
  induction x with
  | zero => simp
  | succ x ih =>
    simp only [Nat.count_succ]
    by_cases hp : Nat.Prime x <;> by_cases hc : x ∈ Set.range chosenPrime <;> simp [hp,hc] at * <;> omega

theorem chosen_infinite :
    (Set.ofPred (fun p => p.Prime ∧ p ∈ Set.range chosenPrime)).Infinite := by
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (chosen_strict.comp (strictMono_id.add_const 1)).injective)
  rintro p ⟨n,rfl⟩
  exact ⟨chosen_prime n, n+1, rfl⟩

theorem prime_test (p : ℕ) (hp : p.Prime) :
    (by
      classical
      exact jacobiSym ((Nat.count (fun q => q.Prime ∧ q ∈ Set.range chosenPrime) p + 1 : ℕ) : ℤ) p =
        if p ∈ Set.range chosenPrime then 1 else -1) := by
  classical
  let C := fun q : ℕ => q.Prime ∧ q ∈ Set.range chosenPrime
  let j := Nat.count C p
  have hen (k) : Nat.nth C k = chosenPrime (k+1) :=
    (congrFun chosen_enumeration k).symm
  have hp0 : j+1 < p := by
    have hu := Nat.add_two_le_nth_prime (Nat.count Nat.Prime p)
    rw [Nat.nth_count hp] at hu
    have hv := count_partition p
    have hle : j ≤ Nat.primeCounting' p := by
      change Nat.count C p ≤ _
      exact le_of_add_le_left (le_of_eq hv)
    change j+1 < p
    change j ≤ Nat.count Nat.Prime p at hle
    omega
  have hcop := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < j+1) hp0)).symm
  have hsign : jacobiSym (j+1 : ℕ) p = 1 ∨ jacobiSym (j+1 : ℕ) p = -1 :=
    jacobiSym.eq_one_or_neg_one (by exact_mod_cast hcop)
  change jacobiSym (j+1 : ℕ) p = if p ∈ Set.range chosenPrime then 1 else -1
  by_cases he : p = 2
  · subst p
    have hj : j = 0 := by
      have hp0' := hp0
      omega
    rw [hj, if_pos (show 2 ∈ Set.range chosenPrime from ⟨1,rfl⟩)]
    exact jacobiSym.one_left 2
  have hj : 0 < j :=
    (Nat.lt_nth_iff_count_lt chosen_infinite).mpr (by rw [hen 0]; change 2 < p; have := hp.two_le; omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hprev : chosenPrime (k+1) < p := by
    rw [← hen]
    apply (Nat.lt_nth_iff_count_lt chosen_infinite).mp
    change k < j
    omega
  have hnext : p ≤ chosenPrime (k+2) := by
    have ht := Nat.le_nth_count chosen_infinite p
    change p ≤ Nat.nth C j at ht
    simpa [hen,hk] using ht
  by_cases hm : p ∈ Set.range chosenPrime
  · rw [if_pos hm]
    have ht := Nat.nth_count (p := C) (show C p from ⟨hp,hm⟩)
    change Nat.nth C j = p at ht
    rw [hen,hk] at ht
    simpa only [hk,← ht] using (step_spec k).2.2
  · rw [if_neg hm]
    apply hsign.resolve_left
    intro hs
    have hle : chosenPrime (k+2) ≤ p := Nat.sInf_le
      (s := {q : ℕ | q.Prime ∧ chosenPrime (k+1) < q ∧ jacobiSym (k+2 : ℕ) q = 1})
      (show _ from ⟨hp,hprev,by simpa only [hk] using hs⟩)
    exact hm ⟨k+2,le_antisymm hle hnext⟩

theorem discrepancy (x : ℕ) : (by
    classical
    let C := fun q : ℕ => q.Prime ∧ q ∈ Set.range chosenPrime
    exact (∑ p ∈ Finset.range x, if p.Prime then jacobiSym (Nat.count C p + 1 : ℕ) p else 0) =
      2 * (Nat.count C x : ℤ) - Nat.primeCounting' x) := by
  classical
  let C := fun q : ℕ => q.Prime ∧ q ∈ Set.range chosenPrime
  change (∑ p ∈ Finset.range x, if p.Prime then jacobiSym (Nat.count C p + 1 : ℕ) p else 0) =
    2 * (Nat.count C x : ℤ) - Nat.count Nat.Prime x
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_range_succ, ih, Nat.count_succ, Nat.count_succ]
    by_cases hp : Nat.Prime x
    · rw [if_pos hp, prime_test x hp]
      by_cases hc : x ∈ Set.range chosenPrime
      · have hcx : C x := ⟨hp,hc⟩
        simp only [if_pos hp, if_pos hc, if_pos hcx, Nat.cast_add, Nat.cast_one]
        ring
      · have hcx : ¬ C x := fun h => hc h.2
        simp only [if_pos hp, if_neg hc, if_neg hcx, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
        ring
    · have hcx : ¬ C x := fun h => hp h.1
      simp only [if_neg hp,if_neg hcx,add_zero]

private theorem next_sqrt (n : ℕ) :
    (n+1).sqrt = n.sqrt + (if (n+1).sqrt ^ 2 = n+1 then 1 else 0) := by
  have h₁ := Nat.sqrt_le_sqrt (Nat.le_succ n)
  have h₂ : (n+1).sqrt ≤ n.sqrt + 1 := Nat.sqrt_succ_le_succ_sqrt n
  by_cases hs : (n+1).sqrt ^ 2 = n+1
  · rw [if_pos hs]
    have hlt : n.sqrt < (n+1).sqrt := Nat.sqrt_lt'.mpr (by omega)
    omega
  · rw [if_neg hs, Nat.add_zero]
    have hle := Nat.sqrt_le' (n+1)
    exact le_antisymm (Nat.le_sqrt'.mpr (by omega)) h₁


/-- A prime examined at a square index is accepted immediately. -/
theorem accepted_at_square {p : ℕ} (hp : p.Prime) : (by
    classical
    let j := Nat.count (fun q => q.Prime ∧ q ∈ Set.range chosenPrime) p + 1
    exact j.sqrt ^ 2 = j → p ∈ Set.range chosenPrime) := by
  classical
  let j := Nat.count (fun q => q.Prime ∧ q ∈ Set.range chosenPrime) p + 1
  change j.sqrt ^ 2 = j → _
  intro hs
  by_contra hm
  have hsign := prime_test p hp
  change jacobiSym (j : ℤ) p = _ at hsign
  rw [if_neg hm] at hsign
  have heq : (j.sqrt : ℤ) ^ 2 = (j : ℤ) := by exact_mod_cast hs
  rw [← heq, jacobiSym.pow_left] at hsign
  nlinarith [sq_nonneg (jacobiSym (j.sqrt : ℤ) p)]

/-- Square steps up to a prime cutoff contribute once for every positive square up to C(x). -/
theorem square_sum (x : ℕ) : (by
    classical
    let C := Nat.count (fun q => q.Prime ∧ q ∈ Set.range chosenPrime)
    exact (∑ p ∈ Finset.range x,
      if p.Prime ∧ (C p + 1).sqrt ^ 2 = C p + 1 then (1 : ℤ) else 0) = ((C x).sqrt : ℤ)) := by
  classical
  let C := Nat.count (fun q => q.Prime ∧ q ∈ Set.range chosenPrime)
  change (∑ p ∈ Finset.range x, if p.Prime ∧ (C p + 1).sqrt ^ 2 = C p + 1
    then (1 : ℤ) else 0) = ((C x).sqrt : ℤ)
  induction x with
  | zero => simp [C]
  | succ x ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hp : x.Prime
    · by_cases hm : x ∈ Set.range chosenPrime
      · have hc : C (x+1) = C x + 1 := by
          simp only [C, Nat.count_succ, hp, hm, and_self, if_true]
        change _ + (if x.Prime ∧ (C x + 1).sqrt ^ 2 = C x + 1 then 1 else 0) =
          ((C (x+1)).sqrt : ℤ)
        rw [hc]
        conv_rhs => rw [next_sqrt]
        by_cases hs : (C x + 1).sqrt ^ 2 = C x + 1 <;> simp [hp, hs]
      · have hc : C (x+1) = C x := by
          simp only [C, Nat.count_succ, hp, hm, and_false, if_false, add_zero]
        have hs : (C x + 1).sqrt ^ 2 ≠ C x + 1 := mt (accepted_at_square hp) hm
        change _ + (if x.Prime ∧ (C x + 1).sqrt ^ 2 = C x + 1 then 1 else 0) =
          ((C (x+1)).sqrt : ℤ)
        simp [hc, hs]
    · have hc : C (x+1) = C x := by simp [C, Nat.count_succ, hp]
      change _ + (if x.Prime ∧ (C x + 1).sqrt ^ 2 = C x + 1 then 1 else 0) =
        ((C (x+1)).sqrt : ℤ)
      simp [hc, hp]

/-- Removing square stages subtracts precisely the integer square root of the chosen count. -/
theorem split_square_steps (x : ℕ) : (by
    classical
    let C := Nat.count (fun q => q.Prime ∧ q ∈ Set.range chosenPrime)
    exact (∑ p ∈ Finset.range x, if p.Prime then jacobiSym (C p + 1 : ℕ) p else 0) =
      (∑ p ∈ Finset.range x,
        if p.Prime ∧ (C p + 1).sqrt ^ 2 ≠ C p + 1 then jacobiSym (C p + 1 : ℕ) p else 0) +
      ((C x).sqrt : ℤ)) := by
  classical
  let C := Nat.count (fun q => q.Prime ∧ q ∈ Set.range chosenPrime)
  dsimp only
  rw [← square_sum x, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  change (if p.Prime then jacobiSym (C p + 1 : ℕ) p else 0) =
    (if p.Prime ∧ (C p + 1).sqrt ^ 2 ≠ C p + 1 then jacobiSym (C p + 1 : ℕ) p else 0) +
    (if p.Prime ∧ (C p + 1).sqrt ^ 2 = C p + 1 then 1 else 0)
  by_cases hp : p.Prime
  · by_cases hs : (C p + 1).sqrt ^ 2 = C p + 1
    · have hsigned := prime_test p hp
      change jacobiSym (C p + 1 : ℕ) p = _ at hsigned
      rw [if_pos (accepted_at_square hp hs)] at hsigned
      simp only [hp, hs, ne_self_iff_false, and_false, if_false, and_self, if_true,
        zero_add, hsigned]
    · simp [hp, hs]
  · simp [hp]

/-- The normalized contribution of squares tends to zero for this walk unconditionally. -/
theorem square_mean : (by
    classical
    let C := Nat.count (fun q => q.Prime ∧ q ∈ Set.range chosenPrime)
    exact Tendsto (fun x : ℕ => ((C x).sqrt : ℝ) / Nat.primeCounting' x) atTop (𝓝 0)) := by
  classical
  have hp : Tendsto (fun x : ℕ => (Nat.primeCounting' x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting'
  have hu := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hp)
  apply squeeze_zero (fun x => by positivity) (fun x => ?_) hu
  change _ ≤ (Real.sqrt (Nat.primeCounting' x))⁻¹
  rw [← Real.sqrt_div_self]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.nat_sqrt_le_real_sqrt.trans
  apply Real.sqrt_le_sqrt
  exact_mod_cast Nat.le.intro (count_partition x)

theorem total_mean_of_nonsquare (h : H1) : (by
    classical
    let C := Nat.count (fun q => q.Prime ∧ q ∈ Set.range chosenPrime)
    exact Tendsto (fun x : ℕ => ((∑ p ∈ Finset.range x,
      if p.Prime then jacobiSym (C p + 1 : ℕ) p else 0 : ℤ) : ℝ) /
      Nat.primeCounting' x) atTop (𝓝 0)) := by
  classical
  have h' := (show Tendsto _ _ _ from h).add square_mean
  simp only [add_zero] at h'
  apply h'.congr
  intro x
  rw [split_square_steps x]
  simp only [Int.cast_add, Int.cast_natCast, add_div]

theorem nth_regular {a b : ℕ → ℕ}
    (pnt : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) / ((n : ℝ) * Real.log n))
      atTop (𝓝 1))
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hr : Tendsto (fun n => (a n : ℝ) / b n) atTop (𝓝 1)) :
    Tendsto (fun n => (Nat.nth Nat.Prime (a n) : ℝ) / Nat.nth Nat.Prime (b n)) atTop (𝓝 1) := by
  have ha' : Tendsto (fun n => (a n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hb' : Tendsto (fun n => (b n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hb
  have hlog : Tendsto (fun n => Real.log ((a n : ℝ) / b n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log (x := 1) (by norm_num)).tendsto.comp hr
  have hsmall := hlog.div_atTop (Real.tendsto_log_atTop.comp hb')
  have hposA := ha'.eventually_gt_atTop 1
  have hposB := hb'.eventually_gt_atTop 1
  have hlogs : Tendsto (fun n => Real.log (a n) / Real.log (b n)) atTop (𝓝 1) := by
    have hlim := hsmall.add (tendsto_const_nhds (x := (1 : ℝ)))
    apply (show Tendsto _ _ (𝓝 (1 : ℝ)) from by simpa using hlim).congr'
    filter_upwards [hposA, hposB] with n han hbn
    rw [Real.log_div (by linarith : (a n : ℝ) ≠ 0) (by linarith : (b n : ℝ) ≠ 0)]
    field_simp [ne_of_gt (Real.log_pos hbn)]
    ring
  have hlim := (((pnt.comp ha).mul hr).mul hlogs).div (pnt.comp hb) (by norm_num)
  apply (show Tendsto _ _ (𝓝 (1 : ℝ)) from by simpa using hlim).congr'
  filter_upwards [hposA,hposB] with n han hbn
  simp only [Pi.div_apply, Function.comp_apply]
  have hpa : (a n : ℝ) ≠ 0 := by linarith
  have hpb : (b n : ℝ) ≠ 0 := by linarith
  field_simp [hpa,hpb,(Real.log_pos han).ne',(Real.log_pos hbn).ne',
    (show (Nat.nth Nat.Prime (b n) : ℝ) ≠ 0 by exact_mod_cast (Nat.prime_nth_prime _).ne_zero)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a097144.main := by
  classical
  intro density pnt
  let C := fun p : ℕ => p.Prime ∧ p ∈ Set.range chosenPrime
  let M := fun p : ℕ => p.Prime ∧ p ∉ Set.range chosenPrime
  let P := Nat.primeCounting'
  have hP : Tendsto P atTop atTop := Nat.tendsto_primeCounting'
  have hPpos := hP.eventually_gt_atTop 0
  have hs : Tendsto (fun x : ℕ =>
      ((∑ p ∈ Finset.range x, if p.Prime then jacobiSym (Nat.count C p + 1 : ℕ) p else 0 : ℤ) : ℝ) /
        P x) atTop (𝓝 0) := total_mean_of_nonsquare density
  have hC : Tendsto (fun x => (Nat.count C x : ℝ) / P x) atTop (𝓝 (1/2 : ℝ)) := by
    have hl := (hs.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
    apply (show Tendsto _ _ (𝓝 (1/2 : ℝ)) from by simpa only [zero_add] using hl).congr'
    filter_upwards [hPpos] with x hx
    rw [discrepancy x]
    push_cast
    change ((2 * (Nat.count C x : ℝ) - P x) / P x + 1) / 2 = _
    field_simp [show (P x : ℝ) ≠ 0 by exact_mod_cast hx.ne']
    ring
  have hM : Tendsto (fun x => (Nat.count M x : ℝ) / P x) atTop (𝓝 (1/2 : ℝ)) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hC
    apply (show Tendsto _ _ (𝓝 (1/2 : ℝ)) from by convert hlim using 1; norm_num).congr'
    filter_upwards [hPpos] with x hx
    have h : (Nat.count C x : ℝ) + Nat.count M x = (P x : ℝ) := by
      exact_mod_cast count_partition x
    change 1 - _ / _ = _ / _
    field_simp [show (P x : ℝ) ≠ 0 by exact_mod_cast hx.ne']
    linarith
  have hMtop : Tendsto (Nat.count M) atTop atTop := by
    have hlim := hM.pos_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hP)
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply hlim.congr'
    filter_upwards [hPpos] with x hx
    exact div_mul_cancel₀ _ (by exact_mod_cast hx.ne')
  have hMi : (Set.ofPred M).Infinite := by
    intro hf
    obtain ⟨x,hx⟩ := (hMtop.eventually_gt_atTop hf.toFinset.card).exists
    exact hx.not_ge (Nat.count_le_card hf x)
  let A := Nat.nth M
  let B := fun n => chosenPrime (n+1)
  have hA : Tendsto A atTop atTop := (Nat.nth_strictMono hMi).tendsto_atTop
  have hB : Tendsto B atTop atTop := (chosen_strict.comp (strictMono_id.add_const 1)).tendsto_atTop
  have hca (n : ℕ) : Nat.count M (A n) = n := Nat.count_nth_of_infinite hMi n
  have hcb (n : ℕ) : Nat.count C (B n) = n := by
    change Nat.count C ((fun k => chosenPrime (k+1)) n) = n
    rw [chosen_enumeration]
    exact Nat.count_nth_of_infinite chosen_infinite n
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / P (A n)) atTop (𝓝 (1/2 : ℝ)) := by
    simpa only [Function.comp_def,hca] using hM.comp hA
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) / P (B n)) atTop (𝓝 (1/2 : ℝ)) := by
    simpa only [Function.comp_def,hcb] using hC.comp hB
  have hr : Tendsto (fun n => (P (A n) : ℝ) / P (B n)) atTop (𝓝 1) := by
    have hlim := h2.div h1 (by norm_num)
    apply (show Tendsto _ _ (𝓝 (1 : ℝ)) from by simpa using hlim).congr'
    filter_upwards [eventually_gt_atTop 0, (hP.comp hA).eventually_gt_atTop 0,
      (hP.comp hB).eventually_gt_atTop 0] with n hn ha hb
    change ((n : ℝ) / P (B n)) / ((n : ℝ) / P (A n)) = _
    field_simp
  have hlim := nth_regular pnt (hP.comp hA) (hP.comp hB) hr
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply hlim.congr
  intro n
  have hap : (A n).Prime := (Nat.nth_mem_of_infinite hMi n).1
  have hbp : (B n).Prime := chosen_prime n
  change (Nat.nth Nat.Prime (Nat.count Nat.Prime (A n)) : ℝ) /
    Nat.nth Nat.Prime (Nat.count Nat.Prime (B n)) = _
  rw [Nat.nth_count hap, Nat.nth_count hbp]
  rfl

end OMA.R_oeis_a097144_R1
