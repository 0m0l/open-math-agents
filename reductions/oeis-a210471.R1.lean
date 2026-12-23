import OMAStatements.S_oeis_a210471

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private abbrev collatzOdd (d : ℕ) : ℕ → ℕ :=
  fun u => if u % 2 = 0 then u / 2 else 3 * u + d

private lemma even_rat_div_odd_iff {d u : ℕ} (hd : d % 2 = 1) :
    Even (((u : ℚ) / (d : ℚ)).num) ↔ u % 2 = 0 := by
  set x : ℚ := (u : ℚ) / (d : ℚ)
  have hd_pos : 0 < d := by omega
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hrat_eq : (x.num : ℚ) / (x.den : ℚ) = (u : ℚ) / (d : ℚ) := Rat.num_div_den x
  have hcross_q : (x.num : ℚ) * (d : ℚ) = (u : ℚ) * (x.den : ℚ) :=
    (div_eq_div_iff hden_ne hd_ne).mp hrat_eq
  have hcross_z : x.num * (d : ℤ) = (u : ℤ) * (x.den : ℤ) := by
    exact_mod_cast hcross_q
  have hx_nonneg : (0 : ℚ) ≤ x := div_nonneg (Nat.cast_nonneg u) (Nat.cast_nonneg d)
  have hnum_nonneg : 0 ≤ x.num := Rat.num_nonneg.mpr hx_nonneg
  have hnum_eq : x.num = (x.num.natAbs : ℤ) := by omega
  have hcross : x.num.natAbs * d = u * x.den := by
    have hz : ((x.num.natAbs * d : ℕ) : ℤ) = ((u * x.den : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, ← hnum_eq]
      exact hcross_z
    exact_mod_cast hz
  have hden_dvd_mul : x.den ∣ x.num.natAbs * d := ⟨u, by linarith [mul_comm u x.den]⟩
  have hden_dvd : x.den ∣ d := x.reduced.symm.dvd_of_dvd_mul_left hden_dvd_mul
  have hden_odd : x.den % 2 = 1 := by
    obtain ⟨q, hq⟩ := hden_dvd
    by_contra hev
    have h0 : x.den % 2 = 0 := by omega
    rw [hq, Nat.mul_mod, h0, zero_mul] at hd
    omega
  have hmod_eq : x.num.natAbs % 2 = u % 2 := by
    have hmod := congr_arg (· % 2) hcross
    rw [Nat.mul_mod, hd, mul_one, Nat.mod_mod,
      Nat.mul_mod u, hden_odd, mul_one, Nat.mod_mod] at hmod
    exact hmod
  rw [hnum_eq, Int.even_coe_nat, Nat.even_iff, hmod_eq]

private lemma T_div_odd {d u : ℕ} (hd : d % 2 = 1) :
    OMA.S_oeis_a210471.T ((u : ℚ) / (d : ℚ)) = (collatzOdd d u : ℚ) / (d : ℚ) := by
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold OMA.S_oeis_a210471.T collatzOdd
  by_cases hu : u % 2 = 0
  · have hev : Even (((u : ℚ) / (d : ℚ)).num) := (even_rat_div_odd_iff hd).mpr hu
    rw [if_pos hev, if_pos hu]
    obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m := ⟨u / 2, by omega⟩
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv]
    push_cast
    field_simp
  · have hnev : ¬ Even (((u : ℚ) / (d : ℚ)).num) :=
      fun hev => hu ((even_rat_div_odd_iff hd).mp hev)
    rw [if_neg hnev, if_neg hu]
    push_cast
    field_simp

private lemma T_iter_div_odd {d : ℕ} (hd : d % 2 = 1) (k u : ℕ) :
    OMA.S_oeis_a210471.T^[k] ((u : ℚ) / (d : ℚ)) =
      ((collatzOdd d)^[k] u : ℚ) / (d : ℚ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T_div_odd hd]

private lemma rat_periodic_iff_collatzOdd (n : ℕ) :
    (∃ i j : ℕ, i < j ∧
      OMA.S_oeis_a210471.T^[i] (1 / (2 * n + 1 : ℚ)) =
        OMA.S_oeis_a210471.T^[j] (1 / (2 * n + 1 : ℚ))) ↔
    (∃ i j : ℕ, i < j ∧
      (collatzOdd (2 * n + 1))^[i] 1 = (collatzOdd (2 * n + 1))^[j] 1) := by
  set d : ℕ := 2 * n + 1
  have hd : d % 2 = 1 := by omega
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 : ℚ) / (2 * (n : ℚ) + 1) = ((1 : ℕ) : ℚ) / (d : ℚ) := by
    unfold d
    push_cast
    rfl
  constructor
  · rintro ⟨i, j, hij, heq⟩
    rw [h1, T_iter_div_odd hd, T_iter_div_odd hd, div_eq_div_iff hd_ne hd_ne,
      mul_eq_mul_right_iff] at heq
    rcases heq with hcast | hd0
    · exact ⟨i, j, hij, Nat.cast_injective hcast⟩
    · exact False.elim (hd_ne hd0)
  · rintro ⟨i, j, hij, heq⟩
    refine ⟨i, j, hij, ?_⟩
    rw [h1, T_iter_div_odd hd, T_iter_div_odd hd, heq]

private lemma periodic_of_bounded {f : ℕ → ℕ} {u₀ B : ℕ}
    (hB : ∀ k : ℕ, f^[k] u₀ ≤ B) :
    ∃ i j : ℕ, i < j ∧ f^[i] u₀ = f^[j] u₀ := by
  let g : Fin (B + 2) → Fin (B + 1) :=
    fun t => ⟨f^[t.1] u₀, Nat.lt_succ_of_le (hB t.1)⟩
  have hcard : Fintype.card (Fin (B + 1)) < Fintype.card (Fin (B + 2)) := by
    simp
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hval : f^[a.1] u₀ = f^[b.1] u₀ := congr_arg Fin.val heq
  rcases lt_trichotomy a.1 b.1 with hlt | heq_idx | hgt
  · exact ⟨a.1, b.1, hlt, hval⟩
  · exact False.elim (hab (Fin.ext heq_idx))
  · exact ⟨b.1, a.1, hgt, hval.symm⟩

private lemma bounded_of_periodic {f : ℕ → ℕ} {u₀ : ℕ}
    (hper : ∃ i j : ℕ, i < j ∧ f^[i] u₀ = f^[j] u₀) :
    ∃ B : ℕ, ∀ k : ℕ, f^[k] u₀ ≤ B := by
  obtain ⟨i, j, hij, heq⟩ := hper
  set p := j - i
  have hp : 1 ≤ p := by omega
  have hij_p : i + p = j := by omega
  have hstep : ∀ r : ℕ, f^[i + r + p] u₀ = f^[i + r] u₀ := by
    intro r
    rw [show i + r + p = r + j by omega, show i + r = r + i by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, heq]
  have hmod : ∀ m : ℕ, f^[i + m] u₀ = f^[i + m % p] u₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hlt : m < p
      · rw [Nat.mod_eq_of_lt hlt]
      · have hmp_lt : m - p < m := by omega
        have hm_eq : m = (m - p) + p := by omega
        calc f^[i + m] u₀ = f^[i + (m - p) + p] u₀ := by
              rw [show i + m = i + (m - p) + p by omega]
          _ = f^[i + (m - p)] u₀ := hstep (m - p)
          _ = f^[i + (m - p) % p] u₀ := ih (m - p) hmp_lt
          _ = f^[i + m % p] u₀ := by
              have hmod_add : ((m - p) + p) % p = (m - p) % p := Nat.add_mod_right (m - p) p
              rw [← hm_eq] at hmod_add
              rw [hmod_add]
  refine ⟨(Finset.range j).sup (fun t => f^[t] u₀), ?_⟩
  intro k
  by_cases hki : k < i
  · have hkj : k < j := by omega
    exact Finset.le_sup (f := fun t => f^[t] u₀) (Finset.mem_range.mpr hkj)
  · have hk_eq : k = i + (k - i) := by omega
    have hrem_lt : (k - i) % p < p := Nat.mod_lt _ (by omega)
    have hidx_lt : i + (k - i) % p < j := by omega
    rw [hk_eq, hmod (k - i)]
    exact Finset.le_sup (f := fun t => f^[t] u₀) (Finset.mem_range.mpr hidx_lt)

private lemma periodic_of_odd_bounded_shift {d s : ℕ}
    (hbdd : ∃ B : ℕ, ∀ k : ℕ,
      (collatzOdd d)^[k] ((collatzOdd d)^[s] 1) % 2 = 1 →
      (collatzOdd d)^[k] ((collatzOdd d)^[s] 1) ≤ B) :
    ∃ i j : ℕ, i < j ∧ (collatzOdd d)^[i] 1 = (collatzOdd d)^[j] 1 := by
  obtain ⟨B, hB⟩ := hbdd
  set u₀ := (collatzOdd d)^[s] 1
  set M := max u₀ (3 * B + d)
  have hM : ∀ k : ℕ, (collatzOdd d)^[k] u₀ ≤ M := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set v := (collatzOdd d)^[k] u₀
      unfold collatzOdd
      by_cases hv : v % 2 = 0
      · rw [if_pos hv]
        exact le_trans (Nat.div_le_self v 2) ih
      · rw [if_neg hv]
        have hv_odd : v % 2 = 1 := by omega
        have hv_le : v ≤ B := hB k hv_odd
        have h3 : 3 * v + d ≤ 3 * B + d := by omega
        exact le_trans h3 (le_max_right _ _)
  obtain ⟨i', j', hij', heq'⟩ := periodic_of_bounded hM
  refine ⟨i' + s, j' + s, by omega, ?_⟩
  rwa [Function.iterate_add_apply, Function.iterate_add_apply]

private lemma collatzOdd_iter_pow_two (d : ℕ) :
    ∀ a : ℕ, (collatzOdd d)^[a] (2 ^ a) = 1 := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    have hstep : collatzOdd d (2 ^ (a + 1)) = 2 ^ a := by
      unfold collatzOdd
      have hev : 2 ^ (a + 1) % 2 = 0 := by
        rw [pow_succ']
        omega
      rw [if_pos hev, pow_succ']
      omega
    rw [hstep, ih]

private lemma family_mod4_one {m a : ℕ} (ha : 3 ≤ a) (h : 4 * m + 4 = 2 ^ a) :
    ∃ i j : ℕ, i < j ∧ (collatzOdd (4 * m + 1))^[i] 1 = (collatzOdd (4 * m + 1))^[j] 1 := by
  refine ⟨0, a + 1, by omega, ?_⟩
  symm
  rw [Function.iterate_succ_apply]
  have h1 : collatzOdd (4 * m + 1) 1 = 2 ^ a := by
    unfold collatzOdd
    simp
    omega
  rw [h1]
  exact collatzOdd_iter_pow_two (4 * m + 1) a

private lemma family_mod4_three {m r : ℕ} (hr : 1 ≤ r)
    (h : 5 * (4 * m + 3) + 9 = 2 ^ (4 * r + 2)) :
    ∃ i j : ℕ, i < j ∧ (collatzOdd (4 * m + 3))^[i] 1 = (collatzOdd (4 * m + 3))^[j] 1 := by
  refine ⟨0, (4 * r + 1) + 3, by omega, ?_⟩
  symm
  rw [Function.iterate_add_apply]
  have h3 : (collatzOdd (4 * m + 3))^[3] 1 = 2 ^ (4 * r + 1) := by
    have hs1 : collatzOdd (4 * m + 3) 1 = 4 * m + 6 := by
      unfold collatzOdd
      simp
      omega
    have hs2 : collatzOdd (4 * m + 3) (4 * m + 6) = 2 * m + 3 := by
      unfold collatzOdd
      have hev : (4 * m + 6) % 2 = 0 := by omega
      rw [if_pos hev]
      omega
    have hs3 : collatzOdd (4 * m + 3) (2 * m + 3) = 10 * m + 12 := by
      unfold collatzOdd
      have hodd : (2 * m + 3) % 2 ≠ 0 := by omega
      rw [if_neg hodd]
      omega
    have hpow : 10 * m + 12 = 2 ^ (4 * r + 1) := by
      have hmul : 2 * (10 * m + 12) = 2 * 2 ^ (4 * r + 1) := by
        calc 2 * (10 * m + 12) = 5 * (4 * m + 3) + 9 := by ring
          _ = 2 ^ (4 * r + 2) := h
          _ = 2 * 2 ^ (4 * r + 1) := by rw [pow_succ']
      omega
    change collatzOdd (4 * m + 3) (collatzOdd (4 * m + 3) (collatzOdd (4 * m + 3) 1)) =
      2 ^ (4 * r + 1)
    rw [hs1, hs2, hs3, hpow]
  rw [h3]
  exact collatzOdd_iter_pow_two (4 * m + 3) (4 * r + 1)

private lemma transient_mod4_one (m : ℕ) :
    (collatzOdd (4 * m + 1))^[3] 1 = m + 1 := by
  have hs1 : collatzOdd (4 * m + 1) 1 = 4 * m + 4 := by
    unfold collatzOdd
    simp
    omega
  have hs2 : collatzOdd (4 * m + 1) (4 * m + 4) = 2 * m + 2 := by
    unfold collatzOdd
    have hev : (4 * m + 4) % 2 = 0 := by omega
    rw [if_pos hev]
    omega
  have hs3 : collatzOdd (4 * m + 1) (2 * m + 2) = m + 1 := by
    unfold collatzOdd
    have hev : (2 * m + 2) % 2 = 0 := by omega
    rw [if_pos hev]
    omega
  change collatzOdd (4 * m + 1) (collatzOdd (4 * m + 1) (collatzOdd (4 * m + 1) 1)) = m + 1
  rw [hs1, hs2, hs3]

private lemma transient_mod4_three (m : ℕ) :
    (collatzOdd (4 * m + 3))^[4] 1 = 5 * m + 6 := by
  have hs1 : collatzOdd (4 * m + 3) 1 = 4 * m + 6 := by
    unfold collatzOdd
    simp
    omega
  have hs2 : collatzOdd (4 * m + 3) (4 * m + 6) = 2 * m + 3 := by
    unfold collatzOdd
    have hev : (4 * m + 6) % 2 = 0 := by omega
    rw [if_pos hev]
    omega
  have hs3 : collatzOdd (4 * m + 3) (2 * m + 3) = 10 * m + 12 := by
    unfold collatzOdd
    have hodd : (2 * m + 3) % 2 ≠ 0 := by omega
    rw [if_neg hodd]
    omega
  have hs4 : collatzOdd (4 * m + 3) (10 * m + 12) = 5 * m + 6 := by
    unfold collatzOdd
    have hev : (10 * m + 12) % 2 = 0 := by omega
    rw [if_pos hev]
    omega
  change collatzOdd (4 * m + 3)
    (collatzOdd (4 * m + 3) (collatzOdd (4 * m + 3) (collatzOdd (4 * m + 3) 1))) = 5 * m + 6
  rw [hs1, hs2, hs3, hs4]

private lemma small_cases_lt_20 {n : ℕ} (hn : n < 20) :
    ∃ i j : ℕ, i < j ∧
      (collatzOdd (2 * n + 1))^[i] 1 = (collatzOdd (2 * n + 1))^[j] 1 := by
  interval_cases n
  · exact ⟨0, 3, by decide, by decide⟩
  · exact ⟨1, 4, by decide, by decide⟩
  · exact ⟨0, 4, by decide, by decide⟩
  · exact ⟨1, 7, by decide, by decide⟩
  · exact ⟨4, 7, by decide, by decide⟩
  · exact ⟨0, 8, by decide, by decide⟩
  · exact ⟨0, 5, by decide, by decide⟩
  · exact ⟨10, 18, by decide, by decide⟩
  · exact ⟨0, 9, by decide, by decide⟩
  · exact ⟨16, 32, by decide, by decide⟩
  · exact ⟨5, 11, by decide, by decide⟩
  · refine ⟨8, 77, by decide, ?_⟩
    have h26 : (collatzOdd 23)^[26] 1 = 1412 := by decide
    have h52 : (collatzOdd 23)^[26] 1412 = 239 := by decide
    have h77 : (collatzOdd 23)^[25] 239 = 110 := by decide
    have hrhs : (collatzOdd 23)^[77] 1 = 110 := by
      rw [show (77 : ℕ) = 25 + (26 + 26) from rfl,
        Function.iterate_add_apply, Function.iterate_add_apply, h26, h52, h77]
    have hlhs : (collatzOdd 23)^[8] 1 = 110 := by decide
    exact hlhs.trans hrhs.symm
  · exact ⟨1, 25, by decide, by decide⟩
  · exact ⟨7, 10, by decide, by decide⟩
  · exact ⟨0, 6, by decide, by decide⟩
  · refine ⟨1, 36, by decide, ?_⟩
    have h18 : (collatzOdd 31)^[18] 1 = 268 := by decide
    have h36 : (collatzOdd 31)^[18] 268 = 34 := by decide
    have hrhs : (collatzOdd 31)^[36] 1 = 34 := by
      rw [show (36 : ℕ) = 18 + 18 from rfl, Function.iterate_add_apply, h18, h36]
    have hlhs : (collatzOdd 31)^[1] 1 = 34 := by decide
    exact hlhs.trans hrhs.symm
  · exact ⟨7, 29, by decide, by decide⟩
  · exact ⟨6, 18, by decide, by decide⟩
  · exact ⟨8, 17, by decide, by decide⟩
  · exact ⟨7, 12, by decide, by decide⟩

private lemma main_from_hyps
    (h1 : ∀ m : ℕ, 10 ≤ m → (∀ a : ℕ, 3 ≤ a → 4 * m + 4 ≠ 2 ^ a) →
      ∃ B : ℕ, ∀ k : ℕ,
        (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) % 2 = 1 →
        (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) ≤ B)
    (h2 : ∀ m : ℕ, 10 ≤ m → (∀ r : ℕ, 1 ≤ r → 5 * (4 * m + 3) + 9 ≠ 2 ^ (4 * r + 2)) →
      ∃ B : ℕ, ∀ k : ℕ,
        (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) % 2 = 1 →
        (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) ≤ B) :
    type_of% @OMA.S_oeis_a210471.main := by
  intro n
  rw [rat_periodic_iff_collatzOdd n]
  by_cases hn20 : n < 20
  · exact small_cases_lt_20 hn20
  · rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hev | hodd
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm10 : 10 ≤ m := by omega
      have hd_eq : 2 * (2 * m) + 1 = 4 * m + 1 := by ring
      rw [hd_eq]
      by_cases hfam1 : ∃ a : ℕ, 3 ≤ a ∧ 4 * m + 4 = 2 ^ a
      · obtain ⟨a, ha, heq⟩ := hfam1
        exact family_mod4_one ha heq
      · apply periodic_of_odd_bounded_shift (s := 3)
        rw [transient_mod4_one m]
        exact h1 m hm10 (fun a ha heq => hfam1 ⟨a, ha, heq⟩)
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have hm10 : 10 ≤ m := by omega
      have hd_eq : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by ring
      rw [hd_eq]
      by_cases hfam2 : ∃ r : ℕ, 1 ≤ r ∧ 5 * (4 * m + 3) + 9 = 2 ^ (4 * r + 2)
      · obtain ⟨r, hr, heq⟩ := hfam2
        exact family_mod4_three hr heq
      · apply periodic_of_odd_bounded_shift (s := 4)
        rw [transient_mod4_three m]
        exact h2 m hm10 (fun r hr heq => hfam2 ⟨r, hr, heq⟩)

namespace OMA.R_oeis_a210471_R1

/-- Odd-iterate boundedness of the integer Collatz map u ↦ (u/2 | 3u + 4m + 1) from m + 1 for m ≥ 10 outside the closed-form family 4m + 4 = 2^a. -/
def H1 : Prop :=
  ∀ m : ℕ, 10 ≤ m → (∀ a : ℕ, 3 ≤ a → 4 * m + 4 ≠ 2 ^ a) →
    ∃ B : ℕ, ∀ k : ℕ,
      (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) % 2 = 1 →
      (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) ≤ B

/-- Odd-iterate boundedness of the integer Collatz map u ↦ (u/2 | 3u + 4m + 3) from 5m + 6 for m ≥ 10 outside the closed-form family 5(4m + 3) + 9 = 2^(4r + 2). -/
def H2 : Prop :=
  ∀ m : ℕ, 10 ≤ m → (∀ r : ℕ, 1 ≤ r → 5 * (4 * m + 3) + 9 ≠ 2 ^ (4 * r + 2)) →
    ∃ B : ℕ, ∀ k : ℕ,
      (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) % 2 = 1 →
      (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210471.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a210471.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro m _ _
    have hper := (rat_periodic_iff_collatzOdd (2 * m)).mp (hmain (2 * m))
    rw [show 2 * (2 * m) + 1 = 4 * m + 1 by ring] at hper
    obtain ⟨B, hB⟩ := bounded_of_periodic hper
    refine ⟨B, ?_⟩
    intro k _
    change (collatzOdd (4 * m + 1))^[k] (m + 1) ≤ B
    rw [← transient_mod4_one m, ← Function.iterate_add_apply]
    exact hB (k + 3)
  · intro m _ _
    have hper := (rat_periodic_iff_collatzOdd (2 * m + 1)).mp (hmain (2 * m + 1))
    rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 by ring] at hper
    obtain ⟨B, hB⟩ := bounded_of_periodic hper
    refine ⟨B, ?_⟩
    intro k _
    change (collatzOdd (4 * m + 3))^[k] (5 * m + 6) ≤ B
    rw [← transient_mod4_three m, ← Function.iterate_add_apply]
    exact hB (k + 4)

end OMA.R_oeis_a210471_R1
