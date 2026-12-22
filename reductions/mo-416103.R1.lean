import OMAStatements.S_mo_416103

-- Reduction mo-416103.R1 of Residues of consecutive primes modulo a fixed integer
-- Credit: @malexbrunken
--
-- We unconditionally prove the cases q = 1 and q = 2, establish the exact
-- row-sum partition identity for consecutive prime residue transitions modulo q >= 3
-- (with at most q exceptions where p_n divides q), and eliminate all diagonal
-- transitions a = b (mod q) by reducing the problem to:
--   H1: Dirichlet prime-index equidistribution for q >= 3, and
--   H2: off-diagonal consecutive-prime residue equidistribution (a % q != b % q).

namespace OMA.R_mo_416103_R1

open Filter Topology
open scoped Asymptotics

private lemma coprime_of_mod_eq {x y q : ℕ} (h : x % q = y % q) (hy : y.Coprime q) :
    x.Coprime q := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hy

private lemma nth_prime_gt_index (n : ℕ) : n < Nat.nth Nat.Prime n := by
  induction n with
  | zero =>
    have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    omega
  | succ k ih =>
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
    omega

private lemma nth_prime_odd_of_pos {n : ℕ} (hn : 0 < n) :
    Nat.nth Nat.Prime n % 2 = 1 := by
  have hp : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
  have hgt : 2 < Nat.nth Nat.Prime n := by
    have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime n :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime hn
    omega
  have hodd := hp.odd_of_ne_two (by omega)
  exact Nat.odd_iff.mp hodd

private lemma tendsto_div_of_isEquivalent {f : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : f ~[atTop] (fun N : ℕ => (N : ℝ) / c)) :
    Tendsto (fun N : ℕ => f N / (N : ℝ)) atTop (𝓝 (1 / c)) := by
  have hne : ∀ᶠ N : ℕ in atTop, (N : ℝ) / c ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero hN' hc
  have h1 : Tendsto (fun N : ℕ => f N / ((N : ℝ) / c)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp h
  have h2 := h1.div_const c
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  field_simp [hc]

private lemma isEquivalent_of_tendsto_div {f : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun N : ℕ => f N / (N : ℝ)) atTop (𝓝 (1 / c))) :
    f ~[atTop] (fun N : ℕ => (N : ℝ) / c) := by
  have hne : ∀ᶠ N : ℕ in atTop, (N : ℝ) / c ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero hN' hc
  refine (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr ?_
  have h2 : Tendsto (fun N : ℕ => (f N / (N : ℝ)) * c) atTop (𝓝 ((1 / c) * c)) :=
    h.mul_const c
  rw [one_div_mul_cancel hc] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  simp only [Pi.div_apply]
  field_simp [hc]

private lemma tendsto_sub_const_div (k : ℕ) :
    Tendsto (fun N : ℕ => (((N - k : ℕ) : ℝ)) / (N : ℝ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun N : ℕ => (1 : ℝ) - (k : ℝ) / (N : ℝ)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [sub_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub (by omega : k ≤ N)]
  field_simp [hN0]

private lemma case_q_one (a b : ℕ) :
    (fun N : ℕ =>
      (((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD 1] ∧
        Nat.nth Nat.Prime n ≡ b [MOD 1])).card : ℝ))
    ~[atTop] (fun N : ℕ => (N : ℝ) / ((1 : ℕ).totient : ℝ) ^ 2) := by
  have htot : (((1 : ℕ).totient : ℝ) ^ 2) = 1 := by norm_num
  rw [htot]
  refine isEquivalent_of_tendsto_div one_ne_zero ?_
  rw [div_one]
  refine (tendsto_sub_const_div 1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  have hfilt : (Finset.Ico 1 N).filter (fun n =>
      Nat.nth Nat.Prime (n - 1) ≡ a [MOD 1] ∧ Nat.nth Nat.Prime n ≡ b [MOD 1]) =
      Finset.Ico 1 N := by
    ext n
    simp [Nat.modEq_one]
  rw [hfilt, Nat.card_Ico]

private lemma case_q_two {a b : ℕ} (ha : a.Coprime 2) (hb : b.Coprime 2) :
    (fun N : ℕ =>
      (((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD 2] ∧
        Nat.nth Nat.Prime n ≡ b [MOD 2])).card : ℝ))
    ~[atTop] (fun N : ℕ => (N : ℝ) / ((2 : ℕ).totient : ℝ) ^ 2) := by
  have htot : (((2 : ℕ).totient : ℝ) ^ 2) = 1 := by norm_num
  rw [htot]
  have ha1 : a % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp ha)
  have hb1 : b % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp hb)
  refine isEquivalent_of_tendsto_div one_ne_zero ?_
  rw [div_one]
  refine (tendsto_sub_const_div 2).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N _
  have hfilt : (Finset.Ico 1 N).filter (fun n =>
      Nat.nth Nat.Prime (n - 1) ≡ a [MOD 2] ∧ Nat.nth Nat.Prime n ≡ b [MOD 2]) =
      Finset.Ico 2 N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.ModEq, ha1, hb1]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, h1, _⟩
      refine ⟨?_, hnN⟩
      by_contra hlt
      have heq : n = 1 := by omega
      subst heq
      simp only [Nat.sub_self, Nat.nth_prime_zero_eq_two] at h1
      omega
    · rintro ⟨hn2, hnN⟩
      exact ⟨⟨by omega, hnN⟩, nth_prime_odd_of_pos (by omega), nth_prime_odd_of_pos (by omega)⟩
  rw [hfilt, Nat.card_Ico]

private lemma card_totient_units (q : ℕ) :
    ((Finset.range q).filter (fun r => r.Coprime q)).card = q.totient := by
  rw [Nat.totient]
  congr 1
  ext r
  simp [Nat.coprime_comm]

private lemma bad_count_le (q a N : ℕ) (hq : 0 < q) :
    (((Finset.Ico 1 N).filter (fun n =>
      Nat.nth Nat.Prime (n - 1) ≡ a [MOD q])).filter
      (fun n => ¬ (Nat.nth Nat.Prime n).Coprime q)).card ≤ q := by
  calc
    (((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q])).filter
        (fun n => ¬ (Nat.nth Nat.Prime n).Coprime q)).card
      ≤ (Finset.range q).card := by
        refine Finset.card_le_card fun n hn => ?_
        simp only [Finset.mem_filter] at hn
        have hp : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
        have hdvd : Nat.nth Nat.Prime n ∣ q :=
          (hp.coprime_iff_not_dvd.not_left.mp) hn.2
        have hle : Nat.nth Nat.Prime n ≤ q := Nat.le_of_dvd hq hdvd
        have hlt : n < Nat.nth Nat.Prime n := nth_prime_gt_index n
        exact Finset.mem_range.mpr (by omega)
    _ = q := Finset.card_range q

private lemma card_filter_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    s.card = (s.filter p).card + (s.filter (fun x => ¬ p x)).card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _
    by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one]

private lemma partition_transitions (q a N : ℕ) (hq : 0 < q) :
    ((Finset.Ico 1 N).filter (fun n =>
      Nat.nth Nat.Prime (n - 1) ≡ a [MOD q])).card =
    (∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q),
      ((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
        Nat.nth Nat.Prime n ≡ r [MOD q])).card) +
    (((Finset.Ico 1 N).filter (fun n =>
      Nat.nth Nat.Prime (n - 1) ≡ a [MOD q])).filter
      (fun n => ¬ (Nat.nth Nat.Prime n).Coprime q)).card := by
  let S := (Finset.Ico 1 N).filter (fun n => Nat.nth Nat.Prime (n - 1) ≡ a [MOD q])
  let Scop := S.filter (fun n => (Nat.nth Nat.Prime n).Coprime q)
  have hsplit : S.card = Scop.card + (S.filter (fun n => ¬ (Nat.nth Nat.Prime n).Coprime q)).card :=
    card_filter_split S (fun n => (Nat.nth Nat.Prime n).Coprime q)
  change S.card = _ + (S.filter (fun n => ¬ (Nat.nth Nat.Prime n).Coprime q)).card
  rw [hsplit]
  congr 1
  let U := (Finset.range q).filter (fun r => r.Coprime q)
  have hmaps : ∀ n ∈ Scop, Nat.nth Nat.Prime n % q ∈ U := by
    intro n hn
    have hcop : (Nat.nth Nat.Prime n).Coprime q := (Finset.mem_filter.mp hn).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    exact coprime_of_mod_eq (Nat.mod_mod _ q) hcop
  change Scop.card = ∑ r ∈ U, _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrlt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hrcop : r.Coprime q := (Finset.mem_filter.mp hr).2
  congr 1
  ext n
  simp only [Scop, S]
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hrlt, and_assoc]
  constructor
  · rintro ⟨hI, ha', _, hmod⟩
    exact ⟨hI, ha', hmod⟩
  · rintro ⟨hI, ha', hmod⟩
    exact ⟨hI, ha', coprime_of_mod_eq (by rw [hmod, Nat.mod_eq_of_lt hrlt]) hrcop, hmod⟩

/-- Prime-index Dirichlet equidistribution for moduli q >= 3. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ a : ℕ, a.Coprime q →
    (fun N : ℕ =>
      (((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q])).card : ℝ))
    ~[atTop] (fun N : ℕ => (N : ℝ) / (q.totient : ℝ))

/-- Off-diagonal consecutive-prime residue equidistribution for moduli q >= 3. -/
def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ a b : ℕ, a.Coprime q → b.Coprime q → a % q ≠ b % q →
    (fun N : ℕ =>
      (((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
        Nat.nth Nat.Prime n ≡ b [MOD q])).card : ℝ))
    ~[atTop] (fun N : ℕ => (N : ℝ) / (q.totient : ℝ) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_416103.main := by
  intro h1 h2 q hq a b ha hb
  by_cases hq1 : q = 1
  · subst hq1
    exact case_q_one a b
  by_cases hq2 : q = 2
  · subst hq2
    exact case_q_two ha hb
  have hq3 : 3 ≤ q := by omega
  by_cases hne : a % q ≠ b % q
  · exact h2 q hq3 a b ha hb hne
  push Not at hne
  set r0 := a % q
  have hr0_lt : r0 < q := Nat.mod_lt a hq
  have hr0_cop : r0.Coprime q := coprime_of_mod_eq (Nat.mod_mod a q) ha
  set U := (Finset.range q).filter (fun r => r.Coprime q)
  have hr0_mem : r0 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr0_lt, hr0_cop⟩
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have htot_ne : (q.totient : ℝ) ≠ 0 := htot_pos.ne'
  have htot2_ne : (q.totient : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 htot_ne
  have hbeq : ∀ N : ℕ,
      ((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
        Nat.nth Nat.Prime n ≡ b [MOD q])).card =
      ((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
        Nat.nth Nat.Prime n ≡ r0 [MOD q])).card := by
    intro N
    congr 1
    ext n
    simp only [Finset.mem_filter, Nat.ModEq, r0, hne, Nat.mod_mod]
  refine isEquivalent_of_tendsto_div htot2_ne ?_
  have hS : Tendsto (fun N : ℕ =>
      (((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q])).card : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (q.totient : ℝ))) :=
    tendsto_div_of_isEquivalent htot_ne (h1 q hq3 a ha)
  have hBad : Tendsto (fun N : ℕ =>
      ((((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q])).filter
        (fun n => ¬ (Nat.nth Nat.Prime n).Coprime q)).card : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun N : ℕ => (q : ℝ) / (N : ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bad_count_le q a N hq)) hNpos
  have hOff : Tendsto (fun N : ℕ =>
      ∑ r ∈ U.erase r0,
        (((Finset.Ico 1 N).filter (fun n =>
          Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
          Nat.nth Nat.Prime n ≡ r [MOD q])).card : ℝ) / (N : ℝ))
      atTop (𝓝 (∑ _r ∈ U.erase r0, (1 / (q.totient : ℝ) ^ 2))) := by
    refine tendsto_finsetSum _ fun r hr => ?_
    have hr_ne : r ≠ r0 := (Finset.mem_erase.mp hr).1
    have hr_mem : r ∈ U := (Finset.mem_erase.mp hr).2
    have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
    have hr_cop : r.Coprime q := (Finset.mem_filter.mp hr_mem).2
    have hmod_ne : a % q ≠ r % q := by
      rw [Nat.mod_eq_of_lt hr_lt]
      exact hr_ne.symm
    exact tendsto_div_of_isEquivalent htot2_ne (h2 q hq3 a r ha hr_cop hmod_ne)
  have hComb := (hS.sub hBad).sub hOff
  have hLim : 1 / (q.totient : ℝ) - 0 - ∑ _r ∈ U.erase r0, (1 / (q.totient : ℝ) ^ 2) =
      1 / (q.totient : ℝ) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hr0_mem, card_totient_units q]
    have hq_pos : 1 ≤ q.totient := Nat.totient_pos.mpr hq
    rw [Nat.cast_sub hq_pos, Nat.cast_one]
    field_simp [htot_ne]
    ring
  rw [hLim] at hComb
  refine hComb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpart := partition_transitions q a N hq
  have hpart' : ((((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q])).card : ℝ)) =
      (((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
        Nat.nth Nat.Prime n ≡ r0 [MOD q])).card : ℝ) +
      (∑ r ∈ U.erase r0,
        (((Finset.Ico 1 N).filter (fun n =>
          Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
          Nat.nth Nat.Prime n ≡ r [MOD q])).card : ℝ)) +
      ((((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q])).filter
        (fun n => ¬ (Nat.nth Nat.Prime n).Coprime q)).card : ℝ) := by
    have hsum : (∑ r ∈ U,
        ((Finset.Ico 1 N).filter (fun n =>
          Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
          Nat.nth Nat.Prime n ≡ r [MOD q])).card) =
        ((Finset.Ico 1 N).filter (fun n =>
          Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
          Nat.nth Nat.Prime n ≡ r0 [MOD q])).card +
        ∑ r ∈ U.erase r0,
          ((Finset.Ico 1 N).filter (fun n =>
            Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
            Nat.nth Nat.Prime n ≡ r [MOD q])).card :=
      (Finset.add_sum_erase U _ hr0_mem).symm
    rw [hsum] at hpart
    exact_mod_cast hpart
  rw [hbeq N, ← Finset.sum_div, hpart']
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]
  ring

end OMA.R_mo_416103_R1
