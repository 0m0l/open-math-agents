import OMAStatements.S_mo_36575
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open IsUltrametricDist

namespace OMA.S_mo_36575

section Estimates

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

private lemma norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → L) (r : ℝ)
    (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma norm_eq_one_of_principal {u : L} (hu : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have hne : ‖u - 1‖ ≠ ‖(1 : L)‖ := by simpa using hu.ne
  have hh := norm_add_eq_max_of_norm_ne_norm hne
  rwa [sub_add_cancel, norm_one, max_eq_right hu.le] at hh

private lemma norm_pow_sub_one_le {u : L} (hu : ‖u‖ = 1) (n : ℕ) :
    ‖u ^ n - 1‖ ≤ ‖u - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show u ^ n * u - 1 = (u ^ n - 1) * u + (u - 1) by ring]
    exact (norm_add_le_max _ _).trans (max_le (by simpa [norm_mul, hu] using ih) le_rfl)

omit [IsUltrametricDist L] in
private lemma binomial_remainder (x : L) (n : ℕ) (hn : 0 < n) :
    (1 + x) ^ n - 1 - (n : L) * x =
      ∑ k ∈ Finset.range (n - 1), x ^ (k + 2) * (n.choose (k + 2) : L) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [add_comm, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, Nat.zero_add, pow_zero, pow_one, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, Nat.succ_sub_one]
  ring

private lemma norm_binomial_remainder_le {x : L} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖(1 + x) ^ n - 1 - (n : L) * x‖ ≤ ‖x‖ ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [binomial_remainder x n (Nat.pos_of_ne_zero hn)]
  refine norm_finset_sum_le _ _ _ (by positivity) (fun k _ ↦ ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (norm_natCast_le_one L _)).trans
    (pow_le_pow_of_le_one (norm_nonneg x) hx (by omega))

private lemma norm_prime_pow_sub_one_le (p : ℕ) {u : L} {r : ℝ} {n : ℕ}
    (hr : 0 < r) (hr₁ : r < 1) (hp : ‖(p : L)‖ ≤ r) (hu : ‖u - 1‖ ≤ r ^ (n + 1)) :
    ‖u ^ p - 1‖ ≤ r ^ (n + 2) := by
  let x := u - 1
  have hx : ‖x‖ ≤ r ^ (n + 1) := hu
  have hx₁ : ‖x‖ ≤ 1 := hx.trans (pow_le_one₀ hr.le hr₁.le)
  have hxpow : ‖x‖ ^ 2 ≤ r ^ (n + 2) := calc
    _ ≤ (r ^ (n + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx _
    _ = r ^ ((n + 1) * 2) := (pow_mul r _ _).symm
    _ ≤ _ := pow_le_pow_of_le_one hr.le hr₁.le (by omega)
  have hlinear : ‖(p : L) * x‖ ≤ r ^ (n + 2) := by
    rw [norm_mul, show n + 2 = 1 + (n + 1) by omega, pow_add, pow_one]
    exact mul_le_mul hp hx (norm_nonneg _) hr.le
  rw [show u ^ p - 1 = (p : L) * x + ((1 + x) ^ p - 1 - (p : L) * x) by
    dsimp [x]
    rw [show 1 + (u - 1) = u by ring]
    ring]
  exact (norm_add_le_max _ _).trans (max_le hlinear
    ((norm_binomial_remainder_le hx₁ p).trans hxpow))

private lemma norm_prime_pow_sub_one_eq {p : ℕ} (hp : p.Prime)
    {u : L} {r : ℝ} {n e : ℕ} (hr : 0 < r) (hr₁ : r < 1)
    (hn : 0 < n) (hne : e < n * (p - 1))
    (hcast : ‖(p : L)‖ = r ^ e) (hu : ‖u - 1‖ = r ^ n) :
    ‖u ^ p - 1‖ = r ^ (n + e) := by
  let x := u - 1
  have hx : ‖x‖ = r ^ n := hu
  have hlinear : ‖(p : L) * x‖ = r ^ (n + e) := by
    rw [norm_mul, hx, hcast, ← pow_add, Nat.add_comm]
  have hp₂ := hp.two_le
  have hpSplit : p - 1 = (p - 2) + 1 := by omega
  have hrem : ‖(1 + x) ^ p - 1 - (p : L) * x‖ < r ^ (n + e) := by
    rw [binomial_remainder x p hp.pos, hpSplit, Finset.sum_range_succ]
    have hpLast : p - 2 + 2 = p := by omega
    rw [hpLast, Nat.choose_self, Nat.cast_one, mul_one]
    apply (norm_add_le_max _ _).trans_lt
    refine max_lt ?_ ?_
    · refine (norm_finset_sum_le _ _ (r ^ (e + n * 2)) (by positivity) ?_).trans_lt
        ((pow_lt_pow_iff_right_of_lt_one₀ hr hr₁).2 (by omega))
      intro k hk
      have hk₂ : k + 2 < p := by
        have := Finset.mem_range.mp hk
        omega
      obtain ⟨a, ha⟩ := hp.dvd_choose_self (by omega : k + 2 ≠ 0) hk₂
      rw [ha, Nat.cast_mul, norm_mul, norm_mul, norm_pow, hx, hcast, ← pow_mul, pow_add]
      have hkPow : r ^ (n * (k + 2)) ≤ r ^ (n * 2) := by
        apply (pow_le_pow_iff_right_of_lt_one₀ hr hr₁).2
        exact Nat.mul_le_mul_left _ (by omega)
      calc
        _ = (r ^ (n * (k + 2)) * r ^ e) * ‖(a : L)‖ := (mul_assoc _ _ _).symm
        _ ≤ r ^ (n * (k + 2)) * r ^ e :=
          mul_le_of_le_one_right (by positivity) (norm_natCast_le_one L _)
        _ ≤ r ^ (n * 2) * r ^ e := mul_le_mul_of_nonneg_right hkPow (by positivity)
        _ = _ := mul_comm _ _
    · rw [norm_pow, hx, ← pow_mul]
      apply (pow_lt_pow_iff_right_of_lt_one₀ hr hr₁).2
      have hmul : n * (p - 1) + n = n * p := by rw [← Nat.mul_succ]; congr 1; omega
      omega
  have hne' : ‖(p : L) * x‖ ≠ ‖(1 + x) ^ p - 1 - (p : L) * x‖ := by
    rw [hlinear]
    exact hrem.ne'
  have hsum := norm_add_eq_max_of_norm_ne_norm hne'
  rw [hlinear, max_eq_left hrem.le] at hsum
  have hid : (p : L) * x + ((1 + x) ^ p - 1 - (p : L) * x) = u ^ p - 1 := by
    have hux : 1 + x = u := by dsimp [x]; ring
    rw [hux]
    ring
  rwa [hid] at hsum

private lemma exists_padic_power (p : ℕ) [hp : Fact p.Prime] [CompleteSpace L]
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hcast : ‖(p : L)‖ ≤ r)
    {u : L} (hu : ‖u - 1‖ ≤ r) :
    ∃ f : C(ℤ_[p], L), ∀ n : ℕ, f (n : ℤ_[p]) = u ^ n := by
  have hu₁ := norm_eq_one_of_principal (hu.trans_lt hr₁)
  have hpow (n : ℕ) : ‖u ^ (p ^ n) - 1‖ ≤ r ^ (n + 1) := by
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [pow_succ p, pow_mul]
      exact norm_prime_pow_sub_one_le p hr hr₁ hcast ih
  have hshift (n a b : ℕ) (hab : b ≤ a) (hd : p ^ n ∣ a - b) :
      ‖u ^ a - u ^ b‖ ≤ r ^ (n + 1) := by
    obtain ⟨k, hk⟩ := hd
    have ha : a = b + p ^ n * k := by omega
    conv_lhs => rw [ha, pow_add, pow_mul, ← mul_sub_one]
    rw [norm_mul, norm_pow, hu₁, one_pow, one_mul]
    exact (norm_pow_sub_one_le (by simp [norm_pow, hu₁]) k).trans (hpow n)
  let castNat : ℕ → ℤ_[p] := Nat.cast
  let index : ℕ ≃ Set.range castNat := Equiv.ofInjective castNat Nat.cast_injective
  let powNat (a : Set.range castNat) : L := u ^ index.symm a
  have hVal (a : Set.range castNat) : (↑a : ℤ_[p]) = (index.symm a : ℤ_[p]) :=
    (congrArg Subtype.val (index.apply_symm_apply a)).symm
  have hUniform : UniformContinuous powNat := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hr₁
    refine ⟨(p : ℝ) ^ (-n : ℤ), by have := hp.out.pos; positivity, ?_⟩
    have hforward (a b : ℕ) (hab : b ≤ a)
        (hd : dist (a : ℤ_[p]) (b : ℤ_[p]) < (p : ℝ) ^ (-n : ℤ)) :
        dist (u ^ a) (u ^ b) < ε := by
      rw [dist_eq_norm, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast,
        PadicInt.coe_natCast, ← Nat.cast_sub hab] at hd
      have hdiv : p ^ n ∣ a - b := by
        have hnorm : ‖((↑(a - b) : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
          simpa only [Int.cast_natCast] using hd.le
        exact Int.natCast_dvd_natCast.mp
          (by simpa only [Int.natCast_pow] using (Padic.norm_int_le_pow_iff_dvd _ _).mp hnorm)
      rw [dist_eq_norm]
      exact (hshift n a b hab hdiv).trans_lt
        (((pow_le_pow_iff_right_of_lt_one₀ hr hr₁).2 (Nat.le_succ n)).trans_lt hn)
    intro a b hab
    change dist (↑a : ℤ_[p]) (↑b : ℤ_[p]) < _ at hab
    rw [hVal a, hVal b] at hab
    change dist (u ^ index.symm a) (u ^ index.symm b) < ε
    rcases le_total (index.symm b) (index.symm a) with hba | hab'
    · exact hforward _ _ hba hab
    · rw [dist_comm]
      exact hforward _ _ hab' (by rwa [dist_comm])
  have hDense : Dense (Set.range castNat) := PadicInt.denseRange_natCast
  let hInducing := isUniformInducing_val (Set.range castNat)
  refine ⟨⟨(hInducing.isDenseInducing hDense.denseRange_val).extend powNat,
      (uniformContinuous_uniformly_extend hInducing hDense.denseRange_val hUniform).continuous⟩,
    fun n ↦ ?_⟩
  exact (uniformly_extend_of_ind hInducing hDense.denseRange_val hUniform (index n)).trans
    (by simp [powNat])

end Estimates

end OMA.S_mo_36575

open OMA.S_mo_36575

theorem OMA.solution : type_of% @OMA.S_mo_36575.main := by
  classical
  intro p hp L _ _ _ π hπpos hπlt hdiscrete hresidue hRamified e m g
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let r := ‖π‖
  have hr : 0 < r := hπpos
  have hr₁ : r < 1 := hπlt
  have he : 0 < e := Module.finrank_pos
  have hpe : ‖(p : L)‖ = r ^ e := hRamified
  have hm : e ≤ m := Nat.le_add_right _ _
  have hple : ‖(p : L)‖ ≤ r := calc
    _ = r ^ e := hpe
    _ ≤ r ^ 1 := (pow_le_pow_iff_right_of_lt_one₀ hr hr₁).2 he
    _ = r := pow_one r
  have hg (i : Fin m) : ‖g i - 1‖ = r ^ (i.val + 1) := by
    simp [g, r, norm_pow]
  have hgLe (i : Fin m) : ‖g i - 1‖ ≤ r := by
    rw [hg]
    calc
      _ ≤ r ^ 1 := (pow_le_pow_iff_right_of_lt_one₀ hr hr₁).2 (Nat.succ_le_succ (Nat.zero_le _))
      _ = r := pow_one r
  refine ⟨fun i ↦ (hgLe i).trans_lt hr₁, ?_, ?_⟩
  · intro n
    constructor
    · rintro ⟨i, hi⟩
      rw [hg] at hi
      have hn := (pow_right_strictAnti₀ hr hr₁).injective hi
      omega
    · intro hn
      let i : Fin m := ⟨n - 1, by omega⟩
      exact ⟨i, by rw [hg]; congr 1; exact Nat.sub_add_cancel hn.1⟩

  let : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  choose power hpower using fun i ↦ exists_padic_power (L := L) p hr hr₁ hple (hgLe i)
  refine ⟨power, hpower, ?_⟩
  intro u hu
  have hgNorm (i : Fin m) : ‖g i‖ = 1 :=
    norm_eq_one_of_principal ((hgLe i).trans_lt hr₁)

  -- Powers of the given generators meet every positive valuation layer.
  have hlayer (n : ℕ) (hn : 0 < n) :
      ∃ i : Fin m, ∃ t : ℕ, ‖g i ^ (p ^ t) - 1‖ = r ^ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hnm : n ≤ m
      · let i : Fin m := ⟨n - 1, by omega⟩
        refine ⟨i, 0, ?_⟩
        rw [pow_zero, pow_one, hg]
        congr 1
        exact Nat.sub_add_cancel hn
      · have hen : e < n := hm.trans_lt (Nat.lt_of_not_ge hnm)
        have hn' : 0 < n - e := Nat.sub_pos_of_lt hen
        have hlarge : e / (p - 1) < n - e := by
          have hlt : e + e / (p - 1) < n := Nat.lt_of_not_ge hnm
          omega
        have hcritical : e < (n - e) * (p - 1) :=
          (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hp.out.one_lt)).1 hlarge
        obtain ⟨i, t, ht⟩ := ih (n - e) (Nat.sub_lt hn he) hn'
        refine ⟨i, t + 1, ?_⟩
        rw [pow_succ p, pow_mul]
        have H := norm_prime_pow_sub_one_eq hp.out hr hr₁ hn' hcritical hpe ht
        rwa [Nat.sub_add_cancel hen.le] at H

  -- Discreteness turns a strict error bound into one more digit of precision.
  have hnext {x : L} {n : ℕ} (hx : ‖x‖ < r ^ n) : ‖x‖ ≤ r ^ (n + 1) := by
    by_cases hz : x = 0
    · simp [hz, hr.le]
    obtain ⟨k, hk⟩ := hdiscrete x hz
    change ‖x‖ = r ^ k at hk
    rw [hk, ← zpow_natCast] at hx
    have hn : (n : ℤ) < k := by
      by_contra! h
      exact (not_lt_of_ge ((zpow_right_strictAnti₀ hr hr₁).antitone h)) hx
    rw [hk, ← zpow_natCast]
    exact (zpow_right_strictAnti₀ hr hr₁).antitone (by omega)

  let Q (a : Fin m → ℕ) : L := ∏ i, g i ^ a i
  have hQNorm (a : Fin m → ℕ) : ‖Q a‖ = 1 := by
    simp [Q, norm_prod, norm_pow, hgNorm]

  -- A residue digit gives a natural-power product at each finite precision.
  have hApprox (n : ℕ) : ∃ a : Fin m → ℕ, ‖u - Q a‖ ≤ r ^ (n + 1) := by
    induction n with
    | zero =>
      refine ⟨fun _ ↦ 0, hnext ?_⟩
      simpa [Q] using hu
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨i, t, ht⟩ := hlayer (n + 1) (by omega)
      let q := Q a
      let b := g i ^ (p ^ t)
      let x := b - 1
      have hq : ‖q‖ = 1 := hQNorm a
      have hx : ‖x‖ = r ^ (n + 1) := ht
      have hx₁ : ‖x‖ ≤ 1 := hx.trans_le (pow_le_one₀ hr.le hr₁.le)
      have hqx : ‖q * x‖ = r ^ (n + 1) := by rw [norm_mul, hq, one_mul, hx]
      have hqx₀ : q * x ≠ 0 := fun h ↦ by
        rw [h, norm_zero] at hqx
        exact (pow_pos hr _).ne hqx
      let z := (u - q) / (q * x)
      obtain ⟨c, _, hc⟩ := hresidue z (by
        dsimp [z]
        rw [norm_div, hqx, div_le_one (pow_pos hr _)]
        exact ha)
      have hlinear : ‖u - q * (1 + (c : L) * x)‖ < r ^ (n + 1) := by
        have hid : (z - (c : L)) * (q * x) = u - q * (1 + (c : L) * x) := by
          dsimp [z]
          rw [sub_mul, div_mul_cancel₀ _ hqx₀]
          ring
        rw [← hid, norm_mul, hqx]
        exact mul_lt_of_lt_one_left (pow_pos hr _) hc
      have hrem : ‖q * ((1 + x) ^ c - 1 - (c : L) * x)‖ < r ^ (n + 1) := by
        rw [norm_mul, hq, one_mul]
        refine (norm_binomial_remainder_le hx₁ c).trans_lt ?_
        rw [hx, ← pow_mul]
        exact (pow_lt_pow_iff_right_of_lt_one₀ hr hr₁).2 (by omega)
      have hImproved : ‖u - q * b ^ c‖ < r ^ (n + 1) := by
        rw [show u - q * b ^ c = (u - q * (1 + (c : L) * x)) -
            q * ((1 + x) ^ c - 1 - (c : L) * x) by
          have hbx : 1 + x = b := by dsimp [x]; ring
          rw [hbx]
          ring]
        rw [sub_eq_add_neg (u - q * (1 + (c : L) * x))]
        apply (norm_add_le_max _ _).trans_lt
        simpa only [norm_neg] using max_lt hlinear hrem
      let v (j : Fin m) := if j = i then p ^ t * c else 0
      refine ⟨fun j ↦ a j + v j, hnext ?_⟩
      have hv (j : Fin m) : g j ^ v j = if j = i then (g j ^ (p ^ t)) ^ c else 1 := by
        by_cases h : j = i <;> simp [v, h, pow_mul]
      simpa only [Q, q, b, pow_add, Finset.prod_mul_distrib, hv, Fintype.prod_ite_eq']
        using hImproved

  -- The image of the finite product of the compact exponent spaces is closed.
  let P (a : Fin m → ℤ_[p]) : L := ∏ i, power i (a i)
  have hP : Continuous P := by
    exact continuous_finsetProd _ fun i _ ↦ (power i).continuous.comp (continuous_apply i)
  have hClosed := (isCompact_range hP).isClosed
  have huP : u ∈ closure (Set.range P) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hr₁
    obtain ⟨a, ha⟩ := hApprox n
    have hPq : P (fun i ↦ (a i : ℤ_[p])) = Q a := by simp [P, Q, hpower]
    refine ⟨Q a, ⟨_, hPq⟩, ?_⟩
    rw [dist_eq_norm]
    exact ha.trans_lt
      (((pow_le_pow_iff_right_of_lt_one₀ hr hr₁).2 (by omega)).trans_lt hn)
  rw [hClosed.closure_eq] at huP
  exact huP
