import OMAReductions.R_arxiv_2404_04085_R1_H1_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Step arxiv-2404.04085.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-2404.04085.R1.H1.R1
-- Credit: @ordinarybob

namespace OMA.Proof_arxiv_2404_04085_R1_H1_R1_H2

open OMA.S_arxiv_2404_04085 PowerSeries

/-! ### Part 5: Theta derivation, formal composition, integrality, and Legendre divisibility -/

/-- Formal logarithmic derivative `θ(f) = ∑ n * a_n * X^n`. -/
noncomputable def theta (f : QSeries) : QSeries :=
  PowerSeries.mk fun n => (n : ℚ) * PowerSeries.coeff n f

/-- Formal derivative `f' = ∑ (n + 1) * a_{n+1} * X^n`. -/
noncomputable def pderiv (f : QSeries) : QSeries :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f

/-- Formal power series composition `f ∘ g` (well-defined when `coeff 0 g = 0`). -/
noncomputable def comp (f g : QSeries) : QSeries :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (g ^ k)

/-- Integrality predicate on `QSeries`: every coefficient is an integer. -/
def IntSeries (f : QSeries) : Prop :=
  ∀ n : ℕ, ∃ a : ℤ, PowerSeries.coeff n f = (a : ℚ)

@[simp] lemma coeff_theta (f : QSeries) (n : ℕ) :
    PowerSeries.coeff n (theta f) = (n : ℚ) * PowerSeries.coeff n f := by
  simp [theta]

@[simp] lemma coeff_pderiv (f : QSeries) (n : ℕ) :
    PowerSeries.coeff n (pderiv f) = ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f := by
  simp [pderiv]

@[simp] lemma coeff_comp (f g : QSeries) (n : ℕ) :
    PowerSeries.coeff n (comp f g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (g ^ k) := by
  simp [comp]

lemma theta_zero : theta 0 = 0 := by
  ext n; simp

lemma theta_one : theta 1 = 0 := by
  ext n
  cases n with
  | zero => simp
  | succ k => simp [PowerSeries.coeff_one]

lemma theta_C (c : ℚ) : theta (PowerSeries.C c) = 0 := by
  ext n
  cases n with
  | zero => simp
  | succ k => simp

lemma theta_X : theta (PowerSeries.X : QSeries) = PowerSeries.X := by
  ext n
  rcases n with _ | _ | k <;> simp [PowerSeries.coeff_X]

lemma theta_add (f g : QSeries) : theta (f + g) = theta f + theta g := by
  ext n; simp [mul_add]

lemma theta_sub (f g : QSeries) : theta (f - g) = theta f - theta g := by
  ext n; simp [mul_sub]

lemma theta_neg (f : QSeries) : theta (-f) = -theta f := by
  ext n; simp

lemma theta_smul (c : ℚ) (f : QSeries) : theta (c • f) = c • theta f := by
  ext n; simp; ring

lemma theta_C_mul (c : ℚ) (f : QSeries) : theta (PowerSeries.C c * f) = PowerSeries.C c * theta f := by
  ext n; simp; ring

lemma theta_sum {ι : Type*} (s : Finset ι) (f : ι → QSeries) :
    theta (∑ i ∈ s, f i) = ∑ i ∈ s, theta (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [theta_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, theta_add, ih]

lemma theta_mul (f g : QSeries) : theta (f * g) = theta f * g + f * theta g := by
  ext n
  simp only [coeff_theta, map_add, PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxy : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  have hq : (n : ℚ) = (x.1 : ℚ) + (x.2 : ℚ) := by exact_mod_cast hxy.symm
  rw [hq]
  ring

lemma theta_pow' (f : QSeries) : ∀ k : ℕ, theta (f ^ k) = PowerSeries.C (k : ℚ) * f ^ (k - 1) * theta f
  | 0 => by simp [theta_one]
  | 1 => by simp
  | k + 2 => by
      rw [pow_succ, theta_mul, theta_pow' f (k + 1)]
      have hC : PowerSeries.C ((k + 2 : ℕ) : ℚ) = PowerSeries.C ((k + 1 : ℕ) : ℚ) + 1 := by
        rw [show ((k + 2 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) + 1 by push_cast; ring, map_add, map_one]
      have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hk2 : k + 2 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
      rw [hk1, hk2, hC, pow_succ]
      ring

lemma theta_eq_X_mul_pderiv (f : QSeries) : theta f = PowerSeries.X * pderiv f := by
  ext n
  cases n with
  | zero =>
      rw [coeff_theta, Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_eq_constantCoeff,
          map_mul, PowerSeries.constantCoeff_X, zero_mul]
  | succ m =>
      rw [coeff_theta, PowerSeries.coeff_succ_X_mul, coeff_pderiv]

lemma constantCoeff_eq_coeff_zero (f : QSeries) :
    PowerSeries.constantCoeff f = PowerSeries.coeff 0 f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]

lemma coeff_zero_mul (f g : QSeries) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]

lemma mul_inv_eq_one_of_coeff_zero {f : QSeries} (hf : PowerSeries.coeff 0 f ≠ 0) :
    f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f (by rwa [constantCoeff_eq_coeff_zero])

lemma inv_mul_eq_one_of_coeff_zero {f : QSeries} (hf : PowerSeries.coeff 0 f ≠ 0) :
    f⁻¹ * f = 1 := by
  rw [mul_comm]
  exact mul_inv_eq_one_of_coeff_zero hf

lemma theta_inv {f : QSeries} (hf : PowerSeries.coeff 0 f ≠ 0) :
    theta f⁻¹ = -(f⁻¹ * f⁻¹ * theta f) := by
  have h1 : f * f⁻¹ = 1 := mul_inv_eq_one_of_coeff_zero hf
  have h2 : theta (f * f⁻¹) = 0 := by rw [h1, theta_one]
  rw [theta_mul] at h2
  have h3 : f * theta f⁻¹ = -(theta f * f⁻¹) := eq_neg_of_add_eq_zero_right h2
  calc theta f⁻¹ = 1 * theta f⁻¹ := (one_mul _).symm
    _ = (f⁻¹ * f) * theta f⁻¹ := by rw [inv_mul_eq_one_of_coeff_zero hf]
    _ = f⁻¹ * (f * theta f⁻¹) := mul_assoc _ _ _
    _ = f⁻¹ * -(theta f * f⁻¹) := by rw [h3]
    _ = -(f⁻¹ * f⁻¹ * theta f) := by ring

lemma coeff_pow_eq_zero_of_lt {g : QSeries} (hg : PowerSeries.coeff 0 g = 0) :
    ∀ {k n : ℕ}, n < k → PowerSeries.coeff n (g ^ k) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, h => by
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxy : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
      by_cases hx2 : x.2 = 0
      · simp [hx2, hg]
      · have hx1 : x.1 < k := by omega
        simp [coeff_pow_eq_zero_of_lt hg hx1]

lemma coeff_comp_eq_trunc {f g : QSeries} (hg : PowerSeries.coeff 0 g = 0) {n N : ℕ} (hN : n ≤ N) :
    PowerSeries.coeff n (comp f g) =
      PowerSeries.coeff n (∑ k ∈ Finset.range (N + 1), PowerSeries.C (PowerSeries.coeff k f) * g ^ k) := by
  rw [coeff_comp, map_sum]
  simp_rw [PowerSeries.coeff_C_mul]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) ?_
  intro k _ hk
  have hlt : n < k := by
    simp only [Finset.mem_range] at hk
    omega
  rw [coeff_pow_eq_zero_of_lt hg hlt, mul_zero]

lemma coeff_comp_eq_trunc' {f g : QSeries} (hg : PowerSeries.coeff 0 g = 0) {n N : ℕ} (hN : n ≤ N) :
    PowerSeries.coeff n (comp f g) =
      ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff k f * PowerSeries.coeff n (g ^ k) := by
  rw [coeff_comp_eq_trunc hg hN, map_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [PowerSeries.coeff_C_mul]

lemma theta_comp (f g : QSeries) (hg : PowerSeries.coeff 0 g = 0) :
    theta (comp f g) = comp (pderiv f) g * theta g := by
  ext n
  cases n with
  | zero =>
      rw [coeff_theta, Nat.cast_zero, zero_mul, coeff_zero_mul, coeff_theta, Nat.cast_zero,
          zero_mul, mul_zero]
  | succ m =>
      let P : QSeries := ∑ k ∈ Finset.range (m + 2), PowerSeries.C (PowerSeries.coeff k f) * g ^ k
      have hLHS : PowerSeries.coeff (m + 1) (theta (comp f g)) = PowerSeries.coeff (m + 1) (theta P) := by
        rw [coeff_theta, coeff_theta, coeff_comp_eq_trunc hg (le_refl (m + 1))]
      have hthetaP :
          theta P = (∑ k ∈ Finset.range (m + 1),
            PowerSeries.C (((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) f) * g ^ k) * theta g := by
        dsimp only [P]
        rw [theta_sum, Finset.sum_range_succ']
        simp only [pow_zero, mul_one, theta_C, add_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [theta_C_mul, theta_pow' g (k + 1)]
        simp only [Nat.add_sub_cancel, map_mul]
        ring
      rw [hLHS, hthetaP, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxy : x.1 + x.2 = m + 1 := Finset.mem_antidiagonal.mp hx
      by_cases hx2 : x.2 = 0
      · simp [hx2, coeff_theta]
      · have hx1 : x.1 ≤ m := by omega
        congr 1
        rw [coeff_comp_eq_trunc hg hx1]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [coeff_pderiv]

/-! #### Integrality preservation lemmas -/

lemma intSeries_zero : IntSeries 0 := fun n => ⟨0, by simp⟩

lemma intSeries_one : IntSeries 1 := fun n => by
  by_cases hn : n = 0
  · subst hn; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [PowerSeries.coeff_one, hn]⟩

lemma intSeries_X : IntSeries (PowerSeries.X : QSeries) := fun n => by
  by_cases hn : n = 1
  · subst hn; exact ⟨1, by simp [PowerSeries.coeff_X]⟩
  · exact ⟨0, by simp [PowerSeries.coeff_X, hn]⟩

lemma intSeries_C (a : ℤ) : IntSeries (PowerSeries.C (a : ℚ)) := fun n => by
  by_cases hn : n = 0
  · subst hn; exact ⟨a, by rw [PowerSeries.coeff_zero_C]⟩
  · exact ⟨0, by rw [PowerSeries.coeff_C, if_neg hn]; simp⟩

lemma intSeries_add {f g : QSeries} (hf : IntSeries f) (hg : IntSeries g) :
    IntSeries (f + g) := fun n => by
  rcases hf n with ⟨a, ha⟩
  rcases hg n with ⟨b, hb⟩
  exact ⟨a + b, by simp [ha, hb]⟩

lemma intSeries_sub {f g : QSeries} (hf : IntSeries f) (hg : IntSeries g) :
    IntSeries (f - g) := fun n => by
  rcases hf n with ⟨a, ha⟩
  rcases hg n with ⟨b, hb⟩
  exact ⟨a - b, by simp [ha, hb]⟩

lemma intSeries_mul {f g : QSeries} (hf : IntSeries f) (hg : IntSeries g) :
    IntSeries (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  choose af haf using hf
  choose ag hag using hg
  refine ⟨∑ x ∈ Finset.antidiagonal n, af x.1 * ag x.2, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun x _ => by rw [haf, hag]

lemma intSeries_pow {f : QSeries} (hf : IntSeries f) : ∀ k : ℕ, IntSeries (f ^ k)
  | 0 => intSeries_one
  | k + 1 => by rw [pow_succ]; exact intSeries_mul (intSeries_pow hf k) hf

lemma intSeries_prod {ι : Type*} (s : Finset ι) (f : ι → QSeries)
    (hf : ∀ i ∈ s, IntSeries (f i)) : IntSeries (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using intSeries_one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact intSeries_mul (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma intSeries_inv_of_coeff_zero_eq_one {f : QSeries} (hf : IntSeries f)
    (h0 : PowerSeries.coeff 0 f = 1) : IntSeries f⁻¹ := by
  have hmul : f * f⁻¹ = 1 := mul_inv_eq_one_of_coeff_zero (by rw [h0]; norm_num)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
        refine ⟨1, ?_⟩
        have hc := congrArg (PowerSeries.coeff 0) hmul
        rw [coeff_zero_mul, h0, one_mul, PowerSeries.coeff_one, if_pos rfl] at hc
        simpa using hc
    | succ m =>
        have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
        rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), PowerSeries.coeff_mul] at hc
        have hmem : (0, m + 1) ∈ Finset.antidiagonal (m + 1) := by
          rw [Finset.mem_antidiagonal, zero_add]
        rw [← Finset.add_sum_erase _ _ hmem, h0, one_mul] at hc
        have heq : PowerSeries.coeff (m + 1) f⁻¹ =
            -∑ x ∈ (Finset.antidiagonal (m + 1)).erase (0, m + 1),
              PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f⁻¹ :=
          eq_neg_of_add_eq_zero_left hc
        have hsum : ∃ z : ℤ,
            ∑ x ∈ (Finset.antidiagonal (m + 1)).erase (0, m + 1),
              PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f⁻¹ = (z : ℚ) := by
          have hterm : ∀ x ∈ (Finset.antidiagonal (m + 1)).erase (0, m + 1),
              ∃ z : ℤ, PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f⁻¹ = (z : ℚ) := by
            intro x hx
            have hne : x ≠ (0, m + 1) := (Finset.mem_erase.mp hx).1
            have hadd : x.1 + x.2 = m + 1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
            have hlt : x.2 < m + 1 := by
              by_contra hge
              have hx2 : x.2 = m + 1 := by omega
              have hx1 : x.1 = 0 := by omega
              exact hne (Prod.ext hx1 hx2)
            rcases hf x.1 with ⟨a, ha⟩
            rcases ih x.2 hlt with ⟨b, hb⟩
            exact ⟨a * b, by rw [ha, hb]; push_cast; rfl⟩
          classical
          choose z hz using hterm
          refine ⟨∑ x ∈ (Finset.antidiagonal (m + 1)).erase (0, m + 1),
            if hx : x ∈ (Finset.antidiagonal (m + 1)).erase (0, m + 1) then z x hx else 0, ?_⟩
          push_cast
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [hx, hz x hx]
        rcases hsum with ⟨z, hz⟩
        exact ⟨-z, by rw [heq, hz]; push_cast; rfl⟩

lemma intSeries_comp {f g : QSeries} (hf : IntSeries f) (hg : IntSeries g) :
    IntSeries (comp f g) := fun n => by
  rw [coeff_comp]
  choose af haf using hf
  have hgp : ∀ k, IntSeries (g ^ k) := intSeries_pow hg
  choose ag hag using fun k => hgp k n
  refine ⟨∑ k ∈ Finset.range (n + 1), af k * ag k, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun k _ => by rw [haf, hag]

lemma intSeries_hauptmodul : IntSeries hauptmodul := by
  intro n
  have hprod : IntSeries ((PowerSeries.X : QSeries) *
      ∏ m ∈ Finset.range n, (1 + (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24) := by
    refine intSeries_mul intSeries_X (intSeries_prod _ _ fun m _ => ?_)
    exact intSeries_pow (intSeries_add intSeries_one (intSeries_pow intSeries_X (m + 1))) 24
  simpa [hauptmodul] using hprod n

/-! #### Legendre p-adic divisibility for `(4n)! / (n!)^4 * C(n, j)` -/

/-- The integer sequence `c_n = (4n)! / (n!)^4`. -/
def cCoeff (n : ℕ) : ℕ := (4 * n).factorial / n.factorial ^ 4

lemma padicValNat_factorial_le_four (p n : ℕ) [hp : Fact p.Prime] :
    4 * padicValNat p n.factorial ≤ padicValNat p (4 * n).factorial := by
  set B := Nat.log p (4 * n) + 1
  have h1 : Nat.log p (4 * n) < B := Nat.lt_succ_self _
  have h2 : Nat.log p n < B :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega : n ≤ 4 * n)) h1
  rw [padicValNat_factorial h1, padicValNat_factorial h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hq : 0 < p ^ r := pow_pos hp.out.pos r
  have hdiv : 4 * (n / p ^ r) ≤ (4 * n) / p ^ r := by
    rw [Nat.le_div_iff_mul_le hq]
    calc 4 * (n / p ^ r) * p ^ r = 4 * (n / p ^ r * p ^ r) := by ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self n (p ^ r))
  exact hdiv

lemma factorial_pow_four_dvd (n : ℕ) : n.factorial ^ 4 ∣ (4 * n).factorial := by
  have hne1 : n.factorial ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.factorial_ne_zero n)
  have hne2 : (4 * n).factorial ≠ 0 := Nat.factorial_ne_zero (4 * n)
  rw [← Nat.factorization_le_iff_dvd hne1 hne2]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, padicValNat.pow n.factorial 4]
    exact padicValNat_factorial_le_four p n
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma cCoeff_mul_factorial_pow_four (n : ℕ) :
    cCoeff n * n.factorial ^ 4 = (4 * n).factorial :=
  Nat.div_mul_cancel (factorial_pow_four_dvd n)

lemma floor_step_legendre {q n j : ℕ} (hq : 2 ≤ q) (hj : j ≤ n) :
    3 * (n / q) + j / q + (n - j) / q + (if q ∣ (n + j + 1) then 1 else 0) ≤ (4 * n) / q := by
  have hqpos : 0 < q := by omega
  set a := n % q
  set b := j % q
  set N := n / q
  set J := j / q
  have hn : n = q * N + a := (Nat.div_add_mod n q).symm
  have hj_eq : j = q * J + b := (Nat.div_add_mod j q).symm
  have ha : a < q := Nat.mod_lt n hqpos
  have hb : b < q := Nat.mod_lt j hqpos
  have hNJ_le : J ≤ N := Nat.div_le_div_right hj
  have h4n : (4 * n) / q = 4 * N + (4 * a) / q := by
    have h4eq : 4 * n = q * (4 * N) + 4 * a := by
      calc 4 * n = 4 * (q * N + a) := by rw [hn]
        _ = q * (4 * N) + 4 * a := by ring
    rw [h4eq, Nat.mul_add_div hqpos]
  change 3 * N + J + (n - j) / q + (if q ∣ (n + j + 1) then 1 else 0) ≤ (4 * n) / q
  rw [h4n]
  by_cases hab : a < b
  · have hNJ1 : J + 1 ≤ N := by
      by_contra hlt
      have hNJeq : N = J := by omega
      have : n < j := by rw [hn, hj_eq, hNJeq]; omega
      omega
    have hsub_eq : n - j = q * (N - J - 1) + (q + a - b) := by
      have h1 : j + (q * (N - J - 1) + (q + a - b)) = n := by
        zify [hNJ1, le_of_lt hb, le_of_lt ha]
        have hN' : ((N - J - 1 : ℕ) : ℤ) = (N : ℤ) - (J : ℤ) - 1 := by omega
        have hnZ : (n : ℤ) = (q : ℤ) * (N : ℤ) + (a : ℤ) := by exact_mod_cast hn
        have hjZ : (j : ℤ) = (q : ℤ) * (J : ℤ) + (b : ℤ) := by exact_mod_cast hj_eq
        have hqab : ((q + a - b : ℕ) : ℤ) = (q : ℤ) + (a : ℤ) - (b : ℤ) := by omega
        rw [hN', hqab, hnZ, hjZ]
        ring
      omega
    have hdiv : (n - j) / q = N - J - 1 := by
      rw [hsub_eq, Nat.mul_add_div hqpos, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hdiv]
    have h0 : 0 ≤ (4 * a) / q := Nat.zero_le _
    have hsub1 : J + (N - J - 1) + 1 = N := by omega
    split_ifs <;> linarith
  · have hsub_eq : n - j = q * (N - J) + (a - b) := by
      have h1 : j + (q * (N - J) + (a - b)) = n := by
        zify [hNJ_le]
        have habZ : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
        have hnZ : (n : ℤ) = (q : ℤ) * (N : ℤ) + (a : ℤ) := by exact_mod_cast hn
        have hjZ : (j : ℤ) = (q : ℤ) * (J : ℤ) + (b : ℤ) := by exact_mod_cast hj_eq
        rw [habZ, hnZ, hjZ]
        ring
      omega
    have hdiv : (n - j) / q = N - J := by
      rw [hsub_eq, Nat.mul_add_div hqpos, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hdiv]
    by_cases hdvd : q ∣ (n + j + 1)
    · rw [if_pos hdvd]
      have hmod : (a + b + 1) % q = 0 := by
        have hsum : n + j + 1 = q * (N + J) + (a + b + 1) := by
          calc n + j + 1 = (q * N + a) + (q * J + b) + 1 := by rw [hn, hj_eq]
            _ = q * (N + J) + (a + b + 1) := by ring
        rcases hdvd with ⟨t, ht⟩
        have h1 : (n + j + 1) % q = 0 := by rw [ht]; simp
        rw [hsum, Nat.mul_add_mod] at h1
        exact h1
      have hab1 : a + b + 1 = q := by
        have hdiv_q : q ∣ a + b + 1 := Nat.dvd_of_mod_eq_zero hmod
        rcases hdiv_q with ⟨t, ht⟩
        have ht1 : t = 1 := by nlinarith
        rw [ht, ht1, mul_one]
      have h4a : q ≤ 4 * a := by omega
      have hdiv1 : 1 ≤ (4 * a) / q := (Nat.le_div_iff_mul_le hqpos).mpr (by omega)
      linarith [Nat.sub_add_cancel hNJ_le]
    · rw [if_neg hdvd]
      have h0 : 0 ≤ (4 * a) / q := Nat.zero_le _
      linarith [Nat.sub_add_cancel hNJ_le]

lemma legendre_sum_indicator {p m B : ℕ} [hp : Fact p.Prime] (hm : m ≠ 0) (hB : Nat.log p m < B) :
    ∑ r ∈ Finset.Ico 1 B, (if p ^ r ∣ m then 1 else 0) = padicValNat p m := by
  have hle : padicValNat p m + 1 ≤ B := by
    have hpow : p ^ padicValNat p m ∣ m := pow_padicValNat_dvd
    have hle_m : p ^ padicValNat p m ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpow
    have hlog : padicValNat p m ≤ Nat.log p m :=
      (Nat.le_log_iff_pow_le hp.out.one_lt hm).mpr hle_m
    omega
  have hfilt : (Finset.Ico 1 B).filter (fun r => p ^ r ∣ m) =
      Finset.Ico 1 (padicValNat p m + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico]
    rw [padicValNat_dvd_iff_le hm]
    omega
  rw [Finset.sum_boole, Nat.cast_id, hfilt, Nat.card_Ico]
  omega

lemma legendre_binomial_dvd (n j : ℕ) (hj : j ≤ n) :
    (n + j + 1) ∣ cCoeff n * n.choose j := by
  have hdvd_full : (n + j + 1) * (n.factorial ^ 3 * j.factorial * (n - j).factorial) ∣
      (4 * n).factorial := by
    have hneL : (n + j + 1) * (n.factorial ^ 3 * j.factorial * (n - j).factorial) ≠ 0 := by
      positivity
    have hneR : (4 * n).factorial ≠ 0 := Nat.factorial_ne_zero (4 * n)
    rw [← Nat.factorization_le_iff_dvd hneL hneR]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      rw [padicValNat.mul (by positivity) (by positivity),
          padicValNat.mul (by positivity) (by positivity),
          padicValNat.mul (by positivity) (by positivity),
          padicValNat.pow n.factorial 3]
      set B := Nat.log p (4 * n + 1) + 1
      have hB4n : Nat.log p (4 * n) < B :=
        lt_of_le_of_lt (Nat.log_mono_right (by omega)) (Nat.lt_succ_self _)
      have hBn : Nat.log p n < B :=
        lt_of_le_of_lt (Nat.log_mono_right (by omega)) (Nat.lt_succ_self _)
      have hBj : Nat.log p j < B :=
        lt_of_le_of_lt (Nat.log_mono_right (by omega)) (Nat.lt_succ_self _)
      have hBnj : Nat.log p (n - j) < B :=
        lt_of_le_of_lt (Nat.log_mono_right (by omega)) (Nat.lt_succ_self _)
      have hBm : Nat.log p (n + j + 1) < B :=
        lt_of_le_of_lt (Nat.log_mono_right (by omega)) (Nat.lt_succ_self _)
      rw [padicValNat_factorial hB4n, padicValNat_factorial hBn,
          padicValNat_factorial hBj, padicValNat_factorial hBnj,
          ← legendre_sum_indicator (Nat.succ_ne_zero (n + j)) hBm]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hq2 : 2 ≤ p ^ r := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr1
      have hstep := floor_step_legendre hq2 hj
      rw [Nat.succ_eq_add_one]
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hmul_eq : (4 * n).factorial =
      (cCoeff n * n.choose j) * (n.factorial ^ 3 * j.factorial * (n - j).factorial) := by
    have hch := Nat.choose_mul_factorial_mul_factorial hj
    have h4 := cCoeff_mul_factorial_pow_four n
    calc (4 * n).factorial = cCoeff n * n.factorial ^ 4 := h4.symm
      _ = cCoeff n * (n.factorial ^ 3 * n.factorial) := by ring
      _ = cCoeff n * (n.factorial ^ 3 * (n.choose j * j.factorial * (n - j).factorial)) := by rw [hch]
      _ = (cCoeff n * n.choose j) * (n.factorial ^ 3 * j.factorial * (n - j).factorial) := by ring
  rw [hmul_eq] at hdvd_full
  exact (Nat.mul_dvd_mul_iff_right (by positivity)).mp hdvd_full

/-! #### Termwise antiderivative `G0` and final assembly for `H2` -/

/-- Hypergeometric series `Y(X) = ∑ c_n X^n` where `c_n = (4n)! / (n!)^4`. -/
noncomputable def ySeries : QSeries :=
  PowerSeries.mk fun n => (cCoeff n : ℚ)

/-- Integer coefficients of the antiderivative `G0` of `Y(X(1 - 64 X))`. -/
def g0IntCoeff : ℕ → ℤ
  | 0 => 0
  | m + 1 =>
      ∑ n ∈ Finset.range (m + 1),
        if m - n ≤ n then
          (-64 : ℤ) ^ (m - n) * (((cCoeff n * n.choose (m - n)) / (m + 1) : ℕ) : ℤ)
        else 0

noncomputable def g0Series : QSeries :=
  PowerSeries.mk fun k => (g0IntCoeff k : ℚ)

lemma intSeries_g0Series : IntSeries g0Series := fun k => ⟨g0IntCoeff k, by simp [g0Series]⟩

lemma coeff_pderiv_g0Series (m : ℕ) :
    PowerSeries.coeff m (pderiv g0Series) =
      ∑ n ∈ Finset.range (m + 1),
        if m - n ≤ n then
          (cCoeff n : ℚ) * (n.choose (m - n) : ℚ) * (-64 : ℚ) ^ (m - n)
        else 0 := by
  rw [coeff_pderiv]
  simp only [g0Series, PowerSeries.coeff_mk, g0IntCoeff, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  split_ifs with h
  · have hdvd : (m + 1) ∣ cCoeff n * n.choose (m - n) := by
      have h1 := legendre_binomial_dvd n (m - n) h
      have h2 : n + (m - n) + 1 = m + 1 := by omega
      rwa [h2] at h1
    have hmul : (m + 1) * ((cCoeff n * n.choose (m - n)) / (m + 1)) = cCoeff n * n.choose (m - n) :=
      Nat.mul_div_cancel' hdvd
    have hmulQ : ((m + 1 : ℕ) : ℚ) * (((cCoeff n * n.choose (m - n)) / (m + 1) : ℕ) : ℚ) =
        (cCoeff n : ℚ) * (n.choose (m - n) : ℚ) := by
      exact_mod_cast hmul
    push_cast
    calc ((m : ℚ) + 1) * ((-64 : ℚ) ^ (m - n) * (((cCoeff n * n.choose (m - n)) / (m + 1) : ℕ) : ℚ))
        = (-64 : ℚ) ^ (m - n) * (((m + 1 : ℕ) : ℚ) * (((cCoeff n * n.choose (m - n)) / (m + 1) : ℕ) : ℚ)) := by
            push_cast; ring
      _ = (-64 : ℚ) ^ (m - n) * ((cCoeff n : ℚ) * (n.choose (m - n) : ℚ)) := by rw [hmulQ]
      _ = (cCoeff n : ℚ) * (n.choose (m - n) : ℚ) * (-64 : ℚ) ^ (m - n) := by ring
  · simp

lemma comp_pderiv_g0_eq_comp_ySeries (u : QSeries) (hu : PowerSeries.coeff 0 u = 0) :
    comp (pderiv g0Series) u = comp ySeries (u * (1 - 64 * u)) := by
  ext N
  rw [coeff_comp, coeff_comp]
  have hLHS :
      ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m (pderiv g0Series) * PowerSeries.coeff N (u ^ m) =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        if n ≤ m ∧ m - n ≤ n then
          (cCoeff n : ℚ) * (n.choose (m - n) : ℚ) * (-64 : ℚ) ^ (m - n) * PowerSeries.coeff N (u ^ m)
        else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_pderiv_g0Series, Finset.sum_mul]
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub := Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmN))
      (f := fun n => if n ≤ m ∧ m - n ≤ n then
        (cCoeff n : ℚ) * (n.choose (m - n) : ℚ) * (-64 : ℚ) ^ (m - n) * PowerSeries.coeff N (u ^ m) else 0)
    rw [← hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      simp [hnm]
    · intro n _ hnot
      have hgt : m < n := by
        simp only [Finset.mem_range] at hnot
        omega
      simp [Nat.not_le.mpr hgt]
  rw [hLHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  simp only [ySeries, PowerSeries.coeff_mk]
  have hpow : (u * (1 - 64 * u)) ^ n =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.C ((n.choose j : ℚ) * (-64 : ℚ) ^ j) * u ^ (n + j) := by
    rw [mul_pow, show (1 - 64 * u : QSeries) = PowerSeries.C (-64 : ℚ) * u + 1 by
      rw [map_neg, map_ofNat]; ring]
    rw [add_pow]
    simp only [one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, pow_add]
    have hC : (n.choose j : QSeries) = PowerSeries.C (n.choose j : ℚ) := by
      simp [map_natCast]
    rw [hC, map_mul]
    ring
  rw [hpow, map_sum, Finset.mul_sum]
  -- Match ∑ m ∈ range (N+1) (if n ≤ m ∧ m - n ≤ n) with ∑ j ∈ range (n+1)
  symm
  calc ∑ j ∈ Finset.range (n + 1),
        (cCoeff n : ℚ) * PowerSeries.coeff N (PowerSeries.C ((n.choose j : ℚ) * (-64 : ℚ) ^ j) * u ^ (n + j))
      = ∑ j ∈ Finset.range (n + 1),
        if n + j ≤ N then
          (cCoeff n : ℚ) * (n.choose j : ℚ) * (-64 : ℚ) ^ j * PowerSeries.coeff N (u ^ (n + j))
        else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [PowerSeries.coeff_C_mul]
          split_ifs with hnj
          · ring
          · rw [coeff_pow_eq_zero_of_lt hu (by omega), mul_zero, mul_zero]
    _ = ∑ m ∈ Finset.range (N + 1),
        if n ≤ m ∧ m - n ≤ n then
          (cCoeff n : ℚ) * (n.choose (m - n) : ℚ) * (-64 : ℚ) ^ (m - n) * PowerSeries.coeff N (u ^ m)
        else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_nbij' (fun j => n + j) (fun m => m - n) ?_ ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            omega
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
            omega
          · intro j _; omega
          · intro m hm
            simp only [Finset.mem_filter] at hm
            omega
          · intro j _
            simp

theorem H2_of_identities
    (ht0 : PowerSeries.coeff 0 hauptmodul = 0)
    (htheta_t : theta hauptmodul = hauptmodul * phiZero)
    (hE4_rel : eisensteinFour * (1 + 64 * hauptmodul) = phiZero ^ 2 * (1 + 256 * hauptmodul))
    (hphi_Y : phiZero = comp ySeries (hauptmodul * (1 + 64 * hauptmodul)⁻¹ ^ 2)) :
    OMA.R_arxiv_2404_04085_R1_H1_R1.H2 := by
  let invD : QSeries := (1 + 64 * hauptmodul)⁻¹
  have hD0 : PowerSeries.coeff 0 (1 + 64 * hauptmodul) = 1 := by
    rw [map_add, PowerSeries.coeff_one, if_pos rfl, coeff_zero_mul, ht0, mul_zero, add_zero]
  have hD_inv : (1 + 64 * hauptmodul) * invD = 1 :=
    mul_inv_eq_one_of_coeff_zero (by rw [hD0]; norm_num)
  let u : QSeries := hauptmodul * invD
  have hu0 : PowerSeries.coeff 0 u = 0 := by
    dsimp only [u]
    rw [coeff_zero_mul, ht0, zero_mul]
  have h1_64u : 1 - 64 * u = invD := by
    have h : (1 - 64 * u) * (1 + 64 * hauptmodul) = 1 := by
      dsimp only [u]
      calc (1 - 64 * (hauptmodul * invD)) * (1 + 64 * hauptmodul)
          = 1 + 64 * hauptmodul - 64 * hauptmodul * ((1 + 64 * hauptmodul) * invD) := by ring
        _ = 1 + 64 * hauptmodul - 64 * hauptmodul * 1 := by rw [hD_inv]
        _ = 1 := by ring
    calc 1 - 64 * u = (1 - 64 * u) * ((1 + 64 * hauptmodul) * invD) := by rw [hD_inv, mul_one]
      _ = ((1 - 64 * u) * (1 + 64 * hauptmodul)) * invD := by ring
      _ = 1 * invD := by rw [h]
      _ = invD := one_mul _
  have huv : u * (1 - 64 * u) = hauptmodul * invD ^ 2 := by
    rw [h1_64u]; dsimp only [u]; ring
  have htheta_u : theta u = hauptmodul * phiZero * invD ^ 2 := by
    dsimp only [u, invD]
    rw [theta_mul, htheta_t, theta_inv (by rw [hD0]; norm_num)]
    have hthetaD : theta (1 + 64 * hauptmodul) = 64 * (hauptmodul * phiZero) := by
      rw [theta_add, theta_one, zero_add]
      have h64 : (64 : QSeries) * hauptmodul = PowerSeries.C (64 : ℚ) * hauptmodul := by rw [map_ofNat]
      rw [h64, theta_C_mul, htheta_t, map_ofNat]
    rw [hthetaD]
    have h1 : hauptmodul * phiZero * (1 + 64 * hauptmodul)⁻¹ =
        hauptmodul * phiZero * ((1 + 64 * hauptmodul) * (1 + 64 * hauptmodul)⁻¹) * (1 + 64 * hauptmodul)⁻¹ := by
      rw [hD_inv]; ring
    calc hauptmodul * phiZero * (1 + 64 * hauptmodul)⁻¹ +
          hauptmodul * -((1 + 64 * hauptmodul)⁻¹ * (1 + 64 * hauptmodul)⁻¹ * (64 * (hauptmodul * phiZero)))
        = hauptmodul * phiZero * ((1 + 64 * hauptmodul) * (1 + 64 * hauptmodul)⁻¹) * (1 + 64 * hauptmodul)⁻¹ -
          64 * hauptmodul ^ 2 * phiZero * (1 + 64 * hauptmodul)⁻¹ ^ 2 := by rw [← h1]; ring
      _ = hauptmodul * phiZero * (1 + 64 * hauptmodul)⁻¹ ^ 2 := by ring
  have hcand : candidateFour = phiZero * theta u := by
    dsimp only [candidateFour]
    have h4phi : 4 * phiZero ^ 2 - eisensteinFour = 3 * phiZero ^ 2 * invD := by
      have h : (4 * phiZero ^ 2 - eisensteinFour) * (1 + 64 * hauptmodul) = 3 * phiZero ^ 2 := by
        linear_combination -hE4_rel
      calc 4 * phiZero ^ 2 - eisensteinFour
          = (4 * phiZero ^ 2 - eisensteinFour) * ((1 + 64 * hauptmodul) * invD) := by rw [hD_inv, mul_one]
        _ = ((4 * phiZero ^ 2 - eisensteinFour) * (1 + 64 * hauptmodul)) * invD := by ring
        _ = 3 * phiZero ^ 2 * invD := by rw [h]
    have h3inv : (3 * (1 + 64 * hauptmodul) : QSeries)⁻¹ = PowerSeries.C (3 : ℚ)⁻¹ * invD := by
      have h3 : (3 : QSeries) * (1 + 64 * hauptmodul) = PowerSeries.C (3 : ℚ) * (1 + 64 * hauptmodul) := by
        rw [map_ofNat]
      rw [h3]
      have hc0 : PowerSeries.constantCoeff (PowerSeries.C (3 : ℚ) * (1 + 64 * hauptmodul)) ≠ 0 := by
        rw [constantCoeff_eq_coeff_zero, PowerSeries.coeff_C_mul, hD0]; norm_num
      apply (PowerSeries.inv_eq_iff_mul_eq_one hc0).mpr
      calc (PowerSeries.C (3 : ℚ)⁻¹ * invD) * (PowerSeries.C (3 : ℚ) * (1 + 64 * hauptmodul))
          = (PowerSeries.C (3 : ℚ)⁻¹ * PowerSeries.C (3 : ℚ)) * ((1 + 64 * hauptmodul) * invD) := by ring
        _ = 1 * 1 := by rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one, hD_inv]
        _ = 1 := one_mul 1
    rw [h4phi, h3inv, htheta_u]
    have hC3 : (3 : QSeries) * PowerSeries.C (3 : ℚ)⁻¹ = 1 := by
      rw [show (3 : QSeries) = PowerSeries.C (3 : ℚ) by rw [map_ofNat],
          ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
    calc hauptmodul * (3 * phiZero ^ 2 * invD) * (PowerSeries.C (3 : ℚ)⁻¹ * invD)
        = (3 * PowerSeries.C (3 : ℚ)⁻¹) * (phiZero * (hauptmodul * phiZero * invD ^ 2)) := by ring
      _ = phiZero * (hauptmodul * phiZero * invD ^ 2) := by rw [hC3, one_mul]
  let G : QSeries := comp g0Series u
  have hthetaG : theta G = candidateFour := by
    dsimp only [G]
    rw [theta_comp g0Series u hu0, comp_pderiv_g0_eq_comp_ySeries u hu0, huv, ← hphi_Y, ← hcand]
  have hint_u : IntSeries u := by
    refine intSeries_mul intSeries_hauptmodul ?_
    refine intSeries_inv_of_coeff_zero_eq_one ?_ hD0
    refine intSeries_add intSeries_one ?_
    have h64 : (64 : QSeries) * hauptmodul = PowerSeries.C ((64 : ℤ) : ℚ) * hauptmodul := by
      push_cast; rw [map_ofNat]
    rw [h64]
    exact intSeries_mul (intSeries_C 64) intSeries_hauptmodul
  have hint_G : IntSeries G := intSeries_comp intSeries_g0Series hint_u
  refine ⟨1, Nat.one_pos, fun n _ => ?_⟩
  rcases hint_G n with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  have hc := congrArg (PowerSeries.coeff n) hthetaG
  rw [coeff_theta, ha] at hc
  simp only [Nat.cast_one, one_mul, pow_one]
  linarith

/-! ### Parts 3 & 4: 1st-Order and 3rd-Order Picard–Fuchs ODE Uniqueness -/

/-- Eisenstein series of weight 2: `E2 = 1 - 24 ∑ σ₁(n) q^n`. -/
noncomputable def eisensteinTwo : QSeries :=
  PowerSeries.mk fun n => if n = 0 then 1 else -24 * divisorPowerSum 1 n

lemma coeff_zero_phiZero : PowerSeries.coeff 0 phiZero = 1 := by
  simp [phiZero]

lemma coeff_one_phiZero : PowerSeries.coeff 1 phiZero = 24 := by
  simp [phiZero, divisorPowerSum]

lemma coeff_zero_eisensteinFour : PowerSeries.coeff 0 eisensteinFour = 1 := by
  simp [eisensteinFour]

lemma coeff_one_eisensteinFour : PowerSeries.coeff 1 eisensteinFour = 240 := by
  simp [eisensteinFour, divisorPowerSum]

lemma coeff_zero_eisensteinTwo : PowerSeries.coeff 0 eisensteinTwo = 1 := by
  simp [eisensteinTwo]

lemma coeff_mul_eq_zero_of_lt {v g : QSeries} (hv : PowerSeries.coeff 0 v = 0)
    {n : ℕ} (hg : ∀ k < n, PowerSeries.coeff k g = 0) :
    PowerSeries.coeff n (v * g) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hxy : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  by_cases hx1 : x.1 = 0
  · simp [hx1, hv]
  · have hx2 : x.2 < n := by omega
    simp [hg x.2 hx2]

/-- 1st-order ODE uniqueness: if `θ(f) = f * phiZero` and `f[0] = f[1] = 0`, then `f = 0`. -/
lemma ode1_unique {f : QSeries} (hode : theta f = f * phiZero)
    (h0 : PowerSeries.coeff 0 f = 0) (h1 : PowerSeries.coeff 1 f = 0) : f = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | m + 2 =>
      have hc := congrArg (PowerSeries.coeff (m + 2)) hode
      rw [coeff_theta, PowerSeries.coeff_mul] at hc
      have hmem : (m + 2, 0) ∈ Finset.antidiagonal (m + 2) := by
        rw [Finset.mem_antidiagonal, add_zero]
      rw [← Finset.add_sum_erase _ _ hmem, coeff_zero_phiZero, mul_one] at hc
      have hsum0 : ∑ x ∈ (Finset.antidiagonal (m + 2)).erase (m + 2, 0),
          PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 phiZero = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : x ≠ (m + 2, 0) := (Finset.mem_erase.mp hx).1
        have hxy : x.1 + x.2 = m + 2 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hlt : x.1 < m + 2 := by
          by_contra hge
          have hx1 : x.1 = m + 2 := by omega
          have hx2 : x.2 = 0 := by omega
          exact hne (Prod.ext hx1 hx2)
        rw [ih x.1 hlt, zero_mul]
      rw [hsum0, add_zero] at hc
      have hne0 : (((m + 2 : ℕ) : ℚ) - 1) ≠ 0 := by push_cast; linarith
      have hmul0 : (((m + 2 : ℕ) : ℚ) - 1) * PowerSeries.coeff (m + 2) f = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hne0

/-- Linear properties of `comp · g` when `coeff 0 g = 0`. -/
lemma comp_add (f1 f2 g : QSeries) : comp (f1 + f2) g = comp f1 g + comp f2 g := by
  ext n
  simp only [coeff_comp, map_add, add_mul, Finset.sum_add_distrib]

lemma comp_sub (f1 f2 g : QSeries) : comp (f1 - f2) g = comp f1 g - comp f2 g := by
  ext n
  simp only [coeff_comp, map_sub, sub_mul, Finset.sum_sub_distrib]

lemma comp_C_mul (c : ℚ) (f g : QSeries) :
    comp (PowerSeries.C c * f) g = PowerSeries.C c * comp f g := by
  ext n
  simp only [coeff_comp, PowerSeries.coeff_C_mul, Finset.mul_sum, mul_assoc]

lemma comp_X_mul (f g : QSeries) (hg : PowerSeries.coeff 0 g = 0) :
    comp (PowerSeries.X * f) g = g * comp f g := by
  ext n
  cases n with
  | zero =>
      rw [coeff_comp, coeff_zero_mul, hg, zero_mul]
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
      rw [coeff_comp, Finset.sum_range_succ']
      have h0 : PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
        rw [coeff_zero_mul, PowerSeries.coeff_X, if_neg (by omega), zero_mul]
      rw [h0, zero_mul, add_zero]
      have hRHS : PowerSeries.coeff (m + 1) (g * comp f g) =
          PowerSeries.coeff (m + 1) (g * ∑ k ∈ Finset.range (m + 1), PowerSeries.C (PowerSeries.coeff k f) * g ^ k) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxy : x.1 + x.2 = m + 1 := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 = 0
        · simp [hx1, hg]
        · have hx2 : x.2 ≤ m := by omega
          congr 1
          exact coeff_comp_eq_trunc hg hx2
      rw [hRHS, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_succ_X_mul, show g * (PowerSeries.C (PowerSeries.coeff k f) * g ^ k) =
          PowerSeries.C (PowerSeries.coeff k f) * g ^ (k + 1) by rw [pow_succ]; ring,
          PowerSeries.coeff_C_mul]

lemma coeff_zero_comp (f g : QSeries) :
    PowerSeries.coeff 0 (comp f g) = PowerSeries.coeff 0 f := by
  simp [coeff_comp]

/-- Action of `Dv = L⁻¹ * theta` on `comp f v` when `theta v = L * v`. -/
lemma Dv_comp {L v : QSeries} (hL0 : PowerSeries.coeff 0 L ≠ 0)
    (hv0 : PowerSeries.coeff 0 v = 0) (htv : theta v = L * v) (f : QSeries) :
    L⁻¹ * theta (comp f v) = comp (theta f) v := by
  rw [theta_comp f v hv0, htv]
  have h1 : comp (pderiv f) v * (L * v) = L * (v * comp (pderiv f) v) := by ring
  rw [h1, ← mul_assoc, inv_mul_eq_one_of_coeff_zero hL0, one_mul,
      ← comp_X_mul (pderiv f) v hv0, ← theta_eq_X_mul_pderiv]

/-- Leading-order behavior of `Dv = L⁻¹ * theta` when `coeff 0 L = 1`. -/
lemma Dv_vanish_and_leading {L f : QSeries} (hL0 : PowerSeries.coeff 0 L = 1)
    {n : ℕ} (hf : ∀ k < n, PowerSeries.coeff k f = 0) :
    (∀ k < n, PowerSeries.coeff k (L⁻¹ * theta f) = 0) ∧
      PowerSeries.coeff n (L⁻¹ * theta f) = (n : ℚ) * PowerSeries.coeff n f := by
  have hLne : PowerSeries.coeff 0 L ≠ 0 := by rw [hL0]; norm_num
  have hmul : L * (L⁻¹ * theta f) = theta f := by
    rw [← mul_assoc, mul_inv_eq_one_of_coeff_zero hLne, one_mul]
  have hvan : ∀ k < n, PowerSeries.coeff k (L⁻¹ * theta f) = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hc := congrArg (PowerSeries.coeff k) hmul
      rw [PowerSeries.coeff_mul, coeff_theta, hf k hk, mul_zero] at hc
      have hmem : (0, k) ∈ Finset.antidiagonal k := by rw [Finset.mem_antidiagonal, zero_add]
      rw [← Finset.add_sum_erase _ _ hmem, hL0, one_mul] at hc
      have hsum0 : ∑ x ∈ (Finset.antidiagonal k).erase (0, k),
          PowerSeries.coeff x.1 L * PowerSeries.coeff x.2 (L⁻¹ * theta f) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : x ≠ (0, k) := (Finset.mem_erase.mp hx).1
        have hxy : x.1 + x.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hx2 : x.2 < k := by
          by_contra hge
          have h2 : x.2 = k := by omega
          have h1 : x.1 = 0 := by omega
          exact hne (Prod.ext h1 h2)
        rw [ih x.2 hx2 (lt_trans hx2 hk), mul_zero]
      rw [hsum0, add_zero] at hc
      exact hc
  refine ⟨hvan, ?_⟩
  have hc := congrArg (PowerSeries.coeff n) hmul
  rw [PowerSeries.coeff_mul, coeff_theta] at hc
  have hmem : (0, n) ∈ Finset.antidiagonal n := by rw [Finset.mem_antidiagonal, zero_add]
  rw [← Finset.add_sum_erase _ _ hmem, hL0, one_mul] at hc
  have hsum0 : ∑ x ∈ (Finset.antidiagonal n).erase (0, n),
      PowerSeries.coeff x.1 L * PowerSeries.coeff x.2 (L⁻¹ * theta f) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hne : x ≠ (0, n) := (Finset.mem_erase.mp hx).1
    have hxy : x.1 + x.2 = n := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
    have hx2 : x.2 < n := by
      by_contra hge
      have h2 : x.2 = n := by omega
      have h1 : x.1 = 0 := by omega
      exact hne (Prod.ext h1 h2)
    rw [hvan x.2 hx2, mul_zero]
  rw [hsum0, add_zero] at hc
  exact hc

/-- 3rd-order Picard–Fuchs ODE uniqueness: if `PF(f) = 0` and `coeff 0 f = 0`, then `f = 0`. -/
lemma ode3_unique {L v f : QSeries}
    (hL0 : PowerSeries.coeff 0 L = 1) (hv0 : PowerSeries.coeff 0 v = 0)
    (hf0 : PowerSeries.coeff 0 f = 0)
    (hpf : (1 - 256 * v) * (L⁻¹ * theta (L⁻¹ * theta (L⁻¹ * theta f))) -
           384 * v * (L⁻¹ * theta (L⁻¹ * theta f)) -
           176 * v * (L⁻¹ * theta f) - 24 * v * f = 0) : f = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hf0
    | succ m =>
      set f1 := L⁻¹ * theta f
      set f2 := L⁻¹ * theta f1
      set f3 := L⁻¹ * theta f2
      have ⟨h1v, h1n⟩ := Dv_vanish_and_leading hL0 ih
      have ⟨h2v, h2n⟩ := Dv_vanish_and_leading hL0 h1v
      have ⟨h3v, h3n⟩ := Dv_vanish_and_leading hL0 h2v
      have hpf' : f3 - (PowerSeries.C (256 : ℚ) * (v * f3) + PowerSeries.C (384 : ℚ) * (v * f2) +
          PowerSeries.C (176 : ℚ) * (v * f1) + PowerSeries.C (24 : ℚ) * (v * f)) = 0 := by
        simp only [map_ofNat]
        linear_combination hpf
      have hc := congrArg (PowerSeries.coeff (m + 1)) hpf'
      simp only [map_sub, map_add, PowerSeries.coeff_C_mul, map_zero] at hc
      rw [coeff_mul_eq_zero_of_lt hv0 h3v, coeff_mul_eq_zero_of_lt hv0 h2v,
          coeff_mul_eq_zero_of_lt hv0 h1v, coeff_mul_eq_zero_of_lt hv0 ih] at hc
      simp only [mul_zero, add_zero, sub_zero] at hc
      rw [h3n, h2n, h1n] at hc
      have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hcube : ((m + 1 : ℕ) : ℚ) ^ 3 * PowerSeries.coeff (m + 1) f = 0 := by
        linear_combination hc
      exact (mul_eq_zero.mp hcube).resolve_left (pow_ne_zero 3 hm0)

/-- Recurrence for `c_n = (4n)! / (n!)^4`. -/
lemma cCoeff_succ (n : ℕ) :
    (n + 1) ^ 3 * cCoeff (n + 1) = (256 * n ^ 3 + 384 * n ^ 2 + 176 * n + 24) * cCoeff n := by
  have hL : (n + 1) ^ 3 * cCoeff (n + 1) * (n + 1).factorial ^ 4 =
      (n + 1) ^ 3 * (4 * (n + 1)).factorial := by
    calc (n + 1) ^ 3 * cCoeff (n + 1) * (n + 1).factorial ^ 4
        = (n + 1) ^ 3 * (cCoeff (n + 1) * (n + 1).factorial ^ 4) := by ring
      _ = (n + 1) ^ 3 * (4 * (n + 1)).factorial := by rw [cCoeff_mul_factorial_pow_four]
  have h4fact : (4 * (n + 1)).factorial =
      (4 * n + 4) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) * (4 * n).factorial := by
    have : 4 * (n + 1) = (4 * n + 3) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hR : (256 * n ^ 3 + 384 * n ^ 2 + 176 * n + 24) * cCoeff n * (n + 1).factorial ^ 4 =
      (n + 1) ^ 3 * (4 * (n + 1)).factorial := by
    rw [Nat.factorial_succ, mul_pow, h4fact, ← cCoeff_mul_factorial_pow_four n]
    ring
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.factorial_pos (n + 1)) 4) (hL.trans hR.symm)

/-- The hypergeometric series `ySeries` satisfies the 3rd-order Picard–Fuchs ODE in `X`. -/
lemma pf_ySeries :
    (1 - 256 * (PowerSeries.X : QSeries)) * theta (theta (theta ySeries)) -
    384 * PowerSeries.X * theta (theta ySeries) -
    176 * PowerSeries.X * theta ySeries - 24 * PowerSeries.X * ySeries = 0 := by
  have hrewrite :
      (1 - 256 * (PowerSeries.X : QSeries)) * theta (theta (theta ySeries)) -
      384 * PowerSeries.X * theta (theta ySeries) -
      176 * PowerSeries.X * theta ySeries - 24 * PowerSeries.X * ySeries =
      theta (theta (theta ySeries)) -
      PowerSeries.X * (PowerSeries.C (256 : ℚ) * theta (theta (theta ySeries)) +
        PowerSeries.C (384 : ℚ) * theta (theta ySeries) +
        PowerSeries.C (176 : ℚ) * theta ySeries +
        PowerSeries.C (24 : ℚ) * ySeries) := by
    simp only [map_ofNat]; ring
  rw [hrewrite]
  ext k
  rw [map_sub, map_zero]
  cases k with
  | zero =>
      rw [coeff_theta, Nat.cast_zero, zero_mul, coeff_zero_mul,
          PowerSeries.coeff_X, if_neg (by omega), zero_mul, sub_zero]
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [coeff_theta, map_add, PowerSeries.coeff_C_mul, ySeries, PowerSeries.coeff_mk]
      have hrec : ((n + 1 : ℕ) : ℚ) ^ 3 * (cCoeff (n + 1) : ℚ) =
          (256 * (n : ℚ) ^ 3 + 384 * (n : ℚ) ^ 2 + 176 * (n : ℚ) + 24) * (cCoeff n : ℚ) := by
        exact_mod_cast cCoeff_succ n
      linear_combination hrec

lemma pf_comp_ySeries {L v : QSeries}
    (hL0 : PowerSeries.coeff 0 L ≠ 0) (hv0 : PowerSeries.coeff 0 v = 0)
    (htv : theta v = L * v) :
    (1 - 256 * v) * (L⁻¹ * theta (L⁻¹ * theta (L⁻¹ * theta (comp ySeries v)))) -
    384 * v * (L⁻¹ * theta (L⁻¹ * theta (comp ySeries v))) -
    176 * v * (L⁻¹ * theta (comp ySeries v)) - 24 * v * comp ySeries v = 0 := by
  rw [Dv_comp hL0 hv0 htv, Dv_comp hL0 hv0 htv, Dv_comp hL0 hv0 htv]
  have h0 : comp 0 v = 0 := by ext n; simp [coeff_comp]
  rw [← h0, ← pf_ySeries]
  have h1 : (1 - 256 * (PowerSeries.X : QSeries)) * theta (theta (theta ySeries)) -
      384 * PowerSeries.X * theta (theta ySeries) -
      176 * PowerSeries.X * theta ySeries - 24 * PowerSeries.X * ySeries =
      theta (theta (theta ySeries)) -
      (PowerSeries.C (256 : ℚ) * (PowerSeries.X * theta (theta (theta ySeries))) +
       PowerSeries.C (384 : ℚ) * (PowerSeries.X * theta (theta ySeries)) +
       PowerSeries.C (176 : ℚ) * (PowerSeries.X * theta ySeries) +
       PowerSeries.C (24 : ℚ) * (PowerSeries.X * ySeries)) := by
    simp only [map_ofNat]; ring
  rw [h1, comp_sub, comp_add, comp_add, comp_add,
      comp_C_mul, comp_C_mul, comp_C_mul, comp_C_mul,
      comp_X_mul _ _ hv0, comp_X_mul _ _ hv0, comp_X_mul _ _ hv0, comp_X_mul _ _ hv0]
  simp only [map_ofNat]
  ring

/-- Helper derivation `D12 f = 12 * theta f` for denominator-free Picard–Fuchs verification. -/
noncomputable def D12 (f : QSeries) : QSeries := 12 * theta f

lemma D12_add (f g : QSeries) : D12 (f + g) = D12 f + D12 g := by
  dsimp only [D12]; rw [theta_add]; ring

lemma D12_sub (f g : QSeries) : D12 (f - g) = D12 f - D12 g := by
  dsimp only [D12]; rw [theta_sub]; ring

lemma D12_mul (f g : QSeries) : D12 (f * g) = D12 f * g + f * D12 g := by
  dsimp only [D12]; rw [theta_mul]; ring

lemma D12_ofNat (n : ℕ) [n.AtLeastTwo] : D12 (no_index (OfNat.ofNat n) : QSeries) = 0 := by
  dsimp only [D12]
  have h : (OfNat.ofNat n : QSeries) = PowerSeries.C (OfNat.ofNat n : ℚ) := by rw [map_ofNat]
  rw [h, theta_C, mul_zero]

lemma D12_one : D12 1 = 0 := by
  dsimp only [D12]; rw [theta_one, mul_zero]

lemma D12_ofNat_mul (n : ℕ) [n.AtLeastTwo] (f : QSeries) :
    D12 ((OfNat.ofNat n : QSeries) * f) = (OfNat.ofNat n : QSeries) * D12 f := by
  rw [D12_mul, D12_ofNat, zero_mul, zero_add]

lemma D12_neg (f : QSeries) : D12 (-f) = -D12 f := by
  dsimp only [D12]; rw [theta_neg]; ring

lemma D12_pow (f : QSeries) (k : ℕ) : D12 (f ^ k) = (k : QSeries) * f ^ (k - 1) * D12 f := by
  dsimp only [D12]
  rw [theta_pow']
  have hk : (k : QSeries) = PowerSeries.C (k : ℚ) := by simp
  rw [hk]; ring

/-- Parts 3 & 4 combined: from the 3 ODEs and `theta t = t * phiZero`, derive both
    the Hauptmodul relation and `phiZero = ySeries ∘ v`. -/
theorem identities_of_ode_system
    (ht0 : PowerSeries.coeff 0 hauptmodul = 0)
    (ht1 : PowerSeries.coeff 1 hauptmodul = 1)
    (htheta_t : theta hauptmodul = hauptmodul * phiZero)
    (hEqA : 12 * theta eisensteinTwo = eisensteinTwo ^ 2 - eisensteinFour)
    (hEqB : 6 * theta phiZero = eisensteinTwo * phiZero - 2 * phiZero ^ 2 + eisensteinFour)
    (hEqC : 3 * theta eisensteinFour =
        eisensteinTwo * eisensteinFour + 3 * phiZero * eisensteinFour - 4 * phiZero ^ 3) :
    eisensteinFour * (1 + 64 * hauptmodul) = phiZero ^ 2 * (1 + 256 * hauptmodul) ∧
      phiZero = comp ySeries (hauptmodul * (1 + 64 * hauptmodul)⁻¹ ^ 2) := by
  set E2 := eisensteinTwo
  set P := phiZero
  set E4 := eisensteinFour
  set t := hauptmodul
  -- Part 3: Identify t = (E4 - P^2) * (64 * (4*P^2 - E4))⁻¹
  set N1 := E4 - P ^ 2
  set D1 := 4 * P ^ 2 - E4
  have hP0 : PowerSeries.coeff 0 P = 1 := coeff_zero_phiZero
  have hP1 : PowerSeries.coeff 1 P = 24 := coeff_one_phiZero
  have hE4_0 : PowerSeries.coeff 0 E4 = 1 := coeff_zero_eisensteinFour
  have hE4_1 : PowerSeries.coeff 1 E4 = 240 := coeff_one_eisensteinFour
  have hP2_0 : PowerSeries.coeff 0 (P ^ 2) = 1 := by
    rw [sq, coeff_zero_mul, hP0, mul_one]
  have hP2_1 : PowerSeries.coeff 1 (P ^ 2) = 48 := by
    rw [sq, PowerSeries.coeff_mul]
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [h1]
    simp [hP0, hP1]
    norm_num
  have hN1_0 : PowerSeries.coeff 0 N1 = 0 := by
    dsimp only [N1]; rw [map_sub, hE4_0, hP2_0, sub_self]
  have hN1_1 : PowerSeries.coeff 1 N1 = 192 := by
    dsimp only [N1]; rw [map_sub, hE4_1, hP2_1]; norm_num
  have hD1_0 : PowerSeries.coeff 0 D1 = 3 := by
    dsimp only [D1]
    rw [map_sub, show (4 : QSeries) * P ^ 2 = PowerSeries.C (4 : ℚ) * P ^ 2 by rw [map_ofNat],
        PowerSeries.coeff_C_mul, hP2_0, hE4_0]
    norm_num
  have h64D1_0 : PowerSeries.coeff 0 (64 * D1) = 192 := by
    rw [show (64 : QSeries) * D1 = PowerSeries.C (64 : ℚ) * D1 by rw [map_ofNat],
        PowerSeries.coeff_C_mul, hD1_0]
    norm_num
  have h64D1_ne : PowerSeries.coeff 0 (64 * D1) ≠ 0 := by rw [h64D1_0]; norm_num
  set T := N1 * (64 * D1)⁻¹
  have h64D1_T : 64 * D1 * T = N1 := by
    dsimp only [T]
    calc 64 * D1 * (N1 * (64 * D1)⁻¹) = N1 * ((64 * D1) * (64 * D1)⁻¹) := by ring
      _ = N1 * 1 := by rw [mul_inv_eq_one_of_coeff_zero h64D1_ne]
      _ = N1 := mul_one _
  have hthN1 : 3 * theta N1 = (E2 + 2 * P) * N1 := by
    dsimp only [N1]
    rw [theta_sub, sq, theta_mul]
    linear_combination hEqC - P * hEqB
  have hthD1 : 3 * theta D1 = (E2 - P) * D1 := by
    dsimp only [D1]
    rw [theta_sub, show (4 : QSeries) * P ^ 2 = PowerSeries.C (4 : ℚ) * (P * P) by rw [sq, map_ofNat],
        theta_C_mul, theta_mul, map_ofNat]
    linear_combination 4 * P * hEqB - hEqC
  have hthT : theta T = T * P := by
    have h1 : 3 * theta (64 * D1 * T) = 3 * theta N1 := by rw [h64D1_T]
    rw [theta_mul, show (64 : QSeries) * D1 = PowerSeries.C (64 : ℚ) * D1 by rw [map_ofNat],
        theta_C_mul, map_ofNat] at h1
    have h2 : (64 * D1) * (3 * (theta T - T * P)) = 0 := by
      linear_combination h1 - 64 * T * hthD1 + hthN1 - (E2 + 2 * P) * h64D1_T
    have h3 : 3 * (theta T - T * P) = 0 := by
      calc 3 * (theta T - T * P)
          = ((64 * D1)⁻¹ * (64 * D1)) * (3 * (theta T - T * P)) := by
              rw [inv_mul_eq_one_of_coeff_zero h64D1_ne, one_mul]
        _ = (64 * D1)⁻¹ * ((64 * D1) * (3 * (theta T - T * P))) := by ring
        _ = 0 := by rw [h2, mul_zero]
    have h4 : PowerSeries.C (3 : ℚ)⁻¹ * (3 * (theta T - T * P)) = 0 := by rw [h3, mul_zero]
    have hC3 : PowerSeries.C (3 : ℚ)⁻¹ * (3 : QSeries) = 1 := by
      rw [show (3 : QSeries) = PowerSeries.C (3 : ℚ) by rw [map_ofNat],
          ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    have h5 : theta T - T * P = 0 := by
      calc theta T - T * P = (PowerSeries.C (3 : ℚ)⁻¹ * 3) * (theta T - T * P) := by rw [hC3, one_mul]
        _ = PowerSeries.C (3 : ℚ)⁻¹ * (3 * (theta T - T * P)) := by ring
        _ = 0 := h4
    exact sub_eq_zero.mp h5
  have hT0 : PowerSeries.coeff 0 T = 0 := by
    dsimp only [T]; rw [coeff_zero_mul, hN1_0, zero_mul]
  have hT1 : PowerSeries.coeff 1 T = 1 := by
    have hc := congrArg (PowerSeries.coeff 1) h64D1_T
    rw [PowerSeries.coeff_mul] at hc
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [h1] at hc
    simp only [Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), h64D1_0, hT0, mul_zero, add_zero, hN1_1] at hc
    linarith
  have hT_eq_t : T = t := by
    have hdiff : T - t = 0 := by
      refine ode1_unique ?_ ?_ ?_
      · rw [theta_sub, hthT, htheta_t]; ring
      · rw [map_sub, hT0, ht0, sub_zero]
      · rw [map_sub, hT1, ht1, sub_self]
    exact sub_eq_zero.mp hdiff
  have hE4_rel : E4 * (1 + 64 * t) = P ^ 2 * (1 + 256 * t) := by
    have hrel : 64 * D1 * t = N1 := by rwa [hT_eq_t] at h64D1_T
    dsimp only [N1, D1] at hrel
    linear_combination -hrel
  refine ⟨hE4_rel, ?_⟩
  -- Part 4: Picard–Fuchs 3rd-order ODE for P = phiZero and uniqueness
  set invD : QSeries := (1 + 64 * t)⁻¹
  have hD0 : PowerSeries.coeff 0 (1 + 64 * t) = 1 := by
    rw [map_add, PowerSeries.coeff_one, if_pos rfl, coeff_zero_mul, ht0, mul_zero, add_zero]
  have hD_inv : (1 + 64 * t) * invD = 1 :=
    mul_inv_eq_one_of_coeff_zero (by rw [hD0]; norm_num)
  set v : QSeries := t * invD ^ 2
  have hv0 : PowerSeries.coeff 0 v = 0 := by
    dsimp only [v]; rw [coeff_zero_mul, ht0, zero_mul]
  set M : QSeries := 5 * P ^ 2 - 2 * E4
  have hM0 : PowerSeries.coeff 0 M = 3 := by
    dsimp only [M]
    rw [map_sub,
        show (5 : QSeries) * P ^ 2 = PowerSeries.C (5 : ℚ) * P ^ 2 by rw [map_ofNat],
        show (2 : QSeries) * E4 = PowerSeries.C (2 : ℚ) * E4 by rw [map_ofNat],
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hP2_0, hE4_0]
    norm_num
  have h3P0 : PowerSeries.coeff 0 (3 * P) = 3 := by
    rw [show (3 : QSeries) * P = PowerSeries.C (3 : ℚ) * P by rw [map_ofNat],
        PowerSeries.coeff_C_mul, hP0]
    norm_num
  have h3P_ne : PowerSeries.coeff 0 (3 * P) ≠ 0 := by rw [h3P0]; norm_num
  set L : QSeries := M * (3 * P)⁻¹
  have hL_mul : 3 * P * L = M := by
    dsimp only [L]
    calc 3 * P * (M * (3 * P)⁻¹) = M * ((3 * P) * (3 * P)⁻¹) := by ring
      _ = M * 1 := by rw [mul_inv_eq_one_of_coeff_zero h3P_ne]
      _ = M := mul_one _
  have hL0 : PowerSeries.coeff 0 L = 1 := by
    have hc := congrArg (PowerSeries.coeff 0) hL_mul
    rw [coeff_zero_mul, h3P0, hM0] at hc
    linarith
  have hL_ne : PowerSeries.coeff 0 L ≠ 0 := by rw [hL0]; norm_num
  -- Verify theta v = L * v
  have htv : theta v = L * v := by
    have hth_invD : theta invD = -(64 * t * P * invD ^ 2) := by
      dsimp only [invD]
      rw [theta_inv (by rw [hD0]; norm_num), theta_add, theta_one, zero_add,
          show (64 : QSeries) * t = PowerSeries.C (64 : ℚ) * t by rw [map_ofNat],
          theta_C_mul, htheta_t, map_ofNat]
      ring
    have hth_v1 : theta v = (1 - 64 * t) * invD * P * v := by
      dsimp only [v]
      rw [theta_mul, htheta_t, sq, theta_mul, hth_invD]
      have h1 : t * P * (invD * invD) = t * P * ((1 + 64 * t) * invD) * invD ^ 2 := by
        rw [hD_inv]; ring
      linear_combination h1
    have hL_eq : L = (1 - 64 * t) * invD * P := by
      have hmul_eq : (3 * P * (1 + 64 * t)) * L = (3 * P * (1 + 64 * t)) * ((1 - 64 * t) * invD * P) := by
        have hLHS : (3 * P * (1 + 64 * t)) * L = M * (1 + 64 * t) := by
          linear_combination (1 + 64 * t) * hL_mul
        have hRHS : (3 * P * (1 + 64 * t)) * ((1 - 64 * t) * invD * P) = 3 * P ^ 2 * (1 - 64 * t) := by
          calc (3 * P * (1 + 64 * t)) * ((1 - 64 * t) * invD * P)
              = 3 * P ^ 2 * (1 - 64 * t) * ((1 + 64 * t) * invD) := by ring
            _ = 3 * P ^ 2 * (1 - 64 * t) * 1 := by rw [hD_inv]
            _ = 3 * P ^ 2 * (1 - 64 * t) := mul_one _
        rw [hLHS, hRHS]
        dsimp only [M]
        linear_combination -2 * hE4_rel
      have hfac : PowerSeries.coeff 0 (3 * P * (1 + 64 * t)) ≠ 0 := by
        rw [coeff_zero_mul, h3P0, hD0]; norm_num
      calc L = ((3 * P * (1 + 64 * t))⁻¹ * (3 * P * (1 + 64 * t))) * L := by
            rw [inv_mul_eq_one_of_coeff_zero hfac, one_mul]
        _ = (3 * P * (1 + 64 * t))⁻¹ * ((3 * P * (1 + 64 * t)) * L) := by ring
        _ = (3 * P * (1 + 64 * t))⁻¹ * ((3 * P * (1 + 64 * t)) * ((1 - 64 * t) * invD * P)) := by
            rw [hmul_eq]
        _ = ((3 * P * (1 + 64 * t))⁻¹ * (3 * P * (1 + 64 * t))) * ((1 - 64 * t) * invD * P) := by ring
        _ = (1 - 64 * t) * invD * P := by rw [inv_mul_eq_one_of_coeff_zero hfac, one_mul]
    rw [hth_v1, ← hL_eq]
  -- Verify 576 * P^4 * v = N1 * D1
  have hv_alg : 576 * P ^ 4 * v = N1 * D1 := by
    have hD1_eq : 3 * P ^ 2 * invD = D1 := by
      have h1 : D1 * (1 + 64 * t) = 3 * P ^ 2 := by
        dsimp only [D1]; linear_combination -hE4_rel
      calc 3 * P ^ 2 * invD = (D1 * (1 + 64 * t)) * invD := by rw [h1]
        _ = D1 * ((1 + 64 * t) * invD) := by ring
        _ = D1 * 1 := by rw [hD_inv]
        _ = D1 := mul_one _
    have ht_rel : 64 * D1 * t = N1 := by rwa [hT_eq_t] at h64D1_T
    dsimp only [v]
    calc 576 * P ^ 4 * (t * invD ^ 2)
        = 64 * (3 * P ^ 2 * invD) ^ 2 * t := by ring
      _ = 64 * D1 ^ 2 * t := by rw [hD1_eq]
      _ = D1 * (64 * D1 * t) := by ring
      _ = D1 * N1 := by rw [ht_rel]
      _ = N1 * D1 := mul_comm _ _
  -- Verify PF(P) = 0 via denominator-free integer polynomial identity using D12 = 12 * theta
  have hD12_E2 : D12 E2 = E2 ^ 2 - E4 := hEqA
  have hD12_P : D12 P = 2 * E2 * P - 4 * P ^ 2 + 2 * E4 := by
    dsimp only [D12]; linear_combination 2 * hEqB
  have hD12_E4 : D12 E4 = 4 * E2 * E4 + 12 * P * E4 - 16 * P ^ 3 := by
    dsimp only [D12]; linear_combination 4 * hEqC
  have h4M_Dv : ∀ f : QSeries, 4 * M * (L⁻¹ * theta f) = P * D12 f := by
    intro f
    dsimp only [D12]
    calc 4 * M * (L⁻¹ * theta f)
        = 4 * (3 * P * L) * (L⁻¹ * theta f) := by rw [hL_mul]
      _ = 12 * P * ((L * L⁻¹) * theta f) := by ring
      _ = 12 * P * (1 * theta f) := by rw [mul_inv_eq_one_of_coeff_zero hL_ne]
      _ = P * (12 * theta f) := by ring
  set P1 := L⁻¹ * theta P
  set P2 := L⁻¹ * theta P1
  set P3 := L⁻¹ * theta P2
  set dM := -4 * P * E4 - 8 * P ^ 3 - 8 * E2 * E4 + 20 * E2 * P ^ 2
  have hD12_M : D12 M = dM := by
    dsimp only [M, dM]
    simp only [D12_sub, D12_mul, D12_pow, D12_ofNat, hD12_P, hD12_E4]
    norm_num; ring
  set R1 := 2 * E2 * P ^ 2 - 4 * P ^ 3 + 2 * P * E4
  have hR1 : 4 * M * P1 = R1 := by
    rw [h4M_Dv P, hD12_P]
    dsimp only [R1]; ring
  set dR1 := 4 * E4 ^ 2 - 10 * P ^ 2 * E4 + 16 * P ^ 4 +
      20 * E2 * P * E4 - 40 * E2 * P ^ 3 + 10 * E2 ^ 2 * P ^ 2
  have hD12_R1 : D12 R1 = dR1 := by
    dsimp only [R1, dR1]
    simp only [D12_add, D12_sub, D12_mul, D12_pow, D12_ofNat, hD12_E2, hD12_P, hD12_E4]
    norm_num; ring
  set R2 := -32 * P * E4 ^ 3 + 192 * P ^ 3 * E4 ^ 2 - 328 * P ^ 5 * E4 + 192 * P ^ 7 -
      96 * E2 * P ^ 2 * E4 ^ 2 + 464 * E2 * P ^ 4 * E4 - 416 * E2 * P ^ 6 -
      16 * E2 ^ 2 * P ^ 3 * E4 + 40 * E2 ^ 2 * P ^ 5
  have hR2 : 64 * M ^ 3 * P2 = R2 := by
    have h1 : D12 (4 * M * P1) = D12 R1 := by rw [hR1]
    rw [D12_mul, D12_mul, D12_ofNat, zero_mul, zero_add] at h1
    have h2 : 4 * P * M * D12 R1 - 4 * P * D12 M * (4 * M * P1) = 16 * M ^ 2 * (P * D12 P1) := by
      linear_combination -4 * P * M * h1
    rw [hR1, hD12_M, hD12_R1, ← h4M_Dv P1] at h2
    have hR2_def : 4 * P * M * dR1 - 4 * P * dM * R1 = R2 := by
      dsimp only [M, dM, R1, dR1, R2]; ring
    linear_combination hR2_def - h2
  set dR2 := -64 * E4 ^ 4 + 224 * P ^ 2 * E4 ^ 3 + 96 * P ^ 4 * E4 ^ 2 - 416 * P ^ 6 * E4 -
      128 * P ^ 8 - 832 * E2 * P * E4 ^ 3 + 4896 * E2 * P ^ 3 * E4 ^ 2 -
      8448 * E2 * P ^ 5 * E4 + 5248 * E2 * P ^ 7 - 1344 * E2 ^ 2 * P ^ 2 * E4 ^ 2 +
      6432 * E2 ^ 2 * P ^ 4 * E4 - 5952 * E2 ^ 2 * P ^ 6 - 192 * E2 ^ 3 * P ^ 3 * E4 +
      480 * E2 ^ 3 * P ^ 5
  have hD12_R2 : D12 R2 = dR2 := by
    dsimp only [R2, dR2]
    simp only [D12_add, D12_sub, D12_neg, D12_mul, D12_pow, D12_ofNat,
               hD12_E2, hD12_P, hD12_E4]
    norm_num; ring
  set R3 := 128 * P * E4 ^ 5 - 1152 * P ^ 3 * E4 ^ 4 + 2464 * P ^ 5 * E4 ^ 3 +
      1984 * P ^ 7 * E4 ^ 2 - 7392 * P ^ 9 * E4 + 3968 * P ^ 11 +
      896 * E2 * P ^ 2 * E4 ^ 4 - 8576 * E2 * P ^ 4 * E4 ^ 3 + 25248 * E2 * P ^ 6 * E4 ^ 2 -
      22304 * E2 * P ^ 8 * E4 + 4736 * E2 * P ^ 10 + 384 * E2 ^ 2 * P ^ 3 * E4 ^ 3 -
      2880 * E2 ^ 2 * P ^ 5 * E4 ^ 2 + 6336 * E2 ^ 2 * P ^ 7 * E4 - 3840 * E2 ^ 2 * P ^ 9
  have hR3 : 256 * M ^ 5 * P3 = R3 := by
    have h1 : D12 (64 * M ^ 3 * P2) = D12 R2 := by rw [hR2]
    rw [D12_mul, D12_mul, D12_ofNat, zero_mul, zero_add, D12_pow] at h1
    have hpow2 : (3 : ℕ) - 1 = 2 := rfl
    rw [hpow2] at h1
    have h2 : P * M * D12 R2 - 3 * P * D12 M * (64 * M ^ 3 * P2) = 64 * M ^ 4 * (P * D12 P2) := by
      have h3c : ((3 : ℕ) : QSeries) = 3 := by simp
      rw [h3c] at h1
      linear_combination -P * M * h1
    rw [hR2, hD12_M, hD12_R2, ← h4M_Dv P2] at h2
    have hR3_def : P * M * dR2 - 3 * P * dM * R2 = R3 := by
      dsimp only [M, dM, R2, dR2, R3]; ring
    linear_combination hR3_def - h2
  have hPF_P : (1 - 256 * v) * P3 - 384 * v * P2 - 176 * v * P1 - 24 * v * P = 0 := by
    set S : QSeries := (576 * P ^ 4) * (256 * M ^ 5)
    have hS_mul : S * ((1 - 256 * v) * P3 - 384 * v * P2 - 176 * v * P1 - 24 * v * P) = 0 := by
      have hpoly : (576 * P ^ 4 - 256 * (N1 * D1)) * R3 -
          1536 * (N1 * D1) * M ^ 2 * R2 -
          11264 * (N1 * D1) * M ^ 4 * R1 -
          6144 * (N1 * D1) * M ^ 5 * P = 0 := by
        dsimp only [N1, D1, M, R1, R2, R3]; ring
      dsimp only [S]
      linear_combination hpoly + (576 * P ^ 4 - 256 * (N1 * D1)) * hR3 -
        1536 * (N1 * D1) * M ^ 2 * hR2 - 11264 * (N1 * D1) * M ^ 4 * hR1 -
        (256 * (256 * M ^ 5 * P3) + 1536 * M ^ 2 * (64 * M ^ 3 * P2) +
         11264 * M ^ 4 * (4 * M * P1) + 6144 * M ^ 5 * P) * hv_alg
    have hS0 : PowerSeries.coeff 0 S ≠ 0 := by
      dsimp only [S]
      have hpow0 : ∀ (f : QSeries) (k : ℕ), PowerSeries.coeff 0 (f ^ k) = (PowerSeries.coeff 0 f) ^ k := by
        intro f k; induction k with
        | zero => simp [PowerSeries.coeff_one]
        | succ k ih => rw [pow_succ, coeff_zero_mul, ih, pow_succ]
      rw [coeff_zero_mul,
          show (576 : QSeries) * P ^ 4 = PowerSeries.C (576 : ℚ) * P ^ 4 by rw [map_ofNat],
          show (256 : QSeries) * M ^ 5 = PowerSeries.C (256 : ℚ) * M ^ 5 by rw [map_ofNat],
          PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hpow0, hpow0, hP0, hM0]
      norm_num
    calc (1 - 256 * v) * P3 - 384 * v * P2 - 176 * v * P1 - 24 * v * P
        = (S⁻¹ * S) * ((1 - 256 * v) * P3 - 384 * v * P2 - 176 * v * P1 - 24 * v * P) := by
            rw [inv_mul_eq_one_of_coeff_zero hS0, one_mul]
      _ = S⁻¹ * (S * ((1 - 256 * v) * P3 - 384 * v * P2 - 176 * v * P1 - 24 * v * P)) := by ring
      _ = 0 := by rw [hS_mul, mul_zero]
  have hPF_Y : (1 - 256 * v) * (L⁻¹ * theta (L⁻¹ * theta (L⁻¹ * theta (comp ySeries v)))) -
      384 * v * (L⁻¹ * theta (L⁻¹ * theta (comp ySeries v))) -
      176 * v * (L⁻¹ * theta (comp ySeries v)) - 24 * v * comp ySeries v = 0 :=
    pf_comp_ySeries hL_ne hv0 htv
  have hdiff_zero : P - comp ySeries v = 0 := by
    refine ode3_unique hL0 hv0 ?_ ?_
    · rw [map_sub, hP0, coeff_zero_comp]
      simp [ySeries, cCoeff]
    · have hlin : ∀ f g : QSeries, L⁻¹ * theta (f - g) = L⁻¹ * theta f - L⁻¹ * theta g := by
        intro f g; rw [theta_sub]; ring
      rw [hlin, hlin, hlin]
      dsimp only [P1, P2, P3] at hPF_P
      linear_combination hPF_P - hPF_Y
  exact sub_eq_zero.mp hdiff_zero

/-! ### Part 2: Logarithmic Derivative of `hauptmodul` (`theta hauptmodul = hauptmodul * phiZero`) -/

/-- Finite truncation of the eta-quotient product defining `hauptmodul`. -/
noncomputable def hauptTrunc (N : ℕ) : QSeries :=
  (PowerSeries.X : QSeries) * ∏ m ∈ Finset.range N, (1 + (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24

lemma coeff_mul_X_pow (f : QSeries) (d n : ℕ) :
    PowerSeries.coeff n (f * (PowerSeries.X : QSeries) ^ d) =
      if d ≤ n then PowerSeries.coeff (n - d) f else 0 := by
  rw [PowerSeries.coeff_mul]
  split_ifs with hdn
  · have hmem : (n - d, d) ∈ Finset.antidiagonal n := by
      rw [Finset.mem_antidiagonal]; omega
    rw [Finset.sum_eq_single (n - d, d)]
    · rw [PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
    · intro x hx hne
      have hxy : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
      have hx2 : x.2 ≠ d := by
        intro heq; apply hne; exact Prod.ext (by omega) heq
      rw [PowerSeries.coeff_X_pow, if_neg hx2, mul_zero]
    · intro hnot; exact absurd hmem hnot
  · refine Finset.sum_eq_zero fun x hx => ?_
    have hxy : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    have hx2 : x.2 ≠ d := by omega
    rw [PowerSeries.coeff_X_pow, if_neg hx2, mul_zero]

lemma coeff_mul_one_add_X_pow_of_lt (f : QSeries) {d n : ℕ} (h : n < d) :
    PowerSeries.coeff n (f * (1 + (PowerSeries.X : QSeries) ^ d)) = PowerSeries.coeff n f := by
  rw [mul_add, mul_one, map_add, coeff_mul_X_pow, if_neg (by omega), add_zero]

lemma coeff_mul_one_add_X_pow_pow_of_lt (f : QSeries) {d n : ℕ} (h : n < d) :
    ∀ e : ℕ, PowerSeries.coeff n (f * (1 + (PowerSeries.X : QSeries) ^ d) ^ e) = PowerSeries.coeff n f
  | 0 => by simp
  | e + 1 => by
      rw [pow_succ, ← mul_assoc, coeff_mul_one_add_X_pow_of_lt _ h,
          coeff_mul_one_add_X_pow_pow_of_lt f h e]

lemma coeff_hauptTrunc_eq {n N : ℕ} (h : n ≤ N) :
    PowerSeries.coeff n (hauptTrunc N) = PowerSeries.coeff n hauptmodul := by
  induction N, h using Nat.le_induction with
  | base => simp [hauptmodul, hauptTrunc]
  | succ k hk ih =>
      dsimp only [hauptTrunc]
      rw [Finset.prod_range_succ, ← mul_assoc]
      rw [coeff_mul_one_add_X_pow_pow_of_lt _ (by omega : n < k + 1)]
      exact ih

lemma coeff_zero_hauptmodul : PowerSeries.coeff 0 hauptmodul = 0 := by
  rw [← coeff_hauptTrunc_eq (le_refl 0)]
  simp [hauptTrunc, PowerSeries.coeff_X]

lemma coeff_one_hauptmodul : PowerSeries.coeff 1 hauptmodul = 1 := by
  rw [← coeff_hauptTrunc_eq (le_refl 1)]
  dsimp only [hauptTrunc]
  rw [Finset.prod_range_one, PowerSeries.coeff_succ_X_mul]
  have h0 : ∀ e : ℕ, PowerSeries.coeff 0 ((1 + (PowerSeries.X : QSeries) ^ 1) ^ e) = 1 := by
    intro e; induction e with
    | zero => simp [PowerSeries.coeff_one]
    | succ e ih =>
        rw [pow_succ, coeff_zero_mul, ih, one_mul, map_add, PowerSeries.coeff_one, if_pos rfl,
            pow_one, PowerSeries.coeff_X, if_neg (by omega), add_zero]
  exact h0 24

lemma theta_X_pow (d : ℕ) : theta ((PowerSeries.X : QSeries) ^ d) = PowerSeries.C (d : ℚ) * (PowerSeries.X : QSeries) ^ d := by
  ext n
  rw [coeff_theta, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with h
  · subst h; ring
  · simp

lemma theta_prod {ι : Type*} (s : Finset ι) (g : ι → QSeries)
    (hg : ∀ i ∈ s, PowerSeries.coeff 0 (g i) ≠ 0) :
    theta (∏ i ∈ s, g i) = (∏ i ∈ s, g i) * ∑ i ∈ s, theta (g i) * (g i)⁻¹ := by
  classical
  induction s using Finset.induction with
  | empty => simp [theta_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, theta_mul,
          ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
      have ha0 : PowerSeries.coeff 0 (g a) ≠ 0 := hg a (Finset.mem_insert_self _ _)
      have hinv : g a * (g a)⁻¹ = 1 := mul_inv_eq_one_of_coeff_zero ha0
      calc theta (g a) * ∏ i ∈ s, g i + g a * ((∏ i ∈ s, g i) * ∑ i ∈ s, theta (g i) * (g i)⁻¹)
          = (g a * (g a)⁻¹) * theta (g a) * ∏ i ∈ s, g i +
            g a * (∏ i ∈ s, g i) * ∑ i ∈ s, theta (g i) * (g i)⁻¹ := by rw [hinv]; ring
        _ = g a * (∏ i ∈ s, g i) * (theta (g a) * (g a)⁻¹ + ∑ i ∈ s, theta (g i) * (g i)⁻¹) := by ring

/-- Explicit geometric series inverse of `1 + X^d` for `d ≥ 1`. -/
noncomputable def invOneAddXPow (d : ℕ) : QSeries :=
  PowerSeries.mk fun k => if d ∣ k then (-1 : ℚ) ^ (k / d) else 0

lemma one_add_X_pow_inv_eq {d : ℕ} (hd : 0 < d) :
    (1 + (PowerSeries.X : QSeries) ^ d)⁻¹ = invOneAddXPow d := by
  have hc0 : PowerSeries.constantCoeff (1 + (PowerSeries.X : QSeries) ^ d) ≠ 0 := by
    rw [constantCoeff_eq_coeff_zero, map_add, PowerSeries.coeff_one, if_pos rfl,
        PowerSeries.coeff_X_pow, if_neg (by omega), add_zero]
    norm_num
  apply (PowerSeries.inv_eq_iff_mul_eq_one hc0).mpr
  ext k
  rw [mul_add, mul_one, map_add, coeff_mul_X_pow, PowerSeries.coeff_one]
  simp only [invOneAddXPow, PowerSeries.coeff_mk]
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_pos (dvd_zero d), if_neg (by omega), if_pos rfl]
    simp
  · rw [if_neg hk0]
    by_cases hdk : d ≤ k
    · rw [if_pos hdk]
      have hdvd_iff : d ∣ k - d ↔ d ∣ k := by
        constructor
        · rintro ⟨t, ht⟩; exact ⟨t + 1, by rw [mul_add, mul_one]; omega⟩
        · rintro ⟨t, ht⟩
          have ht1 : 1 ≤ t := by
            by_contra hlt
            have ht0 : t = 0 := by omega
            rw [ht0, mul_zero] at ht; omega
          exact ⟨t - 1, by rw [Nat.mul_sub_left_distrib, mul_one]; omega⟩
      by_cases hdiv : d ∣ k
      · rw [if_pos hdiv, if_pos (hdvd_iff.mpr hdiv)]
        have hq : k / d = (k - d) / d + 1 := by
          have : k = (k - d) + d := (Nat.sub_add_cancel hdk).symm
          conv_lhs => rw [this]
          rw [Nat.add_div_right _ hd]
        rw [hq, pow_succ]
        ring
      · rw [if_neg hdiv, if_neg (fun h => hdiv (hdvd_iff.mp h)), add_zero]
    · rw [if_neg hdk, add_zero]
      have hndiv : ¬ d ∣ k := by
        intro hdiv
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdiv
        omega
      rw [if_neg hndiv]

lemma coeff_X_pow_mul_inv_one_add_X_pow {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    PowerSeries.coeff n ((PowerSeries.X : QSeries) ^ d * (1 + (PowerSeries.X : QSeries) ^ d)⁻¹) =
      if d ∣ n then (-1 : ℚ) ^ (n / d - 1) else 0 := by
  rw [mul_comm, one_add_X_pow_inv_eq hd, coeff_mul_X_pow]
  simp only [invOneAddXPow, PowerSeries.coeff_mk]
  by_cases hdn : d ≤ n
  · rw [if_pos hdn]
    have hdvd_iff : d ∣ n - d ↔ d ∣ n := by
      constructor
      · rintro ⟨t, ht⟩; exact ⟨t + 1, by rw [mul_add, mul_one]; omega⟩
      · rintro ⟨t, ht⟩
        have ht1 : 1 ≤ t := by
          by_contra hlt
          have ht0 : t = 0 := by omega
          rw [ht0, mul_zero] at ht; omega
        exact ⟨t - 1, by rw [Nat.mul_sub_left_distrib, mul_one]; omega⟩
    by_cases hdiv : d ∣ n
    · rw [if_pos (hdvd_iff.mpr hdiv), if_pos hdiv]
      have hq : (n - d) / d = n / d - 1 := by
        have h1 : n / d = (n - d) / d + 1 := by
          have : n = (n - d) + d := (Nat.sub_add_cancel hdn).symm
          conv_lhs => rw [this]
          rw [Nat.add_div_right _ hd]
        rw [h1, Nat.add_sub_cancel]
      rw [hq]
    · rw [if_neg (fun h => hdiv (hdvd_iff.mp h)), if_neg hdiv]
  · rw [if_neg hdn]
    have hndiv : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd hn h)
    rw [if_neg hndiv]

lemma alternating_divisor_sum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (d : ℚ) * (-1 : ℚ) ^ (n / d - 1) =
      divisorPowerSum 1 n - if n % 2 = 0 then 2 * divisorPowerSum 1 (n / 2) else 0 := by
  dsimp only [divisorPowerSum]
  simp only [pow_one]
  by_cases heven : n % 2 = 0
  · rw [if_pos heven]
    have hsub : (n / 2).divisors ⊆ n.divisors := by
      intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      refine ⟨dvd_trans hd.1 ⟨2, by omega⟩, by omega⟩
    have hmem_half : ∀ d ∈ n.divisors, d ∈ (n / 2).divisors ↔ (n / d) % 2 = 0 := by
      intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hn
      constructor
      · intro h2
        rcases h2.1 with ⟨k, hk⟩
        have hnd : n / d = 2 * k := by
          apply Nat.div_eq_of_eq_mul_right hdpos
          have h2n : 2 * (n / 2) = n := by omega
          calc n = 2 * (n / 2) := h2n.symm
            _ = 2 * (d * k) := by rw [hk]
            _ = d * (2 * k) := by ring
        omega
      · intro hmod
        refine ⟨?_, by omega⟩
        have hnd : d * (n / d) = n := Nat.mul_div_cancel' hd.1
        refine ⟨(n / d) / 2, ?_⟩
        have h2n : 2 * (n / 2) = n := by omega
        have h2q : 2 * ((n / d) / 2) = n / d := by omega
        have h2eq : 2 * (n / 2) = 2 * (d * ((n / d) / 2)) := by
          calc 2 * (n / 2) = n := h2n
            _ = d * (n / d) := hnd.symm
            _ = d * (2 * ((n / d) / 2)) := by rw [h2q]
            _ = 2 * (d * ((n / d) / 2)) := by ring
        omega
    have hterm : ∀ d ∈ n.divisors,
        (d : ℚ) * (-1 : ℚ) ^ (n / d - 1) = (d : ℚ) - if d ∈ (n / 2).divisors then 2 * (d : ℚ) else 0 := by
      intro d hd
      have hd1 : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd1 hn
      have hqpos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hd1) hdpos
      by_cases hmem : d ∈ (n / 2).divisors
      · rw [if_pos hmem]
        have hqeven : (n / d) % 2 = 0 := (hmem_half d hd).mp hmem
        have hodd : Odd (n / d - 1) := ⟨(n / d) / 2 - 1, by omega⟩
        rw [Odd.neg_one_pow hodd]
        ring
      · rw [if_neg hmem, sub_zero]
        have hqodd : (n / d) % 2 ≠ 0 := fun h => hmem ((hmem_half d hd).mpr h)
        have hev : Even (n / d - 1) := ⟨(n / d - 1) / 2, by omega⟩
        rw [Even.neg_one_pow hev, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_filter]
    have hfilt : n.divisors.filter (fun d => d ∈ (n / 2).divisors) = (n / 2).divisors := by
      ext d
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [hfilt, ← Finset.mul_sum]
  · rw [if_neg heven, sub_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd1 hn
    have hqpos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hd1) hdpos
    have hnd : d * (n / d) = n := Nat.mul_div_cancel' hd1
    have hqodd : (n / d) % 2 ≠ 0 := by
      intro hqev
      have : n % 2 = 0 := by
        rw [← hnd, Nat.mul_mod, hqev, mul_zero, Nat.zero_mod]
      exact heven this
    have hev : Even (n / d - 1) := ⟨(n / d - 1) / 2, by omega⟩
    rw [Even.neg_one_pow hev, mul_one]

theorem theta_hauptmodul : theta hauptmodul = hauptmodul * phiZero := by
  ext n
  let Φ (N : ℕ) : QSeries :=
    1 + ∑ m ∈ Finset.range N,
      PowerSeries.C (24 * ((m + 1 : ℕ) : ℚ)) * (PowerSeries.X : QSeries) ^ (m + 1) *
        (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹
  have htheta_trunc : ∀ N : ℕ, theta (hauptTrunc N) = hauptTrunc N * Φ N := by
    intro N
    dsimp only [hauptTrunc, Φ]
    have hnonzero : ∀ m ∈ Finset.range N,
        PowerSeries.coeff 0 ((1 + (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24) ≠ 0 := by
      intro m _
      have h1 : PowerSeries.coeff 0 (1 + (PowerSeries.X : QSeries) ^ (m + 1)) = 1 := by
        rw [map_add, PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_X_pow,
            if_neg (by omega), add_zero]
      have hpow0 : ∀ (f : QSeries) (k : ℕ), PowerSeries.coeff 0 (f ^ k) = (PowerSeries.coeff 0 f) ^ k := by
        intro f k; induction k with
        | zero => simp [PowerSeries.coeff_one]
        | succ k ih => rw [pow_succ, coeff_zero_mul, ih, pow_succ]
      rw [hpow0, h1, one_pow]
      norm_num
    rw [theta_mul, theta_X, theta_prod _ _ hnonzero]
    have hsum_eq : ∑ m ∈ Finset.range N,
        theta ((1 + (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24) *
          ((1 + (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24)⁻¹ =
      ∑ m ∈ Finset.range N,
        PowerSeries.C (24 * ((m + 1 : ℕ) : ℚ)) * (PowerSeries.X : QSeries) ^ (m + 1) *
          (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹ := by
      refine Finset.sum_congr rfl fun m _ => ?_
      set g : QSeries := 1 + (PowerSeries.X : QSeries) ^ (m + 1)
      have hg0 : PowerSeries.coeff 0 g ≠ 0 := by
        dsimp only [g]
        rw [map_add, PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_X_pow,
            if_neg (by omega), add_zero]
        norm_num
      have hginv : g * g⁻¹ = 1 := mul_inv_eq_one_of_coeff_zero hg0
      have hg24_inv : g ^ 23 * (g ^ 24)⁻¹ = g⁻¹ := by
        have hg24_0 : PowerSeries.coeff 0 (g ^ 24) ≠ 0 := by
          have hpow0 : ∀ (f : QSeries) (k : ℕ), PowerSeries.coeff 0 (f ^ k) = (PowerSeries.coeff 0 f) ^ k := by
            intro f k; induction k with
            | zero => simp [PowerSeries.coeff_one]
            | succ k ih => rw [pow_succ, coeff_zero_mul, ih, pow_succ]
          rw [hpow0]
          exact pow_ne_zero 24 hg0
        calc g ^ 23 * (g ^ 24)⁻¹ = (g⁻¹ * g) * (g ^ 23 * (g ^ 24)⁻¹) := by
              rw [inv_mul_eq_one_of_coeff_zero hg0, one_mul]
          _ = g⁻¹ * (g ^ 24 * (g ^ 24)⁻¹) := by ring
          _ = g⁻¹ * 1 := by rw [mul_inv_eq_one_of_coeff_zero hg24_0]
          _ = g⁻¹ := mul_one _
      rw [theta_pow' g 24]
      have htg : theta g = PowerSeries.C ((m + 1 : ℕ) : ℚ) * (PowerSeries.X : QSeries) ^ (m + 1) := by
        dsimp only [g]; rw [theta_add, theta_one, zero_add, theta_X_pow]
      rw [htg]
      have h23 : (24 : ℕ) - 1 = 23 := rfl
      rw [h23, show PowerSeries.C (24 * ((m + 1 : ℕ) : ℚ)) =
          PowerSeries.C ((24 : ℕ) : ℚ) * PowerSeries.C ((m + 1 : ℕ) : ℚ) by
          rw [← map_mul]; norm_num]
      calc PowerSeries.C ((24 : ℕ) : ℚ) * g ^ 23 *
            (PowerSeries.C ((m + 1 : ℕ) : ℚ) * (PowerSeries.X : QSeries) ^ (m + 1)) * (g ^ 24)⁻¹
          = PowerSeries.C ((24 : ℕ) : ℚ) * PowerSeries.C ((m + 1 : ℕ) : ℚ) *
            (PowerSeries.X : QSeries) ^ (m + 1) * (g ^ 23 * (g ^ 24)⁻¹) := by ring
        _ = PowerSeries.C ((24 : ℕ) : ℚ) * PowerSeries.C ((m + 1 : ℕ) : ℚ) *
            (PowerSeries.X : QSeries) ^ (m + 1) * g⁻¹ := by rw [hg24_inv]
    rw [hsum_eq]
    ring
  have hPhi_eq : ∀ k ≤ n, PowerSeries.coeff k (Φ n) = PowerSeries.coeff k phiZero := by
    intro k hk
    cases k with
    | zero =>
        rw [coeff_zero_phiZero]
        dsimp only [Φ]
        rw [map_add, PowerSeries.coeff_one, if_pos rfl, map_sum]
        have h0 : ∑ m ∈ Finset.range n,
            PowerSeries.coeff 0 (PowerSeries.C (24 * ((m + 1 : ℕ) : ℚ)) *
              (PowerSeries.X : QSeries) ^ (m + 1) * (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [coeff_zero_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
              if_neg (by omega), mul_zero, zero_mul]
        rw [h0, add_zero]
    | succ r =>
        dsimp only [Φ]
        rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero r), zero_add, map_sum]
        have hterm : ∀ m ∈ Finset.range n,
            PowerSeries.coeff (r + 1) (PowerSeries.C (24 * ((m + 1 : ℕ) : ℚ)) *
              (PowerSeries.X : QSeries) ^ (m + 1) * (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹) =
            if (m + 1) ∣ (r + 1) then
              24 * (((m + 1 : ℕ) : ℚ) * (-1 : ℚ) ^ ((r + 1) / (m + 1) - 1))
            else 0 := by
          intro m _
          rw [mul_assoc, PowerSeries.coeff_C_mul,
              coeff_X_pow_mul_inv_one_add_X_pow (Nat.succ_pos m) (Nat.succ_pos r)]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        have hsum_div :
            ∑ m ∈ (Finset.range n).filter (fun m => (m + 1) ∣ (r + 1)),
              24 * (((m + 1 : ℕ) : ℚ) * (-1 : ℚ) ^ ((r + 1) / (m + 1) - 1)) =
            24 * ∑ d ∈ (r + 1).divisors, (d : ℚ) * (-1 : ℚ) ^ ((r + 1) / d - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij' (fun m => m + 1) (fun d => d - 1) ?_ ?_ ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_range] at hm
            rw [Nat.mem_divisors]
            exact ⟨hm.2, Nat.succ_ne_zero r⟩
          · intro d hd
            rw [Nat.mem_divisors] at hd
            have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.succ_pos r)
            have hdle : d ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hd.1
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, by rw [Nat.sub_add_cancel hdpos]; exact hd.1⟩
          · intro m _; omega
          · intro d hd
            have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.succ_pos r)
            omega
          · intro m _; rfl
        rw [hsum_div, alternating_divisor_sum (r + 1) (Nat.succ_pos r)]
        simp [phiZero]
  have h1 : PowerSeries.coeff n (theta hauptmodul) = PowerSeries.coeff n (theta (hauptTrunc n)) := by
    rw [coeff_theta, coeff_theta, coeff_hauptTrunc_eq (le_refl n)]
  rw [h1, htheta_trunc n, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxy : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  rw [coeff_hauptTrunc_eq (by omega : x.1 ≤ n), hPhi_eq x.2 (by omega : x.2 ≤ n)]

/-! ### Part 1: HOSW Master Bijection Theorem and Divisor-Sum Convolutions -/

/-- The finite set of positive integer quadruples `((a, b), (x, y))` with `a*x + b*y = n`. -/
def quads (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n)).filter
    (fun q => q.1.1 * q.2.1 + q.1.2 * q.2.2 = n)

lemma mem_quads {n a b x y : ℕ} :
    ((a, b), (x, y)) ∈ quads n ↔ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ x ∧ 1 ≤ y ∧ a * x + b * y = n := by
  simp only [quads, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, ⟨⟨hx, _⟩, ⟨hy, _⟩⟩⟩, heq⟩
    exact ⟨ha, hb, hx, hy, heq⟩
  · rintro ⟨ha, hb, hx, hy, heq⟩
    refine ⟨⟨⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩, ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩⟩, heq⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

lemma sum_trichotomy {α : Type*} (s : Finset α) (u v : α → ℕ) (g : α → ℚ) :
    ∑ q ∈ s, g q =
      ∑ q ∈ s.filter (fun q => u q < v q), g q +
      ∑ q ∈ s.filter (fun q => v q < u q), g q +
      ∑ q ∈ s.filter (fun q => u q = v q), g q := by
  classical
  have h1 := (Finset.sum_filter_add_sum_filter_not s (fun q => u q < v q) g).symm
  rw [h1]
  have h2 := (Finset.sum_filter_add_sum_filter_not (s.filter (fun q => ¬ u q < v q))
    (fun q => v q < u q) g).symm
  rw [h2, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨hq, _⟩, hlt⟩; exact ⟨hq, hlt⟩
    · rintro ⟨hq, hlt⟩; exact ⟨⟨hq, by omega⟩, hlt⟩
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨hq, h1⟩, h2⟩; exact ⟨hq, by omega⟩
    · rintro ⟨hq, heq⟩; exact ⟨⟨hq, by omega⟩, by omega⟩

lemma sum_phi (n : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℚ) :
    ∑ q ∈ (quads n).filter (fun q => q.1.1 < q.1.2), G q.1.1 q.1.2 q.2.1 q.2.2 =
    ∑ q ∈ (quads n).filter (fun q => q.2.2 < q.2.1), G q.1.1 (q.1.1 + q.1.2) (q.2.1 - q.2.2) q.2.2 := by
  refine Finset.sum_nbij'
    (fun q => ((q.1.1, q.1.2 - q.1.1), (q.2.1 + q.2.2, q.2.2)))
    (fun q => ((q.1.1, q.1.1 + q.1.2), (q.2.1 - q.2.2, q.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq ⊢
    rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, hab⟩
    refine ⟨⟨ha, by omega, by omega, hy, ?_⟩, by omega⟩
    zify [le_of_lt hab] at heq ⊢
    nlinarith
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq ⊢
    rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, hyx⟩
    refine ⟨⟨ha, by omega, by omega, hy, ?_⟩, by omega⟩
    zify [le_of_lt hyx] at heq ⊢
    nlinarith
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq
    rcases hq with ⟨_, hab⟩
    exact Prod.ext (Prod.ext (by dsimp; try omega) (by dsimp; try omega)) (Prod.ext (by dsimp; try omega) (by dsimp; try omega))
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq
    rcases hq with ⟨_, hyx⟩
    exact Prod.ext (Prod.ext (by dsimp; try omega) (by dsimp; try omega)) (Prod.ext (by dsimp; try omega) (by dsimp; try omega))
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq
    rcases hq with ⟨_, hab⟩
    have h1 : a + (b - a) = b := by omega
    have h2 : x + y - y = x := by omega
    simp [h1, h2]

lemma sum_psi (n : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℚ) :
    ∑ q ∈ (quads n).filter (fun q => q.1.2 < q.1.1), G q.1.1 q.1.2 q.2.1 q.2.2 =
    ∑ q ∈ (quads n).filter (fun q => q.2.1 < q.2.2), G (q.1.1 + q.1.2) q.1.2 q.2.1 (q.2.2 - q.2.1) := by
  refine Finset.sum_nbij'
    (fun q => ((q.1.1 - q.1.2, q.1.2), (q.2.1, q.2.1 + q.2.2)))
    (fun q => ((q.1.1 + q.1.2, q.1.2), (q.2.1, q.2.2 - q.2.1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq ⊢
    rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, hba⟩
    refine ⟨⟨by omega, hb, hx, by omega, ?_⟩, by omega⟩
    zify [le_of_lt hba] at heq ⊢
    nlinarith
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq ⊢
    rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, hxy⟩
    refine ⟨⟨by omega, hb, hx, by omega, ?_⟩, by omega⟩
    zify [le_of_lt hxy] at heq ⊢
    nlinarith
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq
    rcases hq with ⟨_, hba⟩
    exact Prod.ext (Prod.ext (by dsimp; try omega) (by dsimp; try omega)) (Prod.ext (by dsimp; try omega) (by dsimp; try omega))
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq
    rcases hq with ⟨_, hxy⟩
    exact Prod.ext (Prod.ext (by dsimp; try omega) (by dsimp; try omega)) (Prod.ext (by dsimp; try omega) (by dsimp; try omega))
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq
    rcases hq with ⟨_, hba⟩
    have h1 : a - b + b = a := by omega
    have h2 : x + y - x = y := by omega
    simp [h1, h2]

lemma sum_tau (n : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℚ) :
    ∑ q ∈ (quads n).filter (fun q => q.2.1 < q.2.2), G q.1.1 q.1.2 q.2.1 q.2.2 =
    ∑ q ∈ (quads n).filter (fun q => q.2.2 < q.2.1), G q.1.2 q.1.1 q.2.2 q.2.1 := by
  refine Finset.sum_nbij'
    (fun q => ((q.1.2, q.1.1), (q.2.2, q.2.1)))
    (fun q => ((q.1.2, q.1.1), (q.2.2, q.2.1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq ⊢
    rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, hxy⟩
    exact ⟨⟨hb, ha, hy, hx, by linarith⟩, hxy⟩
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq ⊢
    rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, hyx⟩
    exact ⟨⟨hb, ha, hy, hx, by linarith⟩, hyx⟩
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl

lemma sum_diag_ab (n : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℚ) :
    ∑ q ∈ (quads n).filter (fun q => q.1.1 = q.1.2), G q.1.1 q.1.2 q.2.1 q.2.2 =
    ∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d), G d d k (n / d - k) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun q => ⟨q.1.1, q.2.1⟩)
    (fun p => ((p.1, p.1), (p.2, n / p.1 - p.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads, Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ico] at hq ⊢
    rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, hab⟩
    subst hab
    have hdvd : a ∣ n := ⟨x + y, by linarith⟩
    have hn0 : n ≠ 0 := by nlinarith
    have hdiv : n / a = x + y := by
      apply Nat.div_eq_of_eq_mul_right (by omega : 0 < a)
      linarith
    exact ⟨⟨hdvd, hn0⟩, hx, by omega⟩
  · rintro ⟨d, k⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ico, Finset.mem_filter, mem_quads] at hp ⊢
    rcases hp with ⟨⟨hdvd, hn0⟩, hk1, hk2⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    refine ⟨⟨hdpos, hdpos, hk1, by omega, ?_⟩, trivial⟩
    calc d * k + d * (n / d - k) = d * (k + (n / d - k)) := (mul_add _ _ _).symm
      _ = d * (n / d) := by rw [Nat.add_sub_cancel' (le_of_lt hk2)]
      _ = n := hmul
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq
    rcases hq with ⟨⟨ha, _, _, _, heq⟩, hab⟩
    subst hab
    have hdiv : n / a = x + y := by
      apply Nat.div_eq_of_eq_mul_right (by omega : 0 < a)
      linarith
    exact Prod.ext (Prod.ext (by dsimp; try omega) (by dsimp; try omega)) (Prod.ext (by dsimp; try omega) (by dsimp; try omega))
  · rintro ⟨d, k⟩ _; rfl
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq
    rcases hq with ⟨⟨ha, _, _, _, heq⟩, hab⟩
    subst hab
    have hdiv : n / a = x + y := by
      apply Nat.div_eq_of_eq_mul_right (by omega : 0 < a)
      linarith
    simp [hdiv]

lemma sum_diag_xy (n : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℚ) :
    ∑ q ∈ (quads n).filter (fun q => q.2.1 = q.2.2), G q.1.1 q.1.2 q.2.1 q.2.2 =
    ∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d), G k (n / d - k) d d := by
  have hswap :
      ∑ q ∈ (quads n).filter (fun q => q.2.1 = q.2.2), G q.1.1 q.1.2 q.2.1 q.2.2 =
      ∑ q ∈ (quads n).filter (fun q => q.1.1 = q.1.2), G q.2.1 q.2.2 q.1.1 q.1.2 := by
    refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
      simp only [Finset.mem_filter, mem_quads] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, hxy⟩
      exact ⟨⟨hx, hy, ha, hb, by linarith⟩, hxy⟩
    · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
      simp only [Finset.mem_filter, mem_quads] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, hab⟩
      exact ⟨⟨hx, hy, ha, hb, by linarith⟩, hab⟩
    · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl
    · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl
    · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl
  rw [hswap]
  exact sum_diag_ab n (fun d1 d2 a b => G a b d1 d2)

/-- Master Huard–Ou–Spearman–Williams (2002) Theorem 1 bijection identity. -/
theorem hosw_master (n : ℕ) (f : ℤ → ℤ → ℤ → ℤ → ℚ)
    (hf1 : ∀ a b x y, f (-a) (-b) x y = f a b x y)
    (hf2 : ∀ a b x y, f a b (-x) (-y) = f a b x y) :
    ∑ q ∈ quads n,
      (f (q.1.1 : ℤ) (q.1.2 : ℤ) (q.2.1 : ℤ) (-(q.2.2 : ℤ))
      - f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)
      + f (q.1.1 : ℤ) ((q.1.1 : ℤ) - (q.1.2 : ℤ)) ((q.2.1 : ℤ) + (q.2.2 : ℤ)) (q.2.2 : ℤ)
      - f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)
      + f ((q.1.2 : ℤ) - (q.1.1 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) + (q.2.2 : ℤ))
      - f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ)))
    = ∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
      (f (d : ℤ) (d : ℤ) (k : ℤ) (-((n / d - k : ℕ) : ℤ))
      - f (k : ℤ) (-((n / d - k : ℕ) : ℤ)) (d : ℤ) (d : ℤ)
      + f (d : ℤ) 0 ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ)
      - f (k : ℤ) ((n / d : ℕ) : ℤ) 0 (d : ℤ)
      + f 0 (d : ℤ) (k : ℤ) ((n / d : ℕ) : ℤ)
      - f ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ) (d : ℤ) 0) := by
  have hf1' : ∀ a b x y, f (-a) b x y = f a (-b) x y := fun a b x y => by
    have h := hf1 (-a) b x y; simpa using h.symm
  have hf2' : ∀ a b x y, f a b (-x) y = f a b x (-y) := fun a b x y => by
    have h := hf2 a b (-x) y; simpa using h.symm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- Split Terms 1, 3, 5 by a vs b; split Terms 2, 4, 6 by y vs x
  set S1 := ∑ q ∈ quads n, f (q.1.1 : ℤ) (q.1.2 : ℤ) (q.2.1 : ℤ) (-(q.2.2 : ℤ))
  set S2 := ∑ q ∈ quads n, f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)
  set S3 := ∑ q ∈ quads n, f (q.1.1 : ℤ) ((q.1.1 : ℤ) - (q.1.2 : ℤ)) ((q.2.1 : ℤ) + (q.2.2 : ℤ)) (q.2.2 : ℤ)
  set S4 := ∑ q ∈ quads n, f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)
  set S5 := ∑ q ∈ quads n, f ((q.1.2 : ℤ) - (q.1.1 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) + (q.2.2 : ℤ))
  set S6 := ∑ q ∈ quads n, f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ))
  have hS1 : S1 =
      (∑ q ∈ (quads n).filter (fun q => q.2.2 < q.2.1),
        f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)) +
      (∑ q ∈ (quads n).filter (fun q => q.2.1 < q.2.2),
        f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ))) +
      (∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
        f (d : ℤ) (d : ℤ) (k : ℤ) (-((n / d - k : ℕ) : ℤ))) := by
    rw [show S1 = _ from sum_trichotomy (quads n) (fun q => q.1.1) (fun q => q.1.2) _]
    rw [sum_phi n (fun a b x y => f a b x (-y)),
        sum_psi n (fun a b x y => f a b x (-y)),
        sum_diag_ab n (fun a b x y => f a b x (-y))]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hyx : q.2.2 < q.2.1 := (Finset.mem_filter.mp hq).2
      have hcast : ((q.2.1 - q.2.2 : ℕ) : ℤ) = (q.2.1 : ℤ) - (q.2.2 : ℤ) := by omega
      rw [Nat.cast_add, hcast, ← hf2', neg_sub]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hxy : q.2.1 < q.2.2 := (Finset.mem_filter.mp hq).2
      have hcast : ((q.2.2 - q.2.1 : ℕ) : ℤ) = (q.2.2 : ℤ) - (q.2.1 : ℤ) := by omega
      rw [Nat.cast_add, hcast, neg_sub]
  have hS3 : S3 =
      (∑ q ∈ (quads n).filter (fun q => q.2.2 < q.2.1),
        f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)) +
      (∑ q ∈ (quads n).filter (fun q => q.2.2 < q.2.1),
        f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ))) +
      (∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
        f (d : ℤ) 0 ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ)) := by
    rw [show S3 = _ from sum_trichotomy (quads n) (fun q => q.1.1) (fun q => q.1.2) _]
    rw [sum_phi n (fun a b x y => f a ((a : ℤ) - b) ((x : ℤ) + y) y),
        sum_psi n (fun a b x y => f a ((a : ℤ) - b) ((x : ℤ) + y) y),
        sum_tau n (fun a b x y => f ((a + b : ℕ) : ℤ) (((a + b : ℕ) : ℤ) - b) (((x : ℤ) + ((y - x : ℕ) : ℤ))) ((y - x : ℕ) : ℤ)),
        sum_diag_ab n (fun a b x y => f a ((a : ℤ) - b) ((x : ℤ) + y) y)]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hyx : q.2.2 < q.2.1 := (Finset.mem_filter.mp hq).2
        have hcast : ((q.2.1 - q.2.2 : ℕ) : ℤ) = (q.2.1 : ℤ) - (q.2.2 : ℤ) := by omega
        rw [Nat.cast_add, hcast]
        ring_nf
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hyx : q.2.2 < q.2.1 := (Finset.mem_filter.mp hq).2
        have hcast : ((q.2.1 - q.2.2 : ℕ) : ℤ) = (q.2.1 : ℤ) - (q.2.2 : ℤ) := by omega
        rw [Nat.cast_add, hcast]
        have h1 : (q.1.2 : ℤ) + (q.1.1 : ℤ) = (q.1.1 : ℤ) + (q.1.2 : ℤ) := add_comm _ _
        have h2 : (q.1.2 : ℤ) + (q.1.1 : ℤ) - (q.1.1 : ℤ) = (q.1.2 : ℤ) := by ring
        have h3 : (q.2.2 : ℤ) + ((q.2.1 : ℤ) - (q.2.2 : ℤ)) = (q.2.1 : ℤ) := by ring
        rw [h2, h1, h3]
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < n / d := (Finset.mem_Ico.mp hk).2
      have hsum : (k : ℤ) + ((n / d - k : ℕ) : ℤ) = ((n / d : ℕ) : ℤ) := by omega
      rw [sub_self, hsum]
  have hS5 : S5 =
      (∑ q ∈ (quads n).filter (fun q => q.2.1 < q.2.2),
        f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)) +
      (∑ q ∈ (quads n).filter (fun q => q.2.1 < q.2.2),
        f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)) +
      (∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
        f 0 (d : ℤ) (k : ℤ) ((n / d : ℕ) : ℤ)) := by
    rw [show S5 = _ from sum_trichotomy (quads n) (fun q => q.1.1) (fun q => q.1.2) _]
    rw [sum_phi n (fun a b x y => f ((b : ℤ) - a) b x ((x : ℤ) + y)),
        sum_psi n (fun a b x y => f ((b : ℤ) - a) b x ((x : ℤ) + y)),
        ← sum_tau n (fun a b x y => f (((b + a : ℕ) : ℤ) - b) ((b + a : ℕ) : ℤ) ((y - x : ℕ) : ℤ) (((y - x : ℕ) : ℤ) + x)),
        sum_diag_ab n (fun a b x y => f ((b : ℤ) - a) b x ((x : ℤ) + y))]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hxy : q.2.1 < q.2.2 := (Finset.mem_filter.mp hq).2
        have hcast : ((q.2.2 - q.2.1 : ℕ) : ℤ) = (q.2.2 : ℤ) - (q.2.1 : ℤ) := by omega
        rw [Nat.cast_add, hcast]
        have h0 : (q.1.2 : ℤ) + (q.1.1 : ℤ) = (q.1.1 : ℤ) + (q.1.2 : ℤ) := add_comm _ _
        have h1 : (q.1.1 : ℤ) + (q.1.2 : ℤ) - (q.1.2 : ℤ) = (q.1.1 : ℤ) := by ring
        have h2 : (q.2.2 : ℤ) - (q.2.1 : ℤ) + (q.2.1 : ℤ) = (q.2.2 : ℤ) := by ring
        rw [h0, h1, h2]
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hxy : q.2.1 < q.2.2 := (Finset.mem_filter.mp hq).2
        have hcast : ((q.2.2 - q.2.1 : ℕ) : ℤ) = (q.2.2 : ℤ) - (q.2.1 : ℤ) := by omega
        rw [Nat.cast_add, hcast]
        have h1 : (q.1.2 : ℤ) - ((q.1.1 : ℤ) + (q.1.2 : ℤ)) = -(q.1.1 : ℤ) := by ring
        have h2 : (q.2.1 : ℤ) + ((q.2.2 : ℤ) - (q.2.1 : ℤ)) = (q.2.2 : ℤ) := by ring
        rw [h1, h2, hf1']
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < n / d := (Finset.mem_Ico.mp hk).2
      have hsum : (k : ℤ) + ((n / d - k : ℕ) : ℤ) = ((n / d : ℕ) : ℤ) := by omega
      rw [sub_self, hsum]
  have hS2 : S2 =
      (∑ q ∈ (quads n).filter (fun q => q.2.2 < q.2.1),
        f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)) +
      (∑ q ∈ (quads n).filter (fun q => q.2.1 < q.2.2),
        f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)) +
      (∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
        f (k : ℤ) (-((n / d - k : ℕ) : ℤ)) (d : ℤ) (d : ℤ)) := by
    rw [show S2 = _ from sum_trichotomy (quads n) (fun q => q.2.2) (fun q => q.2.1) _]
    have heq : (quads n).filter (fun q => q.2.2 = q.2.1) = (quads n).filter (fun q => q.2.1 = q.2.2) := by
      ext q; simp only [Finset.mem_filter, eq_comm]
    rw [heq, sum_diag_xy n (fun a b x y => f a (-b) x y)]
  have hS4 : S4 =
      (∑ q ∈ (quads n).filter (fun q => q.2.2 < q.2.1),
        f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)) +
      (∑ q ∈ (quads n).filter (fun q => q.2.1 < q.2.2),
        f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)) +
      (∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
        f (k : ℤ) ((n / d : ℕ) : ℤ) 0 (d : ℤ)) := by
    rw [show S4 = _ from sum_trichotomy (quads n) (fun q => q.2.2) (fun q => q.2.1) _]
    have heq : (quads n).filter (fun q => q.2.2 = q.2.1) = (quads n).filter (fun q => q.2.1 = q.2.2) := by
      ext q; simp only [Finset.mem_filter, eq_comm]
    rw [heq, sum_diag_xy n (fun a b x y => f a ((a : ℤ) + b) ((y : ℤ) - x) y)]
    congr 1
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < n / d := (Finset.mem_Ico.mp hk).2
    have hsum : (k : ℤ) + ((n / d - k : ℕ) : ℤ) = ((n / d : ℕ) : ℤ) := by omega
    rw [sub_self, hsum]
  have hS6 : S6 =
      (∑ q ∈ (quads n).filter (fun q => q.2.2 < q.2.1),
        f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ))) +
      (∑ q ∈ (quads n).filter (fun q => q.2.1 < q.2.2),
        f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ))) +
      (∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
        f ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ) (d : ℤ) 0) := by
    rw [show S6 = _ from sum_trichotomy (quads n) (fun q => q.2.2) (fun q => q.2.1) _]
    have heq : (quads n).filter (fun q => q.2.2 = q.2.1) = (quads n).filter (fun q => q.2.1 = q.2.2) := by
      ext q; simp only [Finset.mem_filter, eq_comm]
    rw [heq, sum_diag_xy n (fun a b x y => f ((a : ℤ) + b) b x ((x : ℤ) - y))]
    congr 1
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < n / d := (Finset.mem_Ico.mp hk).2
    have hsum : (k : ℤ) + ((n / d - k : ℕ) : ℤ) = ((n / d : ℕ) : ℤ) := by omega
    rw [sub_self, hsum]
  rw [hS1, hS2, hS3, hS4, hS5, hS6]
  ring

/-! #### Faulhaber sums and divisor-sum bridge lemmas -/

lemma sum_Ico_one (q : ℕ) (hq : 1 ≤ q) :
    ∑ _k ∈ Finset.Ico 1 q, (1 : ℚ) = (q : ℚ) - 1 := by
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hq, Nat.cast_one]

lemma sum_Ico_id (q : ℕ) (hq : 1 ≤ q) :
    ∑ k ∈ Finset.Ico 1 q, (k : ℚ) = (q : ℚ) * ((q : ℚ) - 1) / 2 := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      push_cast; ring

lemma sum_Ico_sq (q : ℕ) (hq : 1 ≤ q) :
    ∑ k ∈ Finset.Ico 1 q, (k : ℚ) ^ 2 = (q : ℚ) * ((q : ℚ) - 1) * (2 * (q : ℚ) - 1) / 6 := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      push_cast; ring

lemma sum_Ico_cube (q : ℕ) (hq : 1 ≤ q) :
    ∑ k ∈ Finset.Ico 1 q, (k : ℚ) ^ 3 = (q : ℚ) ^ 2 * ((q : ℚ) - 1) ^ 2 / 4 := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      push_cast; ring

lemma sum_Ico_pow4 (q : ℕ) (hq : 1 ≤ q) :
    ∑ k ∈ Finset.Ico 1 q, (k : ℚ) ^ 4 =
      (q : ℚ) * ((q : ℚ) - 1) * (2 * (q : ℚ) - 1) * (3 * (q : ℚ) ^ 2 - 3 * (q : ℚ) - 1) / 30 := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      push_cast; ring

lemma sum_Ico_even (q : ℕ) (hq : 1 ≤ q) :
    ∑ k ∈ Finset.Ico 1 q, (if (2 : ℤ) ∣ (k : ℤ) then (1 : ℚ) else 0) =
      ((q : ℚ) - 1 - if q % 2 = 0 then 1 else 0) / 2 := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      have hiff : (2 : ℤ) ∣ (m : ℤ) ↔ m % 2 = 0 := by omega
      by_cases hmev : m % 2 = 0
      · have hsucc : (m + 1) % 2 ≠ 0 := by omega
        rw [if_pos (hiff.mpr hmev), if_pos hmev, if_neg hsucc]
        push_cast; ring
      · have hsucc : (m + 1) % 2 = 0 := by omega
        rw [if_neg (fun h => hmev (hiff.mp h)), if_neg hmev, if_pos hsucc]
        push_cast; ring

lemma sum_divisors_div (n : ℕ) (g : ℕ → ℚ) :
    ∑ d ∈ n.divisors, g (n / d) = ∑ d ∈ n.divisors, g d := by
  by_cases hn : n = 0
  · subst hn; simp
  · refine Finset.sum_nbij' (fun d => n / d) (fun d => n / d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_of_dvd hd.1, hn⟩
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_of_dvd hd.1, hn⟩
    · intro d hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn
    · intro d hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn
    · intro d _; rfl

lemma sum_divisors_even_d (n : ℕ) (g : ℕ → ℚ) :
    ∑ d ∈ n.divisors, (if (2 : ℤ) ∣ (d : ℤ) then g (n / d) else 0) =
      if n % 2 = 0 then ∑ d ∈ (n / 2).divisors, g d else 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hev : n % 2 = 0
    · rw [if_pos hev, ← Finset.sum_filter, ← sum_divisors_div (n / 2) g]
      refine Finset.sum_nbij' (fun d => d / 2) (fun d => 2 * d) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        rcases hd with ⟨⟨hdvd, _⟩, h2d⟩
        have h2dN : d % 2 = 0 := by omega
        refine ⟨?_, by omega⟩
        rcases hdvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have h2n : 2 * (n / 2) = n := by omega
        have h2d' : 2 * (d / 2) = d := by omega
        have : 2 * (n / 2) = 2 * ((d / 2) * t) := by
          calc 2 * (n / 2) = n := h2n
            _ = d * t := ht
            _ = (2 * (d / 2)) * t := by rw [h2d']
            _ = 2 * ((d / 2) * t) := by ring
        omega
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        rcases hd with ⟨hdvd, _⟩
        refine ⟨⟨?_, hn0⟩, by omega⟩
        rcases hdvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have h2n : 2 * (n / 2) = n := by omega
        calc n = 2 * (n / 2) := h2n.symm
          _ = 2 * (d * t) := by rw [ht]
          _ = 2 * d * t := by ring
      · intro d hd
        simp only [Finset.mem_filter] at hd; omega
      · intro d _; omega
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        have h2dN : d % 2 = 0 := by omega
        have hdiv : n / d = (n / 2) / (d / 2) := by
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hn0)
          have h2d' : 2 * (d / 2) = d := by omega
          have h2n : 2 * (n / 2) = n := by omega
          conv_lhs => rw [← h2n, ← h2d']
          exact Nat.mul_div_mul_left (n / 2) (d / 2) (by omega : 0 < 2)
        rw [hdiv]
    · rw [if_neg hev]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hnot : ¬ (2 : ℤ) ∣ (d : ℤ) := by
        intro h2d
        have h2dN : 2 ∣ d := by omega
        have h2n : 2 ∣ n := dvd_trans h2dN hdvd
        omega
      rw [if_neg hnot]

lemma sum_divisors_even_quot (n : ℕ) (g : ℕ → ℚ) :
    ∑ d ∈ n.divisors, (if (n / d) % 2 = 0 then g d else 0) =
      if n % 2 = 0 then ∑ d ∈ (n / 2).divisors, g d else 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · calc ∑ d ∈ n.divisors, (if (n / d) % 2 = 0 then g d else 0)
        = ∑ d ∈ n.divisors, (if (n / d) % 2 = 0 then g (n / (n / d)) else 0) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn0]
      _ = ∑ d ∈ n.divisors, (if d % 2 = 0 then g (n / d) else 0) :=
            sum_divisors_div n (fun d => if d % 2 = 0 then g (n / d) else 0)
      _ = ∑ d ∈ n.divisors, (if (2 : ℤ) ∣ (d : ℤ) then g (n / d) else 0) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            have hiff : (d % 2 = 0) ↔ ((2 : ℤ) ∣ (d : ℤ)) := by omega
            simp [hiff]
      _ = if n % 2 = 0 then ∑ d ∈ (n / 2).divisors, g d else 0 :=
            sum_divisors_even_d n g

/-! #### Linking `quads n` sums to divisor-sum convolutions -/

def sigma2 (r n : ℕ) : ℚ :=
  if n % 2 = 0 then divisorPowerSum r (n / 2) else 0

def conv11 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 1 (n - k)

def conv11_2 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, if 0 < k ∧ 2 * k < n then divisorPowerSum 1 k * divisorPowerSum 1 (n - 2 * k) else 0

def conv13 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Ico 1 n, divisorPowerSum 1 k * divisorPowerSum 3 (n - k)

def conv31_2 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, if 0 < k ∧ 2 * k < n then divisorPowerSum 3 k * divisorPowerSum 1 (n - 2 * k) else 0

def conv13_2 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, if 0 < k ∧ 2 * k < n then divisorPowerSum 1 k * divisorPowerSum 3 (n - 2 * k) else 0

lemma sum_quads_eq_conv (n : ℕ) (u v : ℕ → ℚ) :
    ∑ q ∈ quads n, u q.1.1 * v q.1.2 =
      ∑ k ∈ Finset.Ico 1 n, (∑ a ∈ k.divisors, u a) * (∑ b ∈ (n - k).divisors, v b) := by
  have hRHS :
      ∑ k ∈ Finset.Ico 1 n, (∑ a ∈ k.divisors, u a) * (∑ b ∈ (n - k).divisors, v b) =
      ∑ p ∈ (Finset.Ico 1 n).sigma (fun k => k.divisors ×ˢ (n - k).divisors),
        u p.2.1 * v p.2.2 := by
    symm
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  rw [hRHS]
  refine Finset.sum_nbij'
    (fun q => ⟨q.1.1 * q.2.1, (q.1.1, q.1.2)⟩)
    (fun p => ((p.2.1, p.2.2), (p.1 / p.2.1, (n - p.1) / p.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    rw [mem_quads] at hq
    rcases hq with ⟨ha, hb, hx, hy, heq⟩
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Nat.mem_divisors]
    have hsub : n - a * x = b * y := Nat.sub_eq_of_eq_add (by linarith)
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨⟨x, rfl⟩, by nlinarith⟩, ⟨⟨y, hsub⟩, by nlinarith⟩⟩
  · rintro ⟨k, ⟨a, b⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Nat.mem_divisors] at hp
    rcases hp with ⟨⟨hk1, hkn⟩, ⟨ha_dvd, hk0⟩, ⟨hb_dvd, hnk0⟩⟩
    rw [mem_quads]
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb_dvd (by omega)
    have hxpos : 1 ≤ k / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) hapos
    have hypos : 1 ≤ (n - k) / b := Nat.div_pos (Nat.le_of_dvd (by omega) hb_dvd) hbpos
    refine ⟨hapos, hbpos, hxpos, hypos, ?_⟩
    rw [Nat.mul_div_cancel' ha_dvd, Nat.mul_div_cancel' hb_dvd]
    omega
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    rw [mem_quads] at hq
    rcases hq with ⟨ha, hb, hx, hy, heq⟩
    have h1 : a * x / a = x := Nat.mul_div_cancel_left x (by omega)
    have h2 : (n - a * x) / b = y := by
      have : n - a * x = b * y := by omega
      rw [this]
      exact Nat.mul_div_cancel_left y (by omega)
    ext <;> dsimp [h1, h2] <;> assumption
  · rintro ⟨k, ⟨a, b⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Nat.mem_divisors] at hp
    rcases hp with ⟨_, ⟨ha_dvd, _⟩, _⟩
    dsimp
    congr 1
    exact Nat.mul_div_cancel' ha_dvd
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl

lemma sum_quads_swap (n : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℚ) :
    ∑ q ∈ quads n, G q.1.1 q.1.2 q.2.1 q.2.2 = ∑ q ∈ quads n, G q.1.2 q.1.1 q.2.2 q.2.1 := by
  refine Finset.sum_nbij' (fun q => ((q.1.2, q.1.1), (q.2.2, q.2.1)))
    (fun q => ((q.1.2, q.1.1), (q.2.2, q.2.1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    rw [mem_quads] at hq ⊢; rcases hq with ⟨ha, hb, hx, hy, heq⟩
    exact ⟨hb, ha, hy, hx, by linarith⟩
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    rw [mem_quads] at hq ⊢; rcases hq with ⟨ha, hb, hx, hy, heq⟩
    exact ⟨hb, ha, hy, hx, by linarith⟩
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl

lemma sum_quads_even_x (n : ℕ) (u v : ℕ → ℚ) :
    ∑ q ∈ quads n, (if (2 : ℤ) ∣ (q.2.1 : ℤ) then u q.1.1 * v q.1.2 else 0) =
      ∑ k ∈ Finset.range n,
        if 0 < k ∧ 2 * k < n then (∑ a ∈ k.divisors, u a) * (∑ b ∈ (n - 2 * k).divisors, v b) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hRHS :
      ∑ k ∈ (Finset.range n).filter (fun k => 0 < k ∧ 2 * k < n),
        (∑ a ∈ k.divisors, u a) * (∑ b ∈ (n - 2 * k).divisors, v b) =
      ∑ p ∈ ((Finset.range n).filter (fun k => 0 < k ∧ 2 * k < n)).sigma
          (fun k => k.divisors ×ˢ (n - 2 * k).divisors),
        u p.2.1 * v p.2.2 := by
    symm
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  rw [hRHS]
  refine Finset.sum_nbij'
    (fun q => ⟨q.1.1 * (q.2.1 / 2), (q.1.1, q.1.2)⟩)
    (fun p => ((p.2.1, p.2.2), (2 * (p.1 / p.2.1), (n - 2 * p.1) / p.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads, Finset.mem_sigma, Finset.mem_range,
               Finset.mem_product, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, h2x⟩
    have hx2 : 2 * (x / 2) = x := by omega
    have hxpos : 1 ≤ x / 2 := by omega
    have h2k : 2 * (a * (x / 2)) = a * x := by
      calc 2 * (a * (x / 2)) = a * (2 * (x / 2)) := by ring
        _ = a * x := by rw [hx2]
    have hsub : n - 2 * (a * (x / 2)) = b * y := Nat.sub_eq_of_eq_add (by linarith)
    refine ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩,
            ⟨⟨x / 2, rfl⟩, by nlinarith⟩,
            ⟨⟨y, hsub⟩, by nlinarith⟩⟩
  · rintro ⟨k, ⟨a, b⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
               Finset.mem_product, Nat.mem_divisors, mem_quads] at hp ⊢
    rcases hp with ⟨⟨_, hk0, h2kn⟩, ⟨ha_dvd, _⟩, ⟨hb_dvd, _⟩⟩
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd hk0
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb_dvd (by omega)
    have hka : 1 ≤ k / a := Nat.div_pos (Nat.le_of_dvd hk0 ha_dvd) hapos
    have hnb : 1 ≤ (n - 2 * k) / b := Nat.div_pos (Nat.le_of_dvd (by omega) hb_dvd) hbpos
    refine ⟨⟨hapos, hbpos, by omega, hnb, ?_⟩, by omega⟩
    have h1 : a * (2 * (k / a)) = 2 * k := by
      calc a * (2 * (k / a)) = 2 * (a * (k / a)) := by ring
        _ = 2 * k := by rw [Nat.mul_div_cancel' ha_dvd]
    rw [h1, Nat.mul_div_cancel' hb_dvd]
    omega
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_filter, mem_quads] at hq
    rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, h2x⟩
    have hx2 : 2 * (x / 2) = x := by omega
    have h1 : 2 * (a * (x / 2) / a) = x := by
      rw [Nat.mul_div_cancel_left (x / 2) (by omega), hx2]
    have h2 : (n - 2 * (a * (x / 2))) / b = y := by
      have hax : 2 * (a * (x / 2)) = a * x := by
        calc 2 * (a * (x / 2)) = a * (2 * (x / 2)) := by ring
          _ = a * x := by rw [hx2]
      have : n - 2 * (a * (x / 2)) = b * y := by omega
      rw [this]
      exact Nat.mul_div_cancel_left y (by omega)
    ext <;> dsimp [h1, h2] <;> assumption
  · rintro ⟨k, ⟨a, b⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
               Finset.mem_product, Nat.mem_divisors] at hp
    rcases hp with ⟨_, ⟨ha_dvd, _⟩, _⟩
    dsimp
    congr 1
    have h2 : 2 * (k / a) / 2 = k / a := Nat.mul_div_cancel_left _ (by omega)
    rw [h2, Nat.mul_div_cancel' ha_dvd]
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl

lemma sum_quads_even_xy (n : ℕ) (u v : ℕ → ℚ) :
    ∑ q ∈ quads n, (if (2 : ℤ) ∣ (q.2.1 : ℤ) ∧ (2 : ℤ) ∣ (q.2.2 : ℤ) then u q.1.1 * v q.1.2 else 0) =
      if n % 2 = 0 then ∑ q ∈ quads (n / 2), u q.1.1 * v q.1.2 else 0 := by
  by_cases hev : n % 2 = 0
  · rw [if_pos hev, ← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun q => ((q.1.1, q.1.2), (q.2.1 / 2, q.2.2 / 2)))
      (fun q => ((q.1.1, q.1.2), (2 * q.2.1, 2 * q.2.2))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
      simp only [Finset.mem_filter, mem_quads] at hq ⊢
      rcases hq with ⟨⟨ha, hb, hx, hy, heq⟩, h2x, h2y⟩
      have hx2 : 2 * (x / 2) = x := by omega
      have hy2 : 2 * (y / 2) = y := by omega
      have h2n : 2 * (n / 2) = n := by omega
      refine ⟨ha, hb, by omega, by omega, ?_⟩
      have : 2 * (a * (x / 2) + b * (y / 2)) = 2 * (n / 2) := by
        calc 2 * (a * (x / 2) + b * (y / 2)) = a * (2 * (x / 2)) + b * (2 * (y / 2)) := by ring
          _ = a * x + b * y := by rw [hx2, hy2]
          _ = n := heq
          _ = 2 * (n / 2) := h2n.symm
      omega
    · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
      simp only [Finset.mem_filter, mem_quads] at hq ⊢
      rcases hq with ⟨ha, hb, hx, hy, heq⟩
      have h2n : 2 * (n / 2) = n := by omega
      refine ⟨⟨ha, hb, by omega, by omega, ?_⟩, by omega, by omega⟩
      calc a * (2 * x) + b * (2 * y) = 2 * (a * x + b * y) := by ring
        _ = 2 * (n / 2) := by rw [heq]
        _ = n := h2n
    · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
      simp only [Finset.mem_filter, mem_quads] at hq
      rcases hq with ⟨_, h2x, h2y⟩
      exact Prod.ext (Prod.ext (by dsimp; try omega) (by dsimp; try omega)) (Prod.ext (by dsimp; try omega) (by dsimp; try omega))
    · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _
      exact Prod.ext (Prod.ext (by dsimp; try omega) (by dsimp; try omega)) (Prod.ext (by dsimp; try omega) (by dsimp; try omega))
    · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _; rfl
  · rw [if_neg hev]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [mem_quads] at hq
    rcases hq with ⟨_, _, _, _, heq⟩
    have hnot : ¬ ((2 : ℤ) ∣ (q.2.1 : ℤ) ∧ (2 : ℤ) ∣ (q.2.2 : ℤ)) := by
      rintro ⟨h2x, h2y⟩
      have hx2 : 2 * (q.2.1 / 2) = q.2.1 := by omega
      have hy2 : 2 * (q.2.2 / 2) = q.2.2 := by omega
      have : n = 2 * (q.1.1 * (q.2.1 / 2) + q.1.2 * (q.2.2 / 2)) := by
        calc n = q.1.1 * q.2.1 + q.1.2 * q.2.2 := heq.symm
          _ = q.1.1 * (2 * (q.2.1 / 2)) + q.1.2 * (2 * (q.2.2 / 2)) := by rw [hx2, hy2]
          _ = 2 * (q.1.1 * (q.2.1 / 2) + q.1.2 * (q.2.2 / 2)) := by ring
      omega
    rw [if_neg hnot]

lemma even_add_indicator (x y : ℤ) :
    (if (2 : ℤ) ∣ (x + y) then (1 : ℚ) else 0) =
      1 - (if (2 : ℤ) ∣ x then (1 : ℚ) else 0) - (if (2 : ℤ) ∣ y then (1 : ℚ) else 0) +
      2 * (if (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y then (1 : ℚ) else 0) := by
  by_cases hx : (2 : ℤ) ∣ x <;> by_cases hy : (2 : ℤ) ∣ y
  · have hxy : (2 : ℤ) ∣ (x + y) := dvd_add hx hy
    simp [hx, hy, hxy]; norm_num
  · have hxy : ¬ (2 : ℤ) ∣ (x + y) := by omega
    simp [hx, hy, hxy]
  · have hxy : ¬ (2 : ℤ) ∣ (x + y) := by omega
    simp [hx, hy, hxy]
  · have hxy : (2 : ℤ) ∣ (x + y) := by omega
    simp [hx, hy, hxy]

/-! #### The 5 HOSW convolution evaluations -/

lemma conv11_eq (n : ℕ) (hn : 0 < n) :
    conv11 n = (5 / 12 : ℚ) * divisorPowerSum 3 n + ((1 - 6 * (n : ℚ)) / 12) * divisorPowerSum 1 n := by
  have h := hosw_master n (fun a b _ _ => (a : ℚ) * (b : ℚ))
    (fun a b _ _ => by push_cast; ring) (fun _ _ _ _ => rfl)
  have hLHS :
      (∑ q ∈ quads n,
        (((q.1.1 : ℤ) : ℚ) * ((q.1.2 : ℤ) : ℚ) - ((q.1.1 : ℤ) : ℚ) * ((-(q.1.2 : ℤ) : ℤ) : ℚ)
        + ((q.1.1 : ℤ) : ℚ) * (((q.1.1 : ℤ) - (q.1.2 : ℤ) : ℤ) : ℚ)
        - ((q.1.1 : ℤ) : ℚ) * (((q.1.1 : ℤ) + (q.1.2 : ℤ) : ℤ) : ℚ)
        + (((q.1.2 : ℤ) - (q.1.1 : ℤ) : ℤ) : ℚ) * ((q.1.2 : ℤ) : ℚ)
        - (((q.1.1 : ℤ) + (q.1.2 : ℤ) : ℤ) : ℚ) * ((q.1.2 : ℤ) : ℚ))) = -2 * conv11 n := by
    have hsimp : ∀ q ∈ quads n,
        (((q.1.1 : ℤ) : ℚ) * ((q.1.2 : ℤ) : ℚ) - ((q.1.1 : ℤ) : ℚ) * ((-(q.1.2 : ℤ) : ℤ) : ℚ)
        + ((q.1.1 : ℤ) : ℚ) * (((q.1.1 : ℤ) - (q.1.2 : ℤ) : ℤ) : ℚ)
        - ((q.1.1 : ℤ) : ℚ) * (((q.1.1 : ℤ) + (q.1.2 : ℤ) : ℤ) : ℚ)
        + (((q.1.2 : ℤ) - (q.1.1 : ℤ) : ℤ) : ℚ) * ((q.1.2 : ℤ) : ℚ)
        - (((q.1.1 : ℤ) + (q.1.2 : ℤ) : ℤ) : ℚ) * ((q.1.2 : ℤ) : ℚ)) =
        -2 * ((q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 1) := by
      intro q _; push_cast; ring
    rw [Finset.sum_congr rfl hsimp, ← Finset.mul_sum,
        sum_quads_eq_conv n (fun a => (a : ℚ) ^ 1) (fun b => (b : ℚ) ^ 1)]
    rfl
  have hRHS :
      (∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
        (((d : ℤ) : ℚ) * ((d : ℤ) : ℚ) - ((k : ℤ) : ℚ) * ((-((n / d - k : ℕ) : ℤ) : ℤ) : ℚ)
        + ((d : ℤ) : ℚ) * ((0 : ℤ) : ℚ) - ((k : ℤ) : ℚ) * (((n / d : ℕ) : ℤ) : ℚ)
        + ((0 : ℤ) : ℚ) * ((d : ℤ) : ℚ) - (((n / d : ℕ) : ℤ) : ℚ) * (((n / d - k : ℕ) : ℤ) : ℚ))) =
      (-5 / 6 : ℚ) * divisorPowerSum 3 n + ((6 * (n : ℚ) - 1) / 6) * divisorPowerSum 1 n := by
    have hinner : ∀ d ∈ n.divisors,
        (∑ k ∈ Finset.Ico 1 (n / d),
          (((d : ℤ) : ℚ) * ((d : ℤ) : ℚ) - ((k : ℤ) : ℚ) * ((-((n / d - k : ℕ) : ℤ) : ℤ) : ℚ)
          + ((d : ℤ) : ℚ) * ((0 : ℤ) : ℚ) - ((k : ℤ) : ℚ) * (((n / d : ℕ) : ℤ) : ℚ)
          + ((0 : ℤ) : ℚ) * ((d : ℤ) : ℚ) - (((n / d : ℕ) : ℤ) : ℚ) * (((n / d - k : ℕ) : ℤ) : ℚ))) =
        (n : ℚ) * (d : ℚ) - (d : ℚ) ^ 2 - (5 / 6 : ℚ) * ((n / d : ℕ) : ℚ) ^ 3 +
          ((n / d : ℕ) : ℚ) ^ 2 - (1 / 6 : ℚ) * ((n / d : ℕ) : ℚ) := by
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
      have hnd : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
      have hterm : ∀ k ∈ Finset.Ico 1 (n / d),
          (((d : ℤ) : ℚ) * ((d : ℤ) : ℚ) - ((k : ℤ) : ℚ) * ((-((n / d - k : ℕ) : ℤ) : ℤ) : ℚ)
          + ((d : ℤ) : ℚ) * ((0 : ℤ) : ℚ) - ((k : ℤ) : ℚ) * (((n / d : ℕ) : ℤ) : ℚ)
          + ((0 : ℤ) : ℚ) * ((d : ℤ) : ℚ) - (((n / d : ℕ) : ℤ) : ℚ) * (((n / d - k : ℕ) : ℤ) : ℚ)) =
          ((d : ℚ) ^ 2 - ((n / d : ℕ) : ℚ) ^ 2) * 1 + ((n / d : ℕ) : ℚ) * (k : ℚ) - (k : ℚ) ^ 2 := by
        intro k hk
        have hkle : k ≤ n / d := le_of_lt (Finset.mem_Ico.mp hk).2
        simp only [Int.cast_natCast, Int.cast_neg, Int.cast_zero, Int.cast_sub, Nat.cast_sub hkle]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum,
          sum_Ico_one _ hq1, sum_Ico_id _ hq1, sum_Ico_sq _ hq1]
      linear_combination (d : ℚ) * hnd
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 3 = divisorPowerSum 3 n :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 3)
    have h2 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 2 = ∑ d ∈ n.divisors, (d : ℚ) ^ 2 :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 2)
    have h1 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) = divisorPowerSum 1 n := by
      rw [sum_divisors_div n (fun d => (d : ℚ))]; simp [divisorPowerSum]
    have h1' : ∑ d ∈ n.divisors, (d : ℚ) = divisorPowerSum 1 n := by simp [divisorPowerSum]
    rw [h3, h2, h1, h1']
    ring
  rw [hLHS, hRHS] at h
  linarith

lemma conv11_2_eq (n : ℕ) (hn : 0 < n) :
    conv11_2 n = (1 / 12 : ℚ) * divisorPowerSum 3 n + (1 / 3 : ℚ) * sigma2 3 n +
      ((1 - 3 * (n : ℚ)) / 24) * divisorPowerSum 1 n + ((1 - 6 * (n : ℚ)) / 24) * sigma2 1 n := by
  let f : ℤ → ℤ → ℤ → ℤ → ℚ := fun a b x _ => if (2 : ℤ) ∣ x then (a : ℚ) * (b : ℚ) else 0
  have h := hosw_master n f
    (fun a b x _ => by dsimp only [f]; split_ifs <;> (push_cast; ring))
    (fun a b x _ => by dsimp only [f]; exact if_congr (show (2 : ℤ) ∣ (-x) ↔ (2 : ℤ) ∣ x by omega) rfl rfl)
  have hLHS :
      (∑ q ∈ quads n,
        (f (q.1.1 : ℤ) (q.1.2 : ℤ) (q.2.1 : ℤ) (-(q.2.2 : ℤ))
        - f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)
        + f (q.1.1 : ℤ) ((q.1.1 : ℤ) - (q.1.2 : ℤ)) ((q.2.1 : ℤ) + (q.2.2 : ℤ)) (q.2.2 : ℤ)
        - f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)
        + f ((q.1.2 : ℤ) - (q.1.1 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) + (q.2.2 : ℤ))
        - f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ)))) =
      4 * conv11_2 n - 2 * conv11 n - 4 * (if n % 2 = 0 then conv11 (n / 2) else 0) := by
    have hsimp : ∀ q ∈ quads n,
        (f (q.1.1 : ℤ) (q.1.2 : ℤ) (q.2.1 : ℤ) (-(q.2.2 : ℤ))
        - f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)
        + f (q.1.1 : ℤ) ((q.1.1 : ℤ) - (q.1.2 : ℤ)) ((q.2.1 : ℤ) + (q.2.2 : ℤ)) (q.2.2 : ℤ)
        - f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)
        + f ((q.1.2 : ℤ) - (q.1.1 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) + (q.2.2 : ℤ))
        - f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ))) =
        -2 * ((q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 1)
        + 2 * (if (2 : ℤ) ∣ (q.2.1 : ℤ) then (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 1 else 0)
        + 2 * (if (2 : ℤ) ∣ (q.2.2 : ℤ) then (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 1 else 0)
        - 4 * (if (2 : ℤ) ∣ (q.2.1 : ℤ) ∧ (2 : ℤ) ∣ (q.2.2 : ℤ) then (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 1 else 0) := by
      intro q _
      dsimp only [f]
      have hpar : (2 : ℤ) ∣ ((q.2.2 : ℤ) - (q.2.1 : ℤ)) ↔ (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
      simp only [hpar]
      have hind := even_add_indicator (q.2.1 : ℤ) (q.2.2 : ℤ)
      by_cases hx : (2 : ℤ) ∣ (q.2.1 : ℤ) <;> by_cases hy : (2 : ℤ) ∣ (q.2.2 : ℤ)
      · have hxy : (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := dvd_add hx hy
        simp [hx, hy, hxy]; ring
      · have hxy : ¬ (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
        simp [hx, hy, hxy]; try ring
      · have hxy : ¬ (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
        simp [hx, hy, hxy]; try ring
      · have hxy : (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
        simp [hx, hy, hxy]; ring
    rw [Finset.sum_congr rfl hsimp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hy_swap :
        ∑ q ∈ quads n, (if (2 : ℤ) ∣ (q.2.2 : ℤ) then (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 1 else 0) =
        ∑ q ∈ quads n, (if (2 : ℤ) ∣ (q.2.1 : ℤ) then (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 1 else 0) := by
      rw [sum_quads_swap n (fun a b x y => if (2 : ℤ) ∣ (y : ℤ) then (a : ℚ) ^ 1 * (b : ℚ) ^ 1 else 0)]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [hy_swap,
        sum_quads_eq_conv n (fun a => (a : ℚ) ^ 1) (fun b => (b : ℚ) ^ 1),
        sum_quads_even_x n (fun a => (a : ℚ) ^ 1) (fun b => (b : ℚ) ^ 1),
        sum_quads_even_xy n (fun a => (a : ℚ) ^ 1) (fun b => (b : ℚ) ^ 1)]
    have hxy_conv : (if n % 2 = 0 then ∑ q ∈ quads (n / 2), (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 1 else 0) =
        if n % 2 = 0 then conv11 (n / 2) else 0 := by
      split_ifs
      · exact sum_quads_eq_conv (n / 2) (fun a => (a : ℚ) ^ 1) (fun b => (b : ℚ) ^ 1)
      · rfl
    rw [hxy_conv]
    change -2 * conv11 n + 2 * conv11_2 n + 2 * conv11_2 n - 4 * (if n % 2 = 0 then conv11 (n / 2) else 0) = _
    ring
  have hRHS :
      (∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
        (f (d : ℤ) (d : ℤ) (k : ℤ) (-((n / d - k : ℕ) : ℤ))
        - f (k : ℤ) (-((n / d - k : ℕ) : ℤ)) (d : ℤ) (d : ℤ)
        + f (d : ℤ) 0 ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ)
        - f (k : ℤ) ((n / d : ℕ) : ℤ) 0 (d : ℤ)
        + f 0 (d : ℤ) (k : ℤ) ((n / d : ℕ) : ℤ)
        - f ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ) (d : ℤ) 0)) =
      (-1 / 2 : ℚ) * divisorPowerSum 3 n - (1 / 3 : ℚ) * sigma2 3 n +
      (1 / 2 : ℚ) * (n : ℚ) * divisorPowerSum 1 n - (1 / 6 : ℚ) * sigma2 1 n := by
    have hinner : ∀ d ∈ n.divisors,
        (∑ k ∈ Finset.Ico 1 (n / d),
          (f (d : ℤ) (d : ℤ) (k : ℤ) (-((n / d - k : ℕ) : ℤ))
          - f (k : ℤ) (-((n / d - k : ℕ) : ℤ)) (d : ℤ) (d : ℤ)
          + f (d : ℤ) 0 ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ)
          - f (k : ℤ) ((n / d : ℕ) : ℤ) 0 (d : ℤ)
          + f 0 (d : ℤ) (k : ℤ) ((n / d : ℕ) : ℤ)
          - f ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ) (d : ℤ) 0)) =
        (1 / 2 : ℚ) * (n : ℚ) * (d : ℚ) - (1 / 2 : ℚ) * (d : ℚ) ^ 2
        - (1 / 2 : ℚ) * (if (n / d) % 2 = 0 then (d : ℚ) ^ 2 else 0)
        - (1 / 2 : ℚ) * ((n / d : ℕ) : ℚ) ^ 3 + (1 / 2 : ℚ) * ((n / d : ℕ) : ℚ) ^ 2
        + (if (2 : ℤ) ∣ (d : ℤ) then
            (-1 / 3 : ℚ) * ((n / d : ℕ) : ℚ) ^ 3 + (1 / 2 : ℚ) * ((n / d : ℕ) : ℚ) ^ 2 - (1 / 6 : ℚ) * ((n / d : ℕ) : ℚ)
          else 0) := by
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
      have hnd : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
      have hterm : ∀ k ∈ Finset.Ico 1 (n / d),
          (f (d : ℤ) (d : ℤ) (k : ℤ) (-((n / d - k : ℕ) : ℤ))
          - f (k : ℤ) (-((n / d - k : ℕ) : ℤ)) (d : ℤ) (d : ℤ)
          + f (d : ℤ) 0 ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ)
          - f (k : ℤ) ((n / d : ℕ) : ℤ) 0 (d : ℤ)
          + f 0 (d : ℤ) (k : ℤ) ((n / d : ℕ) : ℤ)
          - f ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ) (d : ℤ) 0) =
          (d : ℚ) ^ 2 * (if (2 : ℤ) ∣ (k : ℤ) then (1 : ℚ) else 0)
          - ((n / d : ℕ) : ℚ) * (k : ℚ)
          + (if (2 : ℤ) ∣ (d : ℤ) then (1 : ℚ) else 0) *
            (-((k : ℚ) ^ 2) + 2 * ((n / d : ℕ) : ℚ) * (k : ℚ) - ((n / d : ℕ) : ℚ) ^ 2 * 1) := by
        intro k hk
        have hkle : k ≤ n / d := le_of_lt (Finset.mem_Ico.mp hk).2
        have hcast : ((n / d - k : ℕ) : ℚ) = ((n / d : ℕ) : ℚ) - (k : ℚ) := Nat.cast_sub hkle
        dsimp only [f]
        have h0 : (2 : ℤ) ∣ (0 : ℤ) := dvd_zero 2
        simp only [h0, ↓reduceIte, Int.cast_zero, Int.cast_natCast, Int.cast_neg, hcast]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_Ico_even _ hq1, sum_Ico_id _ hq1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
                 ← Finset.mul_sum, sum_Ico_sq _ hq1, sum_Ico_id _ hq1, sum_Ico_one _ hq1]
      split_ifs <;> linear_combination (1 / 2 : ℚ) * (d : ℚ) * hnd
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ d ∈ n.divisors, (d : ℚ) = divisorPowerSum 1 n := by simp [divisorPowerSum]
    have h2 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 2 = ∑ d ∈ n.divisors, (d : ℚ) ^ 2 :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 2)
    have h3 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 3 = divisorPowerSum 3 n :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 3)
    have hq2 : ∑ d ∈ n.divisors, (if (n / d) % 2 = 0 then (d : ℚ) ^ 2 else 0) =
        if n % 2 = 0 then ∑ d ∈ (n / 2).divisors, (d : ℚ) ^ 2 else 0 :=
      sum_divisors_even_quot n (fun d => (d : ℚ) ^ 2)
    have hd2 : ∑ d ∈ n.divisors, (if (2 : ℤ) ∣ (d : ℤ) then
          (-1 / 3 : ℚ) * ((n / d : ℕ) : ℚ) ^ 3 + (1 / 2 : ℚ) * ((n / d : ℕ) : ℚ) ^ 2 - (1 / 6 : ℚ) * ((n / d : ℕ) : ℚ)
        else 0) =
        if n % 2 = 0 then
          (-1 / 3 : ℚ) * divisorPowerSum 3 (n / 2) + (1 / 2 : ℚ) * (∑ d ∈ (n / 2).divisors, (d : ℚ) ^ 2)
          - (1 / 6 : ℚ) * divisorPowerSum 1 (n / 2)
        else 0 := by
      rw [sum_divisors_even_d n (fun q => (-1 / 3 : ℚ) * (q : ℚ) ^ 3 + (1 / 2 : ℚ) * (q : ℚ) ^ 2 - (1 / 6 : ℚ) * (q : ℚ))]
      split_ifs
      · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have ha : ∑ d ∈ (n / 2).divisors, (d : ℚ) ^ 3 = divisorPowerSum 3 (n / 2) := rfl
        have hb : ∑ d ∈ (n / 2).divisors, (d : ℚ) = divisorPowerSum 1 (n / 2) := by simp [divisorPowerSum]
        rw [ha, hb]
      · rfl
    rw [h1, h2, h3, hq2, hd2]
    dsimp only [sigma2]
    split_ifs <;> ring
  rw [hLHS, hRHS] at h
  have hc11 := conv11_eq n hn
  have hc11h : (if n % 2 = 0 then conv11 (n / 2) else 0) =
      (5 / 12 : ℚ) * sigma2 3 n + ((1 - 3 * (n : ℚ)) / 12) * sigma2 1 n := by
    dsimp only [sigma2]
    split_ifs with hev
    · have hpos : 0 < n / 2 := by omega
      have hh := conv11_eq (n / 2) hpos
      have h2n : ((n / 2 : ℕ) : ℚ) = (n : ℚ) / 2 := by
        have : 2 * (n / 2) = n := by omega
        have : 2 * ((n / 2 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast this
        linarith
      rw [hh, h2n]; ring
    · ring
  rw [hc11, hc11h] at h
  linarith

lemma conv13_eq (n : ℕ) (hn : 0 < n) :
    conv13 n = (7 / 80 : ℚ) * divisorPowerSum 5 n + ((1 - 3 * (n : ℚ)) / 24) * divisorPowerSum 3 n -
      (1 / 240 : ℚ) * divisorPowerSum 1 n := by
  have h := hosw_master n (fun a b _ _ => (a : ℚ) ^ 2 * (b : ℚ) ^ 2)
    (fun a b _ _ => by push_cast; ring) (fun _ _ _ _ => rfl)
  have hLHS :
      (∑ q ∈ quads n,
        (((q.1.1 : ℤ) : ℚ) ^ 2 * ((q.1.2 : ℤ) : ℚ) ^ 2
        - ((q.1.1 : ℤ) : ℚ) ^ 2 * ((-(q.1.2 : ℤ) : ℤ) : ℚ) ^ 2
        + ((q.1.1 : ℤ) : ℚ) ^ 2 * (((q.1.1 : ℤ) - (q.1.2 : ℤ) : ℤ) : ℚ) ^ 2
        - ((q.1.1 : ℤ) : ℚ) ^ 2 * (((q.1.1 : ℤ) + (q.1.2 : ℤ) : ℤ) : ℚ) ^ 2
        + (((q.1.2 : ℤ) - (q.1.1 : ℤ) : ℤ) : ℚ) ^ 2 * ((q.1.2 : ℤ) : ℚ) ^ 2
        - (((q.1.1 : ℤ) + (q.1.2 : ℤ) : ℤ) : ℚ) ^ 2 * ((q.1.2 : ℤ) : ℚ) ^ 2)) = -8 * conv13 n := by
    have hsimp : ∀ q ∈ quads n,
        (((q.1.1 : ℤ) : ℚ) ^ 2 * ((q.1.2 : ℤ) : ℚ) ^ 2
        - ((q.1.1 : ℤ) : ℚ) ^ 2 * ((-(q.1.2 : ℤ) : ℤ) : ℚ) ^ 2
        + ((q.1.1 : ℤ) : ℚ) ^ 2 * (((q.1.1 : ℤ) - (q.1.2 : ℤ) : ℤ) : ℚ) ^ 2
        - ((q.1.1 : ℤ) : ℚ) ^ 2 * (((q.1.1 : ℤ) + (q.1.2 : ℤ) : ℤ) : ℚ) ^ 2
        + (((q.1.2 : ℤ) - (q.1.1 : ℤ) : ℤ) : ℚ) ^ 2 * ((q.1.2 : ℤ) : ℚ) ^ 2
        - (((q.1.1 : ℤ) + (q.1.2 : ℤ) : ℤ) : ℚ) ^ 2 * ((q.1.2 : ℤ) : ℚ) ^ 2) =
        -4 * ((q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1) - 4 * ((q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 3) := by
      intro q _; push_cast; ring
    rw [Finset.sum_congr rfl hsimp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsw : ∑ q ∈ quads n, (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 =
        ∑ q ∈ quads n, (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 3 := by
      rw [sum_quads_swap n (fun a b _ _ => (a : ℚ) ^ 3 * (b : ℚ) ^ 1)]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsw, sum_quads_eq_conv n (fun a => (a : ℚ) ^ 1) (fun b => (b : ℚ) ^ 3)]
    change -4 * conv13 n - 4 * conv13 n = -8 * conv13 n
    ring
  have hRHS :
      (∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
        (((d : ℤ) : ℚ) ^ 2 * ((d : ℤ) : ℚ) ^ 2
        - ((k : ℤ) : ℚ) ^ 2 * ((-((n / d - k : ℕ) : ℤ) : ℤ) : ℚ) ^ 2
        + ((d : ℤ) : ℚ) ^ 2 * ((0 : ℤ) : ℚ) ^ 2
        - ((k : ℤ) : ℚ) ^ 2 * (((n / d : ℕ) : ℤ) : ℚ) ^ 2
        + ((0 : ℤ) : ℚ) ^ 2 * ((d : ℤ) : ℚ) ^ 2
        - (((n / d : ℕ) : ℤ) : ℚ) ^ 2 * (((n / d - k : ℕ) : ℤ) : ℚ) ^ 2)) =
      (-7 / 10 : ℚ) * divisorPowerSum 5 n + ((n : ℚ) - 1 / 3) * divisorPowerSum 3 n +
        (1 / 30 : ℚ) * divisorPowerSum 1 n := by
    have hinner : ∀ d ∈ n.divisors,
        (∑ k ∈ Finset.Ico 1 (n / d),
          (((d : ℤ) : ℚ) ^ 2 * ((d : ℤ) : ℚ) ^ 2
          - ((k : ℤ) : ℚ) ^ 2 * ((-((n / d - k : ℕ) : ℤ) : ℤ) : ℚ) ^ 2
          + ((d : ℤ) : ℚ) ^ 2 * ((0 : ℤ) : ℚ) ^ 2
          - ((k : ℤ) : ℚ) ^ 2 * (((n / d : ℕ) : ℤ) : ℚ) ^ 2
          + ((0 : ℤ) : ℚ) ^ 2 * ((d : ℤ) : ℚ) ^ 2
          - (((n / d : ℕ) : ℤ) : ℚ) ^ 2 * (((n / d - k : ℕ) : ℤ) : ℚ) ^ 2)) =
        (n : ℚ) * (d : ℚ) ^ 3 - (d : ℚ) ^ 4 - (7 / 10 : ℚ) * ((n / d : ℕ) : ℚ) ^ 5 +
          ((n / d : ℕ) : ℚ) ^ 4 - (1 / 3 : ℚ) * ((n / d : ℕ) : ℚ) ^ 3 + (1 / 30 : ℚ) * ((n / d : ℕ) : ℚ) := by
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
      have hnd : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
      have hterm : ∀ k ∈ Finset.Ico 1 (n / d),
          (((d : ℤ) : ℚ) ^ 2 * ((d : ℤ) : ℚ) ^ 2
          - ((k : ℤ) : ℚ) ^ 2 * ((-((n / d - k : ℕ) : ℤ) : ℤ) : ℚ) ^ 2
          + ((d : ℤ) : ℚ) ^ 2 * ((0 : ℤ) : ℚ) ^ 2
          - ((k : ℤ) : ℚ) ^ 2 * (((n / d : ℕ) : ℤ) : ℚ) ^ 2
          + ((0 : ℤ) : ℚ) ^ 2 * ((d : ℤ) : ℚ) ^ 2
          - (((n / d : ℕ) : ℤ) : ℚ) ^ 2 * (((n / d - k : ℕ) : ℤ) : ℚ) ^ 2) =
          ((d : ℚ) ^ 4 - ((n / d : ℕ) : ℚ) ^ 4) * 1
          + (2 * ((n / d : ℕ) : ℚ) ^ 3) * (k : ℚ)
          - (3 * ((n / d : ℕ) : ℚ) ^ 2) * (k : ℚ) ^ 2
          + (2 * ((n / d : ℕ) : ℚ)) * (k : ℚ) ^ 3
          - (k : ℚ) ^ 4 := by
        intro k hk
        have hkle : k ≤ n / d := le_of_lt (Finset.mem_Ico.mp hk).2
        simp only [Int.cast_natCast, Int.cast_neg, Int.cast_zero, Int.cast_sub, Nat.cast_sub hkle]
        ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                 sum_Ico_one _ hq1, sum_Ico_id _ hq1, sum_Ico_sq _ hq1, sum_Ico_cube _ hq1, sum_Ico_pow4 _ hq1]
      linear_combination (d : ℚ) ^ 3 * hnd
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h5 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 5 = divisorPowerSum 5 n :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 5)
    have h4 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 4 = ∑ d ∈ n.divisors, (d : ℚ) ^ 4 :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 4)
    have h3 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 3 = divisorPowerSum 3 n :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 3)
    have h3' : ∑ d ∈ n.divisors, (d : ℚ) ^ 3 = divisorPowerSum 3 n := rfl
    have h1 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) = divisorPowerSum 1 n := by
      rw [sum_divisors_div n (fun d => (d : ℚ))]; simp [divisorPowerSum]
    rw [h5, h4, h3, h3', h1]
    ring
  rw [hLHS, hRHS] at h
  linarith

lemma conv31_2_eq (n : ℕ) (hn : 0 < n) :
    conv31_2 n = (1 / 240 : ℚ) * divisorPowerSum 5 n + (1 / 12 : ℚ) * sigma2 5 n +
      ((1 - 3 * (n : ℚ)) / 24) * sigma2 3 n - (1 / 240 : ℚ) * divisorPowerSum 1 n := by
  let f : ℤ → ℤ → ℤ → ℤ → ℚ := fun a b x _ => if (2 : ℤ) ∣ x then (a : ℚ) ^ 2 * (b : ℚ) ^ 2 else 0
  have h := hosw_master n f
    (fun a b x _ => by dsimp only [f]; split_ifs <;> (push_cast; ring))
    (fun a b x _ => by dsimp only [f]; exact if_congr (show (2 : ℤ) ∣ (-x) ↔ (2 : ℤ) ∣ x by omega) rfl rfl)
  have hLHS :
      (∑ q ∈ quads n,
        (f (q.1.1 : ℤ) (q.1.2 : ℤ) (q.2.1 : ℤ) (-(q.2.2 : ℤ))
        - f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)
        + f (q.1.1 : ℤ) ((q.1.1 : ℤ) - (q.1.2 : ℤ)) ((q.2.1 : ℤ) + (q.2.2 : ℤ)) (q.2.2 : ℤ)
        - f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)
        + f ((q.1.2 : ℤ) - (q.1.1 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) + (q.2.2 : ℤ))
        - f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ)))) =
      4 * conv31_2 n - 4 * conv13 n - 8 * (if n % 2 = 0 then conv13 (n / 2) else 0) := by
    have hsimp : ∀ q ∈ quads n,
        (f (q.1.1 : ℤ) (q.1.2 : ℤ) (q.2.1 : ℤ) (-(q.2.2 : ℤ))
        - f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)
        + f (q.1.1 : ℤ) ((q.1.1 : ℤ) - (q.1.2 : ℤ)) ((q.2.1 : ℤ) + (q.2.2 : ℤ)) (q.2.2 : ℤ)
        - f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)
        + f ((q.1.2 : ℤ) - (q.1.1 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) + (q.2.2 : ℤ))
        - f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ))) =
        -4 * ((q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1)
        + 4 * (if (2 : ℤ) ∣ (q.2.1 : ℤ) then (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 else 0)
        + 4 * (if (2 : ℤ) ∣ (q.2.2 : ℤ) then (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 else 0)
        - 4 * (if (2 : ℤ) ∣ (q.2.1 : ℤ) then (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 3 else 0)
        - 8 * (if (2 : ℤ) ∣ (q.2.1 : ℤ) ∧ (2 : ℤ) ∣ (q.2.2 : ℤ) then (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 else 0) := by
      intro q _
      dsimp only [f]
      have hpar : (2 : ℤ) ∣ ((q.2.2 : ℤ) - (q.2.1 : ℤ)) ↔ (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
      simp only [hpar]
      by_cases hx : (2 : ℤ) ∣ (q.2.1 : ℤ) <;> by_cases hy : (2 : ℤ) ∣ (q.2.2 : ℤ)
      · have hxy : (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := dvd_add hx hy
        simp [hx, hy, hxy]; ring
      · have hxy : ¬ (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
        simp [hx, hy, hxy]; try ring
      · have hxy : ¬ (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
        simp [hx, hy, hxy]; try ring
      · have hxy : (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
        simp [hx, hy, hxy]; ring
    rw [Finset.sum_congr rfl hsimp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsw1 : ∑ q ∈ quads n, (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 =
        ∑ q ∈ quads n, (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 3 := by
      rw [sum_quads_swap n (fun a b _ _ => (a : ℚ) ^ 3 * (b : ℚ) ^ 1)]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hsw2 :
        ∑ q ∈ quads n, (if (2 : ℤ) ∣ (q.2.2 : ℤ) then (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 else 0) =
        ∑ q ∈ quads n, (if (2 : ℤ) ∣ (q.2.1 : ℤ) then (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 3 else 0) := by
      rw [sum_quads_swap n (fun a b _ y => if (2 : ℤ) ∣ (y : ℤ) then (a : ℚ) ^ 3 * (b : ℚ) ^ 1 else 0)]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [hsw1, hsw2,
        sum_quads_eq_conv n (fun a => (a : ℚ) ^ 1) (fun b => (b : ℚ) ^ 3),
        sum_quads_even_x n (fun a => (a : ℚ) ^ 3) (fun b => (b : ℚ) ^ 1),
        sum_quads_even_xy n (fun a => (a : ℚ) ^ 3) (fun b => (b : ℚ) ^ 1)]
    have hxy_conv :
        (if n % 2 = 0 then ∑ q ∈ quads (n / 2), (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 else 0) =
        if n % 2 = 0 then conv13 (n / 2) else 0 := by
      split_ifs
      · rw [sum_quads_swap (n / 2) (fun a b _ _ => (a : ℚ) ^ 3 * (b : ℚ) ^ 1)]
        have hc : ∑ q ∈ quads (n / 2), (q.1.2 : ℚ) ^ 3 * (q.1.1 : ℚ) ^ 1 =
            ∑ q ∈ quads (n / 2), (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 3 :=
          Finset.sum_congr rfl fun q _ => by ring
        rw [hc, sum_quads_eq_conv (n / 2) (fun a => (a : ℚ) ^ 1) (fun b => (b : ℚ) ^ 3)]; rfl
      · rfl
    rw [hxy_conv]
    change -4 * conv13 n + 4 * conv31_2 n + 4 * _ - 4 * _ - 8 * (if n % 2 = 0 then conv13 (n / 2) else 0) = _
    ring
  have hRHS :
      (∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
        (f (d : ℤ) (d : ℤ) (k : ℤ) (-((n / d - k : ℕ) : ℤ))
        - f (k : ℤ) (-((n / d - k : ℕ) : ℤ)) (d : ℤ) (d : ℤ)
        + f (d : ℤ) 0 ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ)
        - f (k : ℤ) ((n / d : ℕ) : ℤ) 0 (d : ℤ)
        + f 0 (d : ℤ) (k : ℤ) ((n / d : ℕ) : ℤ)
        - f ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ) (d : ℤ) 0)) =
      (-1 / 3 : ℚ) * divisorPowerSum 5 n - (11 / 30 : ℚ) * sigma2 5 n +
      (1 / 2 : ℚ) * (n : ℚ) * divisorPowerSum 3 n - (1 / 6 : ℚ) * divisorPowerSum 3 n -
      (1 / 6 : ℚ) * sigma2 3 n + (1 / 30 : ℚ) * sigma2 1 n := by
    have hinner : ∀ d ∈ n.divisors,
        (∑ k ∈ Finset.Ico 1 (n / d),
          (f (d : ℤ) (d : ℤ) (k : ℤ) (-((n / d - k : ℕ) : ℤ))
          - f (k : ℤ) (-((n / d - k : ℕ) : ℤ)) (d : ℤ) (d : ℤ)
          + f (d : ℤ) 0 ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ)
          - f (k : ℤ) ((n / d : ℕ) : ℤ) 0 (d : ℤ)
          + f 0 (d : ℤ) (k : ℤ) ((n / d : ℕ) : ℤ)
          - f ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ) (d : ℤ) 0)) =
        (1 / 2 : ℚ) * (n : ℚ) * (d : ℚ) ^ 3 - (1 / 2 : ℚ) * (d : ℚ) ^ 4
        - (1 / 2 : ℚ) * (if (n / d) % 2 = 0 then (d : ℚ) ^ 4 else 0)
        - (1 / 3 : ℚ) * ((n / d : ℕ) : ℚ) ^ 5 + (1 / 2 : ℚ) * ((n / d : ℕ) : ℚ) ^ 4
        - (1 / 6 : ℚ) * ((n / d : ℕ) : ℚ) ^ 3
        + (if (2 : ℤ) ∣ (d : ℤ) then
            (-11 / 30 : ℚ) * ((n / d : ℕ) : ℚ) ^ 5 + (1 / 2 : ℚ) * ((n / d : ℕ) : ℚ) ^ 4
            - (1 / 6 : ℚ) * ((n / d : ℕ) : ℚ) ^ 3 + (1 / 30 : ℚ) * ((n / d : ℕ) : ℚ)
          else 0) := by
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
      have hnd : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
      have hterm : ∀ k ∈ Finset.Ico 1 (n / d),
          (f (d : ℤ) (d : ℤ) (k : ℤ) (-((n / d - k : ℕ) : ℤ))
          - f (k : ℤ) (-((n / d - k : ℕ) : ℤ)) (d : ℤ) (d : ℤ)
          + f (d : ℤ) 0 ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ)
          - f (k : ℤ) ((n / d : ℕ) : ℤ) 0 (d : ℤ)
          + f 0 (d : ℤ) (k : ℤ) ((n / d : ℕ) : ℤ)
          - f ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ) (d : ℤ) 0) =
          (d : ℚ) ^ 4 * (if (2 : ℤ) ∣ (k : ℤ) then (1 : ℚ) else 0)
          - ((n / d : ℕ) : ℚ) ^ 2 * (k : ℚ) ^ 2
          + (if (2 : ℤ) ∣ (d : ℤ) then (1 : ℚ) else 0) *
            (-(((n / d : ℕ) : ℚ) ^ 4 * 1) + (2 * ((n / d : ℕ) : ℚ) ^ 3) * (k : ℚ)
            - (2 * ((n / d : ℕ) : ℚ) ^ 2) * (k : ℚ) ^ 2 + (2 * ((n / d : ℕ) : ℚ)) * (k : ℚ) ^ 3 - (k : ℚ) ^ 4) := by
        intro k hk
        have hkle : k ≤ n / d := le_of_lt (Finset.mem_Ico.mp hk).2
        have hcast : ((n / d - k : ℕ) : ℚ) = ((n / d : ℕ) : ℚ) - (k : ℚ) := Nat.cast_sub hkle
        dsimp only [f]
        have h0 : (2 : ℤ) ∣ (0 : ℤ) := dvd_zero 2
        simp only [h0, ↓reduceIte, Int.cast_zero, Int.cast_natCast, Int.cast_neg, hcast]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_Ico_even _ hq1, sum_Ico_sq _ hq1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
                 ← Finset.mul_sum, sum_Ico_one _ hq1, sum_Ico_id _ hq1, sum_Ico_sq _ hq1,
                 sum_Ico_cube _ hq1, sum_Ico_pow4 _ hq1]
      split_ifs <;> linear_combination (1 / 2 : ℚ) * (d : ℚ) ^ 3 * hnd
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h5 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 5 = divisorPowerSum 5 n :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 5)
    have h4 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 4 = ∑ d ∈ n.divisors, (d : ℚ) ^ 4 :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 4)
    have h3 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 3 = divisorPowerSum 3 n :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 3)
    have h3' : ∑ d ∈ n.divisors, (d : ℚ) ^ 3 = divisorPowerSum 3 n := rfl
    have hq4 : ∑ d ∈ n.divisors, (if (n / d) % 2 = 0 then (d : ℚ) ^ 4 else 0) =
        if n % 2 = 0 then ∑ d ∈ (n / 2).divisors, (d : ℚ) ^ 4 else 0 :=
      sum_divisors_even_quot n (fun d => (d : ℚ) ^ 4)
    have hd4 : ∑ d ∈ n.divisors, (if (2 : ℤ) ∣ (d : ℤ) then
          (-11 / 30 : ℚ) * ((n / d : ℕ) : ℚ) ^ 5 + (1 / 2 : ℚ) * ((n / d : ℕ) : ℚ) ^ 4
          - (1 / 6 : ℚ) * ((n / d : ℕ) : ℚ) ^ 3 + (1 / 30 : ℚ) * ((n / d : ℕ) : ℚ)
        else 0) =
        if n % 2 = 0 then
          (-11 / 30 : ℚ) * divisorPowerSum 5 (n / 2) + (1 / 2 : ℚ) * (∑ d ∈ (n / 2).divisors, (d : ℚ) ^ 4)
          - (1 / 6 : ℚ) * divisorPowerSum 3 (n / 2) + (1 / 30 : ℚ) * divisorPowerSum 1 (n / 2)
        else 0 := by
      rw [sum_divisors_even_d n (fun q => (-11 / 30 : ℚ) * (q : ℚ) ^ 5 + (1 / 2 : ℚ) * (q : ℚ) ^ 4
          - (1 / 6 : ℚ) * (q : ℚ) ^ 3 + (1 / 30 : ℚ) * (q : ℚ))]
      split_ifs
      · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have ha : ∑ d ∈ (n / 2).divisors, (d : ℚ) ^ 5 = divisorPowerSum 5 (n / 2) := rfl
        have hb : ∑ d ∈ (n / 2).divisors, (d : ℚ) ^ 3 = divisorPowerSum 3 (n / 2) := rfl
        have hc : ∑ d ∈ (n / 2).divisors, (d : ℚ) = divisorPowerSum 1 (n / 2) := by simp [divisorPowerSum]
        rw [ha, hb, hc]
      · rfl
    rw [h5, h4, h3, h3', hq4, hd4]
    dsimp only [sigma2]
    split_ifs <;> ring
  rw [hLHS, hRHS] at h
  have hc13 := conv13_eq n hn
  have hc13h : (if n % 2 = 0 then conv13 (n / 2) else 0) =
      (7 / 80 : ℚ) * sigma2 5 n + ((2 - 3 * (n : ℚ)) / 48) * sigma2 3 n - (1 / 240 : ℚ) * sigma2 1 n := by
    dsimp only [sigma2]
    split_ifs with hev
    · have hpos : 0 < n / 2 := by omega
      have hh := conv13_eq (n / 2) hpos
      have h2n : ((n / 2 : ℕ) : ℚ) = (n : ℚ) / 2 := by
        have : 2 * (n / 2) = n := by omega
        have : 2 * ((n / 2 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast this
        linarith
      rw [hh, h2n]; ring
    · ring
  rw [hc13, hc13h] at h
  linarith

lemma conv13_2_eq (n : ℕ) (hn : 0 < n) :
    conv13_2 n = (1 / 48 : ℚ) * divisorPowerSum 5 n + (1 / 15 : ℚ) * sigma2 5 n +
      ((2 - 3 * (n : ℚ)) / 48) * divisorPowerSum 3 n - (1 / 240 : ℚ) * sigma2 1 n := by
  let f : ℤ → ℤ → ℤ → ℤ → ℚ := fun a b x _ => if (2 : ℤ) ∣ x then (a : ℚ) ^ 3 * (b : ℚ) else 0
  have h := hosw_master n f
    (fun a b x _ => by dsimp only [f]; split_ifs <;> (push_cast; ring))
    (fun a b x _ => by dsimp only [f]; exact if_congr (show (2 : ℤ) ∣ (-x) ↔ (2 : ℤ) ∣ x by omega) rfl rfl)
  have hLHS :
      (∑ q ∈ quads n,
        (f (q.1.1 : ℤ) (q.1.2 : ℤ) (q.2.1 : ℤ) (-(q.2.2 : ℤ))
        - f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)
        + f (q.1.1 : ℤ) ((q.1.1 : ℤ) - (q.1.2 : ℤ)) ((q.2.1 : ℤ) + (q.2.2 : ℤ)) (q.2.2 : ℤ)
        - f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)
        + f ((q.1.2 : ℤ) - (q.1.1 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) + (q.2.2 : ℤ))
        - f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ)))) =
      2 * conv31_2 n - 4 * conv13_2 n - 2 * conv13 n - 4 * (if n % 2 = 0 then conv13 (n / 2) else 0) := by
    have hsimp : ∀ q ∈ quads n,
        (f (q.1.1 : ℤ) (q.1.2 : ℤ) (q.2.1 : ℤ) (-(q.2.2 : ℤ))
        - f (q.1.1 : ℤ) (-(q.1.2 : ℤ)) (q.2.1 : ℤ) (q.2.2 : ℤ)
        + f (q.1.1 : ℤ) ((q.1.1 : ℤ) - (q.1.2 : ℤ)) ((q.2.1 : ℤ) + (q.2.2 : ℤ)) (q.2.2 : ℤ)
        - f (q.1.1 : ℤ) ((q.1.1 : ℤ) + (q.1.2 : ℤ)) ((q.2.2 : ℤ) - (q.2.1 : ℤ)) (q.2.2 : ℤ)
        + f ((q.1.2 : ℤ) - (q.1.1 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) + (q.2.2 : ℤ))
        - f ((q.1.1 : ℤ) + (q.1.2 : ℤ)) (q.1.2 : ℤ) (q.2.1 : ℤ) ((q.2.1 : ℤ) - (q.2.2 : ℤ))) =
        -2 * ((q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1)
        + 2 * (if (2 : ℤ) ∣ (q.2.1 : ℤ) then (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 else 0)
        + 2 * (if (2 : ℤ) ∣ (q.2.2 : ℤ) then (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 else 0)
        - 6 * (if (2 : ℤ) ∣ (q.2.1 : ℤ) then (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 3 else 0)
        - 4 * (if (2 : ℤ) ∣ (q.2.1 : ℤ) ∧ (2 : ℤ) ∣ (q.2.2 : ℤ) then (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 else 0) := by
      intro q _
      dsimp only [f]
      have hpar : (2 : ℤ) ∣ ((q.2.2 : ℤ) - (q.2.1 : ℤ)) ↔ (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
      simp only [hpar]
      by_cases hx : (2 : ℤ) ∣ (q.2.1 : ℤ) <;> by_cases hy : (2 : ℤ) ∣ (q.2.2 : ℤ)
      · have hxy : (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := dvd_add hx hy
        simp [hx, hy, hxy]; ring
      · have hxy : ¬ (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
        simp [hx, hy, hxy]; try ring
      · have hxy : ¬ (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
        simp [hx, hy, hxy]; try ring
      · have hxy : (2 : ℤ) ∣ ((q.2.1 : ℤ) + (q.2.2 : ℤ)) := by omega
        simp [hx, hy, hxy]; ring
    rw [Finset.sum_congr rfl hsimp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsw1 : ∑ q ∈ quads n, (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 =
        ∑ q ∈ quads n, (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 3 := by
      rw [sum_quads_swap n (fun a b _ _ => (a : ℚ) ^ 3 * (b : ℚ) ^ 1)]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hsw2 :
        ∑ q ∈ quads n, (if (2 : ℤ) ∣ (q.2.2 : ℤ) then (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 else 0) =
        ∑ q ∈ quads n, (if (2 : ℤ) ∣ (q.2.1 : ℤ) then (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 3 else 0) := by
      rw [sum_quads_swap n (fun a b _ y => if (2 : ℤ) ∣ (y : ℤ) then (a : ℚ) ^ 3 * (b : ℚ) ^ 1 else 0)]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [hsw1, hsw2,
        sum_quads_eq_conv n (fun a => (a : ℚ) ^ 1) (fun b => (b : ℚ) ^ 3),
        sum_quads_even_x n (fun a => (a : ℚ) ^ 3) (fun b => (b : ℚ) ^ 1),
        sum_quads_even_x n (fun a => (a : ℚ) ^ 1) (fun b => (b : ℚ) ^ 3),
        sum_quads_even_xy n (fun a => (a : ℚ) ^ 3) (fun b => (b : ℚ) ^ 1)]
    have hxy_conv :
        (if n % 2 = 0 then ∑ q ∈ quads (n / 2), (q.1.1 : ℚ) ^ 3 * (q.1.2 : ℚ) ^ 1 else 0) =
        if n % 2 = 0 then conv13 (n / 2) else 0 := by
      split_ifs
      · rw [sum_quads_swap (n / 2) (fun a b _ _ => (a : ℚ) ^ 3 * (b : ℚ) ^ 1)]
        have hc : ∑ q ∈ quads (n / 2), (q.1.2 : ℚ) ^ 3 * (q.1.1 : ℚ) ^ 1 =
            ∑ q ∈ quads (n / 2), (q.1.1 : ℚ) ^ 1 * (q.1.2 : ℚ) ^ 3 :=
          Finset.sum_congr rfl fun q _ => by ring
        rw [hc, sum_quads_eq_conv (n / 2) (fun a => (a : ℚ) ^ 1) (fun b => (b : ℚ) ^ 3)]; rfl
      · rfl
    rw [hxy_conv]
    change -2 * conv13 n + 2 * conv31_2 n + 2 * conv13_2 n - 6 * conv13_2 n -
        4 * (if n % 2 = 0 then conv13 (n / 2) else 0) = _
    ring
  have hRHS :
      (∑ d ∈ n.divisors, ∑ k ∈ Finset.Ico 1 (n / d),
        (f (d : ℤ) (d : ℤ) (k : ℤ) (-((n / d - k : ℕ) : ℤ))
        - f (k : ℤ) (-((n / d - k : ℕ) : ℤ)) (d : ℤ) (d : ℤ)
        + f (d : ℤ) 0 ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ)
        - f (k : ℤ) ((n / d : ℕ) : ℤ) 0 (d : ℤ)
        + f 0 (d : ℤ) (k : ℤ) ((n / d : ℕ) : ℤ)
        - f ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ) (d : ℤ) 0)) =
      (-1 / 4 : ℚ) * divisorPowerSum 5 n - (9 / 20 : ℚ) * sigma2 5 n +
      (1 / 2 : ℚ) * (n : ℚ) * divisorPowerSum 3 n - (1 / 4 : ℚ) * divisorPowerSum 3 n -
      (1 / 12 : ℚ) * sigma2 3 n + (1 / 30 : ℚ) * sigma2 1 n := by
    have hinner : ∀ d ∈ n.divisors,
        (∑ k ∈ Finset.Ico 1 (n / d),
          (f (d : ℤ) (d : ℤ) (k : ℤ) (-((n / d - k : ℕ) : ℤ))
          - f (k : ℤ) (-((n / d - k : ℕ) : ℤ)) (d : ℤ) (d : ℤ)
          + f (d : ℤ) 0 ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ)
          - f (k : ℤ) ((n / d : ℕ) : ℤ) 0 (d : ℤ)
          + f 0 (d : ℤ) (k : ℤ) ((n / d : ℕ) : ℤ)
          - f ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ) (d : ℤ) 0)) =
        (1 / 2 : ℚ) * (n : ℚ) * (d : ℚ) ^ 3 - (1 / 2 : ℚ) * (d : ℚ) ^ 4
        - (1 / 2 : ℚ) * (if (n / d) % 2 = 0 then (d : ℚ) ^ 4 else 0)
        - (1 / 4 : ℚ) * ((n / d : ℕ) : ℚ) ^ 5 + (1 / 2 : ℚ) * ((n / d : ℕ) : ℚ) ^ 4
        - (1 / 4 : ℚ) * ((n / d : ℕ) : ℚ) ^ 3
        + (if (2 : ℤ) ∣ (d : ℤ) then
            (-9 / 20 : ℚ) * ((n / d : ℕ) : ℚ) ^ 5 + (1 / 2 : ℚ) * ((n / d : ℕ) : ℚ) ^ 4
            - (1 / 12 : ℚ) * ((n / d : ℕ) : ℚ) ^ 3 + (1 / 30 : ℚ) * ((n / d : ℕ) : ℚ)
          else 0) := by
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
      have hnd : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
      have hterm : ∀ k ∈ Finset.Ico 1 (n / d),
          (f (d : ℤ) (d : ℤ) (k : ℤ) (-((n / d - k : ℕ) : ℤ))
          - f (k : ℤ) (-((n / d - k : ℕ) : ℤ)) (d : ℤ) (d : ℤ)
          + f (d : ℤ) 0 ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ)
          - f (k : ℤ) ((n / d : ℕ) : ℤ) 0 (d : ℤ)
          + f 0 (d : ℤ) (k : ℤ) ((n / d : ℕ) : ℤ)
          - f ((n / d : ℕ) : ℤ) ((n / d - k : ℕ) : ℤ) (d : ℤ) 0) =
          (d : ℚ) ^ 4 * (if (2 : ℤ) ∣ (k : ℤ) then (1 : ℚ) else 0)
          - ((n / d : ℕ) : ℚ) * (k : ℚ) ^ 3
          + (if (2 : ℤ) ∣ (d : ℤ) then (1 : ℚ) else 0) *
            (-(((n / d : ℕ) : ℚ) ^ 4 * 1) + ((n / d : ℕ) : ℚ) ^ 3 * (k : ℚ)
            + ((n / d : ℕ) : ℚ) * (k : ℚ) ^ 3 - (k : ℚ) ^ 4) := by
        intro k hk
        have hkle : k ≤ n / d := le_of_lt (Finset.mem_Ico.mp hk).2
        have hcast : ((n / d - k : ℕ) : ℚ) = ((n / d : ℕ) : ℚ) - (k : ℚ) := Nat.cast_sub hkle
        dsimp only [f]
        have h0 : (2 : ℤ) ∣ (0 : ℤ) := dvd_zero 2
        simp only [h0, ↓reduceIte, Int.cast_zero, Int.cast_natCast, Int.cast_neg, hcast]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_Ico_even _ hq1, sum_Ico_cube _ hq1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
                 ← Finset.mul_sum, sum_Ico_one _ hq1, sum_Ico_id _ hq1,
                 sum_Ico_cube _ hq1, sum_Ico_pow4 _ hq1]
      split_ifs <;> linear_combination (1 / 2 : ℚ) * (d : ℚ) ^ 3 * hnd
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h5 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 5 = divisorPowerSum 5 n :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 5)
    have h4 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 4 = ∑ d ∈ n.divisors, (d : ℚ) ^ 4 :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 4)
    have h3 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ 3 = divisorPowerSum 3 n :=
      sum_divisors_div n (fun d => (d : ℚ) ^ 3)
    have h3' : ∑ d ∈ n.divisors, (d : ℚ) ^ 3 = divisorPowerSum 3 n := rfl
    have hq4 : ∑ d ∈ n.divisors, (if (n / d) % 2 = 0 then (d : ℚ) ^ 4 else 0) =
        if n % 2 = 0 then ∑ d ∈ (n / 2).divisors, (d : ℚ) ^ 4 else 0 :=
      sum_divisors_even_quot n (fun d => (d : ℚ) ^ 4)
    have hd4 : ∑ d ∈ n.divisors, (if (2 : ℤ) ∣ (d : ℤ) then
          (-9 / 20 : ℚ) * ((n / d : ℕ) : ℚ) ^ 5 + (1 / 2 : ℚ) * ((n / d : ℕ) : ℚ) ^ 4
          - (1 / 12 : ℚ) * ((n / d : ℕ) : ℚ) ^ 3 + (1 / 30 : ℚ) * ((n / d : ℕ) : ℚ)
        else 0) =
        if n % 2 = 0 then
          (-9 / 20 : ℚ) * divisorPowerSum 5 (n / 2) + (1 / 2 : ℚ) * (∑ d ∈ (n / 2).divisors, (d : ℚ) ^ 4)
          - (1 / 12 : ℚ) * divisorPowerSum 3 (n / 2) + (1 / 30 : ℚ) * divisorPowerSum 1 (n / 2)
        else 0 := by
      rw [sum_divisors_even_d n (fun q => (-9 / 20 : ℚ) * (q : ℚ) ^ 5 + (1 / 2 : ℚ) * (q : ℚ) ^ 4
          - (1 / 12 : ℚ) * (q : ℚ) ^ 3 + (1 / 30 : ℚ) * (q : ℚ))]
      split_ifs
      · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have ha : ∑ d ∈ (n / 2).divisors, (d : ℚ) ^ 5 = divisorPowerSum 5 (n / 2) := rfl
        have hb : ∑ d ∈ (n / 2).divisors, (d : ℚ) ^ 3 = divisorPowerSum 3 (n / 2) := rfl
        have hc : ∑ d ∈ (n / 2).divisors, (d : ℚ) = divisorPowerSum 1 (n / 2) := by simp [divisorPowerSum]
        rw [ha, hb, hc]
      · rfl
    rw [h5, h4, h3, h3', hq4, hd4]
    dsimp only [sigma2]
    split_ifs <;> ring
  rw [hLHS, hRHS] at h
  have hc13 := conv13_eq n hn
  have hc31 := conv31_2_eq n hn
  have hc13h : (if n % 2 = 0 then conv13 (n / 2) else 0) =
      (7 / 80 : ℚ) * sigma2 5 n + ((2 - 3 * (n : ℚ)) / 48) * sigma2 3 n - (1 / 240 : ℚ) * sigma2 1 n := by
    dsimp only [sigma2]
    split_ifs with hev
    · have hpos : 0 < n / 2 := by omega
      have hh := conv13_eq (n / 2) hpos
      have h2n : ((n / 2 : ℕ) : ℚ) = (n : ℚ) / 2 := by
        have : 2 * (n / 2) = n := by omega
        have : 2 * ((n / 2 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast this
        linarith
      rw [hh, h2n]; ring
    · ring
  rw [hc13, hc31, hc13h] at h
  linarith

/-! #### Deriving the 3 ODEs `(Eq A)`, `(Eq B)`, `(Eq C)` on `QSeries` -/

noncomputable def expand2 (f : QSeries) : QSeries :=
  PowerSeries.mk fun n => if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0

@[simp] lemma coeff_expand2 (f : QSeries) (n : ℕ) :
    PowerSeries.coeff n (expand2 f) = if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0 := by
  simp [expand2]

lemma expand2_add (f g : QSeries) : expand2 (f + g) = expand2 f + expand2 g := by
  ext n; simp; split_ifs <;> ring

lemma expand2_sub (f g : QSeries) : expand2 (f - g) = expand2 f - expand2 g := by
  ext n; simp; split_ifs <;> ring

lemma expand2_C_mul (c : ℚ) (f : QSeries) :
    expand2 (PowerSeries.C c * f) = PowerSeries.C c * expand2 f := by
  ext n; simp

lemma expand2_mul (f g : QSeries) : expand2 (f * g) = expand2 f * expand2 g := by
  ext n
  rw [coeff_expand2, PowerSeries.coeff_mul]
  by_cases hev : n % 2 = 0
  · rw [if_pos hev, PowerSeries.coeff_mul]
    have hfilt :
        ∑ x ∈ Finset.antidiagonal n, PowerSeries.coeff x.1 (expand2 f) * PowerSeries.coeff x.2 (expand2 g) =
        ∑ x ∈ (Finset.antidiagonal n).filter (fun x => x.1 % 2 = 0 ∧ x.2 % 2 = 0),
          PowerSeries.coeff (x.1 / 2) f * PowerSeries.coeff (x.2 / 2) g := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [coeff_expand2]
      by_cases h1 : x.1 % 2 = 0 <;> by_cases h2 : x.2 % 2 = 0 <;> simp [h1, h2]
    rw [hfilt]
    refine Finset.sum_nbij' (fun x => (2 * x.1, 2 * x.2)) (fun x => (x.1 / 2, x.2 / 2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_antidiagonal, Finset.mem_filter] at hab ⊢
      exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab ⊢
      omega
    · rintro ⟨a, b⟩ _; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter] at hab
      simp only [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rintro ⟨a, b⟩ _; simp
  · rw [if_neg hev, PowerSeries.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxy : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    simp only [coeff_expand2]
    by_cases h1 : x.1 % 2 = 0
    · have h2 : x.2 % 2 ≠ 0 := by omega
      simp [h1, h2]
    · simp [h1]

lemma theta_expand2 (f : QSeries) : theta (expand2 f) = 2 * expand2 (theta f) := by
  ext n
  rw [coeff_theta, coeff_expand2,
      show (2 : QSeries) * expand2 (theta f) = PowerSeries.C (2 : ℚ) * expand2 (theta f) by rw [map_ofNat],
      PowerSeries.coeff_C_mul, coeff_expand2, coeff_theta]
  split_ifs with hev
  · have h2n : 2 * ((n / 2 : ℕ) : ℚ) = (n : ℚ) := by
      have : 2 * (n / 2) = n := by omega
      exact_mod_cast this
    linear_combination -PowerSeries.coeff (n / 2) f * h2n
  · ring

lemma phiZero_eq_expand2_E2 : phiZero = 2 * expand2 eisensteinTwo - eisensteinTwo := by
  ext n
  rw [map_sub,
      show (2 : QSeries) * expand2 eisensteinTwo = PowerSeries.C (2 : ℚ) * expand2 eisensteinTwo by rw [map_ofNat],
      PowerSeries.coeff_C_mul, coeff_expand2]
  cases n with
  | zero => simp [phiZero, eisensteinTwo]; norm_num
  | succ m =>
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [phiZero, eisensteinTwo, PowerSeries.coeff_mk, hne, ↓reduceIte]
      split_ifs with hev hhalf
      · omega
      · ring
      · ring

lemma sum_antidiagonal_split' {n : ℕ} (hn : 0 < n) (g : ℕ → ℕ → ℚ) :
    ∑ x ∈ Finset.antidiagonal n, g x.1 x.2 =
      g 0 n + g n 0 + ∑ k ∈ Finset.Ico 1 n, g k (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ g (m + 1),
      Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.sub_self]
  have hIco : ∑ k ∈ Finset.range m, g (k + 1) (m + 1 - (k + 1)) =
      ∑ k ∈ Finset.Ico 1 (m + 1), g k (m + 1 - k) := by
    refine Finset.sum_nbij' (fun k => k + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
    · intro k _; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; omega
    · intro k _; rfl
  rw [hIco]; ring

lemma sum_Ico_sigma2_left (n r1 r2 : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, sigma2 r1 k * divisorPowerSum r2 (n - k) =
      ∑ k ∈ Finset.range n,
        if 0 < k ∧ 2 * k < n then divisorPowerSum r1 k * divisorPowerSum r2 (n - 2 * k) else 0 := by
  rw [← Finset.sum_filter]
  have hL :
      ∑ k ∈ Finset.Ico 1 n, sigma2 r1 k * divisorPowerSum r2 (n - k) =
      ∑ k ∈ (Finset.Ico 1 n).filter (fun k => k % 2 = 0),
        divisorPowerSum r1 (k / 2) * divisorPowerSum r2 (n - k) := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [sigma2]; split_ifs <;> ring
  rw [hL]
  refine Finset.sum_nbij' (fun k => k / 2) (fun k => 2 * k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hk ⊢
    omega
  · intro k hk; simp only [Finset.mem_filter] at hk; omega
  · intro k _; omega
  · intro k hk
    simp only [Finset.mem_filter] at hk
    have : 2 * (k / 2) = k := by omega
    rw [this]

lemma sum_Ico_sigma2_right (n r1 r2 : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, divisorPowerSum r1 k * sigma2 r2 (n - k) =
      ∑ k ∈ Finset.range n,
        if 0 < k ∧ 2 * k < n then divisorPowerSum r2 k * divisorPowerSum r1 (n - 2 * k) else 0 := by
  have hrev :
      ∑ k ∈ Finset.Ico 1 n, divisorPowerSum r1 k * sigma2 r2 (n - k) =
      ∑ k ∈ Finset.Ico 1 n, sigma2 r2 k * divisorPowerSum r1 (n - k) := by
    refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [Nat.sub_sub_self (le_of_lt hk.2), mul_comm]
  rw [hrev]
  exact sum_Ico_sigma2_left n r2 r1

lemma sum_Ico_sigma2_both (n r1 r2 : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, sigma2 r1 k * sigma2 r2 (n - k) =
      if n % 2 = 0 then ∑ k ∈ Finset.Ico 1 (n / 2), divisorPowerSum r1 k * divisorPowerSum r2 (n / 2 - k) else 0 := by
  by_cases hev : n % 2 = 0
  · rw [if_pos hev]
    have hL :
        ∑ k ∈ Finset.Ico 1 n, sigma2 r1 k * sigma2 r2 (n - k) =
        ∑ k ∈ (Finset.Ico 1 n).filter (fun k => k % 2 = 0),
          divisorPowerSum r1 (k / 2) * divisorPowerSum r2 ((n - k) / 2) := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      dsimp only [sigma2]
      by_cases hk2 : k % 2 = 0
      · have hnk2 : (n - k) % 2 = 0 := by omega
        simp [hk2, hnk2]
      · simp [hk2]
    rw [hL]
    refine Finset.sum_nbij' (fun k => k / 2) (fun k => 2 * k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_filter] at hk; omega
    · intro k _; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      have : (n - k) / 2 = n / 2 - k / 2 := by omega
      rw [this]
  · rw [if_neg hev]
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    dsimp only [sigma2]
    by_cases hk2 : k % 2 = 0
    · have hnk2 : (n - k) % 2 ≠ 0 := by omega
      simp [hk2, hnk2]
    · simp [hk2]

/-- Equation A: `12 * theta E2 = E2^2 - E4`. -/
lemma eqA_ode : 12 * theta eisensteinTwo = eisensteinTwo ^ 2 - eisensteinFour := by
  ext n
  rw [show (12 : QSeries) * theta eisensteinTwo = PowerSeries.C (12 : ℚ) * theta eisensteinTwo by rw [map_ofNat],
      PowerSeries.coeff_C_mul, coeff_theta, map_sub, sq, PowerSeries.coeff_mul]
  cases n with
  | zero =>
      rw [Nat.cast_zero, zero_mul, mul_zero,
          show ∑ x ∈ Finset.antidiagonal 0, PowerSeries.coeff x.1 eisensteinTwo * PowerSeries.coeff x.2 eisensteinTwo =
            PowerSeries.coeff 0 eisensteinTwo * PowerSeries.coeff 0 eisensteinTwo by simp]
      rw [coeff_zero_eisensteinTwo, coeff_zero_eisensteinFour]; norm_num
  | succ m =>
      rw [sum_antidiagonal_split' (Nat.succ_pos m)
        (fun i j => PowerSeries.coeff i eisensteinTwo * PowerSeries.coeff j eisensteinTwo)]
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [eisensteinTwo, eisensteinFour, PowerSeries.coeff_mk, hne, ↓reduceIte]
      have hsum :
          ∑ k ∈ Finset.Ico 1 (m + 1),
            (if k = 0 then (1 : ℚ) else -24 * divisorPowerSum 1 k) *
            (if m + 1 - k = 0 then (1 : ℚ) else -24 * divisorPowerSum 1 (m + 1 - k)) =
          576 * conv11 (m + 1) := by
        dsimp only [conv11]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Ico] at hk
        rw [if_neg (by omega), if_neg (by omega)]; ring
      rw [hsum, conv11_eq (m + 1) (Nat.succ_pos m)]
      ring

/-- Level-2 quadratic identity `(2a)`: `E4 + 4 * E4(X^2) = 5 * phiZero^2`. -/
lemma rel_2a : eisensteinFour + 4 * expand2 eisensteinFour = 5 * phiZero ^ 2 := by
  ext n
  rw [map_add,
      show (4 : QSeries) * expand2 eisensteinFour = PowerSeries.C (4 : ℚ) * expand2 eisensteinFour by rw [map_ofNat],
      show (5 : QSeries) * phiZero ^ 2 = PowerSeries.C (5 : ℚ) * phiZero ^ 2 by rw [map_ofNat],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_expand2, sq, PowerSeries.coeff_mul]
  cases n with
  | zero =>
      simp [eisensteinFour, phiZero]; norm_num
  | succ m =>
      rw [sum_antidiagonal_split' (Nat.succ_pos m)
        (fun i j => PowerSeries.coeff i phiZero * PowerSeries.coeff j phiZero)]
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hL : PowerSeries.coeff (m + 1) eisensteinFour +
          4 * (if (m + 1) % 2 = 0 then PowerSeries.coeff ((m + 1) / 2) eisensteinFour else 0) =
          240 * divisorPowerSum 3 (m + 1) + 960 * sigma2 3 (m + 1) := by
        simp only [eisensteinFour, PowerSeries.coeff_mk, hne, ↓reduceIte, sigma2]
        split_ifs with hev h0
        · omega
        · ring
        · ring
      rw [hL]
      have h0p : PowerSeries.coeff 0 phiZero = 1 := coeff_zero_phiZero
      have hnp : PowerSeries.coeff (m + 1) phiZero =
          24 * (divisorPowerSum 1 (m + 1) - 2 * sigma2 1 (m + 1)) := by
        simp only [phiZero, PowerSeries.coeff_mk, hne, ↓reduceIte, sigma2]
        split_ifs <;> ring
      rw [h0p, hnp]
      have hsum :
          ∑ k ∈ Finset.Ico 1 (m + 1), PowerSeries.coeff k phiZero * PowerSeries.coeff (m + 1 - k) phiZero =
          576 * (conv11 (m + 1) - 4 * conv11_2 (m + 1) + 4 * (if (m + 1) % 2 = 0 then conv11 ((m + 1) / 2) else 0)) := by
        have hterm : ∀ k ∈ Finset.Ico 1 (m + 1),
            PowerSeries.coeff k phiZero * PowerSeries.coeff (m + 1 - k) phiZero =
            576 * (divisorPowerSum 1 k * divisorPowerSum 1 (m + 1 - k)
              - 2 * (divisorPowerSum 1 k * sigma2 1 (m + 1 - k))
              - 2 * (sigma2 1 k * divisorPowerSum 1 (m + 1 - k))
              + 4 * (sigma2 1 k * sigma2 1 (m + 1 - k))) := by
          intro k hk
          simp only [Finset.mem_Ico] at hk
          have hk0 : k ≠ 0 := by omega
          have hnk0 : m + 1 - k ≠ 0 := by omega
          simp only [phiZero, PowerSeries.coeff_mk, hk0, hnk0, ↓reduceIte, sigma2]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sum_Ico_sigma2_right, sum_Ico_sigma2_left, sum_Ico_sigma2_both]
        change 576 * (conv11 (m + 1) - 2 * conv11_2 (m + 1) - 2 * conv11_2 (m + 1) +
            4 * (if (m + 1) % 2 = 0 then conv11 ((m + 1) / 2) else 0)) = _
        ring
      rw [hsum, conv11_eq (m + 1) (Nat.succ_pos m), conv11_2_eq (m + 1) (Nat.succ_pos m)]
      have hc11h : (if (m + 1) % 2 = 0 then conv11 ((m + 1) / 2) else 0) =
          (5 / 12 : ℚ) * sigma2 3 (m + 1) + ((1 - 3 * ((m + 1 : ℕ) : ℚ)) / 12) * sigma2 1 (m + 1) := by
        dsimp only [sigma2]
        split_ifs with hev
        · have hpos : 0 < (m + 1) / 2 := by omega
          have hh := conv11_eq ((m + 1) / 2) hpos
          have h2n : (((m + 1) / 2 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) / 2 := by
            have : 2 * ((m + 1) / 2) = m + 1 := by omega
            have : 2 * (((m + 1) / 2 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) := by exact_mod_cast this
            linarith
          rw [hh, h2n]; ring
        · ring
      rw [hc11h]
      ring

/-- Equation B: `6 * theta phiZero = E2 * phiZero - 2 * phiZero^2 + E4`. -/
lemma eqB_ode : 6 * theta phiZero = eisensteinTwo * phiZero - 2 * phiZero ^ 2 + eisensteinFour := by
  have hA2 : expand2 (12 * theta eisensteinTwo) = expand2 (eisensteinTwo ^ 2 - eisensteinFour) :=
    congrArg expand2 eqA_ode
  rw [show (12 : QSeries) * theta eisensteinTwo = PowerSeries.C (12 : ℚ) * theta eisensteinTwo by rw [map_ofNat],
      expand2_C_mul, map_ofNat, expand2_sub, sq, expand2_mul, ← sq] at hA2
  have hth2 : 6 * theta (expand2 eisensteinTwo) = expand2 eisensteinTwo ^ 2 - expand2 eisensteinFour := by
    rw [theta_expand2]
    linear_combination hA2
  have h12 : 12 * theta phiZero = 2 * (eisensteinTwo * phiZero - 2 * phiZero ^ 2 + eisensteinFour) := by
    have hphi := phiZero_eq_expand2_E2
    have hth_phi : theta phiZero = 2 * theta (expand2 eisensteinTwo) - theta eisensteinTwo := by
      rw [hphi, theta_sub,
          show (2 : QSeries) * expand2 eisensteinTwo = PowerSeries.C (2 : ℚ) * expand2 eisensteinTwo by rw [map_ofNat],
          theta_C_mul, map_ofNat]
    linear_combination 12 * hth_phi + 4 * hth2 - eqA_ode - rel_2a -
      (2 * expand2 eisensteinTwo + eisensteinTwo + phiZero) * hphi
  have hC2 : PowerSeries.C (2 : ℚ)⁻¹ * (2 : QSeries) = 1 := by
    rw [show (2 : QSeries) = PowerSeries.C (2 : ℚ) by rw [map_ofNat],
        ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  calc 6 * theta phiZero
      = PowerSeries.C (2 : ℚ)⁻¹ * (12 * theta phiZero) := by
          calc 6 * theta phiZero = (PowerSeries.C (2 : ℚ)⁻¹ * 2) * (6 * theta phiZero) := by rw [hC2, one_mul]
            _ = PowerSeries.C (2 : ℚ)⁻¹ * (12 * theta phiZero) := by ring
    _ = PowerSeries.C (2 : ℚ)⁻¹ * (2 * (eisensteinTwo * phiZero - 2 * phiZero ^ 2 + eisensteinFour)) := by
          rw [h12]
    _ = (PowerSeries.C (2 : ℚ)⁻¹ * 2) * (eisensteinTwo * phiZero - 2 * phiZero ^ 2 + eisensteinFour) := by ring
    _ = eisensteinTwo * phiZero - 2 * phiZero ^ 2 + eisensteinFour := by rw [hC2, one_mul]

/-- Ramanujan identity `(1b)`: `3 * theta E4 = E2 * E4 - E6`. -/
lemma rel_1b : 3 * theta eisensteinFour = eisensteinTwo * eisensteinFour - eisensteinSix := by
  ext n
  rw [show (3 : QSeries) * theta eisensteinFour = PowerSeries.C (3 : ℚ) * theta eisensteinFour by rw [map_ofNat],
      PowerSeries.coeff_C_mul, coeff_theta, map_sub, PowerSeries.coeff_mul]
  cases n with
  | zero =>
      simp [eisensteinTwo, eisensteinFour, eisensteinSix]
  | succ m =>
      rw [sum_antidiagonal_split' (Nat.succ_pos m)
        (fun i j => PowerSeries.coeff i eisensteinTwo * PowerSeries.coeff j eisensteinFour)]
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [eisensteinTwo, eisensteinFour, eisensteinSix, PowerSeries.coeff_mk, hne, ↓reduceIte]
      have hsum :
          ∑ k ∈ Finset.Ico 1 (m + 1),
            (if k = 0 then (1 : ℚ) else -24 * divisorPowerSum 1 k) *
            (if m + 1 - k = 0 then (1 : ℚ) else 240 * divisorPowerSum 3 (m + 1 - k)) =
          -5760 * conv13 (m + 1) := by
        dsimp only [conv13]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Ico] at hk
        rw [if_neg (by omega), if_neg (by omega)]; ring
      rw [hsum, conv13_eq (m + 1) (Nat.succ_pos m)]
      ring

/-- Level-2 cubic identity `(2b)`: `5 * E6 = phiZero * (16 * E4(X^2) - 11 * E4)`. -/
lemma rel_2b : 5 * eisensteinSix = phiZero * (16 * expand2 eisensteinFour - 11 * eisensteinFour) := by
  ext n
  rw [show (5 : QSeries) * eisensteinSix = PowerSeries.C (5 : ℚ) * eisensteinSix by rw [map_ofNat],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
  cases n with
  | zero =>
      have hRHS_0 : PowerSeries.coeff 0 (16 * expand2 eisensteinFour - 11 * eisensteinFour) = 5 := by
        rw [map_sub,
            show (16 : QSeries) * expand2 eisensteinFour = PowerSeries.C (16 : ℚ) * expand2 eisensteinFour by rw [map_ofNat],
            show (11 : QSeries) * eisensteinFour = PowerSeries.C (11 : ℚ) * eisensteinFour by rw [map_ofNat],
            PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_expand2]
        simp [eisensteinFour]; norm_num
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hRHS_0, coeff_zero_phiZero]
      simp [eisensteinSix]
  | succ m =>
      rw [sum_antidiagonal_split' (Nat.succ_pos m)
        (fun i j => PowerSeries.coeff i phiZero *
          PowerSeries.coeff j (16 * expand2 eisensteinFour - 11 * eisensteinFour))]
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hRHS_coeff : ∀ k : ℕ, 0 < k →
          PowerSeries.coeff k (16 * expand2 eisensteinFour - 11 * eisensteinFour) =
          240 * (16 * sigma2 3 k - 11 * divisorPowerSum 3 k) := by
        intro k hk
        have hk0 : k ≠ 0 := by omega
        rw [map_sub,
            show (16 : QSeries) * expand2 eisensteinFour = PowerSeries.C (16 : ℚ) * expand2 eisensteinFour by rw [map_ofNat],
            show (11 : QSeries) * eisensteinFour = PowerSeries.C (11 : ℚ) * eisensteinFour by rw [map_ofNat],
            PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_expand2]
        simp only [eisensteinFour, PowerSeries.coeff_mk, hk0, ↓reduceIte, sigma2]
        split_ifs with hev h0
        · omega
        · ring
        · ring
      have hRHS_0 : PowerSeries.coeff 0 (16 * expand2 eisensteinFour - 11 * eisensteinFour) = 5 := by
        rw [map_sub,
            show (16 : QSeries) * expand2 eisensteinFour = PowerSeries.C (16 : ℚ) * expand2 eisensteinFour by rw [map_ofNat],
            show (11 : QSeries) * eisensteinFour = PowerSeries.C (11 : ℚ) * eisensteinFour by rw [map_ofNat],
            PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_expand2]
        simp [eisensteinFour]; norm_num
      have h0p : PowerSeries.coeff 0 phiZero = 1 := coeff_zero_phiZero
      have hnp : PowerSeries.coeff (m + 1) phiZero =
          24 * (divisorPowerSum 1 (m + 1) - 2 * sigma2 1 (m + 1)) := by
        simp only [phiZero, PowerSeries.coeff_mk, hne, ↓reduceIte, sigma2]
        split_ifs <;> ring
      rw [h0p, hnp, hRHS_0, hRHS_coeff (m + 1) (Nat.succ_pos m)]
      have hsum :
          ∑ k ∈ Finset.Ico 1 (m + 1),
            PowerSeries.coeff k phiZero * PowerSeries.coeff (m + 1 - k) (16 * expand2 eisensteinFour - 11 * eisensteinFour) =
          5760 * (16 * conv31_2 (m + 1) - 11 * conv13 (m + 1) -
            32 * (if (m + 1) % 2 = 0 then conv13 ((m + 1) / 2) else 0) + 22 * conv13_2 (m + 1)) := by
        have hterm : ∀ k ∈ Finset.Ico 1 (m + 1),
            PowerSeries.coeff k phiZero * PowerSeries.coeff (m + 1 - k) (16 * expand2 eisensteinFour - 11 * eisensteinFour) =
            5760 * (16 * (divisorPowerSum 1 k * sigma2 3 (m + 1 - k))
              - 11 * (divisorPowerSum 1 k * divisorPowerSum 3 (m + 1 - k))
              - 32 * (sigma2 1 k * sigma2 3 (m + 1 - k))
              + 22 * (sigma2 1 k * divisorPowerSum 3 (m + 1 - k))) := by
          intro k hk
          simp only [Finset.mem_Ico] at hk
          have hk0 : k ≠ 0 := by omega
          rw [hRHS_coeff (m + 1 - k) (by omega)]
          simp only [phiZero, PowerSeries.coeff_mk, hk0, ↓reduceIte, sigma2]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sum_Ico_sigma2_right, sum_Ico_sigma2_left, sum_Ico_sigma2_both]
        rfl
      rw [hsum, conv13_eq (m + 1) (Nat.succ_pos m), conv31_2_eq (m + 1) (Nat.succ_pos m),
          conv13_2_eq (m + 1) (Nat.succ_pos m)]
      have hc13h : (if (m + 1) % 2 = 0 then conv13 ((m + 1) / 2) else 0) =
          (7 / 80 : ℚ) * sigma2 5 (m + 1) + ((2 - 3 * ((m + 1 : ℕ) : ℚ)) / 48) * sigma2 3 (m + 1) -
            (1 / 240 : ℚ) * sigma2 1 (m + 1) := by
        dsimp only [sigma2]
        split_ifs with hev
        · have hpos : 0 < (m + 1) / 2 := by omega
          have hh := conv13_eq ((m + 1) / 2) hpos
          have h2n : (((m + 1) / 2 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) / 2 := by
            have : 2 * ((m + 1) / 2) = m + 1 := by omega
            have : 2 * (((m + 1) / 2 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) := by exact_mod_cast this
            linarith
          rw [hh, h2n]; ring
        · ring
      rw [hc13h]
      simp only [eisensteinSix, PowerSeries.coeff_mk, hne, ↓reduceIte]
      ring

/-- Equation C: `3 * theta E4 = E2 * E4 + 3 * phiZero * E4 - 4 * phiZero^3`. -/
lemma eqC_ode :
    3 * theta eisensteinFour =
      eisensteinTwo * eisensteinFour + 3 * phiZero * eisensteinFour - 4 * phiZero ^ 3 := by
  have h5E6 : 5 * eisensteinSix = 5 * (4 * phiZero ^ 3 - 3 * phiZero * eisensteinFour) := by
    linear_combination rel_2b + 4 * phiZero * rel_2a
  have hC5 : PowerSeries.C (5 : ℚ)⁻¹ * (5 : QSeries) = 1 := by
    rw [show (5 : QSeries) = PowerSeries.C (5 : ℚ) by rw [map_ofNat],
        ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have hE6 : eisensteinSix = 4 * phiZero ^ 3 - 3 * phiZero * eisensteinFour := by
    calc eisensteinSix = (PowerSeries.C (5 : ℚ)⁻¹ * 5) * eisensteinSix := by rw [hC5, one_mul]
      _ = PowerSeries.C (5 : ℚ)⁻¹ * (5 * eisensteinSix) := by ring
      _ = PowerSeries.C (5 : ℚ)⁻¹ * (5 * (4 * phiZero ^ 3 - 3 * phiZero * eisensteinFour)) := by rw [h5E6]
      _ = (PowerSeries.C (5 : ℚ)⁻¹ * 5) * (4 * phiZero ^ 3 - 3 * phiZero * eisensteinFour) := by ring
      _ = 4 * phiZero ^ 3 - 3 * phiZero * eisensteinFour := by rw [hC5, one_mul]
  linear_combination rel_1b - hE6

end OMA.Proof_arxiv_2404_04085_R1_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2404_04085_R1_H1_R1.H2 := by
  open OMA.Proof_arxiv_2404_04085_R1_H1_R1_H2 in
  obtain ⟨hE4_rel, hphi_Y⟩ :=
    identities_of_ode_system
      coeff_zero_hauptmodul coeff_one_hauptmodul theta_hauptmodul
      eqA_ode eqB_ode eqC_ode
  exact H2_of_identities coeff_zero_hauptmodul theta_hauptmodul hE4_rel hphi_Y
