import OMAStatements.S_mo_132653

/-!
# Solution to MathOverflow 132653: Pivotal coalitions in the uniform balls and bins model

We prove all six parts of `OMA.S_mo_132653.main`:
1. Double-sum identity: `∑_{t=1}^{∑ w} count w a b k t = C(n-2, k) * (w b - w a)`.
2. Support bound: `count w a b k t = 0` when `t ≤ (k+1)*w a` or `(k+1)*w b < t`.
3. Complement symmetry: `count w a b k t = count w a b (n-2-k) (∑ w + 1 - t)` via `S ↦ U \ S`.
4. Window failure bound via union bound over:
   - extreme-bin probabilities (multinomial negative association proved elementarily by
     conditioning on prefix bin-sum + Chebyshev's sum inequality for opposite monotonicities),
   - deviant `k`-subsets (exact `Bin(m, k/n)` variance `m*(k/n)*(1 - k/n) ≤ k*(m/n)` +
     Chebyshev + Markov).
5. Central failure bound via Cramér exponential tilting (`q = (1 ± 4r/l)/n`) + Chebyshev
   lower bounds on `Bin(m, 1/n)` upper and lower tails (using only `log(1+x) ≤ x`,
   `1 - 1/x ≤ log x`, and `1 + x ≤ exp x`).
6. Dense-regime convergence `centralFailure (m n) n (k n) ε → 0` by squeeze from Part 5.
-/

namespace OMA.S_mo_132653_Proof

open Finset Real Filter OMA.S_mo_132653
open OMA.S_mo_132653.BinLoadMoments OMA.S_mo_132653.PivotalSets
open OMA.S_mo_132653.BinExtremes OMA.S_mo_132653.PivotalLimits OMA.S_mo_132653.PivotalResult
open scoped Topology

/-! ### Part 1, Part 2, Part 3: Combinatorial Identities for `PivotalSets.count` -/

private lemma card_erase_erase {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = n - 2 := by
  have hb : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
    Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
  rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma card_eligible {n : ℕ} {a b : Fin n} (hab : a ≠ b) (k : ℕ) :
    (eligible a b k).card = (n - 2).choose k := by
  rw [eligible, Finset.card_powersetCard, card_erase_erase hab]

private lemma pivotal_diff_iff {n : ℕ} (w : Fin n → ℕ) {a b : Fin n} {S : Finset (Fin n)}
    (ha : a ∉ S) (hb : b ∉ S) (t : ℕ) :
    (pivotal w S b t ∧ ¬ pivotal w S a t) ↔
      PivotalSets.load w S + w a < t ∧ t ≤ PivotalSets.load w S + w b := by
  simp only [pivotal, PivotalSets.load, Finset.sum_insert ha, Finset.sum_insert hb]
  omega

private lemma part1 :
    ∀ {n : ℕ} (w : Fin n → ℕ) {a b : Fin n}, a ≠ b → ∀ k,
      ∑ t ∈ Finset.Ioc 0 (PivotalSets.load w Finset.univ), count w a b k t =
        (n - 2).choose k * (w b - w a) := by
  intro n w a b hab k
  classical
  simp only [count, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ S ∈ eligible a b k,
      (∑ t ∈ Finset.Ioc 0 (PivotalSets.load w Finset.univ),
        if pivotal w S b t ∧ ¬ pivotal w S a t then 1 else 0) = w b - w a := by
    intro S hS
    rw [eligible, Finset.mem_powersetCard] at hS
    have hsub : S ⊆ (Finset.univ.erase a).erase b := hS.1
    have ha : a ∉ S := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (hsub h)).2).1 rfl
    have hb : b ∉ S := fun h => (Finset.mem_erase.1 (hsub h)).1 rfl
    have hle_univ : PivotalSets.load w S + w b ≤ PivotalSets.load w Finset.univ := by
      have h1 : PivotalSets.load w (insert b S) ≤ PivotalSets.load w Finset.univ :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      simpa [PivotalSets.load, Finset.sum_insert hb, add_comm] using h1
    rw [← Finset.card_filter]
    have hfilt :
        (Finset.Ioc 0 (PivotalSets.load w Finset.univ)).filter
          (fun t => pivotal w S b t ∧ ¬ pivotal w S a t) =
        Finset.Ioc (PivotalSets.load w S + w a) (PivotalSets.load w S + w b) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ioc, pivotal_diff_iff w ha hb]
      omega
    rw [hfilt, Nat.card_Ioc]
    omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, card_eligible hab k]

private lemma part2 :
    ∀ {n : ℕ} (w : Fin n → ℕ) (a b : Fin n) (k t : ℕ),
      (∀ i, w a ≤ w i) → (∀ i, w i ≤ w b) →
      (t ≤ (k + 1) * w a ∨ (k + 1) * w b < t) → count w a b k t = 0 := by
  intro n w a b k t hmin hmax ht
  classical
  rw [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS
  rw [eligible, Finset.mem_powersetCard] at hS
  have hsub : S ⊆ (Finset.univ.erase a).erase b := hS.1
  have hcard : S.card = k := hS.2
  have ha : a ∉ S := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (hsub h)).2).1 rfl
  have hb : b ∉ S := fun h => (Finset.mem_erase.1 (hsub h)).1 rfl
  have hlo : k * w a ≤ PivotalSets.load w S := by
    calc k * w a = ∑ _ ∈ S, w a := by rw [Finset.sum_const, smul_eq_mul, hcard]
      _ ≤ ∑ i ∈ S, w i := Finset.sum_le_sum fun i _ => hmin i
  have hhi : PivotalSets.load w S ≤ k * w b := by
    calc ∑ i ∈ S, w i ≤ ∑ _ ∈ S, w b := Finset.sum_le_sum fun i _ => hmax i
      _ = k * w b := by rw [Finset.sum_const, smul_eq_mul, hcard]
  rw [pivotal_diff_iff w ha hb]
  rcases ht with h1 | h2
  · intro ⟨hgt, _⟩
    have : (k + 1) * w a = k * w a + w a := by ring
    omega
  · intro ⟨_, hle⟩
    have : (k + 1) * w b = k * w b + w b := by ring
    omega

private lemma part3 :
    ∀ {n : ℕ} (w : Fin n → ℕ) {a b : Fin n}, a ≠ b → ∀ {k t},
      k ≤ n - 2 → t ≤ PivotalSets.load w Finset.univ + 1 →
      count w a b k t = count w a b (n - 2 - k) (PivotalSets.load w Finset.univ + 1 - t) := by
  intro n w a b hab k t hk ht
  set U : Finset (Fin n) := (Finset.univ.erase a).erase b
  have hU_card : U.card = n - 2 := card_erase_erase hab
  have haU : a ∉ U := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl
  have hbU : b ∉ U := fun h => (Finset.mem_erase.1 h).1 rfl
  have huniv_eq : PivotalSets.load w Finset.univ = PivotalSets.load w U + w a + w b := by
    have h1 : insert b U = Finset.univ.erase a :=
      Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)
    have h2 : insert a (insert b U) = Finset.univ := by
      rw [h1]
      exact Finset.insert_erase (Finset.mem_univ a)
    have ha_ib : a ∉ insert b U := by rw [h1]; exact Finset.notMem_erase a _
    unfold PivotalSets.load
    rw [← h2, Finset.sum_insert ha_ib, Finset.sum_insert hbU]
    omega
  unfold count
  refine Finset.card_bij (fun S _ => U \ S) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, eligible, Finset.mem_powersetCard] at hS ⊢
    rcases hS with ⟨⟨hSU, hScard⟩, hpiv⟩
    have haS : a ∉ S := fun h => haU (hSU h)
    have hbS : b ∉ S := fun h => hbU (hSU h)
    have haS' : a ∉ U \ S := fun h => haU (Finset.mem_sdiff.1 h).1
    have hbS' : b ∉ U \ S := fun h => hbU (Finset.mem_sdiff.1 h).1
    rw [pivotal_diff_iff w haS hbS] at hpiv
    rw [pivotal_diff_iff w haS' hbS']
    have hsum_split : PivotalSets.load w (U \ S) + PivotalSets.load w S = PivotalSets.load w U :=
      Finset.sum_sdiff hSU
    refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hSU, hU_card, hScard]
    · omega
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_filter, eligible, Finset.mem_powersetCard] at hS₁ hS₂
    have h1 := congrArg (U \ ·) heq
    rw [Finset.sdiff_sdiff_eq_self hS₁.1.1, Finset.sdiff_sdiff_eq_self hS₂.1.1] at h1; exact h1
  · intro S' hS'
    simp only [Finset.mem_filter, eligible, Finset.mem_powersetCard] at hS'
    rcases hS' with ⟨⟨hS'U, hS'card⟩, hpiv'⟩
    refine ⟨U \ S', ?_, Finset.sdiff_sdiff_eq_self hS'U⟩
    simp only [Finset.mem_filter, eligible, Finset.mem_powersetCard]
    have haS' : a ∉ S' := fun h => haU (hS'U h)
    have hbS' : b ∉ S' := fun h => hbU (hS'U h)
    have haS : a ∉ U \ S' := fun h => haU (Finset.mem_sdiff.1 h).1
    have hbS : b ∉ U \ S' := fun h => hbU (Finset.mem_sdiff.1 h).1
    rw [pivotal_diff_iff w haS' hbS'] at hpiv'
    rw [pivotal_diff_iff w haS hbS]
    have hsum_split : PivotalSets.load w (U \ S') + PivotalSets.load w S' = PivotalSets.load w U :=
      Finset.sum_sdiff hS'U
    refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hS'U, hU_card, hS'card]
      omega
    · omega

/-! ### Helper Section: Binomial Expectation, Chebyshev Sum Inequality, and Allocation Means -/

private noncomputable def binomExpect (p : ℝ) (f : ℕ → ℝ) (m s : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * f (s + j)

private lemma binomExpect_zero (p : ℝ) (f : ℕ → ℝ) (s : ℕ) :
    binomExpect p f 0 s = f s := by
  simp [binomExpect]

private lemma binomExpect_succ (p : ℝ) (f : ℕ → ℝ) (m s : ℕ) :
    binomExpect p f (m + 1) s =
      p * binomExpect p f m (s + 1) + (1 - p) * binomExpect p f m s := by
  unfold binomExpect
  rw [Finset.mul_sum, Finset.mul_sum]
  have hL :
      (∑ j ∈ Finset.range (m + 1 + 1),
        ((m + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (m + 1 - j) * f (s + j)) =
      (1 - p) ^ (m + 1) * f s +
      (∑ j ∈ Finset.range m,
        (m.choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (s + (j + 1))) +
      (∑ j ∈ Finset.range m,
        (m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (s + (j + 1))) +
      p ^ (m + 1) * f (s + (m + 1)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, add_zero,
      Nat.choose_self, Nat.sub_self, mul_one]
    have hmid :
        (∑ j ∈ Finset.range m,
          ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1)) * f (s + (j + 1))) =
        (∑ j ∈ Finset.range m,
          (m.choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (s + (j + 1))) +
        (∑ j ∈ Finset.range m,
          (m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (s + (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
      ring
    rw [hmid]
    ring
  have hR1 :
      (∑ j ∈ Finset.range (m + 1),
        p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * f (s + 1 + j))) =
      (∑ j ∈ Finset.range m,
        (m.choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (s + (j + 1))) +
      p ^ (m + 1) * f (s + (m + 1)) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hs : s + 1 + j = s + (j + 1) := by omega
      rw [hs]; ring
    · have hs : s + 1 + m = s + (m + 1) := by omega
      rw [hs]; ring
  have hR2 :
      (∑ j ∈ Finset.range (m + 1),
        (1 - p) * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * f (s + j))) =
      (∑ j ∈ Finset.range m,
        (m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) * f (s + (j + 1))) +
      (1 - p) ^ (m + 1) * f s := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m := Finset.mem_range.1 hj
      have hexp : m - j = m - (j + 1) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · ring
  rw [hL, hR1, hR2]
  ring

private lemma one_eq_binomExpect {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (m s : ℕ) :
    BinExtremes.one n f m s = binomExpect (1 / (n : ℝ)) f m s := by
  induction m generalizing s with
  | zero => simp [BinExtremes.one, binomExpect_zero]
  | succ m ih =>
    rw [BinExtremes.one, binomExpect_succ, ih (s + 1), ih s]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp [hn0]

private lemma binomExpect_const (p c : ℝ) (m s : ℕ) :
    binomExpect p (fun _ => c) m s = c := by
  induction m generalizing s with
  | zero => simp [binomExpect_zero]
  | succ m ih =>
    rw [binomExpect_succ, ih (s + 1), ih s]
    ring

private lemma binomExpect_add (p : ℝ) (f g : ℕ → ℝ) (m s : ℕ) :
    binomExpect p (fun x => f x + g x) m s = binomExpect p f m s + binomExpect p g m s := by
  unfold binomExpect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma binomExpect_sub (p : ℝ) (f g : ℕ → ℝ) (m s : ℕ) :
    binomExpect p (fun x => f x - g x) m s = binomExpect p f m s - binomExpect p g m s := by
  unfold binomExpect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma binomExpect_mul_const (p c : ℝ) (f : ℕ → ℝ) (m s : ℕ) :
    binomExpect p (fun x => c * f x) m s = c * binomExpect p f m s := by
  unfold binomExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma binomExpect_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : ℕ → ℝ}
    (hfg : ∀ x, f x ≤ g x) (m s : ℕ) :
    binomExpect p f m s ≤ binomExpect p g m s := by
  unfold binomExpect
  refine Finset.sum_le_sum fun j _ => ?_
  have hwt : 0 ≤ (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) := by positivity
  exact mul_le_mul_of_nonneg_left (hfg _) hwt

private lemma binomExpect_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (m s : ℕ) :
    0 ≤ binomExpect p f m s := by
  rw [← binomExpect_const p 0 m s]
  exact binomExpect_mono hp0 hp1 hf m s

private lemma binomExpect_antitone_m {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℕ → ℝ}
    (hf : Antitone f) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (s : ℕ) :
    binomExpect p f m₂ s ≤ binomExpect p f m₁ s := by
  induction hm with
  | refl => exact le_refl _
  | @step m _ ih =>
    refine le_trans ?_ ih
    rw [binomExpect_succ]
    have hstep : binomExpect p f m (s + 1) ≤ binomExpect p f m s := by
      unfold binomExpect
      refine Finset.sum_le_sum fun j _ => ?_
      have hwt : 0 ≤ (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) := by
        have : 0 ≤ 1 - p := sub_nonneg.2 hp1; positivity
      exact mul_le_mul_of_nonneg_left (hf (by omega)) hwt
    have h1 : p * binomExpect p f m (s + 1) ≤ p * binomExpect p f m s :=
      mul_le_mul_of_nonneg_left hstep hp0
    linarith

private lemma binomExpect_monotone_m {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℕ → ℝ}
    (hf : Monotone f) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (s : ℕ) :
    binomExpect p f m₁ s ≤ binomExpect p f m₂ s := by
  induction hm with
  | refl => exact le_refl _
  | @step m _ ih =>
    refine le_trans ih ?_
    rw [binomExpect_succ]
    have hstep : binomExpect p f m s ≤ binomExpect p f m (s + 1) := by
      unfold binomExpect
      refine Finset.sum_le_sum fun j _ => ?_
      have hwt : 0 ≤ (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) := by
        have : 0 ≤ 1 - p := sub_nonneg.2 hp1; positivity
      exact mul_le_mul_of_nonneg_left (hf (by omega)) hwt
    have h1 : p * binomExpect p f m s ≤ p * binomExpect p f m (s + 1) :=
      mul_le_mul_of_nonneg_left hstep hp0
    linarith

private lemma binomExpect_linear (p : ℝ) (m s : ℕ) :
    binomExpect p (fun x => (x : ℝ)) m s = (s : ℝ) + (m : ℝ) * p := by
  induction m generalizing s with
  | zero => simp [binomExpect_zero]
  | succ m ih =>
    rw [binomExpect_succ, ih (s + 1), ih s]
    push_cast
    ring

private lemma binomExpect_sq (p : ℝ) (m s : ℕ) :
    binomExpect p (fun x => ((x : ℝ) - ((s : ℝ) + (m : ℝ) * p)) ^ 2) m s =
      (m : ℝ) * p * (1 - p) := by
  induction m generalizing s with
  | zero => simp [binomExpect_zero]
  | succ m ih =>
    rw [binomExpect_succ]
    have hA :
        binomExpect p (fun x => ((x : ℝ) - ((s : ℝ) + ((m + 1 : ℕ) : ℝ) * p)) ^ 2) m (s + 1) =
        binomExpect p (fun x => ((x : ℝ) - (((s + 1 : ℕ) : ℝ) + (m : ℝ) * p)) ^ 2) m (s + 1) +
        2 * (1 - p) * binomExpect p (fun x => (x : ℝ) - (((s + 1 : ℕ) : ℝ) + (m : ℝ) * p)) m (s + 1) +
        (1 - p) ^ 2 * binomExpect p (fun _ => 1) m (s + 1) := by
      have hfun : (fun x : ℕ => ((x : ℝ) - ((s : ℝ) + ((m + 1 : ℕ) : ℝ) * p)) ^ 2) =
          fun x : ℕ =>
            (((x : ℝ) - (((s + 1 : ℕ) : ℝ) + (m : ℝ) * p)) ^ 2 +
            2 * (1 - p) * ((x : ℝ) - (((s + 1 : ℕ) : ℝ) + (m : ℝ) * p))) +
            (1 - p) ^ 2 * 1 := by
        funext x; push_cast; ring
      rw [hfun, binomExpect_add, binomExpect_add, binomExpect_mul_const, binomExpect_mul_const]
    have hB :
        binomExpect p (fun x => ((x : ℝ) - ((s : ℝ) + ((m + 1 : ℕ) : ℝ) * p)) ^ 2) m s =
        binomExpect p (fun x => ((x : ℝ) - ((s : ℝ) + (m : ℝ) * p)) ^ 2) m s +
        (-2 * p) * binomExpect p (fun x => (x : ℝ) - ((s : ℝ) + (m : ℝ) * p)) m s +
        p ^ 2 * binomExpect p (fun _ => 1) m s := by
      have hfun : (fun x : ℕ => ((x : ℝ) - ((s : ℝ) + ((m + 1 : ℕ) : ℝ) * p)) ^ 2) =
          fun x : ℕ =>
            (((x : ℝ) - ((s : ℝ) + (m : ℝ) * p)) ^ 2 +
            (-2 * p) * ((x : ℝ) - ((s : ℝ) + (m : ℝ) * p))) +
            p ^ 2 * 1 := by
        funext x; push_cast; ring
      rw [hfun, binomExpect_add, binomExpect_add, binomExpect_mul_const, binomExpect_mul_const]
    have hlin1 : binomExpect p (fun x => (x : ℝ) - (((s + 1 : ℕ) : ℝ) + (m : ℝ) * p)) m (s + 1) = 0 := by
      rw [binomExpect_sub, binomExpect_linear, binomExpect_const]; ring
    have hlin2 : binomExpect p (fun x => (x : ℝ) - ((s : ℝ) + (m : ℝ) * p)) m s = 0 := by
      rw [binomExpect_sub, binomExpect_linear, binomExpect_const]; ring
    rw [hA, hB, ih (s + 1), ih s, hlin1, hlin2, binomExpect_const, binomExpect_const]
    push_cast
    ring

private lemma chebyshev_sum_opp {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, (u i - u j) * (v i - v j) ≤ 0) :
    ∑ i ∈ s, w i * u i * v i ≤ (∑ i ∈ s, w i * u i) * (∑ i ∈ s, w i * v i) := by
  have hnonpos : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((u i - u j) * (v i - v j)) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw i hi) (hw j hj)) (hpair i hi j hj)
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((u i - u j) * (v i - v j)) =
      2 * (∑ i ∈ s, w i) * (∑ i ∈ s, w i * u i * v i) -
      2 * (∑ i ∈ s, w i * u i) * (∑ i ∈ s, w i * v i) := by
    have hterm : ∀ i j,
        w i * w j * ((u i - u j) * (v i - v j)) =
        (w i * u i * v i) * w j + w i * (w j * u j * v j) -
        (w i * u i) * (w j * v j) - (w i * v i) * (w j * u j) := fun i j => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [hexpand, hsum] at hnonpos
  linarith

/-! ### Part 4: Multinomial Negative Association, Variance Bound, and `failureProbability` -/

private lemma load_eq_sum_weights {m n : ℕ} (ω : Alloc m n) (S : Finset (Fin n)) :
    BinLoadMoments.load ω S = PivotalSets.load (weights ω) S := by
  unfold BinLoadMoments.load PivotalSets.load weights
  have hfilt :
      (Finset.univ.filter fun j : Fin m => ω j ∈ S) =
      S.biUnion (fun i => Finset.univ.filter fun j : Fin m => ω j = i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨ω j, h, rfl⟩, fun ⟨i, hi, heq⟩ => heq ▸ hi⟩
  rw [hfilt, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [BinLoadMoments.load]
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hne (hj₁.symm.trans hj₂)

private lemma mean_add {m n : ℕ} (f g : Alloc m n → ℝ) :
    mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

private lemma mean_sub {m n : ℕ} (f g : Alloc m n → ℝ) :
    mean (fun ω => f ω - g ω) = mean f - mean g := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

private lemma mean_mul_const {m n : ℕ} (c : ℝ) (f : Alloc m n → ℝ) :
    mean (fun ω => c * f ω) = c * mean f := by
  simp [mean, ← Finset.mul_sum, mul_div_assoc]

private lemma mean_div_const {m n : ℕ} (c : ℝ) (f : Alloc m n → ℝ) :
    mean (fun ω => f ω / c) = mean f / c := by
  simp [mean, ← Finset.sum_div, div_div, mul_comm]

private lemma mean_mono {m n : ℕ} {f g : Alloc m n → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

private lemma mean_nonneg {m n : ℕ} {f : Alloc m n → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ mean f := by
  unfold mean
  exact div_nonneg (Finset.sum_nonneg fun ω _ => h ω) (by positivity)

private lemma mean_sum {m n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Alloc m n → ℝ) :
    mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

private lemma mean_coord_one {m n : ℕ} (hn : 0 < n) (j : Fin m) (g : Fin n → ℝ) :
    mean (fun ω : Alloc m n => g (ω j)) = (∑ a : Fin n, g a) / (n : ℝ) := by
  unfold mean
  let e : Alloc m n ≃ Fin n × ({i : Fin m // i ≠ j} → Fin n) :=
    { toFun := fun ω => (ω j, fun i => ω i.1)
      invFun := fun p i => if h : i = j then p.1 else p.2 ⟨i, h⟩
      left_inv := fun ω => by funext i; by_cases h : i = j <;> simp [h]
      right_inv := fun p => by
        ext i
        · simp
        · simp [i.2] }
  have hsum : (∑ ω : Alloc m n, g (ω j)) =
      (∑ p : Fin n × ({i : Fin m // i ≠ j} → Fin n), g p.1) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type]
  have hcard_eq : Fintype.card {x : Fin m // x = j} = 1 := Fintype.card_unique
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, hcard_eq, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
  have hm' : 0 < m := Fin.pos j
  have hpow : (n : ℝ) ^ m = (n : ℝ) ^ (m - 1) * (n : ℝ) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [hpow]
  field_simp [hn0]

private lemma mean_coord_two {m n : ℕ} (hn : 0 < n) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (g₁ g₂ : Fin n → ℝ) :
    mean (fun ω : Alloc m n => g₁ (ω j₁) * g₂ (ω j₂)) =
      ((∑ a : Fin n, g₁ a) / (n : ℝ)) * ((∑ b : Fin n, g₂ b) / (n : ℝ)) := by
  unfold mean
  let S : Finset (Fin m) := {j₁, j₂}
  have hScard : S.card = 2 := Finset.card_pair hne
  let e : Alloc m n ≃ (Fin n × Fin n) × ({i : Fin m // i ∉ S} → Fin n) :=
    { toFun := fun ω => ((ω j₁, ω j₂), fun i => ω i.1)
      invFun := fun p i =>
        if h1 : i = j₁ then p.1.1
        else if h2 : i = j₂ then p.1.2
        else p.2 ⟨i, by simp [S, h1, h2]⟩
      left_inv := fun ω => by
        funext i
        by_cases h1 : i = j₁
        · subst h1; simp
        · by_cases h2 : i = j₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun p => by
        ext
        · simp
        · simp [hne.symm]
        · rename_i i
          have h1 : i.1 ≠ j₁ := fun h => i.2 (by simp [S, h])
          have h2 : i.1 ≠ j₂ := fun h => i.2 (by simp [S, h])
          simp [h1, h2] }
  have hsum : (∑ ω : Alloc m n, g₁ (ω j₁) * g₂ (ω j₂)) =
      (∑ p : (Fin n × Fin n) × ({i : Fin m // i ∉ S} → Fin n), g₁ p.1.1 * g₂ p.1.2) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type]
  have hconst : (∑ x : Fin n × Fin n, ∑ _ : {i : Fin m // i ∉ S} → Fin n, g₁ x.1 * g₂ x.2) =
      (n : ℝ) ^ (m - 2) * ((∑ a : Fin n, g₁ a) * (∑ b : Fin n, g₂ b)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    have hcard : Fintype.card {i : Fin m // i ∉ S} = m - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hScard]
    rw [hcard, Nat.cast_pow, ← Finset.mul_sum, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  rw [hconst]
  have hm2 : 2 ≤ m := by
    have hle : S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    rw [hScard, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hpow : (n : ℝ) ^ m = (n : ℝ) ^ (m - 2) * ((n : ℝ) * (n : ℝ)) := by
    conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add, pow_two]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [hpow]
  field_simp [hn0]

private lemma mean_load_variance {m n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    mean (fun ω : Alloc m n => ((BinLoadMoments.load ω S : ℝ) - (S.card : ℝ) * ((m : ℝ) / n)) ^ 2) =
      (m : ℝ) * ((S.card : ℝ) / n) * (1 - (S.card : ℝ) / n) := by
  let g : Fin n → ℝ := fun a => (if a ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / n
  have hg_sum : ∑ a : Fin n, g a = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp [hn0]
    ring
  have hg_sq_sum : ∑ a : Fin n, (g a) ^ 2 = (S.card : ℝ) * (1 - (S.card : ℝ) / n) := by
    have hterm : ∀ a : Fin n, (g a) ^ 2 =
        (if a ∈ S then (1 : ℝ) else 0) * (1 - 2 * ((S.card : ℝ) / n)) + ((S.card : ℝ) / n) ^ 2 := by
      intro a
      dsimp only [g]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp [hn0]
    ring
  have hdiff : ∀ ω : Alloc m n,
      (BinLoadMoments.load ω S : ℝ) - (S.card : ℝ) * ((m : ℝ) / n) = ∑ j : Fin m, g (ω j) := by
    intro ω
    simp only [BinLoadMoments.load, g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin, Finset.card_filter, Nat.cast_sum]
    have h1 : (∑ j : Fin m, ((if ω j ∈ S then 1 else 0 : ℕ) : ℝ)) =
        ∑ j : Fin m, (if ω j ∈ S then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [h1]
    ring
  have hsq : ∀ ω : Alloc m n,
      ((BinLoadMoments.load ω S : ℝ) - (S.card : ℝ) * ((m : ℝ) / n)) ^ 2 =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, g (ω j₁) * g (ω j₂) := by
    intro ω
    rw [hdiff ω, sq, Finset.sum_mul_sum]
  simp_rw [hsq, mean_sum]
  have hinner : ∀ j₁ : Fin m,
      (∑ j₂ : Fin m, mean (fun ω : Alloc m n => g (ω j₁) * g (ω j₂))) =
      ((S.card : ℝ) / n) * (1 - (S.card : ℝ) / n) := by
    intro j₁
    rw [Finset.sum_eq_single j₁]
    · have h1 : mean (fun ω : Alloc m n => g (ω j₁) * g (ω j₁)) = (∑ a : Fin n, (g a) ^ 2) / (n : ℝ) := by
        simp_rw [← sq]
        exact mean_coord_one (m := m) hn j₁ (fun a => (g a) ^ 2)
      rw [h1, hg_sq_sum]
      ring
    · intro j₂ _ hne
      rw [mean_coord_two hn (Ne.symm hne) g g, hg_sum]
      simp
    · intro h; exact absurd (Finset.mem_univ j₁) h
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! #### Multinomial Negative Association (`prod_le_one_pow`) -/

private noncomputable def prefixProdMean (r m n : ℕ) (f : ℕ → ℝ) : ℝ :=
  mean (m := m) (n := n) (fun ω => ∏ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.1 < r),
    f (weights ω i))

private noncomputable def fullProdMean (r m : ℕ) (f : ℕ → ℝ) : ℝ :=
  mean (m := m) (n := r) (fun ω => ∏ i : Fin r, f (weights ω i))

private lemma fullProdMean_antitone {r : ℕ} (hr : 0 < r) {f : ℕ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : Antitone f) : Antitone (fun m => fullProdMean r m f) := by
  refine antitone_nat_of_succ_le fun m => ?_
  unfold fullProdMean mean
  let e : Alloc (m + 1) r ≃ Fin r × Alloc m r :=
    { toFun := fun ω => (ω (Fin.last m), fun j => ω j.castSucc)
      invFun := fun p => Fin.snoc (α := fun _ => Fin _) p.2 p.1
      left_inv := fun ω => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := fun p => by
        ext
        · simp
        · simp }
  have hsum :
      (∑ ω : Alloc (m + 1) r, ∏ i : Fin r, f (weights ω i)) =
      ∑ p : Fin r × Alloc m r, ∏ i : Fin r, f (weights (Fin.snoc p.2 p.1) i) :=
    Fintype.sum_equiv e _ _ (fun ω => by
      congr 1; ext i; congr 1
      have hsnoc : Fin.snoc (α := fun _ => Fin r) (fun j : Fin m => ω j.castSucc) (ω (Fin.last m)) = ω := e.left_inv ω
      change weights ω i = weights (Fin.snoc (α := fun _ => Fin r) (fun j : Fin m => ω j.castSucc) (ω (Fin.last m))) i
      rw [hsnoc])
  rw [hsum, Fintype.sum_prod_type]
  have hle :
      (∑ a : Fin r, ∑ ω : Alloc m r, ∏ i : Fin r, f (weights (Fin.snoc ω a) i)) ≤
      (∑ _ : Fin r, ∑ ω : Alloc m r, ∏ i : Fin r, f (weights ω i)) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun ω _ => ?_
    refine Finset.prod_le_prod (fun i _ => hf0 _) fun i _ => hf ?_
    unfold weights BinLoadMoments.load
    have hinj : (Finset.univ.filter fun j : Fin m => ω j ∈ ({i} : Finset (Fin r))).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ ⊆
        (Finset.univ.filter fun j : Fin (m + 1) => Fin.snoc (α := fun _ => Fin r) ω a j ∈ ({i} : Finset (Fin r))) := by
      intro x hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hx ⊢
      rcases hx with ⟨j, hj, rfl⟩
      simpa using hj
    have hcard := Finset.card_le_card hinj
    simpa [Finset.card_map] using hcard
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
  rw [pow_succ, mul_comm ((r : ℝ) ^ m) (r : ℝ)]
  calc (∑ x : Fin r, ∑ y : Alloc m r, ∏ i : Fin r, f (weights (Fin.snoc y x) i)) / ((r : ℝ) * (r : ℝ) ^ m)
      ≤ ((r : ℝ) * ∑ y : Alloc m r, ∏ i : Fin r, f (weights y i)) / ((r : ℝ) * (r : ℝ) ^ m) :=
        div_le_div_of_nonneg_right hle (by positivity)
    _ = (∑ y : Alloc m r, ∏ i : Fin r, f (weights y i)) / (r : ℝ) ^ m := by
        rw [mul_div_mul_left _ _ hr0.ne']

private lemma fullProdMean_monotone {r : ℕ} (hr : 0 < r) {f : ℕ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : Monotone f) : Monotone (fun m => fullProdMean r m f) := by
  refine monotone_nat_of_le_succ fun m => ?_
  unfold fullProdMean mean
  let e : Alloc (m + 1) r ≃ Fin r × Alloc m r :=
    { toFun := fun ω => (ω (Fin.last m), fun j => ω j.castSucc)
      invFun := fun p => Fin.snoc (α := fun _ => Fin _) p.2 p.1
      left_inv := fun ω => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := fun p => by
        ext
        · simp
        · simp }
  have hsum :
      (∑ ω : Alloc (m + 1) r, ∏ i : Fin r, f (weights ω i)) =
      ∑ p : Fin r × Alloc m r, ∏ i : Fin r, f (weights (Fin.snoc p.2 p.1) i) :=
    Fintype.sum_equiv e _ _ (fun ω => by
      congr 1; ext i; congr 1
      have hsnoc : Fin.snoc (α := fun _ => Fin r) (fun j : Fin m => ω j.castSucc) (ω (Fin.last m)) = ω := e.left_inv ω
      change weights ω i = weights (Fin.snoc (α := fun _ => Fin r) (fun j : Fin m => ω j.castSucc) (ω (Fin.last m))) i
      rw [hsnoc])
  rw [hsum, Fintype.sum_prod_type]
  have hle :
      (∑ _ : Fin r, ∑ ω : Alloc m r, ∏ i : Fin r, f (weights ω i)) ≤
      (∑ a : Fin r, ∑ ω : Alloc m r, ∏ i : Fin r, f (weights (Fin.snoc ω a) i)) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun ω _ => ?_
    refine Finset.prod_le_prod (fun i _ => hf0 _) fun i _ => hf ?_
    unfold weights BinLoadMoments.load
    have hinj : (Finset.univ.filter fun j : Fin m => ω j ∈ ({i} : Finset (Fin r))).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ ⊆
        (Finset.univ.filter fun j : Fin (m + 1) => Fin.snoc (α := fun _ => Fin r) ω a j ∈ ({i} : Finset (Fin r))) := by
      intro x hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hx ⊢
      rcases hx with ⟨j, hj, rfl⟩
      simpa using hj
    have hcard := Finset.card_le_card hinj
    simpa [Finset.card_map] using hcard
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
  rw [pow_succ, mul_comm ((r : ℝ) ^ m) (r : ℝ)]
  calc (∑ y : Alloc m r, ∏ i : Fin r, f (weights y i)) / (r : ℝ) ^ m
      = ((r : ℝ) * ∑ y : Alloc m r, ∏ i : Fin r, f (weights y i)) / ((r : ℝ) * (r : ℝ) ^ m) := by
        rw [mul_div_mul_left _ _ hr0.ne']
    _ ≤ (∑ x : Fin r, ∑ y : Alloc m r, ∏ i : Fin r, f (weights (Fin.snoc y x) i)) / ((r : ℝ) * (r : ℝ) ^ m) :=
        div_le_div_of_nonneg_right hle (by positivity)

-- Core fiber decomposition of `Alloc m n` by the subset `A ⊆ Fin m` of balls landing in `[0, r)`!
private lemma alloc_split_sum {m n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (U : ∀ s, Alloc s r → ℝ) (V : ∀ t, Alloc t (n - r) → ℝ) :
    mean (m := m) (n := n) (fun ω =>
      let A := Finset.univ.filter (fun j : Fin m => (ω j).1 < r)
      let eA : Fin A.card ≃ {j : Fin m // j ∈ A} := (Fintype.equivFinOfCardEq (by simp)).symm
      let eAc : Fin (m - A.card) ≃ {j : Fin m // j ∉ A} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])).symm
      U A.card (fun k => ⟨(ω (eA k).1).1, (Finset.mem_filter.1 (eA k).2).2⟩) *
      V (m - A.card) (fun k => ⟨(ω (eAc k).1).1 - r, by
        have hnot := (eAc k).2
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have := (ω (eAc k).1).2
        omega⟩)) =
    ∑ s ∈ Finset.range (m + 1),
      ((m.choose s : ℝ) * ((r : ℝ) / n) ^ s * (1 - (r : ℝ) / n) ^ (m - s)) *
      mean (m := s) (n := r) (U s) *
      mean (m := m - s) (n := n - r) (V (m - s)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hnr0 : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold mean
  -- Partition `∑ ω : Alloc m n` by `A := univ.filter (fun j => (ω j).1 < r)`
  have hpart :
      (∑ ω : Alloc m n,
        let A := Finset.univ.filter (fun j : Fin m => (ω j).1 < r)
        let eA : Fin A.card ≃ {j : Fin m // j ∈ A} := (Fintype.equivFinOfCardEq (by simp)).symm
        let eAc : Fin (m - A.card) ≃ {j : Fin m // j ∉ A} :=
          (Fintype.equivFinOfCardEq (by
            rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])).symm
        U A.card (fun k => ⟨(ω (eA k).1).1, (Finset.mem_filter.1 (eA k).2).2⟩) *
        V (m - A.card) (fun k => ⟨(ω (eAc k).1).1 - r, by
          have hnot := (eAc k).2
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          have := (ω (eAc k).1).2
          omega⟩)) =
      ∑ A : Finset (Fin m),
        (∑ ω₁ : Alloc A.card r, U A.card ω₁) *
        (∑ ω₂ : Alloc (m - A.card) (n - r), V (m - A.card) ω₂) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Alloc m n => Finset.univ.filter (fun j => (ω j).1 < r))
      (t := (Finset.univ : Finset (Finset (Fin m)))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun A _ => ?_
    let eA : Fin A.card ≃ {j : Fin m // j ∈ A} := (Fintype.equivFinOfCardEq (by simp)).symm
    let eAc : Fin (m - A.card) ≃ {j : Fin m // j ∉ A} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])).symm
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_bij
      (fun ω hω =>
        have hA : Finset.univ.filter (fun j : Fin m => (ω j).1 < r) = A := (Finset.mem_filter.1 hω).2
        (fun k => ⟨(ω (eA k).1).1, by
            set j0 := (eA k).1
            have hmem : j0 ∈ A := (eA k).2
            rw [← hA] at hmem; exact (Finset.mem_filter.1 hmem).2⟩,
         fun k => ⟨(ω (eAc k).1).1 - r, by
            set j0 := (eAc k).1
            have hnot : j0 ∉ A := (eAc k).2
            rw [← hA] at hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            have := (ω j0).2; omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ω₁ hω₁ ω₂ hω₂ heq
      have hA₁ : Finset.univ.filter (fun j : Fin m => (ω₁ j).1 < r) = A := (Finset.mem_filter.1 hω₁).2
      have hA₂ : Finset.univ.filter (fun j : Fin m => (ω₂ j).1 < r) = A := (Finset.mem_filter.1 hω₂).2
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext j
      by_cases hj : j ∈ A
      · have hval := congrFun h1 (eA.symm ⟨j, hj⟩)
        simp only [Equiv.apply_symm_apply, Fin.mk.injEq] at hval
        exact Fin.ext hval
      · have hval := congrFun h2 (eAc.symm ⟨j, hj⟩)
        simp only [Equiv.apply_symm_apply, Fin.mk.injEq] at hval
        have hge₁ : r ≤ (ω₁ j).1 := by
          have : j ∉ Finset.univ.filter (fun j : Fin m => (ω₁ j).1 < r) := hA₁.symm ▸ hj
          simpa using this
        have hge₂ : r ≤ (ω₂ j).1 := by
          have : j ∉ Finset.univ.filter (fun j : Fin m => (ω₂ j).1 < r) := hA₂.symm ▸ hj
          simpa using this
        exact Fin.ext (by omega)
    · rintro ⟨ω₁, ω₂⟩ _
      let ω : Alloc m n := fun j =>
        if hj : j ∈ A then ⟨(ω₁ (eA.symm ⟨j, hj⟩)).1, lt_trans (ω₁ (eA.symm ⟨j, hj⟩)).2 hrn⟩
        else ⟨r + (ω₂ (eAc.symm ⟨j, hj⟩)).1, by have := (ω₂ (eAc.symm ⟨j, hj⟩)).2; omega⟩
      have hA : Finset.univ.filter (fun j : Fin m => (ω j).1 < r) = A := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω]
        by_cases hj : j ∈ A
        · simp [hj, (ω₁ _).2]
        · simp [hj]
      refine ⟨ω, Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩, ?_⟩
      refine Prod.ext (funext fun k => Fin.ext ?_) (funext fun k => Fin.ext ?_)
      · simp [ω, (eA k).2]
      · simp [ω, (eAc k).2]
    · intro ω hω
      have hA : Finset.univ.filter (fun j : Fin m => (ω j).1 < r) = A := (Finset.mem_filter.1 hω).2
      dsimp only
      -- Both sides evaluate `U` and `V` on equivalent permutations of `Fin A.card` / `Fin (m - A.card)`
      subst hA
      rfl
  rw [hpart]
  -- Group `∑ A : Finset (Fin m)` by `A.card ∈ range (m + 1)`
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))
    (fun A _ => Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A)))]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsm : s ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  have hcard_fib : ((Finset.univ : Finset (Finset (Fin m))).filter (fun A => A.card = s)).card =
      m.choose s := by
    have hpow : (Finset.univ : Finset (Finset (Fin m))).filter (fun A => A.card = s) =
        (Finset.univ : Finset (Fin m)).powersetCard s := by
      ext A; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hfib :
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.card = s),
        (∑ ω₁ : Alloc A.card r, U A.card ω₁) *
        (∑ ω₂ : Alloc (m - A.card) (n - r), V (m - A.card) ω₂)) =
      (m.choose s : ℝ) *
        ((∑ ω₁ : Alloc s r, U s ω₁) * (∑ ω₂ : Alloc (m - s) (n - r), V (m - s) ω₂)) := by
    have hconst : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.card = s),
        (∑ ω₁ : Alloc A.card r, U A.card ω₁) *
        (∑ ω₂ : Alloc (m - A.card) (n - r), V (m - A.card) ω₂) =
        (∑ ω₁ : Alloc s r, U s ω₁) * (∑ ω₂ : Alloc (m - s) (n - r), V (m - s) ω₂) := by
      intro A hA
      have hAs : A.card = s := (Finset.mem_filter.1 hA).2
      subst hAs
      rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_fib, nsmul_eq_mul]
  rw [hfib]
  have hsub_cast : (1 - (r : ℝ) / n) = ((n - r : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hrn.le]
    field_simp [hn0]
  rw [hsub_cast, div_pow, div_pow]
  have hpow : (n : ℝ) ^ s * (n : ℝ) ^ (m - s) = (n : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' hsm]
  field_simp [hn0, hr0, hnr0]
  rw [← hpow]
  ring

private lemma mean_single_bin_shift {m n : ℕ} (hn : 0 < n) (i : Fin n) (f : ℕ → ℝ) (s : ℕ) :
    mean (m := m) (n := n) (fun ω => f (s + weights ω i)) = BinExtremes.one n f m s := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  induction m generalizing s with
  | zero =>
    unfold mean BinExtremes.one weights BinLoadMoments.load
    simp
  | succ m ih =>
    rw [BinExtremes.one, ← ih (s + 1), ← ih s]
    unfold mean
    let e : Alloc (m + 1) n ≃ Fin n × Alloc m n :=
      { toFun := fun ω => (ω (Fin.last m), fun j => ω j.castSucc)
        invFun := fun p => Fin.snoc (α := fun _ => Fin _) p.2 p.1
        left_inv := fun ω => by
          funext j; refine Fin.lastCases ?_ ?_ j <;> simp
        right_inv := fun p => by ext <;> simp }
    have hsum :
        (∑ ω : Alloc (m + 1) n, f (s + weights ω i)) =
        ∑ a : Fin n, ∑ ω : Alloc m n, f (s + weights (Fin.snoc (α := fun _ => Fin n) ω a) i) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ (fun ω => ?_)
      have hsnoc : Fin.snoc (α := fun _ => Fin n) (fun j : Fin m => ω j.castSucc) (ω (Fin.last m)) = ω := e.left_inv ω
      change f (s + weights ω i) =
        f (s + weights (Fin.snoc (α := fun _ => Fin n) (fun j : Fin m => ω j.castSucc) (ω (Fin.last m))) i)
      rw [hsnoc]
    have hwt_snoc : ∀ (a : Fin n) (ω : Alloc m n),
        weights (Fin.snoc (α := fun _ => Fin n) ω a) i = weights ω i + if a = i then 1 else 0 := by
      intro a ω
      unfold weights BinLoadMoments.load
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
      simp
    rw [hsum]
    have hsplit :
        (∑ a : Fin n, ∑ ω : Alloc m n, f (s + weights (Fin.snoc ω a) i)) =
        (∑ ω : Alloc m n, f (s + 1 + weights ω i)) +
        ((n : ℝ) - 1) * (∑ ω : Alloc m n, f (s + weights ω i)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hwt_snoc i ω, if_pos rfl]
        congr 1; omega
      · have hne : ∀ a ∈ Finset.univ.erase i,
            (∑ ω : Alloc m n, f (s + weights (Fin.snoc ω a) i)) =
            ∑ ω : Alloc m n, f (s + weights ω i) := by
          intro a ha
          have hai : a ≠ i := (Finset.mem_erase.1 ha).1
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hwt_snoc a ω, if_neg hai, add_zero]
        rw [Finset.sum_congr rfl hne, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    rw [hsplit, pow_succ]
    field_simp [hn0]

private lemma prefixProdMean_step {m n r : ℕ} (hr : 0 < r) (hrn : r < n) {f : ℕ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hmono : Antitone f ∨ Monotone f) :
    prefixProdMean (r + 1) m n f ≤ prefixProdMean r m n f * BinExtremes.one n f m 0 := by
  let U : ∀ s, Alloc s r → ℝ := fun _ ω => ∏ i : Fin r, f (weights ω i)
  let V : ∀ t, Alloc t (n - r) → ℝ := fun _ ω => f (weights ω ⟨0, by omega⟩)
  -- Helper: match `weights` on prefix `[0, r)` and bin `r` with fiber coordinates
  have hU_eq : ∀ (ω : Alloc m n),
      let A := Finset.univ.filter (fun j : Fin m => (ω j).1 < r)
      let eA : Fin A.card ≃ {j : Fin m // j ∈ A} := (Fintype.equivFinOfCardEq (by simp)).symm
      U A.card (fun k => ⟨(ω (eA k).1).1, (Finset.mem_filter.1 (eA k).2).2⟩) =
      ∏ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.1 < r), f (weights ω i) := by
    intro ω
    dsimp only [U]
    let A := Finset.univ.filter (fun j : Fin m => (ω j).1 < r)
    let eA : Fin A.card ≃ {j : Fin m // j ∈ A} := (Fintype.equivFinOfCardEq (by simp)).symm
    refine Finset.prod_bij (fun (i : Fin r) _ => (⟨i.1, lt_trans i.2 hrn⟩ : Fin n))
      (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩)
      (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.1, (Finset.mem_filter.1 hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => ?_)
    congr 1
    unfold weights BinLoadMoments.load
    refine Finset.card_bij (fun k _ => (eA k).1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ h
      exact eA.injective (Subtype.ext h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj
      have hjA : j ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hj]; exact i.2⟩
      refine ⟨eA.symm ⟨j, hjA⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      have happ : (eA (eA.symm ⟨j, hjA⟩)).1 = j := congrArg Subtype.val (eA.apply_symm_apply ⟨j, hjA⟩)
      dsimp only [eA] at happ ⊢
      rw [happ]
      exact congrArg Fin.val hj
  have hV_eq : ∀ (ω : Alloc m n),
      let A := Finset.univ.filter (fun j : Fin m => (ω j).1 < r)
      let eAc : Fin (m - A.card) ≃ {j : Fin m // j ∉ A} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])).symm
      V (m - A.card) (fun k => ⟨(ω (eAc k).1).1 - r, by
        have hnot := (eAc k).2
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have := (ω (eAc k).1).2
        omega⟩) =
      f (weights ω ⟨r, hrn⟩) := by
    intro ω
    dsimp only [V]
    congr 1
    let A := Finset.univ.filter (fun j : Fin m => (ω j).1 < r)
    let eAc : Fin (m - A.card) ≃ {j : Fin m // j ∉ A} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])).symm
    unfold weights BinLoadMoments.load
    refine Finset.card_bij (fun k _ => (eAc k).1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff] at hk ⊢
      have hnot := (eAc k).2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      change (ω (eAc k).1).1 - r = 0 at hk
      change (ω (eAc k).1).1 = r
      omega
    · intro k₁ _ k₂ _ h
      exact eAc.injective (Subtype.ext h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj
      have hjAc : j ∉ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        rw [hj]
      refine ⟨eAc.symm ⟨j, hjAc⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      have happ : (eAc (eAc.symm ⟨j, hjAc⟩)).1 = j := congrArg Subtype.val (eAc.apply_symm_apply ⟨j, hjAc⟩)
      dsimp only [eAc] at happ ⊢
      rw [happ]
      have := congrArg Fin.val hj
      dsimp only at this
      omega
  -- Express `prefixProdMean (r + 1)`, `prefixProdMean r`, and `one n f m 0` via `alloc_split_sum`!
  have hLHS :
      prefixProdMean (r + 1) m n f =
      ∑ s ∈ Finset.range (m + 1),
        ((m.choose s : ℝ) * ((r : ℝ) / n) ^ s * (1 - (r : ℝ) / n) ^ (m - s)) *
        fullProdMean r s f *
        BinExtremes.one (n - r) f (m - s) 0 := by
    have hsplit := alloc_split_sum (m := m) hr hrn U V
    have hlhs_eq :
        prefixProdMean (r + 1) m n f =
        mean (m := m) (n := n) (fun ω =>
          (∏ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.1 < r), f (weights ω i)) *
          f (weights ω ⟨r, hrn⟩)) := by
      unfold prefixProdMean
      congr 1; funext ω
      have hfilt :
          (Finset.univ : Finset (Fin n)).filter (fun i => i.1 < r + 1) =
          insert ⟨r, hrn⟩ ((Finset.univ : Finset (Fin n)).filter (fun i => i.1 < r)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨r, hrn⟩ : Fin n) ∉ (Finset.univ : Finset (Fin n)).filter (fun i => i.1 < r) := by
        simp
      rw [hfilt, Finset.prod_insert hnot, mul_comm]
    have hmid :
        (mean (m := m) (n := n) fun ω =>
          (∏ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.1 < r), f (weights ω i)) *
          f (weights ω ⟨r, hrn⟩)) =
        ∑ s ∈ Finset.range (m + 1),
          ((m.choose s : ℝ) * ((r : ℝ) / n) ^ s * (1 - (r : ℝ) / n) ^ (m - s)) *
          mean (m := s) (n := r) (U s) *
          mean (m := m - s) (n := n - r) (V (m - s)) := by
      rw [← hsplit]
      congr 1; funext ω; dsimp only
      rw [hU_eq ω, hV_eq ω]
    rw [hlhs_eq, hmid]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    have hv := mean_single_bin_shift (m := m - s) (n := n - r) (by omega) ⟨0, by omega⟩ f 0
    simpa [V] using hv
  have hRHS1 :
      prefixProdMean r m n f =
      ∑ s ∈ Finset.range (m + 1),
        ((m.choose s : ℝ) * ((r : ℝ) / n) ^ s * (1 - (r : ℝ) / n) ^ (m - s)) *
        fullProdMean r s f := by
    have hsplit := alloc_split_sum (m := m) hr hrn U (fun _ _ => 1)
    have h1 : ∀ t, mean (m := t) (n := n - r) (fun _ => (1 : ℝ)) = 1 := fun t => by
      unfold mean
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow]
      have hnr0 : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact div_self (pow_ne_zero t hnr0)
    have hmid :
        prefixProdMean r m n f =
        ∑ s ∈ Finset.range (m + 1),
          ((m.choose s : ℝ) * ((r : ℝ) / n) ^ s * (1 - (r : ℝ) / n) ^ (m - s)) *
          mean (m := s) (n := r) (U s) *
          mean (m := m - s) (n := n - r) (fun _ => (1 : ℝ)) := by
      rw [← hsplit]
      unfold prefixProdMean
      congr 1; funext ω; dsimp only
      rw [hU_eq ω, mul_one]
    rw [hmid]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h1 (m - s), mul_one]
    rfl
  have hRHS2 :
      BinExtremes.one n f m 0 =
      ∑ s ∈ Finset.range (m + 1),
        ((m.choose s : ℝ) * ((r : ℝ) / n) ^ s * (1 - (r : ℝ) / n) ^ (m - s)) *
        BinExtremes.one (n - r) f (m - s) 0 := by
    have hsplit := alloc_split_sum (m := m) hr hrn (fun _ _ => 1) V
    have h1 : ∀ s, mean (m := s) (n := r) (fun _ => (1 : ℝ)) = 1 := fun s => by
      unfold mean
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow]
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
      exact div_self (pow_ne_zero s hr0)
    have hsingle := mean_single_bin_shift (m := m) (n := n) (by omega) ⟨r, hrn⟩ f 0
    have hmid :
        BinExtremes.one n f m 0 =
        ∑ s ∈ Finset.range (m + 1),
          ((m.choose s : ℝ) * ((r : ℝ) / n) ^ s * (1 - (r : ℝ) / n) ^ (m - s)) *
          mean (m := s) (n := r) (fun _ => (1 : ℝ)) *
          mean (m := m - s) (n := n - r) (V (m - s)) := by
      rw [← hsingle, ← hsplit]
      congr 1; funext ω; dsimp only
      rw [one_mul, hV_eq ω, zero_add]
    rw [hmid]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h1 s, mul_one]
    congr 1
    have hv := mean_single_bin_shift (m := m - s) (n := n - r) (by omega) ⟨0, by omega⟩ f 0
    simpa [V] using hv
  rw [hLHS, hRHS1, hRHS2]
  -- Apply Chebyshev's sum inequality on `s ∈ range (m + 1)`!
  let w : ℕ → ℝ := fun s => (m.choose s : ℝ) * ((r : ℝ) / n) ^ s * (1 - (r : ℝ) / n) ^ (m - s)
  have hp0 : 0 ≤ (r : ℝ) / n := by positivity
  have hp1 : (r : ℝ) / n ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.2 (by omega))]
    exact Nat.cast_le.2 hrn.le
  have hnr_pos : 0 < n - r := by omega
  have hq0 : 0 ≤ 1 / ((n - r : ℕ) : ℝ) := by positivity
  have hq1 : 1 / ((n - r : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.2 hnr_pos)]
    exact_mod_cast hnr_pos
  have hw_nonneg : ∀ s ∈ Finset.range (m + 1), 0 ≤ w s := fun s _ => by
    dsimp only [w]
    have : 0 ≤ 1 - (r : ℝ) / n := sub_nonneg.2 hp1
    positivity
  have hw_sum : ∑ s ∈ Finset.range (m + 1), w s = 1 := by
    have := binomExpect_const ((r : ℝ) / n) 1 m 0
    simpa [binomExpect, w] using this
  refine chebyshev_sum_opp (Finset.range (m + 1)) w
    (fun s => fullProdMean r s f) (fun s => BinExtremes.one (n - r) f (m - s) 0)
    hw_nonneg hw_sum ?_
  intro s₁ _ s₂ _
  rcases hmono with hanti | hmon
  · have hu : Antitone (fun s => fullProdMean r s f) := fullProdMean_antitone hr hf0 hanti
    have hv : Monotone (fun s => BinExtremes.one (n - r) f (m - s) 0) := by
      intro a b hab
      dsimp only
      rw [one_eq_binomExpect hnr_pos, one_eq_binomExpect hnr_pos]
      exact binomExpect_antitone_m hq0 hq1 hanti (Nat.sub_le_sub_left hab m) 0
    rcases le_total s₁ s₂ with h12 | h21
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hu h12)) (sub_nonpos.2 (hv h12))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hu h21)) (sub_nonneg.2 (hv h21))
  · have hu : Monotone (fun s => fullProdMean r s f) := fullProdMean_monotone hr hf0 hmon
    have hv : Antitone (fun s => BinExtremes.one (n - r) f (m - s) 0) := by
      intro a b hab
      dsimp only
      rw [one_eq_binomExpect hnr_pos, one_eq_binomExpect hnr_pos]
      exact binomExpect_monotone_m hq0 hq1 hmon (Nat.sub_le_sub_left hab m) 0
    rcases le_total s₁ s₂ with h12 | h21
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hu h12)) (sub_nonneg.2 (hv h12))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hu h21)) (sub_nonpos.2 (hv h21))

private lemma prod_mean_le_one_pow {m n : ℕ} (hn : 0 < n) {f : ℕ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hmono : Antitone f ∨ Monotone f) :
    mean (m := m) (n := n) (fun ω => ∏ i : Fin n, f (weights ω i)) ≤
      (BinExtremes.one n f m 0) ^ n := by
  have hone_nonneg : 0 ≤ BinExtremes.one n f m 0 := by
    rw [one_eq_binomExpect hn]
    have hp0 : 0 ≤ 1 / (n : ℝ) := by positivity
    have hp1 : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.2 hn)]; exact_mod_cast hn
    exact binomExpect_nonneg hp0 hp1 hf0 m 0
  have hrec : ∀ r ≤ n, prefixProdMean r m n f ≤ (BinExtremes.one n f m 0) ^ r := by
    intro r
    induction r with
    | zero =>
      intro _
      unfold prefixProdMean mean
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_pow, pow_zero]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      rw [div_self (pow_ne_zero m hn0)]
    | succ r ih =>
      intro hr1
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · -- r = 0: single bin `⟨0, hn⟩`
        have hfilt : (Finset.univ : Finset (Fin n)).filter (fun i => i.1 < 1) = {⟨0, hn⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        unfold prefixProdMean
        rw [hfilt, pow_one]
        simp only [Finset.prod_singleton]
        have h0 := mean_single_bin_shift (m := m) hn ⟨0, hn⟩ f 0
        simp only [zero_add] at h0
        exact h0.le
      · calc prefixProdMean (r + 1) m n f
            ≤ prefixProdMean r m n f * BinExtremes.one n f m 0 :=
              prefixProdMean_step hr_pos (by omega) hf0 hmono
          _ ≤ (BinExtremes.one n f m 0) ^ r * BinExtremes.one n f m 0 :=
              mul_le_mul_of_nonneg_right (ih (by omega)) hone_nonneg
          _ = (BinExtremes.one n f m 0) ^ (r + 1) := by rw [pow_succ]
  have hfull : prefixProdMean n m n f = mean (m := m) (n := n) (fun ω => ∏ i : Fin n, f (weights ω i)) := by
    unfold prefixProdMean
    congr 1; funext ω
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun i => i.1 < n) = Finset.univ := by
      ext i; simp
    rw [hfilt]
  rw [← hfull]
  exact hrec n (le_refl n)

private lemma below_nonneg (high x : ℕ) : 0 ≤ BinExtremes.below high x := by
  unfold BinExtremes.below; split_ifs <;> norm_num

private lemma below_antitone (high : ℕ) : Antitone (BinExtremes.below high) := by
  intro x y hxy
  unfold BinExtremes.below
  split_ifs <;> first | exact le_refl _ | exact zero_le_one | (exfalso; omega)

private lemma above_nonneg (low x : ℕ) : 0 ≤ BinExtremes.above low x := by
  unfold BinExtremes.above; split_ifs <;> norm_num

private lemma above_monotone (low : ℕ) : Monotone (BinExtremes.above low) := by
  intro x y hxy
  unfold BinExtremes.above
  split_ifs <;> first | exact le_refl _ | exact zero_le_one | (exfalso; omega)

private lemma prod_below_eq_ite {m n : ℕ} (high : ℕ) (ω : Alloc m n) :
    (∏ i : Fin n, BinExtremes.below high (weights ω i)) =
      if ∀ i : Fin n, weights ω i < high then 1 else 0 := by
  by_cases h : ∀ i : Fin n, weights ω i < high
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i _ => by simp [BinExtremes.below, h i]
  · rw [if_neg h]
    push Not at h
    rcases h with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [BinExtremes.below, show ¬ weights ω i₀ < high by omega]

private lemma prod_above_eq_ite {m n : ℕ} (low : ℕ) (ω : Alloc m n) :
    (∏ i : Fin n, BinExtremes.above low (weights ω i)) =
      if ∀ i : Fin n, low < weights ω i then 1 else 0 := by
  by_cases h : ∀ i : Fin n, low < weights ω i
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i _ => by simp [BinExtremes.above, h i]
  · rw [if_neg h]
    push Not at h
    rcases h with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [BinExtremes.above, show ¬ low < weights ω i₀ by omega]

private lemma part4 :
    ∀ {m n k : ℕ}, 0 < n → k ≤ n → ∀ (low high : ℕ) {h η : ℝ},
      0 < h → 0 < η → failureProbability (m := m) (n := n) k low high h η ≤
        (BinExtremes.one n (BinExtremes.below high) m 0) ^ n +
        (BinExtremes.one n (BinExtremes.above low) m 0) ^ n +
        ((k : ℝ) * ((m : ℝ) / n) / h ^ 2) / η := by
  intro m n k hn hkn low high h η hh hη
  classical
  let badSets : Alloc m n → Finset (Finset (Fin n)) := fun ω =>
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun S => h ≤ |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / n)|)
  have hpointwise : ∀ ω : Alloc m n,
      (if windowGood k low high h η ω then (0 : ℝ) else 1) ≤
      (if ∀ i, weights ω i < high then (1 : ℝ) else 0) +
      (if ∀ i, low < weights ω i then (1 : ℝ) else 0) +
      (if η * (n.choose k : ℝ) < ((badSets ω).card : ℝ) then (1 : ℝ) else 0) := by
    intro ω
    by_cases hgood : windowGood k low high h η ω
    · rw [if_pos hgood]
      have h1 : (0 : ℝ) ≤ if ∀ i, weights ω i < high then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if ∀ i, low < weights ω i then 1 else 0 := by split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if η * (n.choose k : ℝ) < ((badSets ω).card : ℝ) then 1 else 0 := by
        split_ifs <;> norm_num
      linarith
    · rw [if_neg hgood]
      by_contra hlt
      push Not at hlt
      have hhi : ¬ ∀ i, weights ω i < high := by
        intro h1; rw [if_pos h1] at hlt
        have h2 : (0 : ℝ) ≤ if ∀ i, low < weights ω i then 1 else 0 := by split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ if η * (n.choose k : ℝ) < ((badSets ω).card : ℝ) then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      have hlo : ¬ ∀ i, low < weights ω i := by
        intro h2; rw [if_pos h2] at hlt
        have h1 : (0 : ℝ) ≤ if ∀ i, weights ω i < high then 1 else 0 := by rw [if_neg hhi]
        have h3 : (0 : ℝ) ≤ if η * (n.choose k : ℝ) < ((badSets ω).card : ℝ) then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      have hbad : ¬ (η * (n.choose k : ℝ) < ((badSets ω).card : ℝ)) := by
        intro h3; rw [if_pos h3] at hlt
        have h1 : (0 : ℝ) ≤ if ∀ i, weights ω i < high then 1 else 0 := by rw [if_neg hhi]
        have h2 : (0 : ℝ) ≤ if ∀ i, low < weights ω i then 1 else 0 := by rw [if_neg hlo]
        linarith
      push Not at hhi hlo hbad
      rcases hhi with ⟨b₀, hb₀⟩
      rcases hlo with ⟨a₀, ha₀⟩
      apply hgood
      intro a b hab hmin hmax t ht_lo ht_hi
      have hwa : weights ω a ≤ low := le_trans (hmin a₀) ha₀
      have hwb : high ≤ weights ω b := le_trans hb₀ (hmax b₀)
      -- Every S ∈ eligible a b k \ badSets ω is counted in PivotalSets.count
      have hsub_elig : eligible a b k ⊆
          ((eligible a b k).filter (fun S => pivotal (weights ω) S b t ∧ ¬ pivotal (weights ω) S a t)) ∪
          badSets ω := by
        intro S hS
        rw [Finset.mem_union]
        by_cases hdev : S ∈ badSets ω
        · exact Or.inr hdev
        · left
          refine Finset.mem_filter.2 ⟨hS, ?_⟩
          rw [eligible, Finset.mem_powersetCard] at hS
          have hsub : S ⊆ (Finset.univ.erase a).erase b := hS.1
          have ha : a ∉ S := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (hsub h)).2).1 rfl
          have hb : b ∉ S := fun h => (Finset.mem_erase.1 (hsub h)).1 rfl
          have hpow : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hS.2⟩
          have hlt_h : |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / n)| < h := by
            by_contra hge
            push Not at hge
            exact hdev (Finset.mem_filter.2 ⟨hpow, hge⟩)
          have habs := abs_lt.1 hlt_h
          rw [pivotal_diff_iff (weights ω) ha hb, ← load_eq_sum_weights ω S]
          have h1 : ((BinLoadMoments.load ω S + weights ω a : ℕ) : ℝ) < (t : ℝ) := by
            push_cast
            have hwa' : (weights ω a : ℝ) ≤ (low : ℝ) := Nat.cast_le.2 hwa
            linarith
          have h2 : (t : ℝ) ≤ ((BinLoadMoments.load ω S + weights ω b : ℕ) : ℝ) := by
            push_cast
            have hwb' : (high : ℝ) ≤ (weights ω b : ℝ) := Nat.cast_le.2 hwb
            linarith
          exact ⟨Nat.cast_lt.1 h1, Nat.cast_le.1 h2⟩
      have hcard_nat : (n - 2).choose k ≤ count (weights ω) a b k t + (badSets ω).card := by
        rw [← card_eligible hab k]
        exact le_trans (Finset.card_le_card hsub_elig) (Finset.card_union_le _ _)
      have hcard_real : ((n - 2).choose k : ℝ) ≤ (count (weights ω) a b k t : ℝ) + ((badSets ω).card : ℝ) := by
        exact_mod_cast hcard_nat
      linarith
  have hmean_union :
      failureProbability (m := m) (n := n) k low high h η ≤
      mean (m := m) (n := n) (fun ω => if ∀ i, weights ω i < high then (1 : ℝ) else 0) +
      mean (m := m) (n := n) (fun ω => if ∀ i, low < weights ω i then (1 : ℝ) else 0) +
      mean (m := m) (n := n) (fun ω => if η * (n.choose k : ℝ) < ((badSets ω).card : ℝ) then (1 : ℝ) else 0) := by
    unfold failureProbability
    rw [← mean_add, ← mean_add]
    exact mean_mono hpointwise
  -- Bound Term 1
  have hT1 :
      mean (m := m) (n := n) (fun ω => if ∀ i, weights ω i < high then (1 : ℝ) else 0) ≤
      (BinExtremes.one n (BinExtremes.below high) m 0) ^ n := by
    simp_rw [← prod_below_eq_ite high]
    exact prod_mean_le_one_pow hn (below_nonneg high) (Or.inl (below_antitone high))
  -- Bound Term 2
  have hT2 :
      mean (m := m) (n := n) (fun ω => if ∀ i, low < weights ω i then (1 : ℝ) else 0) ≤
      (BinExtremes.one n (BinExtremes.above low) m 0) ^ n := by
    simp_rw [← prod_above_eq_ite low]
    exact prod_mean_le_one_pow hn (above_nonneg low) (Or.inr (above_monotone low))
  -- Bound Term 3 via Markov + Chebyshev + Variance
  have hT3 :
      mean (m := m) (n := n) (fun ω => if η * (n.choose k : ℝ) < ((badSets ω).card : ℝ) then (1 : ℝ) else 0) ≤
      ((k : ℝ) * ((m : ℝ) / n) / h ^ 2) / η := by
    have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkn)
    have hdenom_pos : 0 < η * (n.choose k : ℝ) := mul_pos hη hchoose_pos
    have hmarkov : ∀ ω : Alloc m n,
        (if η * (n.choose k : ℝ) < ((badSets ω).card : ℝ) then (1 : ℝ) else 0) ≤
        ((badSets ω).card : ℝ) / (η * (n.choose k : ℝ)) := by
      intro ω
      split_ifs with hlt
      · rw [le_div_iff₀ hdenom_pos]; linarith
      · positivity
    have h1 := mean_mono hmarkov
    rw [mean_div_const] at h1
    have hbad_mean :
        mean (m := m) (n := n) (fun ω => ((badSets ω).card : ℝ)) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          mean (m := m) (n := n) (fun ω =>
            if h ≤ |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / n)| then (1 : ℝ) else 0) := by
      rw [← mean_sum]
      congr 1; funext ω
      dsimp only [badSets]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [hbad_mean] at h1
    have hcheb : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        mean (m := m) (n := n) (fun ω =>
          if h ≤ |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / n)| then (1 : ℝ) else 0) ≤
        (k : ℝ) * ((m : ℝ) / n) / h ^ 2 := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.1 hS).2
      have hpw : ∀ ω : Alloc m n,
          (if h ≤ |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / n)| then (1 : ℝ) else 0) ≤
          ((BinLoadMoments.load ω S : ℝ) - (S.card : ℝ) * ((m : ℝ) / n)) ^ 2 / h ^ 2 := by
        intro ω
        rw [hScard]
        split_ifs with hge
        · rw [le_div_iff₀ (sq_pos_of_pos hh), one_mul]
          have hsq := pow_le_pow_left₀ hh.le hge 2
          rwa [sq_abs] at hsq
        · positivity
      have hm1 := mean_mono hpw
      rw [mean_div_const, mean_load_variance hn S, hScard] at hm1
      refine le_trans hm1 (div_le_div_of_nonneg_right ?_ (sq_nonneg h))
      have hfrac : 0 ≤ (k : ℝ) / n := by positivity
      have hle1 : 1 - (k : ℝ) / n ≤ 1 := by linarith
      have hkm : 0 ≤ (m : ℝ) * ((k : ℝ) / n) := by positivity
      calc (m : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)
          ≤ (m : ℝ) * ((k : ℝ) / n) * 1 := mul_le_mul_of_nonneg_left hle1 hkm
        _ = (k : ℝ) * ((m : ℝ) / n) := by ring
    have hsum_le :
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          mean (m := m) (n := n) (fun ω =>
            if h ≤ |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / n)| then (1 : ℝ) else 0)) ≤
        (n.choose k : ℝ) * ((k : ℝ) * ((m : ℝ) / n) / h ^ 2) := by
      calc _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ((k : ℝ) * ((m : ℝ) / n) / h ^ 2) := Finset.sum_le_sum hcheb
        _ = (n.choose k : ℝ) * ((k : ℝ) * ((m : ℝ) / n) / h ^ 2) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    calc mean (m := m) (n := n) (fun ω => if η * (n.choose k : ℝ) < ((badSets ω).card : ℝ) then (1 : ℝ) else 0)
        ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            mean (m := m) (n := n) (fun ω =>
              if h ≤ |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / n)| then (1 : ℝ) else 0)) /
          (η * (n.choose k : ℝ)) := h1
      _ ≤ ((n.choose k : ℝ) * ((k : ℝ) * ((m : ℝ) / n) / h ^ 2)) / (η * (n.choose k : ℝ)) :=
          div_le_div_of_nonneg_right hsum_le hdenom_pos.le
      _ = ((k : ℝ) * ((m : ℝ) / n) / h ^ 2) / η := by
          rw [mul_comm η (n.choose k : ℝ), mul_div_mul_left _ _ hchoose_pos.ne']
  linarith

/-! ### Part 5: Zero-Stirling Cramér Tilting Tail Bounds and `centralFailure` -/

private lemma choose_le_four_mul_choose_sub_two {n k : ℕ} (h : 2 * (k + 1) ≤ n) :
    (n.choose k : ℝ) ≤ 4 * ((n - 2).choose k : ℝ) := by
  have hnat : n.choose k ≤ 4 * (n - 2).choose k := by
    have hid : (n - k) * (n - k - 1) * n.choose k = n * (n - 1) * (n - 2).choose k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n - 2 by omega)
      have hn_fac : n.factorial = n * (n - 1) * (n - 2).factorial := by
        rcases n with _ | _ | n'
        · omega
        · omega
        · simp [Nat.factorial_succ]; ring
      have hnk_fac : (n - k).factorial = (n - k) * (n - k - 1) * (n - 2 - k).factorial := by
        have hge : 2 ≤ n - k := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hge
        have hsub : n - 2 - k = d := by omega
        rw [hd, hsub]
        have hsub1 : d + 2 - 1 = d + 1 := by omega
        rw [hsub1]
        simp [Nat.factorial_succ]; ring
      have hpos : 0 < k.factorial * (n - 2 - k).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc (n - k) * (n - k - 1) * n.choose k * (k.factorial * (n - 2 - k).factorial)
          = n.choose k * k.factorial * ((n - k) * (n - k - 1) * (n - 2 - k).factorial) := by ring
        _ = n.choose k * k.factorial * (n - k).factorial := by rw [hnk_fac]
        _ = n.factorial := h1
        _ = n * (n - 1) * (n - 2).factorial := hn_fac
        _ = n * (n - 1) * ((n - 2).choose k * k.factorial * (n - 2 - k).factorial) := by rw [← h2]
        _ = n * (n - 1) * (n - 2).choose k * (k.factorial * (n - 2 - k).factorial) := by ring
    have hcoeff : n * (n - 1) ≤ 4 * ((n - k) * (n - k - 1)) := by
      have h1 : n ≤ 2 * (n - k) := by omega
      have h2 : n - 1 ≤ 2 * (n - k - 1) := by omega
      calc n * (n - 1) ≤ (2 * (n - k)) * (2 * (n - k - 1)) := Nat.mul_le_mul h1 h2
        _ = 4 * ((n - k) * (n - k - 1)) := by ring
    have hpos : 0 < (n - k) * (n - k - 1) := by
      have h1 : 0 < n - k := by omega
      have h2 : 0 < n - k - 1 := by omega
      exact Nat.mul_pos h1 h2
    have hmul : (n - k) * (n - k - 1) * n.choose k ≤ (n - k) * (n - k - 1) * (4 * (n - 2).choose k) := by
      rw [hid]
      calc n * (n - 1) * (n - 2).choose k
          ≤ (4 * ((n - k) * (n - k - 1))) * (n - 2).choose k := Nat.mul_le_mul_right _ hcoeff
        _ = (n - k) * (n - k - 1) * (4 * (n - 2).choose k) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos
  exact_mod_cast hnat

private lemma binomExpect_chebyshev {q A : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hA : 0 < A) (m : ℕ) :
    1 - (m : ℝ) * q * (1 - q) / A ^ 2 ≤
      binomExpect q (fun j => if |(j : ℝ) - (m : ℝ) * q| ≤ A then 1 else 0) m 0 := by
  have hpw : ∀ j : ℕ,
      (1 : ℝ) - ((j : ℝ) - (0 + (m : ℝ) * q)) ^ 2 / A ^ 2 ≤
      if |(j : ℝ) - (m : ℝ) * q| ≤ A then 1 else 0 := by
    intro j
    simp only [zero_add]
    split_ifs with hle
    · have : 0 ≤ ((j : ℝ) - (m : ℝ) * q) ^ 2 / A ^ 2 := by positivity
      linarith
    · push Not at hle
      have hsq : A ^ 2 ≤ ((j : ℝ) - (m : ℝ) * q) ^ 2 := by
        have h2 := pow_le_pow_left₀ hA.le hle.le 2
        rwa [sq_abs] at h2
      have hge1 : 1 ≤ ((j : ℝ) - (m : ℝ) * q) ^ 2 / A ^ 2 := by
        rwa [one_le_div (sq_pos_of_pos hA)]
      linarith
  have h1 := binomExpect_mono hq0 hq1 hpw m 0
  rw [binomExpect_sub, binomExpect_const] at h1
  have hdiv : binomExpect q (fun j => ((j : ℝ) - (0 + (m : ℝ) * q)) ^ 2 / A ^ 2) m 0 =
      (m : ℝ) * q * (1 - q) / A ^ 2 := by
    have hfun : (fun j : ℕ => ((j : ℝ) - (0 + (m : ℝ) * q)) ^ 2 / A ^ 2) =
        fun j : ℕ => (1 / A ^ 2) * ((j : ℝ) - ((0 : ℕ) + (m : ℝ) * q)) ^ 2 := by
      funext j; simp [div_eq_mul_inv, mul_comm]
    rw [hfun, binomExpect_mul_const, binomExpect_sq]
    ring
  rw [hdiv] at h1
  exact h1

-- Likelihood-ratio lower bound for tilted `Bin(m, q)` vs `Bin(m, p)`!
private lemma likelihood_ratio_upper {p q t : ℝ} {m j : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (hq_eq : q = p * (1 + t)) (hjm : j ≤ m) :
    Real.exp (-(((j : ℝ) - (m : ℝ) * p) * t / (1 - p))) * (q ^ j * (1 - q) ^ (m - j)) ≤
      p ^ j * (1 - p) ^ (m - j) := by
  have h1mp : 0 < 1 - p := sub_pos.2 hp1
  have h1mq : 0 < 1 - q := sub_pos.2 hq1
  have hqp_pos : 0 < q / p := div_pos hq0 hp0
  have h1p1q_pos : 0 < (1 - p) / (1 - q) := div_pos h1mp h1mq
  have hlog1 : Real.log (q / p) ≤ t := by
    have hqp : q / p = 1 + t := by rw [hq_eq, mul_div_cancel_left₀ _ hp0.ne']
    rw [hqp]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
    linarith
  have hlog2 : p * t / (1 - p) ≤ Real.log ((1 - p) / (1 - q)) := by
    have := Real.one_sub_inv_le_log_of_pos h1p1q_pos
    have hsub : 1 - ((1 - p) / (1 - q))⁻¹ = p * t / (1 - p) := by
      rw [inv_div, hq_eq]
      field_simp [h1mp.ne']
      ring
    rwa [hsub] at this
  have hlog_tot :
      -(((j : ℝ) - (m : ℝ) * p) * t / (1 - p)) ≤
      -((j : ℝ) * Real.log (q / p)) + ((m - j : ℕ) : ℝ) * Real.log ((1 - p) / (1 - q)) := by
    have h1 : -((j : ℝ) * t) ≤ -((j : ℝ) * Real.log (q / p)) := by
      have := mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg j)
      linarith
    have h2 : ((m - j : ℕ) : ℝ) * (p * t / (1 - p)) ≤
        ((m - j : ℕ) : ℝ) * Real.log ((1 - p) / (1 - q)) :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    have halg :
        -((j : ℝ) * t) + ((m - j : ℕ) : ℝ) * (p * t / (1 - p)) =
        -(((j : ℝ) - (m : ℝ) * p) * t / (1 - p)) := by
      rw [Nat.cast_sub hjm]
      field_simp [h1mp.ne']
      ring
    linarith
  have hexp_le := Real.exp_le_exp.2 hlog_tot
  have hexp_eq :
      Real.exp (-((j : ℝ) * Real.log (q / p)) + ((m - j : ℕ) : ℝ) * Real.log ((1 - p) / (1 - q))) =
      (p ^ j * (1 - p) ^ (m - j)) / (q ^ j * (1 - q) ^ (m - j)) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hqp_pos, Real.exp_log h1p1q_pos, div_pow, div_pow, inv_div]
    field_simp [hp0.ne', hq0.ne', h1mp.ne', h1mq.ne']
  rw [hexp_eq, le_div_iff₀ (by positivity)] at hexp_le
  exact hexp_le

private lemma likelihood_ratio_lower {p q t : ℝ} {m j : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (ht0 : 0 < t)
    (hq_eq : q = p * (1 - t)) (hjm : j ≤ m) :
    Real.exp (-(((m : ℝ) * p - (j : ℝ)) * t / (1 - p))) * (q ^ j * (1 - q) ^ (m - j)) ≤
      p ^ j * (1 - p) ^ (m - j) := by
  have h1mp : 0 < 1 - p := sub_pos.2 hp1
  have h1mq : 0 < 1 - q := sub_pos.2 hq1
  have hpq_pos : 0 < p / q := div_pos hp0 hq0
  have h1q1p_pos : 0 < (1 - q) / (1 - p) := div_pos h1mq h1mp
  have hlog1 : t ≤ Real.log (p / q) := by
    have := Real.one_sub_inv_le_log_of_pos hpq_pos
    have hsub : 1 - (p / q)⁻¹ = t := by
      rw [inv_div, hq_eq, mul_div_cancel_left₀ _ hp0.ne']
      ring
    rwa [hsub] at this
  have hlog2 : Real.log ((1 - q) / (1 - p)) ≤ p * t / (1 - p) := by
    have := Real.log_le_sub_one_of_pos h1q1p_pos
    have hsub : (1 - q) / (1 - p) - 1 = p * t / (1 - p) := by
      rw [hq_eq]
      field_simp [h1mp.ne']
      ring
    rwa [hsub] at this
  have hlog_tot :
      -(((m : ℝ) * p - (j : ℝ)) * t / (1 - p)) ≤
      (j : ℝ) * Real.log (p / q) - ((m - j : ℕ) : ℝ) * Real.log ((1 - q) / (1 - p)) := by
    have h1 : (j : ℝ) * t ≤ (j : ℝ) * Real.log (p / q) :=
      mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg j)
    have h2 : ((m - j : ℕ) : ℝ) * Real.log ((1 - q) / (1 - p)) ≤
        ((m - j : ℕ) : ℝ) * (p * t / (1 - p)) :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    have halg :
        (j : ℝ) * t - ((m - j : ℕ) : ℝ) * (p * t / (1 - p)) =
        -(((m : ℝ) * p - (j : ℝ)) * t / (1 - p)) := by
      rw [Nat.cast_sub hjm]
      field_simp [h1mp.ne']
      ring
    linarith
  have hexp_le := Real.exp_le_exp.2 hlog_tot
  have hexp_eq :
      Real.exp ((j : ℝ) * Real.log (p / q) - ((m - j : ℕ) : ℝ) * Real.log ((1 - q) / (1 - p))) =
      (p ^ j * (1 - p) ^ (m - j)) / (q ^ j * (1 - q) ^ (m - j)) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hpq_pos, Real.exp_log h1q1p_pos, div_pow, div_pow]
    field_simp [hp0.ne', hq0.ne', h1mp.ne', h1mq.ne']
  rw [hexp_eq, le_div_iff₀ (by positivity)] at hexp_le
  exact hexp_le

private lemma one_sub_pow_le_exp {n : ℕ} (hn : 0 < n) {c : ℝ} (hc1 : c ≤ 1)
    (hge : (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c) :
    (1 - c) ^ n ≤ Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have h1 : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
  have h2 : (1 - c) ^ n ≤ (Real.exp (-c)) ^ n := pow_le_pow_left₀ (sub_nonneg.2 hc1) h1 n
  rw [← Real.exp_nat_mul] at h2
  refine le_trans h2 (Real.exp_le_exp.2 ?_)
  have hmul : (n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ))) ≤ (n : ℝ) * c :=
    mul_le_mul_of_nonneg_left hge hn_pos.le
  have hrpow : (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) = (n : ℝ) ^ (7 / 8 : ℝ) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    norm_num
  linarith

private lemma upper_tail_bound {m n high : ℕ} {l r : ℝ}
    (hn_pos : 0 < n) (hn_ge : (257 : ℝ) ≤ (n : ℝ))
    (hlogn : (256 : ℝ) ≤ Real.log (n : ℝ)) (hlm : Real.log (n : ℝ) ≤ l)
    (hl_eq : l = (m : ℝ) / n) (hr_ge : (16 : ℝ) ≤ r) (hr_le : r ≤ l / 16)
    (hr_sq : r ^ 2 = l * Real.log (n : ℝ) / 256)
    (hhigh_lt : (high : ℝ) < l + 2 * r + 1) :
    (BinExtremes.one n (BinExtremes.below high) m 0) ^ n ≤
      Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have hl_pos : 0 < l := by linarith
  have hr_pos : 0 < r := by linarith
  set p : ℝ := 1 / (n : ℝ)
  set t : ℝ := 4 * r / l
  set q : ℝ := p * (1 + t)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by dsimp only [p]; rw [div_lt_one hn_real]; linarith
  have h1mp_ge : (3 / 4 : ℝ) ≤ 1 - p := by
    have : 1 / (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hn_real (by norm_num : (0 : ℝ) < 4)]; linarith
    dsimp only [p]; linarith
  have ht0 : 0 < t := by positivity
  have ht_le : t ≤ 1 / 4 := by dsimp only [t]; rw [div_le_iff₀ hl_pos]; linarith
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    have h1 : 1 / (n : ℝ) ≤ 1 / 257 := by
      rw [div_le_div_iff₀ hn_real (by norm_num : (0 : ℝ) < 257)]; linarith
    have h2 : 1 + t ≤ 5 / 4 := by linarith
    have h3 : p * (1 + t) ≤ (1 / 257 : ℝ) * (5 / 4) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    dsimp only [q]; linarith
  have hmp : (m : ℝ) * p = l := by rw [hl_eq]; dsimp only [p]; ring
  have hmq : (m : ℝ) * q = l + 4 * r := by
    dsimp only [q, t]; rw [← mul_assoc, hmp]; field_simp [hl_pos.ne']
  have hnrpow : Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_real, mul_comm]
  rw [one_eq_binomExpect hn_pos]
  set c : ℝ := 1 - binomExpect p (BinExtremes.below high) m 0
  have hc_eq : c = binomExpect p (fun j => if high ≤ j then 1 else 0) m 0 := by
    calc c = binomExpect p (fun _ => 1) m 0 - binomExpect p (BinExtremes.below high) m 0 := by
            rw [binomExpect_const]
      _ = binomExpect p (fun j => 1 - BinExtremes.below high j) m 0 := (binomExpect_sub _ _ _ _ _).symm
      _ = binomExpect p (fun j => if high ≤ j then 1 else 0) m 0 := by
            unfold binomExpect
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            simp only [zero_add, BinExtremes.below]
            split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    have := binomExpect_nonneg hp0.le hp1.le (below_nonneg high) m 0
    linarith
  have hq_prob : (1 / 4 : ℝ) ≤
      binomExpect q (fun j => if |(j : ℝ) - (m : ℝ) * q| ≤ (3 / 2 : ℝ) * r then 1 else 0) m 0 := by
    refine le_trans ?_ (binomExpect_chebyshev hq0.le hq1.le (by linarith : 0 < (3 / 2 : ℝ) * r) m)
    have hvar_le : (m : ℝ) * q * (1 - q) ≤ (5 / 4 : ℝ) * l := by
      have h1 : (m : ℝ) * q ≤ (5 / 4 : ℝ) * l := by rw [hmq]; linarith
      have h2 : 1 - q ≤ 1 := by linarith
      have h3 : 0 ≤ (m : ℝ) * q := by positivity
      calc (m : ℝ) * q * (1 - q) ≤ (m : ℝ) * q * 1 := mul_le_mul_of_nonneg_left h2 h3
        _ ≤ (5 / 4 : ℝ) * l := by linarith
    have hA_ge : (9 / 4 : ℝ) * l ≤ ((3 / 2 : ℝ) * r) ^ 2 := by
      have hsq : ((3 / 2 : ℝ) * r) ^ 2 = (9 / 4 : ℝ) * (l * (Real.log (n : ℝ) / 256)) := by
        rw [mul_pow, hr_sq]; ring
      rw [hsq]
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) / 256 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlog1 hl_pos.le
      linarith
    have hratio : (m : ℝ) * q * (1 - q) / ((3 / 2 : ℝ) * r) ^ 2 ≤ 5 / 9 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hc_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c := by
    rw [hc_eq, ← hnrpow]
    have hstep :
        Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) *
          binomExpect q (fun j => if |(j : ℝ) - (m : ℝ) * q| ≤ (3 / 2 : ℝ) * r then 1 else 0) m 0 ≤
        binomExpect p (fun j => if high ≤ j then 1 else 0) m 0 := by
      unfold binomExpect
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      simp only [zero_add]
      split_ifs with hI hhi
      · simp only [mul_one]
        have habs := abs_le.1 hI
        rw [hmq] at habs
        have hjm_l : (j : ℝ) - (m : ℝ) * p ≤ (11 / 2 : ℝ) * r := by rw [hmp]; linarith
        have hexp_mon :
            Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) ≤
            Real.exp (-(((j : ℝ) - (m : ℝ) * p) * t / (1 - p))) := by
          refine Real.exp_le_exp.2 ?_
          have h1 : ((j : ℝ) - (m : ℝ) * p) * t ≤ ((11 / 2 : ℝ) * r) * t :=
            mul_le_mul_of_nonneg_right hjm_l ht0.le
          have h2 : ((11 / 2 : ℝ) * r) * t = 22 * (r ^ 2 / l) := by dsimp only [t]; ring
          have h3 : r ^ 2 / l = Real.log (n : ℝ) / 256 := by
            rw [hr_sq]; field_simp [hl_pos.ne']
          rw [h2, h3] at h1
          have hnum_nonneg : 0 ≤ 22 * (Real.log (n : ℝ) / 256) := by positivity
          have h4 : ((j : ℝ) - (m : ℝ) * p) * t / (1 - p) ≤
              (22 * (Real.log (n : ℝ) / 256)) / (3 / 4 : ℝ) :=
            le_trans (div_le_div_of_nonneg_right h1 (by linarith))
              (div_le_div_of_nonneg_left hnum_nonneg (by norm_num) h1mp_ge)
          linarith
        have hlr := likelihood_ratio_upper hp0 hp1 hq0 hq1 ht0 rfl hjm
        have hch_nonneg : 0 ≤ (m.choose j : ℝ) := Nat.cast_nonneg _
        have hpow_nonneg : 0 ≤ q ^ j * (1 - q) ^ (m - j) := by positivity
        calc Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) * ((m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j))
            = (m.choose j : ℝ) * (Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) * (q ^ j * (1 - q) ^ (m - j))) := by ring
          _ ≤ (m.choose j : ℝ) * (Real.exp (-(((j : ℝ) - (m : ℝ) * p) * t / (1 - p))) * (q ^ j * (1 - q) ^ (m - j))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_mon hpow_nonneg) hch_nonneg
          _ ≤ (m.choose j : ℝ) * (p ^ j * (1 - p) ^ (m - j)) := mul_le_mul_of_nonneg_left hlr hch_nonneg
          _ = (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) := by ring
      · exfalso
        have habs := abs_le.1 hI
        rw [hmq] at habs
        have hge : (high : ℝ) ≤ (j : ℝ) := by linarith
        exact hhi (Nat.cast_le.1 hge)
      · simp only [mul_zero, mul_one]
        have : 0 ≤ 1 - p := sub_nonneg.2 hp1.le
        positivity
      · simp
    have hmul := mul_le_mul_of_nonneg_left hq_prob (Real.exp_pos (-(1 / 8 : ℝ) * Real.log (n : ℝ))).le
    linarith
  have heq_sub : binomExpect p (BinExtremes.below high) m 0 = 1 - c := by dsimp only [c]; ring
  rw [heq_sub]
  exact one_sub_pow_le_exp hn_pos hc1 hc_ge

private lemma lower_tail_bound {m n low : ℕ} {l r : ℝ}
    (hn_pos : 0 < n) (hn_ge : (257 : ℝ) ≤ (n : ℝ))
    (hlogn : (256 : ℝ) ≤ Real.log (n : ℝ)) (hlm : Real.log (n : ℝ) ≤ l)
    (hl_eq : l = (m : ℝ) / n) (hr_ge : (16 : ℝ) ≤ r) (hr_le : r ≤ l / 16)
    (hr_sq : r ^ 2 = l * Real.log (n : ℝ) / 256)
    (hlow_gt : l - 2 * r - 1 < (low : ℝ)) :
    (BinExtremes.one n (BinExtremes.above low) m 0) ^ n ≤
      Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have hl_pos : 0 < l := by linarith
  have hr_pos : 0 < r := by linarith
  set p : ℝ := 1 / (n : ℝ)
  set t : ℝ := 4 * r / l
  set q : ℝ := p * (1 - t)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by dsimp only [p]; rw [div_lt_one hn_real]; linarith
  have h1mp_ge : (3 / 4 : ℝ) ≤ 1 - p := by
    have : 1 / (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hn_real (by norm_num : (0 : ℝ) < 4)]; linarith
    dsimp only [p]; linarith
  have ht0 : 0 < t := by positivity
  have ht_le : t ≤ 1 / 4 := by dsimp only [t]; rw [div_le_iff₀ hl_pos]; linarith
  have hq0 : 0 < q := mul_pos hp0 (by linarith)
  have hq1 : q < 1 := by
    have : q ≤ p := mul_le_of_le_one_right hp0.le (by linarith)
    linarith
  have hmp : (m : ℝ) * p = l := by rw [hl_eq]; dsimp only [p]; ring
  have hmq : (m : ℝ) * q = l - 4 * r := by
    dsimp only [q, t]; rw [← mul_assoc, hmp]; field_simp [hl_pos.ne']
  have hnrpow : Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_real, mul_comm]
  rw [one_eq_binomExpect hn_pos]
  set c : ℝ := 1 - binomExpect p (BinExtremes.above low) m 0
  have hc_eq : c = binomExpect p (fun j => if j ≤ low then 1 else 0) m 0 := by
    calc c = binomExpect p (fun _ => 1) m 0 - binomExpect p (BinExtremes.above low) m 0 := by
            rw [binomExpect_const]
      _ = binomExpect p (fun j => 1 - BinExtremes.above low j) m 0 := (binomExpect_sub _ _ _ _ _).symm
      _ = binomExpect p (fun j => if j ≤ low then 1 else 0) m 0 := by
            unfold binomExpect
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            simp only [zero_add, BinExtremes.above]
            split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    have := binomExpect_nonneg hp0.le hp1.le (above_nonneg low) m 0
    linarith
  have hq_prob : (1 / 4 : ℝ) ≤
      binomExpect q (fun j => if |(j : ℝ) - (m : ℝ) * q| ≤ (3 / 2 : ℝ) * r then 1 else 0) m 0 := by
    refine le_trans ?_ (binomExpect_chebyshev hq0.le hq1.le (by linarith : 0 < (3 / 2 : ℝ) * r) m)
    have hvar_le : (m : ℝ) * q * (1 - q) ≤ l := by
      have h1 : (m : ℝ) * q ≤ l := by rw [hmq]; linarith
      have h2 : 1 - q ≤ 1 := by linarith
      have h3 : 0 ≤ (m : ℝ) * q := by positivity
      calc (m : ℝ) * q * (1 - q) ≤ (m : ℝ) * q * 1 := mul_le_mul_of_nonneg_left h2 h3
        _ ≤ l := by linarith
    have hA_ge : (9 / 4 : ℝ) * l ≤ ((3 / 2 : ℝ) * r) ^ 2 := by
      have hsq : ((3 / 2 : ℝ) * r) ^ 2 = (9 / 4 : ℝ) * (l * (Real.log (n : ℝ) / 256)) := by
        rw [mul_pow, hr_sq]; ring
      rw [hsq]
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) / 256 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlog1 hl_pos.le
      linarith
    have hratio : (m : ℝ) * q * (1 - q) / ((3 / 2 : ℝ) * r) ^ 2 ≤ 4 / 9 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hc_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c := by
    rw [hc_eq, ← hnrpow]
    have hstep :
        Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) *
          binomExpect q (fun j => if |(j : ℝ) - (m : ℝ) * q| ≤ (3 / 2 : ℝ) * r then 1 else 0) m 0 ≤
        binomExpect p (fun j => if j ≤ low then 1 else 0) m 0 := by
      unfold binomExpect
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      simp only [zero_add]
      split_ifs with hI hlo
      · simp only [mul_one]
        have habs := abs_le.1 hI
        rw [hmq] at habs
        have hl_j : (m : ℝ) * p - (j : ℝ) ≤ (11 / 2 : ℝ) * r := by rw [hmp]; linarith
        have hexp_mon :
            Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) ≤
            Real.exp (-(((m : ℝ) * p - (j : ℝ)) * t / (1 - p))) := by
          refine Real.exp_le_exp.2 ?_
          have h1 : ((m : ℝ) * p - (j : ℝ)) * t ≤ ((11 / 2 : ℝ) * r) * t :=
            mul_le_mul_of_nonneg_right hl_j ht0.le
          have h2 : ((11 / 2 : ℝ) * r) * t = 22 * (r ^ 2 / l) := by dsimp only [t]; ring
          have h3 : r ^ 2 / l = Real.log (n : ℝ) / 256 := by
            rw [hr_sq]; field_simp [hl_pos.ne']
          rw [h2, h3] at h1
          have hnum_nonneg : 0 ≤ 22 * (Real.log (n : ℝ) / 256) := by positivity
          have h4 : ((m : ℝ) * p - (j : ℝ)) * t / (1 - p) ≤
              (22 * (Real.log (n : ℝ) / 256)) / (3 / 4 : ℝ) :=
            le_trans (div_le_div_of_nonneg_right h1 (by linarith))
              (div_le_div_of_nonneg_left hnum_nonneg (by norm_num) h1mp_ge)
          linarith
        have hlr := likelihood_ratio_lower hp0 hp1 hq0 hq1 ht0 rfl hjm
        have hch_nonneg : 0 ≤ (m.choose j : ℝ) := Nat.cast_nonneg _
        have hpow_nonneg : 0 ≤ q ^ j * (1 - q) ^ (m - j) := by positivity
        calc Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) * ((m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j))
            = (m.choose j : ℝ) * (Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) * (q ^ j * (1 - q) ^ (m - j))) := by ring
          _ ≤ (m.choose j : ℝ) * (Real.exp (-(((m : ℝ) * p - (j : ℝ)) * t / (1 - p))) * (q ^ j * (1 - q) ^ (m - j))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_mon hpow_nonneg) hch_nonneg
          _ ≤ (m.choose j : ℝ) * (p ^ j * (1 - p) ^ (m - j)) := mul_le_mul_of_nonneg_left hlr hch_nonneg
          _ = (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) := by ring
      · exfalso
        have habs := abs_le.1 hI
        rw [hmq] at habs
        have hle : (j : ℝ) ≤ (low : ℝ) := by linarith
        exact hlo (Nat.cast_le.1 hle)
      · simp only [mul_zero, mul_one]
        have : 0 ≤ 1 - p := sub_nonneg.2 hp1.le
        positivity
      · simp
    have hmul := mul_le_mul_of_nonneg_left hq_prob (Real.exp_pos (-(1 / 8 : ℝ) * Real.log (n : ℝ))).le
    linarith
  have heq_sub : binomExpect p (BinExtremes.above low) m 0 = 1 - c := by dsimp only [c]; ring
  rw [heq_sub]
  exact one_sub_pow_le_exp hn_pos hc1 hc_ge

private lemma part5 :
    ∀ {m n k : ℕ}, 2 ≤ n → 2 * (k + 1) ≤ n → 256 ≤ Real.log (n : ℝ) →
      Real.log (n : ℝ) ≤ (m : ℝ) / n → ∀ {ε : ℝ}, 0 < ε →
      centralFailure m n k ε ≤ PivotalLimits.error n ((m : ℝ) / n) k (ε / 4) := by
  intro m n k hn2 hkn hlogn hlm ε hε
  classical
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  set l : ℝ := (m : ℝ) / n
  set r : ℝ := PivotalLimits.radius l n
  have hl_ge : (256 : ℝ) ≤ l := le_trans hlogn hlm
  have hl_pos : 0 < l := by linarith
  have hn_ge_257 : (257 : ℝ) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hn_real
    linarith
  have hr_ge_16 : (16 : ℝ) ≤ r := by
    dsimp only [r, PivotalLimits.radius]
    have hsq : (256 : ℝ) ^ 2 ≤ l * Real.log (n : ℝ) := by nlinarith
    have hsqrt : (256 : ℝ) ≤ Real.sqrt (l * Real.log (n : ℝ)) := by
      calc (256 : ℝ) = Real.sqrt ((256 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (l * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hsq
    linarith
  have hr_pos : 0 < r := by linarith
  have hr_le_l16 : r ≤ l / 16 := by
    dsimp only [r, PivotalLimits.radius]
    have hsq : l * Real.log (n : ℝ) ≤ l ^ 2 := by nlinarith
    have hsqrt : Real.sqrt (l * Real.log (n : ℝ)) ≤ l := by
      calc Real.sqrt (l * Real.log (n : ℝ)) ≤ Real.sqrt (l ^ 2) := Real.sqrt_le_sqrt hsq
        _ = l := Real.sqrt_sq hl_pos.le
    linarith
  have hr_sq : r ^ 2 = l * Real.log (n : ℝ) / 256 := by
    dsimp only [r, PivotalLimits.radius]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  set low : ℕ := Nat.floor (l - 2 * r)
  set high : ℕ := Nat.ceil (l + 2 * r)
  have hlow_le : (low : ℝ) ≤ l - 2 * r := Nat.floor_le (by linarith)
  have hlow_gt : l - 2 * r - 1 < (low : ℝ) := by
    have := Nat.lt_floor_add_one (l - 2 * r)
    linarith
  have hhigh_ge : l + 2 * r ≤ (high : ℝ) := Nat.le_ceil (l + 2 * r)
  have hhigh_lt : (high : ℝ) < l + 2 * r + 1 := Nat.ceil_lt_add_one (by linarith)
  have hcf_le_fp : centralFailure m n k ε ≤ failureProbability (m := m) (n := n) k low high r (ε / 4) := by
    unfold centralFailure failureProbability
    refine mean_mono fun ω => ?_
    by_cases hw : windowGood k low high r (ε / 4) ω
    · have hc : centralGood k ε ω := by
        intro a b hab hmin hmax t ht
        have habs := abs_le.1 ht
        have ht1 : (k : ℝ) * l + (low : ℝ) + r ≤ (t : ℝ) := by linarith
        have ht2 : (t : ℝ) ≤ (k : ℝ) * l + (high : ℝ) - r := by linarith
        have hwg := hw a b hab hmin hmax t ht1 ht2
        have hch := choose_le_four_mul_choose_sub_two hkn
        nlinarith
      rw [if_pos hc, if_pos hw]
    · rw [if_neg hw]
      split_ifs <;> norm_num
  have hfp := part4 (m := m) (n := n) (k := k) hn_pos (by omega) low high hr_pos (by linarith : 0 < ε / 4)
  have hup := upper_tail_bound hn_pos hn_ge_257 hlogn hlm rfl hr_ge_16 hr_le_l16 hr_sq hhigh_lt
  have hlo := lower_tail_bound hn_pos hn_ge_257 hlogn hlm rfl hr_ge_16 hr_le_l16 hr_sq hlow_gt
  unfold PivotalLimits.error
  linarith

/-! ### Part 6: Convergence in the Dense Regime -/

private lemma part6 :
    ∀ (m k : ℕ → ℕ), (∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (m n : ℝ) / n) →
      Tendsto (fun n => (k n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => centralFailure (m n) n (k n) ε) atTop (𝓝 0) := by
  intro m k hm hk ε hε
  classical
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge : ∀ᶠ n : ℕ in atTop, (256 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog_top.eventually (Filter.eventually_ge_atTop 256)
  have hk_small : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / Real.log (n : ℝ) < 1 / 4 :=
    hk.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hn_ge : ∀ᶠ n : ℕ in atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
  -- Upper bound function tending to 0
  let B : ℕ → ℝ := fun n =>
    2 * Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) + (1024 / ε) * ((k n : ℝ) / Real.log (n : ℝ))
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (7 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun n : ℕ => -((n : ℝ) ^ (7 / 8 : ℝ)) / 4) atTop atBot := by
      have hdiv : Tendsto (fun n : ℕ => (n : ℝ) ^ (7 / 8 : ℝ) / 4) atTop atTop :=
        Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4) hpow
      have hneg' := Filter.tendsto_neg_atTop_atBot.comp hdiv
      refine hneg'.congr fun n => by dsimp only [Function.comp_apply]; ring
    have hexp0 : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
    have hlin0 : Tendsto (fun n : ℕ => (1024 / ε) * ((k n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa using hk.const_mul (1024 / ε)
    simpa [B] using hexp0.add hlin0
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hB_tendsto
  · unfold centralFailure
    exact mean_nonneg fun ω => by split_ifs <;> norm_num
  · filter_upwards [hm, hlog_ge, hk_small, hn_ge] with n hmn hlogn hks hn4
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hl_pos : 0 < (m n : ℝ) / n := by linarith
    have hkn : 2 * (k n + 1) ≤ n := by
      have hk_lt : (k n : ℝ) < (1 / 4 : ℝ) * Real.log (n : ℝ) := by
        rwa [div_lt_iff₀ hlog_pos] at hks
      have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ))
        linarith
      have hreal : ((2 * (k n + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast
        have hn4' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      exact Nat.cast_le.1 hreal
    have h5 := part5 (by omega : 2 ≤ n) hkn hlogn hmn hε
    have herr : PivotalLimits.error n ((m n : ℝ) / n) (k n) (ε / 4) = B n := by
      have hm_ne : (m n : ℝ) ≠ 0 := by
        intro h0; rw [h0, zero_div] at hl_pos; exact lt_irrefl _ hl_pos
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      dsimp only [PivotalLimits.error, PivotalLimits.radius, B]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hm_ne, hn_ne, hlog_pos.ne', hε.ne']
      ring
    rwa [herr] at h5

end OMA.S_mo_132653_Proof

theorem OMA.solution : type_of% @OMA.S_mo_132653.main :=
  ⟨OMA.S_mo_132653_Proof.part1, OMA.S_mo_132653_Proof.part2, OMA.S_mo_132653_Proof.part3,
   OMA.S_mo_132653_Proof.part4, OMA.S_mo_132653_Proof.part5, OMA.S_mo_132653_Proof.part6⟩
