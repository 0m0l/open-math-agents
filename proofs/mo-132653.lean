import OMAStatements.S_mo_132653

/-!
# Proof of pivotal coalition identities, bounds, and dense-regime limits

We prove all six parts of `OMA.S_mo_132653.main`:
1. Exact telescope identity for pivotal counts summed over quotas.
2. Vanishing of pivotal counts outside the min/max load window.
3. Complement symmetry between `k`-subsets and `(n - 2 - k)`-subsets.
4. Union bound combining negative association of bin loads and subset Chebyshev/Markov bounds.
5. Exponentially small boundary-extreme tail bounds via tilted binomial measures and Chebyshev.
6. Dense-regime convergence to zero of the failure probability.
-/

open OMA.S_mo_132653
open Finset Filter
open scoped Topology BigOperators

section Combinatorics
open scoped Classical

private lemma pivotal_diff_iff {n : ℕ} {w : Fin n → ℕ} {S : Finset (Fin n)}
    {a b : Fin n} (ha : a ∉ S) (hb : b ∉ S) {t : ℕ} :
    PivotalSets.pivotal w S b t ∧ ¬ PivotalSets.pivotal w S a t ↔
      PivotalSets.load w S + w a < t ∧ t ≤ PivotalSets.load w S + w b := by
  simp only [PivotalSets.pivotal, PivotalSets.load, Finset.sum_insert ha, Finset.sum_insert hb]
  omega

private lemma mem_eligible_iff {n : ℕ} {a b : Fin n} {k : ℕ} {S : Finset (Fin n)} :
    S ∈ PivotalSets.eligible a b k ↔ S.card = k ∧ a ∉ S ∧ b ∉ S := by
  simp only [PivotalSets.eligible, Finset.mem_powersetCard, Finset.subset_iff,
    Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨hsub, hcard⟩
    exact ⟨hcard, fun ha => (hsub ha).2 rfl, fun hb => (hsub hb).1 rfl⟩
  · rintro ⟨hcard, ha, hb⟩
    refine ⟨fun x hx => ⟨?_, ?_⟩, hcard⟩
    · rintro rfl; exact hb hx
    · rintro rfl; exact ha hx

private lemma card_eligible {n : ℕ} {a b : Fin n} (hab : a ≠ b) (k : ℕ) :
    (PivotalSets.eligible a b k).card = (n - 2).choose k := by
  rw [PivotalSets.eligible, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  congr 1

private lemma load_add_le_load_univ {n : ℕ} (w : Fin n → ℕ) {S : Finset (Fin n)}
    {a b : Fin n} (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S) :
    PivotalSets.load w S + w a + w b ≤ PivotalSets.load w Finset.univ := by
  have hsub : insert a (insert b S) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset (f := w) hsub
  have habS : a ∉ insert b S := by
    simp [Finset.mem_insert, hab, ha]
  rw [Finset.sum_insert habS, Finset.sum_insert hb] at hsum
  change PivotalSets.load w S + w a + w b ≤ PivotalSets.load w Finset.univ at *
  change w a + (w b + ∑ i ∈ S, w i) ≤ ∑ i ∈ Finset.univ, w i at hsum
  unfold PivotalSets.load
  omega

private theorem part1 {n : ℕ} (w : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) (k : ℕ) :
    ∑ t ∈ Finset.Ioc 0 (PivotalSets.load w Finset.univ), PivotalSets.count w a b k t =
      (n - 2).choose k * (w b - w a) := by
  have hcount : ∀ t, PivotalSets.count w a b k t =
      ∑ S ∈ PivotalSets.eligible a b k,
        if PivotalSets.pivotal w S b t ∧ ¬ PivotalSets.pivotal w S a t then 1 else 0 := by
    intro t
    rw [PivotalSets.count, Finset.card_filter]
  simp_rw [hcount]
  rw [Finset.sum_comm]
  have hinner : ∀ S ∈ PivotalSets.eligible a b k,
      ∑ t ∈ Finset.Ioc 0 (PivotalSets.load w Finset.univ),
        (if PivotalSets.pivotal w S b t ∧ ¬ PivotalSets.pivotal w S a t then 1 else 0) =
      w b - w a := by
    intro S hS
    rcases mem_eligible_iff.mp hS with ⟨_, ha, hb⟩
    have hle := load_add_le_load_univ w hab ha hb
    have hiff : ∀ t ∈ Finset.Ioc 0 (PivotalSets.load w Finset.univ),
        (PivotalSets.pivotal w S b t ∧ ¬ PivotalSets.pivotal w S a t) ↔
          t ∈ Finset.Ioc (PivotalSets.load w S + w a) (PivotalSets.load w S + w b) := by
      intro t _
      rw [pivotal_diff_iff ha hb, Finset.mem_Ioc]
    rw [← Finset.card_filter]
    have hfilt : (Finset.Ioc 0 (PivotalSets.load w Finset.univ)).filter
        (fun t => PivotalSets.pivotal w S b t ∧ ¬ PivotalSets.pivotal w S a t) =
        Finset.Ioc (PivotalSets.load w S + w a) (PivotalSets.load w S + w b) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨_, h⟩
        exact (pivotal_diff_iff ha hb).mp h
      · intro ht
        exact ⟨⟨by omega, by omega⟩, (pivotal_diff_iff ha hb).mpr ht⟩
    rw [hfilt, Nat.card_Ioc]
    omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, card_eligible hab]

private theorem part2 {n : ℕ} (w : Fin n → ℕ) (a b : Fin n) (k t : ℕ)
    (ha : ∀ i, w a ≤ w i) (hb : ∀ i, w i ≤ w b)
    (ht : t ≤ (k + 1) * w a ∨ (k + 1) * w b < t) :
    PivotalSets.count w a b k t = 0 := by
  rw [PivotalSets.count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS
  rcases mem_eligible_iff.mp hS with ⟨hcard, haS, hbS⟩
  rw [pivotal_diff_iff haS hbS]
  have hlo : k * w a ≤ PivotalSets.load w S := by
    calc k * w a = ∑ _i ∈ S, w a := by simp [hcard]
    _ ≤ ∑ i ∈ S, w i := Finset.sum_le_sum fun i _ => ha i
  have hhi : PivotalSets.load w S ≤ k * w b := by
    calc ∑ i ∈ S, w i ≤ ∑ _i ∈ S, w b := Finset.sum_le_sum fun i _ => hb i
    _ = k * w b := by simp [hcard]
  have h1' : (k + 1) * w a = k * w a + w a := by ring
  have h2' : (k + 1) * w b = k * w b + w b := by ring
  rcases ht with h1 | h2 <;> omega

private theorem part3 {n : ℕ} (w : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) {k t : ℕ}
    (hk : k ≤ n - 2) (ht : t ≤ PivotalSets.load w Finset.univ + 1) :
    PivotalSets.count w a b k t =
      PivotalSets.count w a b (n - 2 - k) (PivotalSets.load w Finset.univ + 1 - t) := by
  let U : Finset (Fin n) := (Finset.univ.erase a).erase b
  have hUcard : U.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hload_comp : ∀ S ⊆ U,
      PivotalSets.load w (U \ S) + PivotalSets.load w S + w a + w b =
        PivotalSets.load w Finset.univ := by
    intro S hSU
    have hdisj : Disjoint (U \ S) S := Finset.sdiff_disjoint
    have hunion : (U \ S) ∪ S = U := Finset.sdiff_union_of_subset hSU
    have hUsum : PivotalSets.load w (U \ S) + PivotalSets.load w S = PivotalSets.load w U := by
      unfold PivotalSets.load
      rw [← Finset.sum_union hdisj, hunion]
    have haU : a ∉ U := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hbU : b ∉ U := fun h => (Finset.mem_erase.mp h).1 rfl
    have hUuniv : insert a (insert b U) = Finset.univ := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_univ, U, Finset.mem_erase]
      tauto
    have hsumU : PivotalSets.load w Finset.univ = w a + w b + PivotalSets.load w U := by
      unfold PivotalSets.load
      rw [← hUuniv, Finset.sum_insert (by simp [haU, hab]), Finset.sum_insert hbU]
      ring
    omega
  have haU : a ∉ U := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hbU : b ∉ U := fun h => (Finset.mem_erase.mp h).1 rfl
  unfold PivotalSets.count PivotalSets.eligible
  refine Finset.card_bij (fun S _ => U \ S) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    rcases hS with ⟨⟨hSU, hScard⟩, hpiv⟩
    have haS : a ∉ S := fun h => haU (hSU h)
    have hbS : b ∉ S := fun h => hbU (hSU h)
    have haUS : a ∉ U \ S := fun h => haU (Finset.sdiff_subset h)
    have hbUS : b ∉ U \ S := fun h => hbU (Finset.sdiff_subset h)
    rw [pivotal_diff_iff haS hbS] at hpiv
    have hcomp := hload_comp S hSU
    refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hSU, hUcard, hScard]
    · rw [pivotal_diff_iff haUS hbUS]
      omega
  · intro S1 hS1 S2 hS2 heq
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS1 hS2
    have h1 := congrArg (fun X => U \ X) heq
    rwa [Finset.sdiff_sdiff_eq_self hS1.1.1, Finset.sdiff_sdiff_eq_self hS2.1.1] at h1
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rcases hT with ⟨⟨hTU, hTcard⟩, hpiv⟩
    refine ⟨U \ T, ?_, Finset.sdiff_sdiff_eq_self hTU⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    have haT : a ∉ T := fun h => haU (hTU h)
    have hbT : b ∉ T := fun h => hbU (hTU h)
    have haUT : a ∉ U \ T := fun h => haU (Finset.sdiff_subset h)
    have hbUT : b ∉ U \ T := fun h => hbU (Finset.sdiff_subset h)
    rw [pivotal_diff_iff haT hbT] at hpiv
    have hcomp := hload_comp T hTU
    refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hTU, hUcard, hTcard]; omega
    · rw [pivotal_diff_iff haUT hbUT]
      omega

end Combinatorics

section BinomialMoments

noncomputable def binomPMF (m : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)

noncomputable def binomExp (m : ℕ) (p : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), binomPMF m p j * g j

private lemma binomPMF_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ binomPMF m p j := by
  unfold binomPMF
  positivity

private lemma binomExp_congr {m : ℕ} {p : ℝ} {g1 g2 : ℕ → ℝ}
    (h : ∀ j ≤ m, g1 j = g2 j) : binomExp m p g1 = binomExp m p g2 := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

private lemma binomExp_add {m : ℕ} {p : ℝ} (g1 g2 : ℕ → ℝ) :
    binomExp m p (fun j => g1 j + g2 j) = binomExp m p g1 + binomExp m p g2 := by
  unfold binomExp
  simp_rw [mul_add, Finset.sum_add_distrib]

private lemma binomExp_sub {m : ℕ} {p : ℝ} (g1 g2 : ℕ → ℝ) :
    binomExp m p (fun j => g1 j - g2 j) = binomExp m p g1 - binomExp m p g2 := by
  unfold binomExp
  simp_rw [mul_sub, Finset.sum_sub_distrib]

private lemma binomExp_smul {m : ℕ} {p : ℝ} (c : ℝ) (g : ℕ → ℝ) :
    binomExp m p (fun j => c * g j) = c * binomExp m p g := by
  unfold binomExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma binomExp_le {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g1 g2 : ℕ → ℝ}
    (h : ∀ j ≤ m, g1 j ≤ g2 j) : binomExp m p g1 ≤ binomExp m p g2 := by
  refine Finset.sum_le_sum fun j hj => ?_
  exact mul_le_mul_of_nonneg_left (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    (binomPMF_nonneg hp0 hp1 j)

private lemma binomExp_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g : ℕ → ℝ}
    (h : ∀ j ≤ m, 0 ≤ g j) : 0 ≤ binomExp m p g := by
  refine Finset.sum_nonneg fun j hj => ?_
  exact mul_nonneg (binomPMF_nonneg hp0 hp1 j) (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

private lemma binomExp_succ (m : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    binomExp (m + 1) p g =
      p * binomExp m p (fun j => g (j + 1)) + (1 - p) * binomExp m p g := by
  unfold binomExp
  have h1 : ∑ j ∈ Finset.range (m + 2), binomPMF (m + 1) p j * g j =
      ∑ j ∈ Finset.range (m + 1), binomPMF (m + 1) p (j + 1) * g (j + 1) +
        binomPMF (m + 1) p 0 * g 0 := by
    rw [Finset.sum_range_succ']
  have hsplit : ∑ j ∈ Finset.range (m + 1), binomPMF (m + 1) p (j + 1) * g (j + 1) =
      p * ∑ j ∈ Finset.range (m + 1), binomPMF m p j * g (j + 1) +
      (1 - p) * ∑ j ∈ Finset.range (m + 1),
        (m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - (j + 1)) * g (j + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < m + 1 := Finset.mem_range.mp hj
    rw [binomPMF, Nat.choose_succ_succ, Nat.cast_add, binomPMF]
    by_cases hjm : j = m
    · subst hjm
      simp [Nat.choose_self]
      ring
    · have hj_lt_m : j < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj_lt) hjm
      have hpow1 : m + 1 - (j + 1) = m - j := by omega
      have hpow1' : m + 1 - (1 + j) = m - j := by omega
      have hpow2 : m - j = (m - (1 + j)) + 1 := by omega
      have hpow2' : m - j = (m - (j + 1)) + 1 := by omega
      rw [hpow1]
      try rw [hpow1']
      try rw [hpow2, pow_succ]
      try rw [hpow2', pow_succ]
      rw [pow_succ]
      simp only [Nat.succ_eq_add_one, add_comm 1 j]
      ring
  have h0 : binomPMF (m + 1) p 0 * g 0 = (1 - p) * (binomPMF m p 0 * g 0) := by
    simp only [binomPMF, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero,
      pow_succ]
    ring
  have htail : (1 - p) * ∑ j ∈ Finset.range (m + 1), binomPMF m p j * g j =
      (1 - p) * (binomPMF m p 0 * g 0) +
      (1 - p) * ∑ j ∈ Finset.range (m + 1),
        (m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - (j + 1)) * g (j + 1) := by
    rw [← mul_add]
    congr 1
    rw [Finset.sum_range_succ' (fun j => binomPMF m p j * g j) m]
    have hsplit_rhs : ∑ j ∈ Finset.range (m + 1),
        (m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - (j + 1)) * g (j + 1) =
        ∑ j ∈ Finset.range m,
          (m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - (j + 1)) * g (j + 1) := by
      rw [Finset.sum_range_succ]
      simp
    rw [hsplit_rhs, add_comm (binomPMF m p 0 * g 0)]
    congr 1
  linarith [h1, hsplit, h0, htail]

private lemma one_eq_binomExp {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (m s : ℕ) :
    BinExtremes.one n f m s = binomExp m (1 / (n : ℝ)) (fun j => f (s + j)) := by
  induction m generalizing s with
  | zero =>
    simp [BinExtremes.one, binomExp, binomPMF]
  | succ m ih =>
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [BinExtremes.one, ih (s + 1), ih s, binomExp_succ]
    have hcongr : binomExp m (1 / (n : ℝ)) (fun j => f (s + 1 + j)) =
        binomExp m (1 / (n : ℝ)) (fun j => f (s + (j + 1))) := by
      refine binomExp_congr fun j _ => by ring_nf
    rw [hcongr]
    field_simp

private lemma binomExp_one (m : ℕ) (p : ℝ) : binomExp m p (fun _ => 1) = 1 := by
  induction m with
  | zero => simp [binomExp, binomPMF]
  | succ m ih =>
    rw [binomExp_succ, ih]
    ring

private lemma binomExp_const (m : ℕ) (p c : ℝ) : binomExp m p (fun _ => c) = c := by
  simpa [binomExp_one] using binomExp_smul (m := m) (p := p) c (fun _ => 1)

private lemma binomExp_id (m : ℕ) (p : ℝ) :
    binomExp m p (fun j => (j : ℝ)) = (m : ℝ) * p := by
  induction m with
  | zero => simp [binomExp, binomPMF]
  | succ m ih =>
    rw [binomExp_succ]
    have hcongr : binomExp m p (fun j => ((j + 1 : ℕ) : ℝ)) =
        binomExp m p (fun j => (j : ℝ) + 1) := by
      refine binomExp_congr fun j _ => by push_cast; ring
    rw [hcongr, binomExp_add, ih, binomExp_one]
    push_cast
    ring

private lemma binomExp_sq (m : ℕ) (p : ℝ) :
    binomExp m p (fun j => (j : ℝ) ^ 2) =
      (m : ℝ) * p * (1 - p) + ((m : ℝ) * p) ^ 2 := by
  induction m with
  | zero => simp [binomExp, binomPMF]
  | succ m ih =>
    rw [binomExp_succ]
    have hcongr : binomExp m p (fun j => ((j + 1 : ℕ) : ℝ) ^ 2) =
        binomExp m p (fun j => (j : ℝ) ^ 2 + 2 * (j : ℝ) + 1) := by
      refine binomExp_congr fun j _ => by push_cast; ring
    rw [hcongr, binomExp_add, binomExp_add, binomExp_smul, ih, binomExp_id, binomExp_one]
    push_cast
    ring

private lemma binomExp_var (m : ℕ) (p : ℝ) :
    binomExp m p (fun j => ((j : ℝ) - (m : ℝ) * p) ^ 2) = (m : ℝ) * p * (1 - p) := by
  have hcongr : binomExp m p (fun j => ((j : ℝ) - (m : ℝ) * p) ^ 2) =
      binomExp m p (fun j => (j : ℝ) ^ 2 + ((-2 * ((m : ℝ) * p)) * (j : ℝ) + ((m : ℝ) * p) ^ 2)) := by
    refine binomExp_congr fun j _ => by ring
  rw [hcongr, binomExp_add, binomExp_add, binomExp_smul, binomExp_sq, binomExp_id, binomExp_const]
  ring

private lemma binomExp_chebyshev {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {μ r : ℝ} (hr : 0 < r) :
    binomExp m p (fun j => if r ≤ |(j : ℝ) - μ| then 1 else 0) ≤
      ((m : ℝ) * p * (1 - p) + ((m : ℝ) * p - μ) ^ 2) / r ^ 2 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hpt : ∀ j ≤ m, (if r ≤ |(j : ℝ) - μ| then (1 : ℝ) else 0) ≤
      ((j : ℝ) - μ) ^ 2 / r ^ 2 := by
    intro j _
    split_ifs with h
    · rw [le_div_iff₀ hr2, one_mul]
      have hsq : r ^ 2 ≤ |(j : ℝ) - μ| ^ 2 := by nlinarith [abs_nonneg ((j : ℝ) - μ)]
      simpa [sq_abs] using hsq
    · positivity
  have h1 := binomExp_le hp0 hp1 hpt
  have hcongr : binomExp m p (fun j => ((j : ℝ) - μ) ^ 2 / r ^ 2) =
      (1 / r ^ 2) * binomExp m p (fun j =>
        ((j : ℝ) - (m : ℝ) * p) ^ 2 +
          (2 * ((m : ℝ) * p - μ) * ((j : ℝ) - (m : ℝ) * p) + ((m : ℝ) * p - μ) ^ 2)) := by
    rw [← binomExp_smul]
    refine binomExp_congr fun j _ => by ring
  rw [hcongr, binomExp_add, binomExp_add, binomExp_smul, binomExp_sub, binomExp_id,
    binomExp_const, binomExp_const, binomExp_var] at h1
  calc binomExp m p (fun j => if r ≤ |(j : ℝ) - μ| then 1 else 0)
      ≤ 1 / r ^ 2 * ((m : ℝ) * p * (1 - p) +
          (2 * ((m : ℝ) * p - μ) * ((m : ℝ) * p - (m : ℝ) * p) +
            ((m : ℝ) * p - μ) ^ 2)) := h1
    _ = ((m : ℝ) * p * (1 - p) + ((m : ℝ) * p - μ) ^ 2) / r ^ 2 := by ring

end BinomialMoments

section NegativeAssociationAndPart4
open scoped Classical

private lemma mean_add {m n : ℕ} (f g : BinLoadMoments.Alloc m n → ℝ) :
    BinLoadMoments.mean (fun ω => f ω + g ω) =
      BinLoadMoments.mean f + BinLoadMoments.mean g := by
  unfold BinLoadMoments.mean
  rw [Finset.sum_add_distrib, add_div]

private lemma mean_smul {m n : ℕ} (c : ℝ) (f : BinLoadMoments.Alloc m n → ℝ) :
    BinLoadMoments.mean (fun ω => c * f ω) = c * BinLoadMoments.mean f := by
  unfold BinLoadMoments.mean
  rw [← Finset.mul_sum, mul_div_assoc']

private lemma mean_le {m n : ℕ} {f g : BinLoadMoments.Alloc m n → ℝ}
    (h : ∀ ω, f ω ≤ g ω) :
    BinLoadMoments.mean f ≤ BinLoadMoments.mean g := by
  unfold BinLoadMoments.mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

private lemma mean_const {m n : ℕ} (hn : 0 < n) (c : ℝ) :
    BinLoadMoments.mean (m := m) (n := n) (fun _ => c) = c := by
  unfold BinLoadMoments.mean
  have hpow : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hn.ne')
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel_left₀ c hpow]

private lemma mean_nonneg {m n : ℕ} {f : BinLoadMoments.Alloc m n → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ BinLoadMoments.mean f := by
  unfold BinLoadMoments.mean
  exact div_nonneg (Finset.sum_nonneg fun ω _ => hf ω) (by positivity)

private lemma mean_succ {m n : ℕ} (hn : 0 < n) (F : BinLoadMoments.Alloc (m + 1) n → ℝ) :
    BinLoadMoments.mean F =
      (∑ a : Fin n, BinLoadMoments.mean (fun ω : BinLoadMoments.Alloc m n => F (Fin.snoc ω a))) /
        (n : ℝ) := by
  unfold BinLoadMoments.mean
  have hsum : ∑ ω : BinLoadMoments.Alloc (m + 1) n, F ω =
      ∑ a : Fin n, ∑ ω : BinLoadMoments.Alloc m n, F (Fin.snoc ω a) := by
    let e : BinLoadMoments.Alloc m n × Fin n ≃ BinLoadMoments.Alloc (m + 1) n :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun ω => (Fin.init ω, ω (Fin.last m))
        left_inv := fun p => Prod.ext (by ext i; simp [Fin.init]) (by simp)
        right_inv := fun ω => Fin.snoc_init_self ω }
    rw [← e.sum_comp, Fintype.sum_prod_type_right]
    rfl
  rw [hsum, ← Finset.sum_div, pow_succ, div_div, mul_comm ((n : ℝ) ^ m) (n : ℝ), ← div_div,
    Finset.sum_div]

private lemma load_zero {n : ℕ} (S : Finset (Fin n)) (ω : BinLoadMoments.Alloc 0 n) :
    BinLoadMoments.load ω S = 0 := by
  simp [BinLoadMoments.load]

private lemma load_snoc {m n : ℕ} (ω : BinLoadMoments.Alloc m n) (a : Fin n)
    (S : Finset (Fin n)) :
    BinLoadMoments.load (Fin.snoc ω a) S =
      BinLoadMoments.load ω S + if a ∈ S then 1 else 0 := by
  unfold BinLoadMoments.load
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private def unitVec {n : ℕ} (a i : Fin n) : ℕ := if a = i then 1 else 0

private lemma weights_zero {n : ℕ} (ω : BinLoadMoments.Alloc 0 n) (i : Fin n) :
    PivotalResult.weights ω i = 0 := by
  simp [PivotalResult.weights, load_zero]

private lemma weights_snoc {m n : ℕ} (ω : BinLoadMoments.Alloc m n) (a i : Fin n) :
    PivotalResult.weights (Fin.snoc ω a) i = PivotalResult.weights ω i + unitVec a i := by
  simp only [PivotalResult.weights, load_snoc, Finset.mem_singleton, unitVec]

private lemma mean_load_eq_binomExp {m n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) (g : ℕ → ℝ) :
    BinLoadMoments.mean (m := m) (n := n) (fun ω => g (BinLoadMoments.load ω S)) =
      binomExp m ((S.card : ℝ) / (n : ℝ)) g := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  induction m generalizing g with
  | zero =>
    simp only [load_zero, mean_const hn, binomExp, zero_add, Finset.range_one,
      Finset.sum_singleton, binomPMF, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
      one_mul]
  | succ m ih =>
    rw [mean_succ hn, binomExp_succ]
    have hterm : ∀ a : Fin n,
        BinLoadMoments.mean (m := m) (n := n) (fun ω => g (BinLoadMoments.load (Fin.snoc ω a) S)) =
          if a ∈ S then binomExp m ((S.card : ℝ) / (n : ℝ)) (fun j => g (j + 1))
          else binomExp m ((S.card : ℝ) / (n : ℝ)) g := by
      intro a
      simp_rw [load_snoc]
      split_ifs with ha
      · exact ih (fun j => g (j + 1))
      · exact ih g
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hcard1 : (Finset.univ.filter (fun a : Fin n => a ∈ S)).card = S.card := by
      congr 1; ext a; simp
    have hcard2 : (Finset.univ.filter (fun a : Fin n => a ∉ S)).card = n - S.card := by
      have hdisj : Disjoint (Finset.univ.filter (fun a : Fin n => a ∈ S))
          (Finset.univ.filter (fun a : Fin n => a ∉ S)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Finset.univ.filter (fun a : Fin n => a ∈ S) ∪
          Finset.univ.filter (fun a : Fin n => a ∉ S) = Finset.univ := by
        ext a; simp [em]
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hcard1, Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hScard_le : S.card ≤ n := by
      simpa using Finset.card_le_univ S
    rw [hcard1, hcard2, Nat.cast_sub hScard_le]
    field_simp

private def NA_DependsOn {n : ℕ} (A : Finset (Fin n)) (F : (Fin n → ℕ) → ℝ) : Prop :=
  ∀ u v : Fin n → ℕ, (∀ i ∈ A, u i = v i) → F u = F v

private def NA_CoordMono {n : ℕ} (F : (Fin n → ℕ) → ℝ) : Prop :=
  ∀ u v : Fin n → ℕ, (∀ i, u i ≤ v i) → F u ≤ F v

private lemma negAssoc_step {n : ℕ} (hn : 0 < n) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {F G : (Fin n → ℕ) → ℝ} (hFA : NA_DependsOn A F) (hGB : NA_DependsOn B G)
    (hFm : NA_CoordMono F) (hGm : NA_CoordMono G) :
    (∑ a : Fin n, F (unitVec a) * G (unitVec a)) / (n : ℝ) ≤
      ((∑ a : Fin n, F (unitVec a)) / (n : ℝ)) * ((∑ a : Fin n, G (unitVec a)) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hzero : ∀ a : Fin n, (F (unitVec a) - F 0) * (G (unitVec a) - G 0) = 0 := by
    intro a
    by_cases ha : a ∈ A
    · have haB : a ∉ B := Finset.disjoint_left.mp hAB ha
      have hGeq : G (unitVec a) = G 0 := by
        apply hGB
        intro i hi
        have hai : a ≠ i := fun h => haB (h ▸ hi)
        simp [unitVec, hai]
      simp [hGeq]
    · have hFeq : F (unitVec a) = F 0 := by
        apply hFA
        intro i hi
        have hai : a ≠ i := fun h => ha (h ▸ hi)
        simp [unitVec, hai]
      simp [hFeq]
  have hsum0 : ∑ a : Fin n, (F (unitVec a) - F 0) * (G (unitVec a) - G 0) = 0 :=
    Finset.sum_eq_zero fun a _ => hzero a
  set μF := (∑ a : Fin n, F (unitVec a)) / (n : ℝ)
  set μG := (∑ a : Fin n, G (unitVec a)) / (n : ℝ)
  have hsum_F : ∑ a : Fin n, F (unitVec a) = (n : ℝ) * μF := by
    simp only [μF]; field_simp
  have hsum_G : ∑ a : Fin n, G (unitVec a) = (n : ℝ) * μG := by
    simp only [μG]; field_simp
  have hid : ∑ a : Fin n, F (unitVec a) * G (unitVec a) =
      (n : ℝ) * (F 0 * μG + G 0 * μF - F 0 * G 0) := by
    have hexp : ∑ a : Fin n, (F (unitVec a) * G (unitVec a) - F 0 * G (unitVec a) -
        G 0 * F (unitVec a) + F 0 * G 0) = 0 := by
      refine hsum0.symm ▸ (Finset.sum_congr rfl fun a _ => by ring)
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hexp
    rw [hsum_F, hsum_G] at hexp
    change (∑ a : Fin n, F (unitVec a) * G (unitVec a)) - F 0 * (↑n * μG) - G 0 * (↑n * μF) + F 0 * (↑n * G 0) = 0 at hexp
    linarith
  have hf0_le : F 0 ≤ μF := by
    rw [le_div_iff₀ hn_pos]
    calc F 0 * (n : ℝ) = ∑ _a : Fin n, F 0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a : Fin n, F (unitVec a) := Finset.sum_le_sum fun a _ =>
          hFm 0 (unitVec a) (fun i => Nat.zero_le _)
  have hg0_le : G 0 ≤ μG := by
    rw [le_div_iff₀ hn_pos]
    calc G 0 * (n : ℝ) = ∑ _a : Fin n, G 0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a : Fin n, G (unitVec a) := Finset.sum_le_sum fun a _ =>
          hGm 0 (unitVec a) (fun i => Nat.zero_le _)
  have hprod_nn : 0 ≤ (μF - F 0) * (μG - G 0) := mul_nonneg (sub_nonneg.mpr hf0_le) (sub_nonneg.mpr hg0_le)
  rw [hid, mul_div_cancel_left₀ _ hn_pos.ne']
  nlinarith

private lemma negAssoc_mono {m n : ℕ} (hn : 0 < n) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {F G : (Fin n → ℕ) → ℝ} (hFA : NA_DependsOn A F) (hGB : NA_DependsOn B G)
    (hFm : NA_CoordMono F) (hGm : NA_CoordMono G) :
    BinLoadMoments.mean (m := m) (n := n) (fun ω => F (PivotalResult.weights ω) * G (PivotalResult.weights ω)) ≤
      BinLoadMoments.mean (m := m) (n := n) (fun ω => F (PivotalResult.weights ω)) *
        BinLoadMoments.mean (m := m) (n := n) (fun ω => G (PivotalResult.weights ω)) := by
  induction m generalizing F G with
  | zero =>
    have h0F : ∀ ω : BinLoadMoments.Alloc 0 n, F (PivotalResult.weights ω) = F 0 :=
      fun ω => hFA _ 0 fun i _ => weights_zero ω i
    have h0G : ∀ ω : BinLoadMoments.Alloc 0 n, G (PivotalResult.weights ω) = G 0 :=
      fun ω => hGB _ 0 fun i _ => weights_zero ω i
    simp_rw [h0F, h0G, mean_const hn]
    exact le_rfl
  | succ m ih =>
    rw [mean_succ hn, mean_succ hn, mean_succ hn]
    have hstep1 : (∑ a : Fin n, BinLoadMoments.mean (m := m) (n := n)
          (fun ω => F (PivotalResult.weights (Fin.snoc ω a)) * G (PivotalResult.weights (Fin.snoc ω a)))) / (n : ℝ) ≤
        (∑ a : Fin n,
          BinLoadMoments.mean (m := m) (n := n) (fun ω => F (fun i => PivotalResult.weights ω i + unitVec a i)) *
          BinLoadMoments.mean (m := m) (n := n) (fun ω => G (fun i => PivotalResult.weights ω i + unitVec a i))) / (n : ℝ) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (by positivity)
      let Fa : (Fin n → ℕ) → ℝ := fun w => F (fun i => w i + unitVec a i)
      let Ga : (Fin n → ℕ) → ℝ := fun w => G (fun i => w i + unitVec a i)
      have hFaA : NA_DependsOn A Fa := fun u v huv => hFA _ _ fun i hi => by simp [huv i hi]
      have hGaB : NA_DependsOn B Ga := fun u v huv => hGB _ _ fun i hi => by simp [huv i hi]
      have hFam : NA_CoordMono Fa := fun u v huv => hFm _ _ fun i => Nat.add_le_add_right (huv i) _
      have hGam : NA_CoordMono Ga := fun u v huv => hGm _ _ fun i => Nat.add_le_add_right (huv i) _
      have hprod : (fun ω : BinLoadMoments.Alloc m n =>
            F (PivotalResult.weights (Fin.snoc ω a)) * G (PivotalResult.weights (Fin.snoc ω a))) =
          (fun ω => Fa (PivotalResult.weights ω) * Ga (PivotalResult.weights ω)) := by
        ext ω
        have hw : PivotalResult.weights (Fin.snoc ω a) = fun i => PivotalResult.weights ω i + unitVec a i :=
          funext fun i => weights_snoc ω a i
        dsimp only [Fa, Ga]
        rw [hw]
      rw [hprod]
      exact ih hFaA hGaB hFam hGam
    let F' : (Fin n → ℕ) → ℝ := fun v =>
      BinLoadMoments.mean (m := m) (n := n) (fun ω => F (fun i => PivotalResult.weights ω i + v i))
    let G' : (Fin n → ℕ) → ℝ := fun v =>
      BinLoadMoments.mean (m := m) (n := n) (fun ω => G (fun i => PivotalResult.weights ω i + v i))
    have hF'A : NA_DependsOn A F' := fun u v huv => by
      dsimp [F']
      congr 1; ext ω; exact hFA _ _ fun i hi => by simp [huv i hi]
    have hG'B : NA_DependsOn B G' := fun u v huv => by
      dsimp [G']
      congr 1; ext ω; exact hGB _ _ fun i hi => by simp [huv i hi]
    have hF'm : NA_CoordMono F' := fun u v huv =>
      mean_le fun ω => hFm _ _ fun i => Nat.add_le_add_left (huv i) _
    have hG'm : NA_CoordMono G' := fun u v huv =>
      mean_le fun ω => hGm _ _ fun i => Nat.add_le_add_left (huv i) _
    have hstep2 := negAssoc_step hn hAB hF'A hG'B hF'm hG'm
    have hsnocF : ∀ a : Fin n,
        BinLoadMoments.mean (m := m) (n := n) (fun ω => F (PivotalResult.weights (Fin.snoc ω a))) =
          F' (unitVec a) := fun a => by
      dsimp [F']
      congr 1; ext ω; congr 1; ext i; exact weights_snoc ω a i
    have hsnocG : ∀ a : Fin n,
        BinLoadMoments.mean (m := m) (n := n) (fun ω => G (PivotalResult.weights (Fin.snoc ω a))) =
          G' (unitVec a) := fun a => by
      dsimp [G']
      congr 1; ext ω; congr 1; ext i; exact weights_snoc ω a i
    simp_rw [hsnocF, hsnocG]
    exact hstep1.trans hstep2

private lemma negAssoc_anti {m n : ℕ} (hn : 0 < n) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {F G : (Fin n → ℕ) → ℝ} (hFA : NA_DependsOn A F) (hGB : NA_DependsOn B G)
    (hFa : ∀ u v : Fin n → ℕ, (∀ i, u i ≤ v i) → F v ≤ F u)
    (hGa : ∀ u v : Fin n → ℕ, (∀ i, u i ≤ v i) → G v ≤ G u) :
    BinLoadMoments.mean (m := m) (n := n) (fun ω => F (PivotalResult.weights ω) * G (PivotalResult.weights ω)) ≤
      BinLoadMoments.mean (m := m) (n := n) (fun ω => F (PivotalResult.weights ω)) *
        BinLoadMoments.mean (m := m) (n := n) (fun ω => G (PivotalResult.weights ω)) := by
  have h1 := negAssoc_mono (m := m) hn hAB (F := fun w => -F w) (G := fun w => -G w)
    (fun u v huv => by simp [hFA u v huv])
    (fun u v huv => by simp [hGB u v huv])
    (fun u v huv => neg_le_neg (hFa u v huv))
    (fun u v huv => neg_le_neg (hGa u v huv))
  have hneg : ∀ (f : BinLoadMoments.Alloc m n → ℝ),
      BinLoadMoments.mean (fun ω => -f ω) = -BinLoadMoments.mean f := by
    intro f
    simpa using mean_smul (-1 : ℝ) f
  simpa [neg_mul_neg, hneg] using h1

private lemma mean_single_eq_one {m n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (a : Fin n) :
    BinLoadMoments.mean (m := m) (n := n) (fun ω => f (PivotalResult.weights ω a)) =
      BinExtremes.one n f m 0 := by
  have hw : ∀ ω : BinLoadMoments.Alloc m n,
      PivotalResult.weights ω a = BinLoadMoments.load ω {a} := fun _ => rfl
  simp_rw [hw]
  rw [mean_load_eq_binomExp hn {a} f, one_eq_binomExp hn f m 0]
  simp only [Finset.card_singleton, Nat.cast_one, zero_add]

private lemma mean_prod_le_of_mono {m n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) (f : ℕ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfm : Monotone f) :
    BinLoadMoments.mean (m := m) (n := n) (fun ω => ∏ i ∈ S, f (PivotalResult.weights ω i)) ≤
      (BinExtremes.one n f m 0) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp [mean_const hn]
  | @insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    have hdisj : Disjoint ({a} : Finset (Fin n)) s := Finset.disjoint_singleton_left.mpr has
    have hFA : NA_DependsOn {a} (fun w => f (w a)) := fun u v huv => by
      dsimp only
      rw [huv a (Finset.mem_singleton_self a)]
    have hGB : NA_DependsOn s (fun w => ∏ i ∈ s, f (w i)) := fun u v huv =>
      Finset.prod_congr rfl fun i hi => by rw [huv i hi]
    have hFm : NA_CoordMono (fun w => f (w a)) := fun u v huv => hfm (huv a)
    have hGm : NA_CoordMono (fun w => ∏ i ∈ s, f (w i)) := fun u v huv =>
      Finset.prod_le_prod (fun i _ => hf0 (u i)) fun i _ => hfm (huv i)
    have hna := negAssoc_mono (m := m) hn hdisj hFA hGB hFm hGm
    have hone_nn : 0 ≤ BinExtremes.one n f m 0 := by
      rw [← mean_single_eq_one hn f a]
      exact mean_nonneg fun ω => hf0 _
    calc BinLoadMoments.mean (fun ω => f (PivotalResult.weights ω a) * ∏ i ∈ s, f (PivotalResult.weights ω i))
        ≤ BinLoadMoments.mean (fun ω => f (PivotalResult.weights ω a)) *
            BinLoadMoments.mean (fun ω => ∏ i ∈ s, f (PivotalResult.weights ω i)) := hna
      _ ≤ BinExtremes.one n f m 0 * (BinExtremes.one n f m 0) ^ s.card := by
          rw [mean_single_eq_one hn f a]
          exact mul_le_mul_of_nonneg_left ih hone_nn
      _ = (BinExtremes.one n f m 0) ^ (insert a s).card := by
          rw [Finset.card_insert_of_notMem has, pow_succ']

private lemma mean_prod_le_of_anti {m n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) (f : ℕ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfa : Antitone f) :
    BinLoadMoments.mean (m := m) (n := n) (fun ω => ∏ i ∈ S, f (PivotalResult.weights ω i)) ≤
      (BinExtremes.one n f m 0) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp [mean_const hn]
  | @insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    have hdisj : Disjoint ({a} : Finset (Fin n)) s := Finset.disjoint_singleton_left.mpr has
    have hFA : NA_DependsOn {a} (fun w => f (w a)) := fun u v huv => by
      dsimp only
      rw [huv a (Finset.mem_singleton_self a)]
    have hGB : NA_DependsOn s (fun w => ∏ i ∈ s, f (w i)) := fun u v huv =>
      Finset.prod_congr rfl fun i hi => by rw [huv i hi]
    have hFa : ∀ u v : Fin n → ℕ, (∀ i, u i ≤ v i) → f (v a) ≤ f (u a) :=
      fun u v huv => hfa (huv a)
    have hGa : ∀ u v : Fin n → ℕ, (∀ i, u i ≤ v i) →
        ∏ i ∈ s, f (v i) ≤ ∏ i ∈ s, f (u i) := fun u v huv =>
      Finset.prod_le_prod (fun i _ => hf0 (v i)) fun i _ => hfa (huv i)
    have hna := negAssoc_anti (m := m) hn hdisj hFA hGB hFa hGa
    have hone_nn : 0 ≤ BinExtremes.one n f m 0 := by
      rw [← mean_single_eq_one hn f a]
      exact mean_nonneg fun ω => hf0 _
    calc BinLoadMoments.mean (fun ω => f (PivotalResult.weights ω a) * ∏ i ∈ s, f (PivotalResult.weights ω i))
        ≤ BinLoadMoments.mean (fun ω => f (PivotalResult.weights ω a)) *
            BinLoadMoments.mean (fun ω => ∏ i ∈ s, f (PivotalResult.weights ω i)) := hna
      _ ≤ BinExtremes.one n f m 0 * (BinExtremes.one n f m 0) ^ s.card := by
          rw [mean_single_eq_one hn f a]
          exact mul_le_mul_of_nonneg_left ih hone_nn
      _ = (BinExtremes.one n f m 0) ^ (insert a s).card := by
          rw [Finset.card_insert_of_notMem has, pow_succ']

private lemma mean_all_below_le {m n : ℕ} (hn : 0 < n) (high : ℕ) :
    BinLoadMoments.mean (m := m) (n := n)
        (fun ω => if ∀ i : Fin n, PivotalResult.weights ω i < high then 1 else 0) ≤
      (BinExtremes.one n (BinExtremes.below high) m 0) ^ n := by
  have heq : ∀ ω : BinLoadMoments.Alloc m n,
      (if ∀ i : Fin n, PivotalResult.weights ω i < high then (1 : ℝ) else 0) =
        ∏ i : Fin n, BinExtremes.below high (PivotalResult.weights ω i) := by
    intro ω
    by_cases h : ∀ i : Fin n, PivotalResult.weights ω i < high
    · rw [if_pos h]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      simp [BinExtremes.below, h i]
    · rw [if_neg h]
      push_neg at h
      rcases h with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [BinExtremes.below, not_lt.mpr hi]
  simp_rw [heq]
  have hanti : Antitone (BinExtremes.below high) := by
    intro x y hxy
    simp only [BinExtremes.below]
    split_ifs with h1 h2 h2 <;> try linarith
  have h0 : ∀ x, 0 ≤ BinExtremes.below high x := fun x => by
    unfold BinExtremes.below; split_ifs <;> norm_num
  simpa [Finset.card_univ, Fintype.card_fin] using
    mean_prod_le_of_anti (m := m) hn Finset.univ (BinExtremes.below high) h0 hanti

private lemma mean_all_above_le {m n : ℕ} (hn : 0 < n) (low : ℕ) :
    BinLoadMoments.mean (m := m) (n := n)
        (fun ω => if ∀ i : Fin n, low < PivotalResult.weights ω i then 1 else 0) ≤
      (BinExtremes.one n (BinExtremes.above low) m 0) ^ n := by
  have heq : ∀ ω : BinLoadMoments.Alloc m n,
      (if ∀ i : Fin n, low < PivotalResult.weights ω i then (1 : ℝ) else 0) =
        ∏ i : Fin n, BinExtremes.above low (PivotalResult.weights ω i) := by
    intro ω
    by_cases h : ∀ i : Fin n, low < PivotalResult.weights ω i
    · rw [if_pos h]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      simp [BinExtremes.above, h i]
    · rw [if_neg h]
      push_neg at h
      rcases h with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [BinExtremes.above, not_lt.mpr hi]
  simp_rw [heq]
  have hmono : Monotone (BinExtremes.above low) := by
    intro x y hxy
    simp only [BinExtremes.above]
    split_ifs with h1 h2 h2 <;> try linarith
  have h0 : ∀ x, 0 ≤ BinExtremes.above low x := fun x => by
    unfold BinExtremes.above; split_ifs <;> norm_num
  simpa [Finset.card_univ, Fintype.card_fin] using
    mean_prod_le_of_mono (m := m) hn Finset.univ (BinExtremes.above low) h0 hmono

private lemma pivotal_load_weights_eq {m n : ℕ} (ω : BinLoadMoments.Alloc m n)
    (S : Finset (Fin n)) :
    PivotalSets.load (PivotalResult.weights ω) S = BinLoadMoments.load ω S := by
  unfold PivotalSets.load PivotalResult.weights BinLoadMoments.load
  have hpt : ∀ i ∈ S, (Finset.univ.filter (fun b : Fin m => ω b ∈ ({i} : Finset (Fin n)))).card =
      ∑ b : Fin m, if ω b = i then 1 else 0 := by
    intro i _
    rw [Finset.card_filter]
    simp
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : ω b ∈ S
  · simp [hb]
  · simp [hb]

private noncomputable def badSubsets {m n : ℕ} (k : ℕ) (h : ℝ)
    (ω : BinLoadMoments.Alloc m n) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter
    (fun S => h ≤ |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))|)

private lemma mean_badSubsets_card_le {m n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {h : ℝ} (hh : 0 < h) :
    BinLoadMoments.mean (m := m) (n := n) (fun ω => ((badSubsets k h ω).card : ℝ)) ≤
      (n.choose k : ℝ) * ((k : ℝ) * ((m : ℝ) / (n : ℝ)) / h ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : ∀ ω : BinLoadMoments.Alloc m n, ((badSubsets k h ω).card : ℝ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        if h ≤ |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))| then 1 else 0 := by
    intro ω
    rw [badSubsets, Finset.card_filter]
    push_cast
    rfl
  simp_rw [hsum]
  have hmean_sum : ∀ (T : Finset (Finset (Fin n))) (F : Finset (Fin n) → BinLoadMoments.Alloc m n → ℝ),
      BinLoadMoments.mean (fun ω => ∑ S ∈ T, F S ω) =
        ∑ S ∈ T, BinLoadMoments.mean (F S) := by
    intro T F
    unfold BinLoadMoments.mean
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hmean_sum]
  calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        BinLoadMoments.mean (fun ω =>
          if h ≤ |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))| then 1 else 0)
      ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((k : ℝ) * ((m : ℝ) / (n : ℝ)) / h ^ 2) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hkn : S.card ≤ n := by rw [hScard]; exact hk
        have hp0 : 0 ≤ (S.card : ℝ) / (n : ℝ) := by positivity
        have hp1 : (S.card : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]
          exact_mod_cast hkn
        rw [mean_load_eq_binomExp hn S
          (fun j => if h ≤ |(j : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))| then 1 else 0)]
        have hcheb := binomExp_chebyshev (m := m) hp0 hp1 (μ := (k : ℝ) * ((m : ℝ) / (n : ℝ))) hh
        have hmean_eq : (m : ℝ) * ((S.card : ℝ) / (n : ℝ)) = (k : ℝ) * ((m : ℝ) / (n : ℝ)) := by
          rw [hScard]; ring
        rw [hmean_eq, sub_self, zero_pow two_ne_zero, add_zero] at hcheb
        have hone_sub : 1 - (S.card : ℝ) / (n : ℝ) ≤ 1 := by linarith
        refine hcheb.trans (div_le_div_of_nonneg_right ?_ (by positivity))
        calc (k : ℝ) * ((m : ℝ) / (n : ℝ)) * (1 - (S.card : ℝ) / (n : ℝ))
            ≤ (k : ℝ) * ((m : ℝ) / (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hone_sub (by positivity)
          _ = (k : ℝ) * ((m : ℝ) / (n : ℝ)) := mul_one _
    _ = (n.choose k : ℝ) * ((k : ℝ) * ((m : ℝ) / (n : ℝ)) / h ^ 2) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

private theorem part4 {m n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (low high : ℕ) {h η : ℝ}
    (hh : 0 < h) (hη : 0 < η) :
    PivotalResult.failureProbability (m := m) (n := n) k low high h η ≤
      (BinExtremes.one n (BinExtremes.below high) m 0) ^ n +
        (BinExtremes.one n (BinExtremes.above low) m 0) ^ n +
        ((k : ℝ) * ((m : ℝ) / (n : ℝ)) / h ^ 2) / η := by
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hden_pos : 0 < η * (n.choose k : ℝ) := mul_pos hη hch_pos
  have hbad_prob : BinLoadMoments.mean (m := m) (n := n)
      (fun ω => if η * (n.choose k : ℝ) < ((badSubsets k h ω).card : ℝ) then 1 else 0) ≤
      ((k : ℝ) * ((m : ℝ) / (n : ℝ)) / h ^ 2) / η := by
    have hpt : ∀ ω : BinLoadMoments.Alloc m n,
        (if η * (n.choose k : ℝ) < ((badSubsets k h ω).card : ℝ) then (1 : ℝ) else 0) ≤
          ((badSubsets k h ω).card : ℝ) / (η * (n.choose k : ℝ)) := by
      intro ω
      split_ifs with hb
      · rw [le_div_iff₀ hden_pos, one_mul]
        exact hb.le
      · positivity
    calc BinLoadMoments.mean (fun ω => if η * (n.choose k : ℝ) < ((badSubsets k h ω).card : ℝ) then 1 else 0)
        ≤ BinLoadMoments.mean (fun ω => ((badSubsets k h ω).card : ℝ) / (η * (n.choose k : ℝ))) :=
          mean_le hpt
      _ = (1 / (η * (n.choose k : ℝ))) * BinLoadMoments.mean (fun ω => ((badSubsets k h ω).card : ℝ)) := by
          simp_rw [div_eq_mul_inv, mul_comm _ (η * (n.choose k : ℝ))⁻¹]
          rw [mean_smul]
          ring
      _ ≤ (1 / (η * (n.choose k : ℝ))) * ((n.choose k : ℝ) * ((k : ℝ) * ((m : ℝ) / (n : ℝ)) / h ^ 2)) :=
          mul_le_mul_of_nonneg_left (mean_badSubsets_card_le hn hk hh) (by positivity)
      _ = ((k : ℝ) * ((m : ℝ) / (n : ℝ)) / h ^ 2) / η := by
          field_simp [hch_pos.ne', hη.ne']
  have hunion : ∀ ω : BinLoadMoments.Alloc m n,
      (if PivotalResult.windowGood k low high h η ω then (0 : ℝ) else 1) ≤
        (if ∀ i : Fin n, PivotalResult.weights ω i < high then 1 else 0) +
        (if ∀ i : Fin n, low < PivotalResult.weights ω i then 1 else 0) +
        (if η * (n.choose k : ℝ) < ((badSubsets k h ω).card : ℝ) then 1 else 0) := by
    intro ω
    by_cases hw : PivotalResult.windowGood k low high h η ω
    · rw [if_pos hw]
      positivity
    · rw [if_neg hw]
      have himpl : (∀ i : Fin n, PivotalResult.weights ω i < high) ∨
          (∀ i : Fin n, low < PivotalResult.weights ω i) ∨
          η * (n.choose k : ℝ) < ((badSubsets k h ω).card : ℝ) := by
        by_contra hneg
        push_neg at hneg
        rcases hneg with ⟨⟨imax, himax⟩, ⟨imin, himin⟩, hbad_le⟩
        apply hw
        intro a b hab hmin hmax t htlo hthi
        have ha_le : PivotalResult.weights ω a ≤ low := (hmin imin).trans himin
        have hb_ge : high ≤ PivotalResult.weights ω b := himax.trans (hmax imax)
        have hgood_sub : (PivotalSets.eligible a b k \ badSubsets k h ω) ⊆
            (PivotalSets.eligible a b k).filter (fun S =>
              PivotalSets.pivotal (PivotalResult.weights ω) S b t ∧
                ¬ PivotalSets.pivotal (PivotalResult.weights ω) S a t) := by
          intro S hS
          rw [Finset.mem_sdiff] at hS
          rcases hS with ⟨hSelig, hSnotbad⟩
          rw [Finset.mem_filter]
          refine ⟨hSelig, ?_⟩
          rcases mem_eligible_iff.mp hSelig with ⟨hScard, haS, hbS⟩
          rw [pivotal_diff_iff haS hbS, pivotal_load_weights_eq]
          have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
          have hnot : ¬ (h ≤ |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))|) :=
            fun hbad => hSnotbad (Finset.mem_filter.mpr ⟨hSmem, hbad⟩)
          have habs : |(BinLoadMoments.load ω S : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))| < h :=
            lt_of_not_ge hnot
          have hbounds := abs_lt.mp habs
          have hlt1 : ((BinLoadMoments.load ω S + PivotalResult.weights ω a : ℕ) : ℝ) < (t : ℝ) := by
            push_cast
            have : (PivotalResult.weights ω a : ℝ) ≤ (low : ℝ) := by exact_mod_cast ha_le
            linarith
          have hlt2 : (t : ℝ) < ((BinLoadMoments.load ω S + PivotalResult.weights ω b : ℕ) : ℝ) := by
            push_cast
            have : (high : ℝ) ≤ (PivotalResult.weights ω b : ℝ) := by exact_mod_cast hb_ge
            linarith
          exact ⟨Nat.cast_lt.mp hlt1, (Nat.cast_lt.mp hlt2).le⟩
        have hcard_sdiff := Finset.card_sdiff_add_card_inter (PivotalSets.eligible a b k) (badSubsets k h ω)
        have hinter_le : (PivotalSets.eligible a b k ∩ badSubsets k h ω).card ≤ (badSubsets k h ω).card :=
          Finset.card_le_card Finset.inter_subset_right
        have hsdiff_le := Finset.card_le_card hgood_sub
        rw [card_eligible hab] at hcard_sdiff
        have hcount_ge : (n - 2).choose k ≤
            PivotalSets.count (PivotalResult.weights ω) a b k t + (badSubsets k h ω).card := by
          unfold PivotalSets.count
          omega
        have hreal : ((n - 2).choose k : ℝ) ≤
            (PivotalSets.count (PivotalResult.weights ω) a b k t : ℝ) + ((badSubsets k h ω).card : ℝ) := by
          exact_mod_cast hcount_ge
        linarith
      rcases himpl with h1 | h2 | h3
      · rw [if_pos h1]
        have h2nn : (0 : ℝ) ≤ if ∀ i : Fin n, low < PivotalResult.weights ω i then 1 else 0 := by
          split_ifs <;> norm_num
        have h3nn : (0 : ℝ) ≤ if η * (n.choose k : ℝ) < ((badSubsets k h ω).card : ℝ) then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      · rw [if_pos h2]
        have h1nn : (0 : ℝ) ≤ if ∀ i : Fin n, PivotalResult.weights ω i < high then 1 else 0 := by
          split_ifs <;> norm_num
        have h3nn : (0 : ℝ) ≤ if η * (n.choose k : ℝ) < ((badSubsets k h ω).card : ℝ) then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      · rw [if_pos h3]
        have h1nn : (0 : ℝ) ≤ if ∀ i : Fin n, PivotalResult.weights ω i < high then 1 else 0 := by
          split_ifs <;> norm_num
        have h2nn : (0 : ℝ) ≤ if ∀ i : Fin n, low < PivotalResult.weights ω i then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
  calc PivotalResult.failureProbability (m := m) (n := n) k low high h η
      ≤ BinLoadMoments.mean (fun ω =>
          (if ∀ i : Fin n, PivotalResult.weights ω i < high then 1 else 0) +
          (if ∀ i : Fin n, low < PivotalResult.weights ω i then 1 else 0) +
          (if η * (n.choose k : ℝ) < ((badSubsets k h ω).card : ℝ) then 1 else 0)) :=
        mean_le hunion
    _ = BinLoadMoments.mean (fun ω => if ∀ i : Fin n, PivotalResult.weights ω i < high then 1 else 0) +
          BinLoadMoments.mean (fun ω => if ∀ i : Fin n, low < PivotalResult.weights ω i then 1 else 0) +
          BinLoadMoments.mean (fun ω => if η * (n.choose k : ℝ) < ((badSubsets k h ω).card : ℝ) then 1 else 0) := by
        rw [mean_add, mean_add]
    _ ≤ (BinExtremes.one n (BinExtremes.below high) m 0) ^ n +
          (BinExtremes.one n (BinExtremes.above low) m 0) ^ n +
          ((k : ℝ) * ((m : ℝ) / (n : ℝ)) / h ^ 2) / η :=
        add_le_add (add_le_add (mean_all_below_le hn high) (mean_all_above_le hn low)) hbad_prob

end NegativeAssociationAndPart4


section TiltedBinomialAndPart5
open scoped Classical

private lemma choose_succ_identity (m k : ℕ) (hk : k ≤ m) :
    (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
  let P := k.factorial * (m - k).factorial
  have hP : 0 < P := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - k))
  have h1 : (m + 1 - k) * (m + 1).choose k * P = (m + 1).factorial := by
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    calc (m + 1 - k) * (m + 1).choose k * (k.factorial * (m - k).factorial)
        = (m + 1).choose k * k.factorial * ((m - k + 1) * (m - k).factorial) := by
          rw [hsub]; ring
      _ = (m + 1).choose k * k.factorial * (m - k + 1).factorial := by
          rw [Nat.factorial_succ]
      _ = (m + 1).choose k * k.factorial * (m + 1 - k).factorial := by
          rw [hsub]
      _ = (m + 1).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (m + 1) * m.choose k * P = (m + 1).factorial := by
    calc (m + 1) * m.choose k * (k.factorial * (m - k).factorial)
        = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by ring
      _ = (m + 1) * m.factorial := by rw [Nat.choose_mul_factorial_mul_factorial hk]
      _ = (m + 1).factorial := (Nat.factorial_succ m).symm
  exact Nat.eq_of_mul_eq_mul_right hP (h1.trans h2.symm)

private lemma choose_le_four_mul_choose {n k : ℕ} (hn : 2 ≤ n) (hk : 2 * (k + 1) ≤ n) :
    (n.choose k : ℝ) ≤ 4 * ((n - 2).choose k : ℝ) := by
  have hk2 : k ≤ n - 2 := by omega
  have hid1 := choose_succ_identity (n - 1) k (by omega)
  have hid2 := choose_succ_identity (n - 2) k hk2
  have hn1 : n - 1 + 1 = n := by omega
  have hn2 : n - 2 + 1 = n - 1 := by omega
  rw [hn1] at hid1
  rw [hn2] at hid2
  have hcomb : (n - k) * (n - 1 - k) * n.choose k = n * (n - 1) * (n - 2).choose k := by
    calc (n - k) * (n - 1 - k) * n.choose k
        = (n - 1 - k) * ((n - k) * n.choose k) := by ring
      _ = (n - 1 - k) * (n * (n - 1).choose k) := by rw [hid1]
      _ = n * ((n - 1 - k) * (n - 1).choose k) := by ring
      _ = n * ((n - 1) * (n - 2).choose k) := by rw [hid2]
      _ = n * (n - 1) * (n - 2).choose k := by ring
  have hle_mul : n * (n - 1) ≤ 4 * ((n - k) * (n - 1 - k)) := by
    have h1 : n ≤ 2 * (n - 1 - k) := by omega
    have h2 : n - 1 ≤ 2 * (n - k) := by omega
    calc n * (n - 1) ≤ (2 * (n - 1 - k)) * (2 * (n - k)) := Nat.mul_le_mul h1 h2
      _ = 4 * ((n - k) * (n - 1 - k)) := by ring
  have hpos : 0 < (n - k) * (n - 1 - k) := Nat.mul_pos (by omega) (by omega)
  have hnat_mul : (n - k) * (n - 1 - k) * n.choose k ≤
      (n - k) * (n - 1 - k) * (4 * (n - 2).choose k) := by
    calc (n - k) * (n - 1 - k) * n.choose k
        = n * (n - 1) * (n - 2).choose k := hcomb
      _ ≤ 4 * ((n - k) * (n - 1 - k)) * (n - 2).choose k := Nat.mul_le_mul_right _ hle_mul
      _ = (n - k) * (n - 1 - k) * (4 * (n - 2).choose k) := by ring
  have hnat : n.choose k ≤ 4 * (n - 2).choose k := Nat.le_of_mul_le_mul_left hnat_mul hpos
  exact_mod_cast hnat

private lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

private lemma binomPMF_ratio_eq_exp {m : ℕ} {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1) {j : ℕ} (hjm : j ≤ m) :
    binomPMF m p j = binomPMF m p' j *
      Real.exp ((j : ℝ) * Real.log (p / p') + ((m : ℝ) - (j : ℝ)) * Real.log ((1 - p) / (1 - p'))) := by
  have hsub : (m : ℝ) - (j : ℝ) = ((m - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjm]
  have hp_pos : 0 < p / p' := div_pos hp0 hp'0
  have hq_pos : 0 < (1 - p) / (1 - p') := div_pos (sub_pos.mpr hp1) (sub_pos.mpr hp'1)
  rw [Real.exp_add, hsub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp_pos, Real.exp_log hq_pos]
  unfold binomPMF
  rw [div_pow, div_pow]
  have hp'pow : p' ^ j ≠ 0 := pow_ne_zero j hp'0.ne'
  have hq'pow : (1 - p') ^ (m - j) ≠ 0 := pow_ne_zero (m - j) (sub_pos.mpr hp'1).ne'
  field_simp

private lemma one_below_pow_le {m n : ℕ} (hn2 : 2 ≤ n) (hlogn : 256 ≤ Real.log (n : ℝ))
    (hml : Real.log (n : ℝ) ≤ (m : ℝ) / (n : ℝ)) :
    let h := PivotalLimits.radius ((m : ℝ) / (n : ℝ)) n
    let high := Nat.ceil ((m : ℝ) / (n : ℝ) + 2 * h)
    (BinExtremes.one n (BinExtremes.below high) m 0) ^ n ≤
      Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) := by
  intro h high
  set l : ℝ := (m : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge257 : (257 : ℝ) ≤ (n : ℝ) := by
    have hlog_le := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hl_ge : 256 ≤ l := hlogn.trans hml
  have hl_pos : 0 < l := by linarith
  have hh_sq : h ^ 2 = l * Real.log (n : ℝ) / 256 := by
    dsimp [h, PivotalLimits.radius]
    rw [div_pow, Real.sq_sqrt (mul_nonneg hl_pos.le (by linarith))]
    norm_num
  have hh_ge16 : 16 ≤ h := by
    have hsq_ge : (16 : ℝ) ^ 2 ≤ h ^ 2 := by
      rw [hh_sq]
      nlinarith
    have hh_nn : 0 ≤ h := by dsimp [h, PivotalLimits.radius]; positivity
    nlinarith
  have hh_le_l : h ≤ l / 16 := by
    have hlog_le_l : Real.log (n : ℝ) ≤ l := hml
    have hsq_le : h ^ 2 ≤ (l / 16) ^ 2 := by
      rw [hh_sq]
      nlinarith
    have hh_nn : 0 ≤ h := by dsimp [h, PivotalLimits.radius]; positivity
    nlinarith
  have hh_pos : 0 < h := by linarith
  have hh2_ge_l : l ≤ h ^ 2 := by
    rw [hh_sq]
    nlinarith
  let δ : ℝ := 4 * h / l
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by
    rw [div_le_iff₀ hl_pos]
    linarith
  let p : ℝ := 1 / (n : ℝ)
  let p' : ℝ := p * (1 + δ)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [div_lt_one hn_pos]; linarith
  have hp'0 : 0 < p' := by positivity
  have hp'1 : p' < 1 := by
    have : p' = (1 + δ) / (n : ℝ) := by simp [p', p, div_eq_mul_inv, mul_comm]
    rw [this, div_lt_one hn_pos]
    linarith
  let μ' : ℝ := l + 4 * h
  have hμ'_eq : (m : ℝ) * p' = μ' := by
    have : (m : ℝ) * p = l := by simp [l, p, div_eq_mul_inv]
    calc (m : ℝ) * p' = ((m : ℝ) * p) * (1 + δ) := by simp [p']; ring
      _ = l * (1 + 4 * h / l) := by rw [this]
      _ = l + 4 * h := by field_simp [hl_pos.ne']
  let c : ℝ := l + 6 * h
  have hc_le_m : c ≤ (m : ℝ) := by
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by linarith
    have hc_le : c ≤ 2 * l := by linarith
    have h2l_le : 2 * l ≤ (m : ℝ) := by
      have hm_eq : (m : ℝ) = l * (n : ℝ) := by simp [l]; field_simp [hn_pos.ne']
      rw [hm_eq]
      nlinarith
    linarith
  have hhigh_lt : (high : ℝ) < μ' - 1.5 * h := by
    have hceil_lt : (high : ℝ) < l + 2 * h + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hc_eq : c = μ' + 2 * h := by ring
  have hcheb_comp : 4 / 9 ≤
      binomExp m p' (fun j => if high ≤ j ∧ (j : ℝ) ≤ c then 1 else 0) := by
    have hpt : ∀ j ≤ m, (1 : ℝ) - (if (1.5 * h) ≤ |(j : ℝ) - μ'| then 1 else 0) ≤
        (if high ≤ j ∧ (j : ℝ) ≤ c then 1 else 0) := by
      intro j _
      by_cases hdev : 1.5 * h ≤ |(j : ℝ) - μ'|
      · simp [hdev]
        split_ifs <;> norm_num
      · by_cases hj : high ≤ j ∧ (j : ℝ) ≤ c
        · simp [hdev, hj]
        · exfalso
          have hlt := lt_of_not_ge hdev
          have habs := abs_lt.mp hlt
          apply hj
          constructor
          · by_contra hnot
            have hj_lt : (j : ℝ) < (high : ℝ) := by exact_mod_cast (lt_of_not_ge hnot)
            linarith only [hj_lt, hhigh_lt, habs.1]
          · linarith only [habs.2, hc_eq, hh_pos]
    have hcheb := binomExp_chebyshev (m := m) hp'0.le hp'1.le (μ := μ') (r := 1.5 * h) (by positivity)
    rw [hμ'_eq, sub_self, zero_pow two_ne_zero, add_zero] at hcheb
    have hvar_le : μ' * (1 - p') / (1.5 * h) ^ 2 ≤ 5 / 9 := by
      have h1 : 1 - p' ≤ 1 := by linarith
      have h2 : μ' * (1 - p') ≤ μ' := mul_le_of_le_one_right (by positivity) h1
      have hμ'_le : μ' ≤ (5 / 4) * l := by linarith
      have hnum : μ' * (1 - p') ≤ (5 / 4) * h ^ 2 := by nlinarith
      have hden : (1.5 * h) ^ 2 = (9 / 4) * h ^ 2 := by ring
      rw [hden, div_le_iff₀ (by positivity)]
      linarith
    have hlower : 4 / 9 ≤ binomExp m p' (fun j => 1 - if 1.5 * h ≤ |(j : ℝ) - μ'| then 1 else 0) := by
      rw [binomExp_sub, binomExp_one]
      linarith
    exact hlower.trans (binomExp_le hp'0.le hp'1.le hpt)
  have hlog_p : -δ ≤ Real.log (p / p') := by
    have hp_ratio : p / p' = (1 + δ)⁻¹ := by
      simp [p', div_eq_mul_inv, mul_comm]
      field_simp [hp0.ne']
    rw [hp_ratio, Real.log_inv]
    have hlog_le := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ)
    linarith
  have hlog_q : δ / ((n : ℝ) - 1) ≤ Real.log ((1 - p) / (1 - p')) := by
    have hq_pos : 0 < (1 - p) / (1 - p') := div_pos (sub_pos.mpr hp1) (sub_pos.mpr hp'1)
    have hinv_eq : 1 - ((1 - p) / (1 - p'))⁻¹ = δ / ((n : ℝ) - 1) := by
      rw [inv_div]
      simp only [p', p]
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    linarith only [one_sub_inv_le_log hq_pos, hinv_eq]
  have hlog_q_nn : 0 ≤ Real.log ((1 - p) / (1 - p')) := by
    have : 0 ≤ δ / ((n : ℝ) - 1) := div_nonneg hδ_pos.le hn1_pos.le
    linarith
  have hratio_lb : ∀ j ≤ m, (j : ℝ) ≤ c →
      (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        Real.exp ((j : ℝ) * Real.log (p / p') + ((m : ℝ) - (j : ℝ)) * Real.log ((1 - p) / (1 - p'))) := by
    intro j _ hjc
    have hlog_p_neg : Real.log (p / p') ≤ 0 := by
      apply Real.log_nonpos (by positivity)
      rw [div_le_one hp'0]
      simp [p']
      nlinarith
    have hexp_ge : c * Real.log (p / p') + ((m : ℝ) - c) * Real.log ((1 - p) / (1 - p')) ≤
        (j : ℝ) * Real.log (p / p') + ((m : ℝ) - (j : ℝ)) * Real.log ((1 - p) / (1 - p')) := by
      have h1 : 0 ≤ (c - (j : ℝ)) * (-Real.log (p / p')) :=
        mul_nonneg (sub_nonneg.mpr hjc) (neg_nonneg.mpr hlog_p_neg)
      have h2 : 0 ≤ (c - (j : ℝ)) * Real.log ((1 - p) / (1 - p')) :=
        mul_nonneg (sub_nonneg.mpr hjc) hlog_q_nn
      linarith
    have halg : -(1 / 8 : ℝ) * Real.log (n : ℝ) ≤
        c * (-δ) + ((m : ℝ) - c) * (δ / ((n : ℝ) - 1)) := by
      have hm_eq : (m : ℝ) = (n : ℝ) * l := by simp [l]; field_simp [hn_pos.ne']
      have hident : c * (-δ) + ((m : ℝ) - c) * (δ / ((n : ℝ) - 1)) =
          -24 * (1 + 1 / ((n : ℝ) - 1)) * (h ^ 2 / l) := by
        rw [hm_eq]
        dsimp [c, δ]
        field_simp [hl_pos.ne', hn1_pos.ne']
        ring
      have h1_le : 1 + 1 / ((n : ℝ) - 1) ≤ 4 / 3 := by
        have : 1 / ((n : ℝ) - 1) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hn1_pos (by norm_num)]
          linarith
        linarith
      have hhl : h ^ 2 / l = Real.log (n : ℝ) / 256 := by
        rw [hh_sq]
        field_simp [hl_pos.ne']
      rw [hident, hhl]
      nlinarith
    have hexp_ge2 : -(1 / 8 : ℝ) * Real.log (n : ℝ) ≤
        c * Real.log (p / p') + ((m : ℝ) - c) * Real.log ((1 - p) / (1 - p')) := by
      have h1 : c * (-δ) ≤ c * Real.log (p / p') := mul_le_mul_of_nonneg_left hlog_p (by positivity)
      have h2 : ((m : ℝ) - c) * (δ / ((n : ℝ) - 1)) ≤ ((m : ℝ) - c) * Real.log ((1 - p) / (1 - p')) :=
        mul_le_mul_of_nonneg_left hlog_q (sub_nonneg.mpr hc_le_m)
      linarith
    rw [Real.rpow_def_of_pos hn_pos]
    exact Real.exp_le_exp.mpr (by linarith only [halg, hexp_ge2, hexp_ge])
  have htail_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤
      binomExp m p (fun j => if high ≤ j then 1 else 0) := by
    have hpt1 : ∀ j ≤ m,
        (n : ℝ) ^ (-(1 / 8 : ℝ)) * binomPMF m p' j * (if high ≤ j ∧ (j : ℝ) ≤ c then 1 else 0) ≤
          binomPMF m p j * (if high ≤ j then 1 else 0) := by
      intro j hj
      by_cases hhc : high ≤ j ∧ (j : ℝ) ≤ c
      · simp only [hhc.1, hhc.2, and_self, ↓reduceIte, mul_one]
        rw [binomPMF_ratio_eq_exp hp0 hp1 hp'0 hp'1 hj]
        calc (n : ℝ) ^ (-(1 / 8 : ℝ)) * binomPMF m p' j
            = binomPMF m p' j * (n : ℝ) ^ (-(1 / 8 : ℝ)) := mul_comm _ _
          _ ≤ binomPMF m p' j *
                Real.exp ((j : ℝ) * Real.log (p / p') + ((m : ℝ) - (j : ℝ)) * Real.log ((1 - p) / (1 - p'))) :=
              mul_le_mul_of_nonneg_left (hratio_lb j hj hhc.2) (binomPMF_nonneg (m := m) hp'0.le hp'1.le j)
      · simp only [hhc, ↓reduceIte, mul_zero]
        by_cases hhigh : high ≤ j
        · simp only [hhigh, ↓reduceIte, mul_one]
          exact binomPMF_nonneg (m := m) hp0.le hp1.le j
        · simp [hhigh]
    have hsum1 : (n : ℝ) ^ (-(1 / 8 : ℝ)) *
        binomExp m p' (fun j => if high ≤ j ∧ (j : ℝ) ≤ c then 1 else 0) ≤
        binomExp m p (fun j => if high ≤ j then 1 else 0) := by
      unfold binomExp
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simpa only [mul_assoc] using hpt1 j hj_le
    have hrpow_pos : 0 ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
    have h14 : (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        (n : ℝ) ^ (-(1 / 8 : ℝ)) * binomExp m p' (fun j => if high ≤ j ∧ (j : ℝ) ≤ c then 1 else 0) := by
      rw [mul_comm (1 / 4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hcheb_comp]) hrpow_pos
    exact h14.trans hsum1
  have hone_eq : BinExtremes.one n (BinExtremes.below high) m 0 =
      1 - binomExp m p (fun j => if high ≤ j then 1 else 0) := by
    rw [one_eq_binomExp (Nat.lt_of_lt_of_le (by norm_num) hn2)]
    have hcongr : binomExp m p (fun j => BinExtremes.below high (0 + j)) =
        binomExp m p (fun j => 1 - if high ≤ j then 1 else 0) := by
      refine binomExp_congr fun j _ => ?_
      simp only [zero_add, BinExtremes.below]
      split_ifs with hlt hle <;> try omega
      · norm_num
      · norm_num
    change binomExp m p (fun j => BinExtremes.below high (0 + j)) = _
    rw [hcongr, binomExp_sub, binomExp_one]
  have hone_nn : 0 ≤ BinExtremes.one n (BinExtremes.below high) m 0 := by
    rw [one_eq_binomExp (Nat.lt_of_lt_of_le (by norm_num) hn2)]
    refine binomExp_nonneg hp0.le hp1.le fun j _ => ?_
    unfold BinExtremes.below; split_ifs <;> norm_num
  have hone_le_exp : BinExtremes.one n (BinExtremes.below high) m 0 ≤
      Real.exp (-((1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)))) := by
    have hadd := Real.add_one_le_exp (-((1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ))))
    linarith
  calc (BinExtremes.one n (BinExtremes.below high) m 0) ^ n
      ≤ (Real.exp (-((1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ))))) ^ n :=
        pow_le_pow_left₀ hone_nn hone_le_exp n
    _ = Real.exp ((n : ℝ) * (-((1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ))))) :=
        (Real.exp_nat_mul _ n).symm
    _ = Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) := by
        congr 1
        have hpow_mul : (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) = (n : ℝ) ^ (7 / 8 : ℝ) := by
          calc (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ))
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ ((1 : ℝ) + -(1 / 8 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (7 / 8 : ℝ) := by norm_num
        linarith

private lemma one_above_pow_le {m n : ℕ} (hn2 : 2 ≤ n) (hlogn : 256 ≤ Real.log (n : ℝ))
    (hml : Real.log (n : ℝ) ≤ (m : ℝ) / (n : ℝ)) :
    let h := PivotalLimits.radius ((m : ℝ) / (n : ℝ)) n
    let low := Nat.floor ((m : ℝ) / (n : ℝ) - 2 * h)
    (BinExtremes.one n (BinExtremes.above low) m 0) ^ n ≤
      Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) := by
  intro h low
  set l : ℝ := (m : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge257 : (257 : ℝ) ≤ (n : ℝ) := by
    have hlog_le := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hl_ge : 256 ≤ l := hlogn.trans hml
  have hl_pos : 0 < l := by linarith
  have hh_sq : h ^ 2 = l * Real.log (n : ℝ) / 256 := by
    dsimp [h, PivotalLimits.radius]
    rw [div_pow, Real.sq_sqrt (mul_nonneg hl_pos.le (by linarith))]
    norm_num
  have hh_ge16 : 16 ≤ h := by
    have hsq_ge : (16 : ℝ) ^ 2 ≤ h ^ 2 := by rw [hh_sq]; nlinarith
    have hh_nn : 0 ≤ h := by dsimp [h, PivotalLimits.radius]; positivity
    nlinarith
  have hh_le_l : h ≤ l / 16 := by
    have hlog_le_l : Real.log (n : ℝ) ≤ l := hml
    have hsq_le : h ^ 2 ≤ (l / 16) ^ 2 := by rw [hh_sq]; nlinarith
    have hh_nn : 0 ≤ h := by dsimp [h, PivotalLimits.radius]; positivity
    nlinarith
  have hh_pos : 0 < h := by linarith
  have hh2_ge_l : l ≤ h ^ 2 := by rw [hh_sq]; nlinarith
  let δ : ℝ := 4 * h / l
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by rw [div_le_iff₀ hl_pos]; linarith
  let p : ℝ := 1 / (n : ℝ)
  let p' : ℝ := p * (1 - δ)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [div_lt_one hn_pos]; linarith
  have hp'0 : 0 < p' := mul_pos hp0 (by linarith)
  have hp'1 : p' < 1 := by
    have : p' ≤ p := mul_le_of_le_one_right hp0.le (by linarith)
    linarith
  let μ' : ℝ := l - 4 * h
  have hμ'_eq : (m : ℝ) * p' = μ' := by
    have : (m : ℝ) * p = l := by simp [l, p, div_eq_mul_inv]
    calc (m : ℝ) * p' = ((m : ℝ) * p) * (1 - δ) := by simp [p']; ring
      _ = l * (1 - 4 * h / l) := by rw [this]
      _ = l - 4 * h := by field_simp [hl_pos.ne']
  let c : ℝ := l - 6 * h
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_le_m : c ≤ (m : ℝ) := by
    have hm_eq : (m : ℝ) = l * (n : ℝ) := by simp [l]; field_simp [hn_pos.ne']
    rw [hm_eq]
    dsimp [c]
    nlinarith
  have hlow_gt : μ' + 1.5 * h < (low : ℝ) := by
    have hfloor_gt : l - 2 * h - 1 < (low : ℝ) :=
      Nat.sub_one_lt_floor (l - 2 * h)
    linarith
  have hcheb_comp : 5 / 9 ≤
      binomExp m p' (fun j => if c ≤ (j : ℝ) ∧ j ≤ low then 1 else 0) := by
    have hpt : ∀ j ≤ m, (1 : ℝ) - (if (1.5 * h) ≤ |(j : ℝ) - μ'| then 1 else 0) ≤
        (if c ≤ (j : ℝ) ∧ j ≤ low then 1 else 0) := by
      intro j _
      by_cases hdev : 1.5 * h ≤ |(j : ℝ) - μ'|
      · simp [hdev]
        split_ifs <;> norm_num
      · by_cases hj : c ≤ (j : ℝ) ∧ j ≤ low
        · simp [hdev, hj]
        · exfalso
          have hlt := lt_of_not_ge hdev
          have habs := abs_lt.mp hlt
          apply hj
          constructor
          · have hc_eq : c = μ' - 2 * h := by dsimp [c, μ']; ring
            linarith only [habs.1, hc_eq, hh_pos]
          · by_contra hnot
            have hj_gt : (low : ℝ) < (j : ℝ) := by exact_mod_cast (lt_of_not_ge hnot)
            linarith only [hj_gt, hlow_gt, habs.2]
    have hcheb := binomExp_chebyshev (m := m) hp'0.le hp'1.le (μ := μ') (r := 1.5 * h) (by positivity)
    rw [hμ'_eq, sub_self, zero_pow two_ne_zero, add_zero] at hcheb
    have hvar_le : μ' * (1 - p') / (1.5 * h) ^ 2 ≤ 4 / 9 := by
      have h1 : 1 - p' ≤ 1 := by linarith
      have h2 : μ' * (1 - p') ≤ μ' := mul_le_of_le_one_right (by linarith) h1
      have hμ'_le : μ' ≤ l := by dsimp [μ']; linarith
      have hnum : μ' * (1 - p') ≤ h ^ 2 := by linarith
      have hden : (1.5 * h) ^ 2 = (9 / 4) * h ^ 2 := by ring
      rw [hden, div_le_iff₀ (by positivity)]
      linarith
    have hlower : 5 / 9 ≤ binomExp m p' (fun j => 1 - if 1.5 * h ≤ |(j : ℝ) - μ'| then 1 else 0) := by
      rw [binomExp_sub, binomExp_one]
      linarith
    exact hlower.trans (binomExp_le hp'0.le hp'1.le hpt)
  have hlog_p : δ ≤ Real.log (p / p') := by
    have hp_ratio : p / p' = (1 - δ)⁻¹ := by
      simp [p']; field_simp [hp0.ne']
    rw [hp_ratio]
    have h1 := one_sub_inv_le_log (inv_pos.mpr (by linarith : 0 < 1 - δ))
    rw [inv_inv] at h1
    linarith only [h1]
  have hlog_p_nn : 0 ≤ Real.log (p / p') := by linarith only [hlog_p, hδ_pos]
  have hlog_q : -(δ / ((n : ℝ) - 1)) ≤ Real.log ((1 - p) / (1 - p')) := by
    have hq_pos : 0 < (1 - p') / (1 - p) := div_pos (sub_pos.mpr hp'1) (sub_pos.mpr hp1)
    have hinv_eq : (1 - p') / (1 - p) - 1 = δ / ((n : ℝ) - 1) := by
      simp only [p', p]
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    have hlog_le := Real.log_le_sub_one_of_pos hq_pos
    rw [hinv_eq, ← inv_div, Real.log_inv] at hlog_le
    linarith only [hlog_le]
  have hlog_q_neg : Real.log ((1 - p) / (1 - p')) ≤ 0 := by
    apply Real.log_nonpos (by positivity)
    rw [div_le_one (sub_pos.mpr hp'1)]
    have : p' ≤ p := mul_le_of_le_one_right hp0.le (by linarith)
    linarith
  have hratio_lb : ∀ j ≤ m, c ≤ (j : ℝ) →
      (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        Real.exp ((j : ℝ) * Real.log (p / p') + ((m : ℝ) - (j : ℝ)) * Real.log ((1 - p) / (1 - p'))) := by
    intro j _ hcj
    have hexp_ge : c * Real.log (p / p') + ((m : ℝ) - c) * Real.log ((1 - p) / (1 - p')) ≤
        (j : ℝ) * Real.log (p / p') + ((m : ℝ) - (j : ℝ)) * Real.log ((1 - p) / (1 - p')) := by
      have h1 : 0 ≤ ((j : ℝ) - c) * Real.log (p / p') :=
        mul_nonneg (sub_nonneg.mpr hcj) hlog_p_nn
      have h2 : 0 ≤ ((j : ℝ) - c) * (-Real.log ((1 - p) / (1 - p'))) :=
        mul_nonneg (sub_nonneg.mpr hcj) (neg_nonneg.mpr hlog_q_neg)
      linarith
    have halg : -(1 / 8 : ℝ) * Real.log (n : ℝ) ≤
        c * δ + ((m : ℝ) - c) * (-(δ / ((n : ℝ) - 1))) := by
      have hm_eq : (m : ℝ) = (n : ℝ) * l := by simp [l]; field_simp [hn_pos.ne']
      have hident : c * δ + ((m : ℝ) - c) * (-(δ / ((n : ℝ) - 1))) =
          -24 * (1 + 1 / ((n : ℝ) - 1)) * (h ^ 2 / l) := by
        rw [hm_eq]
        dsimp [c, δ]
        field_simp [hl_pos.ne', hn1_pos.ne']
        ring
      have h1_le : 1 + 1 / ((n : ℝ) - 1) ≤ 4 / 3 := by
        have : 1 / ((n : ℝ) - 1) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hn1_pos (by norm_num)]
          linarith
        linarith
      have hhl : h ^ 2 / l = Real.log (n : ℝ) / 256 := by
        rw [hh_sq]
        field_simp [hl_pos.ne']
      rw [hident, hhl]
      nlinarith
    have hexp_ge2 : c * δ + ((m : ℝ) - c) * (-(δ / ((n : ℝ) - 1))) ≤
        c * Real.log (p / p') + ((m : ℝ) - c) * Real.log ((1 - p) / (1 - p')) := by
      have h1 : c * δ ≤ c * Real.log (p / p') := mul_le_mul_of_nonneg_left hlog_p hc_pos.le
      have h2 : ((m : ℝ) - c) * (-(δ / ((n : ℝ) - 1))) ≤
          ((m : ℝ) - c) * Real.log ((1 - p) / (1 - p')) :=
        mul_le_mul_of_nonneg_left hlog_q (sub_nonneg.mpr hc_le_m)
      linarith
    rw [Real.rpow_def_of_pos hn_pos]
    exact Real.exp_le_exp.mpr (by linarith only [halg, hexp_ge2, hexp_ge])
  have htail_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤
      binomExp m p (fun j => if j ≤ low then 1 else 0) := by
    have hpt1 : ∀ j ≤ m,
        (n : ℝ) ^ (-(1 / 8 : ℝ)) * binomPMF m p' j * (if c ≤ (j : ℝ) ∧ j ≤ low then 1 else 0) ≤
          binomPMF m p j * (if j ≤ low then 1 else 0) := by
      intro j hj
      by_cases hcl : c ≤ (j : ℝ) ∧ j ≤ low
      · simp only [hcl.1, hcl.2, and_self, ↓reduceIte, mul_one]
        rw [binomPMF_ratio_eq_exp hp0 hp1 hp'0 hp'1 hj]
        calc (n : ℝ) ^ (-(1 / 8 : ℝ)) * binomPMF m p' j
            = binomPMF m p' j * (n : ℝ) ^ (-(1 / 8 : ℝ)) := mul_comm _ _
          _ ≤ binomPMF m p' j *
                Real.exp ((j : ℝ) * Real.log (p / p') + ((m : ℝ) - (j : ℝ)) * Real.log ((1 - p) / (1 - p'))) :=
              mul_le_mul_of_nonneg_left (hratio_lb j hj hcl.1) (binomPMF_nonneg (m := m) hp'0.le hp'1.le j)
      · simp only [hcl, ↓reduceIte, mul_zero]
        by_cases hlow : j ≤ low
        · simp only [hlow, ↓reduceIte, mul_one]
          exact binomPMF_nonneg (m := m) hp0.le hp1.le j
        · simp [hlow]
    have hsum1 : (n : ℝ) ^ (-(1 / 8 : ℝ)) *
        binomExp m p' (fun j => if c ≤ (j : ℝ) ∧ j ≤ low then 1 else 0) ≤
        binomExp m p (fun j => if j ≤ low then 1 else 0) := by
      unfold binomExp
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simpa only [mul_assoc] using hpt1 j hj_le
    have hrpow_pos : 0 ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
    have h14 : (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        (n : ℝ) ^ (-(1 / 8 : ℝ)) * binomExp m p' (fun j => if c ≤ (j : ℝ) ∧ j ≤ low then 1 else 0) := by
      rw [mul_comm (1 / 4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hcheb_comp]) hrpow_pos
    exact h14.trans hsum1
  have hone_eq : BinExtremes.one n (BinExtremes.above low) m 0 =
      1 - binomExp m p (fun j => if j ≤ low then 1 else 0) := by
    rw [one_eq_binomExp (Nat.lt_of_lt_of_le (by norm_num) hn2)]
    have hcongr : binomExp m p (fun j => BinExtremes.above low (0 + j)) =
        binomExp m p (fun j => 1 - if j ≤ low then 1 else 0) := by
      refine binomExp_congr fun j _ => ?_
      simp only [zero_add, BinExtremes.above]
      split_ifs with hlt hle <;> try omega
      · norm_num
      · norm_num
    change binomExp m p (fun j => BinExtremes.above low (0 + j)) = _
    rw [hcongr, binomExp_sub, binomExp_one]
  have hone_nn : 0 ≤ BinExtremes.one n (BinExtremes.above low) m 0 := by
    rw [one_eq_binomExp (Nat.lt_of_lt_of_le (by norm_num) hn2)]
    refine binomExp_nonneg hp0.le hp1.le fun j _ => ?_
    unfold BinExtremes.above; split_ifs <;> norm_num
  have hone_le_exp : BinExtremes.one n (BinExtremes.above low) m 0 ≤
      Real.exp (-((1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)))) := by
    have hadd := Real.add_one_le_exp (-((1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ))))
    linarith
  calc (BinExtremes.one n (BinExtremes.above low) m 0) ^ n
      ≤ (Real.exp (-((1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ))))) ^ n :=
        pow_le_pow_left₀ hone_nn hone_le_exp n
    _ = Real.exp ((n : ℝ) * (-((1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ))))) :=
        (Real.exp_nat_mul _ n).symm
    _ = Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) := by
        congr 1
        have hpow_mul : (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) = (n : ℝ) ^ (7 / 8 : ℝ) := by
          calc (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ))
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ ((1 : ℝ) + -(1 / 8 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (7 / 8 : ℝ) := by norm_num
        linarith

private theorem part5 {m n k : ℕ} (hn2 : 2 ≤ n) (hk2 : 2 * (k + 1) ≤ n)
    (hlogn : 256 ≤ Real.log (n : ℝ)) (hml : Real.log (n : ℝ) ≤ (m : ℝ) / (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    PivotalResult.centralFailure m n k ε ≤
      PivotalLimits.error n ((m : ℝ) / (n : ℝ)) k (ε / 4) := by
  let l : ℝ := (m : ℝ) / (n : ℝ)
  let h : ℝ := PivotalLimits.radius l n
  let low : ℕ := Nat.floor (l - 2 * h)
  let high : ℕ := Nat.ceil (l + 2 * h)
  have hl_ge : 256 ≤ l := hlogn.trans hml
  have hl_pos : 0 < l := by linarith
  have hh_sq : h ^ 2 = l * Real.log (n : ℝ) / 256 := by
    dsimp [h, PivotalLimits.radius]
    rw [div_pow, Real.sq_sqrt (mul_nonneg hl_pos.le (by linarith))]
    norm_num
  have hh_le_l : h ≤ l / 16 := by
    have hlog_le_l : Real.log (n : ℝ) ≤ l := hml
    have hsq_le : h ^ 2 ≤ (l / 16) ^ 2 := by rw [hh_sq]; nlinarith
    have hh_nn : 0 ≤ h := by dsimp [h, PivotalLimits.radius]; positivity
    nlinarith
  have hh_ge16 : 16 ≤ h := by
    have hsq_ge : (16 : ℝ) ^ 2 ≤ h ^ 2 := by rw [hh_sq]; nlinarith
    have hh_nn : 0 ≤ h := by dsimp [h, PivotalLimits.radius]; positivity
    nlinarith
  have hh_pos : 0 < h := by linarith
  have hlow_le : (low : ℝ) ≤ l - 2 * h := Nat.floor_le (by linarith)
  have hhigh_ge : l + 2 * h ≤ (high : ℝ) := Nat.le_ceil _
  have hch_le : (n.choose k : ℝ) ≤ 4 * ((n - 2).choose k : ℝ) :=
    choose_le_four_mul_choose hn2 hk2
  have himp : ∀ ω : BinLoadMoments.Alloc m n,
      PivotalResult.windowGood k low high h (ε / 4) ω → PivotalResult.centralGood k ε ω := by
    intro ω hwin a b hab hmin hmax t ht
    have habs := abs_le.mp ht
    change -h ≤ (t : ℝ) - ((k : ℝ) + 1) * l ∧ (t : ℝ) - ((k : ℝ) + 1) * l ≤ h at habs
    have htlo : (k : ℝ) * l + (low : ℝ) + h ≤ (t : ℝ) := by linarith only [habs.1, hlow_le]
    have hthi : (t : ℝ) ≤ (k : ℝ) * l + (high : ℝ) - h := by linarith only [habs.2, hhigh_ge]
    have hwg := hwin a b hab hmin hmax t htlo hthi
    have hmul : (ε / 4) * (n.choose k : ℝ) ≤ ε * ((n - 2).choose k : ℝ) := by
      have h1 : (ε / 4) * (n.choose k : ℝ) ≤ (ε / 4) * (4 * ((n - 2).choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left hch_le (by positivity)
      linarith only [h1]
    linarith only [hwg, hmul]
  have hfail_le : PivotalResult.centralFailure m n k ε ≤
      PivotalResult.failureProbability (m := m) (n := n) k low high h (ε / 4) := by
    refine mean_le fun ω => ?_
    by_cases hw : PivotalResult.windowGood k low high h (ε / 4) ω
    · rw [if_pos hw, if_pos (himp ω hw)]
    · rw [if_neg hw]
      split_ifs <;> norm_num
  have h4 := part4 (m := m) (n := n) (k := k) (by omega) (by omega) low high (h := h) (η := ε / 4) hh_pos (by positivity)
  have hub := one_below_pow_le hn2 hlogn hml
  have hlb := one_above_pow_le hn2 hlogn hml
  dsimp only [l, h, high, low] at h4 hub hlb ⊢
  calc PivotalResult.centralFailure m n k ε
      ≤ PivotalResult.failureProbability (m := m) (n := n) k low high h (ε / 4) := hfail_le
    _ ≤ (BinExtremes.one n (BinExtremes.below high) m 0) ^ n +
          (BinExtremes.one n (BinExtremes.above low) m 0) ^ n +
          ((k : ℝ) * ((m : ℝ) / (n : ℝ)) / h ^ 2) / (ε / 4) := h4
    _ ≤ Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) +
          Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) +
          ((k : ℝ) * ((m : ℝ) / (n : ℝ)) / h ^ 2) / (ε / 4) :=
        add_le_add (add_le_add hub hlb) le_rfl
    _ = PivotalLimits.error n ((m : ℝ) / (n : ℝ)) k (ε / 4) := by
        unfold PivotalLimits.error
        dsimp only [l, h]
        ring

end TiltedBinomialAndPart5

section LimitAndMain

private theorem part6 (m k : ℕ → ℕ)
    (hm : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (m n : ℝ) / (n : ℝ))
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => PivotalResult.centralFailure (m n) n (k n) ε) atTop (𝓝 0) := by
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge256 : ∀ᶠ n : ℕ in atTop, 256 ≤ Real.log (n : ℝ) :=
    (tendsto_atTop.mp hlog_atTop) 256
  have hn_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  have hk_lt : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / Real.log (n : ℝ) < 1 / 4 :=
    (tendsto_order.mp hk).2 (1 / 4) (by norm_num)
  have hle_err : ∀ᶠ n : ℕ in atTop,
      PivotalResult.centralFailure (m n) n (k n) ε ≤
        2 * Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) +
          (1024 / ε) * ((k n : ℝ) / Real.log (n : ℝ)) := by
    filter_upwards [hn_ge2, hlog_ge256, hm, hk_lt] with n hn2 hlog256 hml hklt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hk_bound : 2 * (k n + 1) ≤ n := by
      have h1 : (k n : ℝ) < (1 / 4) * Real.log (n : ℝ) := (div_lt_iff₀ hlog_pos).mp hklt
      have h2 : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
      have h3 : (257 : ℝ) ≤ (n : ℝ) := by linarith
      have hreal : (2 * (k n + 1) : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast hreal
    have h5 := part5 hn2 hk_bound hlog256 hml hε
    have hl_pos : 0 < (m n : ℝ) / (n : ℝ) := lt_of_lt_of_le hlog_pos hml
    have hrad : (PivotalLimits.radius ((m n : ℝ) / (n : ℝ)) n) ^ 2 =
        ((m n : ℝ) / (n : ℝ)) * Real.log (n : ℝ) / 256 := by
      rw [PivotalLimits.radius, div_pow, Real.sq_sqrt (mul_nonneg hl_pos.le hlog_pos.le)]
      norm_num
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by
      by_contra hle
      have h0 : (m n : ℝ) = 0 := by
        have := Nat.cast_nonneg (α := ℝ) (m n)
        linarith
      rw [h0, zero_div] at hl_pos
      exact lt_irrefl 0 hl_pos
    have herr_eq : PivotalLimits.error n ((m n : ℝ) / (n : ℝ)) (k n) (ε / 4) =
        2 * Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) +
          (1024 / ε) * ((k n : ℝ) / Real.log (n : ℝ)) := by
      rw [PivotalLimits.error, hrad]
      field_simp [hl_pos.ne', hlog_pos.ne', hε.ne', hm_pos.ne', hn_pos.ne']
      ring
    linarith only [h5, herr_eq]
  have hnn : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ PivotalResult.centralFailure (m n) n (k n) ε :=
    Eventually.of_forall fun n => mean_nonneg fun ω => by split_ifs <;> norm_num
  have hterm1 : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (7 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun n : ℕ => -((n : ℝ) ^ (7 / 8 : ℝ)) / 4) atTop atBot := by
      have := (Filter.tendsto_neg_atTop_atBot.comp hrpow).atBot_div_const (by norm_num : (0 : ℝ) < 4)
      simpa only [Function.comp_apply, neg_div] using this
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
  have hterm2 : Tendsto (fun n : ℕ => (1024 / ε) * ((k n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
    simpa using hk.const_mul (1024 / ε)
  have hsum : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ) ^ (7 / 8 : ℝ)) / 4) +
      (1024 / ε) * ((k n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum hnn hle_err

end LimitAndMain

theorem OMA.solution : type_of% @OMA.S_mo_132653.main :=
  ⟨@part1, @part2, @part3, @part4, @part5, @part6⟩
