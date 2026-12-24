import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21` hypothesis `H1` for the branch
`[(3, 2, true), (5, 2, true), (11, 2, false), (73, 1, false)]` with `4` remaining primes `>= 615` (connective from `>= 885`)
and bound `10^21`.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @Chokyotager
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.lean (via repo)

open scoped BigOperators

namespace Erdos470_73_H1

private abbrev M0 : ℕ := 27225
private abbrev U0 : ℕ := 26351
private abbrev M1 : ℕ := 1987425
private abbrev S0 : ℕ := 1983163
private abbrev NB : ℕ := 1000000000000000000000

private lemma nb_eq : (10 ^ 21 : ℕ) = NB := by norm_num [NB]

/- Part 1: Divisor sum sigmaPE and elementary inequalities -/

private def sigmaPE (p e : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (e + 1), p ^ i

private lemma sigmaPE_zero (p : ℕ) : sigmaPE p 0 = 1 := by
  simp [sigmaPE]

private lemma sigmaPE_succ (p e : ℕ) :
    sigmaPE p (e + 1) = sigmaPE p e * p + 1 := by
  unfold sigmaPE
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_succ, Finset.sum_mul]

private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by
  rw [sigmaPE_succ, sigmaPE_zero]
  ring

private lemma sum_divisors_prime_pow_eq (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p ^ e).divisors, d) = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sigmaPE_mul_sub_lt (p e : ℕ) (hp : 2 ≤ p) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    have h1 : sigmaPE p (e + 1) * (p - 1) = (sigmaPE p e * (p - 1)) * p + (p - 1) := by
      rw [sigmaPE_succ]; ring
    have h2 : (sigmaPE p e * (p - 1) + 1) * p ≤ (p * p ^ e) * p := Nat.mul_le_mul_right p ih
    have h3 : (sigmaPE p e * (p - 1)) * p + p = (sigmaPE p e * (p - 1) + 1) * p := by ring
    have h4 : p * p ^ (e + 1) = (p * p ^ e) * p := by rw [pow_succ]; ring
    omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < b * p ^ e := by
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt p e (by omega)
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (b * p ^ e) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (b * p ^ e) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma ratio_mono_step {a b : ℕ} (h : a ≤ b) : (b + 1) * a ≤ b * (a + 1) := by
  nlinarith

/- Part 2: Subset-sum coverage and lifting lemmas -/

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n) (s : Finset ℕ)
    (hs : s ⊆ n.properDivisors)
    (hsum : ∑ i ∈ s, i + 2 * n = ∑ i ∈ n.divisors, i) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have h1 : ∑ i ∈ n.properDivisors \ s, i + ∑ i ∈ s, i = ∑ i ∈ n.properDivisors, i :=
    Finset.sum_sdiff hs
  have h2 : ∑ i ∈ n.divisors, i = ∑ i ∈ n.properDivisors, i + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  omega

private def Covers (A : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ m, lo ≤ m → m ≤ hi → ∃ s ⊆ A, ∑ i ∈ s, i = m

private def stepMask (m d : ℕ) : ℕ :=
  m ||| (m <<< d)

private def maskOk (mask lo hi : ℕ) : Bool :=
  (List.range (hi - lo + 1)).all fun i => mask.testBit (lo + i)

private lemma mem_stepMask {m d x : ℕ} :
    (stepMask m d).testBit x = (m.testBit x || (d ≤ x && m.testBit (x - d))) := by
  simp only [stepMask, Nat.testBit_or, Nat.testBit_shiftLeft]

private lemma covers_of_mask {xs : List ℕ} {A : Finset ℕ}
    (hsub : ∀ x ∈ xs, x ∈ A) (hnodup : xs.Nodup) (lo hi : ℕ)
    (hok : maskOk (xs.foldl stepMask 1) lo hi = true) :
    Covers A lo hi := by
  have hsound : ∀ (l : List ℕ) (m : ℕ), l.Nodup → (∀ x ∈ l, x ∈ A) →
      (∀ k, m.testBit k = true → ∃ s ⊆ A, (∀ y ∈ s, y ∉ l) ∧ ∑ i ∈ s, i = k) →
      ∀ k, (l.foldl stepMask m).testBit k = true → ∃ s ⊆ A, ∑ i ∈ s, i = k := by
    intro l
    induction l with
    | nil =>
      intro m _ _ hm k hk
      rcases hm k hk with ⟨s, hs, _, rfl⟩
      exact ⟨s, hs, rfl⟩
    | cons a l ih =>
      intro m hnd ha hm k hk
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha_nin, hl_nd⟩
      rw [List.foldl_cons] at hk
      refine ih (stepMask m a) hl_nd (fun x hx => ha x (by simp [hx])) ?_ k hk
      intro j hj
      rw [mem_stepMask, Bool.or_eq_true] at hj
      rcases hj with hj1 | hj2
      · rcases hm j hj1 with ⟨s, hs, hdisj, rfl⟩
        exact ⟨s, hs, fun y hy hmem => hdisj y hy (by simp [hmem]), rfl⟩
      · rw [Bool.and_eq_true, decide_eq_true_eq] at hj2
        rcases hj2 with ⟨haj, hj2⟩
        rcases hm (j - a) hj2 with ⟨s, hs, hdisj, hsum⟩
        have ha_mem : a ∈ A := ha a (by simp)
        have ha_notin_s : a ∉ s := fun has => hdisj a has (by simp)
        refine ⟨insert a s, Finset.insert_subset_iff.mpr ⟨ha_mem, hs⟩, ?_, ?_⟩
        · intro y hy hyl
          rw [Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact ha_nin hyl
          · exact hdisj y hy (by simp [hyl])
        · rw [Finset.sum_insert ha_notin_s, hsum, Nat.add_sub_cancel' haj]
  intro m hm_lo hm_hi
  have hbit : (xs.foldl stepMask 1).testBit m = true := by
    have hidx : m - lo ∈ List.range (hi - lo + 1) := List.mem_range.mpr (by omega)
    have h1 := List.all_eq_true.mp hok (m - lo) hidx
    simpa [Nat.add_sub_cancel' hm_lo] using h1
  refine hsound xs 1 hnodup hsub ?_ m hbit
  intro k hk
  have hk0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ k' => simp [Nat.testBit_succ, Nat.zero_testBit] at hk
  subst hk0
  exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩

private def extendOk (lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ hi - lo + 1) && extendOk lo (hi + d) ds

private lemma covers_with_used {A : Finset ℕ} :
    ∀ (tail used : List ℕ) (lo hi : ℕ), lo ≤ hi →
    (∀ d ∈ tail, d ∈ A) → (∀ u ∈ used, u ∈ A) →
    (used ++ tail).Nodup →
    (∀ m, lo ≤ m → m ≤ hi → ∃ s ⊆ used.toFinset, ∑ i ∈ s, i = m) →
    extendOk lo hi tail = true →
    Covers A lo (hi + tail.sum) := by
  intro tail
  induction tail with
  | nil =>
    intro used lo hi _ _ hu _ hcov _ m h1 h2
    simp only [List.sum_nil, add_zero] at h2
    rcases hcov m h1 h2 with ⟨s, hs, rfl⟩
    exact ⟨s, Finset.Subset.trans hs (by intro x hx; rw [List.mem_toFinset] at hx; exact hu x hx), rfl⟩
  | cons d ds ih =>
    intro used lo hi hlo_hi hts hu hnd hcov hext
    rw [extendOk, Bool.and_eq_true, decide_eq_true_eq] at hext
    rcases hext with ⟨hd_le, hext'⟩
    have hdA : d ∈ A := hts d (by simp)
    have hd_notin_used : d ∉ used := by
      have hnd' := hnd
      rw [List.nodup_append] at hnd'
      exact fun hu_d => hnd'.2.2 d hu_d d (by simp) rfl
    have hcov' : ∀ m, lo ≤ m → m ≤ hi + d → ∃ s ⊆ (d :: used).toFinset, ∑ i ∈ s, i = m := by
      intro m h1 h2
      by_cases hm : m ≤ hi
      · rcases hcov m h1 hm with ⟨s, hs, rfl⟩
        exact ⟨s, Finset.Subset.trans hs (by intro x hx; simp at hx ⊢; exact Or.inr hx), rfl⟩
      · have hsub_lo : lo ≤ m - d := by omega
        have hsub_hi : m - d ≤ hi := by omega
        rcases hcov (m - d) hsub_lo hsub_hi with ⟨s, hs, hsum⟩
        have hd_ns : d ∉ s := fun hds => hd_notin_used (List.mem_toFinset.mp (hs hds))
        refine ⟨insert d s, Finset.insert_subset_iff.mpr ⟨by simp,
          Finset.Subset.trans hs (by intro x hx; simp at hx ⊢; exact Or.inr hx)⟩, ?_⟩
        rw [Finset.sum_insert hd_ns, hsum]
        omega
    have hnd_next : ((d :: used) ++ ds).Nodup := by
      rw [List.nodup_append] at hnd ⊢
      rcases hnd with ⟨h1, h2, h3⟩
      rw [List.nodup_cons] at h2
      refine ⟨List.nodup_cons.mpr ⟨hd_notin_used, h1⟩, h2.2, ?_⟩
      intro a ha b hb hab
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact h2.1 (hab ▸ hb)
      · exact h3 a ha b (by simp [hb]) hab
    have ih_res := ih (d :: used) lo (hi + d) (by omega) (fun x hx => hts x (by simp [hx]))
      (fun u hu' => by simp only [List.mem_cons] at hu'; rcases hu' with rfl | hu'; exact hdA; exact hu u hu')
      hnd_next hcov' hext'
    simpa [List.sum_cons, add_assoc] using ih_res

private lemma covers_of_mask_and_extend {A : Finset ℕ} {base tail : List ℕ} {lo hi : ℕ}
    (hlo_hi : lo ≤ hi)
    (hbase : ∀ x ∈ base, x ∈ A) (htail : ∀ x ∈ tail, x ∈ A)
    (hnd : (base ++ tail).Nodup)
    (hmask : maskOk (base.foldl stepMask 1) lo hi = true)
    (hext : extendOk lo hi tail = true) :
    Covers A lo (hi + tail.sum) := by
  have hcov0 : ∀ m, lo ≤ m → m ≤ hi → ∃ s ⊆ base.toFinset, ∑ i ∈ s, i = m := by
    have hsub0 : ∀ x ∈ base, x ∈ base.toFinset := fun x hx => List.mem_toFinset.mpr hx
    have hnd0 : base.Nodup := (List.nodup_append.mp hnd).1
    exact covers_of_mask hsub0 hnd0 lo hi hmask
  exact covers_with_used tail base lo hi hlo_hi htail hbase hnd hcov0 hext

private def m0Base : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33]
private def m0Tail : List ℕ :=
  [45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075]

private lemma m0_cover_range : Covers M0.divisors 23 U0 := by
  have hsub1 : ∀ x ∈ m0Base, x ∈ M0.divisors := by
    intro x hx; simp only [m0Base, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
  have hsub2 : ∀ x ∈ m0Tail, x ∈ M0.divisors := by
    intro x hx; simp only [m0Tail, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
  have h := covers_of_mask_and_extend (lo := 23) (hi := 79) (by decide) hsub1 hsub2 (by decide) (by decide) (by decide)
  simpa [m0Tail, U0] using h

private lemma m0_small_evens_cover :
    ∀ m, Even m → 4 ≤ m → m ≤ 20 → ∃ s ⊆ M0.divisors, ∑ i ∈ s, i = m := by
  intro m hm hlo hhi
  obtain ⟨r, hr⟩ := hm
  have hcov821 : Covers M0.divisors 8 21 := by
    have hsub1 : ∀ x ∈ ([1, 3, 5, 9, 11] : List ℕ), x ∈ M0.divisors := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
    exact covers_of_mask hsub1 (by decide) 8 21 (by decide)
  by_cases h8 : 8 ≤ m
  · exact hcov821 m h8 (by omega)
  · have hm46 : m = 4 ∨ m = 6 := by omega
    rcases hm46 with rfl | rfl
    · refine ⟨{1, 3}, ?_, by decide⟩
      intro x hx; simp at hx; rcases hx with rfl | rfl <;>
        exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
    · refine ⟨{1, 5}, ?_, by decide⟩
      intro x hx; simp at hx; rcases hx with rfl | rfl <;>
        exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩

private lemma divisors_subset_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    a.divisors ⊆ b.divisors := by
  intro d hd
  rw [Nat.mem_divisors] at hd ⊢
  exact ⟨dvd_trans hd.1 hab, hb⟩

private lemma covers_mul_step {A p lo U B : ℕ} {R : Finset ℕ}
    (hA : A ≠ 0) (hp : 2 ≤ p)
    (hcov : Covers A.divisors lo U)
    (hR_sub : R ⊆ A.divisors)
    (hR_ndvd : ∀ r ∈ R, ¬ p ∣ r)
    (hR_res : ∀ m, ∃ s ⊆ R, (∑ i ∈ s, i) % p = m % p ∧ ∑ i ∈ s, i ≤ B)
    (hgap : p * lo + B ≤ U + 1) :
    Covers (A * p).divisors lo (U * p) := by
  have hAp : A * p ≠ 0 := mul_ne_zero hA (by omega)
  intro m hm_lo hm_hi
  by_cases hmU : m ≤ U
  · rcases hcov m hm_lo hmU with ⟨s, hs, hsum⟩
    exact ⟨s, Finset.Subset.trans hs (divisors_subset_of_dvd (dvd_mul_right A p) hAp), hsum⟩
  · rcases hR_res m with ⟨s, hsR, hmod, hsB⟩
    have hm_ge : p * lo + ∑ i ∈ s, i ≤ m := by omega
    have hdiv1 : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
    have hdiv2 : ∑ i ∈ s, i = p * ((∑ i ∈ s, i) / p) + (∑ i ∈ s, i) % p := (Nat.div_add_mod _ p).symm
    have hdvd_diff : p ∣ (m - ∑ i ∈ s, i) := by
      refine ⟨m / p - (∑ i ∈ s, i) / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    set q := (m - ∑ i ∈ s, i) / p
    have hq_mul : q * p = m - ∑ i ∈ s, i := Nat.div_mul_cancel hdvd_diff
    have hq_lo : lo ≤ q := by
      have : lo * p ≤ q * p := by
        rw [hq_mul, mul_comm lo p]
        omega
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have hq_hi : q ≤ U := by
      have : q * p ≤ U * p := by omega
      exact Nat.le_of_mul_le_mul_right this (by omega)
    rcases hcov q hq_lo hq_hi with ⟨t, htA, htsum⟩
    set tp := t.image (· * p)
    have hdisj : Disjoint s tp := by
      rw [Finset.disjoint_left]
      intro x hxs hxtp
      rw [Finset.mem_image] at hxtp
      rcases hxtp with ⟨y, _, rfl⟩
      exact hR_ndvd (y * p) (hsR hxs) (dvd_mul_left p y)
    have htp_sub : tp ⊆ (A * p).divisors := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [Nat.mem_divisors]
      exact ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors (htA hy)) dvd_rfl, hAp⟩
    have hs_sub : s ⊆ (A * p).divisors :=
      Finset.Subset.trans hsR (Finset.Subset.trans hR_sub (divisors_subset_of_dvd (dvd_mul_right A p) hAp))
    refine ⟨s ∪ tp, Finset.union_subset hs_sub htp_sub, ?_⟩
    rw [Finset.sum_union hdisj]
    have hsum_tp : ∑ i ∈ tp, i = (∑ i ∈ t, i) * p := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (by omega) h)]
      rw [Finset.sum_mul]
    rw [hsum_tp, htsum, hq_mul]
    omega

private lemma covers_mul_pow_step {A p lo U B : ℕ} {R : Finset ℕ}
    (hA : A ≠ 0) (hp : 2 ≤ p)
    (hcov : Covers A.divisors lo U)
    (hR_sub : R ⊆ A.divisors)
    (hR_ndvd : ∀ r ∈ R, ¬ p ∣ r)
    (hR_res : ∀ m, ∃ s ⊆ R, (∑ i ∈ s, i) % p = m % p ∧ ∑ i ∈ s, i ≤ B)
    (hgap : p * lo + B ≤ U + 1) :
    ∀ k, Covers (A * p ^ k).divisors lo (U * p ^ k) := by
  intro k
  induction k with
  | zero => simpa using hcov
  | succ k ih =>
    have hAk : A * p ^ k ≠ 0 := mul_ne_zero hA (pow_ne_zero k (by omega))
    have hR_sub_k : R ⊆ (A * p ^ k).divisors :=
      Finset.Subset.trans hR_sub (divisors_subset_of_dvd (dvd_mul_right A (p ^ k)) hAk)
    have hUk : U ≤ U * p ^ k := Nat.le_mul_of_pos_right U (pow_pos (by omega) k)
    have hstep := covers_mul_step hAk hp ih hR_sub_k hR_ndvd hR_res (by omega)
    simpa [pow_succ, mul_assoc] using hstep

private lemma covers_mul_coprime_prime_pow {M q U : ℕ}
    (hM : M ≠ 0) (hq : q.Prime) (hcop : Nat.Coprime M q)
    (hcov : Covers M.divisors 23 U) (hgap : 24 * q + 22 ≤ U + 1) (e : ℕ) :
    Covers (M * q ^ e).divisors 23 (U * q ^ e) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hndvd : ∀ r ∈ M.divisors, ¬ q ∣ r := by
    intro r hr hqr
    have hrM : r ∣ M := Nat.dvd_of_mem_divisors hr
    have hqM : q ∣ M := dvd_trans hqr hrM
    have h1 : q ∣ Nat.gcd M q := Nat.dvd_gcd hqM dvd_rfl
    rw [hcop.gcd_eq_one] at h1
    exact hq.not_dvd_one h1
  have hres : ∀ m, ∃ s ⊆ M.divisors, (∑ i ∈ s, i) % q = m % q ∧ ∑ i ∈ s, i ≤ q + 22 := by
    intro m
    let r := (m % q + q - 23 % q) % q
    have hr_lt : r < q := Nat.mod_lt _ (by omega)
    have ht_lo : 23 ≤ 23 + r := by omega
    have ht_hi : 23 + r ≤ U := by omega
    rcases hcov (23 + r) ht_lo ht_hi with ⟨s, hs, hsum⟩
    refine ⟨s, hs, ?_, by omega⟩
    rw [hsum]
    have h23 : 23 % q < q := Nat.mod_lt _ (by omega)
    have hm : m % q < q := Nat.mod_lt _ (by omega)
    have : (23 + r) % q = m % q := by
      dsimp only [r]
      rw [Nat.add_mod, Nat.mod_mod]
      by_cases hle : 23 % q ≤ m % q
      · have hsub : (m % q + q - 23 % q) % q = m % q - 23 % q := by
          have : m % q + q - 23 % q = (m % q - 23 % q) + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        have : 23 % q + (m % q - 23 % q) = m % q := by omega
        rw [this, Nat.mod_eq_of_lt hm]
      · have hsub : (m % q + q - 23 % q) % q = m % q + q - 23 % q :=
          Nat.mod_eq_of_lt (by omega)
        rw [hsub]
        have : 23 % q + (m % q + q - 23 % q) = m % q + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    exact this
  exact covers_mul_pow_step hM hq2 hcov (Finset.Subset.refl _) hndvd hres (by omega) e

private lemma R11_res : ∀ m, ∃ s ⊆ ({1, 3, 5, 9} : Finset ℕ), (∑ i ∈ s, i) % 11 = m % 11 ∧ ∑ i ∈ s, i ≤ 18 := by
  intro m
  have hmod : m % 11 = 0 ∨ m % 11 = 1 ∨ m % 11 = 2 ∨ m % 11 = 3 ∨ m % 11 = 4 ∨
      m % 11 = 5 ∨ m % 11 = 6 ∨ m % 11 = 7 ∨ m % 11 = 8 ∨ m % 11 = 9 ∨ m % 11 = 10 := by omega
  rcases hmod with h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨∅, by decide, by simp [h], by decide⟩
  · exact ⟨{1}, by decide, by simp [h], by decide⟩
  · exact ⟨{1, 3, 9}, by decide, by simp [h], by decide⟩
  · exact ⟨{3}, by decide, by simp [h], by decide⟩
  · exact ⟨{1, 3}, by decide, by simp [h], by decide⟩
  · exact ⟨{5}, by decide, by simp [h], by decide⟩
  · exact ⟨{1, 5}, by decide, by simp [h], by decide⟩
  · exact ⟨{1, 3, 5, 9}, by decide, by simp [h], by decide⟩
  · exact ⟨{3, 5}, by decide, by simp [h], by decide⟩
  · exact ⟨{9}, by decide, by simp [h], by decide⟩
  · exact ⟨{1, 9}, by decide, by simp [h], by decide⟩

private lemma covers_base_b {b : ℕ} (hb : 2 ≤ b) :
    Covers (3 ^ 2 * 5 ^ 2 * 11 ^ b).divisors 23 (U0 * 11 ^ (b - 2)) := by
  have hR11_sub : ({1, 3, 5, 9} : Finset ℕ) ⊆ M0.divisors := by
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;>
      exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
  have hR11_ndvd : ∀ r ∈ ({1, 3, 5, 9} : Finset ℕ), ¬ 11 ∣ r := by decide
  have hstep := covers_mul_pow_step (by decide : M0 ≠ 0) (by decide : 2 ≤ 11)
    m0_cover_range hR11_sub hR11_ndvd R11_res (by decide) (b - 2)
  have heq : M0 * 11 ^ (b - 2) = 3 ^ 2 * 5 ^ 2 * 11 ^ b := by
    have hb' : 2 + (b - 2) = b := by omega
    calc M0 * 11 ^ (b - 2)
        = (3 ^ 2 * 5 ^ 2 * 11 ^ 2) * 11 ^ (b - 2) := by norm_num [M0]
      _ = 3 ^ 2 * 5 ^ 2 * (11 ^ 2 * 11 ^ (b - 2)) := by ring
      _ = 3 ^ 2 * 5 ^ 2 * 11 ^ (2 + (b - 2)) := by rw [← pow_add]
      _ = 3 ^ 2 * 5 ^ 2 * 11 ^ b := by rw [hb']
  rwa [heq] at hstep

/- Part 3: Certified Delta = 2 elimination for (b, c) = (2, 1) -/

private def smallPrimes : List ℕ :=
[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181
]

private def hasSmallDiv (n : ℕ) : Bool :=
  smallPrimes.any fun q => n % q == 0

private lemma hasSmallDiv_false_of_prime {p : ℕ} (hp : p.Prime) (hp_ge : 615 ≤ p) :
    hasSmallDiv p = false := by
  unfold hasSmallDiv
  rw [List.any_eq_false]
  intro q hq
  have hq_bounds : 2 ≤ q ∧ q ≤ 181 := by
    have hall : smallPrimes.all (fun x => decide (2 ≤ x ∧ x ≤ 181)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall q hq)
  simp only [beq_iff_eq]
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2 <;> omega

private def goodPrimes : List ℕ :=
[
  631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907,
  937, 991, 997, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1237, 1291, 1303,
  1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1657, 1663, 1723,
  1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017,
  2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2251, 2281, 2293, 2311, 2341, 2347, 2371, 2377,
  2383, 2437, 2467, 2473, 2503, 2521, 2557, 2593, 2647, 2671, 2677, 2707, 2713, 2731, 2767, 2791,
  2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181,
  3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517,
  3547, 3571, 3583, 3613, 3631, 3637, 3643, 3691, 3697, 3727, 3733, 3793, 3823, 3847, 3853, 3877,
  3907, 3931, 3943, 3967, 4021, 4027, 4051, 4057, 4093, 4111, 4153, 4177, 4231, 4243, 4261, 4273,
  4297, 4327, 4357, 4363, 4423, 4441, 4447, 4483, 4507, 4513, 4561, 4567, 4591, 4603, 4621, 4651,
  4657, 4723, 4783, 4801, 4813, 4831, 4903, 4933, 4951, 4957, 4987, 5011, 5023, 5077, 5101, 5107,
  5113, 5167, 5197, 5227, 5233, 5281, 5347, 5407, 5413, 5431, 5437, 5443, 5503, 5527, 5557, 5563,
  5581, 5623, 5641, 5647, 5683, 5701, 5737, 5743, 5791, 5821, 5827, 5857, 5881, 5923, 5953, 6007,
  6037, 6043, 6067, 6073, 6091, 6121, 6133, 6151, 6163, 6211, 6217, 6271, 6301, 6337, 6343, 6361,
  6367, 6373, 6397, 6421, 6427, 6451, 6481, 6547, 6553, 6571, 6607, 6637, 6661, 6673, 6691, 6703,
  6733, 6763, 6781, 6793, 6823, 6871, 6883, 6961, 6967, 6991, 6997, 7027, 7057, 7177, 7207, 7213,
  7243, 7297, 7321, 7333, 7351, 7393, 7411, 7417, 7477, 7507, 7537, 7561, 7573, 7603, 7621, 7681,
  7687, 7717, 7723, 7741, 7753, 7867, 7873, 7927, 7933, 7951, 7993, 8011, 8017, 8053, 8101, 8167,
  8191, 8221, 8233, 8263, 8287, 8311, 8317, 8353, 8377, 8431, 8443, 8461, 8521, 8527, 8563, 8581,
  8641, 8647, 8677, 8707, 8713, 8731, 8737, 8761, 8803, 8863, 8893, 8923, 8941, 8971, 9001, 9007,
  9013, 9043, 9067, 9091, 9103, 9127, 9133, 9157, 9181, 9187, 9241, 9277, 9337, 9391, 9397, 9403,
  9421, 9433, 9463, 9511, 9601, 9631, 9643, 9661, 9697, 9721, 9733, 9787, 9817, 9871, 9883, 9901,
  9907, 9931, 9967, 9973, 10093, 10111, 10177, 10243, 10267, 10303, 10321, 10333, 10357, 10453, 10477, 10501,
  10513, 10531, 10567, 10597, 10627, 10651, 10663, 10687, 10711, 10723, 10753, 10771, 10831, 10837, 10861, 10891,
  10903, 10957, 10987, 10993, 11047, 11071, 11083, 11113, 11161, 11173, 11251, 11257, 11287, 11311, 11317, 11353,
  11383, 11437, 11443, 11467, 11491, 11497, 11503, 11551, 11587, 11617, 11677, 11701, 11731, 11743, 11821, 11827,
  11833, 11863, 11887, 11941, 11953, 12007, 12037, 12043, 12073, 12097, 12157, 12163, 12211, 12241, 12277, 12301,
  12343, 12373, 12391, 12421, 12433, 12457, 12487, 12511, 12541, 12547, 12553, 12577, 12601, 12613, 12637, 12697,
  12703, 12721, 12757, 12763, 12823, 12841, 12853, 12907, 12967, 12973, 13003, 13033, 13063, 13093, 13147, 13171,
  13183, 13267, 13291, 13297, 13327, 13381, 13411, 13417, 13477, 13513, 13537, 13567, 13591, 13597, 13627, 13633,
  13681, 13687, 13693, 13711, 13807, 13831, 13873, 13921, 13933, 13963, 14011, 14071, 14083, 14107, 14143, 14173,
  14197, 14221, 14251, 14281, 14293, 14323, 14341, 14347, 14401, 14407, 14437, 14461, 14503, 14533, 14551, 14557,
  14593, 14653, 14683, 14713, 14731, 14737, 14767, 14797, 14821, 14851, 14887, 14923, 14947, 14983, 15013, 15031,
  15061, 15073, 15121, 15187, 15193, 15217, 15241, 15271, 15277, 15307, 15313, 15331, 15361, 15373, 15391, 15427,
  15451, 15493, 15511, 15541, 15583, 15601, 15607, 15643, 15661, 15667, 15727, 15733, 15787, 15823, 15877, 15901,
  15907, 15937, 15973, 15991, 16033, 16057, 16063, 16087, 16111, 16141, 16183, 16231, 16267, 16273, 16333, 16363,
  16381, 16417, 16447, 16453, 16561, 16567, 16573, 16603, 16633, 16651, 16657, 16693, 16747, 16831, 16843, 16903,
  16921, 16927, 16963, 16981, 16987, 16993, 17011, 17041, 17047, 17053, 17077, 17107, 17167, 17191, 17257, 17293,
  17317, 17341, 17377, 17383, 17431, 17443, 17491, 17497, 17551, 17581, 17623, 17683, 17707, 17713, 17737, 17761,
  17791, 17827, 17851, 17881, 17911, 17923, 17971, 17977, 18013, 18043, 18097, 18121, 18133, 18181, 18211, 18217,
  18223, 18253, 18301, 18307, 18313, 18367, 18397, 18427, 18433, 18451, 18481, 18493, 18517, 18553, 18583, 18637,
  18661, 18691, 18757, 18793, 18913, 18973, 19081, 19087, 19141, 19207, 19213, 19231, 19237, 19267, 19273, 19333,
  19387, 19423, 19441, 19471, 19477, 19483, 19501, 19507, 19531, 19543, 19597, 19603, 19681, 19687, 19717, 19753,
  19801, 19813, 19861, 19867, 19891, 19927, 19963, 19993, 20011, 20023, 20047, 20071, 20101, 20113, 20143, 20161,
  20233, 20287, 20323, 20341, 20347, 20353, 20407, 20431, 20443, 20521, 20533, 20551, 20563, 20593, 20611, 20641,
  20707, 20743, 20773, 20857, 20887, 20947, 20983, 21001, 21013, 21061, 21067, 21121, 21157, 21187, 21193, 21211,
  21247, 21277, 21283, 21313, 21391, 21397, 21433, 21481, 21487, 21517, 21523, 21577, 21601, 21613, 21661, 21673,
  21727, 21751, 21787, 21817, 21841, 21871, 21937, 21943, 21961, 21991, 21997, 22003, 22027, 22051, 22063, 22093,
  22111, 22123, 22147, 22171, 22273, 22291, 22303, 22381, 22441, 22447, 22453, 22501, 22531, 22543, 22567, 22573,
  22621, 22651, 22717, 22741, 22777, 22783, 22807, 22861, 22963, 22993, 23017, 23041, 23053, 23071, 23131, 23167,
  23173, 23197, 23203, 23227, 23251, 23293, 23311, 23371, 23431, 23497, 23557, 23563, 23581, 23593, 23623, 23677,
  23743, 23761, 23767, 23773, 23827, 23833, 23857, 23887, 23893, 23911, 23917, 23971, 23977, 24007, 24043, 24061,
  24091, 24097, 24103, 24121, 24151, 24181, 24223, 24247, 24337, 24373, 24391, 24421, 24481, 24517, 24547, 24571,
  24631, 24691, 24697, 24733, 24763, 24781, 24841, 24847, 24877, 24907, 24943, 24967, 25033, 25087, 25117, 25147,
  25153, 25171, 25183, 25237, 25243, 25261, 25303, 25357, 25411, 25423, 25447, 25471, 25537, 25561, 25603, 25621,
  25633, 25657, 25693, 25741, 25747, 25771, 25801, 25867, 25873, 25903, 25933, 25951, 26017, 26041, 26053, 26083,
  26107, 26161, 26203, 26227, 26251, 26263, 26293, 26317, 26347, 26371, 26407, 26431, 26437, 26497, 26557, 26647,
  26683, 26701, 26713, 26731, 26737, 26821, 26833, 26881, 26893, 26947, 26953, 27031, 27043, 27061, 27067, 27073,
  27091, 27127, 27211, 27241, 27253, 27271, 27277, 27283, 27337, 27361, 27397, 27427, 27457, 27481, 27487, 27541,
  27583, 27673, 27691, 27733, 27751, 27793, 27817, 27823, 27847, 27883, 27901, 27943, 27967, 27997, 28051, 28057,
  28081, 28087, 28111, 28123, 28183, 28201, 28297, 28351, 28387, 28393, 28411, 28447, 28477, 28513, 28537, 28573,
  28591, 28597, 28603, 28627, 28657, 28663, 28711, 28723, 28771, 28807, 28813, 28837, 28843, 28867, 28921, 28927,
  28933, 29023, 29077, 29101, 29131, 29137, 29167, 29173, 29191, 29221, 29251, 29287, 29311, 29383, 29401, 29437,
  29443, 29473, 29527, 29581, 29587, 29641, 29671, 29683, 29761, 29803, 29833, 29851, 29863, 29881, 29917, 29947,
  29983, 30013, 30091, 30097, 30103, 30133, 30181, 30187, 30211, 30223, 30241, 30253, 30307, 30313, 30391, 30427,
  30493, 30517, 30553, 30577, 30631, 30637, 30643, 30661, 30697, 30703, 30727, 30757, 30763, 30781, 30817, 30841,
  30853, 30871, 30937, 31033, 31051, 31081, 31123, 31147, 31153, 31177, 31183, 31231, 31237, 31267, 31321, 31333,
  31357, 31387, 31477, 31513, 31531, 31543, 31567, 31573, 31627, 31663, 31687, 31741, 31771, 31873, 31891, 31957,
  31963, 31981, 32077, 32083, 32143, 32173, 32191, 32203, 32233, 32257, 32323, 32341, 32353, 32371, 32377, 32401,
  32413, 32443, 32467, 32491, 32497, 32503, 32533, 32563, 32587, 32611, 32653, 32707, 32797, 32803, 32833, 32887,
  32917, 32941, 32971, 32983, 33013, 33037, 33073, 33091, 33151, 33181, 33211, 33223, 33247, 33301, 33331, 33343,
  33391, 33403, 33427, 33457, 33487, 33493, 33547, 33577, 33601, 33613, 33721, 33751, 33757, 33811, 33931, 33937,
  33961, 33997, 34057, 34123, 34141, 34147, 34171, 34183, 34213, 34261, 34267, 34273, 34303, 34327, 34351, 34381,
  34471, 34483, 34501, 34513, 34537, 34543, 34591, 34603, 34651, 34687, 34807, 34843, 34897, 34963, 34981, 35053,
  35083, 35107
]


private def scanGood : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, n, ps =>
    if n % 5 == 4 || n % 11 == 10 || n % 73 == 72 || hasSmallDiv n then
      scanGood fuel (n + 6) ps
    else
      match ps with
      | p :: rest => (p == n) && scanGood fuel (n + 6) rest
      | [] => false

private lemma mem_of_scanGood : ∀ fuel n ps, scanGood fuel n ps = true →
    ∀ m, m % 6 = n % 6 → n ≤ m → m < n + 6 * fuel →
    m % 5 ≠ 4 → m % 11 ≠ 10 → m % 73 ≠ 72 → hasSmallDiv m = false → m ∈ ps := by
  intro fuel
  induction fuel with
  | zero =>
    intro n ps _ m _ h1 h2
    omega
  | succ fuel ih =>
    intro n ps hscan m hmod hlo hhi h5 h11 h73 hsd
    unfold scanGood at hscan
    split at hscan
    · rename_i hcond
      have hne : m ≠ n := by
        intro heq
        subst heq
        simp only [Bool.or_eq_true, beq_iff_eq, hsd, Bool.false_eq_true, or_false] at hcond
        rcases hcond with (h | h) | h
        · exact h5 h
        · exact h11 h
        · exact h73 h
      have hlo' : n + 6 ≤ m := by omega
      exact ih (n + 6) ps hscan m (by omega) hlo' (by omega) h5 h11 h73 hsd
    · cases ps with
      | nil => simp at hscan
      | cons p rest =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hscan
        rcases hscan with ⟨rfl, hrest⟩
        by_cases hmn : m = p
        · subst hmn; exact List.mem_cons_self
        · have hlo' : p + 6 ≤ m := by omega
          exact List.mem_cons_of_mem p (ih (p + 6) rest hrest m (by omega) hlo' (by omega) h5 h11 h73 hsd)


set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma scanGood_ok : scanGood 5767 619 goodPrimes = true := by decide +kernel

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isSorted (b :: t)

private lemma pairwise_of_isSorted : ∀ l : List ℕ, isSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    unfold isSorted at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have iht := pairwise_of_isSorted (b :: t) h.2
    rw [List.pairwise_cons]
    refine ⟨?_, iht⟩
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp iht).1 x hx)

set_option maxRecDepth 200000 in
private lemma goodPrimes_sorted : goodPrimes.Pairwise (· < ·) :=
  pairwise_of_isSorted goodPrimes (by decide +kernel)


private lemma mem_goodPrimes {p : ℕ} (hp : p.Prime) (hlo : 615 ≤ p) (hhi : p ≤ 35214)
    (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) (h11 : p % 11 ≠ 10) (h73 : p % 73 ≠ 72) :
    p ∈ goodPrimes := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have h6 : p % 6 = 619 % 6 := by omega
  have hge : 619 ≤ p := by omega
  exact mem_of_scanGood 5767 619 goodPrimes scanGood_ok p h6 hge (by omega) h5 h11 h73
    (hasSmallDiv_false_of_prime hp hlo)

private def checkP3 (ca D lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | p3 :: rest =>
    if Nat.blt p3 lo then checkP3 ca D lo hi rest
    else if Nat.blt hi p3 then true
    else if Nat.beq ((ca * p3 + (ca - 1)) % (D * p3 - ca)) 0 then false
    else checkP3 ca D lo hi rest

private lemma checkP3_sound (ca cb : ℕ) (hcb : ca < cb) :
    ∀ l : List ℕ, l.Pairwise (· < ·) →
    checkP3 ca (cb - ca) (ca / (cb - ca) + 1) ((2 * ca) / (cb - ca)) l = true →
    ∀ p3 ∈ l, ∀ p4, p3 + 2 ≤ p4 →
    ca * (p3 + 1) < cb * p3 →
    ca * (p3 + 1) * (p4 + 1) = cb * p3 * p4 + 1 → False := by
  set D := cb - ca
  set lo := ca / D + 1
  set hi := (2 * ca) / D
  have hD_pos : 0 < D := by omega
  intro l
  induction l with
  | nil => intro _ _ p3 hp3; cases hp3
  | cons q rest ih =>
    intro hpw hchk p3 hp3 p4 hp34 hlt_AB heq
    rw [List.pairwise_cons] at hpw
    have hq_le : q ≤ p3 := by
      rw [List.mem_cons] at hp3
      rcases hp3 with rfl | hmem
      · exact le_rfl
      · exact le_of_lt (hpw.1 p3 hmem)
    have hp3_lo : lo ≤ p3 := by
      have h1 : ca < D * p3 := by
        have hcb_eq : cb = ca + D := by omega
        rw [hcb_eq] at hlt_AB
        nlinarith
      have h2 : ca / D < p3 := Nat.div_lt_of_lt_mul h1
      omega
    have hp3_hi : p3 ≤ hi := by
      have hgt : cb * p3 * (p3 + 2) < ca * (p3 + 1) * (p3 + 3) := by
        have hr : (p4 + 1) * (p3 + 2) ≤ p4 * (p3 + 3) := ratio_mono_step hp34
        have hmul : (cb * p3 * (p3 + 2)) * p4 < (ca * (p3 + 1) * (p3 + 3)) * p4 := by
          calc (cb * p3 * (p3 + 2)) * p4
              = (cb * p3 * p4) * (p3 + 2) := by ring
            _ < (ca * (p3 + 1) * (p4 + 1)) * (p3 + 2) :=
                Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            _ = ca * (p3 + 1) * ((p4 + 1) * (p3 + 2)) := by ring
            _ ≤ ca * (p3 + 1) * (p4 * (p3 + 3)) := Nat.mul_le_mul_left _ hr
            _ = (ca * (p3 + 1) * (p3 + 3)) * p4 := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hD_lt : D * p3 < 2 * ca := by
        have hcb_eq : cb = ca + D := by omega
        rw [hcb_eq] at hgt
        have h1 : (D * p3) * (p3 + 2) < (2 * ca) * (p3 + 2) := by nlinarith
        exact Nat.lt_of_mul_lt_mul_right h1
      have hle : p3 ≤ (2 * ca) / D := (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; omega)
      exact hle
    have hnot_hi : Nat.blt hi q = false :=
      Bool.eq_false_iff.mpr (fun h => by have := Nat.blt_eq.mp h; omega)
    unfold checkP3 at hchk
    cases hblt : Nat.blt q lo
    · simp only [hblt, hnot_hi, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hbeq : Nat.beq ((ca * q + (ca - 1)) % (D * q - ca)) 0
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hchk
        rw [List.mem_cons] at hp3
        rcases hp3 with rfl | hmem
        · have hca_pos : 1 ≤ ca := by
            by_cases h0 : ca = 0
            · rw [h0] at heq; simp at heq
            · omega
          have hcb_eq : cb = ca + D := by omega
          have hsub : (D * p3 - ca) * p4 = ca * p3 + (ca - 1) := by
            have hDge : ca ≤ D * p3 := by rw [hcb_eq] at hlt_AB; nlinarith
            have hmul : (D * p3 - ca) * p4 + ca * p4 = (D * p3) * p4 := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hDge]
            have hca1 : ca * p3 + (ca - 1) + 1 = ca * (p3 + 1) := by
              have : (ca - 1) + 1 = ca := by omega
              calc ca * p3 + (ca - 1) + 1 = ca * p3 + ((ca - 1) + 1) := by omega
                _ = ca * p3 + ca := by rw [this]
                _ = ca * (p3 + 1) := by ring
            rw [hcb_eq] at heq
            nlinarith [heq, hmul, hca1]
          have hmod0 : (ca * p3 + (ca - 1)) % (D * p3 - ca) = 0 := by
            rw [← hsub, Nat.mul_mod_right]
          have htrue : Nat.beq ((ca * p3 + (ca - 1)) % (D * p3 - ca)) 0 = true := by
            rw [hmod0]; rfl
          rw [htrue] at hbeq
          exact Bool.noConfusion hbeq
        · exact ih hpw.2 hchk p3 hmem p4 hp34 hlt_AB heq
      · simp only [hbeq, ↓reduceIte, Bool.false_eq_true] at hchk
    · simp only [hblt, ↓reduceIte] at hchk
      have hq_lt_lo : q < lo := Nat.blt_eq.mp hblt
      rw [List.mem_cons] at hp3
      rcases hp3 with rfl | hmem
      · omega
      · exact ih hpw.2 hchk p3 hmem p4 hp34 hlt_AB heq

private def checkP2 (p1 : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if Nat.ble (S0 * (p1 + 1) * (p2 + 1) * (p2 + 3) * (p2 + 5)) (M1 * p1 * p2 * (p2 + 2) * (p2 + 4)) then true
    else
      let ca := S0 * (p1 + 1) * (p2 + 1)
      let cb := M1 * p1 * p2
      if Nat.ble cb ca then checkP2 p1 rest
      else
        let D := cb - ca
        let lo := ca / D + 1
        let hi := (2 * ca) / D
        if checkP3 ca D lo hi rest then checkP2 p1 rest else false

private lemma checkP2_sound (p1 : ℕ) :
    ∀ l : List ℕ, l.Pairwise (· < ·) → (∀ x ∈ l, 0 < x) → checkP2 p1 l = true →
    ∀ p2 ∈ l, ∀ p3 ∈ l, ∀ p4,
    p2 + 2 ≤ p3 → p3 + 2 ≤ p4 →
    S0 * (p1 + 1) * (p2 + 1) < M1 * p1 * p2 →
    S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) < M1 * p1 * p2 * p3 →
    S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = M1 * p1 * p2 * p3 * p4 + 1 → False := by
  intro l
  induction l with
  | nil => intro _ _ _ p2 hp2; cases hp2
  | cons q rest ih =>
    intro hpw hpos hchk p2 hp2 p3 hp3 p4 hp23 hp34 hlt2 hlt3 heq
    rw [List.pairwise_cons] at hpw
    have hq_le : q ≤ p2 := by
      rw [List.mem_cons] at hp2
      rcases hp2 with rfl | hmem
      · exact le_rfl
      · exact le_of_lt (hpw.1 p2 hmem)
    have hq_pos : 0 < q := hpos q List.mem_cons_self
    have hpos_rest : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem q hx)
    unfold checkP2 at hchk
    cases hcut : Nat.ble (S0 * (p1 + 1) * (q + 1) * (q + 3) * (q + 5)) (M1 * p1 * q * (q + 2) * (q + 4))
    · simp only [hcut, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hle_ca : Nat.ble (M1 * p1 * q) (S0 * (p1 + 1) * (q + 1))
      · simp only [hle_ca, Bool.false_eq_true, ↓reduceIte] at hchk
        have hlt_q : S0 * (p1 + 1) * (q + 1) < M1 * p1 * q := by
          by_contra hle
          have htrue : Nat.ble (M1 * p1 * q) (S0 * (p1 + 1) * (q + 1)) = true :=
            Nat.ble_eq.mpr (Nat.le_of_not_lt hle)
          rw [htrue] at hle_ca
          exact Bool.noConfusion hle_ca
        cases hchk3 : checkP3 (S0 * (p1 + 1) * (q + 1)) (M1 * p1 * q - S0 * (p1 + 1) * (q + 1))
            (S0 * (p1 + 1) * (q + 1) / (M1 * p1 * q - S0 * (p1 + 1) * (q + 1)) + 1)
            ((2 * (S0 * (p1 + 1) * (q + 1))) / (M1 * p1 * q - S0 * (p1 + 1) * (q + 1))) rest
        · simp only [hchk3, Bool.false_eq_true, ↓reduceIte] at hchk
        · simp only [hchk3, ↓reduceIte] at hchk
          rw [List.mem_cons] at hp2 hp3
          rcases hp2 with rfl | hp2_rest
          · rcases hp3 with h3eq | hp3_rest
            · omega
            · exact checkP3_sound _ _ hlt_q rest hpw.2 hchk3 p3 hp3_rest p4 hp34 hlt3 heq
          · rcases hp3 with rfl | hp3_rest
            · omega
            · exact ih hpw.2 hpos_rest hchk p2 hp2_rest p3 hp3_rest p4 hp23 hp34 hlt2 hlt3 heq
      · simp only [hle_ca, ↓reduceIte] at hchk
        have hge_q : M1 * p1 * q ≤ S0 * (p1 + 1) * (q + 1) := Nat.ble_eq.mp hle_ca
        rw [List.mem_cons] at hp2 hp3
        rcases hp2 with rfl | hp2_rest
        · omega
        · rcases hp3 with rfl | hp3_rest
          · omega
          · exact ih hpw.2 hpos_rest hchk p2 hp2_rest p3 hp3_rest p4 hp23 hp34 hlt2 hlt3 heq
    · have hcut' : S0 * (p1 + 1) * (q + 1) * (q + 3) * (q + 5) ≤ M1 * p1 * q * (q + 2) * (q + 4) :=
        Nat.ble_eq.mp hcut
      have hr1 : (p2 + 1) * q ≤ p2 * (q + 1) := ratio_mono_step hq_le
      have hr2 : (p3 + 1) * (q + 2) ≤ p3 * (q + 3) := ratio_mono_step (by omega)
      have hr3 : (p4 + 1) * (q + 4) ≤ p4 * (q + 5) := ratio_mono_step (by omega)
      have hprod : (S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (q * (q + 2) * (q + 4)) ≤
          (M1 * p1 * p2 * p3 * p4) * (q * (q + 2) * (q + 4)) := by
        calc (S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (q * (q + 2) * (q + 4))
            = (S0 * (p1 + 1)) * ((p2 + 1) * q) * ((p3 + 1) * (q + 2)) * ((p4 + 1) * (q + 4)) := by ring
          _ ≤ (S0 * (p1 + 1)) * (p2 * (q + 1)) * (p3 * (q + 3)) * (p4 * (q + 5)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr1) hr2) hr3
          _ = (S0 * (p1 + 1) * (q + 1) * (q + 3) * (q + 5)) * (p2 * p3 * p4) := by ring
          _ ≤ (M1 * p1 * q * (q + 2) * (q + 4)) * (p2 * p3 * p4) := Nat.mul_le_mul_right _ hcut'
          _ = (M1 * p1 * p2 * p3 * p4) * (q * (q + 2) * (q + 4)) := by ring
      have hle := Nat.le_of_mul_le_mul_right hprod (by positivity)
      omega

private def checkRange (lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | p1 :: rest =>
    if Nat.blt hi p1 then true
    else if Nat.blt p1 lo then checkRange lo hi rest
    else if checkP2 p1 rest then checkRange lo hi rest else false

private lemma checkRange_sound (lo hi : ℕ) :
    ∀ l : List ℕ, l.Pairwise (· < ·) → (∀ x ∈ l, 0 < x) → checkRange lo hi l = true →
    ∀ p1 ∈ l, lo ≤ p1 → p1 ≤ hi →
    ∀ p2 ∈ l, ∀ p3 ∈ l, ∀ p4,
    p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → p3 + 2 ≤ p4 →
    S0 * (p1 + 1) * (p2 + 1) < M1 * p1 * p2 →
    S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) < M1 * p1 * p2 * p3 →
    S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = M1 * p1 * p2 * p3 * p4 + 1 → False := by
  intro l
  induction l with
  | nil => intro _ _ _ p1 hp1; cases hp1
  | cons q rest ih =>
    intro hpw hpos hchk p1 hp1 hlo hhi p2 hp2 p3 hp3 p4 hp12 hp23 hp34 hlt2 hlt3 heq
    rw [List.pairwise_cons] at hpw
    have hq_le : q ≤ p1 := by
      rw [List.mem_cons] at hp1
      rcases hp1 with rfl | hmem
      · exact le_rfl
      · exact le_of_lt (hpw.1 p1 hmem)
    have hpos_rest : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem q hx)
    have hnot_hi : Nat.blt hi q = false :=
      Bool.eq_false_iff.mpr (fun h => by have := Nat.blt_eq.mp h; omega)
    unfold checkRange at hchk
    simp only [hnot_hi, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hblt : Nat.blt q lo
    · simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hchk2 : checkP2 q rest
      · simp only [hchk2, Bool.false_eq_true, ↓reduceIte] at hchk
      · simp only [hchk2, ↓reduceIte] at hchk
        rw [List.mem_cons] at hp1 hp2 hp3
        rcases hp1 with rfl | hp1_rest
        · rcases hp2 with h2eq | hp2_rest
          · omega
          · rcases hp3 with h3eq | hp3_rest
            · omega
            · exact checkP2_sound p1 rest hpw.2 hpos_rest hchk2 p2 hp2_rest p3 hp3_rest p4 hp23 hp34 hlt2 hlt3 heq
        · rcases hp2 with rfl | hp2_rest
          · omega
          · rcases hp3 with rfl | hp3_rest
            · omega
            · exact ih hpw.2 hpos_rest hchk p1 hp1_rest hlo hhi p2 hp2_rest p3 hp3_rest p4 hp12 hp23 hp34 hlt2 hlt3 heq
    · simp only [hblt, ↓reduceIte] at hchk
      have hq_lt_lo : q < lo := Nat.blt_eq.mp hblt
      rw [List.mem_cons] at hp1 hp2 hp3
      rcases hp1 with rfl | hp1_rest
      · omega
      · rcases hp2 with rfl | hp2_rest
        · omega
        · rcases hp3 with rfl | hp3_rest
          · omega
          · exact ih hpw.2 hpos_rest hchk p1 hp1_rest hlo hhi p2 hp2_rest p3 hp3_rest p4 hp12 hp23 hp34 hlt2 hlt3 heq

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch0 : checkRange 615 631 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch1 : checkRange 632 643 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch2 : checkRange 644 661 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch3 : checkRange 662 673 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch4 : checkRange 674 691 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch5 : checkRange 692 727 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch6 : checkRange 728 733 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch7 : checkRange 734 751 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch8 : checkRange 752 757 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch9 : checkRange 758 787 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch10 : checkRange 788 811 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch11 : checkRange 812 823 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch12 : checkRange 824 853 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch13 : checkRange 854 877 goodPrimes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma batch14 : checkRange 878 883 goodPrimes = true := by decide +kernel

private lemma refute_delta2 {p1 p2 p3 p4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_ge : 615 ≤ p1) (hp1_le : p1 ≤ 883) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1_3 : p1 % 3 = 1) (hp2_3 : p2 % 3 = 1) (hp3_3 : p3 % 3 = 1)
    (hp1_5 : p1 % 5 ≠ 4) (hp2_5 : p2 % 5 ≠ 4) (hp3_5 : p3 % 5 ≠ 4)
    (hp1_11 : p1 % 11 ≠ 10) (hp2_11 : p2 % 11 ≠ 10) (hp3_11 : p3 % 11 ≠ 10)
    (hp1_73 : p1 % 73 ≠ 72) (hp2_73 : p2 % 73 ≠ 72) (hp3_73 : p3 % 73 ≠ 72)
    (hlt2 : S0 * (p1 + 1) * (p2 + 1) < M1 * p1 * p2)
    (hlt3 : S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) < M1 * p1 * p2 * p3)
    (hlt_NB : M1 * p1 * p2 * p3 * p4 < NB)
    (heq : S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = M1 * p1 * p2 * p3 * p4 + 1) : False := by
  have hp1_mem : p1 ∈ goodPrimes := mem_goodPrimes hp1 hp1_ge (by omega) hp1_3 hp1_5 hp1_11 hp1_73
  have hp1_631 : 631 ≤ p1 := by
    have hall : goodPrimes.all (fun x => decide (631 ≤ x)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall p1 hp1_mem)
  have hp2_ub : p2 ≤ 35214 := by
    by_contra h
    have hge : 35215 ≤ p2 := Nat.lt_of_not_ge h
    have h1 : M1 * 631 ≤ M1 * p1 := Nat.mul_le_mul_left M1 hp1_631
    have h2 : M1 * 631 * 35215 ≤ M1 * p1 * p2 := Nat.mul_le_mul h1 hge
    have h3 : M1 * 631 * 35215 * 35217 ≤ M1 * p1 * p2 * p3 := Nat.mul_le_mul h2 (by omega)
    have h4 : M1 * 631 * 35215 * 35217 * 35219 ≤ M1 * p1 * p2 * p3 * p4 := Nat.mul_le_mul h3 (by omega)
    have hbig : NB ≤ M1 * 631 * 35215 * 35217 * 35219 := by norm_num [M1, NB]
    omega
  have hp2_mem : p2 ∈ goodPrimes := mem_goodPrimes hp2 (by omega) hp2_ub hp2_3 hp2_5 hp2_11 hp2_73
  have hp2_643 : 643 ≤ p2 := by
    have hall : goodPrimes.all (fun x => decide (x = 631 ∨ 643 ≤ x)) = true := by decide +kernel
    rcases of_decide_eq_true (List.all_eq_true.mp hall p2 hp2_mem) with h631 | hge
    · omega
    · exact hge
  have hp3_ub : p3 ≤ 35214 := by
    by_contra h
    have hge : 35215 ≤ p3 := Nat.lt_of_not_ge h
    have h1 : M1 * 631 ≤ M1 * p1 := Nat.mul_le_mul_left M1 hp1_631
    have h2 : M1 * 631 * 643 ≤ M1 * p1 * p2 := Nat.mul_le_mul h1 hp2_643
    have h3 : M1 * 631 * 643 * 35215 ≤ M1 * p1 * p2 * p3 := Nat.mul_le_mul h2 hge
    have h4 : M1 * 631 * 643 * 35215 * 35217 ≤ M1 * p1 * p2 * p3 * p4 := Nat.mul_le_mul h3 (by omega)
    have hbig : NB ≤ M1 * 631 * 643 * 35215 * 35217 := by norm_num [M1, NB]
    omega
  have hp3_mem : p3 ∈ goodPrimes := mem_goodPrimes hp3 (by omega) hp3_ub hp3_3 hp3_5 hp3_11 hp3_73
  have hgp_pos : ∀ x ∈ goodPrimes, 0 < x := by
    have hall : goodPrimes.all (fun x => decide (0 < x)) = true := by decide +kernel
    exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hall x hx)
  by_cases h0 : p1 ≤ 631
  · exact checkRange_sound 615 631 goodPrimes goodPrimes_sorted hgp_pos batch0 p1 hp1_mem hp1_ge h0 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
  · by_cases h1 : p1 ≤ 643
    · exact checkRange_sound 632 643 goodPrimes goodPrimes_sorted hgp_pos batch1 p1 hp1_mem (by omega) h1 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
    · by_cases h2 : p1 ≤ 661
      · exact checkRange_sound 644 661 goodPrimes goodPrimes_sorted hgp_pos batch2 p1 hp1_mem (by omega) h2 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
      · by_cases h3 : p1 ≤ 673
        · exact checkRange_sound 662 673 goodPrimes goodPrimes_sorted hgp_pos batch3 p1 hp1_mem (by omega) h3 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
        · by_cases h4 : p1 ≤ 691
          · exact checkRange_sound 674 691 goodPrimes goodPrimes_sorted hgp_pos batch4 p1 hp1_mem (by omega) h4 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
          · by_cases h5 : p1 ≤ 727
            · exact checkRange_sound 692 727 goodPrimes goodPrimes_sorted hgp_pos batch5 p1 hp1_mem (by omega) h5 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
            · by_cases h6 : p1 ≤ 733
              · exact checkRange_sound 728 733 goodPrimes goodPrimes_sorted hgp_pos batch6 p1 hp1_mem (by omega) h6 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
              · by_cases h7 : p1 ≤ 751
                · exact checkRange_sound 734 751 goodPrimes goodPrimes_sorted hgp_pos batch7 p1 hp1_mem (by omega) h7 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
                · by_cases h8 : p1 ≤ 757
                  · exact checkRange_sound 752 757 goodPrimes goodPrimes_sorted hgp_pos batch8 p1 hp1_mem (by omega) h8 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
                  · by_cases h9 : p1 ≤ 787
                    · exact checkRange_sound 758 787 goodPrimes goodPrimes_sorted hgp_pos batch9 p1 hp1_mem (by omega) h9 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
                    · by_cases h10 : p1 ≤ 811
                      · exact checkRange_sound 788 811 goodPrimes goodPrimes_sorted hgp_pos batch10 p1 hp1_mem (by omega) h10 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
                      · by_cases h11 : p1 ≤ 823
                        · exact checkRange_sound 812 823 goodPrimes goodPrimes_sorted hgp_pos batch11 p1 hp1_mem (by omega) h11 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
                        · by_cases h12 : p1 ≤ 853
                          · exact checkRange_sound 824 853 goodPrimes goodPrimes_sorted hgp_pos batch12 p1 hp1_mem (by omega) h12 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
                          · by_cases h13 : p1 ≤ 877
                            · exact checkRange_sound 854 877 goodPrimes goodPrimes_sorted hgp_pos batch13 p1 hp1_mem (by omega) h13 p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq
                            · exact checkRange_sound 878 883 goodPrimes goodPrimes_sorted hgp_pos batch14 p1 hp1_mem (by omega) hp1_le p2 hp2_mem p3 hp3_mem p4 hp12 hp23 hp34 hlt2 hlt3 heq

private lemma mod3_delta22 {p1 p2 p3 p4 : ℕ}
    (h1 : p1 % 3 = 1) (h2 : p2 % 3 = 1) (h3 : p3 % 3 = 1) (h4 : p4 % 3 = 1)
    (heq : 2 * S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (M1 * p1 * p2 * p3 * p4) + 22) : False := by
  have hm1 : (p1 + 1) % 3 = 2 := by omega
  have hm2 : (p2 + 1) % 3 = 2 := by omega
  have hm3 : (p3 + 1) % 3 = 2 := by omega
  have hm4 : (p4 + 1) % 3 = 2 := by omega
  have hS : (2 * S0) % 3 = 2 := by norm_num [S0]
  have ha1 : (2 * S0 * (p1 + 1)) % 3 = 1 := by rw [Nat.mul_mod, hS, hm1]
  have ha2 : (2 * S0 * (p1 + 1) * (p2 + 1)) % 3 = 2 := by rw [Nat.mul_mod, ha1, hm2]
  have ha3 : (2 * S0 * (p1 + 1) * (p2 + 1) * (p3 + 1)) % 3 = 1 := by rw [Nat.mul_mod, ha2, hm3]
  have hl : (2 * S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3 = 2 := by rw [Nat.mul_mod, ha3, hm4]
  have hr : (2 * (M1 * p1 * p2 * p3 * p4) + 22) % 3 = 1 := by
    have h3M1 : 3 ∣ M1 := ⟨662475, by norm_num [M1]⟩
    rcases h3M1 with ⟨k, hk⟩
    have hdiv : 2 * (M1 * p1 * p2 * p3 * p4) + 22 = 3 * (2 * k * p1 * p2 * p3 * p4 + 7) + 1 := by
      rw [hk]; ring
    rw [hdiv, Nat.add_mod, Nat.mul_mod_right]
  rw [heq, hr] at hl
  exact absurd hl (by decide)

private lemma coprime_prime_pow_of_lt {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ e) q :=
  ((Nat.coprime_primes hp hq).mpr (by omega)).pow_left e

private lemma p_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp_ge : 615 ≤ p) (hndvd : ¬ (3 ∣ p + 1)) :
    p % 3 = 1 := by
  have hne0 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hne2 : p % 3 ≠ 2 := by
    intro h2
    apply hndvd
    exact Nat.dvd_of_mod_eq_zero (by omega)
  omega


private lemma sigmaPE_ge_quad (p e : ℕ) (he : 2 ≤ e) :
    (p ^ 2 + p + 1) * p ^ e ≤ sigmaPE p e * p ^ 2 := by
  have heq : e = 2 + (e - 2) := by omega
  rw [heq]
  induction (e - 2) with
  | zero =>
    have hs2 : sigmaPE p 2 = p ^ 2 + p + 1 := by
      rw [sigmaPE_succ, sigmaPE_succ, sigmaPE_zero]; ring
    rw [add_zero, hs2, mul_comm]
  | succ k ih =>
    rw [← add_assoc, pow_succ p (2 + k), sigmaPE_succ]
    have hmul : ((p ^ 2 + p + 1) * p ^ (2 + k)) * p ≤ (sigmaPE p (2 + k) * p ^ 2) * p :=
      Nat.mul_le_mul_right p ih
    have h1 : (p ^ 2 + p + 1) * (p ^ (2 + k) * p) = ((p ^ 2 + p + 1) * p ^ (2 + k)) * p := by ring
    have h2 : (sigmaPE p (2 + k) * p + 1) * p ^ 2 = (sigmaPE p (2 + k) * p ^ 2) * p + p ^ 2 := by ring
    rw [h1, h2]
    exact le_trans hmul (Nat.le_add_right _ _)

private lemma pow_le_sigmaPE (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE_zero]
  | succ k ih =>
    rw [pow_succ, sigmaPE_succ]
    have hmul : p ^ k * p ≤ sigmaPE p k * p := Nat.mul_le_mul_right p ih
    exact le_trans hmul (Nat.le_add_right _ 1)

private lemma quad_mono_bound {B p : ℕ} (_hp : 0 < p) (hle : p ≤ B) :
    (B ^ 2 + B + 1) * p ^ 2 ≤ B ^ 2 * (p ^ 2 + p + 1) := by
  have hB : B = p + (B - p) := (Nat.add_sub_cancel' hle).symm
  rw [hB]
  ring_nf
  nlinarith

private lemma p2_ge_985_of_lt {p2 : ℕ} (hp2 : 617 ≤ p2)
    (hlt : S0 * 884 * (p2 ^ 2 + p2 + 1) < M1 * 883 * p2 ^ 2) : 985 ≤ p2 := by
  by_contra h
  have hp2_le : p2 ≤ 984 := by omega
  norm_num [S0, M1] at hlt
  nlinarith only [hp2, hp2_le, hlt]


set_option maxHeartbeats 1200000 in
private lemma refute_main {b c p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (_hp1_odd : Odd p1) (_hp2_odd : Odd p2) (_hp3_odd : Odd p3) (_hp4_odd : Odd p4)
    (hp1_ge : 615 ≤ p1) (hp1_le : p1 ≤ 883) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn_lt : 3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < NB)
    (hweird : (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird)
    (hdef : ∀ d ∈ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors,
      d.Deficient) : False := by
  set n := 3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 with hn_def
  have h3p : Nat.Prime 3 := by norm_num
  have h5p : Nat.Prime 5 := by norm_num
  have h11p : Nat.Prime 11 := by norm_num
  have h73p : Nat.Prime 73 := by norm_num
  have hp2_ge : 617 ≤ p2 := by omega
  have hp3_ge : 619 ≤ p3 := by omega
  have hp4_ge : 621 ≤ p4 := by omega
  have h11_ge : 11 ^ 2 ≤ 11 ^ b := Nat.pow_le_pow_right (by decide) hb
  have h73_ge : 73 ≤ 73 ^ c := by
    calc 73 = 73 ^ 1 := (pow_one 73).symm
      _ ≤ 73 ^ c := Nat.pow_le_pow_right (by decide) hc
  have hp1_pow : p1 ≤ p1 ^ e1 := by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ e1 := Nat.pow_le_pow_right (by omega) he1
  have hp2_pow : p2 ≤ p2 ^ e2 := by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ e2 := Nat.pow_le_pow_right (by omega) he2
  have hp3_pow : p3 ≤ p3 ^ e3 := by
    calc p3 = p3 ^ 1 := (pow_one p3).symm
      _ ≤ p3 ^ e3 := Nat.pow_le_pow_right (by omega) he3
  have hp4_pow : p4 ≤ p4 ^ e4 := by
    calc p4 = p4 ^ 1 := (pow_one p4).symm
      _ ≤ p4 ^ e4 := Nat.pow_le_pow_right (by omega) he4
  have hM1_le : M1 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c := by
    have h1 : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ b := Nat.mul_le_mul_left _ h11_ge
    have h2 : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 73 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c := Nat.mul_le_mul h1 h73_ge
    exact le_trans (by norm_num [M1]) h2
  have hb_le : b ≤ 5 := by
    by_contra h
    have hb6 : 6 ≤ b := Nat.lt_of_not_ge h
    have h11_6 : 11 ^ 6 ≤ 11 ^ b := Nat.pow_le_pow_right (by decide) hb6
    have h0 : 3 ^ 2 * 5 ^ 2 * 11 ^ 6 * 73 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h11_6) h73_ge
    have h1 : 3 ^ 2 * 5 ^ 2 * 11 ^ 6 * 73 * 615 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 := Nat.mul_le_mul h0 (by omega)
    have h2' : 3 ^ 2 * 5 ^ 2 * 11 ^ 6 * 73 * 615 * 617 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 := Nat.mul_le_mul h1 (by omega)
    have h3 : 3 ^ 2 * 5 ^ 2 * 11 ^ 6 * 73 * 615 * 617 * 619 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := Nat.mul_le_mul h2' (by omega)
    have h4 : 3 ^ 2 * 5 ^ 2 * 11 ^ 6 * 73 * 615 * 617 * 619 * 621 ≤ n := Nat.mul_le_mul h3 (by omega)
    have hbig : NB ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 6 * 73 * 615 * 617 * 619 * 621 := by norm_num [NB]
    omega
  have hc_le : c ≤ 3 := by
    by_contra h
    have hc4 : 4 ≤ c := Nat.lt_of_not_ge h
    have h73_4 : 73 ^ 4 ≤ 73 ^ c := Nat.pow_le_pow_right (by decide) hc4
    have h0 : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 73 ^ 4 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h11_ge) h73_4
    have h1 : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 73 ^ 4 * 615 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 := Nat.mul_le_mul h0 (by omega)
    have h2' : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 73 ^ 4 * 615 * 617 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 := Nat.mul_le_mul h1 (by omega)
    have h3 : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 73 ^ 4 * 615 * 617 * 619 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := Nat.mul_le_mul h2' (by omega)
    have h4 : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 73 ^ 4 * 615 * 617 * 619 * 621 ≤ n := Nat.mul_le_mul h3 (by omega)
    have hbig : NB ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 73 ^ 4 * 615 * 617 * 619 * 621 := by norm_num [NB]
    omega
  have hM_b_cop_73 : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ b) 73 :=
    ((coprime_prime_pow_of_lt h3p h73p (by decide)).mul_left
      (coprime_prime_pow_of_lt h5p h73p (by decide))).mul_left
      (coprime_prime_pow_of_lt h11p h73p (by decide))
  have hM_c_cop_p1 : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) p1 :=
    (((coprime_prime_pow_of_lt h3p hp1 (by omega)).mul_left
      (coprime_prime_pow_of_lt h5p hp1 (by omega))).mul_left
      (coprime_prime_pow_of_lt h11p hp1 (by omega))).mul_left
      (coprime_prime_pow_of_lt h73p hp1 (by omega))
  have hM_1_cop_p2 : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1) p2 :=
    ((((coprime_prime_pow_of_lt h3p hp2 (by omega)).mul_left
      (coprime_prime_pow_of_lt h5p hp2 (by omega))).mul_left
      (coprime_prime_pow_of_lt h11p hp2 (by omega))).mul_left
      (coprime_prime_pow_of_lt h73p hp2 (by omega))).mul_left
      (coprime_prime_pow_of_lt hp1 hp2 (by omega))
  have hM_2_cop_p3 : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1 * p2 ^ e2) p3 :=
    (((((coprime_prime_pow_of_lt h3p hp3 (by omega)).mul_left
      (coprime_prime_pow_of_lt h5p hp3 (by omega))).mul_left
      (coprime_prime_pow_of_lt h11p hp3 (by omega))).mul_left
      (coprime_prime_pow_of_lt h73p hp3 (by omega))).mul_left
      (coprime_prime_pow_of_lt hp1 hp3 (by omega))).mul_left
      (coprime_prime_pow_of_lt hp2 hp3 (by omega))
  have hM_3_cop_p4 : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) p4 :=
    ((((((coprime_prime_pow_of_lt h3p hp4 (by omega)).mul_left
      (coprime_prime_pow_of_lt h5p hp4 (by omega))).mul_left
      (coprime_prime_pow_of_lt h11p hp4 (by omega))).mul_left
      (coprime_prime_pow_of_lt h73p hp4 (by omega))).mul_left
      (coprime_prime_pow_of_lt hp1 hp4 (by omega))).mul_left
      (coprime_prime_pow_of_lt hp2 hp4 (by omega))).mul_left
      (coprime_prime_pow_of_lt hp3 hp4 (by omega))
  have hsig_p2 : ∑ x ∈ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1 * p2 ^ e2).divisors, x =
      13 * 31 * sigmaPE 11 b * sigmaPE 73 c * sigmaPE p1 e1 * sigmaPE p2 e2 := by
    have hcop35 : Nat.Coprime (3 ^ 2) (5 ^ 2) := by decide
    have hcop35_11 : Nat.Coprime (3 ^ 2 * 5 ^ 2) (11 ^ b) :=
      ((coprime_prime_pow_of_lt h3p h11p (by decide)).mul_left
        (coprime_prime_pow_of_lt h5p h11p (by decide))).pow_right b
    rw [sum_divisors_mul_coprime (hM_1_cop_p2.pow_right e2),
        sum_divisors_mul_coprime (hM_c_cop_p1.pow_right e1),
        sum_divisors_mul_coprime (hM_b_cop_73.pow_right c),
        sum_divisors_mul_coprime hcop35_11,
        sum_divisors_mul_coprime hcop35,
        sum_divisors_prime_pow_eq 3 2 h3p,
        sum_divisors_prime_pow_eq 5 2 h5p,
        sum_divisors_prime_pow_eq 11 b h11p,
        sum_divisors_prime_pow_eq 73 c h73p,
        sum_divisors_prime_pow_eq p1 e1 hp1,
        sum_divisors_prime_pow_eq p2 e2 hp2]
    have h13 : sigmaPE 3 2 = 13 := by decide
    have h31 : sigmaPE 5 2 = 31 := by decide
    rw [h13, h31]
  have hsig_p3 : ∑ x ∈ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3).divisors, x =
      13 * 31 * sigmaPE 11 b * sigmaPE 73 c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 := by
    rw [sum_divisors_mul_coprime (hM_2_cop_p3.pow_right e3), hsig_p2,
        sum_divisors_prime_pow_eq p3 e3 hp3]
  have hsig_n : ∑ x ∈ n.divisors, x =
      13 * 31 * sigmaPE 11 b * sigmaPE 73 c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 := by
    rw [hn_def, sum_divisors_mul_coprime (hM_3_cop_p4.pow_right e4), hsig_p3,
        sum_divisors_prime_pow_eq p4 e4 hp4]
  have hn_pos : 0 < n := by
    have h1 : M1 * 615 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 := Nat.mul_le_mul hM1_le (by omega)
    have h2' : M1 * 615 * 617 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 := Nat.mul_le_mul h1 (by omega)
    have h3 : M1 * 615 * 617 * 619 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := Nat.mul_le_mul h2' (by omega)
    have h4 : M1 * 615 * 617 * 619 * 621 ≤ n := Nat.mul_le_mul h3 (by omega)
    have hpos : 0 < M1 * 615 * 617 * 619 * 621 := by norm_num [M1]
    omega
  have hAb : 2 * n < ∑ x ∈ n.divisors, x := by
    have hab := hweird.1
    unfold Nat.Abundant at hab
    have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  set Δ := (∑ x ∈ n.divisors, x) - 2 * n
  have hΔ_eq : Δ + 2 * n = ∑ x ∈ n.divisors, x := by omega
  have hΔ_pos : 0 < Δ := by omega
  have hΔ_lt : 50 * Δ < n := by
    have h11u : sigmaPE 11 b * 10 < 11 * 11 ^ b := sigmaPE_mul_sub_lt 11 b (by decide)
    have h73u : sigmaPE 73 c * 72 < 73 * 73 ^ c := sigmaPE_mul_sub_lt 73 c (by decide)
    have hp1u : sigmaPE p1 e1 * 614 < 615 * p1 ^ e1 :=
      sigmaPE_mul_sub_lt_of_le (b := 615) (by decide) hp1_ge e1
    have hp2u : sigmaPE p2 e2 * 616 < 617 * p2 ^ e2 :=
      sigmaPE_mul_sub_lt_of_le (b := 617) (by decide) hp2_ge e2
    have hp3u : sigmaPE p3 e3 * 618 < 619 * p3 ^ e3 :=
      sigmaPE_mul_sub_lt_of_le (b := 619) (by decide) hp3_ge e3
    have hp4u : sigmaPE p4 e4 * 620 < 621 * p4 ^ e4 :=
      sigmaPE_mul_sub_lt_of_le (b := 621) (by decide) hp4_ge e4
    have hmul : (sigmaPE 11 b * 10) * (sigmaPE 73 c * 72) *
        (sigmaPE p1 e1 * 614) * (sigmaPE p2 e2 * 616) * (sigmaPE p3 e3 * 618) * (sigmaPE p4 e4 * 620) <
        (11 * 11 ^ b) * (73 * 73 ^ c) *
        (615 * p1 ^ e1) * (617 * p2 ^ e2) * (619 * p3 ^ e3) * (621 * p4 ^ e4) := by
      gcongr
    have hconst : 50 * (13 * 31 * 11 * 73 * 615 * 617 * 619 * 621) ≤
        101 * (9 * 25 * 10 * 72 * 614 * 616 * 618 * 620) := by norm_num
    have hfin : (50 * ∑ x ∈ n.divisors, x) * (9 * 25 * 10 * 72 * 614 * 616 * 618 * 620) <
        (101 * n) * (9 * 25 * 10 * 72 * 614 * 616 * 618 * 620) := by
      rw [hsig_n]
      calc (50 * (13 * 31 * sigmaPE 11 b * sigmaPE 73 c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)) *
            (9 * 25 * 10 * 72 * 614 * 616 * 618 * 620)
          = 50 * 13 * 31 * 9 * 25 * ((sigmaPE 11 b * 10) * (sigmaPE 73 c * 72) *
              (sigmaPE p1 e1 * 614) * (sigmaPE p2 e2 * 616) * (sigmaPE p3 e3 * 618) * (sigmaPE p4 e4 * 620)) := by ring
        _ < 50 * 13 * 31 * 9 * 25 * ((11 * 11 ^ b) * (73 * 73 ^ c) *
              (615 * p1 ^ e1) * (617 * p2 ^ e2) * (619 * p3 ^ e3) * (621 * p4 ^ e4)) :=
            Nat.mul_lt_mul_of_pos_left hmul (by decide)
        _ = (50 * (13 * 31 * 11 * 73 * 615 * 617 * 619 * 621)) * n := by rw [hn_def]; ring
        _ ≤ (101 * (9 * 25 * 10 * 72 * 614 * 616 * 618 * 620)) * n := Nat.mul_le_mul_right n hconst
        _ = (101 * n) * (9 * 25 * 10 * 72 * 614 * 616 * 618 * 620) := by ring
    have hlt := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hcov_b := covers_base_b hb
  set U_b := U0 * 11 ^ (b - 2)
  have hU_b_ge : 26351 ≤ U_b := Nat.le_mul_of_pos_right 26351 (pow_pos (by decide) _)
  have hM_b_ne : 3 ^ 2 * 5 ^ 2 * 11 ^ b ≠ 0 := by positivity
  have hcov_c := covers_mul_coprime_prime_pow hM_b_ne h73p hM_b_cop_73 hcov_b (by omega) c
  set U_c := U_b * 73 ^ c
  have hU_c_ge : 1923623 ≤ U_c :=
    le_trans (by norm_num) (Nat.mul_le_mul hU_b_ge h73_ge)
  have hp1_ub : p1 ≤ 4736 := by omega
  have hM_c_ne : 3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c ≠ 0 := by positivity
  have hcov_1 := covers_mul_coprime_prime_pow hM_c_ne hp1 hM_c_cop_p1 hcov_c (by omega) e1
  set U_1 := U_c * p1 ^ e1
  have hU_1_ge : 1183028145 ≤ U_1 :=
    le_trans (by norm_num) (Nat.mul_le_mul hU_c_ge (by omega : 615 ≤ p1 ^ e1))
  have hp2_ub : p2 ≤ 9354 := by
    by_contra h
    have hge : 9355 ≤ p2 := Nat.lt_of_not_ge h
    have h1 : M1 * 615 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 := Nat.mul_le_mul hM1_le (by omega)
    have h2 : M1 * 615 * 9355 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 := Nat.mul_le_mul h1 (by omega)
    have h3 : M1 * 615 * 9355 * 9357 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := Nat.mul_le_mul h2 (by omega)
    have h4 : M1 * 615 * 9355 * 9357 * 9359 ≤ n := Nat.mul_le_mul h3 (by omega)
    have hbig : NB ≤ M1 * 615 * 9355 * 9357 * 9359 := by norm_num [M1, NB]
    omega
  have hM_1_ne : 3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1 ≠ 0 := by positivity
  have hcov_2 := covers_mul_coprime_prime_pow hM_1_ne hp2 hM_1_cop_p2 hcov_1 (by omega) e2
  set U_2 := U_1 * p2 ^ e2
  have hU_2_ge : 729928365465 ≤ U_2 :=
    le_trans (by norm_num) (Nat.mul_le_mul hU_1_ge (by omega : 617 ≤ p2 ^ e2))
  have hp3_ub : p3 ≤ 36499 := by
    by_contra h
    have hge : 36500 ≤ p3 := Nat.lt_of_not_ge h
    have h1 : M1 * 615 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 := Nat.mul_le_mul hM1_le (by omega)
    have h2 : M1 * 615 * 617 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 := Nat.mul_le_mul h1 (by omega)
    have h3 : M1 * 615 * 617 * 36500 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := Nat.mul_le_mul h2 (by omega)
    have h4 : M1 * 615 * 617 * 36500 * 36502 ≤ n := Nat.mul_le_mul h3 (by omega)
    have hbig : NB ≤ M1 * 615 * 617 * 36500 * 36502 := by norm_num [M1, NB]
    omega
  have hM_2_ne : 3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1 * p2 ^ e2 ≠ 0 := by positivity
  have hcov_3 := covers_mul_coprime_prime_pow hM_2_ne hp3 hM_2_cop_p3 hcov_2 (by omega) e3
  set U_3 := U_2 * p3 ^ e3
  have hU_3_ge : 451825658222835 ≤ U_3 :=
    le_trans (by norm_num) (Nat.mul_le_mul hU_2_ge (by omega : 619 ≤ p3 ^ e3))
  have hp4_ub : p4 ≤ 2149999 := by
    by_contra h
    have hge : 2150000 ≤ p4 := Nat.lt_of_not_ge h
    have h1 : M1 * 615 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 := Nat.mul_le_mul hM1_le (by omega)
    have h2 : M1 * 615 * 617 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 := Nat.mul_le_mul h1 (by omega)
    have h3 : M1 * 615 * 617 * 619 ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := Nat.mul_le_mul h2 (by omega)
    have h4 : M1 * 615 * 617 * 619 * 2150000 ≤ n := Nat.mul_le_mul h3 (by omega)
    have hbig : NB ≤ M1 * 615 * 617 * 619 * 2150000 := by norm_num [M1, NB]
    omega
  have hM_3_ne : 3 ^ 2 * 5 ^ 2 * 11 ^ b * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 ≠ 0 := by positivity
  have hcov_n : Covers n.divisors 23 (U_3 * p4 ^ e4) :=
    covers_mul_coprime_prime_pow hM_3_ne hp4 hM_3_cop_p4 hcov_3 (by omega) e4
  have hU_n_rel : M0 * (U_3 * p4 ^ e4) = U0 * n := by
    have hb' : 2 + (b - 2) = b := by omega
    calc M0 * (U_3 * p4 ^ e4)
        = (3 ^ 2 * 5 ^ 2 * 11 ^ 2) * (U0 * 11 ^ (b - 2) * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
          norm_num [M0, U_3, U_2, U_1, U_c, U_b]
      _ = U0 * (3 ^ 2 * 5 ^ 2 * (11 ^ 2 * 11 ^ (b - 2)) * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by ring
      _ = U0 * (3 ^ 2 * 5 ^ 2 * 11 ^ (2 + (b - 2)) * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by rw [← pow_add]
      _ = U0 * n := by rw [hb', hn_def]
  have hΔ_le_Un : Δ ≤ U_3 * p4 ^ e4 := by
    have h1 : 50 * M0 * Δ < 50 * M0 * (U_3 * p4 ^ e4) := by
      calc 50 * M0 * Δ = M0 * (50 * Δ) := by ring
        _ < M0 * n := Nat.mul_lt_mul_of_pos_left hΔ_lt (by norm_num [M0])
        _ ≤ (50 * U0) * n := Nat.mul_le_mul_right n (by norm_num [M0, U0])
        _ = 50 * (U0 * n) := by ring
        _ = 50 * (M0 * (U_3 * p4 ^ e4)) := by rw [← hU_n_rel]
        _ = 50 * M0 * (U_3 * p4 ^ e4) := by ring
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
  have hnot_sub : ∀ s ⊆ n.divisors, ∑ i ∈ s, i = Δ → False := by
    intro s hs hsum
    have hs_prop : s ⊆ n.properDivisors := by
      intro x hx
      have hxn := hs hx
      rw [Nat.mem_divisors] at hxn
      rw [Nat.mem_properDivisors]
      refine ⟨hxn.1, ?_⟩
      have hx_le : x ≤ ∑ i ∈ s, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hx
      omega
    exact hweird.2 (pseudoperfect_of_complement hn_pos s hs_prop (by rw [hsum]; exact hΔ_eq))
  have hΔ_le_22 : Δ ≤ 22 := by
    by_contra h
    have h23 : 23 ≤ Δ := Nat.lt_of_not_ge h
    rcases hcov_n Δ h23 hΔ_le_Un with ⟨s, hs, hsum⟩
    exact hnot_sub s hs hsum
  have hM0_dvd_n : M0 ∣ n := by
    have hb' : 2 + (b - 2) = b := by omega
    refine ⟨11 ^ (b - 2) * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, ?_⟩
    calc n = 3 ^ 2 * 5 ^ 2 * 11 ^ (2 + (b - 2)) * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by rw [hb', hn_def]
      _ = (3 ^ 2 * 5 ^ 2 * 11 ^ 2) * (11 ^ (b - 2) * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by rw [pow_add]; ring
      _ = M0 * (11 ^ (b - 2) * 73 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by norm_num [M0]
  have hm0_mult3_cover : ∀ m, 3 ∣ m → 0 < m → m ≤ 22 → ∃ s ⊆ M0.divisors, ∑ i ∈ s, i = m := by
    intro m h3m hm0 hm22
    have hm_cases : m = 3 ∨ m = 6 ∨ m = 9 ∨ m = 12 ∨ m = 15 ∨ m = 18 ∨ m = 21 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨{3}, ?_, by decide⟩
      intro x hx; simp at hx; subst hx; exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
    · refine ⟨{1, 5}, ?_, by decide⟩
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
    · refine ⟨{9}, ?_, by decide⟩
      intro x hx; simp at hx; subst hx; exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
    · refine ⟨{1, 11}, ?_, by decide⟩
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
    · refine ⟨{15}, ?_, by decide⟩
      intro x hx; simp at hx; subst hx; exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
    · refine ⟨{3, 15}, ?_, by decide⟩
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
    · refine ⟨{1, 5, 15}, ?_, by decide⟩
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
  have h3_ndvd_sig : ¬ (3 ∣ ∑ x ∈ n.divisors, x) := by
    intro h3s
    have h3n : 3 ∣ n := dvd_trans ⟨9075, by norm_num [M0]⟩ hM0_dvd_n
    have h3Δ : 3 ∣ Δ := (Nat.dvd_add_left (dvd_mul_of_dvd_right h3n 2)).mp (hΔ_eq.symm ▸ h3s)
    obtain ⟨s, hs, hsum⟩ := hm0_mult3_cover Δ h3Δ hΔ_pos hΔ_le_22
    exact hnot_sub s (Finset.Subset.trans hs (divisors_subset_of_dvd hM0_dvd_n (by omega))) hsum
  have hc_ne2 : c ≠ 2 := by
    intro hc2
    subst hc2
    apply h3_ndvd_sig
    rw [hsig_n]
    have h3_73 : 3 ∣ sigmaPE 73 2 := ⟨1801, by norm_num [sigmaPE, Finset.sum_range_succ]⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3_73 _) _) _) _) _
  have h2_dvd_sig73 : 2 ∣ sigmaPE 73 c := by
    have hc_cases : c = 1 ∨ c = 3 := by omega
    rcases hc_cases with rfl | rfl
    · exact ⟨37, by norm_num [sigmaPE, Finset.sum_range_succ]⟩
    · exact ⟨197210, by norm_num [sigmaPE, Finset.sum_range_succ]⟩
  have h2_dvd_sig : 2 ∣ ∑ x ∈ n.divisors, x := by
    rw [hsig_n]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h2_dvd_sig73 _) _) _) _) _
  have hΔ_even : Even Δ := by
    rw [Nat.even_iff]
    rcases h2_dvd_sig with ⟨k, hk⟩
    omega
  have hΔ_2_or_22 : Δ = 2 ∨ Δ = 22 := by
    by_contra h
    have h4 : 4 ≤ Δ := by rcases hΔ_even with ⟨r, hr⟩; omega
    have h20 : Δ ≤ 20 := by rcases hΔ_even with ⟨r, hr⟩; omega
    rcases m0_small_evens_cover Δ hΔ_even h4 h20 with ⟨s, hs, hsum⟩
    exact hnot_sub s (Finset.Subset.trans hs (divisors_subset_of_dvd hM0_dvd_n (by omega))) hsum
  have h5_ndvd_sig : ¬ (5 ∣ ∑ x ∈ n.divisors, x) := by
    intro h5s
    have h5n : 5 ∣ n := dvd_trans ⟨5445, by norm_num [M0]⟩ hM0_dvd_n
    have h5Δ : 5 ∣ Δ := (Nat.dvd_add_left (dvd_mul_of_dvd_right h5n 2)).mp (hΔ_eq.symm ▸ h5s)
    rcases hΔ_2_or_22 with h | h <;> rw [h] at h5Δ <;> omega
  have hb_eq : b = 2 := by
    have hb_cases : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases hb_cases with rfl | rfl | rfl | rfl
    · rfl
    · exfalso; apply h3_ndvd_sig; rw [hsig_n]
      have h3_11 : 3 ∣ sigmaPE 11 3 := ⟨488, by norm_num [sigmaPE, Finset.sum_range_succ]⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3_11 _) _) _) _) _) _
    · exfalso; apply h5_ndvd_sig; rw [hsig_n]
      have h5_11 : 5 ∣ sigmaPE 11 4 := ⟨3221, by norm_num [sigmaPE, Finset.sum_range_succ]⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5_11 _) _) _) _) _) _
    · exfalso; apply h3_ndvd_sig; rw [hsig_n]
      have h3_11 : 3 ∣ sigmaPE 11 5 := ⟨59052, by norm_num [sigmaPE, Finset.sum_range_succ]⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3_11 _) _) _) _) _) _
  have hc_eq : c = 1 := by
    have hc_cases : c = 1 ∨ c = 3 := by omega
    rcases hc_cases with rfl | rfl
    · rfl
    · exfalso; apply h5_ndvd_sig; rw [hsig_n]
      have h5_73 : 5 ∣ sigmaPE 73 3 := ⟨78884, by norm_num [sigmaPE, Finset.sum_range_succ]⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5_73 _) _) _) _) _
  subst hb_eq; subst hc_eq
  have h13_31_133_74 : 13 * 31 * sigmaPE 11 2 * sigmaPE 73 1 = 2 * S0 := by
    norm_num [sigmaPE, Finset.sum_range_succ, S0]
  have hn_M1 : n = M1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    rw [hn_def]; norm_num [M1]
  have hsig_p2_S0 : ∑ x ∈ (M1 * p1 ^ e1 * p2 ^ e2).divisors, x = 2 * S0 * sigmaPE p1 e1 * sigmaPE p2 e2 := by
    have heq_m : M1 * p1 ^ e1 * p2 ^ e2 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 73 ^ 1 * p1 ^ e1 * p2 ^ e2 := by
      norm_num [M1]
    rw [heq_m, hsig_p2, show 13 * 31 * sigmaPE 11 2 * sigmaPE 73 1 = 2 * S0 by exact h13_31_133_74]
  have hsig_p3_S0 : ∑ x ∈ (M1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3).divisors, x =
      2 * S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 := by
    have heq_m : M1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 =
        3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 73 ^ 1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
      norm_num [M1]
    rw [heq_m, hsig_p3, show 13 * 31 * sigmaPE 11 2 * sigmaPE 73 1 = 2 * S0 by exact h13_31_133_74]
  have hlt2_gen : S0 * sigmaPE p1 e1 * sigmaPE p2 e2 < M1 * p1 ^ e1 * p2 ^ e2 := by
    have hmem : M1 * p1 ^ e1 * p2 ^ e2 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_M1]
      refine ⟨⟨p3 ^ e3 * p4 ^ e4, by ring⟩, ?_⟩
      have hpos : 0 < M1 * p1 ^ e1 * p2 ^ e2 := by positivity
      have hp3_1 : 1 < p3 ^ e3 := lt_of_lt_of_le (by decide : 1 < 619) (le_trans hp3_ge hp3_pow)
      have hp4_1 : 1 < p4 ^ e4 := lt_of_lt_of_le (by decide : 1 < 621) (le_trans hp4_ge hp4_pow)
      have hgt1 : 1 < p3 ^ e3 * p4 ^ e4 := by nlinarith only [hp3_1, hp4_1]
      simpa [mul_assoc] using lt_mul_of_one_lt_right hpos hgt1
    have hdef2 := hdef (M1 * p1 ^ e1 * p2 ^ e2) hmem
    unfold Nat.Deficient at hdef2
    have hsum2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := M1 * p1 ^ e1 * p2 ^ e2)
    rw [hsig_p2_S0] at hsum2
    have h2mul : 2 * S0 * sigmaPE p1 e1 * sigmaPE p2 e2 = 2 * (S0 * sigmaPE p1 e1 * sigmaPE p2 e2) := by ring
    omega
  have hlt3_gen : S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 < M1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
    have hmem : M1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_M1]
      refine ⟨⟨p4 ^ e4, rfl⟩, ?_⟩
      have hpos : 0 < M1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by positivity
      have hp4_1 : 1 < p4 ^ e4 := lt_of_lt_of_le (by decide : 1 < 621) (le_trans hp4_ge hp4_pow)
      exact lt_mul_of_one_lt_right hpos hp4_1
    have hdef3 := hdef (M1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) hmem
    unfold Nat.Deficient at hdef3
    have hsum3 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := M1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)
    rw [hsig_p3_S0] at hsum3
    have h2mul : 2 * S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 =
        2 * (S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) := by ring
    omega
  have he1_eq : e1 = 1 := by
    by_contra h
    have he1_2 : 2 ≤ e1 := by omega
    have hp1_sq : 615 ^ 2 ≤ p1 ^ e1 :=
      le_trans (Nat.pow_le_pow_left hp1_ge 2) (Nat.pow_le_pow_right hp1.pos he1_2)
    have he2_eq' : e2 = 1 := by
      by_contra h2'
      have he2_2 : 2 ≤ e2 := by omega
      have hp2_sq : 617 ^ 2 ≤ p2 ^ e2 :=
        le_trans (Nat.pow_le_pow_left hp2_ge 2) (Nat.pow_le_pow_right hp2.pos he2_2)
      have h1 : M1 * 615 ^ 2 * 617 ^ 2 * 619 * 621 ≤ n := by
        rw [hn_M1]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp1_sq) hp2_sq)
          (le_trans hp3_ge hp3_pow)) (le_trans hp4_ge hp4_pow)
      have hbig : NB ≤ M1 * 615 ^ 2 * 617 ^ 2 * 619 * 621 := by norm_num [M1, NB]
      omega
    subst he2_eq'
    have hsig1 := sigmaPE_ge_quad p1 e1 he1_2
    have hsig2_eq : sigmaPE p2 1 = p2 + 1 := sigmaPE_one p2
    have hineq_p1 : S0 * (p1 ^ 2 + p1 + 1) * (p2 + 1) < M1 * p1 ^ 2 * p2 := by
      have hmul : (S0 * (p1 ^ 2 + p1 + 1) * (p2 + 1)) * p1 ^ e1 < (M1 * p1 ^ 2 * p2) * p1 ^ e1 := by
        calc (S0 * (p1 ^ 2 + p1 + 1) * (p2 + 1)) * p1 ^ e1
            = S0 * ((p1 ^ 2 + p1 + 1) * p1 ^ e1) * (p2 + 1) := by ring
          _ ≤ S0 * (sigmaPE p1 e1 * p1 ^ 2) * sigmaPE p2 1 := by
              rw [hsig2_eq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left S0 hsig1)
          _ = (S0 * sigmaPE p1 e1 * sigmaPE p2 1) * p1 ^ 2 := by ring
          _ < (M1 * p1 ^ e1 * p2 ^ 1) * p1 ^ 2 := Nat.mul_lt_mul_of_pos_right hlt2_gen (by positivity)
          _ = (M1 * p1 ^ 2 * p2) * p1 ^ e1 := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    by_cases hp1_750 : p1 ≤ 750
    · have hmono : (750 ^ 2 + 750 + 1) * p1 ^ 2 ≤ 750 ^ 2 * (p1 ^ 2 + p1 + 1) :=
        quad_mono_bound hp1.pos hp1_750
      have h750 : S0 * (750 ^ 2 + 750 + 1) * (p2 + 1) < M1 * 750 ^ 2 * p2 := by
        have hmul : (S0 * (750 ^ 2 + 750 + 1) * (p2 + 1)) * p1 ^ 2 < (M1 * 750 ^ 2 * p2) * p1 ^ 2 := by
          calc (S0 * (750 ^ 2 + 750 + 1) * (p2 + 1)) * p1 ^ 2
              = S0 * ((750 ^ 2 + 750 + 1) * p1 ^ 2) * (p2 + 1) := by ring
            _ ≤ S0 * (750 ^ 2 * (p1 ^ 2 + p1 + 1)) * (p2 + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left S0 hmono)
            _ = 750 ^ 2 * (S0 * (p1 ^ 2 + p1 + 1) * (p2 + 1)) := by ring
            _ < 750 ^ 2 * (M1 * p1 ^ 2 * p2) := Nat.mul_lt_mul_of_pos_left hineq_p1 (by decide)
            _ = (M1 * 750 ^ 2 * p2) * p1 ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hp2_1231 : 1231 ≤ p2 := by
        norm_num [S0, M1] at h750; omega
      have h1 : M1 * 615 ^ 2 * 1231 * 1233 * 1235 ≤ n := by
        rw [hn_M1, pow_one]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp1_sq) hp2_1231) (by omega)) (by omega)
      have hbig : NB ≤ M1 * 615 ^ 2 * 1231 * 1233 * 1235 := by norm_num [M1, NB]
      omega
    · have hp1_751 : 751 ≤ p1 := by omega
      have hp1_sq751 : 751 ^ 2 ≤ p1 ^ e1 :=
        le_trans (Nat.pow_le_pow_left hp1_751 2) (Nat.pow_le_pow_right hp1.pos he1_2)
      have hmono : (883 ^ 2 + 883 + 1) * p1 ^ 2 ≤ 883 ^ 2 * (p1 ^ 2 + p1 + 1) :=
        quad_mono_bound hp1.pos hp1_le
      have h883 : S0 * (883 ^ 2 + 883 + 1) * (p2 + 1) < M1 * 883 ^ 2 * p2 := by
        have hmul : (S0 * (883 ^ 2 + 883 + 1) * (p2 + 1)) * p1 ^ 2 < (M1 * 883 ^ 2 * p2) * p1 ^ 2 := by
          calc (S0 * (883 ^ 2 + 883 + 1) * (p2 + 1)) * p1 ^ 2
              = S0 * ((883 ^ 2 + 883 + 1) * p1 ^ 2) * (p2 + 1) := by ring
            _ ≤ S0 * (883 ^ 2 * (p1 ^ 2 + p1 + 1)) * (p2 + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left S0 hmono)
            _ = 883 ^ 2 * (S0 * (p1 ^ 2 + p1 + 1) * (p2 + 1)) := by ring
            _ < 883 ^ 2 * (M1 * p1 ^ 2 * p2) := Nat.mul_lt_mul_of_pos_left hineq_p1 (by decide)
            _ = (M1 * 883 ^ 2 * p2) * p1 ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hp2_987 : 987 ≤ p2 := by
        norm_num [S0, M1] at h883; omega
      have h1 : M1 * 751 ^ 2 * 987 * 989 * 991 ≤ n := by
        rw [hn_M1, pow_one]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp1_sq751) hp2_987) (by omega)) (by omega)
      have hbig : NB ≤ M1 * 751 ^ 2 * 987 * 989 * 991 := by norm_num [M1, NB]
      omega
  subst he1_eq
  have he2_eq : e2 = 1 := by
    by_contra h
    have he2_2 : 2 ≤ e2 := by omega
    have hsig1 : sigmaPE p1 1 = p1 + 1 := sigmaPE_one p1
    have h883 : 884 * p1 ≤ 883 * (p1 + 1) := by omega
    have hsig2 := sigmaPE_ge_quad p2 e2 he2_2
    have hlt2' : S0 * 884 * (p2 ^ 2 + p2 + 1) < M1 * 883 * p2 ^ 2 := by
      have hmul : (S0 * 884 * (p2 ^ 2 + p2 + 1)) * (p1 * p2 ^ e2) < (M1 * 883 * p2 ^ 2) * (p1 * p2 ^ e2) := by
        calc (S0 * 884 * (p2 ^ 2 + p2 + 1)) * (p1 * p2 ^ e2)
            = S0 * (884 * p1) * ((p2 ^ 2 + p2 + 1) * p2 ^ e2) := by ring
          _ ≤ S0 * (883 * (p1 + 1)) * (sigmaPE p2 e2 * p2 ^ 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left S0 h883) hsig2
          _ = 883 * (S0 * sigmaPE p1 1 * sigmaPE p2 e2) * p2 ^ 2 := by rw [hsig1]; ring
          _ < 883 * (M1 * p1 ^ 1 * p2 ^ e2) * p2 ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hlt2_gen (by decide)) (by positivity)
          _ = (M1 * 883 * p2 ^ 2) * (p1 * p2 ^ e2) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hp2_985 : 985 ≤ p2 := p2_ge_985_of_lt hp2_ge hlt2'
    have hp2_sq : 985 ^ 2 ≤ p2 ^ e2 :=
      le_trans (Nat.pow_le_pow_left hp2_985 2) (Nat.pow_le_pow_right hp2.pos he2_2)
    have h1 : M1 * 615 * 985 ^ 2 * 987 * 989 ≤ n := by
      rw [hn_M1, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp1_ge) hp2_sq) (by omega)) (by omega)
    have hbig : NB ≤ M1 * 615 * 985 ^ 2 * 987 * 989 := by norm_num [M1, NB]
    omega
  subst he2_eq
  have he3_eq : e3 = 1 := by
    by_contra h
    have he3_2 : 2 ≤ e3 := by omega
    have hsig1 : sigmaPE p1 1 = p1 + 1 := sigmaPE_one p1
    have hsig2 : sigmaPE p2 1 = p2 + 1 := sigmaPE_one p2
    have h883 : 884 * p1 ≤ 883 * (p1 + 1) := by omega
    have hp3_le_sig : p3 ^ e3 ≤ sigmaPE p3 e3 := pow_le_sigmaPE p3 e3
    have hlt2' : S0 * 884 * (p2 + 1) < M1 * 883 * p2 := by
      have hmul : (S0 * 884 * (p2 + 1)) * (p1 * p3 ^ e3) < (M1 * 883 * p2) * (p1 * p3 ^ e3) := by
        calc (S0 * 884 * (p2 + 1)) * (p1 * p3 ^ e3)
            = S0 * (884 * p1) * (p2 + 1) * p3 ^ e3 := by ring
          _ ≤ S0 * (883 * (p1 + 1)) * (p2 + 1) * sigmaPE p3 e3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left S0 h883)) hp3_le_sig
          _ = 883 * (S0 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 e3) := by rw [hsig1, hsig2]; ring
          _ < 883 * (M1 * p1 ^ 1 * p2 ^ 1 * p3 ^ e3) := Nat.mul_lt_mul_of_pos_left hlt3_gen (by decide)
          _ = (M1 * 883 * p2) * (p1 * p3 ^ e3) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hp2_985 : 985 ≤ p2 := by norm_num [S0, M1] at hlt2'; omega
    have hp3_sq : 987 ^ 2 ≤ p3 ^ e3 :=
      le_trans (Nat.pow_le_pow_left (by omega : 987 ≤ p3) 2) (Nat.pow_le_pow_right hp3.pos he3_2)
    have h1 : M1 * 615 * 985 * 987 ^ 2 * 989 ≤ n := by
      rw [hn_M1, pow_one, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp1_ge) hp2_985) hp3_sq) (by omega)
    have hbig : NB ≤ M1 * 615 * 985 * 987 ^ 2 * 989 := by norm_num [M1, NB]
    omega
  subst he3_eq
  have he4_eq : e4 = 1 := by
    by_contra h
    have he4_2 : 2 ≤ e4 := by omega
    have hsig1 : sigmaPE p1 1 = p1 + 1 := sigmaPE_one p1
    have hsig2 : sigmaPE p2 1 = p2 + 1 := sigmaPE_one p2
    have hsig3 : sigmaPE p3 1 = p3 + 1 := sigmaPE_one p3
    have h883 : 884 * p1 ≤ 883 * (p1 + 1) := by omega
    have hp3_le : p3 ≤ p3 + 1 := by omega
    have hlt2' : S0 * 884 * (p2 + 1) < M1 * 883 * p2 := by
      have hmul : (S0 * 884 * (p2 + 1)) * (p1 * p3) < (M1 * 883 * p2) * (p1 * p3) := by
        calc (S0 * 884 * (p2 + 1)) * (p1 * p3)
            = S0 * (884 * p1) * (p2 + 1) * p3 := by ring
          _ ≤ S0 * (883 * (p1 + 1)) * (p2 + 1) * (p3 + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left S0 h883)) hp3_le
          _ = 883 * (S0 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1) := by rw [hsig1, hsig2, hsig3]; ring
          _ < 883 * (M1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1) := Nat.mul_lt_mul_of_pos_left hlt3_gen (by decide)
          _ = (M1 * 883 * p2) * (p1 * p3) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hp2_985 : 985 ≤ p2 := by norm_num [S0, M1] at hlt2'; omega
    have hp4_sq : 989 ^ 2 ≤ p4 ^ e4 :=
      le_trans (Nat.pow_le_pow_left (by omega : 989 ≤ p4) 2) (Nat.pow_le_pow_right hp4.pos he4_2)
    have h1 : M1 * 615 * 985 * 987 * 989 ^ 2 ≤ n := by
      rw [hn_M1, pow_one, pow_one, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp1_ge) hp2_985) (by omega)) hp4_sq
    have hbig : NB ≤ M1 * 615 * 985 * 987 * 989 ^ 2 := by norm_num [M1, NB]
    omega
  subst he4_eq
  have hn_simp : n = M1 * p1 * p2 * p3 * p4 := by
    rw [hn_M1]; simp only [pow_one]
  have hsig_simp : ∑ x ∈ n.divisors, x = 2 * S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    rw [hsig_n, h13_31_133_74, sigmaPE_one, sigmaPE_one, sigmaPE_one, sigmaPE_one]
  have hp1_3 : p1 % 3 = 1 := p_mod_three_eq_one hp1 hp1_ge fun h3 => h3_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _) _) _)
  have hp2_3 : p2 % 3 = 1 := p_mod_three_eq_one hp2 (by omega) fun h3 => h3_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _) _)
  have hp3_3 : p3 % 3 = 1 := p_mod_three_eq_one hp3 (by omega) fun h3 => h3_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _)
  have hp4_3 : p4 % 3 = 1 := p_mod_three_eq_one hp4 (by omega) fun h3 => h3_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_right h3 _)
  have hΔ_eq_2 : Δ = 2 := by
    rcases hΔ_2_or_22 with h2 | h22
    · exact h2
    · exfalso
      have heq22 : 2 * S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (M1 * p1 * p2 * p3 * p4) + 22 := by
        rw [← hsig_simp, ← hn_simp, ← h22]; omega
      exact mod3_delta22 hp1_3 hp2_3 hp3_3 hp4_3 heq22
  have h11_ndvd_sig : ¬ (11 ∣ ∑ x ∈ n.divisors, x) := by
    intro h11s
    have h11n : 11 ∣ n := dvd_trans ⟨2475, by norm_num [M0]⟩ hM0_dvd_n
    have h11Δ : 11 ∣ Δ := (Nat.dvd_add_left (dvd_mul_of_dvd_right h11n 2)).mp (hΔ_eq.symm ▸ h11s)
    rw [hΔ_eq_2] at h11Δ; omega
  have h73_ndvd_sig : ¬ (73 ∣ ∑ x ∈ n.divisors, x) := by
    intro h73s
    have h73n : 73 ∣ n := by
      rw [hn_simp]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨27225, by norm_num [M1]⟩ _) _) _) _
    have h73Δ : 73 ∣ Δ := (Nat.dvd_add_left (dvd_mul_of_dvd_right h73n 2)).mp (hΔ_eq.symm ▸ h73s)
    rw [hΔ_eq_2] at h73Δ; omega
  have hp1_5 : p1 % 5 ≠ 4 := fun h => h5_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _) _) _)
  have hp2_5 : p2 % 5 ≠ 4 := fun h => h5_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _) _)
  have hp3_5 : p3 % 5 ≠ 4 := fun h => h5_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _)
  have hp1_11 : p1 % 11 ≠ 10 := fun h => h11_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _) _) _)
  have hp2_11 : p2 % 11 ≠ 10 := fun h => h11_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _) _)
  have hp3_11 : p3 % 11 ≠ 10 := fun h => h11_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _)
  have hp1_73 : p1 % 73 ≠ 72 := fun h => h73_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _) _) _)
  have hp2_73 : p2 % 73 ≠ 72 := fun h => h73_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _) _)
  have hp3_73 : p3 % 73 ≠ 72 := fun h => h73_ndvd_sig (by
    rw [hsig_simp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _)
  have hlt2 : S0 * (p1 + 1) * (p2 + 1) < M1 * p1 * p2 := by
    simpa [sigmaPE_one, pow_one] using hlt2_gen
  have hlt3 : S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) < M1 * p1 * p2 * p3 := by
    simpa [sigmaPE_one, pow_one] using hlt3_gen
  have heq1 : S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = M1 * p1 * p2 * p3 * p4 + 1 := by
    have h2eq : 2 * S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (M1 * p1 * p2 * p3 * p4) + 2 := by
      rw [← hsig_simp, ← hn_simp]; linarith only [hΔ_eq, hΔ_eq_2]
    have h2mul : 2 * S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
        2 * (S0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
    linarith only [h2eq, h2mul]
  rw [hn_simp] at hn_lt
  exact refute_delta2 hp1 hp2 hp3 hp1_ge hp1_le hp12 hp23 hp34
    hp1_3 hp2_3 hp3_3 hp1_5 hp2_5 hp3_5 hp1_11 hp2_11 hp3_11 hp1_73 hp2_73 hp3_73
    hlt2 hlt3 hn_lt heq1

end Erdos470_73_H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h_prem xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hdef
  cases xs with
  | nil => cases hxs
  | cons x1 xs1 =>
    cases xs1 with
    | nil => cases hxs with | cons _ h => cases h
    | cons x2 xs2 =>
      cases xs2 with
      | nil => cases hxs with | cons _ h => cases h with | cons _ h2 => cases h2
      | cons x3 xs3 =>
        cases xs3 with
        | nil => cases hxs with | cons _ h => cases h with | cons _ h2 => cases h2 with | cons _ h3 => cases h3
        | cons x4 xs4 =>
          cases xs4 with
          | cons _ _ =>
            cases hxs with | cons _ h => cases h with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons _ h4 => cases h4
          | nil =>
            cases ys with
            | nil => simp at hlen
            | cons y1 ys1 =>
              cases ys1 with
              | nil => simp at hlen
              | cons y2 ys2 =>
                cases ys2 with
                | nil => simp at hlen
                | cons y3 ys3 =>
                  cases ys3 with
                  | nil => simp at hlen
                  | cons y4 ys4 =>
                    cases ys4 with
                    | cons _ _ => simp at hlen
                    | nil =>
                      rcases y1 with ⟨p1, e1⟩
                      rcases y2 with ⟨p2, e2⟩
                      rcases y3 with ⟨p3, e3⟩
                      rcases y4 with ⟨p4, e4⟩
                      by_cases hp1_885 : 885 ≤ p1
                      · have hys' : ([(p1, e1), (p2, e2), (p3, e3), (p4, e4)].foldr
                            (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
                            (fun _ : ℕ => True) 885) := by
                          rcases hys with ⟨_, hrest⟩
                          exact ⟨hp1_885, hrest⟩
                        exact h_prem [x1, x2, x3, x4] [(p1, e1), (p2, e2), (p3, e3), (p4, e4)]
                          ⟨hxs, hys', hlen⟩ ⟨hprimes, hpw⟩ hn_lt hweird hdef
                      · rcases x1 with ⟨q1, k1⟩
                        rcases x2 with ⟨q2, k2⟩
                        rcases x3 with ⟨q3, k3⟩
                        rcases x4 with ⟨q4, k4⟩
                        cases hxs with
                        | cons hx1 hxs1 =>
                          cases hxs1 with
                          | cons hx2 hxs2 =>
                            cases hxs2 with
                            | cons hx3 hxs3 =>
                              cases hxs3 with
                              | cons hx4 _ =>
                                rcases hx1 with ⟨_, hq1, _, hk1⟩
                                rcases hx2 with ⟨_, hq2, _, hk2⟩
                                rcases hx3 with ⟨_, hq3, hb, _⟩
                                rcases hx4 with ⟨_, hq4, hc, _⟩
                                have hk1_eq : 2 = k1 := hk1 rfl
                                have hk2_eq : 2 = k2 := hk2 rfl
                                subst hq1; subst hq2; subst hq3; subst hq4; subst hk1_eq; subst hk2_eq
                                rcases hys with ⟨hp1_ge, _, hp1_pr, hp1_odd, he1,
                                  hp2_ge, _, hp2_pr, hp2_odd, he2,
                                  hp3_ge, _, hp3_pr, hp3_odd, he3,
                                  hp4_ge, _, hp4_pr, hp4_odd, he4, _⟩
                                have hp1_883 : p1 ≤ 883 := by
                                  have hodd := Nat.odd_iff.mp hp1_odd
                                  omega
                                dsimp only [n] at hn_lt hweird hdef
                                have hprod :
                                    ((([(3, 2), (5, 2), (11, k3), (73, k4)] ++
                                      [(p1, e1), (p2, e2), (p3, e3), (p4, e4)]).map
                                        fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) =
                                    3 ^ 2 * 5 ^ 2 * 11 ^ k3 * 73 ^ k4 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
                                  simp only [List.cons_append, List.nil_append, List.map_cons,
                                    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
                                  ring
                                rw [hprod] at hn_lt hweird hdef
                                rw [Erdos470_73_H1.nb_eq] at hn_lt
                                exact Erdos470_73_H1.refute_main hb hc
                                  hp1_pr hp2_pr hp3_pr hp4_pr
                                  hp1_odd hp2_odd hp3_odd hp4_odd
                                  hp1_ge hp1_883 hp2_ge hp3_ge hp4_ge
                                  he1 he2 he3 he4 hn_lt hweird hdef
