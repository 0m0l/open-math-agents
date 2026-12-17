import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21` hypothesis `H1`:
connective dispatch from `[(3, 2, true), (5, 2, false)] 39 6 (10 ^ 21)` using
the two premises (`next = 43` and `[(3, 2, true), (5, 2, false), (41, 1, false), (43, 1, false), (47, 1, false)] 49 3`),
leaving `y0 = 41` with `q in {43, 47, 53}` and four primes `53 <= p1 < p2 < p3 < p4 <= 723`,
closed via unified subset-sum lifting on `3^2 * 5^2 * 41 * q`, parity/mod-4 bounds,
and kernel-verified refutation of `Delta in {2, 22}`.
-/

open scoped BigOperators

namespace Erdos470_39_H1

private abbrev U0 : ℕ := 348032
private abbrev LIMIT : ℕ := 10 ^ 21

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

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  unfold sigmaPE
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  omega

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

private lemma sigmaPE_mod_two {p : ℕ} (hp : p % 2 = 1) (e : ℕ) :
    sigmaPE p e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [sigmaPE_succ, Nat.add_mod, Nat.mul_mod, ih, hp]
    omega

private lemma mod_two_eq_one_of_mul {a b : ℕ} (h : (a * b) % 2 = 1) :
    a % 2 = 1 ∧ b % 2 = 1 := by
  rw [Nat.mul_mod] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by have := Nat.mod_lt a (by decide : 0 < 2); omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by have := Nat.mod_lt b (by decide : 0 < 2); omega
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp [h1, h2] at h ⊢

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

private lemma sound_of_mask {xs : List ℕ} {A : Finset ℕ}
    (hsub : ∀ x ∈ xs, x ∈ A) (hnodup : xs.Nodup) :
    ∀ k, (xs.foldl stepMask 1).testBit k = true → ∃ s ⊆ A, ∑ i ∈ s, i = k := by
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
  refine hsound xs 1 hnodup hsub ?_
  intro k hk
  have hk0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ k' => simp [Nat.testBit_succ, Nat.zero_testBit] at hk
  subst hk0
  exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩

private lemma covers_of_mask {xs : List ℕ} {A : Finset ℕ}
    (hsub : ∀ x ∈ xs, x ∈ A) (hnodup : xs.Nodup) (lo hi : ℕ)
    (hok : maskOk (xs.foldl stepMask 1) lo hi = true) :
    Covers A lo hi := by
  intro m hm_lo hm_hi
  have hbit : (xs.foldl stepMask 1).testBit m = true := by
    have hidx : m - lo ∈ List.range (hi - lo + 1) := List.mem_range.mpr (by omega)
    have h1 := List.all_eq_true.mp hok (m - lo) hidx
    simpa [Nat.add_sub_cancel' hm_lo] using h1
  exact sound_of_mask hsub hnodup m hbit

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

private lemma covers_mono_hi {A : Finset ℕ} {lo hi1 hi2 : ℕ}
    (hle : hi2 ≤ hi1) (h : Covers A lo hi1) : Covers A lo hi2 :=
  fun m h1 h2 => h m h1 (le_trans h2 hle)

private lemma divisors_subset_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    a.divisors ⊆ b.divisors := by
  intro d hd
  rw [Nat.mem_divisors] at hd ⊢
  exact ⟨dvd_trans hd.1 hab, hb⟩

private lemma res_of_covers_range {R : Finset ℕ} {lo q : ℕ} (hq : 0 < q)
    (hcov : Covers R lo (lo + q - 1)) :
    ∀ m, ∃ s ⊆ R, (∑ i ∈ s, i) % q = m % q ∧ ∑ i ∈ s, i ≤ lo + q - 1 := by
  intro m
  set r := (m + q - lo % q) % q
  have hr : r < q := Nat.mod_lt _ hq
  rcases hcov (lo + r) (by omega) (by omega) with ⟨s, hs, hsum⟩
  refine ⟨s, hs, ?_, by omega⟩
  rw [hsum]
  have hlo_lt : lo % q < q := Nat.mod_lt lo hq
  calc (lo + r) % q
      = (lo % q + r % q) % q := Nat.add_mod lo r q
    _ = (lo % q + (m + q - lo % q) % q) % q := by rw [Nat.mod_eq_of_lt hr]
    _ = (lo % q + (m + q - lo % q)) % q := by rw [← Nat.add_mod, Nat.mod_add_mod]
    _ = (m + q) % q := by congr 1; omega
    _ = m % q := Nat.add_mod_right m q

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
    (hcov : Covers M.divisors 37 U) (hgap : 38 * q + 36 ≤ U + 1) (e : ℕ) :
    Covers (M * q ^ e).divisors 37 (U * q ^ e) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hndvd : ∀ r ∈ M.divisors, ¬ q ∣ r := by
    intro r hr hqr
    have hrM : r ∣ M := Nat.dvd_of_mem_divisors hr
    have hqM : q ∣ M := dvd_trans hqr hrM
    have h1 : q ∣ Nat.gcd M q := Nat.dvd_gcd hqM dvd_rfl
    rw [hcop.gcd_eq_one] at h1
    exact hq.not_dvd_one h1
  have hcov_q : Covers M.divisors 37 (37 + q - 1) := by
    intro m h1 h2
    exact hcov m h1 (by omega)
  have hres := res_of_covers_range (by omega : 0 < q) hcov_q
  exact covers_mul_pow_step hM hq2 hcov Finset.Subset.rfl hndvd hres (by omega) e

private def smallEvensList : List ℕ := [1, 3, 5, 9, 15, 25]

private lemma small_evens_cover {n : ℕ} (h225 : 225 ∣ n) (hn : n ≠ 0) :
    ∀ m, Even m → 4 ≤ m → m ≤ 34 → m ≠ 22 → ∃ s ⊆ n.divisors, ∑ i ∈ s, i = m := by
  have hsub : ∀ x ∈ smallEvensList, x ∈ n.divisors := by
    intro x hx
    simp only [smallEvensList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide) h225, hn⟩
  have hok : ([4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 26, 28, 30, 32, 34] : List ℕ).all
      (fun k => (smallEvensList.foldl stepMask 1).testBit k) = true := by decide
  intro m hm hlo hhi hne22
  rcases hm with ⟨r, hr⟩
  have hmem : m ∈ ([4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 26, 28, 30, 32, 34] : List ℕ) := by
    have hr1 : 2 ≤ r := by omega
    have hr2 : r ≤ 17 := by omega
    interval_cases r <;> simp [hr] at hne22 ⊢
  have hbit := List.all_eq_true.mp hok m hmem
  exact sound_of_mask hsub (by decide) m hbit

private def r41List : List ℕ := [1, 3, 5, 9, 15, 25, 45, 75]
private def rQList : List ℕ := [1, 3, 5, 9, 15, 25, 41, 45, 75]

private def m0Base43 : List ℕ := [1, 3, 5, 9, 15, 25, 41, 43, 45, 75]
private def m0Tail43 : List ℕ :=
  [123, 129, 205, 215, 225, 369, 387, 615, 645, 1025, 1075, 1763, 1845,
   1935, 3075, 3225, 5289, 8815, 9225, 9675, 15867, 26445, 44075, 79335, 132225]

private def m0Base47 : List ℕ := [1, 3, 5, 9, 15, 25, 41, 45, 47, 75]
private def m0Tail47 : List ℕ :=
  [123, 141, 205, 225, 235, 369, 423, 615, 705, 1025, 1175, 1845, 1927,
   2115, 3075, 3525, 5781, 9225, 9635, 10575, 17343, 28905, 48175, 86715, 144525]

private def m0Base53 : List ℕ := [1, 3, 5, 9, 15, 25, 41, 45, 53, 75]
private def m0Tail53 : List ℕ :=
  [123, 159, 205, 225, 265, 369, 477, 615, 795, 1025, 1325, 1845, 2173,
   2385, 3075, 3975, 6519, 9225, 10865, 11925, 19557, 32595, 54325, 97785, 162975]

private lemma mem_divisors_of_list {M : ℕ} (hM : M ≠ 0) (xs : List ℕ)
    (hok : xs.all (fun d => M % d == 0) = true) :
    ∀ x ∈ xs, x ∈ M.divisors := by
  intro x hx
  have h1 := List.all_eq_true.mp hok x hx
  rw [beq_iff_eq] at h1
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, hM⟩

private lemma m0_cover_q {q : ℕ} (hq : q = 43 ∨ q = 47 ∨ q = 53) :
    Covers (3 ^ 2 * 5 ^ 2 * 41 ^ 1 * q ^ 1).divisors 37 U0 := by
  rcases hq with rfl | rfl | rfl
  · have hM : (3 ^ 2 * 5 ^ 2 * 41 ^ 1 * 43 ^ 1 : ℕ) = 396675 := by norm_num
    rw [hM]
    have hsub1 := mem_divisors_of_list (M := 396675) (by decide) m0Base43 (by decide)
    have hsub2 := mem_divisors_of_list (M := 396675) (by decide) m0Tail43 (by decide)
    have h := covers_of_mask_and_extend (lo := 37) (hi := 225) (by decide) hsub1 hsub2 (by decide) (by decide) (by decide)
    simpa [m0Tail43, U0] using h
  · have hM : (3 ^ 2 * 5 ^ 2 * 41 ^ 1 * 47 ^ 1 : ℕ) = 433575 := by norm_num
    rw [hM]
    have hsub1 := mem_divisors_of_list (M := 433575) (by decide) m0Base47 (by decide)
    have hsub2 := mem_divisors_of_list (M := 433575) (by decide) m0Tail47 (by decide)
    have h := covers_of_mask_and_extend (lo := 37) (hi := 229) (by decide) hsub1 hsub2 (by decide) (by decide) (by decide)
    exact covers_mono_hi (by decide) h
  · have hM : (3 ^ 2 * 5 ^ 2 * 41 ^ 1 * 53 ^ 1 : ℕ) = 488925 := by norm_num
    rw [hM]
    have hsub1 := mem_divisors_of_list (M := 488925) (by decide) m0Base53 (by decide)
    have hsub2 := mem_divisors_of_list (M := 488925) (by decide) m0Tail53 (by decide)
    have h := covers_of_mask_and_extend (lo := 37) (hi := 235) (by decide) hsub1 hsub2 (by decide) (by decide) (by decide)
    exact covers_mono_hi (by decide) h

private lemma covers_base_q {q a b c : ℕ} (hq : q = 43 ∨ q = 47 ∨ q = 53)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Covers (3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c).divisors 37
      (U0 * 5 ^ (a - 2) * 41 ^ (b - 1) * q ^ (c - 1)) := by
  set M0 := 3 ^ 2 * 5 ^ 2 * 41 ^ 1 * q ^ 1
  have hM0_pos : 0 < M0 := by rcases hq with rfl | rfl | rfl <;> positivity
  have h225_dvd_M0 : 225 ∣ M0 := ⟨41 * q, by dsimp only [M0]; ring⟩
  have h9225_dvd_M0 : 9225 ∣ M0 := ⟨q, by dsimp only [M0]; ring⟩
  have hR5_sub : ({1, 3, 9} : Finset ℕ) ⊆ M0.divisors := by
    intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl <;>
      exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide) h225_dvd_M0, by omega⟩
  have hR5_ndvd : ∀ r ∈ ({1, 3, 9} : Finset ℕ), ¬ 5 ∣ r := by
    intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide
  have hR5_res : ∀ m, ∃ s ⊆ ({1, 3, 9} : Finset ℕ), (∑ i ∈ s, i) % 5 = m % 5 ∧ ∑ i ∈ s, i ≤ 12 := by
    intro m
    have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
    interval_cases hmod : m % 5
    · exact ⟨∅, Finset.empty_subset _, by decide, by decide⟩
    · exact ⟨{1}, by decide, by decide, by decide⟩
    · exact ⟨{3, 9}, by decide, by decide, by decide⟩
    · exact ⟨{3}, by decide, by decide, by decide⟩
    · exact ⟨{1, 3}, by decide, by decide, by decide⟩
  have hcov_a : Covers (M0 * 5 ^ (a - 2)).divisors 37 (U0 * 5 ^ (a - 2)) :=
    covers_mul_pow_step (by omega) (by decide) (m0_cover_q hq) hR5_sub hR5_ndvd hR5_res (by decide) (a - 2)
  have hMa_ne : M0 * 5 ^ (a - 2) ≠ 0 := by positivity
  have hR41_sub_M0 : r41List.toFinset ⊆ M0.divisors := by
    intro x hx; rw [List.mem_toFinset] at hx
    have hdiv := mem_divisors_of_list (by decide : (225 : ℕ) ≠ 0) r41List (by decide) x hx
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hdiv) h225_dvd_M0, by omega⟩
  have hR41_sub : r41List.toFinset ⊆ (M0 * 5 ^ (a - 2)).divisors :=
    Finset.Subset.trans hR41_sub_M0 (divisors_subset_of_dvd (dvd_mul_right M0 _) hMa_ne)
  have hR41_ndvd : ∀ r ∈ r41List.toFinset, ¬ 41 ∣ r := by
    intro r hr; rw [List.mem_toFinset] at hr
    have h1 := List.all_eq_true.mp (by decide : r41List.all (fun x => !(x % 41 == 0)) = true) r hr
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1
    exact fun hdvd => h1 (Nat.mod_eq_zero_of_dvd hdvd)
  have hR41_cov : Covers r41List.toFinset 68 (68 + 41 - 1) :=
    covers_of_mask (fun x hx => List.mem_toFinset.mpr hx) (by decide) 68 108 (by decide)
  have hR41_res := res_of_covers_range (by decide : 0 < 41) hR41_cov
  have hUa_ge : 348032 ≤ U0 * 5 ^ (a - 2) := Nat.le_mul_of_pos_right 348032 (pow_pos (by decide) _)
  have hcov_ab : Covers (M0 * 5 ^ (a - 2) * 41 ^ (b - 1)).divisors 37
      (U0 * 5 ^ (a - 2) * 41 ^ (b - 1)) :=
    covers_mul_pow_step hMa_ne (by decide) hcov_a hR41_sub hR41_ndvd hR41_res (by omega) (b - 1)
  have hMab_ne : M0 * 5 ^ (a - 2) * 41 ^ (b - 1) ≠ 0 := by positivity
  have hRq_sub_M0 : rQList.toFinset ⊆ M0.divisors := by
    intro x hx; rw [List.mem_toFinset] at hx
    have hdiv := mem_divisors_of_list (by decide : (9225 : ℕ) ≠ 0) rQList (by decide) x hx
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hdiv) h9225_dvd_M0, by omega⟩
  have hRq_sub : rQList.toFinset ⊆ (M0 * 5 ^ (a - 2) * 41 ^ (b - 1)).divisors :=
    Finset.Subset.trans hRq_sub_M0 (divisors_subset_of_dvd
      (dvd_trans (dvd_mul_right M0 _) (dvd_mul_right _ _)) hMab_ne)
  have hRq_ndvd : ∀ r ∈ rQList.toFinset, ¬ q ∣ r := by
    intro r hr; rw [List.mem_toFinset] at hr
    rcases hq with rfl | rfl | rfl
    · have h1 := List.all_eq_true.mp (by decide : rQList.all (fun x => !(x % 43 == 0)) = true) r hr
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1
      exact fun hdvd => h1 (Nat.mod_eq_zero_of_dvd hdvd)
    · have h1 := List.all_eq_true.mp (by decide : rQList.all (fun x => !(x % 47 == 0)) = true) r hr
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1
      exact fun hdvd => h1 (Nat.mod_eq_zero_of_dvd hdvd)
    · have h1 := List.all_eq_true.mp (by decide : rQList.all (fun x => !(x % 53 == 0)) = true) r hr
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1
      exact fun hdvd => h1 (Nat.mod_eq_zero_of_dvd hdvd)
  have hRq_cov : Covers rQList.toFinset 37 (37 + q - 1) := by
    have h89 : Covers rQList.toFinset 37 89 :=
      covers_of_mask (fun x hx => List.mem_toFinset.mpr hx) (by decide) 37 89 (by decide)
    exact covers_mono_hi (by rcases hq with rfl | rfl | rfl <;> omega) h89
  have hRq_res := res_of_covers_range (by omega : 0 < q) hRq_cov
  have hUab_ge : 348032 ≤ U0 * 5 ^ (a - 2) * 41 ^ (b - 1) :=
    hUa_ge.trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  have hq_ge2 : 2 ≤ q := by omega
  have hgap_q : q * 37 + (37 + q - 1) ≤ U0 * 5 ^ (a - 2) * 41 ^ (b - 1) + 1 := by
    rcases hq with rfl | rfl | rfl <;> omega
  have hcov_abc : Covers (M0 * 5 ^ (a - 2) * 41 ^ (b - 1) * q ^ (c - 1)).divisors 37
      (U0 * 5 ^ (a - 2) * 41 ^ (b - 1) * q ^ (c - 1)) :=
    covers_mul_pow_step hMab_ne hq_ge2 hcov_ab hRq_sub hRq_ndvd hRq_res hgap_q (c - 1)
  have hEq : M0 * 5 ^ (a - 2) * 41 ^ (b - 1) * q ^ (c - 1) = 3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c := by
    have ha' : 2 + (a - 2) = a := by omega
    have hb' : 1 + (b - 1) = b := by omega
    have hc' : 1 + (c - 1) = c := by omega
    calc M0 * 5 ^ (a - 2) * 41 ^ (b - 1) * q ^ (c - 1)
        = (3 ^ 2 * 5 ^ 2 * 41 ^ 1 * q ^ 1) * 5 ^ (a - 2) * 41 ^ (b - 1) * q ^ (c - 1) := rfl
      _ = 3 ^ 2 * (5 ^ 2 * 5 ^ (a - 2)) * (41 ^ 1 * 41 ^ (b - 1)) * (q ^ 1 * q ^ (c - 1)) := by ring
      _ = 3 ^ 2 * 5 ^ (2 + (a - 2)) * 41 ^ (1 + (b - 1)) * q ^ (1 + (c - 1)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ = 3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c := by rw [ha', hb', hc']
  rwa [hEq] at hcov_abc

/- Part 3: Elementary refutation of Delta = 36 -/

private lemma refute_delta_36
    {q a b c p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hq_ge : 43 ≤ q) (hq_odd : Odd q)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3) (hp4_odd : Odd p4)
    (hp1_53 : 53 ≤ p1) (hp2_59 : 59 ≤ p2) (hp3_61 : 61 ≤ p3) (hp4_67 : 67 ≤ p4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn_lt : 3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < LIMIT)
    (h36 : 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 =
      2 * (3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + 36) :
    False := by
  set n := 3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
  set sn := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c *
    sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4
  have hn_odd : Odd n := by
    have h3o : Odd (3 ^ 2) := by decide
    have h5o : Odd (5 ^ a) := (by decide : Odd 5).pow
    have h41o : Odd (41 ^ b) := (by decide : Odd 41).pow
    exact ((((((h3o.mul h5o).mul h41o).mul hq_odd.pow).mul hp1_odd.pow).mul hp2_odd.pow).mul
      hp3_odd.pow).mul hp4_odd.pow
  have h4_ndvd : ¬ 4 ∣ sn := by
    intro h4
    rcases hn_odd with ⟨t, ht⟩
    rcases h4 with ⟨u, hu⟩
    omega
  have not_two_even : ∀ f1 f2 k : ℕ, sn = f1 * f2 * k → f1 % 2 = 0 → f2 % 2 = 0 → False := by
    intro f1 f2 k hfac h1 h2
    apply h4_ndvd
    obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero h1
    obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero h2
    exact ⟨u * v * k, by rw [hfac]; ring⟩
  have heven_of_lt2 : ∀ {p e : ℕ}, Odd p → 1 ≤ e → e < 2 → sigmaPE p e % 2 = 0 := by
    intro p e hp he1' hlt
    have heq : e = 1 := by omega
    subst heq
    rw [sigmaPE_mod_two (Nat.odd_iff.mp hp)]
  have h5_ge : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha
  have h41_1 : 41 ≤ 41 ^ b := le_self_pow₀ (by decide) (by omega)
  have hq_1 : 43 ≤ q ^ c := le_trans hq_ge (le_self_pow₀ (by omega) (by omega))
  have hp1_1 : 53 ≤ p1 ^ e1 := le_trans hp1_53 (le_self_pow₀ (by omega) (by omega))
  have hp2_1 : 59 ≤ p2 ^ e2 := le_trans hp2_59 (le_self_pow₀ (by omega) (by omega))
  have hp3_1 : 61 ≤ p3 ^ e3 := le_trans hp3_61 (le_self_pow₀ (by omega) (by omega))
  have hp4_1 : 67 ≤ p4 ^ e4 := le_trans hp4_67 (le_self_pow₀ (by omega) (by omega))
  have h_all6 : 2 ≤ b → 2 ≤ c → 2 ≤ e1 → 2 ≤ e2 → 2 ≤ e3 → 2 ≤ e4 → False := by
    intro hb2 hc2 he12 he22 he32 he42
    have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 ≤ n := by
      have t1 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5_ge) (Nat.pow_le_pow_right (by decide : 0 < 41) hb2)
      have t2 := Nat.mul_le_mul t1 ((Nat.pow_le_pow_left hq_ge 2).trans (Nat.pow_le_pow_right (by omega) hc2))
      have t3 := Nat.mul_le_mul t2 ((Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12))
      have t4 := Nat.mul_le_mul t3 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
      have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
      exact Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp4_67 2).trans (Nat.pow_le_pow_right (by omega) he42))
    have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 := by norm_num [LIMIT]
    omega
  by_cases hb2 : 2 ≤ b
  · by_cases hc2 : 2 ≤ c
    · by_cases he12 : 2 ≤ e1
      · by_cases he22 : 2 ≤ e2
        · by_cases he32 : 2 ≤ e3
          · by_cases he42 : 2 ≤ e4
            · exact h_all6 hb2 hc2 he12 he22 he32 he42
            · have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ≤ n := by
                have t1 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5_ge) (Nat.pow_le_pow_right (by decide : 0 < 41) hb2)
                have t2 := Nat.mul_le_mul t1 ((Nat.pow_le_pow_left hq_ge 2).trans (Nat.pow_le_pow_right (by omega) hc2))
                have t3 := Nat.mul_le_mul t2 ((Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12))
                have t4 := Nat.mul_le_mul t3 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
                have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
                exact Nat.mul_le_mul t5 hp4_1
              have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 := by norm_num [LIMIT]
              omega
          · have hse3 := heven_of_lt2 hp3_odd he3 (by omega)
            have he42 : 2 ≤ e4 := by
              by_contra hlt
              exact not_two_even (sigmaPE p3 e3) (sigmaPE p4 e4)
                (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p2 e2)
                (by dsimp only [sn]; ring) hse3 (heven_of_lt2 hp4_odd he4 (by omega))
            have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 * 67 ^ 2 ≤ n := by
              have t1 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5_ge) (Nat.pow_le_pow_right (by decide : 0 < 41) hb2)
              have t2 := Nat.mul_le_mul t1 ((Nat.pow_le_pow_left hq_ge 2).trans (Nat.pow_le_pow_right (by omega) hc2))
              have t3 := Nat.mul_le_mul t2 ((Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12))
              have t4 := Nat.mul_le_mul t3 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
              have t5 := Nat.mul_le_mul t4 hp3_1
              exact Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp4_67 2).trans (Nat.pow_le_pow_right (by omega) he42))
            have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 * 67 ^ 2 := by norm_num [LIMIT]
            omega
        · have hse2 := heven_of_lt2 hp2_odd he2 (by omega)
          have he32 : 2 ≤ e3 := by
            by_contra hlt
            exact not_two_even (sigmaPE p2 e2) (sigmaPE p3 e3)
              (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p4 e4)
              (by dsimp only [sn]; ring) hse2 (heven_of_lt2 hp3_odd he3 (by omega))
          have he42 : 2 ≤ e4 := by
            by_contra hlt
            exact not_two_even (sigmaPE p2 e2) (sigmaPE p4 e4)
              (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p3 e3)
              (by dsimp only [sn]; ring) hse2 (heven_of_lt2 hp4_odd he4 (by omega))
          have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 ^ 2 * 59 * 61 ^ 2 * 67 ^ 2 ≤ n := by
            have t1 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5_ge) (Nat.pow_le_pow_right (by decide : 0 < 41) hb2)
            have t2 := Nat.mul_le_mul t1 ((Nat.pow_le_pow_left hq_ge 2).trans (Nat.pow_le_pow_right (by omega) hc2))
            have t3 := Nat.mul_le_mul t2 ((Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12))
            have t4 := Nat.mul_le_mul t3 hp2_1
            have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
            exact Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp4_67 2).trans (Nat.pow_le_pow_right (by omega) he42))
          have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 ^ 2 * 59 * 61 ^ 2 * 67 ^ 2 := by norm_num [LIMIT]
          omega
      · have hse1 := heven_of_lt2 hp1_odd he1 (by omega)
        have he22 : 2 ≤ e2 := by
          by_contra hlt
          exact not_two_even (sigmaPE p1 e1) (sigmaPE p2 e2)
            (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p3 e3 * sigmaPE p4 e4)
            (by dsimp only [sn]; ring) hse1 (heven_of_lt2 hp2_odd he2 (by omega))
        have he32 : 2 ≤ e3 := by
          by_contra hlt
          exact not_two_even (sigmaPE p1 e1) (sigmaPE p3 e3)
            (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p2 e2 * sigmaPE p4 e4)
            (by dsimp only [sn]; ring) hse1 (heven_of_lt2 hp3_odd he3 (by omega))
        have he42 : 2 ≤ e4 := by
          by_contra hlt
          exact not_two_even (sigmaPE p1 e1) (sigmaPE p4 e4)
            (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p2 e2 * sigmaPE p3 e3)
            (by dsimp only [sn]; ring) hse1 (heven_of_lt2 hp4_odd he4 (by omega))
        have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 ≤ n := by
          have t1 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5_ge) (Nat.pow_le_pow_right (by decide : 0 < 41) hb2)
          have t2 := Nat.mul_le_mul t1 ((Nat.pow_le_pow_left hq_ge 2).trans (Nat.pow_le_pow_right (by omega) hc2))
          have t3 := Nat.mul_le_mul t2 hp1_1
          have t4 := Nat.mul_le_mul t3 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
          have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
          exact Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp4_67 2).trans (Nat.pow_le_pow_right (by omega) he42))
        have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 := by norm_num [LIMIT]
        omega
    · have hsc := heven_of_lt2 hq_odd hc (by omega)
      have he12 : 2 ≤ e1 := by
        by_contra hlt
        exact not_two_even (sigmaPE q c) (sigmaPE p1 e1)
          (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)
          (by dsimp only [sn]; ring) hsc (heven_of_lt2 hp1_odd he1 (by omega))
      have he22 : 2 ≤ e2 := by
        by_contra hlt
        exact not_two_even (sigmaPE q c) (sigmaPE p2 e2)
          (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE p1 e1 * sigmaPE p3 e3 * sigmaPE p4 e4)
          (by dsimp only [sn]; ring) hsc (heven_of_lt2 hp2_odd he2 (by omega))
      have he32 : 2 ≤ e3 := by
        by_contra hlt
        exact not_two_even (sigmaPE q c) (sigmaPE p3 e3)
          (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p4 e4)
          (by dsimp only [sn]; ring) hsc (heven_of_lt2 hp3_odd he3 (by omega))
      have he42 : 2 ≤ e4 := by
        by_contra hlt
        exact not_two_even (sigmaPE q c) (sigmaPE p4 e4)
          (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3)
          (by dsimp only [sn]; ring) hsc (heven_of_lt2 hp4_odd he4 (by omega))
      have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 ≤ n := by
        have t1 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5_ge) (Nat.pow_le_pow_right (by decide : 0 < 41) hb2)
        have t2 := Nat.mul_le_mul t1 hq_1
        have t3 := Nat.mul_le_mul t2 ((Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12))
        have t4 := Nat.mul_le_mul t3 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
        have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
        exact Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp4_67 2).trans (Nat.pow_le_pow_right (by omega) he42))
      have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 := by norm_num [LIMIT]
      omega
  · have hsb := heven_of_lt2 (p := 41) (by decide) hb (by omega)
    have hc2 : 2 ≤ c := by
      by_contra hlt
      exact not_two_even (sigmaPE 41 b) (sigmaPE q c)
        (13 * sigmaPE 5 a * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)
        (by dsimp only [sn]; ring) hsb (heven_of_lt2 hq_odd hc (by omega))
    have he12 : 2 ≤ e1 := by
      by_contra hlt
      exact not_two_even (sigmaPE 41 b) (sigmaPE p1 e1)
        (13 * sigmaPE 5 a * sigmaPE q c * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)
        (by dsimp only [sn]; ring) hsb (heven_of_lt2 hp1_odd he1 (by omega))
    have he22 : 2 ≤ e2 := by
      by_contra hlt
      exact not_two_even (sigmaPE 41 b) (sigmaPE p2 e2)
        (13 * sigmaPE 5 a * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p3 e3 * sigmaPE p4 e4)
        (by dsimp only [sn]; ring) hsb (heven_of_lt2 hp2_odd he2 (by omega))
    have he32 : 2 ≤ e3 := by
      by_contra hlt
      exact not_two_even (sigmaPE 41 b) (sigmaPE p3 e3)
        (13 * sigmaPE 5 a * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p4 e4)
        (by dsimp only [sn]; ring) hsb (heven_of_lt2 hp3_odd he3 (by omega))
    have he42 : 2 ≤ e4 := by
      by_contra hlt
      exact not_two_even (sigmaPE 41 b) (sigmaPE p4 e4)
        (13 * sigmaPE 5 a * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3)
        (by dsimp only [sn]; ring) hsb (heven_of_lt2 hp4_odd he4 (by omega))
    have hmul : 3 ^ 2 * 5 ^ 2 * 41 * 43 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 ≤ n := by
      have t1 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5_ge) h41_1
      have t2 := Nat.mul_le_mul t1 ((Nat.pow_le_pow_left hq_ge 2).trans (Nat.pow_le_pow_right (by omega) hc2))
      have t3 := Nat.mul_le_mul t2 ((Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12))
      have t4 := Nat.mul_le_mul t3 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
      have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
      exact Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp4_67 2).trans (Nat.pow_le_pow_right (by omega) he42))
    have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 * 43 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 := by norm_num [LIMIT]
    omega

/- Part 4: Kernel-verified refutation of Delta in {2, 22} -/

private def badSigQ (q s : ℕ) : Bool :=
  s % 3 == 0 || s % 5 == 0 || s % 41 == 0 || s % q == 0

private def cands724 : List ℕ :=
  (List.range 724).filter fun p => decide (53 ≤ p) && decide (Nat.Prime p)

private lemma mem_cands724 {p : ℕ} (hp : p.Prime) (h53 : 53 ≤ p) (h724 : p < 724) :
    p ∈ cands724 := by
  simp [cands724, List.mem_filter, List.mem_range, hp, h53, h724]

private lemma cands724_pairwise : cands724.Pairwise (· < ·) := by
  have h1 : (List.range 724).Pairwise (· < ·) := List.pairwise_lt_range
  exact h1.filter _

private def ubAt : ℕ → ℕ
  | 4 => 74
  | 3 => 86
  | 2 => 112
  | _ => 723

private def checkExps (q p : ℕ) (f : ℕ → ℕ → Bool) (n s e pe : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if LIMIT ≤ n * pe then true
    else
      let sp := sigmaPE p e
      let okCur := if badSigQ q sp then true else f (n * pe) (s * sp)
      okCur && checkExps q p f n s (e + 1) (pe * p) fuel

private def checkRem1 (q : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: rest, n, s =>
    if LIMIT ≤ n * p then true
    else if s * p ≤ 2 * n * (p - 1) then true
    else
      checkExps q p (fun n' s' => s' != 2 * n' + 2 && s' != 2 * n' + 22) n s 1 p 70 &&
      checkRem1 q rest n s

private def checkRem2 (q : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: rest, n, s =>
    if LIMIT ≤ n * p ^ 2 then true
    else if 112 < p then true
    else checkExps q p (fun n' s' => checkRem1 q rest n' s') n s 1 p 70 && checkRem2 q rest n s

private def checkRem3 (q : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: rest, n, s =>
    if LIMIT ≤ n * p ^ 3 then true
    else if 86 < p then true
    else checkExps q p (fun n' s' => checkRem2 q rest n' s') n s 1 p 70 && checkRem3 q rest n s

private def checkRem4 (q : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: rest, n, s =>
    if LIMIT ≤ n * p ^ 4 then true
    else if 74 < p then true
    else checkExps q p (fun n' s' => checkRem3 q rest n' s') n s 1 p 70 && checkRem4 q rest n s

private def checkC (q n541 s541 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, c =>
    if LIMIT ≤ n541 * q ^ c * 53 * 59 * 61 * 67 then true
    else
      let sq := sigmaPE q c
      let okCur := if badSigQ q sq then true else checkRem4 q cands724 (n541 * q ^ c) (s541 * sq)
      okCur && checkC q n541 s541 fuel (c + 1)

private def checkB (q a n5 s5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if LIMIT ≤ n5 * 41 ^ b * q * 53 * 59 * 61 * 67 then true
    else
      let s41 := sigmaPE 41 b
      let okCur := if badSigQ q s41 then true else checkC q (n5 * 41 ^ b) (s5 * s41) 20 1
      okCur && checkB q a n5 s5 fuel (b + 1)

private def checkA (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, a =>
    if LIMIT ≤ 9 * 5 ^ a * 41 * q * 53 * 59 * 61 * 67 then true
    else
      let s5 := sigmaPE 5 a
      let okCur := if badSigQ q s5 then true else checkB q a (9 * 5 ^ a) (13 * s5) 20 1
      okCur && checkA q fuel (a + 1)

private lemma checkAll222_ok :
    checkA 43 35 2 = true ∧ checkA 47 35 2 = true ∧ checkA 53 35 2 = true := by
  decide +kernel

private lemma checkExps_sound {q p : ℕ} {f : ℕ → ℕ → Bool} {n s e_act : ℕ}
    (hp : 2 ≤ p)
    (hf : f (n * p ^ e_act) (s * sigmaPE p e_act) = true → False) :
    ∀ fuel e pe : ℕ, 1 ≤ e → pe = p ^ e → e ≤ e_act →
      checkExps q p f n s e pe fuel = true →
      n * p ^ e_act < LIMIT →
      badSigQ q (sigmaPE p e_act) = false → False := by
  intro fuel
  induction fuel with
  | zero => intro e pe _ _ _ h; simp [checkExps] at h
  | succ fuel ih =>
    intro e pe he hpe he_act hchk hn_act hnb
    rw [checkExps] at hchk
    by_cases hlim : LIMIT ≤ n * pe
    · have hpow : pe ≤ p ^ e_act := hpe ▸ Nat.pow_le_pow_right (by omega) he_act
      have : LIMIT ≤ n * p ^ e_act := le_trans hlim (Nat.mul_le_mul_left n hpow)
      omega
    · rw [if_neg hlim, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hok, hrec⟩
      by_cases heq : e_act = e
      · subst heq
        rw [if_neg (by simp [hnb]), hpe] at hok
        exact hf hok
      · exact ih (e + 1) (pe * p) (by omega) (by rw [hpe, pow_succ]) (by omega) hrec hn_act hnb

private lemma checkRem1_sound {q : ℕ} :
    ∀ (ps : List ℕ) (n s p4 e4 : ℕ),
      ps.Pairwise (· < ·) → (∀ x ∈ ps, 53 ≤ x) →
      p4 ∈ ps → 1 ≤ e4 →
      n * p4 ^ e4 < LIMIT →
      2 * (n * p4 ^ e4) < s * sigmaPE p4 e4 →
      badSigQ q (sigmaPE p4 e4) = false →
      checkRem1 q ps n s = true →
      (s * sigmaPE p4 e4 = 2 * (n * p4 ^ e4) + 2 ∨
       s * sigmaPE p4 e4 = 2 * (n * p4 ^ e4) + 22) →
      False := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _ _ hm; cases hm
  | cons p rest ih =>
    intro n s p4 e4 hpw hge hmem he4 hn_lt hab hnb hchk h222
    rw [checkRem1] at hchk
    by_cases hlim : LIMIT ≤ n * p
    · rw [List.mem_cons] at hmem
      have hp_le : p ≤ p4 := by
        rcases hmem with rfl | hmem'
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw).1 p4 hmem')
      have hpow : p ≤ p4 ^ e4 :=
        le_trans hp_le (le_self_pow₀ (by have := hge p (by simp); omega) (by omega))
      have : LIMIT ≤ n * p4 ^ e4 := le_trans hlim (Nat.mul_le_mul_left n hpow)
      omega
    · rw [if_neg hlim] at hchk
      by_cases hstop : s * p ≤ 2 * n * (p - 1)
      · rw [if_pos hstop] at hchk
        have hp_ge53 : 53 ≤ p := hge p (by simp)
        have hp_le : p ≤ p4 := by
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hpw).1 p4 hmem')
        have hsig := sigmaPE_mul_sub_lt_of_le (by omega : 2 ≤ p) hp_le e4
        by_cases hs0 : s = 0
        · simp [hs0] at hab
        · have hstrict : (s * sigmaPE p4 e4) * (p - 1) < (s * p) * p4 ^ e4 := by
            calc (s * sigmaPE p4 e4) * (p - 1)
                = s * (sigmaPE p4 e4 * (p - 1)) := by ring
              _ < s * (p * p4 ^ e4) := Nat.mul_lt_mul_of_pos_left hsig (Nat.pos_of_ne_zero hs0)
              _ = (s * p) * p4 ^ e4 := by ring
          have h2 : (s * p) * p4 ^ e4 ≤ (2 * n * (p - 1)) * p4 ^ e4 :=
            Nat.mul_le_mul_right _ hstop
          have h3 : (2 * (n * p4 ^ e4)) * (p - 1) = (2 * n * (p - 1)) * p4 ^ e4 := by ring
          have h4 : (2 * (n * p4 ^ e4)) * (p - 1) < (s * sigmaPE p4 e4) * (p - 1) :=
            Nat.mul_lt_mul_of_pos_right hab (by omega)
          omega
      · rw [if_neg hstop, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hexp, hnext⟩
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · refine checkExps_sound (n := n) (s := s) (e_act := e4)
            (by have := hge p4 (by simp); omega) (fun hc => ?_)
            70 1 p4 (by omega) (pow_one p4).symm he4 hexp hn_lt hnb
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
          rcases h222 with h2 | h22
          · exact hc.1 h2
          · exact hc.2 h22
        · exact ih n s p4 e4 (List.pairwise_cons.mp hpw).2 (fun x hx => hge x (by simp [hx]))
            hmem' he4 hn_lt hab hnb hnext h222

private lemma checkRem2_sound {q : ℕ} :
    ∀ (ps : List ℕ) (n s p3 p4 e3 e4 : ℕ),
      ps.Pairwise (· < ·) → (∀ x ∈ ps, 53 ≤ x) →
      p3 ∈ ps → p4 ∈ ps → p3 < p4 →
      1 ≤ e3 → 1 ≤ e4 → p3 ≤ 112 →
      n * p3 ^ e3 * p4 ^ e4 < LIMIT →
      2 * (n * p3 ^ e3 * p4 ^ e4) < s * sigmaPE p3 e3 * sigmaPE p4 e4 →
      badSigQ q (sigmaPE p3 e3) = false →
      badSigQ q (sigmaPE p4 e4) = false →
      checkRem2 q ps n s = true →
      (s * sigmaPE p3 e3 * sigmaPE p4 e4 = 2 * (n * p3 ^ e3 * p4 ^ e4) + 2 ∨
       s * sigmaPE p3 e3 * sigmaPE p4 e4 = 2 * (n * p3 ^ e3 * p4 ^ e4) + 22) →
      False := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _ _ _ _ hm; cases hm
  | cons p rest ih =>
    intro n s p3 p4 e3 e4 hpw hge hp3_m hp4_m hp34 he3 he4 hp3_ub hn_lt hab hnb3 hnb4 hchk h222
    rw [checkRem2] at hchk
    have hp_ge53 : 53 ≤ p := hge p (by simp)
    rw [List.mem_cons] at hp3_m hp4_m
    have hp_le3 : p ≤ p3 := by
      rcases hp3_m with rfl | hm'
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hpw).1 p3 hm')
    by_cases hlim : LIMIT ≤ n * p ^ 2
    · have h1 : p ≤ p3 ^ e3 := le_trans hp_le3 (le_self_pow₀ (by omega) (by omega))
      have h2 : p ≤ p4 ^ e4 := le_trans (by omega) (le_self_pow₀ (by omega) (by omega))
      have hpow : p ^ 2 ≤ p3 ^ e3 * p4 ^ e4 := by rw [pow_two]; exact Nat.mul_le_mul h1 h2
      have hlt' : n * (p3 ^ e3 * p4 ^ e4) < LIMIT := by simpa [mul_assoc] using hn_lt
      have : LIMIT ≤ n * (p3 ^ e3 * p4 ^ e4) := le_trans hlim (Nat.mul_le_mul_left n hpow)
      omega
    · rw [if_neg hlim] at hchk
      have hub : ¬ 112 < p := by omega
      rw [if_neg hub, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hexp, hnext⟩
      rcases hp3_m with rfl | hp3_rest
      · have hp4_rest : p4 ∈ rest := by
          rcases hp4_m with rfl | hm'
          · exact absurd hp34 (lt_irrefl _)
          · exact hm'
        have hp4_pos : 0 < p4 := by have := hge p4 (by simp [hp4_rest]); omega
        refine checkExps_sound (n := n) (s := s) (e_act := e3) (by omega) (fun hc => ?_)
          70 1 p3 (by omega) (pow_one p3).symm he3 hexp
          (lt_of_le_of_lt (Nat.le_mul_of_pos_right (n * p3 ^ e3) (pow_pos hp4_pos _)) hn_lt) hnb3
        exact checkRem1_sound rest (n * p3 ^ e3) (s * sigmaPE p3 e3) p4 e4
          (List.pairwise_cons.mp hpw).2 (fun x hx => hge x (by simp [hx]))
          hp4_rest he4 (by simpa [mul_assoc] using hn_lt) (by simpa [mul_assoc] using hab)
          hnb4 hc (by simpa [mul_assoc] using h222)
      · have hp4_rest : p4 ∈ rest := by
          rcases hp4_m with rfl | hm'
          · have := (List.pairwise_cons.mp hpw).1 p3 hp3_rest; omega
          · exact hm'
        exact ih n s p3 p4 e3 e4 (List.pairwise_cons.mp hpw).2 (fun x hx => hge x (by simp [hx]))
          hp3_rest hp4_rest hp34 he3 he4 hp3_ub hn_lt hab hnb3 hnb4 hnext h222

private lemma checkRem3_sound {q : ℕ} :
    ∀ (ps : List ℕ) (n s p2 p3 p4 e2 e3 e4 : ℕ),
      ps.Pairwise (· < ·) → (∀ x ∈ ps, 53 ≤ x) →
      p2 ∈ ps → p3 ∈ ps → p4 ∈ ps → p2 < p3 → p3 < p4 →
      1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 → p2 ≤ 86 → p3 ≤ 112 →
      n * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < LIMIT →
      2 * (n * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) < s * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 →
      badSigQ q (sigmaPE p2 e2) = false →
      badSigQ q (sigmaPE p3 e3) = false →
      badSigQ q (sigmaPE p4 e4) = false →
      checkRem3 q ps n s = true →
      (s * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 = 2 * (n * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + 2 ∨
       s * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 = 2 * (n * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + 22) →
      False := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _ _ _ _ _ _ hm; cases hm
  | cons p rest ih =>
    intro n s p2 p3 p4 e2 e3 e4 hpw hge hp2_m hp3_m hp4_m hp23 hp34 he2 he3 he4 hp2_ub hp3_ub hn_lt hab hnb2 hnb3 hnb4 hchk h222
    rw [checkRem3] at hchk
    have hp_ge53 : 53 ≤ p := hge p (by simp)
    rw [List.mem_cons] at hp2_m hp3_m hp4_m
    have hp_le2 : p ≤ p2 := by
      rcases hp2_m with rfl | hm'
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hpw).1 p2 hm')
    by_cases hlim : LIMIT ≤ n * p ^ 3
    · have h1 : p ≤ p2 ^ e2 := le_trans hp_le2 (le_self_pow₀ (by omega) (by omega))
      have h2 : p ≤ p3 ^ e3 := le_trans (by omega) (le_self_pow₀ (by omega) (by omega))
      have h3 : p ≤ p4 ^ e4 := le_trans (by omega) (le_self_pow₀ (by omega) (by omega))
      have hpow : p ^ 3 ≤ p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
        calc p ^ 3 = p * p * p := by ring
          _ ≤ p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      have hlt' : n * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4) < LIMIT := by simpa [mul_assoc] using hn_lt
      have : LIMIT ≤ n * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := le_trans hlim (Nat.mul_le_mul_left n hpow)
      omega
    · rw [if_neg hlim] at hchk
      have hub : ¬ 86 < p := by omega
      rw [if_neg hub, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hexp, hnext⟩
      rcases hp2_m with rfl | hp2_rest
      · have hp3_rest : p3 ∈ rest := by
          rcases hp3_m with rfl | hm'
          · exact absurd hp23 (lt_irrefl _)
          · exact hm'
        have hp4_rest : p4 ∈ rest := by
          rcases hp4_m with rfl | hm'
          · omega
          · exact hm'
        have hp3_pos : 0 < p3 := by have := hge p3 (by simp [hp3_rest]); omega
        have hp4_pos : 0 < p4 := by have := hge p4 (by simp [hp4_rest]); omega
        refine checkExps_sound (n := n) (s := s) (e_act := e2) (by omega) (fun hc => ?_)
          70 1 p2 (by omega) (pow_one p2).symm he2 hexp (by
            have h34 : 1 ≤ p3 ^ e3 * p4 ^ e4 := mul_pos (pow_pos hp3_pos _) (pow_pos hp4_pos _)
            have hle : n * p2 ^ e2 ≤ n * p2 ^ e2 * (p3 ^ e3 * p4 ^ e4) := Nat.le_mul_of_pos_right _ h34
            have hlt' : n * p2 ^ e2 * (p3 ^ e3 * p4 ^ e4) < LIMIT := by simpa [mul_assoc] using hn_lt
            exact lt_of_le_of_lt hle hlt') hnb2
        exact checkRem2_sound rest (n * p2 ^ e2) (s * sigmaPE p2 e2) p3 p4 e3 e4
          (List.pairwise_cons.mp hpw).2 (fun x hx => hge x (by simp [hx]))
          hp3_rest hp4_rest hp34 he3 he4 hp3_ub
          (by simpa [mul_assoc] using hn_lt) (by simpa [mul_assoc] using hab)
          hnb3 hnb4 hc (by simpa [mul_assoc] using h222)
      · have hp3_rest : p3 ∈ rest := by
          rcases hp3_m with rfl | hm'
          · have := (List.pairwise_cons.mp hpw).1 p2 hp2_rest; omega
          · exact hm'
        have hp4_rest : p4 ∈ rest := by
          rcases hp4_m with rfl | hm'
          · have := (List.pairwise_cons.mp hpw).1 p2 hp2_rest; omega
          · exact hm'
        exact ih n s p2 p3 p4 e2 e3 e4 (List.pairwise_cons.mp hpw).2 (fun x hx => hge x (by simp [hx]))
          hp2_rest hp3_rest hp4_rest hp23 hp34 he2 he3 he4 hp2_ub hp3_ub
          hn_lt hab hnb2 hnb3 hnb4 hnext h222

private lemma checkRem4_sound {q : ℕ} :
    ∀ (ps : List ℕ) (n s p1 p2 p3 p4 e1 e2 e3 e4 : ℕ),
      ps.Pairwise (· < ·) → (∀ x ∈ ps, 53 ≤ x) →
      p1 ∈ ps → p2 ∈ ps → p3 ∈ ps → p4 ∈ ps → p1 < p2 → p2 < p3 → p3 < p4 →
      1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 → p1 ≤ 74 → p2 ≤ 86 → p3 ≤ 112 →
      n * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < LIMIT →
      2 * (n * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
        s * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 →
      badSigQ q (sigmaPE p1 e1) = false →
      badSigQ q (sigmaPE p2 e2) = false →
      badSigQ q (sigmaPE p3 e3) = false →
      badSigQ q (sigmaPE p4 e4) = false →
      checkRem4 q ps n s = true →
      (s * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 =
        2 * (n * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + 2 ∨
       s * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 =
        2 * (n * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + 22) →
      False := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ hm; cases hm
  | cons p rest ih =>
    intro n s p1 p2 p3 p4 e1 e2 e3 e4 hpw hge hp1_m hp2_m hp3_m hp4_m hp12 hp23 hp34
      he1 he2 he3 he4 hp1_ub hp2_ub hp3_ub hn_lt hab hnb1 hnb2 hnb3 hnb4 hchk h222
    rw [checkRem4] at hchk
    have hp_ge53 : 53 ≤ p := hge p (by simp)
    rw [List.mem_cons] at hp1_m hp2_m hp3_m hp4_m
    have hp_le1 : p ≤ p1 := by
      rcases hp1_m with rfl | hm'
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hpw).1 p1 hm')
    by_cases hlim : LIMIT ≤ n * p ^ 4
    · have h1 : p ≤ p1 ^ e1 := le_trans hp_le1 (le_self_pow₀ (by omega) (by omega))
      have h2 : p ≤ p2 ^ e2 := le_trans (by omega) (le_self_pow₀ (by omega) (by omega))
      have h3 : p ≤ p3 ^ e3 := le_trans (by omega) (le_self_pow₀ (by omega) (by omega))
      have h4 : p ≤ p4 ^ e4 := le_trans (by omega) (le_self_pow₀ (by omega) (by omega))
      have hpow : p ^ 4 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
        calc p ^ 4 = p * p * p * p := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      have hlt' : n * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) < LIMIT := by simpa [mul_assoc] using hn_lt
      have : LIMIT ≤ n * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := le_trans hlim (Nat.mul_le_mul_left n hpow)
      omega
    · rw [if_neg hlim] at hchk
      have hub : ¬ 74 < p := by omega
      rw [if_neg hub, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hexp, hnext⟩
      rcases hp1_m with rfl | hp1_rest
      · have hp2_rest : p2 ∈ rest := by
          rcases hp2_m with rfl | hm'
          · exact absurd hp12 (lt_irrefl _)
          · exact hm'
        have hp3_rest : p3 ∈ rest := by
          rcases hp3_m with rfl | hm'
          · omega
          · exact hm'
        have hp4_rest : p4 ∈ rest := by
          rcases hp4_m with rfl | hm'
          · omega
          · exact hm'
        have hp2_pos : 0 < p2 := by have := hge p2 (by simp [hp2_rest]); omega
        have hp3_pos : 0 < p3 := by have := hge p3 (by simp [hp3_rest]); omega
        have hp4_pos : 0 < p4 := by have := hge p4 (by simp [hp4_rest]); omega
        refine checkExps_sound (n := n) (s := s) (e_act := e1) (by omega) (fun hc => ?_)
          70 1 p1 (by omega) (pow_one p1).symm he1 hexp (by
            have h234 : 1 ≤ p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
              mul_pos (mul_pos (pow_pos hp2_pos _) (pow_pos hp3_pos _)) (pow_pos hp4_pos _)
            have hle : n * p1 ^ e1 ≤ n * p1 ^ e1 * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := Nat.le_mul_of_pos_right _ h234
            have hlt' : n * p1 ^ e1 * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4) < LIMIT := by simpa [mul_assoc] using hn_lt
            exact lt_of_le_of_lt hle hlt') hnb1
        exact checkRem3_sound rest (n * p1 ^ e1) (s * sigmaPE p1 e1) p2 p3 p4 e2 e3 e4
          (List.pairwise_cons.mp hpw).2 (fun x hx => hge x (by simp [hx]))
          hp2_rest hp3_rest hp4_rest hp23 hp34 he2 he3 he4 hp2_ub hp3_ub
          (by simpa [mul_assoc] using hn_lt) (by simpa [mul_assoc] using hab)
          hnb2 hnb3 hnb4 hc (by simpa [mul_assoc] using h222)
      · have hp2_rest : p2 ∈ rest := by
          rcases hp2_m with rfl | hm'
          · have := (List.pairwise_cons.mp hpw).1 p1 hp1_rest; omega
          · exact hm'
        have hp3_rest : p3 ∈ rest := by
          rcases hp3_m with rfl | hm'
          · have := (List.pairwise_cons.mp hpw).1 p1 hp1_rest; omega
          · exact hm'
        have hp4_rest : p4 ∈ rest := by
          rcases hp4_m with rfl | hm'
          · have := (List.pairwise_cons.mp hpw).1 p1 hp1_rest; omega
          · exact hm'
        exact ih n s p1 p2 p3 p4 e1 e2 e3 e4 (List.pairwise_cons.mp hpw).2 (fun x hx => hge x (by simp [hx]))
          hp1_rest hp2_rest hp3_rest hp4_rest hp12 hp23 hp34 he1 he2 he3 he4 hp1_ub hp2_ub hp3_ub
          hn_lt hab hnb1 hnb2 hnb3 hnb4 hnext h222

private lemma cands724_ge53 : ∀ x ∈ cands724, 53 ≤ x := by
  intro x hx
  simp only [cands724, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hx
  exact hx.2.1

private lemma refute_delta_2_22
    {q a b c p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hq : q = 43 ∨ q = 47 ∨ q = 53)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_53 : 53 ≤ p1) (hp12 : p1 < p2) (hp23 : p2 < p3) (hp34 : p3 < p4)
    (hp1_ub : p1 ≤ 74) (hp2_ub : p2 ≤ 86) (hp3_ub : p3 ≤ 112) (hp4_ub : p4 ≤ 723)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn_lt : 3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < LIMIT)
    (hnb5 : badSigQ q (sigmaPE 5 a) = false)
    (hnb41 : badSigQ q (sigmaPE 41 b) = false)
    (hnbq : badSigQ q (sigmaPE q c) = false)
    (hnb1 : badSigQ q (sigmaPE p1 e1) = false)
    (hnb2 : badSigQ q (sigmaPE p2 e2) = false)
    (hnb3 : badSigQ q (sigmaPE p3 e3) = false)
    (hnb4 : badSigQ q (sigmaPE p4 e4) = false)
    (h222 : 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 =
      2 * (3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + 2 ∨
      13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 =
      2 * (3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + 22) :
    False := by
  have hp1_m := mem_cands724 hp1 hp1_53 (by omega)
  have hp2_m := mem_cands724 hp2 (by omega) (by omega)
  have hp3_m := mem_cands724 hp3 (by omega) (by omega)
  have hp4_m := mem_cands724 hp4 (by omega) (by omega)
  have htail_ge : 53 * 59 * 61 * 67 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    have h1 : 53 ≤ p1 ^ e1 := le_trans hp1_53 (le_self_pow₀ (by omega) (by omega))
    have hp2_59 : 59 ≤ p2 := by
      by_contra h
      have hlt : p2 < 59 := Nat.lt_of_not_ge h
      have hge : 54 ≤ p2 := by omega
      interval_cases p2 <;> norm_num at hp2
    have h2 : 59 ≤ p2 ^ e2 := le_trans hp2_59 (le_self_pow₀ (by omega) (by omega))
    have hp3_61 : 61 ≤ p3 := by
      by_contra h
      have hlt : p3 < 61 := Nat.lt_of_not_ge h
      have hge : 60 ≤ p3 := by omega
      interval_cases p3; norm_num at hp3
    have h3 : 61 ≤ p3 ^ e3 := le_trans hp3_61 (le_self_pow₀ (by omega) (by omega))
    have hp4_67 : 67 ≤ p4 := by
      by_contra h
      have hlt : p4 < 67 := Nat.lt_of_not_ge h
      have hge : 62 ≤ p4 := by omega
      interval_cases p4 <;> norm_num at hp4
    have h4 : 67 ≤ p4 ^ e4 := le_trans hp4_67 (le_self_pow₀ (by omega) (by omega))
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hab : 2 * (3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
      13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 := by
    rcases h222 with h | h <;> omega
  have hrem_ok : checkRem4 q cands724 (3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c)
      (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c) = true := by
    have h_a_ok : checkA q 35 2 = true := by
      rcases hq with rfl | rfl | rfl
      · exact checkAll222_ok.1
      · exact checkAll222_ok.2.1
      · exact checkAll222_ok.2.2
    have h_b_ok : ∀ fuel a0, a0 ≤ a →
        checkA q fuel a0 = true →
        9 * 5 ^ a * 41 * q * 53 * 59 * 61 * 67 < LIMIT →
        checkB q a (9 * 5 ^ a) (13 * sigmaPE 5 a) 20 1 = true := by
      intro fuel
      induction fuel with
      | zero => intro a0 _ h; simp [checkA] at h
      | succ fuel ih =>
        intro a0 ha0 hchk hlim_a
        rw [checkA] at hchk
        by_cases hlim : LIMIT ≤ 9 * 5 ^ a0 * 41 * q * 53 * 59 * 61 * 67
        · have ha_le : 5 ^ a0 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha0
          have : LIMIT ≤ 9 * 5 ^ a * 41 * q * 53 * 59 * 61 * 67 :=
            le_trans hlim (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left 9 ha_le)))))))
          omega
        · rw [if_neg hlim, Bool.and_eq_true] at hchk
          rcases hchk with ⟨hok, hrec⟩
          by_cases hae : a = a0
          · subst hae
            rwa [if_neg (by simp [hnb5])] at hok
          · exact ih (a0 + 1) (by omega) hrec hlim_a
    have h_c_ok : ∀ fuel b0, b0 ≤ b →
        checkB q a (9 * 5 ^ a) (13 * sigmaPE 5 a) fuel b0 = true →
        9 * 5 ^ a * 41 ^ b * q * 53 * 59 * 61 * 67 < LIMIT →
        checkC q (9 * 5 ^ a * 41 ^ b) (13 * sigmaPE 5 a * sigmaPE 41 b) 20 1 = true := by
      intro fuel
      induction fuel with
      | zero => intro b0 _ h; simp [checkB] at h
      | succ fuel ih =>
        intro b0 hb0 hchk hlim_b
        rw [checkB] at hchk
        by_cases hlim : LIMIT ≤ 9 * 5 ^ a * 41 ^ b0 * q * 53 * 59 * 61 * 67
        · have hb_le : 41 ^ b0 ≤ 41 ^ b := Nat.pow_le_pow_right (by decide) hb0
          have : LIMIT ≤ 9 * 5 ^ a * 41 ^ b * q * 53 * 59 * 61 * 67 :=
            le_trans hlim (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb_le))))))
          omega
        · rw [if_neg hlim, Bool.and_eq_true] at hchk
          rcases hchk with ⟨hok, hrec⟩
          by_cases hbe : b = b0
          · subst hbe
            rwa [if_neg (by simp [hnb41])] at hok
          · exact ih (b0 + 1) (by omega) hrec hlim_b
    have h_rem_from_c : ∀ fuel c0, c0 ≤ c →
        checkC q (9 * 5 ^ a * 41 ^ b) (13 * sigmaPE 5 a * sigmaPE 41 b) fuel c0 = true →
        9 * 5 ^ a * 41 ^ b * q ^ c * 53 * 59 * 61 * 67 < LIMIT →
        checkRem4 q cands724 (3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c)
          (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c) = true := by
      intro fuel
      induction fuel with
      | zero => intro c0 _ h; simp [checkC] at h
      | succ fuel ih =>
        intro c0 hc0 hchk hlim_c
        rw [checkC] at hchk
        by_cases hlim : LIMIT ≤ 9 * 5 ^ a * 41 ^ b * q ^ c0 * 53 * 59 * 61 * 67
        · have hc_le : q ^ c0 ≤ q ^ c := Nat.pow_le_pow_right (by rcases hq with rfl | rfl | rfl <;> omega) hc0
          have : LIMIT ≤ 9 * 5 ^ a * 41 ^ b * q ^ c * 53 * 59 * 61 * 67 :=
            le_trans hlim (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc_le)))))
          omega
        · rw [if_neg hlim, Bool.and_eq_true] at hchk
          rcases hchk with ⟨hok, hrec⟩
          by_cases hce : c = c0
          · subst hce
            rw [if_neg (by simp [hnbq])] at hok
            simpa [show (3 ^ 2 : ℕ) = 9 by norm_num] using hok
          · exact ih (c0 + 1) (by omega) hrec hlim_c
    have h41_le : 41 ≤ 41 ^ b := le_self_pow₀ (by decide) (by omega)
    have hq_le : q ≤ q ^ c := le_self_pow₀ (by rcases hq with rfl | rfl | rfl <;> omega) (by omega)
    have hn_base_c : 9 * 5 ^ a * 41 ^ b * q ^ c * 53 * 59 * 61 * 67 < LIMIT := by
      calc 9 * 5 ^ a * 41 ^ b * q ^ c * 53 * 59 * 61 * 67
          = (3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c) * (53 * 59 * 61 * 67) := by ring
        _ ≤ (3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :=
            Nat.mul_le_mul_left _ htail_ge
        _ = 3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
        _ < LIMIT := hn_lt
    have hn_base_b : 9 * 5 ^ a * 41 ^ b * q * 53 * 59 * 61 * 67 < LIMIT := by
      have t1 : (9 * 5 ^ a * 41 ^ b) * q * 53 * 59 * 61 * 67 ≤
          (9 * 5 ^ a * 41 ^ b) * q ^ c * 53 * 59 * 61 * 67 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq_le))))
      exact lt_of_le_of_lt t1 hn_base_c
    have hn_base_a : 9 * 5 ^ a * 41 * q * 53 * 59 * 61 * 67 < LIMIT := by
      have t1 : (9 * 5 ^ a) * 41 * q * 53 * 59 * 61 * 67 ≤
          (9 * 5 ^ a) * 41 ^ b * q * 53 * 59 * 61 * 67 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h41_le)))))
      exact lt_of_le_of_lt t1 hn_base_b
    exact h_rem_from_c 20 1 hc
      (h_c_ok 20 1 hb (h_b_ok 35 2 ha h_a_ok hn_base_a) hn_base_b)
      hn_base_c
  exact checkRem4_sound cands724 (3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c)
    (13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c) p1 p2 p3 p4 e1 e2 e3 e4
    cands724_pairwise cands724_ge53 hp1_m hp2_m hp3_m hp4_m hp12 hp23 hp34
    he1 he2 he3 he4 hp1_ub hp2_ub hp3_ub
    (by simpa [mul_assoc] using hn_lt) (by simpa [mul_assoc] using hab)
    hnb1 hnb2 hnb3 hnb4 hrem_ok (by simpa [mul_assoc] using h222)

/- Part 5: Unified refutation for q in {43, 47, 53} and dispatch for H1 -/

private lemma refute_q_branch
    {q a b c p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hq : q = 43 ∨ q = 47 ∨ q = 53)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3) (hp4_odd : Odd p4)
    (hp1_53 : 53 ≤ p1) (hq_p1 : q < p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn_lt : 3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < LIMIT)
    (hweird : (3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird) :
    False := by
  have hqp : q.Prime := by rcases hq with rfl | rfl | rfl <;> norm_num
  have hq_odd : Odd q := by rcases hq with rfl | rfl | rfl <;> decide
  have hq_43 : 43 ≤ q := by rcases hq with rfl | rfl | rfl <;> omega
  have hp2_59 : 59 ≤ p2 := by
    by_contra h
    have hlt : p2 < 59 := Nat.lt_of_not_ge h
    have hge : 55 ≤ p2 := by omega
    interval_cases p2 <;> norm_num at hp2
  have hp3_61 : 61 ≤ p3 := by omega
  have hp4_67 : 67 ≤ p4 := by
    by_contra h
    have hlt : p4 < 67 := Nat.lt_of_not_ge h
    have hge : 63 ≤ p4 := by omega
    interval_cases p4 <;> norm_num at hp4
  set mb := 3 ^ 2 * 5 ^ a * 41 ^ b * q ^ c
  set m1 := mb * p1 ^ e1
  set m2 := m1 * p2 ^ e2
  set m3 := m2 * p3 ^ e3
  set n := m3 * p4 ^ e4
  have hmb_pos : 0 < mb := by positivity
  have hm1_pos : 0 < m1 := by have := hp1.pos; positivity
  have hm2_pos : 0 < m2 := by have := hp2.pos; positivity
  have hm3_pos : 0 < m3 := by have := hp3.pos; positivity
  have hn_pos : 0 < n := by have := hp4.pos; positivity
  have h3p : Nat.Prime 3 := by norm_num
  have h5p : Nat.Prime 5 := by norm_num
  have h41p : Nat.Prime 41 := by norm_num
  have cop_pow : ∀ {r s k : ℕ}, r.Prime → s.Prime → r ≠ s → Nat.Coprime (r ^ k) s :=
    fun hr hs hne => ((Nat.coprime_primes hr hs).mpr hne).pow_left _
  have hcop_mb : ∀ {p : ℕ}, p.Prime → p1 ≤ p → Nat.Coprime mb p := by
    intro p hp hp_ge
    have hq_ne : q ≠ p := by omega
    have c1 : Nat.Coprime (3 ^ 2 * 5 ^ a * 41 ^ b) p :=
      ((cop_pow h3p hp (by omega)).mul_left (cop_pow h5p hp (by omega))).mul_left (cop_pow h41p hp (by omega))
    exact c1.mul_left (cop_pow hqp hp hq_ne)
  have hcop_m1_p2 : Nat.Coprime m1 p2 := (hcop_mb hp2 (by omega)).mul_left (cop_pow hp1 hp2 (by omega))
  have hcop_m2_p3 : Nat.Coprime m2 p3 :=
    ((hcop_mb hp3 (by omega)).mul_left (cop_pow hp1 hp3 (by omega))).mul_left (cop_pow hp2 hp3 (by omega))
  have hcop_m3_p4 : Nat.Coprime m3 p4 :=
    (((hcop_mb hp4 (by omega)).mul_left (cop_pow hp1 hp4 (by omega))).mul_left
      (cop_pow hp2 hp4 (by omega))).mul_left (cop_pow hp3 hp4 (by omega))
  have hsig_mb : ∑ x ∈ mb.divisors, x = 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c := by
    have c1 : Nat.Coprime (3 ^ 2) (5 ^ a) := (cop_pow h3p h5p (by decide)).pow_right _
    have c2 : Nat.Coprime (3 ^ 2 * 5 ^ a) (41 ^ b) :=
      ((cop_pow h3p h41p (by decide)).mul_left (cop_pow h5p h41p (by decide))).pow_right _
    have c3 : Nat.Coprime (3 ^ 2 * 5 ^ a * 41 ^ b) (q ^ c) :=
      (((cop_pow h3p hqp (by rcases hq with rfl | rfl | rfl <;> omega)).mul_left
        (cop_pow h5p hqp (by rcases hq with rfl | rfl | rfl <;> omega))).mul_left
        (cop_pow h41p hqp (by rcases hq with rfl | rfl | rfl <;> omega))).pow_right _
    dsimp only [mb]
    rw [sum_divisors_mul_coprime c3, sum_divisors_mul_coprime c2, sum_divisors_mul_coprime c1,
      sum_divisors_prime_pow_eq 3 2 h3p, sum_divisors_prime_pow_eq 5 a h5p,
      sum_divisors_prime_pow_eq 41 b h41p, sum_divisors_prime_pow_eq q c hqp]
    have h13 : sigmaPE 3 2 = 13 := by decide
    rw [h13]
  have hsig_m1 : ∑ x ∈ m1.divisors, x = (∑ x ∈ mb.divisors, x) * sigmaPE p1 e1 := by
    dsimp only [m1]
    rw [sum_divisors_mul_coprime ((hcop_mb hp1 le_rfl).pow_right e1), sum_divisors_prime_pow_eq p1 e1 hp1]
  have hsig_m2 : ∑ x ∈ m2.divisors, x = (∑ x ∈ m1.divisors, x) * sigmaPE p2 e2 := by
    dsimp only [m2]
    rw [sum_divisors_mul_coprime (hcop_m1_p2.pow_right e2), sum_divisors_prime_pow_eq p2 e2 hp2]
  have hsig_m3 : ∑ x ∈ m3.divisors, x = (∑ x ∈ m2.divisors, x) * sigmaPE p3 e3 := by
    dsimp only [m3]
    rw [sum_divisors_mul_coprime (hcop_m2_p3.pow_right e3), sum_divisors_prime_pow_eq p3 e3 hp3]
  have hsig_n : ∑ x ∈ n.divisors, x = (∑ x ∈ m3.divisors, x) * sigmaPE p4 e4 := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime (hcop_m3_p4.pow_right e4), sum_divisors_prime_pow_eq p4 e4 hp4]
  have hsig_prod : ∑ x ∈ n.divisors, x =
      13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 := by
    rw [hsig_n, hsig_m3, hsig_m2, hsig_m1, hsig_mb]
  have hAb_div : 2 * n < ∑ x ∈ n.divisors, x := by
    have h : n < ∑ i ∈ n.properDivisors, i := hweird.1
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  set Δ := (∑ x ∈ n.divisors, x) - 2 * n
  have hΔ_pos : 0 < Δ := by omega
  have hΔ_eq : Δ + 2 * n = ∑ x ∈ n.divisors, x := by omega
  have hΔ_lt : 100 * Δ < 5 * n := by
    have h5 := sigmaPE_mul_sub_lt 5 a (by decide)
    have h41 := sigmaPE_mul_sub_lt 41 b (by decide)
    have hq_lt := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 43) hq_43 c
    have h1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 53) hp1_53 e1
    have h2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 59) hp2_59 e2
    have h3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 61) hp3_61 e3
    have h4 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 67) hp4_67 e4
    have hmul := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5 h41) hq_lt) h1) h2) h3) h4
    have hconst : 100 * (13 * 5 * 41 * 43 * 53 * 59 * 61 * 67) ≤
        205 * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 66) := by norm_num
    have hfin : (100 * ∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 66) <
        (205 * n) * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 66) := by
      calc (100 * ∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 66)
          = 100 * 13 * 9 * ((sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE q c * 42) *
              (sigmaPE p1 e1 * 52) * (sigmaPE p2 e2 * 58) * (sigmaPE p3 e3 * 60) * (sigmaPE p4 e4 * 66)) := by
            rw [hsig_prod]; ring
        _ < 100 * 13 * 9 * ((5 * 5 ^ a) * (41 * 41 ^ b) * (43 * q ^ c) *
              (53 * p1 ^ e1) * (59 * p2 ^ e2) * (61 * p3 ^ e3) * (67 * p4 ^ e4)) :=
            Nat.mul_lt_mul_of_pos_left hmul (by decide)
        _ = (100 * (13 * 5 * 41 * 43 * 53 * 59 * 61 * 67)) * n := by dsimp only [n, m3, m2, m1, mb]; ring
        _ ≤ (205 * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 66)) * n := Nat.mul_le_mul_right n hconst
        _ = (205 * n) * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 66) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hp1_ub : p1 ≤ 74 := by
    by_contra h
    have hge : 75 ≤ p1 := Nat.lt_of_not_ge h
    have h5 := sigmaPE_mul_sub_lt 5 a (by decide)
    have h41 := sigmaPE_mul_sub_lt 41 b (by decide)
    have hq_lt := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 43) hq_43 c
    have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (by decide : 2 ≤ 75) (by omega) e1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (by decide : 2 ≤ 75) (by omega) e2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (by decide : 2 ≤ 75) (by omega) e3
    have h4 := sigmaPE_mul_sub_lt_of_le (p := p4) (by decide : 2 ≤ 75) (by omega) e4
    have hmul := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5 h41) hq_lt) h1) h2) h3) h4
    have hconst : 13 * 5 * 41 * 43 * 75 ^ 4 ≤ 2 * (9 * 4 * 40 * 42 * 74 ^ 4) := by norm_num
    have hfin : (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 74 ^ 4) <
        (2 * n) * (9 * 4 * 40 * 42 * 74 ^ 4) := by
      calc (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 74 ^ 4)
          = 13 * 9 * ((sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE q c * 42) *
              (sigmaPE p1 e1 * 74) * (sigmaPE p2 e2 * 74) * (sigmaPE p3 e3 * 74) * (sigmaPE p4 e4 * 74)) := by
            rw [hsig_prod]; ring
        _ < 13 * 9 * ((5 * 5 ^ a) * (41 * 41 ^ b) * (43 * q ^ c) *
              (75 * p1 ^ e1) * (75 * p2 ^ e2) * (75 * p3 ^ e3) * (75 * p4 ^ e4)) :=
            Nat.mul_lt_mul_of_pos_left hmul (by decide)
        _ = (13 * 5 * 41 * 43 * 75 ^ 4) * n := by dsimp only [n, m3, m2, m1, mb]; ring
        _ ≤ (2 * (9 * 4 * 40 * 42 * 74 ^ 4)) * n := Nat.mul_le_mul_right n hconst
        _ = (2 * n) * (9 * 4 * 40 * 42 * 74 ^ 4) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hp2_ub : p2 ≤ 86 := by
    by_contra h
    have hge : 87 ≤ p2 := Nat.lt_of_not_ge h
    have h5 := sigmaPE_mul_sub_lt 5 a (by decide)
    have h41 := sigmaPE_mul_sub_lt 41 b (by decide)
    have hq_lt := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 43) hq_43 c
    have h1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 53) hp1_53 e1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (by decide : 2 ≤ 87) (by omega) e2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (by decide : 2 ≤ 87) (by omega) e3
    have h4 := sigmaPE_mul_sub_lt_of_le (p := p4) (by decide : 2 ≤ 87) (by omega) e4
    have hmul := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5 h41) hq_lt) h1) h2) h3) h4
    have hconst : 13 * 5 * 41 * 43 * 53 * 87 ^ 3 ≤ 2 * (9 * 4 * 40 * 42 * 52 * 86 ^ 3) := by norm_num
    have hfin : (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 52 * 86 ^ 3) <
        (2 * n) * (9 * 4 * 40 * 42 * 52 * 86 ^ 3) := by
      calc (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 52 * 86 ^ 3)
          = 13 * 9 * ((sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE q c * 42) *
              (sigmaPE p1 e1 * 52) * (sigmaPE p2 e2 * 86) * (sigmaPE p3 e3 * 86) * (sigmaPE p4 e4 * 86)) := by
            rw [hsig_prod]; ring
        _ < 13 * 9 * ((5 * 5 ^ a) * (41 * 41 ^ b) * (43 * q ^ c) *
              (53 * p1 ^ e1) * (87 * p2 ^ e2) * (87 * p3 ^ e3) * (87 * p4 ^ e4)) :=
            Nat.mul_lt_mul_of_pos_left hmul (by decide)
        _ = (13 * 5 * 41 * 43 * 53 * 87 ^ 3) * n := by dsimp only [n, m3, m2, m1, mb]; ring
        _ ≤ (2 * (9 * 4 * 40 * 42 * 52 * 86 ^ 3)) * n := Nat.mul_le_mul_right n hconst
        _ = (2 * n) * (9 * 4 * 40 * 42 * 52 * 86 ^ 3) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hp3_ub : p3 ≤ 112 := by
    by_contra h
    have hge : 113 ≤ p3 := Nat.lt_of_not_ge h
    have h5 := sigmaPE_mul_sub_lt 5 a (by decide)
    have h41 := sigmaPE_mul_sub_lt 41 b (by decide)
    have hq_lt := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 43) hq_43 c
    have h1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 53) hp1_53 e1
    have h2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 59) hp2_59 e2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (by decide : 2 ≤ 113) (by omega) e3
    have h4 := sigmaPE_mul_sub_lt_of_le (p := p4) (by decide : 2 ≤ 113) (by omega) e4
    have hmul := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5 h41) hq_lt) h1) h2) h3) h4
    have hconst : 13 * 5 * 41 * 43 * 53 * 59 * 113 ^ 2 ≤ 2 * (9 * 4 * 40 * 42 * 52 * 58 * 112 ^ 2) := by norm_num
    have hfin : (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 52 * 58 * 112 ^ 2) <
        (2 * n) * (9 * 4 * 40 * 42 * 52 * 58 * 112 ^ 2) := by
      calc (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 52 * 58 * 112 ^ 2)
          = 13 * 9 * ((sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE q c * 42) *
              (sigmaPE p1 e1 * 52) * (sigmaPE p2 e2 * 58) * (sigmaPE p3 e3 * 112) * (sigmaPE p4 e4 * 112)) := by
            rw [hsig_prod]; ring
        _ < 13 * 9 * ((5 * 5 ^ a) * (41 * 41 ^ b) * (43 * q ^ c) *
              (53 * p1 ^ e1) * (59 * p2 ^ e2) * (113 * p3 ^ e3) * (113 * p4 ^ e4)) :=
            Nat.mul_lt_mul_of_pos_left hmul (by decide)
        _ = (13 * 5 * 41 * 43 * 53 * 59 * 113 ^ 2) * n := by dsimp only [n, m3, m2, m1, mb]; ring
        _ ≤ (2 * (9 * 4 * 40 * 42 * 52 * 58 * 112 ^ 2)) * n := Nat.mul_le_mul_right n hconst
        _ = (2 * n) * (9 * 4 * 40 * 42 * 52 * 58 * 112 ^ 2) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hp4_ub : p4 ≤ 723 := by
    by_contra h
    have hge : 724 ≤ p4 := Nat.lt_of_not_ge h
    have h5 := sigmaPE_mul_sub_lt 5 a (by decide)
    have h41 := sigmaPE_mul_sub_lt 41 b (by decide)
    have hq_lt := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 43) hq_43 c
    have h1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 53) hp1_53 e1
    have h2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 59) hp2_59 e2
    have h3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 61) hp3_61 e3
    have h4 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 724) (by omega) e4
    have hmul := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5 h41) hq_lt) h1) h2) h3) h4
    have hconst : 13 * 5 * 41 * 43 * 53 * 59 * 61 * 724 ≤
        2 * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 723) := by norm_num
    have hfin : (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 723) <
        (2 * n) * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 723) := by
      calc (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 723)
          = 13 * 9 * ((sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE q c * 42) *
              (sigmaPE p1 e1 * 52) * (sigmaPE p2 e2 * 58) * (sigmaPE p3 e3 * 60) * (sigmaPE p4 e4 * 723)) := by
            rw [hsig_prod]; ring
        _ < 13 * 9 * ((5 * 5 ^ a) * (41 * 41 ^ b) * (43 * q ^ c) *
              (53 * p1 ^ e1) * (59 * p2 ^ e2) * (61 * p3 ^ e3) * (724 * p4 ^ e4)) :=
            Nat.mul_lt_mul_of_pos_left hmul (by decide)
        _ = (13 * 5 * 41 * 43 * 53 * 59 * 61 * 724) * n := by dsimp only [n, m3, m2, m1, mb]; ring
        _ ≤ (2 * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 723)) * n := Nat.mul_le_mul_right n hconst
        _ = (2 * n) * (9 * 4 * 40 * 42 * 52 * 58 * 60 * 723) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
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
  have hΔ_le_36 : Δ ≤ 36 := by
    by_contra h
    have h37 : 37 ≤ Δ := Nat.lt_of_not_ge h
    set U_b := U0 * 5 ^ (a - 2) * 41 ^ (b - 1) * q ^ (c - 1)
    have hUb_ge : 348032 ≤ U_b := by
      have h1 : 348032 ≤ U0 * 5 ^ (a - 2) := Nat.le_mul_of_pos_right U0 (pow_pos (by decide : 0 < 5) _)
      have h2 : 348032 ≤ U0 * 5 ^ (a - 2) * 41 ^ (b - 1) :=
        h1.trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 41) _))
      exact h2.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
    have hcov_b : Covers mb.divisors 37 U_b := covers_base_q hq ha hb hc
    have hcov_1 : Covers m1.divisors 37 (U_b * p1 ^ e1) :=
      covers_mul_coprime_prime_pow (by omega) hp1 (hcop_mb hp1 le_rfl) hcov_b (by omega) e1
    have hU1_ge : 348032 ≤ U_b * p1 ^ e1 :=
      hUb_ge.trans (Nat.le_mul_of_pos_right _ (pow_pos hp1.pos _))
    have hcov_2 : Covers m2.divisors 37 (U_b * p1 ^ e1 * p2 ^ e2) :=
      covers_mul_coprime_prime_pow (by omega) hp2 hcop_m1_p2 hcov_1 (by omega) e2
    have hU2_ge : 348032 ≤ U_b * p1 ^ e1 * p2 ^ e2 :=
      hU1_ge.trans (Nat.le_mul_of_pos_right _ (pow_pos hp2.pos _))
    have hcov_3 : Covers m3.divisors 37 (U_b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) :=
      covers_mul_coprime_prime_pow (by omega) hp3 hcop_m2_p3 hcov_2 (by omega) e3
    have hU3_ge : 348032 ≤ U_b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
      hU2_ge.trans (Nat.le_mul_of_pos_right _ (pow_pos hp3.pos _))
    have hcov_n : Covers n.divisors 37 (U_b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :=
      covers_mul_coprime_prime_pow (by omega) hp4 hcop_m3_p4 hcov_3 (by omega) e4
    set M0 := 3 ^ 2 * 5 ^ 2 * 41 ^ 1 * q ^ 1
    have hM0_pos : 0 < M0 := by rcases hq with rfl | rfl | rfl <;> positivity
    have hU_rel : M0 * U_b = U0 * mb := by
      have ha' : 2 + (a - 2) = a := by omega
      have hb' : 1 + (b - 1) = b := by omega
      have hc' : 1 + (c - 1) = c := by omega
      calc M0 * U_b
          = U0 * (3 ^ 2 * (5 ^ 2 * 5 ^ (a - 2)) * (41 ^ 1 * 41 ^ (b - 1)) * (q ^ 1 * q ^ (c - 1))) := by
              dsimp only [M0, U_b]; ring
        _ = U0 * (3 ^ 2 * 5 ^ (2 + (a - 2)) * 41 ^ (1 + (b - 1)) * q ^ (1 + (c - 1))) := by
              rw [← pow_add, ← pow_add, ← pow_add]
        _ = U0 * mb := by rw [ha', hb', hc']
    have hM0_bound : 5 * M0 ≤ 100 * U0 := by
      rcases hq with rfl | rfl | rfl <;> norm_num [M0, U0]
    have hΔ_le_Un : Δ ≤ U_b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have h1 : 100 * M0 * Δ < 100 * M0 * (U_b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
        calc 100 * M0 * Δ = M0 * (100 * Δ) := by ring
          _ < M0 * (5 * n) := Nat.mul_lt_mul_of_pos_left hΔ_lt hM0_pos
          _ = (5 * M0) * n := by ring
          _ ≤ (100 * U0) * n := Nat.mul_le_mul_right n hM0_bound
          _ = 100 * (U0 * mb) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
                dsimp only [n, m3, m2, m1]; ring
          _ = 100 * (M0 * U_b) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by rw [← hU_rel]
          _ = 100 * M0 * (U_b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
    rcases hcov_n Δ h37 hΔ_le_Un with ⟨s, hs, hsum⟩
    exact hnot_sub s hs hsum
  have hsig_even : (∑ x ∈ n.divisors, x) % 2 = 0 := by
    by_contra hodd
    have hodd' : (∑ x ∈ n.divisors, x) % 2 = 1 := by omega
    rw [hsig_prod] at hodd'
    have ⟨h7, hs4⟩ := mod_two_eq_one_of_mul hodd'
    have ⟨h6, hs3⟩ := mod_two_eq_one_of_mul h7
    have ⟨h5, hs2⟩ := mod_two_eq_one_of_mul h6
    have ⟨h4, hs1⟩ := mod_two_eq_one_of_mul h5
    have ⟨h3, hsq⟩ := mod_two_eq_one_of_mul h4
    have ⟨h2, hs41⟩ := mod_two_eq_one_of_mul h3
    have ⟨_, hs5⟩ := mod_two_eq_one_of_mul h2
    rw [sigmaPE_mod_two (by decide)] at hs5 hs41
    rw [sigmaPE_mod_two (Nat.odd_iff.mp hq_odd)] at hsq
    rw [sigmaPE_mod_two (Nat.odd_iff.mp hp1_odd)] at hs1
    rw [sigmaPE_mod_two (Nat.odd_iff.mp hp2_odd)] at hs2
    rw [sigmaPE_mod_two (Nat.odd_iff.mp hp3_odd)] at hs3
    rw [sigmaPE_mod_two (Nat.odd_iff.mp hp4_odd)] at hs4
    have hb2 : 2 ≤ b := by omega
    have hc2 : 2 ≤ c := by omega
    have he12 : 2 ≤ e1 := by omega
    have he22 : 2 ≤ e2 := by omega
    have he32 : 2 ≤ e3 := by omega
    have he42 : 2 ≤ e4 := by omega
    have hbig_n : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 ≤ n := by
      have t1 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) ha))
        (Nat.pow_le_pow_right (by decide : 0 < 41) hb2)
      have t2 := Nat.mul_le_mul t1 ((Nat.pow_le_pow_left hq_43 2).trans (Nat.pow_le_pow_right (by omega) hc2))
      have t3 := Nat.mul_le_mul t2 ((Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12))
      have t4 := Nat.mul_le_mul t3 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
      have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
      exact Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp4_67 2).trans (Nat.pow_le_pow_right (by omega) he42))
    have hlim_c : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 := by norm_num [LIMIT]
    omega
  have hΔ_even : Even Δ := by rw [Nat.even_iff]; omega
  have h225_dvd_n : 225 ∣ n := by
    have h1 : 3 ^ 2 * 5 ^ 2 ∣ 3 ^ 2 * 5 ^ a := Nat.mul_dvd_mul_left 9 (Nat.pow_dvd_pow 5 ha)
    have h2 : 225 ∣ mb := dvd_trans h1 (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
    exact dvd_trans h2 (dvd_trans (dvd_mul_right mb _) (dvd_trans (dvd_mul_right m1 _)
      (dvd_trans (dvd_mul_right m2 _) (dvd_mul_right m3 _))))
  have hΔ_cases : Δ = 2 ∨ Δ = 22 ∨ Δ = 36 := by
    by_contra h
    have h4 : 4 ≤ Δ := by rcases hΔ_even with ⟨r, hr⟩; omega
    have h34 : Δ ≤ 34 := by rcases hΔ_even with ⟨r, hr⟩; omega
    have hne22 : Δ ≠ 22 := by omega
    rcases small_evens_cover h225_dvd_n (by omega) Δ hΔ_even h4 h34 hne22 with ⟨s, hs, hsum⟩
    exact hnot_sub s hs hsum
  rcases hΔ_cases with h2 | h22 | h36
  · have hΔ_2_22 : Δ = 2 ∨ Δ = 22 := Or.inl h2
    have hndvd_sig : ∀ r, r ∣ n → ¬ r ∣ 2 → ¬ r ∣ 22 → ¬ r ∣ ∑ x ∈ n.divisors, x := by
      intro r hrn hr2 hr22 hrs
      have hrΔ : r ∣ Δ := (Nat.dvd_add_left (dvd_mul_of_dvd_right hrn 2)).mp (hΔ_eq.symm ▸ hrs)
      rcases hΔ_2_22 with h | h <;> rw [h] at hrΔ
      · exact hr2 hrΔ
      · exact hr22 hrΔ
    have h3_dvd_n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 225) h225_dvd_n
    have h5_dvd_n : 5 ∣ n := dvd_trans (by decide : 5 ∣ 225) h225_dvd_n
    have h41_dvd_n : 41 ∣ n := by
      have : 41 ∣ mb := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 41 (by omega)) _) _
      exact dvd_trans this (dvd_trans (dvd_mul_right mb _) (dvd_trans (dvd_mul_right m1 _)
        (dvd_trans (dvd_mul_right m2 _) (dvd_mul_right m3 _))))
    have hq_dvd_n : q ∣ n := by
      have : q ∣ mb := dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
      exact dvd_trans this (dvd_trans (dvd_mul_right mb _) (dvd_trans (dvd_mul_right m1 _)
        (dvd_trans (dvd_mul_right m2 _) (dvd_mul_right m3 _))))
    have h3_ndvd := hndvd_sig 3 h3_dvd_n (by decide) (by decide)
    have h5_ndvd := hndvd_sig 5 h5_dvd_n (by decide) (by decide)
    have h41_ndvd := hndvd_sig 41 h41_dvd_n (by decide) (by decide)
    have hq_ndvd := hndvd_sig q hq_dvd_n (by rcases hq with rfl | rfl | rfl <;> decide)
      (by rcases hq with rfl | rfl | rfl <;> decide)
    have hnb_of_dvd : ∀ f, f ∣ ∑ x ∈ n.divisors, x → badSigQ q f = false := by
      intro f hf
      unfold badSigQ
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨⟨⟨fun h => h3_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf),
        fun h => h5_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩,
        fun h => h41_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩,
        fun h => hq_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩
    exact refute_delta_2_22 hq ha hb hc hp1 hp2 hp3 hp4 hp1_53
      (by omega) (by omega) (by omega) hp1_ub hp2_ub hp3_ub hp4_ub he1 he2 he3 he4 hn_lt
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 41 b * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩))
      (Or.inl (by rw [← hsig_prod]; change ∑ x ∈ n.divisors, x = 2 * n + 2; omega))
  · have hΔ_2_22 : Δ = 2 ∨ Δ = 22 := Or.inr h22
    have hndvd_sig : ∀ r, r ∣ n → ¬ r ∣ 2 → ¬ r ∣ 22 → ¬ r ∣ ∑ x ∈ n.divisors, x := by
      intro r hrn hr2 hr22 hrs
      have hrΔ : r ∣ Δ := (Nat.dvd_add_left (dvd_mul_of_dvd_right hrn 2)).mp (hΔ_eq.symm ▸ hrs)
      rcases hΔ_2_22 with h | h <;> rw [h] at hrΔ
      · exact hr2 hrΔ
      · exact hr22 hrΔ
    have h3_dvd_n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 225) h225_dvd_n
    have h5_dvd_n : 5 ∣ n := dvd_trans (by decide : 5 ∣ 225) h225_dvd_n
    have h41_dvd_n : 41 ∣ n := by
      have : 41 ∣ mb := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 41 (by omega)) _) _
      exact dvd_trans this (dvd_trans (dvd_mul_right mb _) (dvd_trans (dvd_mul_right m1 _)
        (dvd_trans (dvd_mul_right m2 _) (dvd_mul_right m3 _))))
    have hq_dvd_n : q ∣ n := by
      have : q ∣ mb := dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
      exact dvd_trans this (dvd_trans (dvd_mul_right mb _) (dvd_trans (dvd_mul_right m1 _)
        (dvd_trans (dvd_mul_right m2 _) (dvd_mul_right m3 _))))
    have h3_ndvd := hndvd_sig 3 h3_dvd_n (by decide) (by decide)
    have h5_ndvd := hndvd_sig 5 h5_dvd_n (by decide) (by decide)
    have h41_ndvd := hndvd_sig 41 h41_dvd_n (by decide) (by decide)
    have hq_ndvd := hndvd_sig q hq_dvd_n (by rcases hq with rfl | rfl | rfl <;> decide)
      (by rcases hq with rfl | rfl | rfl <;> decide)
    have hnb_of_dvd : ∀ f, f ∣ ∑ x ∈ n.divisors, x → badSigQ q f = false := by
      intro f hf
      unfold badSigQ
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨⟨⟨fun h => h3_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf),
        fun h => h5_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩,
        fun h => h41_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩,
        fun h => hq_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩
    exact refute_delta_2_22 hq ha hb hc hp1 hp2 hp3 hp4 hp1_53
      (by omega) (by omega) (by omega) hp1_ub hp2_ub hp3_ub hp4_ub he1 he2 he3 he4 hn_lt
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 41 b * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p4 e4, by ring⟩))
      (hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE q c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩))
      (Or.inr (by rw [← hsig_prod]; change ∑ x ∈ n.divisors, x = 2 * n + 22; omega))
  · exact refute_delta_36 hq_43 hq_odd ha hb hc hp1_odd hp2_odd hp3_odd hp4_odd
      hp1_53 hp2_59 hp3_61 hp4_67 he1 he2 he3 he4 hn_lt
      (by rw [← hsig_prod]; change ∑ x ∈ n.divisors, x = 2 * n + 36; omega)

private lemma ratio_59_lt2 {a b e1 e2 e3 e4 e5 p1 p2 p3 p4 p5 : ℕ}
    (hp1 : 59 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hp1_pr : p1.Prime) (hp2_pr : p2.Prime) (hp3_pr : p3.Prime) (hp4_pr : p4.Prime) (hp5_pr : p5.Prime)
    (hweird : (3 ^ 2 * 5 ^ a * 41 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird) :
    False := by
  have hp2 : 61 ≤ p2 := by omega
  have hp3 : 67 ≤ p3 := by
    by_contra h; have hlt : p3 < 67 := Nat.lt_of_not_ge h; have hge : 63 ≤ p3 := by omega
    interval_cases p3 <;> norm_num at hp3_pr
  have hp4 : 71 ≤ p4 := by
    by_contra h; have hlt : p4 < 71 := Nat.lt_of_not_ge h; have hge : 69 ≤ p4 := by omega
    interval_cases p4 <;> norm_num at hp4_pr
  have hp5 : 73 ≤ p5 := by omega
  set n := 3 ^ 2 * 5 ^ a * 41 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
  have h3p : Nat.Prime 3 := by norm_num
  have h5p : Nat.Prime 5 := by norm_num
  have h41p : Nat.Prime 41 := by norm_num
  have cop_pow : ∀ {r s k : ℕ}, r.Prime → s.Prime → r ≠ s → Nat.Coprime (r ^ k) s :=
    fun hr hs hne => ((Nat.coprime_primes hr hs).mpr hne).pow_left _
  have hsig_n : ∑ x ∈ n.divisors, x =
      13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 := by
    have c1 : Nat.Coprime (3 ^ 2) (5 ^ a) := (cop_pow h3p h5p (by decide)).pow_right _
    have c2 : Nat.Coprime (3 ^ 2 * 5 ^ a) (41 ^ b) :=
      ((cop_pow h3p h41p (by decide)).mul_left (cop_pow h5p h41p (by decide))).pow_right _
    have cop_b : ∀ {p : ℕ}, p.Prime → 59 ≤ p → Nat.Coprime (3 ^ 2 * 5 ^ a * 41 ^ b) p := by
      intro p hp hp59
      exact ((cop_pow h3p hp (by omega)).mul_left (cop_pow h5p hp (by omega))).mul_left (cop_pow h41p hp (by omega))
    have c3 : Nat.Coprime (3 ^ 2 * 5 ^ a * 41 ^ b) (p1 ^ e1) := (cop_b hp1_pr hp1).pow_right _
    have c4 : Nat.Coprime (3 ^ 2 * 5 ^ a * 41 ^ b * p1 ^ e1) (p2 ^ e2) :=
      ((cop_b hp2_pr (by omega)).mul_left (cop_pow hp1_pr hp2_pr (by omega))).pow_right _
    have c5 : Nat.Coprime (3 ^ 2 * 5 ^ a * 41 ^ b * p1 ^ e1 * p2 ^ e2) (p3 ^ e3) :=
      (((cop_b hp3_pr (by omega)).mul_left (cop_pow hp1_pr hp3_pr (by omega))).mul_left
        (cop_pow hp2_pr hp3_pr (by omega))).pow_right _
    have c6 : Nat.Coprime (3 ^ 2 * 5 ^ a * 41 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) (p4 ^ e4) :=
      ((((cop_b hp4_pr (by omega)).mul_left (cop_pow hp1_pr hp4_pr (by omega))).mul_left
        (cop_pow hp2_pr hp4_pr (by omega))).mul_left (cop_pow hp3_pr hp4_pr (by omega))).pow_right _
    have c7 : Nat.Coprime (3 ^ 2 * 5 ^ a * 41 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) (p5 ^ e5) :=
      (((((cop_b hp5_pr (by omega)).mul_left (cop_pow hp1_pr hp5_pr (by omega))).mul_left
        (cop_pow hp2_pr hp5_pr (by omega))).mul_left (cop_pow hp3_pr hp5_pr (by omega))).mul_left
        (cop_pow hp4_pr hp5_pr (by omega))).pow_right _
    dsimp only [n]
    rw [sum_divisors_mul_coprime c7, sum_divisors_mul_coprime c6, sum_divisors_mul_coprime c5,
      sum_divisors_mul_coprime c4, sum_divisors_mul_coprime c3, sum_divisors_mul_coprime c2,
      sum_divisors_mul_coprime c1, sum_divisors_prime_pow_eq 3 2 h3p, sum_divisors_prime_pow_eq 5 a h5p,
      sum_divisors_prime_pow_eq 41 b h41p, sum_divisors_prime_pow_eq p1 e1 hp1_pr,
      sum_divisors_prime_pow_eq p2 e2 hp2_pr, sum_divisors_prime_pow_eq p3 e3 hp3_pr,
      sum_divisors_prime_pow_eq p4 e4 hp4_pr, sum_divisors_prime_pow_eq p5 e5 hp5_pr]
    have h13 : sigmaPE 3 2 = 13 := by decide
    rw [h13]
  have h5 := sigmaPE_mul_sub_lt 5 a (by decide)
  have h41 := sigmaPE_mul_sub_lt 41 b (by decide)
  have h1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 59) hp1 e1
  have h2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 61) hp2 e2
  have h3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 67) hp3 e3
  have h4 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 71) hp4 e4
  have h5' := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 73) hp5 e5
  have hmul := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
    (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5 h41) h1) h2) h3) h4) h5'
  have hconst : 13 * 5 * 41 * 59 * 61 * 67 * 71 * 73 ≤ 2 * (9 * 4 * 40 * 58 * 60 * 66 * 70 * 72) := by norm_num
  have hfin : (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 58 * 60 * 66 * 70 * 72) <
      (2 * n) * (9 * 4 * 40 * 58 * 60 * 66 * 70 * 72) := by
    calc (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 58 * 60 * 66 * 70 * 72)
        = 13 * 9 * ((sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE p1 e1 * 58) *
            (sigmaPE p2 e2 * 60) * (sigmaPE p3 e3 * 66) * (sigmaPE p4 e4 * 70) * (sigmaPE p5 e5 * 72)) := by
          rw [hsig_n]; ring
      _ < 13 * 9 * ((5 * 5 ^ a) * (41 * 41 ^ b) * (59 * p1 ^ e1) * (61 * p2 ^ e2) *
            (67 * p3 ^ e3) * (71 * p4 ^ e4) * (73 * p5 ^ e5)) :=
          Nat.mul_lt_mul_of_pos_left hmul (by decide)
      _ = (13 * 5 * 41 * 59 * 61 * 67 * 71 * 73) * n := by dsimp only [n]; ring
      _ ≤ (2 * (9 * 4 * 40 * 58 * 60 * 66 * 70 * 72)) * n := Nat.mul_le_mul_right n hconst
      _ = (2 * n) * (9 * 4 * 40 * 58 * 60 * 66 * 70 * 72) := by ring
  have hAb : 2 * n < ∑ x ∈ n.divisors, x := by
    have h1 : n < ∑ i ∈ n.properDivisors, i := hweird.1
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  have hfin2 : ∑ x ∈ n.divisors, x < 2 * n := Nat.lt_of_mul_lt_mul_right hfin
  omega

end Erdos470_39_H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨h43, h41_47⟩ xs ys ⟨hxs, hys, hlen⟩ hsorted n hn_lt hweird hdef
  cases xs with
  | nil => cases hxs
  | cons x1 xs1 =>
    cases xs1 with
    | nil => cases hxs with | cons _ h => cases h
    | cons x2 xs2 =>
      cases xs2 with
      | cons _ _ => cases hxs with | cons _ h => cases h with | cons _ h2 => cases h2
      | nil =>
        rcases x1 with ⟨r1, k1⟩
        rcases x2 with ⟨r2, k2⟩
        cases hxs with
        | cons hx1 hx2 =>
          cases hx2 with
          | cons hx2 _ =>
            rcases hx1 with ⟨_, hr1, _, hk1⟩
            rcases hx2 with ⟨_, hr2, ha, _⟩
            have hk1_eq : 2 = k1 := hk1 rfl
            subst hr1; subst hr2; subst hk1_eq
            cases ys with
            | nil => simp at hlen
            | cons y0 ys0 =>
              by_cases hy43 : 43 ≤ y0.1
              · exact h43 [(3, 2), (5, k2)] (y0 :: ys0)
                  ⟨List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
                    (List.Forall₂.cons ⟨by norm_num, rfl, ha, fun h => by cases h⟩ List.Forall₂.nil),
                    ⟨hy43, hys.2⟩, hlen⟩ hsorted hn_lt hweird hdef
              · cases ys0 with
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
                        | nil => simp at hlen
                        | cons y5 ys5 =>
                          cases ys5 with
                          | cons _ _ => simp at hlen
                          | nil =>
                            rcases y0 with ⟨q0, b0⟩
                            rcases y1 with ⟨q1, b1⟩
                            rcases y2 with ⟨q2, b2⟩
                            rcases y3 with ⟨q3, b3⟩
                            rcases y4 with ⟨q4, b4⟩
                            rcases y5 with ⟨q5, b5⟩
                            rcases hys with ⟨hq0_ge, _, hq0_pr, _, hb0,
                              hq1_ge, _, hq1_pr, hq1_odd, hb1,
                              hq2_ge, _, hq2_pr, hq2_odd, hb2,
                              hq3_ge, _, hq3_pr, hq3_odd, hb3,
                              hq4_ge, _, hq4_pr, hq4_odd, hb4,
                              hq5_ge, _, hq5_pr, hq5_odd, hb5, _⟩
                            have hq0_eq : q0 = 41 := by
                              have hlt : q0 < 43 := Nat.lt_of_not_ge hy43
                              interval_cases q0
                              · exfalso; norm_num at hq0_pr
                              · exfalso; norm_num at hq0_pr
                              · rfl
                              · exfalso; norm_num at hq0_pr
                            subst hq0_eq
                            dsimp only [n] at hn_lt hweird
                            have hprod :
                                (([(3, 2), (5, k2)] ++ [(41, b0), (q1, b1), (q2, b2), (q3, b3), (q4, b4), (q5, b5)]).map
                                  fun (x : ℕ × ℕ) => x.1 ^ x.2).prod =
                                3 ^ 2 * 5 ^ k2 * 41 ^ b0 * q1 ^ b1 * q2 ^ b2 * q3 ^ b3 * q4 ^ b4 * q5 ^ b5 := by
                              simp only [List.cons_append, List.nil_append, List.map_cons,
                                List.map_nil, List.prod_cons, List.prod_nil, mul_one]
                              ring
                            rw [hprod] at hn_lt hweird
                            by_cases hq1_43 : q1 = 43
                            · subst hq1_43
                              by_cases hq2_47 : q2 = 47
                              · subst hq2_47
                                have hxs' : List.Forall₂ (fun s (x : ℕ × ℕ) =>
                                    x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
                                    [(3, 2, true), (5, 2, false), (41, 1, false), (43, 1, false), (47, 1, false)]
                                    [(3, 2), (5, k2), (41, b0), (43, b1), (47, b2)] :=
                                  List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
                                    (List.Forall₂.cons ⟨by norm_num, rfl, ha, fun h => by cases h⟩
                                      (List.Forall₂.cons ⟨by norm_num, rfl, hb0, fun h => by cases h⟩
                                        (List.Forall₂.cons ⟨by norm_num, rfl, hb1, fun h => by cases h⟩
                                          (List.Forall₂.cons ⟨by norm_num, rfl, hb2, fun h => by cases h⟩
                                            List.Forall₂.nil))))
                                have hsorted' : (∀ x ∈ [(3, 2), (5, k2), (41, b0), (43, b1), (47, b2)] ++
                                    [(q3, b3), (q4, b4), (q5, b5)], x.1.Prime) ∧
                                    ([(3, 2), (5, k2), (41, b0), (43, b1), (47, b2)] ++
                                      [(q3, b3), (q4, b4), (q5, b5)]).Pairwise (fun (x y : ℕ × ℕ) => x.1 < y.1) := by
                                  simpa [List.cons_append, List.nil_append] using hsorted
                                have hn_eq : (([(3, 2), (5, k2), (41, b0), (43, b1), (47, b2)] ++
                                    [(q3, b3), (q4, b4), (q5, b5)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod =
                                    3 ^ 2 * 5 ^ k2 * 41 ^ b0 * 43 ^ b1 * 47 ^ b2 * q3 ^ b3 * q4 ^ b4 * q5 ^ b5 := by
                                  simp only [List.cons_append, List.nil_append, List.map_cons,
                                    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
                                  ring
                                exact h41_47 [(3, 2), (5, k2), (41, b0), (43, b1), (47, b2)]
                                  [(q3, b3), (q4, b4), (q5, b5)]
                                  ⟨hxs', ⟨hq3_ge, by omega, hq3_pr, hq3_odd, hb3,
                                    hq4_ge, by omega, hq4_pr, hq4_odd, hb4,
                                    hq5_ge, by omega, hq5_pr, hq5_odd, hb5, trivial⟩, rfl⟩
                                  hsorted' (by rw [hn_eq]; exact hn_lt) (by rw [hn_eq]; exact hweird) hdef
                              · have hq2_53 : 53 ≤ q2 := by
                                  by_contra h
                                  have hlt : q2 < 53 := Nat.lt_of_not_ge h
                                  have hge : 45 ≤ q2 := by omega
                                  interval_cases q2 <;> first | exact absurd rfl hq2_47 | (exfalso; norm_num at hq2_pr)
                                exact Erdos470_39_H1.refute_q_branch (Or.inl rfl) ha hb0 hb1
                                  hq2_pr hq3_pr hq4_pr hq5_pr hq2_odd hq3_odd hq4_odd hq5_odd
                                  hq2_53 (by omega) hq3_ge hq4_ge hq5_ge hb2 hb3 hb4 hb5 hn_lt hweird
                            · have hq1_47 : 47 ≤ q1 := by
                                by_contra h
                                have hlt : q1 < 47 := Nat.lt_of_not_ge h
                                have hge : 43 ≤ q1 := by omega
                                interval_cases q1 <;> first | exact absurd rfl hq1_43 | (exfalso; norm_num at hq1_pr)
                              by_cases hq1_eq47 : q1 = 47
                              · subst hq1_eq47
                                have hq2_53 : 53 ≤ q2 := by
                                  by_contra h
                                  have hlt : q2 < 53 := Nat.lt_of_not_ge h
                                  have hge : 49 ≤ q2 := by omega
                                  interval_cases q2 <;> (exfalso; norm_num at hq2_pr)
                                exact Erdos470_39_H1.refute_q_branch (Or.inr (Or.inl rfl)) ha hb0 hb1
                                  hq2_pr hq3_pr hq4_pr hq5_pr hq2_odd hq3_odd hq4_odd hq5_odd
                                  hq2_53 (by omega) hq3_ge hq4_ge hq5_ge hb2 hb3 hb4 hb5 hn_lt hweird
                              · by_cases hq1_eq53 : q1 = 53
                                · subst hq1_eq53
                                  have hq2_59 : 59 ≤ q2 := by
                                    by_contra h
                                    have hlt : q2 < 59 := Nat.lt_of_not_ge h
                                    have hge : 55 ≤ q2 := by omega
                                    interval_cases q2 <;> (exfalso; norm_num at hq2_pr)
                                  exact Erdos470_39_H1.refute_q_branch (Or.inr (Or.inr rfl)) ha hb0 hb1
                                    hq2_pr hq3_pr hq4_pr hq5_pr hq2_odd hq3_odd hq4_odd hq5_odd
                                    (by omega) (by omega) hq3_ge hq4_ge hq5_ge hb2 hb3 hb4 hb5 hn_lt hweird
                                · have hq1_59 : 59 ≤ q1 := by
                                    by_contra h
                                    have hlt : q1 < 59 := Nat.lt_of_not_ge h
                                    have hge : 47 ≤ q1 := hq1_47
                                    interval_cases q1 <;> first | exact absurd rfl hq1_eq47 | exact absurd rfl hq1_eq53 | (exfalso; norm_num at hq1_pr)
                                  exact Erdos470_39_H1.ratio_59_lt2 hq1_59 hq2_ge hq3_ge hq4_ge hq5_ge
                                    hq1_pr hq2_pr hq3_pr hq4_pr hq5_pr hweird
