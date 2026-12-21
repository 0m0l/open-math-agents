import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21` hypothesis `H3` for the branch
`[(3, 2, true), (5, 2, false), (41, 1, false), (43, 1, false), (47, 1, false)]` with `3`
remaining primes `>= 49` and bound `10^21`.

Strategy:
1. Establish subset-sum coverage `[37, 348032]` and even targets `[4, 34] \ {22}` on
   `M0 = 3^2 * 5^2 * 41 * 43 = 396675`.
2. Lift coverage across `5^(a-2)`, `41^(b-1)`, `43^(c-1)`, `47^d`, `p1^e1`, `p2^e2` using
   abundancy bounds `p1 <= 92` and `p2 <= 148`.
3. Close `Delta >= 37`: if `38 * p3 + 36 <= U2 + 1`, lift across `p3^e3` directly; otherwise
   `p3 > 1.34e9` forces `e3 = 1` and even `sigma(m2)`, so `Delta < 2 * m2 - 2 * p3` is covered
   by combining `m2.divisors` with `k * p3` for a small subset sum `k <= 90` of `M0.divisors`.
4. Parity of `sigma(n)` kills odd `Delta`, leaving `Delta in {2, 22, 36}`.
5. `Delta = 36` implies `sigma(n) % 4 = 2`, forcing at most one odd exponent among the 7
   variable primes, which leaves only two explicit integers `< 10^21`, both directly refuted.
6. `Delta in {2, 22}` implies `3, 5, 41, 43, 47` do not divide `sigma(n)`, restricting
   `(a, b, c, d)` to 7 quadruples, completely refuted for `e3 = 1` and `e3 >= 2` by 7 tiny
   kernel-verified decision procedures (91 surviving `m2` tuples total).
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3
-- Credit: @Chokyotager

open scoped BigOperators

namespace Erdos470_41_43_47_H3

private abbrev M0 : ℕ := 396675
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

private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by
  rw [sigmaPE_succ, sigmaPE_zero]
  ring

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

private lemma ratio_stop_mono {A B k a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hle : A * a ^ k ≤ B * (a - 1) ^ k) :
    A * b ^ k ≤ B * (b - 1) ^ k := by
  have h1 : b * (a - 1) ≤ a * (b - 1) := by
    have hba : (a - 1) * b + b = a * b := by
      have : a - 1 + 1 = a := by omega
      calc (a - 1) * b + b = (a - 1 + 1) * b := by ring
        _ = a * b := by rw [this]
    have hab' : a * (b - 1) + a = a * b := by
      have : b - 1 + 1 = b := by omega
      calc a * (b - 1) + a = a * (b - 1 + 1) := by ring
        _ = a * b := by rw [this]
    nlinarith
  have hpow : b ^ k * (a - 1) ^ k ≤ a ^ k * (b - 1) ^ k := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left h1 k
  have hmul : (A * b ^ k) * (a - 1) ^ k ≤ (B * (b - 1) ^ k) * (a - 1) ^ k := by
    have h2 : A * a ^ k * b ^ k * (a - 1) ^ k ≤ B * (a - 1) ^ k * b ^ k * (a - 1) ^ k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
    have h3 : B * (b ^ k * (a - 1) ^ k) ≤ B * (a ^ k * (b - 1) ^ k) :=
      Nat.mul_le_mul_left B hpow
    have h4 : (A * b ^ k * (a - 1) ^ k) * a ^ k ≤ (B * (b - 1) ^ k * (a - 1) ^ k) * a ^ k := by
      calc (A * b ^ k * (a - 1) ^ k) * a ^ k
          = A * a ^ k * b ^ k * (a - 1) ^ k := by ring
        _ ≤ B * (a - 1) ^ k * b ^ k * (a - 1) ^ k := h2
        _ = (B * (b ^ k * (a - 1) ^ k)) * (a - 1) ^ k := by ring
        _ ≤ (B * (a ^ k * (b - 1) ^ k)) * (a - 1) ^ k := Nat.mul_le_mul_right _ h3
        _ = (B * (b - 1) ^ k * (a - 1) ^ k) * a ^ k := by ring
    exact Nat.le_of_mul_le_mul_right h4 (pow_pos (by omega) k)
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega) k)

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

private def m0Base : List ℕ := [1, 3, 5, 9, 15, 25, 41, 43, 45, 75]
private def m0Tail : List ℕ :=
  [123, 129, 205, 215, 225, 369, 387, 615, 645, 1025, 1075, 1763, 1845,
   1935, 3075, 3225, 5289, 8815, 9225, 9675, 15867, 26445, 44075, 79335, 132225]

private lemma m0_cover_range : Covers M0.divisors 37 U0 := by
  have hsub1 : ∀ x ∈ m0Base, x ∈ M0.divisors := by
    intro x hx; simp only [m0Base, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
  have hsub2 : ∀ x ∈ m0Tail, x ∈ M0.divisors := by
    intro x hx; simp only [m0Tail, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
  have h := covers_of_mask_and_extend (lo := 37) (hi := 225) (by decide) hsub1 hsub2 (by decide) (by decide) (by decide)
  simpa [m0Tail, U0] using h

private def r41List : List ℕ := [1, 3, 5, 9, 15, 25, 43, 45]
private def r43List : List ℕ := [1, 3, 5, 9, 15, 25, 41, 45]
private def rSmallList : List ℕ := [1, 3, 5, 9, 15, 25, 41, 43, 45]

private lemma r41_sub_M0 : r41List.toFinset ⊆ M0.divisors := by
  intro x hx; rw [List.mem_toFinset] at hx
  simp only [r41List, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩

private lemma r43_sub_M0 : r43List.toFinset ⊆ M0.divisors := by
  intro x hx; rw [List.mem_toFinset] at hx
  simp only [r43List, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩

private lemma rSmall_sub_M0 : rSmallList.toFinset ⊆ M0.divisors := by
  intro x hx; rw [List.mem_toFinset] at hx
  simp only [rSmallList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩

private lemma m0_small_evens_cover :
    ∀ m, Even m → 4 ≤ m → m ≤ 34 → m ≠ 22 → ∃ s ⊆ M0.divisors, ∑ i ∈ s, i = m := by
  have hok : ([4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 26, 28, 30, 32, 34] : List ℕ).all
      (fun k => (rSmallList.foldl stepMask 1).testBit k) = true := by decide
  intro m hm hlo hhi hne22
  rcases hm with ⟨r, hr⟩
  have hmem : m ∈ ([4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 26, 28, 30, 32, 34] : List ℕ) := by
    have hr1 : 2 ≤ r := by omega
    have hr2 : r ≤ 17 := by omega
    interval_cases r <;> simp [hr] at hne22 ⊢
  have hbit := List.all_eq_true.mp hok m hmem
  exact sound_of_mask (fun x hx => rSmall_sub_M0 (List.mem_toFinset.mpr hx)) (by decide) m hbit

private lemma m0_small_k_cover :
    ∀ k ≤ 90, k ≠ 2 → k ≠ 7 → k ≠ 11 → k ≠ 22 → k ≠ 36 → ∃ s ⊆ M0.divisors, ∑ i ∈ s, i = k := by
  have hok : (List.range 91).all (fun k =>
      k == 2 || k == 7 || k == 11 || k == 22 || k == 36 || (rSmallList.foldl stepMask 1).testBit k) = true := by
    decide
  intro k hk h2 h7 h11 h22 h36
  have h1 := List.all_eq_true.mp hok k (List.mem_range.mpr (by omega))
  have hbit : (rSmallList.foldl stepMask 1).testBit k = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with ((((rfl | rfl) | rfl) | rfl) | rfl) | hbit
    · exact absurd rfl h2
    · exact absurd rfl h7
    · exact absurd rfl h11
    · exact absurd rfl h22
    · exact absurd rfl h36
    · exact hbit
  exact sound_of_mask (fun x hx => rSmall_sub_M0 (List.mem_toFinset.mpr hx)) (by decide) k hbit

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

private lemma covers_base_abc {a b c : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Covers (3 ^ 2 * 5 ^ a * 41 ^ b * 43 ^ c).divisors 37
      (U0 * 5 ^ (a - 2) * 41 ^ (b - 1) * 43 ^ (c - 1)) := by
  have hR5_sub : ({1, 3, 9} : Finset ℕ) ⊆ M0.divisors := by
    intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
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
    covers_mul_pow_step (by decide) (by decide) m0_cover_range hR5_sub hR5_ndvd hR5_res (by decide) (a - 2)
  have hMa_ne : M0 * 5 ^ (a - 2) ≠ 0 := by positivity
  have hR41_sub : r41List.toFinset ⊆ (M0 * 5 ^ (a - 2)).divisors :=
    Finset.Subset.trans r41_sub_M0 (divisors_subset_of_dvd (dvd_mul_right M0 _) hMa_ne)
  have hR41_ndvd : ∀ r ∈ r41List.toFinset, ¬ 41 ∣ r := by
    intro r hr; rw [List.mem_toFinset] at hr
    simp only [r41List, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hR41_cov : Covers r41List.toFinset 37 (37 + 41 - 1) :=
    covers_of_mask (fun x hx => List.mem_toFinset.mpr hx) (by decide) 37 77 (by decide)
  have hR41_res := res_of_covers_range (by decide : 0 < 41) hR41_cov
  have hUa_ge : 348032 ≤ U0 * 5 ^ (a - 2) := Nat.le_mul_of_pos_right 348032 (pow_pos (by decide) _)
  have hcov_ab : Covers (M0 * 5 ^ (a - 2) * 41 ^ (b - 1)).divisors 37
      (U0 * 5 ^ (a - 2) * 41 ^ (b - 1)) :=
    covers_mul_pow_step hMa_ne (by decide) hcov_a hR41_sub hR41_ndvd hR41_res (by omega) (b - 1)
  have hMab_ne : M0 * 5 ^ (a - 2) * 41 ^ (b - 1) ≠ 0 := by positivity
  have hR43_sub : r43List.toFinset ⊆ (M0 * 5 ^ (a - 2) * 41 ^ (b - 1)).divisors :=
    Finset.Subset.trans r43_sub_M0 (divisors_subset_of_dvd
      (dvd_trans (dvd_mul_right M0 _) (dvd_mul_right _ _)) hMab_ne)
  have hR43_ndvd : ∀ r ∈ r43List.toFinset, ¬ 43 ∣ r := by
    intro r hr; rw [List.mem_toFinset] at hr
    simp only [r43List, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hR43_cov : Covers r43List.toFinset 37 (37 + 43 - 1) :=
    covers_of_mask (fun x hx => List.mem_toFinset.mpr hx) (by decide) 37 79 (by decide)
  have hR43_res := res_of_covers_range (by decide : 0 < 43) hR43_cov
  have hUab_ge : 348032 ≤ U0 * 5 ^ (a - 2) * 41 ^ (b - 1) :=
    hUa_ge.trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  have hcov_abc : Covers (M0 * 5 ^ (a - 2) * 41 ^ (b - 1) * 43 ^ (c - 1)).divisors 37
      (U0 * 5 ^ (a - 2) * 41 ^ (b - 1) * 43 ^ (c - 1)) :=
    covers_mul_pow_step hMab_ne (by decide) hcov_ab hR43_sub hR43_ndvd hR43_res (by omega) (c - 1)
  have hEq : M0 * 5 ^ (a - 2) * 41 ^ (b - 1) * 43 ^ (c - 1) = 3 ^ 2 * 5 ^ a * 41 ^ b * 43 ^ c := by
    have ha' : 2 + (a - 2) = a := by omega
    have hb' : 1 + (b - 1) = b := by omega
    have hc' : 1 + (c - 1) = c := by omega
    calc M0 * 5 ^ (a - 2) * 41 ^ (b - 1) * 43 ^ (c - 1)
        = (3 ^ 2 * 5 ^ 2 * 41 ^ 1 * 43 ^ 1) * 5 ^ (a - 2) * 41 ^ (b - 1) * 43 ^ (c - 1) := by
          norm_num [M0]
      _ = 3 ^ 2 * (5 ^ 2 * 5 ^ (a - 2)) * (41 ^ 1 * 41 ^ (b - 1)) * (43 ^ 1 * 43 ^ (c - 1)) := by ring
      _ = 3 ^ 2 * 5 ^ (2 + (a - 2)) * 41 ^ (1 + (b - 1)) * 43 ^ (1 + (c - 1)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ = 3 ^ 2 * 5 ^ a * 41 ^ b * 43 ^ c := by rw [ha', hb', hc']
  rwa [hEq] at hcov_abc

/- Part 3: Elementary refutation of Delta = 36 via 4 not dividing sigma(n) -/

private lemma refute_delta_36
    {a b c d p1 p2 p3 e1 e2 e3 : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3)
    (hp1_53 : 53 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hn_lt : 3 ^ 2 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 < LIMIT)
    (h36 : 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 =
      2 * (3 ^ 2 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) + 36) :
    False := by
  have hp2_59 : 59 ≤ p2 := by
    by_contra h
    have hlt : p2 < 59 := Nat.lt_of_not_ge h
    have hge : 55 ≤ p2 := by omega
    interval_cases p2 <;> norm_num at hp2
  have hp3_61 : 61 ≤ p3 := by omega
  set n := 3 ^ 2 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3
  set sn := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d *
    sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3
  have hn_odd : Odd n := by
    have h3o : Odd (3 ^ 2) := by decide
    have h5o : Odd (5 ^ a) := (by decide : Odd 5).pow
    have h41o : Odd (41 ^ b) := (by decide : Odd 41).pow
    have h43o : Odd (43 ^ c) := (by decide : Odd 43).pow
    have h47o : Odd (47 ^ d) := (by decide : Odd 47).pow
    exact ((((((h3o.mul h5o).mul h41o).mul h43o).mul h47o).mul hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow
  have h4_ndvd : ¬ 4 ∣ sn := by
    intro h4
    rcases hn_odd with ⟨t, ht⟩
    rcases h4 with ⟨q, hq⟩
    have : 2 * n + 36 = 4 * t + 38 := by rw [ht]; ring
    omega
  have two_dvd_of_odd_exp : ∀ (p e : ℕ), p % 2 = 1 → e % 2 = 1 → 2 ∣ sigmaPE p e := by
    intro p e hp he
    exact Nat.dvd_of_mod_eq_zero (by rw [sigmaPE_mod_two hp]; omega)
  have not_both_odd : ∀ {f1 f2 g : ℕ}, 2 ∣ f1 → 2 ∣ f2 → sn = f1 * f2 * g → False := by
    intro f1 f2 g hf1 hf2 hsn
    rcases hf1 with ⟨u, rfl⟩
    rcases hf2 with ⟨v, rfl⟩
    exact h4_ndvd ⟨u * v * g, by rw [hsn]; ring⟩
  have h5_2 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide : 0 < 5) ha
  have h41_1 : 41 ≤ 41 ^ b := le_self_pow₀ (by decide : 1 ≤ 41) (by omega)
  have h43_1 : 43 ≤ 43 ^ c := le_self_pow₀ (by decide : 1 ≤ 43) (by omega)
  have h47_1 : 47 ≤ 47 ^ d := le_self_pow₀ (by decide : 1 ≤ 47) (by omega)
  have hp1_1 : 53 ≤ p1 ^ e1 := le_trans hp1_53 (le_self_pow₀ (by omega) (by omega))
  have hp2_1 : 59 ≤ p2 ^ e2 := le_trans hp2_59 (le_self_pow₀ (by omega) (by omega))
  have hp3_1 : 61 ≤ p3 ^ e3 := le_trans hp3_61 (le_self_pow₀ (by omega) (by omega))
  -- Helper: all exponents >= 2 contradicts n < 10^21
  have all_ge2_false : 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e1 → 2 ≤ e2 → 2 ≤ e3 → False := by
    intro hb2 hc2 hd2 he12 he22 he32
    have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 ≤ n := by
      have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
      have t2 := Nat.mul_le_mul t1 (Nat.pow_le_pow_right (by decide : 0 < 41) hb2)
      have t3 := Nat.mul_le_mul t2 (Nat.pow_le_pow_right (by decide : 0 < 43) hc2)
      have t4 := Nat.mul_le_mul t3 (Nat.pow_le_pow_right (by decide : 0 < 47) hd2)
      have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12))
      have t6 := Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
      exact Nat.mul_le_mul t6 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
    have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 := by
      norm_num [LIMIT]
    omega
  -- Check each exponent mod 2; at most one can be odd
  have hp1m : p1 % 2 = 1 := Nat.odd_iff.mp hp1_odd
  have hp2m : p2 % 2 = 1 := Nat.odd_iff.mp hp2_odd
  have hp3m : p3 % 2 = 1 := Nat.odd_iff.mp hp3_odd
  -- Case split on which (if any) of (b, c, d, e1, e2, e3) is 1
  by_cases hb1 : b = 1
  · have hb_dvd : 2 ∣ sigmaPE 41 b := two_dvd_of_odd_exp 41 b (by decide) (by omega)
    have hc2 : 2 ≤ c := by
      by_contra h; have hc1 : c = 1 := by omega
      exact not_both_odd hb_dvd (two_dvd_of_odd_exp 43 c (by decide) (by omega))
        (g := 13 * sigmaPE 5 a * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) (by dsimp only [sn]; ring)
    have hd2 : 2 ≤ d := by
      by_contra h; have hd1 : d = 1 := by omega
      exact not_both_odd hb_dvd (two_dvd_of_odd_exp 47 d (by decide) (by omega))
        (g := 13 * sigmaPE 5 a * sigmaPE 43 c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) (by dsimp only [sn]; ring)
    have he12 : 2 ≤ e1 := by
      by_contra h; have h1 : e1 = 1 := by omega
      exact not_both_odd hb_dvd (two_dvd_of_odd_exp p1 e1 hp1m (by omega))
        (g := 13 * sigmaPE 5 a * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p2 e2 * sigmaPE p3 e3) (by dsimp only [sn]; ring)
    have he22 : 2 ≤ e2 := by
      by_contra h; have h1 : e2 = 1 := by omega
      exact not_both_odd hb_dvd (two_dvd_of_odd_exp p2 e2 hp2m (by omega))
        (g := 13 * sigmaPE 5 a * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p3 e3) (by dsimp only [sn]; ring)
    have he32 : 2 ≤ e3 := by
      by_contra h; have h1 : e3 = 1 := by omega
      exact not_both_odd hb_dvd (two_dvd_of_odd_exp p3 e3 hp3m (by omega))
        (g := 13 * sigmaPE 5 a * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2) (by dsimp only [sn]; ring)
    have hmul : 3 ^ 2 * 5 ^ 2 * 41 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 ≤ n := by
      have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
      have t2 := Nat.mul_le_mul t1 h41_1
      have t3 := Nat.mul_le_mul t2 (Nat.pow_le_pow_right (by decide : 0 < 43) hc2)
      have t4 := Nat.mul_le_mul t3 (Nat.pow_le_pow_right (by decide : 0 < 47) hd2)
      have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12))
      have t6 := Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
      exact Nat.mul_le_mul t6 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
    have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 := by norm_num [LIMIT]
    omega
  · have hb2 : 2 ≤ b := by omega
    have h41_2 : 41 ^ 2 ≤ 41 ^ b := Nat.pow_le_pow_right (by decide : 0 < 41) hb2
    by_cases hc1 : c = 1
    · have hc_dvd : 2 ∣ sigmaPE 43 c := two_dvd_of_odd_exp 43 c (by decide) (by omega)
      have hd2 : 2 ≤ d := by
        by_contra h; have h1 : d = 1 := by omega
        exact not_both_odd hc_dvd (two_dvd_of_odd_exp 47 d (by decide) (by omega))
          (g := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) (by dsimp only [sn]; ring)
      have he12 : 2 ≤ e1 := by
        by_contra h; have h1 : e1 = 1 := by omega
        exact not_both_odd hc_dvd (two_dvd_of_odd_exp p1 e1 hp1m (by omega))
          (g := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 47 d * sigmaPE p2 e2 * sigmaPE p3 e3) (by dsimp only [sn]; ring)
      have he22 : 2 ≤ e2 := by
        by_contra h; have h1 : e2 = 1 := by omega
        exact not_both_odd hc_dvd (two_dvd_of_odd_exp p2 e2 hp2m (by omega))
          (g := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p3 e3) (by dsimp only [sn]; ring)
      have he32 : 2 ≤ e3 := by
        by_contra h; have h1 : e3 = 1 := by omega
        exact not_both_odd hc_dvd (two_dvd_of_odd_exp p3 e3 hp3m (by omega))
          (g := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2) (by dsimp only [sn]; ring)
      have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 ≤ n := by
        have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
        have t2 := Nat.mul_le_mul t1 h41_2
        have t3 := Nat.mul_le_mul t2 h43_1
        have t4 := Nat.mul_le_mul t3 (Nat.pow_le_pow_right (by decide : 0 < 47) hd2)
        have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12))
        have t6 := Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
        exact Nat.mul_le_mul t6 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
      have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 := by norm_num [LIMIT]
      omega
    · have hc2 : 2 ≤ c := by omega
      have h43_2 : 43 ^ 2 ≤ 43 ^ c := Nat.pow_le_pow_right (by decide : 0 < 43) hc2
      by_cases hd1 : d = 1
      · have hd_dvd : 2 ∣ sigmaPE 47 d := two_dvd_of_odd_exp 47 d (by decide) (by omega)
        have he12 : 2 ≤ e1 := by
          by_contra h; have h1 : e1 = 1 := by omega
          exact not_both_odd hd_dvd (two_dvd_of_odd_exp p1 e1 hp1m (by omega))
            (g := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE p2 e2 * sigmaPE p3 e3) (by dsimp only [sn]; ring)
        have he22 : 2 ≤ e2 := by
          by_contra h; have h1 : e2 = 1 := by omega
          exact not_both_odd hd_dvd (two_dvd_of_odd_exp p2 e2 hp2m (by omega))
            (g := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE p1 e1 * sigmaPE p3 e3) (by dsimp only [sn]; ring)
        have he32 : 2 ≤ e3 := by
          by_contra h; have h1 : e3 = 1 := by omega
          exact not_both_odd hd_dvd (two_dvd_of_odd_exp p3 e3 hp3m (by omega))
            (g := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE p1 e1 * sigmaPE p2 e2) (by dsimp only [sn]; ring)
        have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 ≤ n := by
          have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
          have t2 := Nat.mul_le_mul t1 h41_2
          have t3 := Nat.mul_le_mul t2 h43_2
          have t4 := Nat.mul_le_mul t3 h47_1
          have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12))
          have t6 := Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
          exact Nat.mul_le_mul t6 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
        have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 := by norm_num [LIMIT]
        omega
      · have hd2 : 2 ≤ d := by omega
        have h47_2 : 47 ^ 2 ≤ 47 ^ d := Nat.pow_le_pow_right (by decide : 0 < 47) hd2
        by_cases he11 : e1 = 1
        · have he1_dvd : 2 ∣ sigmaPE p1 e1 := two_dvd_of_odd_exp p1 e1 hp1m (by omega)
          have he22 : 2 ≤ e2 := by
            by_contra h; have h1 : e2 = 1 := by omega
            exact not_both_odd he1_dvd (two_dvd_of_odd_exp p2 e2 hp2m (by omega))
              (g := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p3 e3) (by dsimp only [sn]; ring)
          have he32 : 2 ≤ e3 := by
            by_contra h; have h1 : e3 = 1 := by omega
            exact not_both_odd he1_dvd (two_dvd_of_odd_exp p3 e3 hp3m (by omega))
              (g := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p2 e2) (by dsimp only [sn]; ring)
          have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 * 59 ^ 2 * 61 ^ 2 ≤ n := by
            have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
            have t2 := Nat.mul_le_mul t1 h41_2
            have t3 := Nat.mul_le_mul t2 h43_2
            have t4 := Nat.mul_le_mul t3 h47_2
            have t5 := Nat.mul_le_mul t4 hp1_1
            have t6 := Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22))
            exact Nat.mul_le_mul t6 ((Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32))
          have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 * 59 ^ 2 * 61 ^ 2 := by norm_num [LIMIT]
          omega
        · have he12 : 2 ≤ e1 := by omega
          have hp1_2 : 53 ^ 2 ≤ p1 ^ e1 := (Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he12)
          by_cases he21 : e2 = 1
          · have he2_dvd : 2 ∣ sigmaPE p2 e2 := two_dvd_of_odd_exp p2 e2 hp2m (by omega)
            have he32 : 2 ≤ e3 := by
              by_contra h; have h1 : e3 = 1 := by omega
              exact not_both_odd he2_dvd (two_dvd_of_odd_exp p3 e3 hp3m (by omega))
                (g := 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1) (by dsimp only [sn]; ring)
            have hp3_2 : 61 ^ 2 ≤ p3 ^ e3 := (Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he32)
            -- Force a=b=c=d=e1=e3=2, p1=53, p2=59, p3=61
            have ha2 : a = 2 := by
              by_contra h; have ha3 : 3 ≤ a := by omega
              have hmul : 3 ^ 2 * 5 ^ 3 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 * 61 ^ 2 ≤ n := by
                have t1 := Nat.mul_le_mul_left (3 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 5) ha3)
                have t2 := Nat.mul_le_mul t1 h41_2
                have t3 := Nat.mul_le_mul t2 h43_2
                have t4 := Nat.mul_le_mul t3 h47_2
                have t5 := Nat.mul_le_mul t4 hp1_2
                have t6 := Nat.mul_le_mul t5 hp2_1
                exact Nat.mul_le_mul t6 hp3_2
              have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 3 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 * 61 ^ 2 := by norm_num [LIMIT]
              omega
            have hb_eq : b = 2 := by
              by_contra h; have hb3 : 3 ≤ b := by omega
              have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 3 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 * 61 ^ 2 ≤ n := by
                have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
                have t2 := Nat.mul_le_mul t1 (Nat.pow_le_pow_right (by decide : 0 < 41) hb3)
                have t3 := Nat.mul_le_mul t2 h43_2
                have t4 := Nat.mul_le_mul t3 h47_2
                have t5 := Nat.mul_le_mul t4 hp1_2
                have t6 := Nat.mul_le_mul t5 hp2_1
                exact Nat.mul_le_mul t6 hp3_2
              have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 3 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 * 61 ^ 2 := by norm_num [LIMIT]
              omega
            have hc_eq : c = 2 := by
              by_contra h; have hc3 : 3 ≤ c := by omega
              have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 3 * 47 ^ 2 * 53 ^ 2 * 59 * 61 ^ 2 ≤ n := by
                have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
                have t2 := Nat.mul_le_mul t1 h41_2
                have t3 := Nat.mul_le_mul t2 (Nat.pow_le_pow_right (by decide : 0 < 43) hc3)
                have t4 := Nat.mul_le_mul t3 h47_2
                have t5 := Nat.mul_le_mul t4 hp1_2
                have t6 := Nat.mul_le_mul t5 hp2_1
                exact Nat.mul_le_mul t6 hp3_2
              have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 3 * 47 ^ 2 * 53 ^ 2 * 59 * 61 ^ 2 := by norm_num [LIMIT]
              omega
            have hd_eq : d = 2 := by
              by_contra h; have hd3 : 3 ≤ d := by omega
              have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 3 * 53 ^ 2 * 59 * 61 ^ 2 ≤ n := by
                have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
                have t2 := Nat.mul_le_mul t1 h41_2
                have t3 := Nat.mul_le_mul t2 h43_2
                have t4 := Nat.mul_le_mul t3 (Nat.pow_le_pow_right (by decide : 0 < 47) hd3)
                have t5 := Nat.mul_le_mul t4 hp1_2
                have t6 := Nat.mul_le_mul t5 hp2_1
                exact Nat.mul_le_mul t6 hp3_2
              have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 3 * 53 ^ 2 * 59 * 61 ^ 2 := by norm_num [LIMIT]
              omega
            have he1_eq : e1 = 2 := by
              by_contra h; have h3 : 3 ≤ e1 := by omega
              have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 3 * 59 * 61 ^ 2 ≤ n := by
                have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
                have t2 := Nat.mul_le_mul t1 h41_2
                have t3 := Nat.mul_le_mul t2 h43_2
                have t4 := Nat.mul_le_mul t3 h47_2
                have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp1_53 3).trans (Nat.pow_le_pow_right (by omega) h3))
                have t6 := Nat.mul_le_mul t5 hp2_1
                exact Nat.mul_le_mul t6 hp3_2
              have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 3 * 59 * 61 ^ 2 := by norm_num [LIMIT]
              omega
            have he3_eq : e3 = 2 := by
              by_contra h; have h3 : 3 ≤ e3 := by omega
              have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 * 61 ^ 3 ≤ n := by
                have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
                have t2 := Nat.mul_le_mul t1 h41_2
                have t3 := Nat.mul_le_mul t2 h43_2
                have t4 := Nat.mul_le_mul t3 h47_2
                have t5 := Nat.mul_le_mul t4 hp1_2
                have t6 := Nat.mul_le_mul t5 hp2_1
                exact Nat.mul_le_mul t6 ((Nat.pow_le_pow_left hp3_61 3).trans (Nat.pow_le_pow_right (by omega) h3))
              have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 * 61 ^ 3 := by norm_num [LIMIT]
              omega
            subst ha2; subst hb_eq; subst hc_eq; subst hd_eq; subst he1_eq; subst he21; subst he3_eq
            have hp1_eq : p1 = 53 := by
              by_contra h
              have hp1_55 : 55 ≤ p1 := by
                have hne54 : p1 ≠ 54 := by intro h54; subst h54; norm_num at hp1
                omega
              have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 55 ^ 2 * 59 * 61 ^ 2 ≤ n := by
                have t5 := Nat.mul_le_mul_left (3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2) (Nat.pow_le_pow_left hp1_55 2)
                have t6 := Nat.mul_le_mul t5 (by simpa [pow_one] using hp2_59 : 59 ≤ p2 ^ 1)
                exact Nat.mul_le_mul t6 (Nat.pow_le_pow_left hp3_61 2)
              have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 55 ^ 2 * 59 * 61 ^ 2 := by norm_num [LIMIT]
              omega
            have hp2_eq : p2 = 59 := by
              by_contra h
              have hp2_61 : 61 ≤ p2 := by
                have hne60 : p2 ≠ 60 := by intro h60; subst h60; norm_num at hp2
                omega
              have hp3_63 : 63 ≤ p3 := by omega
              have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 61 * 63 ^ 2 ≤ n := by
                have t5 := Nat.mul_le_mul_left (3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2) (Nat.pow_le_pow_left hp1_53 2)
                have t6 := Nat.mul_le_mul t5 (by simpa [pow_one] using hp2_61 : 61 ≤ p2 ^ 1)
                exact Nat.mul_le_mul t6 (Nat.pow_le_pow_left hp3_63 2)
              have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 61 * 63 ^ 2 := by norm_num [LIMIT]
              omega
            have hp3_eq : p3 = 61 := by
              by_contra h
              have hp3_63 : 63 ≤ p3 := by
                have hne62 : p3 ≠ 62 := by intro h62; subst h62; norm_num at hp3
                omega
              have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 * 63 ^ 2 ≤ n := by
                have t5 := Nat.mul_le_mul_left (3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2) (Nat.pow_le_pow_left hp1_53 2)
                have t6 := Nat.mul_le_mul t5 (by simpa [pow_one] using hp2_59 : 59 ≤ p2 ^ 1)
                exact Nat.mul_le_mul t6 (Nat.pow_le_pow_left hp3_63 2)
              have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 * 63 ^ 2 := by norm_num [LIMIT]
              omega
            subst hp1_eq; subst hp2_eq; subst hp3_eq
            have hneq : 13 * sigmaPE 5 2 * sigmaPE 41 2 * sigmaPE 43 2 * sigmaPE 47 2 *
                sigmaPE 53 2 * sigmaPE 59 1 * sigmaPE 61 2 ≠
                2 * (3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 1 * 61 ^ 2) + 36 := by
              decide
            exact hneq h36
          · have he22 : 2 ≤ e2 := by omega
            have hp2_2 : 59 ^ 2 ≤ p2 ^ e2 := (Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he22)
            by_cases he31 : e3 = 1
            · -- Force a=b=c=d=e1=e2=2, p1=53, p2=59, p3=61
              have ha2 : a = 2 := by
                by_contra h; have ha3 : 3 ≤ a := by omega
                have hmul : 3 ^ 2 * 5 ^ 3 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ≤ n := by
                  have t1 := Nat.mul_le_mul_left (3 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 5) ha3)
                  have t2 := Nat.mul_le_mul t1 h41_2
                  have t3 := Nat.mul_le_mul t2 h43_2
                  have t4 := Nat.mul_le_mul t3 h47_2
                  have t5 := Nat.mul_le_mul t4 hp1_2
                  have t6 := Nat.mul_le_mul t5 hp2_2
                  exact Nat.mul_le_mul t6 hp3_1
                have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 3 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 := by norm_num [LIMIT]
                omega
              have hb_eq : b = 2 := by
                by_contra h; have hb3 : 3 ≤ b := by omega
                have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 3 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ≤ n := by
                  have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
                  have t2 := Nat.mul_le_mul t1 (Nat.pow_le_pow_right (by decide : 0 < 41) hb3)
                  have t3 := Nat.mul_le_mul t2 h43_2
                  have t4 := Nat.mul_le_mul t3 h47_2
                  have t5 := Nat.mul_le_mul t4 hp1_2
                  have t6 := Nat.mul_le_mul t5 hp2_2
                  exact Nat.mul_le_mul t6 hp3_1
                have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 3 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 := by norm_num [LIMIT]
                omega
              have hc_eq : c = 2 := by
                by_contra h; have hc3 : 3 ≤ c := by omega
                have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 3 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ≤ n := by
                  have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
                  have t2 := Nat.mul_le_mul t1 h41_2
                  have t3 := Nat.mul_le_mul t2 (Nat.pow_le_pow_right (by decide : 0 < 43) hc3)
                  have t4 := Nat.mul_le_mul t3 h47_2
                  have t5 := Nat.mul_le_mul t4 hp1_2
                  have t6 := Nat.mul_le_mul t5 hp2_2
                  exact Nat.mul_le_mul t6 hp3_1
                have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 3 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 := by norm_num [LIMIT]
                omega
              have hd_eq : d = 2 := by
                by_contra h; have hd3 : 3 ≤ d := by omega
                have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 3 * 53 ^ 2 * 59 ^ 2 * 61 ≤ n := by
                  have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
                  have t2 := Nat.mul_le_mul t1 h41_2
                  have t3 := Nat.mul_le_mul t2 h43_2
                  have t4 := Nat.mul_le_mul t3 (Nat.pow_le_pow_right (by decide : 0 < 47) hd3)
                  have t5 := Nat.mul_le_mul t4 hp1_2
                  have t6 := Nat.mul_le_mul t5 hp2_2
                  exact Nat.mul_le_mul t6 hp3_1
                have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 3 * 53 ^ 2 * 59 ^ 2 * 61 := by norm_num [LIMIT]
                omega
              have he1_eq : e1 = 2 := by
                by_contra h; have h3 : 3 ≤ e1 := by omega
                have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 3 * 59 ^ 2 * 61 ≤ n := by
                  have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
                  have t2 := Nat.mul_le_mul t1 h41_2
                  have t3 := Nat.mul_le_mul t2 h43_2
                  have t4 := Nat.mul_le_mul t3 h47_2
                  have t5 := Nat.mul_le_mul t4 ((Nat.pow_le_pow_left hp1_53 3).trans (Nat.pow_le_pow_right (by omega) h3))
                  have t6 := Nat.mul_le_mul t5 hp2_2
                  exact Nat.mul_le_mul t6 hp3_1
                have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 3 * 59 ^ 2 * 61 := by norm_num [LIMIT]
                omega
              have he2_eq : e2 = 2 := by
                by_contra h; have h3 : 3 ≤ e2 := by omega
                have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 3 * 61 ≤ n := by
                  have t1 := Nat.mul_le_mul_left (3 ^ 2) h5_2
                  have t2 := Nat.mul_le_mul t1 h41_2
                  have t3 := Nat.mul_le_mul t2 h43_2
                  have t4 := Nat.mul_le_mul t3 h47_2
                  have t5 := Nat.mul_le_mul t4 hp1_2
                  have t6 := Nat.mul_le_mul t5 ((Nat.pow_le_pow_left hp2_59 3).trans (Nat.pow_le_pow_right (by omega) h3))
                  exact Nat.mul_le_mul t6 hp3_1
                have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 3 * 61 := by norm_num [LIMIT]
                omega
              subst ha2; subst hb_eq; subst hc_eq; subst hd_eq; subst he1_eq; subst he2_eq; subst he31
              have hp1_eq : p1 = 53 := by
                by_contra h
                have hp1_57 : 57 ≤ p1 := by
                  by_contra hlt
                  have hle : p1 ≤ 56 := by omega
                  interval_cases p1
                  · exact h rfl
                  · norm_num at hp1
                  · norm_num at hp1
                  · norm_num at hp1
                have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 57 ^ 2 * 59 ^ 2 * 61 ≤ n := by
                  have t5 := Nat.mul_le_mul_left (3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2) (Nat.pow_le_pow_left hp1_57 2)
                  have t6 := Nat.mul_le_mul t5 (Nat.pow_le_pow_left hp2_59 2)
                  exact Nat.mul_le_mul t6 (by simpa [pow_one] using hp3_61 : 61 ≤ p3 ^ 1)
                have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 57 ^ 2 * 59 ^ 2 * 61 := by norm_num [LIMIT]
                omega
              have hp2_eq : p2 = 59 := by
                by_contra h
                have hp2_61 : 61 ≤ p2 := by
                  have hne60 : p2 ≠ 60 := by intro h60; subst h60; norm_num at hp2
                  omega
                have hp3_63 : 63 ≤ p3 := by omega
                have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 61 ^ 2 * 63 ≤ n := by
                  have t5 := Nat.mul_le_mul_left (3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2) (Nat.pow_le_pow_left hp1_53 2)
                  have t6 := Nat.mul_le_mul t5 (Nat.pow_le_pow_left hp2_61 2)
                  exact Nat.mul_le_mul t6 (by simpa [pow_one] using hp3_63 : 63 ≤ p3 ^ 1)
                have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 61 ^ 2 * 63 := by norm_num [LIMIT]
                omega
              have hp3_eq : p3 = 61 := by
                by_contra h
                have hp3_67 : 67 ≤ p3 := by
                  by_contra hlt
                  have hle : p3 ≤ 66 := by omega
                  interval_cases p3
                  · exact h rfl
                  · norm_num at hp3
                  · norm_num at hp3
                  · norm_num at hp3
                  · norm_num at hp3
                  · norm_num at hp3
                have hmul : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 67 ≤ n := by
                  have t5 := Nat.mul_le_mul_left (3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2) (Nat.pow_le_pow_left hp1_53 2)
                  have t6 := Nat.mul_le_mul t5 (Nat.pow_le_pow_left hp2_59 2)
                  exact Nat.mul_le_mul t6 (by simpa [pow_one] using hp3_67 : 67 ≤ p3 ^ 1)
                have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 67 := by norm_num [LIMIT]
                omega
              subst hp1_eq; subst hp2_eq; subst hp3_eq
              have hneq : 13 * sigmaPE 5 2 * sigmaPE 41 2 * sigmaPE 43 2 * sigmaPE 47 2 *
                  sigmaPE 53 2 * sigmaPE 59 2 * sigmaPE 61 1 ≠
                  2 * (3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 1) + 36 := by
                decide
              exact hneq h36
            · exact all_ge2_false hb2 hc2 hd2 he12 he22 (by omega)

/- Part 4: Kernel-verified refutation of Delta in {2, 22} -/

private def badSig (s : ℕ) : Bool :=
  s % 3 == 0 || s % 5 == 0 || s % 41 == 0 || s % 43 == 0 || s % 47 == 0

private def noSmallDiv (x : ℕ) : Bool :=
  x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 &&
  x % 11 != 0 && x % 13 != 0 && x % 17 != 0 && x % 19 != 0 &&
  x % 23 != 0 && x % 29 != 0 && x % 31 != 0 && x % 37 != 0 &&
  x % 41 != 0 && x % 43 != 0 && x % 47 != 0

private lemma noSmallDiv_of_prime {p : ℕ} (hp : p.Prime) (h53 : 53 ≤ p) :
    noSmallDiv p = true := by
  have hndvd : ∀ q, q.Prime → q < 53 → p % q ≠ 0 := by
    intro q hq hq53 hmod
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd
    omega
  simp only [noSmallDiv, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hndvd 2 (by norm_num) (by decide),
    hndvd 3 (by norm_num) (by decide)⟩,
    hndvd 5 (by norm_num) (by decide)⟩,
    hndvd 7 (by norm_num) (by decide)⟩,
    hndvd 11 (by norm_num) (by decide)⟩,
    hndvd 13 (by norm_num) (by decide)⟩,
    hndvd 17 (by norm_num) (by decide)⟩,
    hndvd 19 (by norm_num) (by decide)⟩,
    hndvd 23 (by norm_num) (by decide)⟩,
    hndvd 29 (by norm_num) (by decide)⟩,
    hndvd 31 (by norm_num) (by decide)⟩,
    hndvd 37 (by norm_num) (by decide)⟩,
    hndvd 41 (by norm_num) (by decide)⟩,
    hndvd 43 (by norm_num) (by decide)⟩,
    hndvd 47 (by norm_num) (by decide)⟩

private def cands (hi : ℕ) : List ℕ :=
  ((List.range ((hi - 51) / 2)).map (fun i => 53 + 2 * i)).filter noSmallDiv

private lemma cands_pairwise (hi : ℕ) : (cands hi).Pairwise (· ≤ ·) := by
  unfold cands
  refine List.Pairwise.filter noSmallDiv ?_
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun {a b} h => by omega)

private lemma mem_cands_of_prime {p hi : ℕ} (hp : p.Prime) (h53 : 53 ≤ p) (hlt : p < hi) :
    p ∈ cands hi := by
  unfold cands
  rw [List.mem_filter]
  refine ⟨?_, noSmallDiv_of_prime hp h53⟩
  rw [List.mem_map]
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  refine ⟨(p - 53) / 2, List.mem_range.mpr (by omega), by omega⟩

private lemma cands_ge_53 {hi x : ℕ} (hx : x ∈ cands hi) : 53 ≤ x := by
  unfold cands at hx
  rw [List.mem_filter, List.mem_map] at hx
  rcases hx.1 with ⟨i, _, rfl⟩
  omega

private def allUntil (p stop : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => if stop x then true else p x && allUntil p stop xs

private lemma allUntil_sound {p stop : ℕ → Bool}
    (hmono : ∀ a b, 53 ≤ a → a ≤ b → stop a = true → stop b = true) :
    ∀ {xs : List ℕ}, xs.Pairwise (· ≤ ·) → (∀ y ∈ xs, 53 ≤ y) →
      allUntil p stop xs = true →
      ∀ x ∈ xs, stop x = false → p x = true := by
  intro xs hpw hge hall x hx hns
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw
    simp only [allUntil] at hall
    split at hall
    · rename_i hstop_a
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxtl
      · rw [hstop_a] at hns; cases hns
      · have hax : a ≤ x := hpw.1 x hxtl
        have ha53 : 53 ≤ a := hge a (by simp)
        have := hmono a x ha53 hax hstop_a
        rw [this] at hns; cases hns
    · rw [Bool.and_eq_true] at hall
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxtl
      · exact hall.1
      · exact ih hpw.2 (fun y hy => hge y (by simp [hy])) hall.2 hxtl

private def cands93 : List ℕ := cands 93
private def cands149 : List ℕ := cands 149
private def cands500 : List ℕ := cands 500

private def sigmaPEFast (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPEFast p e * p + 1

private lemma sigmaPEFast_eq (p e : ℕ) : sigmaPEFast p e = sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPEFast, sigmaPE_zero]
  | succ e ih => rw [sigmaPEFast, ih, sigmaPE_succ]

private def checkTgt (m2 s2 p2 tgt : ℕ) : Bool :=
  let D := 2 * m2 - s2
  if s2 ≤ tgt then true
  else if (s2 - tgt) % D != 0 then true
  else
    let p3 := (s2 - tgt) / D
    if p3 < p2 + 2 || m2 * p3 ≥ LIMIT || badSig (p3 + 1) || !(noSmallDiv p3) then true
    else false

private def checkE3Ge2Loop (m2 s2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, p3e, sp3 =>
    let m3 := m2 * p3e
    if m3 ≥ LIMIT then true
    else
      let ok := badSig sp3 || (s2 * sp3 != 2 * m3 + 2 && s2 * sp3 != 2 * m3 + 22)
      ok && checkE3Ge2Loop m2 s2 p3 fuel (p3e * p3) (sp3 * p3 + 1)

private def checkE3Ge2 (m2 s2 p2 : ℕ) : Bool :=
  allUntil
    (fun p3 =>
      if p3 ≤ p2 then true
      else checkE3Ge2Loop m2 s2 p3 4 (p3 * p3) (p3 * p3 + p3 + 1))
    (fun p3 => decide (m2 * p3 * p3 ≥ LIMIT) || decide (s2 * p3 ≤ 2 * m2 * (p3 - 1)))
    cands500

private def checkM2 (m2 s2 p2 : ℕ) : Bool :=
  if s2 ≥ 2 * m2 || s2 * (p2 + 2) ≤ 2 * m2 * (p2 + 1) then true
  else
    (decide (m2 * 500 * 500 ≥ LIMIT) || decide (s2 * 500 ≤ 2 * m2 * 499)) &&
    checkTgt m2 s2 p2 2 &&
    checkTgt m2 s2 p2 22 &&
    (decide (m2 * (p2 + 2) * (p2 + 2) ≥ LIMIT) || checkE3Ge2 m2 s2 p2)

private def checkE2Loop (m1 s1 p2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, p2e, sp2 =>
    let m2 := m1 * p2e
    if m2 * (p2 + 2) ≥ LIMIT then true
    else
      let ok := if badSig sp2 then true else checkM2 m2 (s1 * sp2) p2
      ok && checkE2Loop m1 s1 p2 fuel (p2e * p2) (sp2 * p2 + 1)

private def checkM1 (m1 s1 p1 : ℕ) : Bool :=
  if s1 ≥ 2 * m1 then true
  else
    decide (s1 * 149 ^ 2 ≤ 2 * m1 * 148 ^ 2) &&
    allUntil
      (fun p2 =>
        if p2 ≤ p1 then true
        else checkE2Loop m1 s1 p2 5 p2 (p2 + 1))
      (fun p2 => decide (m1 * p2 * (p2 + 2) ≥ LIMIT) || decide (s1 * p2 ^ 2 ≤ 2 * m1 * (p2 - 1) ^ 2))
      cands149

private def checkE1Loop (m0 s0 p1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, p1e, sp1 =>
    let m1 := m0 * p1e
    if m1 * (p1 + 2) * (p1 + 4) ≥ LIMIT then true
    else
      let ok := if badSig sp1 then true else checkM1 m1 (s0 * sp1) p1
      ok && checkE1Loop m0 s0 p1 fuel (p1e * p1) (sp1 * p1 + 1)

private def checkM0 (a b c d : ℕ) : Bool :=
  let m0 := 9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d
  let s0 := 13 * sigmaPEFast 5 a * sigmaPEFast 41 b * sigmaPEFast 43 c * sigmaPEFast 47 d
  if m0 * 53 * 59 * 61 ≥ LIMIT then true
  else
    decide (s0 * 93 ^ 3 ≤ 2 * m0 * 92 ^ 3) &&
    allUntil
      (fun p1 => checkE1Loop m0 s0 p1 5 p1 (p1 + 1))
      (fun p1 => decide (m0 * p1 * (p1 + 2) * (p1 + 4) ≥ LIMIT) || decide (s0 * p1 ^ 3 ≤ 2 * m0 * (p1 - 1) ^ 3))
      cands93

private lemma chk_2_2_1_2 : checkM0 2 2 1 2 = true := by decide +kernel
private lemma chk_2_2_1_4 : checkM0 2 2 1 4 = true := by decide +kernel
private lemma chk_2_2_4_2 : checkM0 2 2 4 2 = true := by decide +kernel
private lemma chk_4_2_1_2 : checkM0 4 2 1 2 = true := by decide +kernel
private lemma chk_4_2_1_4 : checkM0 4 2 1 4 = true := by decide +kernel
private lemma chk_6_2_1_2 : checkM0 6 2 1 2 = true := by decide +kernel
private lemma chk_8_2_1_2 : checkM0 8 2 1 2 = true := by decide +kernel

private lemma checkE3Ge2Loop_sound {m2 s2 p3 : ℕ} (hp3_pos : 0 < p3) :
    ∀ fuel p3e sp3, checkE3Ge2Loop m2 s2 p3 fuel p3e sp3 = true →
      ∀ k < fuel,
        m2 * (p3e * p3 ^ k) < LIMIT →
        badSig (sp3 * p3 ^ k + sigmaPE p3 k - p3 ^ k) = false →
        s2 * (sp3 * p3 ^ k + sigmaPE p3 k - p3 ^ k) ≠ 2 * (m2 * (p3e * p3 ^ k)) + 2 ∧
        s2 * (sp3 * p3 ^ k + sigmaPE p3 k - p3 ^ k) ≠ 2 * (m2 * (p3e * p3 ^ k)) + 22 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ k hk; omega
  | succ fuel ih =>
    intro p3e sp3 hchk k hk hlt hnbad
    simp only [checkE3Ge2Loop] at hchk
    split at hchk
    · rename_i hge
      have : p3e ≤ p3e * p3 ^ k := Nat.le_mul_of_pos_right p3e (pow_pos hp3_pos k)
      have : m2 * p3e ≤ m2 * (p3e * p3 ^ k) := Nat.mul_le_mul_left m2 this
      omega
    · rw [Bool.and_eq_true] at hchk
      cases k with
      | zero =>
        simp only [pow_zero, mul_one, sigmaPE_zero, Nat.add_sub_cancel] at hlt hnbad ⊢
        have hok := hchk.1
        rw [hnbad, Bool.false_or, Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hok
        exact hok
      | succ k' =>
        have h1 := ih (p3e * p3) (sp3 * p3 + 1) hchk.2 k' (by omega)
        have heq_p : p3e * p3 ^ (k' + 1) = p3e * p3 * p3 ^ k' := by rw [pow_succ']; ring
        have hge_pow : p3 ^ k' ≤ sigmaPE p3 k' :=
          Finset.single_le_sum (f := fun i => p3 ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        have heq_s : sp3 * p3 ^ (k' + 1) + sigmaPE p3 (k' + 1) - p3 ^ (k' + 1) =
            (sp3 * p3 + 1) * p3 ^ k' + sigmaPE p3 k' - p3 ^ k' := by
          have hsig_s : sigmaPE p3 (k' + 1) = sigmaPE p3 k' + p3 ^ (k' + 1) := by
            unfold sigmaPE; exact Finset.sum_range_succ (fun i => p3 ^ i) (k' + 1)
          rw [hsig_s, ← add_assoc, Nat.add_sub_cancel]
          have : (sp3 * p3 + 1) * p3 ^ k' = sp3 * p3 ^ (k' + 1) + p3 ^ k' := by
            rw [pow_succ']; ring
          rw [this]
          omega
        rw [heq_p] at hlt ⊢
        rw [heq_s] at hnbad ⊢
        exact h1 hlt hnbad

private lemma checkE3Ge2Loop_applied {m2 s2 p3 e3 : ℕ} (hp3_pos : 0 < p3)
    (hchk : checkE3Ge2Loop m2 s2 p3 4 (p3 * p3) (p3 * p3 + p3 + 1) = true)
    (he3_lo : 2 ≤ e3) (he3_hi : e3 ≤ 5)
    (hlt : m2 * p3 ^ e3 < LIMIT)
    (hnbad : badSig (sigmaPE p3 e3) = false) :
    s2 * sigmaPE p3 e3 ≠ 2 * (m2 * p3 ^ e3) + 2 ∧
    s2 * sigmaPE p3 e3 ≠ 2 * (m2 * p3 ^ e3) + 22 := by
  have h1 := checkE3Ge2Loop_sound hp3_pos 4 (p3 * p3) (p3 * p3 + p3 + 1) hchk (e3 - 2) (by omega)
  have hp_eq : p3 * p3 * p3 ^ (e3 - 2) = p3 ^ e3 := by
    have : 2 + (e3 - 2) = e3 := by omega
    calc p3 * p3 * p3 ^ (e3 - 2) = p3 ^ 2 * p3 ^ (e3 - 2) := by ring
      _ = p3 ^ (2 + (e3 - 2)) := (pow_add p3 2 (e3 - 2)).symm
      _ = p3 ^ e3 := by rw [this]
  have hs_eq : (p3 * p3 + p3 + 1) * p3 ^ (e3 - 2) + sigmaPE p3 (e3 - 2) - p3 ^ (e3 - 2) = sigmaPE p3 e3 := by
    have hgen : ∀ k, (p3 * p3 + p3 + 1) * p3 ^ k + sigmaPE p3 k - p3 ^ k = sigmaPE p3 (k + 2) := by
      intro k
      induction k with
      | zero => simp [sigmaPE_succ, sigmaPE_zero]; ring
      | succ k ih =>
        have h2 : sigmaPE p3 (k + 1) = sigmaPE p3 k * p3 + 1 := sigmaPE_succ p3 k
        have h3 : sigmaPE p3 (k + 1 + 2) = sigmaPE p3 (k + 2) * p3 + 1 := sigmaPE_succ p3 (k + 2)
        have hge : p3 ^ k ≤ sigmaPE p3 k :=
          Finset.single_le_sum (f := fun i => p3 ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        have hge_m : p3 ^ k * p3 ≤ sigmaPE p3 k * p3 := Nat.mul_le_mul_right p3 hge
        rw [h3, ← ih, h2, pow_succ]
        have hmul : ((p3 * p3 + p3 + 1) * p3 ^ k + sigmaPE p3 k - p3 ^ k) * p3 =
            (p3 * p3 + p3 + 1) * (p3 ^ k * p3) + sigmaPE p3 k * p3 - p3 ^ k * p3 := by
          rw [Nat.sub_mul, Nat.add_mul, mul_assoc]
        rw [hmul]
        omega
    have he3_eq : e3 - 2 + 2 = e3 := by omega
    rw [hgen (e3 - 2), he3_eq]
  rw [hp_eq, hs_eq] at h1
  exact h1 hlt hnbad

private lemma checkLoop_sound_gen {P : ℕ → ℕ → Bool} {B : ℕ} {m s p : ℕ}
    (hp_pos : 0 < p) :
    ∀ fuel pe sp,
      (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
        (fun _ _ => true)
        (fun _ ih pe sp =>
          if m * pe * B ≥ LIMIT then true
          else (if badSig sp then true else P (m * pe) (s * sp)) && ih (pe * p) (sp * p + 1))
        fuel pe sp) = true →
      ∀ k < fuel,
        m * (pe * p ^ k) * B < LIMIT →
        badSig (sp * p ^ k + sigmaPE p k - p ^ k) = false →
        P (m * (pe * p ^ k)) (s * (sp * p ^ k + sigmaPE p k - p ^ k)) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ k hk; omega
  | succ fuel ih =>
    intro pe sp hchk k hk hlt hnbad
    dsimp only at hchk
    split at hchk
    · rename_i hge
      have h1 : pe ≤ pe * p ^ k := Nat.le_mul_of_pos_right pe (pow_pos hp_pos k)
      have h2 : m * pe * B ≤ m * (pe * p ^ k) * B :=
        Nat.mul_le_mul_right B (Nat.mul_le_mul_left m h1)
      omega
    · rw [Bool.and_eq_true] at hchk
      cases k with
      | zero =>
        simp only [pow_zero, mul_one, sigmaPE_zero, Nat.add_sub_cancel] at hlt hnbad ⊢
        have hok := hchk.1
        rw [hnbad] at hok
        exact hok
      | succ k' =>
        have hrec := ih (pe * p) (sp * p + 1) hchk.2 k' (by omega)
        have heq_p : pe * p ^ (k' + 1) = pe * p * p ^ k' := by rw [pow_succ']; ring
        have hge_pow : p ^ k' ≤ sigmaPE p k' :=
          Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        have heq_s : sp * p ^ (k' + 1) + sigmaPE p (k' + 1) - p ^ (k' + 1) =
            (sp * p + 1) * p ^ k' + sigmaPE p k' - p ^ k' := by
          have hs2 : sigmaPE p (k' + 1) = sigmaPE p k' + p ^ (k' + 1) := by
            unfold sigmaPE; exact Finset.sum_range_succ (fun i => p ^ i) (k' + 1)
          rw [hs2, ← add_assoc, Nat.add_sub_cancel]
          have : (sp * p + 1) * p ^ k' = sp * p ^ (k' + 1) + p ^ k' := by rw [pow_succ']; ring
          rw [this]; omega
        rw [heq_p] at hlt ⊢
        rw [heq_s] at hnbad ⊢
        exact hrec hlt hnbad

private lemma checkE2Loop_applied {m1 s1 p2 e2 : ℕ} (hp2 : 0 < p2)
    (hchk : checkE2Loop m1 s1 p2 5 p2 (p2 + 1) = true)
    (he2_lo : 1 ≤ e2) (he2_hi : e2 ≤ 5)
    (hlt : m1 * p2 ^ e2 * (p2 + 2) < LIMIT)
    (hnbad : badSig (sigmaPE p2 e2) = false) :
    checkM2 (m1 * p2 ^ e2) (s1 * sigmaPE p2 e2) p2 = true := by
  have hrec_eq : ∀ fuel pe sp, checkE2Loop m1 s1 p2 fuel pe sp =
      Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
        (fun _ _ => true)
        (fun _ ih pe sp =>
          if m1 * pe * (p2 + 2) ≥ LIMIT then true
          else (if badSig sp then true else checkM2 (m1 * pe) (s1 * sp) p2) && ih (pe * p2) (sp * p2 + 1))
        fuel pe sp := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rfl
    | succ f ih => intro pe sp; simp only [checkE2Loop, ih]
  rw [hrec_eq] at hchk
  have h1 := checkLoop_sound_gen (P := fun m s => checkM2 m s p2) (B := p2 + 2) hp2 5 p2 (p2 + 1) hchk (e2 - 1) (by omega)
  have hp_eq : p2 * p2 ^ (e2 - 1) = p2 ^ e2 := by
    have : 1 + (e2 - 1) = e2 := by omega
    calc p2 * p2 ^ (e2 - 1) = p2 ^ 1 * p2 ^ (e2 - 1) := by ring
      _ = p2 ^ (1 + (e2 - 1)) := (pow_add p2 1 (e2 - 1)).symm
      _ = p2 ^ e2 := by rw [this]
  have hs_eq : (p2 + 1) * p2 ^ (e2 - 1) + sigmaPE p2 (e2 - 1) - p2 ^ (e2 - 1) = sigmaPE p2 e2 := by
    have hge : p2 ^ (e2 - 1) ≤ sigmaPE p2 (e2 - 1) :=
      Finset.single_le_sum (f := fun i => p2 ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hsig : sigmaPE p2 e2 = sigmaPE p2 (e2 - 1) + p2 ^ e2 := by
      have hsub : e2 - 1 + 1 = e2 := by omega
      have h2 := Finset.sum_range_succ (fun i => p2 ^ i) (e2 - 1 + 1)
      have h3 : sigmaPE p2 e2 = ∑ i ∈ Finset.range (e2 - 1 + 1 + 1), p2 ^ i := by
        unfold sigmaPE; rw [hsub]
      rw [h3, h2]; unfold sigmaPE; rw [hsub]
    have hmul : (p2 + 1) * p2 ^ (e2 - 1) = p2 ^ e2 + p2 ^ (e2 - 1) := by
      rw [← hp_eq]; ring
    rw [hmul, hsig]; omega
  rw [hp_eq, hs_eq] at h1
  exact h1 hlt hnbad

private lemma checkE1Loop_applied {m0 s0 p1 e1 : ℕ} (hp1 : 0 < p1)
    (hchk : checkE1Loop m0 s0 p1 5 p1 (p1 + 1) = true)
    (he1_lo : 1 ≤ e1) (he1_hi : e1 ≤ 5)
    (hlt : m0 * p1 ^ e1 * (p1 + 2) * (p1 + 4) < LIMIT)
    (hnbad : badSig (sigmaPE p1 e1) = false) :
    checkM1 (m0 * p1 ^ e1) (s0 * sigmaPE p1 e1) p1 = true := by
  have hrec_eq : ∀ fuel pe sp, checkE1Loop m0 s0 p1 fuel pe sp =
      Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
        (fun _ _ => true)
        (fun _ ih pe sp =>
          if m0 * pe * ((p1 + 2) * (p1 + 4)) ≥ LIMIT then true
          else (if badSig sp then true else checkM1 (m0 * pe) (s0 * sp) p1) && ih (pe * p1) (sp * p1 + 1))
        fuel pe sp := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rfl
    | succ f ih => intro pe sp; simp only [checkE1Loop, ih, mul_assoc]
  rw [hrec_eq] at hchk
  have h1 := checkLoop_sound_gen (P := fun m s => checkM1 m s p1) (B := (p1 + 2) * (p1 + 4)) hp1 5 p1 (p1 + 1) hchk (e1 - 1) (by omega)
  have hp_eq : p1 * p1 ^ (e1 - 1) = p1 ^ e1 := by
    have : 1 + (e1 - 1) = e1 := by omega
    calc p1 * p1 ^ (e1 - 1) = p1 ^ 1 * p1 ^ (e1 - 1) := by ring
      _ = p1 ^ (1 + (e1 - 1)) := (pow_add p1 1 (e1 - 1)).symm
      _ = p1 ^ e1 := by rw [this]
  have hs_eq : (p1 + 1) * p1 ^ (e1 - 1) + sigmaPE p1 (e1 - 1) - p1 ^ (e1 - 1) = sigmaPE p1 e1 := by
    have hge : p1 ^ (e1 - 1) ≤ sigmaPE p1 (e1 - 1) :=
      Finset.single_le_sum (f := fun i => p1 ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hsig : sigmaPE p1 e1 = sigmaPE p1 (e1 - 1) + p1 ^ e1 := by
      have hsub : e1 - 1 + 1 = e1 := by omega
      have h2 := Finset.sum_range_succ (fun i => p1 ^ i) (e1 - 1 + 1)
      have h3 : sigmaPE p1 e1 = ∑ i ∈ Finset.range (e1 - 1 + 1 + 1), p1 ^ i := by
        unfold sigmaPE; rw [hsub]
      rw [h3, h2]; unfold sigmaPE; rw [hsub]
    have hmul : (p1 + 1) * p1 ^ (e1 - 1) = p1 ^ e1 + p1 ^ (e1 - 1) := by
      rw [← hp_eq]; ring
    rw [hmul, hsig]; omega
  rw [hp_eq, hs_eq] at h1
  exact h1 (by rw [← mul_assoc]; exact hlt) hnbad

private lemma valid_a_mem {a : ℕ} (ha2 : 2 ≤ a) (ha14 : a ≤ 14)
    (hnb : badSig (sigmaPE 5 a) = false) : a ∈ ([2, 4, 6, 8, 10, 12, 14] : List ℕ) := by
  rw [← sigmaPEFast_eq] at hnb
  interval_cases a <;> first | (exfalso; revert hnb; decide) | decide

private lemma valid_b_eq {b : ℕ} (hb1 : 1 ≤ b) (hb6 : b ≤ 6)
    (hnb : badSig (sigmaPE 41 b) = false) : b = 2 := by
  rw [← sigmaPEFast_eq] at hnb
  interval_cases b <;> first | (exfalso; revert hnb; decide) | rfl

private lemma valid_c_mem {c : ℕ} (hc1 : 1 ≤ c) (hc6 : c ≤ 6)
    (hnb : badSig (sigmaPE 43 c) = false) : c ∈ ([1, 4, 6] : List ℕ) := by
  rw [← sigmaPEFast_eq] at hnb
  interval_cases c <;> first | (exfalso; revert hnb; decide) | decide

private lemma valid_d_mem {d : ℕ} (hd1 : 1 ≤ d) (hd6 : d ≤ 6)
    (hnb : badSig (sigmaPE 47 d) = false) : d ∈ ([2, 4] : List ℕ) := by
  rw [← sigmaPEFast_eq] at hnb
  interval_cases d <;> first | (exfalso; revert hnb; decide) | decide

private lemma checkM0_all_valid {a c d : ℕ}
    (ha : a ∈ ([2, 4, 6, 8, 10, 12, 14] : List ℕ))
    (hc : c ∈ ([1, 4, 6] : List ℕ))
    (hd : d ∈ ([2, 4] : List ℕ))
    (hlt : 9 * 5 ^ a * 41 ^ 2 * 43 ^ c * 47 ^ d * 53 * 59 * 61 < LIMIT) :
    checkM0 a 2 c d = true := by
  have hmem : (a, c, d) ∈ ([(2, 1, 2), (2, 1, 4), (2, 4, 2), (4, 1, 2),
      (4, 1, 4), (6, 1, 2), (8, 1, 2)] : List (ℕ × ℕ × ℕ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hc hd
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    first | decide | (exfalso; norm_num [LIMIT] at hlt)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chk_2_2_1_2
  · exact chk_2_2_1_4
  · exact chk_2_2_4_2
  · exact chk_4_2_1_2
  · exact chk_4_2_1_4
  · exact chk_6_2_1_2
  · exact chk_8_2_1_2

private lemma refute_delta_2_22
    {a b c d p1 p2 p3 e1 e2 e3 : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_53 : 53 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hn_lt : 9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 < LIMIT)
    (hdef1 : 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 <
      2 * (9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1))
    (hdef2 : 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 <
      2 * (9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2))
    (hnb5 : badSig (sigmaPE 5 a) = false)
    (hnb41 : badSig (sigmaPE 41 b) = false)
    (hnb43 : badSig (sigmaPE 43 c) = false)
    (hnb47 : badSig (sigmaPE 47 d) = false)
    (hnb1 : badSig (sigmaPE p1 e1) = false)
    (hnb2 : badSig (sigmaPE p2 e2) = false)
    (hnb3 : badSig (sigmaPE p3 e3) = false)
    (hΔ : 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 =
            2 * (9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) + 2 ∨
          13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 =
            2 * (9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) + 22) :
    False := by
  have hp2_59 : 59 ≤ p2 := by
    by_contra h
    have hlt : p2 < 59 := Nat.lt_of_not_ge h
    have hge : 55 ≤ p2 := by omega
    interval_cases p2 <;> norm_num at hp2
  have hp3_61 : 61 ≤ p3 := by omega
  have hp1e_ge : p1 ≤ p1 ^ e1 := le_self_pow₀ (by omega) (by omega)
  have hp2e_ge : p2 ≤ p2 ^ e2 := le_self_pow₀ (by omega) (by omega)
  have hp3e_ge : p3 ≤ p3 ^ e3 := le_self_pow₀ (by omega) (by omega)
  -- Bound a, b, c, d
  have ha14 : a ≤ 14 := by
    by_contra h
    have h15 : 15 ≤ a := Nat.lt_of_not_ge h
    have t1 : 9 * 5 ^ 15 * 41 * 43 * 47 ≤ 9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) h15))
        (le_self_pow₀ (by decide) (by omega))) (le_self_pow₀ (by decide) (by omega))) (le_self_pow₀ (by decide) (by omega))
    have t2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t1 (by omega : 53 ≤ p1 ^ e1))
      (by omega : 59 ≤ p2 ^ e2)) (by omega : 61 ≤ p3 ^ e3)
    have hbig : LIMIT ≤ 9 * 5 ^ 15 * 41 * 43 * 47 * 53 * 59 * 61 := by norm_num [LIMIT]
    omega
  have hb6 : b ≤ 6 := by
    by_contra h
    have h7 : 7 ≤ b := Nat.lt_of_not_ge h
    have t1 : 9 * 25 * 41 ^ 7 * 43 * 47 ≤ 9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (by
        calc 25 = 5 ^ 2 := by decide
          _ ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha))
        (Nat.pow_le_pow_right (by decide) h7)) (le_self_pow₀ (by decide) (by omega))) (le_self_pow₀ (by decide) (by omega))
    have t2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t1 (by omega : 53 ≤ p1 ^ e1))
      (by omega : 59 ≤ p2 ^ e2)) (by omega : 61 ≤ p3 ^ e3)
    have hbig : LIMIT ≤ 9 * 25 * 41 ^ 7 * 43 * 47 * 53 * 59 * 61 := by norm_num [LIMIT]
    omega
  have hc6 : c ≤ 6 := by
    by_contra h
    have h7 : 7 ≤ c := Nat.lt_of_not_ge h
    have t1 : 9 * 25 * 41 * 43 ^ 7 * 47 ≤ 9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (by
        calc 25 = 5 ^ 2 := by decide
          _ ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha))
        (le_self_pow₀ (by decide) (by omega))) (Nat.pow_le_pow_right (by decide) h7)) (le_self_pow₀ (by decide) (by omega))
    have t2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t1 (by omega : 53 ≤ p1 ^ e1))
      (by omega : 59 ≤ p2 ^ e2)) (by omega : 61 ≤ p3 ^ e3)
    have hbig : LIMIT ≤ 9 * 25 * 41 * 43 ^ 7 * 47 * 53 * 59 * 61 := by norm_num [LIMIT]
    omega
  have hd6 : d ≤ 6 := by
    by_contra h
    have h7 : 7 ≤ d := Nat.lt_of_not_ge h
    have t1 : 9 * 25 * 41 * 43 * 47 ^ 7 ≤ 9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (by
        calc 25 = 5 ^ 2 := by decide
          _ ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha))
        (le_self_pow₀ (by decide) (by omega))) (le_self_pow₀ (by decide) (by omega))) (Nat.pow_le_pow_right (by decide) h7)
    have t2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t1 (by omega : 53 ≤ p1 ^ e1))
      (by omega : 59 ≤ p2 ^ e2)) (by omega : 61 ≤ p3 ^ e3)
    have hbig : LIMIT ≤ 9 * 25 * 41 * 43 * 47 ^ 7 * 53 * 59 * 61 := by norm_num [LIMIT]
    omega
  have ha_mem := valid_a_mem ha ha14 hnb5
  have hb_eq : b = 2 := valid_b_eq hb hb6 hnb41
  have hc_mem := valid_c_mem hc hc6 hnb43
  have hd_mem := valid_d_mem hd hd6 hnb47
  subst hb_eq
  set m0 := 9 * 5 ^ a * 41 ^ 2 * 43 ^ c * 47 ^ d
  set s0 := 13 * sigmaPE 5 a * sigmaPE 41 2 * sigmaPE 43 c * sigmaPE 47 d
  set m1 := m0 * p1 ^ e1
  set s1 := s0 * sigmaPE p1 e1
  set m2 := m1 * p2 ^ e2
  set s2 := s1 * sigmaPE p2 e2
  set n := m2 * p3 ^ e3
  set sn := s2 * sigmaPE p3 e3
  have habund : 2 * n < sn := by rcases hΔ with h | h <;> omega
  have hm0_min : 9 * 25 * 41 ^ 2 * 43 * 47 ^ 2 ≤ m0 := by
    have hd2 : 2 ≤ d := by simp at hd_mem; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (by
      calc 25 = 5 ^ 2 := by decide
        _ ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha)) le_rfl) (le_self_pow₀ (by decide) (by omega)))
      (Nat.pow_le_pow_right (by decide) hd2)
  have hm0_lt : m0 * 53 * 59 * 61 < LIMIT := by
    have t1 : m0 * 53 ≤ m1 := Nat.mul_le_mul_left m0 (by omega)
    have t2 : m0 * 53 * 59 ≤ m2 := Nat.mul_le_mul t1 (by omega)
    have t3 : m0 * 53 * 59 * 61 ≤ n := Nat.mul_le_mul t2 (by omega)
    exact lt_of_le_of_lt t3 hn_lt
  have he1_le5 : e1 ≤ 5 := by
    by_contra h
    have h6 : 6 ≤ e1 := Nat.lt_of_not_ge h
    have hp : 53 ^ 6 ≤ p1 ^ e1 := (Nat.pow_le_pow_left hp1_53 6).trans (Nat.pow_le_pow_right (by omega) h6)
    have t1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0_min hp) (by omega : 59 ≤ p2 ^ e2)) (by omega : 61 ≤ p3 ^ e3)
    have hbig : LIMIT ≤ 9 * 25 * 41 ^ 2 * 43 * 47 ^ 2 * 53 ^ 6 * 59 * 61 := by norm_num [LIMIT]
    exact not_le.mpr (lt_of_le_of_lt t1 hn_lt) hbig
  have he2_le5 : e2 ≤ 5 := by
    by_contra h
    have h6 : 6 ≤ e2 := Nat.lt_of_not_ge h
    have hp : 59 ^ 6 ≤ p2 ^ e2 := (Nat.pow_le_pow_left hp2_59 6).trans (Nat.pow_le_pow_right (by omega) h6)
    have t1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0_min (by omega : 53 ≤ p1 ^ e1)) hp) (by omega : 61 ≤ p3 ^ e3)
    have hbig : LIMIT ≤ 9 * 25 * 41 ^ 2 * 43 * 47 ^ 2 * 53 * 59 ^ 6 * 61 := by norm_num [LIMIT]
    exact not_le.mpr (lt_of_le_of_lt t1 hn_lt) hbig
  have he3_le5 : e3 ≤ 5 := by
    by_contra h
    have h6 : 6 ≤ e3 := Nat.lt_of_not_ge h
    have hp : 61 ^ 6 ≤ p3 ^ e3 := (Nat.pow_le_pow_left hp3_61 6).trans (Nat.pow_le_pow_right (by omega) h6)
    have t1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0_min (by omega : 53 ≤ p1 ^ e1)) (by omega : 59 ≤ p2 ^ e2)) hp
    have hbig : LIMIT ≤ 9 * 25 * 41 ^ 2 * 43 * 47 ^ 2 * 53 * 59 * 61 ^ 6 := by norm_num [LIMIT]
    exact not_le.mpr (lt_of_le_of_lt t1 hn_lt) hbig
  -- Abundancy-ratio lower bounds for each stage
  have hab_p1 : ∀ B, 2 ≤ B → B ≤ p1 → 2 * m0 * (B - 1) ^ 3 < s0 * B ^ 3 := by
    intro B hB hBp
    have h1 := sigmaPE_mul_sub_lt_of_le hB (by omega : B ≤ p1) e1
    have h2 := sigmaPE_mul_sub_lt_of_le hB (by omega : B ≤ p2) e2
    have h3 := sigmaPE_mul_sub_lt_of_le hB (by omega : B ≤ p3) e3
    have hmul : (sigmaPE p1 e1 * (B - 1)) * (sigmaPE p2 e2 * (B - 1)) * (sigmaPE p3 e3 * (B - 1)) <
        (B * p1 ^ e1) * (B * p2 ^ e2) * (B * p3 ^ e3) :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) h3
    have hs0_pos : 0 < s0 := by
      have := sigmaPE_pos 5 a; have := sigmaPE_pos 41 2; have := sigmaPE_pos 43 c; have := sigmaPE_pos 47 d; positivity
    have hlt : 2 * n * (B - 1) ^ 3 < (s0 * B ^ 3) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3) := by
      calc 2 * n * (B - 1) ^ 3
          < sn * (B - 1) ^ 3 := Nat.mul_lt_mul_of_pos_right habund (pow_pos (by omega) 3)
        _ = s0 * ((sigmaPE p1 e1 * (B - 1)) * (sigmaPE p2 e2 * (B - 1)) * (sigmaPE p3 e3 * (B - 1))) := by ring
        _ < s0 * ((B * p1 ^ e1) * (B * p2 ^ e2) * (B * p3 ^ e3)) := Nat.mul_lt_mul_of_pos_left hmul hs0_pos
        _ = (s0 * B ^ 3) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3) := by ring
    have hrew : 2 * n * (B - 1) ^ 3 = (2 * m0 * (B - 1) ^ 3) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3) := by
      dsimp only [n, m2, m1]; ring
    rw [hrew] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hab_p2 : ∀ B, 2 ≤ B → B ≤ p2 → 2 * m1 * (B - 1) ^ 2 < s1 * B ^ 2 := by
    intro B hB hBp
    have h2 := sigmaPE_mul_sub_lt_of_le hB (by omega : B ≤ p2) e2
    have h3 := sigmaPE_mul_sub_lt_of_le hB (by omega : B ≤ p3) e3
    have hmul : (sigmaPE p2 e2 * (B - 1)) * (sigmaPE p3 e3 * (B - 1)) < (B * p2 ^ e2) * (B * p3 ^ e3) :=
      Nat.mul_lt_mul'' h2 h3
    have hs1_pos : 0 < s1 := by
      have := sigmaPE_pos 5 a; have := sigmaPE_pos 41 2; have := sigmaPE_pos 43 c
      have := sigmaPE_pos 47 d; have := sigmaPE_pos p1 e1; positivity
    have hlt : 2 * n * (B - 1) ^ 2 < (s1 * B ^ 2) * (p2 ^ e2 * p3 ^ e3) := by
      calc 2 * n * (B - 1) ^ 2
          < sn * (B - 1) ^ 2 := Nat.mul_lt_mul_of_pos_right habund (pow_pos (by omega) 2)
        _ = s1 * ((sigmaPE p2 e2 * (B - 1)) * (sigmaPE p3 e3 * (B - 1))) := by ring
        _ < s1 * ((B * p2 ^ e2) * (B * p3 ^ e3)) := Nat.mul_lt_mul_of_pos_left hmul hs1_pos
        _ = (s1 * B ^ 2) * (p2 ^ e2 * p3 ^ e3) := by ring
    have hrew : 2 * n * (B - 1) ^ 2 = (2 * m1 * (B - 1) ^ 2) * (p2 ^ e2 * p3 ^ e3) := by
      dsimp only [n, m2]; ring
    rw [hrew] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hab_p3 : ∀ B, 2 ≤ B → B ≤ p3 → 2 * m2 * (B - 1) < s2 * B := by
    intro B hB hBp
    have h3 := sigmaPE_mul_sub_lt_of_le hB hBp e3
    have hs2_pos : 0 < s2 := by
      have := sigmaPE_pos 5 a; have := sigmaPE_pos 41 2; have := sigmaPE_pos 43 c
      have := sigmaPE_pos 47 d; have := sigmaPE_pos p1 e1; have := sigmaPE_pos p2 e2; positivity
    have hlt : 2 * n * (B - 1) < (s2 * B) * p3 ^ e3 := by
      calc 2 * n * (B - 1)
          < sn * (B - 1) := Nat.mul_lt_mul_of_pos_right habund (by omega)
        _ = s2 * (sigmaPE p3 e3 * (B - 1)) := by ring
        _ < s2 * (B * p3 ^ e3) := Nat.mul_lt_mul_of_pos_left h3 hs2_pos
        _ = (s2 * B) * p3 ^ e3 := by ring
    have hrew : 2 * n * (B - 1) = (2 * m2 * (B - 1)) * p3 ^ e3 := by dsimp only [n]; ring
    rw [hrew] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  -- Unroll checkM0
  have hchk0 := checkM0_all_valid ha_mem hc_mem hd_mem hm0_lt
  unfold checkM0 at hchk0
  rw [sigmaPEFast_eq, sigmaPEFast_eq, sigmaPEFast_eq, sigmaPEFast_eq] at hchk0
  change (if m0 * 53 * 59 * 61 ≥ LIMIT then true else _) = true at hchk0
  rw [if_neg (not_le.mpr hm0_lt), Bool.and_eq_true, decide_eq_true_eq] at hchk0
  rcases hchk0 with ⟨hp1_guard, hall1⟩
  have hp1_lt : p1 < 93 := by
    by_contra h
    have := hab_p1 93 (by decide) (Nat.le_of_not_lt h)
    omega
  have hp1_mem : p1 ∈ cands93 := mem_cands_of_prime hp1 hp1_53 hp1_lt
  have hstop1_mono : ∀ x y, 53 ≤ x → x ≤ y →
      (decide (m0 * x * (x + 2) * (x + 4) ≥ LIMIT) ||
        decide (s0 * x ^ 3 ≤ 2 * m0 * (x - 1) ^ 3)) = true →
      (decide (m0 * y * (y + 2) * (y + 4) ≥ LIMIT) ||
        decide (s0 * y ^ 3 ≤ 2 * m0 * (y - 1) ^ 3)) = true := by
    intro x y hx hxy h
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h ⊢
    rcases h with h1 | h2
    · left
      have t1 : m0 * x ≤ m0 * y := Nat.mul_le_mul_left m0 hxy
      have t2 : m0 * x * (x + 2) ≤ m0 * y * (y + 2) := Nat.mul_le_mul t1 (by omega)
      exact le_trans h1 (Nat.mul_le_mul t2 (by omega))
    · right; exact ratio_stop_mono (by omega) hxy h2
  have hm0_p1_lt : m0 * p1 ^ e1 * (p1 + 2) * (p1 + 4) < LIMIT := by
    have t1 : m1 * (p1 + 2) ≤ m2 := Nat.mul_le_mul_left m1 (by omega)
    have t2 : m1 * (p1 + 2) * (p1 + 4) ≤ n := Nat.mul_le_mul t1 (by omega)
    exact lt_of_le_of_lt t2 hn_lt
  have hstop1_false : (decide (m0 * p1 * (p1 + 2) * (p1 + 4) ≥ LIMIT) ||
      decide (s0 * p1 ^ 3 ≤ 2 * m0 * (p1 - 1) ^ 3)) = false := by
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    refine ⟨?_, ?_⟩
    · have t1 : m0 * p1 ≤ m1 := Nat.mul_le_mul_left m0 hp1e_ge
      have t2 : m0 * p1 * (p1 + 2) * (p1 + 4) ≤ m1 * (p1 + 2) * (p1 + 4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ t1)
      exact not_le.mpr (lt_of_le_of_lt t2 hm0_p1_lt)
    · have := hab_p1 p1 (by omega) le_rfl; omega
  have hchkE1 := allUntil_sound hstop1_mono (cands_pairwise 93) (fun _ hy => cands_ge_53 hy) hall1 p1 hp1_mem hstop1_false
  have hchkM1 : checkM1 m1 s1 p1 = true := checkE1Loop_applied (by omega) hchkE1 he1 he1_le5 hm0_p1_lt hnb1
  -- Unroll checkM1
  unfold checkM1 at hchkM1
  have hdef1_lt : s1 < 2 * m1 := hdef1
  rw [if_neg (by omega), Bool.and_eq_true, decide_eq_true_eq] at hchkM1
  rcases hchkM1 with ⟨hp2_guard, hall2⟩
  have hp2_lt : p2 < 149 := by
    by_contra h
    have := hab_p2 149 (by decide) (Nat.le_of_not_lt h)
    omega
  have hp2_mem : p2 ∈ cands149 := mem_cands_of_prime hp2 (by omega) hp2_lt
  have hstop2_mono : ∀ x y, 53 ≤ x → x ≤ y →
      (decide (m1 * x * (x + 2) ≥ LIMIT) || decide (s1 * x ^ 2 ≤ 2 * m1 * (x - 1) ^ 2)) = true →
      (decide (m1 * y * (y + 2) ≥ LIMIT) || decide (s1 * y ^ 2 ≤ 2 * m1 * (y - 1) ^ 2)) = true := by
    intro x y hx hxy h
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h ⊢
    rcases h with h1 | h2
    · left; exact le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left m1 hxy) (by omega))
    · right; exact ratio_stop_mono (by omega) hxy h2
  have hm1_p2_lt : m1 * p2 ^ e2 * (p2 + 2) < LIMIT := by
    have t1 : m2 * (p2 + 2) ≤ n := Nat.mul_le_mul_left m2 (by omega)
    exact lt_of_le_of_lt t1 hn_lt
  have hstop2_false : (decide (m1 * p2 * (p2 + 2) ≥ LIMIT) ||
      decide (s1 * p2 ^ 2 ≤ 2 * m1 * (p2 - 1) ^ 2)) = false := by
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    refine ⟨?_, ?_⟩
    · have t1 : m1 * p2 ≤ m2 := Nat.mul_le_mul_left m1 hp2e_ge
      have t2 : m1 * p2 * (p2 + 2) ≤ m2 * (p2 + 2) := Nat.mul_le_mul_right _ t1
      exact not_le.mpr (lt_of_le_of_lt t2 hm1_p2_lt)
    · have := hab_p2 p2 (by omega) le_rfl; omega
  have hchkE2 := allUntil_sound hstop2_mono (cands_pairwise 149) (fun _ hy => cands_ge_53 hy) hall2 p2 hp2_mem hstop2_false
  rw [if_neg (by omega)] at hchkE2
  have hchkM2 : checkM2 m2 s2 p2 = true := checkE2Loop_applied (by omega) hchkE2 he2 he2_le5 hm1_p2_lt hnb2
  -- Unroll checkM2
  unfold checkM2 at hchkM2
  have hdef2_lt : s2 < 2 * m2 := hdef2
  have hs2_ab : 2 * m2 * (p2 + 1) < s2 * (p2 + 2) := by
    have := hab_p3 (p2 + 2) (by omega) hp23
    simpa using this
  rw [if_neg (by simp [Bool.or_eq_true]; omega)] at hchkM2
  simp only [Bool.and_eq_true] at hchkM2
  rcases hchkM2 with ⟨⟨⟨hp3_guard, hchk2⟩, hchk22⟩, hchkGe2⟩
  by_cases he3_one : e3 = 1
  · subst he3_one
    have hΔ' : s2 * (p3 + 1) = 2 * (m2 * p3) + 2 ∨ s2 * (p3 + 1) = 2 * (m2 * p3) + 22 := by
      dsimp only [sn, n] at hΔ
      rw [pow_one, sigmaPE_one] at hΔ
      exact hΔ
    have hnb3' : badSig (p3 + 1) = false := by simpa [sigmaPE_one] using hnb3
    have hn_lt' : m2 * p3 < LIMIT := by
      dsimp only [n] at hn_lt
      rw [pow_one] at hn_lt
      exact hn_lt
    set D := 2 * m2 - s2
    have hD_pos : 0 < D := by omega
    have hnsd3 : noSmallDiv p3 = true := noSmallDiv_of_prime hp3 (by omega)
    have hkill : ∀ tgt, checkTgt m2 s2 p2 tgt = true →
        s2 * (p3 + 1) = 2 * (m2 * p3) + tgt → False := by
      intro tgt hct heq
      have hDp3 : D * p3 + tgt = s2 := by
        have h1 : s2 * p3 + s2 = 2 * m2 * p3 + tgt := by linarith
        have h2 : D * p3 = 2 * m2 * p3 - s2 * p3 := Nat.sub_mul (2 * m2) s2 p3
        have h3 : s2 * p3 ≤ 2 * m2 * p3 := Nat.mul_le_mul_right p3 (le_of_lt hdef2_lt)
        omega
      have hs2_gt : tgt < s2 := by
        have : 0 < D * p3 := Nat.mul_pos hD_pos (by omega)
        omega
      have hmod : (s2 - tgt) % D = 0 := by
        have : s2 - tgt = D * p3 := by omega
        rw [this]; exact Nat.mul_mod_right D p3
      have hdiv : (s2 - tgt) / D = p3 := by
        have : s2 - tgt = D * p3 := by omega
        rw [this, Nat.mul_div_cancel_left p3 hD_pos]
      unfold checkTgt at hct
      dsimp only at hct
      rw [if_neg (by omega)] at hct
      have hmod_f : ((s2 - tgt) % D != 0) = false := by simp [hmod]
      rw [if_neg (by rw [hmod_f]; decide)] at hct
      rw [hdiv] at hct
      have hcond_f : (decide (p3 < p2 + 2) || decide (m2 * p3 ≥ LIMIT) || badSig (p3 + 1) || !(noSmallDiv p3)) = false := by
        rw [hnb3', hnsd3]
        simp only [Bool.not_true, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨by omega, by omega⟩
      rw [if_neg (by rw [hcond_f]; decide)] at hct
      cases hct
    rcases hΔ' with h2 | h22
    · exact hkill 2 hchk2 h2
    · exact hkill 22 hchk22 h22
  · have he3_2 : 2 ≤ e3 := by omega
    have hm2_p3sq : m2 * p3 * p3 < LIMIT := by
      have hp3_sq : p3 * p3 ≤ p3 ^ e3 := by
        calc p3 * p3 = p3 ^ 2 := by ring
          _ ≤ p3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_2
      have : m2 * p3 * p3 ≤ n := by
        calc m2 * p3 * p3 = m2 * (p3 * p3) := by ring
          _ ≤ m2 * p3 ^ e3 := Nat.mul_le_mul_left m2 hp3_sq
      exact lt_of_le_of_lt this hn_lt
    have hm2_p2sq : m2 * (p2 + 2) * (p2 + 2) < LIMIT := by
      have t1 : m2 * (p2 + 2) ≤ m2 * p3 := Nat.mul_le_mul_left m2 hp23
      have t2 : m2 * (p2 + 2) * (p2 + 2) ≤ m2 * p3 * p3 := Nat.mul_le_mul t1 hp23
      exact lt_of_le_of_lt t2 hm2_p3sq
    rw [Bool.or_eq_true, decide_eq_true_eq] at hchkGe2
    have hge2 : checkE3Ge2 m2 s2 p2 = true := by
      rcases hchkGe2 with h | h
      · exact absurd h (not_le.mpr hm2_p2sq)
      · exact h
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hp3_guard
    have hp3_lt : p3 < 500 := by
      by_contra h
      have hge : 500 ≤ p3 := Nat.le_of_not_lt h
      rcases hp3_guard with hsz | hab
      · have t1 : m2 * 500 ≤ m2 * p3 := Nat.mul_le_mul_left m2 hge
        have t2 : m2 * 500 * 500 ≤ m2 * p3 * p3 := Nat.mul_le_mul t1 hge
        exact not_le.mpr (lt_of_le_of_lt t2 hm2_p3sq) hsz
      · have := hab_p3 500 (by decide) hge; omega
    have hp3_mem : p3 ∈ cands500 := mem_cands_of_prime hp3 (by omega) hp3_lt
    have hstop3_mono : ∀ x y, 53 ≤ x → x ≤ y →
        (decide (m2 * x * x ≥ LIMIT) || decide (s2 * x ≤ 2 * m2 * (x - 1))) = true →
        (decide (m2 * y * y ≥ LIMIT) || decide (s2 * y ≤ 2 * m2 * (y - 1))) = true := by
      intro x y hx hxy h
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h ⊢
      rcases h with h1 | h2
      · left; exact le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left m2 hxy) hxy)
      · right
        have h2' : s2 * x ^ 1 ≤ 2 * m2 * (x - 1) ^ 1 := by simpa using h2
        simpa using ratio_stop_mono (by omega) hxy h2'
    have hstop3_false : (decide (m2 * p3 * p3 ≥ LIMIT) ||
        decide (s2 * p3 ≤ 2 * m2 * (p3 - 1))) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      exact ⟨not_le.mpr hm2_p3sq, by have := hab_p3 p3 (by omega) le_rfl; omega⟩
    unfold checkE3Ge2 at hge2
    have hchkE3 := allUntil_sound hstop3_mono (cands_pairwise 500) (fun _ hy => cands_ge_53 hy) hge2 p3 hp3_mem hstop3_false
    rw [if_neg (by omega)] at hchkE3
    have hne := checkE3Ge2Loop_applied (by omega) hchkE3 he3_2 he3_le5 hn_lt hnb3
    rcases hΔ with h2 | h22
    · exact hne.1 h2
    · exact hne.2 h22

/- Part 5: Main branch refutation -/

private lemma refute_main {a b c d p1 p2 p3 e1 e2 e3 : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3)
    (hp1_ge : 49 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hn_lt : 3 ^ 2 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 < LIMIT)
    (hweird : (3 ^ 2 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3).Weird)
    (hdef : ∀ q ∈ (3 ^ 2 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3).properDivisors,
      q.Deficient) :
    False := by
  have hp1_53 : 53 ≤ p1 := by
    by_contra h
    have hlt : p1 < 53 := Nat.lt_of_not_ge h
    interval_cases p1 <;> norm_num at hp1
  have hp2_59 : 59 ≤ p2 := by
    by_contra h
    have hlt : p2 < 59 := Nat.lt_of_not_ge h
    have hge : 55 ≤ p2 := by omega
    interval_cases p2 <;> norm_num at hp2
  have hp3_61 : 61 ≤ p3 := by omega
  set mb := 3 ^ 2 * 5 ^ a * 41 ^ b * 43 ^ c
  set m0 := mb * 47 ^ d
  set m1 := m0 * p1 ^ e1
  set m2 := m1 * p2 ^ e2
  set n := m2 * p3 ^ e3
  have hn_pos : 0 < n := by
    have h1 := hp1.pos; have h2 := hp2.pos; have h3 := hp3.pos; positivity
  have hm2_pos : 0 < m2 := by
    have h1 := hp1.pos; have h2 := hp2.pos; positivity
  have h3p : Nat.Prime 3 := by norm_num
  have h5p : Nat.Prime 5 := by norm_num
  have h41p : Nat.Prime 41 := by norm_num
  have h43p : Nat.Prime 43 := by norm_num
  have h47p : Nat.Prime 47 := by norm_num
  have cop_pow : ∀ {q r k : ℕ}, q.Prime → r.Prime → q ≠ r → Nat.Coprime (q ^ k) r :=
    fun hq hr hne => ((Nat.coprime_primes hq hr).mpr hne).pow_left _
  have hcop_mb_47 : Nat.Coprime mb 47 :=
    (((cop_pow h3p h47p (by decide)).mul_left (cop_pow h5p h47p (by decide))).mul_left
      (cop_pow h41p h47p (by decide))).mul_left (cop_pow h43p h47p (by decide))
  have hcop_m0_p1 : Nat.Coprime m0 p1 :=
    ((((cop_pow h3p hp1 (by omega)).mul_left (cop_pow h5p hp1 (by omega))).mul_left
      (cop_pow h41p hp1 (by omega))).mul_left (cop_pow h43p hp1 (by omega))).mul_left
      (cop_pow h47p hp1 (by omega))
  have hcop_m1_p2 : Nat.Coprime m1 p2 :=
    (((((cop_pow h3p hp2 (by omega)).mul_left (cop_pow h5p hp2 (by omega))).mul_left
      (cop_pow h41p hp2 (by omega))).mul_left (cop_pow h43p hp2 (by omega))).mul_left
      (cop_pow h47p hp2 (by omega))).mul_left (cop_pow hp1 hp2 (by omega))
  have hcop_m2_p3 : Nat.Coprime m2 p3 :=
    ((((((cop_pow h3p hp3 (by omega)).mul_left (cop_pow h5p hp3 (by omega))).mul_left
      (cop_pow h41p hp3 (by omega))).mul_left (cop_pow h43p hp3 (by omega))).mul_left
      (cop_pow h47p hp3 (by omega))).mul_left (cop_pow hp1 hp3 (by omega))).mul_left
      (cop_pow hp2 hp3 (by omega))
  -- Exact divisor sums
  have hsig_mb : ∑ x ∈ mb.divisors, x = 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c := by
    have c1 : Nat.Coprime (3 ^ 2) (5 ^ a) := (cop_pow h3p h5p (by decide)).pow_right _
    have c2 : Nat.Coprime (3 ^ 2 * 5 ^ a) (41 ^ b) :=
      ((cop_pow h3p h41p (by decide)).mul_left (cop_pow h5p h41p (by decide))).pow_right _
    have c3 : Nat.Coprime (3 ^ 2 * 5 ^ a * 41 ^ b) (43 ^ c) :=
      (((cop_pow h3p h43p (by decide)).mul_left (cop_pow h5p h43p (by decide))).mul_left
        (cop_pow h41p h43p (by decide))).pow_right _
    dsimp only [mb]
    rw [sum_divisors_mul_coprime c3, sum_divisors_mul_coprime c2, sum_divisors_mul_coprime c1,
      sum_divisors_prime_pow_eq 3 2 h3p, sum_divisors_prime_pow_eq 5 a h5p,
      sum_divisors_prime_pow_eq 41 b h41p, sum_divisors_prime_pow_eq 43 c h43p]
    have h13 : sigmaPE 3 2 = 13 := by decide
    rw [h13]
  have hsig_m0 : ∑ x ∈ m0.divisors, x = (∑ x ∈ mb.divisors, x) * sigmaPE 47 d := by
    dsimp only [m0]
    rw [sum_divisors_mul_coprime (hcop_mb_47.pow_right d), sum_divisors_prime_pow_eq 47 d h47p]
  have hsig_m1 : ∑ x ∈ m1.divisors, x = (∑ x ∈ m0.divisors, x) * sigmaPE p1 e1 := by
    dsimp only [m1]
    rw [sum_divisors_mul_coprime (hcop_m0_p1.pow_right e1), sum_divisors_prime_pow_eq p1 e1 hp1]
  have hsig_m2 : ∑ x ∈ m2.divisors, x = (∑ x ∈ m1.divisors, x) * sigmaPE p2 e2 := by
    dsimp only [m2]
    rw [sum_divisors_mul_coprime (hcop_m1_p2.pow_right e2), sum_divisors_prime_pow_eq p2 e2 hp2]
  have hsig_n : ∑ x ∈ n.divisors, x = (∑ x ∈ m2.divisors, x) * sigmaPE p3 e3 := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime (hcop_m2_p3.pow_right e3), sum_divisors_prime_pow_eq p3 e3 hp3]
  -- Deficiency of m1, m2
  have hm1_prop : m1 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p2 ^ e2 * p3 ^ e3, by dsimp only [n, m2]; ring⟩, ?_⟩
    have hq_ge : 2 ≤ p2 ^ e2 * p3 ^ e3 := by
      have h2 : 59 ≤ p2 ^ e2 := le_trans hp2_59 (le_self_pow₀ (by omega) (by omega))
      have h3 : 1 ≤ p3 ^ e3 := pow_pos hp3.pos _
      have := Nat.mul_le_mul h2 h3
      omega
    have hm1_pos : 0 < m1 := by have := hp1.pos; positivity
    have hneq : n = m1 * (p2 ^ e2 * p3 ^ e3) := by dsimp only [n, m2]; ring
    rw [hneq]
    exact lt_mul_of_one_lt_right hm1_pos (by omega)
  have hm2_prop : m2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ e3, rfl⟩, ?_⟩
    have hq_ge : 2 ≤ p3 ^ e3 := le_trans (by omega : 2 ≤ p3) (le_self_pow₀ (by omega) (by omega))
    exact lt_mul_of_one_lt_right hm2_pos (by omega)
  have hdef_m1 : ∑ x ∈ m1.divisors, x < 2 * m1 := by
    have h : ∑ i ∈ m1.properDivisors, i < m1 := hdef m1 hm1_prop
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m1)
    omega
  have hdef_m2 : ∑ x ∈ m2.divisors, x < 2 * m2 := by
    have h : ∑ i ∈ m2.properDivisors, i < m2 := hdef m2 hm2_prop
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m2)
    omega
  -- Abundance of n and excess Delta
  have hAb_div : 2 * n < ∑ x ∈ n.divisors, x := by
    have h : n < ∑ i ∈ n.properDivisors, i := hweird.1
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  set Δ := (∑ x ∈ n.divisors, x) - 2 * n
  have hΔ_pos : 0 < Δ := by omega
  have hΔ_eq : Δ + 2 * n = ∑ x ∈ n.divisors, x := by omega
  -- Step 1: Abundancy upper bound 100 * Δ < 5 * n
  have hΔ_lt : 100 * Δ < 5 * n := by
    have h5 := sigmaPE_mul_sub_lt 5 a (by decide)
    have h41 := sigmaPE_mul_sub_lt 41 b (by decide)
    have h43 := sigmaPE_mul_sub_lt 43 c (by decide)
    have h47 := sigmaPE_mul_sub_lt 47 d (by decide)
    have h1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 53) hp1_53 e1
    have h2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 59) hp2_59 e2
    have h3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 61) hp3_61 e3
    have hmul :
        (sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE 43 c * 42) * (sigmaPE 47 d * 46) *
        (sigmaPE p1 e1 * 52) * (sigmaPE p2 e2 * 58) * (sigmaPE p3 e3 * 60) <
        (5 * 5 ^ a) * (41 * 41 ^ b) * (43 * 43 ^ c) * (47 * 47 ^ d) *
        (53 * p1 ^ e1) * (59 * p2 ^ e2) * (61 * p3 ^ e3) :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
        (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5 h41) h43) h47) h1) h2) h3
    have hconst : 100 * (13 * 5 * 41 * 43 * 47 * 53 * 59 * 61) ≤
        205 * (9 * 4 * 40 * 42 * 46 * 52 * 58 * 60) := by norm_num
    have hfin : (100 * ∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 46 * 52 * 58 * 60) <
        (205 * n) * (9 * 4 * 40 * 42 * 46 * 52 * 58 * 60) := by
      calc (100 * ∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 46 * 52 * 58 * 60)
          = 100 * 13 * 9 * ((sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE 43 c * 42) * (sigmaPE 47 d * 46) *
              (sigmaPE p1 e1 * 52) * (sigmaPE p2 e2 * 58) * (sigmaPE p3 e3 * 60)) := by
            rw [hsig_n, hsig_m2, hsig_m1, hsig_m0, hsig_mb]; ring
        _ < 100 * 13 * 9 * ((5 * 5 ^ a) * (41 * 41 ^ b) * (43 * 43 ^ c) * (47 * 47 ^ d) *
              (53 * p1 ^ e1) * (59 * p2 ^ e2) * (61 * p3 ^ e3)) :=
            Nat.mul_lt_mul_of_pos_left hmul (by decide)
        _ = (100 * (13 * 5 * 41 * 43 * 47 * 53 * 59 * 61)) * n := by
            dsimp only [n, m2, m1, m0, mb]; ring
        _ ≤ (205 * (9 * 4 * 40 * 42 * 46 * 52 * 58 * 60)) * n := Nat.mul_le_mul_right n hconst
        _ = (205 * n) * (9 * 4 * 40 * 42 * 46 * 52 * 58 * 60) := by ring
    have hlt := Nat.lt_of_mul_lt_mul_right hfin
    omega
  -- Step 2: Upper bounds p1 <= 92 and p2 <= 148
  have hp1_ub : p1 ≤ 92 := by
    by_contra h
    have hge : 93 ≤ p1 := Nat.lt_of_not_ge h
    have h5 := sigmaPE_mul_sub_lt 5 a (by decide)
    have h41 := sigmaPE_mul_sub_lt 41 b (by decide)
    have h43 := sigmaPE_mul_sub_lt 43 c (by decide)
    have h47 := sigmaPE_mul_sub_lt 47 d (by decide)
    have h1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 93) (by omega : 93 ≤ p1) e1
    have h2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 93) (by omega : 93 ≤ p2) e2
    have h3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 93) (by omega : 93 ≤ p3) e3
    have hmul :
        (sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE 43 c * 42) * (sigmaPE 47 d * 46) *
        (sigmaPE p1 e1 * 92) * (sigmaPE p2 e2 * 92) * (sigmaPE p3 e3 * 92) <
        (5 * 5 ^ a) * (41 * 41 ^ b) * (43 * 43 ^ c) * (47 * 47 ^ d) *
        (93 * p1 ^ e1) * (93 * p2 ^ e2) * (93 * p3 ^ e3) :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
        (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5 h41) h43) h47) h1) h2) h3
    have hconst : 13 * 5 * 41 * 43 * 47 * 93 ^ 3 ≤ 2 * (9 * 4 * 40 * 42 * 46 * 92 ^ 3) := by norm_num
    have hfin : (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 46 * 92 ^ 3) <
        (2 * n) * (9 * 4 * 40 * 42 * 46 * 92 ^ 3) := by
      calc (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 46 * 92 ^ 3)
          = 13 * 9 * ((sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE 43 c * 42) * (sigmaPE 47 d * 46) *
              (sigmaPE p1 e1 * 92) * (sigmaPE p2 e2 * 92) * (sigmaPE p3 e3 * 92)) := by
            rw [hsig_n, hsig_m2, hsig_m1, hsig_m0, hsig_mb]; ring
        _ < 13 * 9 * ((5 * 5 ^ a) * (41 * 41 ^ b) * (43 * 43 ^ c) * (47 * 47 ^ d) *
              (93 * p1 ^ e1) * (93 * p2 ^ e2) * (93 * p3 ^ e3)) :=
            Nat.mul_lt_mul_of_pos_left hmul (by decide)
        _ = (13 * 5 * 41 * 43 * 47 * 93 ^ 3) * n := by dsimp only [n, m2, m1, m0, mb]; ring
        _ ≤ (2 * (9 * 4 * 40 * 42 * 46 * 92 ^ 3)) * n := Nat.mul_le_mul_right n hconst
        _ = (2 * n) * (9 * 4 * 40 * 42 * 46 * 92 ^ 3) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hp2_ub : p2 ≤ 148 := by
    by_contra h
    have hge : 149 ≤ p2 := Nat.lt_of_not_ge h
    have h5 := sigmaPE_mul_sub_lt 5 a (by decide)
    have h41 := sigmaPE_mul_sub_lt 41 b (by decide)
    have h43 := sigmaPE_mul_sub_lt 43 c (by decide)
    have h47 := sigmaPE_mul_sub_lt 47 d (by decide)
    have h1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 53) hp1_53 e1
    have h2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 149) (by omega : 149 ≤ p2) e2
    have h3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 149) (by omega : 149 ≤ p3) e3
    have hmul :
        (sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE 43 c * 42) * (sigmaPE 47 d * 46) *
        (sigmaPE p1 e1 * 52) * (sigmaPE p2 e2 * 148) * (sigmaPE p3 e3 * 148) <
        (5 * 5 ^ a) * (41 * 41 ^ b) * (43 * 43 ^ c) * (47 * 47 ^ d) *
        (53 * p1 ^ e1) * (149 * p2 ^ e2) * (149 * p3 ^ e3) :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
        (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5 h41) h43) h47) h1) h2) h3
    have hconst : 13 * 5 * 41 * 43 * 47 * 53 * 149 ^ 2 ≤ 2 * (9 * 4 * 40 * 42 * 46 * 52 * 148 ^ 2) := by norm_num
    have hfin : (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 46 * 52 * 148 ^ 2) <
        (2 * n) * (9 * 4 * 40 * 42 * 46 * 52 * 148 ^ 2) := by
      calc (∑ x ∈ n.divisors, x) * (9 * 4 * 40 * 42 * 46 * 52 * 148 ^ 2)
          = 13 * 9 * ((sigmaPE 5 a * 4) * (sigmaPE 41 b * 40) * (sigmaPE 43 c * 42) * (sigmaPE 47 d * 46) *
              (sigmaPE p1 e1 * 52) * (sigmaPE p2 e2 * 148) * (sigmaPE p3 e3 * 148)) := by
            rw [hsig_n, hsig_m2, hsig_m1, hsig_m0, hsig_mb]; ring
        _ < 13 * 9 * ((5 * 5 ^ a) * (41 * 41 ^ b) * (43 * 43 ^ c) * (47 * 47 ^ d) *
              (53 * p1 ^ e1) * (149 * p2 ^ e2) * (149 * p3 ^ e3)) :=
            Nat.mul_lt_mul_of_pos_left hmul (by decide)
        _ = (13 * 5 * 41 * 43 * 47 * 53 * 149 ^ 2) * n := by dsimp only [n, m2, m1, m0, mb]; ring
        _ ≤ (2 * (9 * 4 * 40 * 42 * 46 * 52 * 148 ^ 2)) * n := Nat.mul_le_mul_right n hconst
        _ = (2 * n) * (9 * 4 * 40 * 42 * 46 * 52 * 148 ^ 2) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hmb_ge : M0 ≤ mb := by
    have h5 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h41 : 41 ^ 1 ≤ 41 ^ b := Nat.pow_le_pow_right (by decide) hb
    have h43 : 43 ^ 1 ≤ 43 ^ c := Nat.pow_le_pow_right (by decide) hc
    have h1 : 3 ^ 2 * 5 ^ 2 * 41 ^ 1 * 43 ^ 1 ≤ mb :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 2) h5) h41) h43
    exact le_trans (by norm_num [M0]) h1
  have h47e_ge : 47 ≤ 47 ^ d := le_self_pow₀ (by decide) (by omega)
  have hp1e_ge : 53 ≤ p1 ^ e1 := le_trans hp1_53 (le_self_pow₀ (by omega) (by omega))
  have hp2e_ge : 59 ≤ p2 ^ e2 := le_trans hp2_59 (le_self_pow₀ (by omega) (by omega))
  -- Step 3: Lift subset-sum coverage up to m2
  have hcov_b := covers_base_abc ha hb hc
  set U_b := U0 * 5 ^ (a - 2) * 41 ^ (b - 1) * 43 ^ (c - 1)
  have hU_b_ge : 348032 ≤ U_b :=
    ((Nat.le_mul_of_pos_right 348032 (pow_pos (by decide) _)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  have hcov_0 := covers_mul_coprime_prime_pow (by positivity) h47p hcop_mb_47 hcov_b (by omega) d
  set U_0 := U_b * 47 ^ d
  have hU_0_ge : 348032 * 47 ≤ U_0 := Nat.mul_le_mul hU_b_ge h47e_ge
  have hcov_1 := covers_mul_coprime_prime_pow (by positivity) hp1 hcop_m0_p1 hcov_0 (by omega) e1
  set U_1 := U_0 * p1 ^ e1
  have hU_1_ge : 348032 * 47 * 53 ≤ U_1 := Nat.mul_le_mul hU_0_ge hp1e_ge
  have hcov_2 := covers_mul_coprime_prime_pow (by have := hp1.pos; positivity) hp2 hcop_m1_p2 hcov_1 (by omega) e2
  set U_2 := U_1 * p2 ^ e2
  have hU_2_ge : 348032 * 47 * 53 * 59 ≤ U_2 := Nat.mul_le_mul hU_1_ge hp2e_ge
  have hU2_rel : M0 * U_2 = U0 * m2 := by
    have ha' : 2 + (a - 2) = a := by omega
    have hb' : 1 + (b - 1) = b := by omega
    have hc' : 1 + (c - 1) = c := by omega
    calc M0 * U_2
        = (3 ^ 2 * 5 ^ 2 * 41 ^ 1 * 43 ^ 1) *
            (U0 * 5 ^ (a - 2) * 41 ^ (b - 1) * 43 ^ (c - 1) * 47 ^ d * p1 ^ e1 * p2 ^ e2) := by
          norm_num [M0, U_2, U_1, U_0, U_b]
      _ = U0 * (3 ^ 2 * (5 ^ 2 * 5 ^ (a - 2)) * (41 ^ 1 * 41 ^ (b - 1)) * (43 ^ 1 * 43 ^ (c - 1)) *
            47 ^ d * p1 ^ e1 * p2 ^ e2) := by ring
      _ = U0 * (3 ^ 2 * 5 ^ (2 + (a - 2)) * 41 ^ (1 + (b - 1)) * 43 ^ (1 + (c - 1)) *
            47 ^ d * p1 ^ e1 * p2 ^ e2) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ = U0 * m2 := by rw [ha', hb', hc']
  have hM0_dvd_m2 : M0 ∣ m2 := by
    have ha' : 2 + (a - 2) = a := by omega
    have hb' : 1 + (b - 1) = b := by omega
    have hc' : 1 + (c - 1) = c := by omega
    refine ⟨5 ^ (a - 2) * 41 ^ (b - 1) * 43 ^ (c - 1) * 47 ^ d * p1 ^ e1 * p2 ^ e2, ?_⟩
    calc m2 = 3 ^ 2 * 5 ^ (2 + (a - 2)) * 41 ^ (1 + (b - 1)) * 43 ^ (1 + (c - 1)) *
            47 ^ d * p1 ^ e1 * p2 ^ e2 := by rw [ha', hb', hc']
      _ = (3 ^ 2 * 5 ^ 2 * 41 ^ 1 * 43 ^ 1) *
            (5 ^ (a - 2) * 41 ^ (b - 1) * 43 ^ (c - 1) * 47 ^ d * p1 ^ e1 * p2 ^ e2) := by
          rw [pow_add, pow_add, pow_add]; ring
      _ = M0 * (5 ^ (a - 2) * 41 ^ (b - 1) * 43 ^ (c - 1) * 47 ^ d * p1 ^ e1 * p2 ^ e2) := by
          norm_num [M0]
  have hM0_dvd_n : M0 ∣ n := dvd_trans hM0_dvd_m2 (dvd_mul_right m2 _)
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
  -- Step 4: Show Δ ≤ 36 (handling both small and large p3)
  have hΔ_le_36 : Δ ≤ 36 := by
    by_contra h
    have h37 : 37 ≤ Δ := Nat.lt_of_not_ge h
    by_cases hgap3 : 38 * p3 + 36 ≤ U_2 + 1
    · have hcov_n : Covers n.divisors 37 (U_2 * p3 ^ e3) :=
        covers_mul_coprime_prime_pow (by omega) hp3 hcop_m2_p3 hcov_2 hgap3 e3
      have hΔ_le_Un : Δ ≤ U_2 * p3 ^ e3 := by
        have h1 : 100 * M0 * Δ < 100 * M0 * (U_2 * p3 ^ e3) := by
          calc 100 * M0 * Δ = M0 * (100 * Δ) := by ring
            _ < M0 * (5 * n) := Nat.mul_lt_mul_of_pos_left hΔ_lt (by decide)
            _ = (M0 * 5) * n := by ring
            _ ≤ (100 * U0) * n := Nat.mul_le_mul_right n (by decide)
            _ = 100 * (U0 * m2) * p3 ^ e3 := by dsimp only [n]; ring
            _ = 100 * (M0 * U_2) * p3 ^ e3 := by rw [← hU2_rel]
            _ = 100 * M0 * (U_2 * p3 ^ e3) := by ring
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
      rcases hcov_n Δ h37 hΔ_le_Un with ⟨s, hs, hsum⟩
      exact hnot_sub s hs hsum
    · -- Large p3 case: p3 >= 1346050394, hence e3 = 1 and sigma(m2) is even
      have hp3_big : 1346050394 ≤ p3 := by
        have hU2_num : 51149915008 ≤ U_2 := le_trans (by norm_num) hU_2_ge
        omega
      have hm2_ge : 58298928075 ≤ m2 := by
        have t1 : M0 * 47 * 53 * 59 ≤ m2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hmb_ge h47e_ge) hp1e_ge) hp2e_ge
        exact le_trans (by norm_num [M0]) t1
      have he3_one : e3 = 1 := by
        by_contra hne
        have he3_2 : 2 ≤ e3 := by omega
        have hp3sq : 1346050394 ^ 2 ≤ p3 ^ e3 :=
          (Nat.pow_le_pow_left hp3_big 2).trans (Nat.pow_le_pow_right (by omega) he3_2)
        have h1 : 58298928075 * 1346050394 ^ 2 ≤ n := Nat.mul_le_mul hm2_ge hp3sq
        have hbig : LIMIT ≤ 58298928075 * 1346050394 ^ 2 := by norm_num [LIMIT]
        omega
      have hsig_m2_even : (∑ x ∈ m2.divisors, x) % 2 = 0 := by
        by_contra hodd
        have hodd' : (∑ x ∈ m2.divisors, x) % 2 = 1 := by omega
        rw [hsig_m2, hsig_m1, hsig_m0, hsig_mb] at hodd'
        have ⟨h6, hs2⟩ := mod_two_eq_one_of_mul hodd'
        have ⟨h5, hs1⟩ := mod_two_eq_one_of_mul h6
        have ⟨h4, hs47⟩ := mod_two_eq_one_of_mul h5
        have ⟨h3, hs43⟩ := mod_two_eq_one_of_mul h4
        have ⟨h2, hs41⟩ := mod_two_eq_one_of_mul h3
        have ⟨_, hs5⟩ := mod_two_eq_one_of_mul h2
        rw [sigmaPE_mod_two (by decide)] at hs5 hs41 hs43 hs47
        rw [sigmaPE_mod_two (Nat.odd_iff.mp hp1_odd)] at hs1
        rw [sigmaPE_mod_two (Nat.odd_iff.mp hp2_odd)] at hs2
        have hb2 : 2 ≤ b := by omega
        have hc2 : 2 ≤ c := by omega
        have hd2 : 2 ≤ d := by omega
        have he1_2 : 2 ≤ e1 := by omega
        have he2_2 : 2 ≤ e2 := by omega
        have hm2_ev : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 ≤ m2 := by
          have t0 : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 ≤ mb :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) ha))
              (Nat.pow_le_pow_right (by decide) hb2)) (Nat.pow_le_pow_right (by decide) hc2)
          have t47 := Nat.mul_le_mul t0 (Nat.pow_le_pow_right (by decide : 0 < 47) hd2)
          have t1 : 53 ^ 2 ≤ p1 ^ e1 := (Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he1_2)
          have t2 : 59 ^ 2 ≤ p2 ^ e2 := (Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he2_2)
          exact Nat.mul_le_mul (Nat.mul_le_mul t47 t1) t2
        have hn_ev : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 1346050394 ≤ n := by
          have : 1346050394 ≤ p3 ^ e3 := le_trans hp3_big (le_self_pow₀ (by omega) (by omega))
          exact Nat.mul_le_mul hm2_ev this
        have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 1346050394 := by
          norm_num [LIMIT]
        omega
      have hD_ge2 : 2 ≤ 2 * m2 - ∑ x ∈ m2.divisors, x := by omega
      have hΔ_lin : Δ + (2 * m2 - ∑ x ∈ m2.divisors, x) * p3 = ∑ x ∈ m2.divisors, x := by
        have h1 : 2 * n = 2 * m2 * p3 := by dsimp only [n]; rw [he3_one, pow_one]; ring
        have h2 : ∑ x ∈ n.divisors, x = (∑ x ∈ m2.divisors, x) * (p3 + 1) := by
          rw [hsig_n, he3_one, sigmaPE_one]
        have h3 : (2 * m2 - ∑ x ∈ m2.divisors, x) * p3 = 2 * m2 * p3 - (∑ x ∈ m2.divisors, x) * p3 :=
          Nat.sub_mul _ _ _
        have h4 : (∑ x ∈ m2.divisors, x) * p3 ≤ 2 * m2 * p3 := Nat.mul_le_mul_right p3 (le_of_lt hdef_m2)
        have h5 : (∑ x ∈ m2.divisors, x) * (p3 + 1) = (∑ x ∈ m2.divisors, x) * p3 + ∑ x ∈ m2.divisors, x := by ring
        clear * - hΔ_eq h1 h2 h3 h4 h5
        omega
      have hΔ_ub : Δ + 2 * p3 < 2 * m2 := by
        have : 2 * p3 ≤ (2 * m2 - ∑ x ∈ m2.divisors, x) * p3 := Nat.mul_le_mul_right p3 hD_ge2
        omega
      have hm2_sub_n : m2.divisors ⊆ n.divisors :=
        divisors_subset_of_dvd (dvd_mul_right m2 _) (by omega)
      by_cases hΔ_U2 : Δ ≤ U_2
      · rcases hcov_2 Δ h37 hΔ_U2 with ⟨s, hs, hsum⟩
        exact hnot_sub s (Finset.Subset.trans hs hm2_sub_n) hsum
      · have hΔ_gt_U2 : U_2 < Δ := Nat.lt_of_not_ge hΔ_U2
        have hp3_ndvd_m2 : ∀ x ∈ m2.divisors, ¬ p3 ∣ x := by
          intro x hx hdiv
          have hx_dvd : x ∣ m2 := Nat.dvd_of_mem_divisors hx
          have h1 : p3 ∣ Nat.gcd m2 p3 := Nat.dvd_gcd (dvd_trans hdiv hx_dvd) dvd_rfl
          rw [hcop_m2_p3.gcd_eq_one] at h1
          exact hp3.not_dvd_one h1
        have hp3_mul_sub : ∀ t ⊆ M0.divisors, t.image (· * p3) ⊆ n.divisors := by
          intro t ht x hx
          rw [Finset.mem_image] at hx
          rcases hx with ⟨y, hy, rfl⟩
          rw [Nat.mem_divisors]
          have hy_m2 : y ∣ m2 := dvd_trans (Nat.dvd_of_mem_divisors (ht hy)) hM0_dvd_m2
          have hp3_n : p3 ∣ p3 ^ e3 := by rw [he3_one, pow_one]
          exact ⟨mul_dvd_mul hy_m2 hp3_n, by omega⟩
        by_cases h2p3 : 2 * p3 + 37 ≤ U_2
        · set q := (Δ - 37) / p3
          have hq_le : q ≤ 90 := by
            have h91 : Δ - 37 < 91 * p3 := by
              have h1 : U_2 < 38 * p3 + 35 := by omega
              have hU2_big : 10000 ≤ U_2 := le_trans (by norm_num) hU_2_ge
              have htight : 20 * M0 ≤ 23 * U0 := by decide
              have h4' : 20 * m2 * M0 ≤ 23 * (U0 * m2) := by
                calc 20 * m2 * M0 = (20 * M0) * m2 := by ring
                  _ ≤ (23 * U0) * m2 := Nat.mul_le_mul_right m2 htight
                  _ = 23 * (U0 * m2) := by ring
              rw [← hU2_rel] at h4'
              have h5' : 20 * m2 ≤ 23 * U_2 := by
                have hmul : (20 * m2) * M0 ≤ (23 * U_2) * M0 := by
                  calc (20 * m2) * M0 = 20 * m2 * M0 := by ring
                    _ ≤ 23 * (M0 * U_2) := h4'
                    _ = (23 * U_2) * M0 := by ring
                exact Nat.le_of_mul_le_mul_right hmul (by decide)
              omega
            exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < p3)).mpr h91)
          set k := if q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 22 ∨ q = 36 then q - 1 else q
          have hk_le90 : k ≤ 90 := by dsimp only [k]; split <;> omega
          have hk_ne2 : k ≠ 2 := by dsimp only [k]; split <;> omega
          have hk_ne7 : k ≠ 7 := by dsimp only [k]; split <;> omega
          have hk_ne11 : k ≠ 11 := by dsimp only [k]; split <;> omega
          have hk_ne22 : k ≠ 22 := by dsimp only [k]; split <;> omega
          have hk_ne36 : k ≠ 36 := by dsimp only [k]; split <;> omega
          have hk_lo : k ≤ q := by dsimp only [k]; split <;> omega
          have hk_hi : q ≤ k + 1 := by dsimp only [k]; split <;> omega
          have hq_mul_le : q * p3 ≤ Δ - 37 := Nat.div_mul_le_self (Δ - 37) p3
          have hq_mul_gt : Δ - 37 < (q + 1) * p3 := by
            have hlt := Nat.lt_div_mul_add (a := Δ - 37) (b := p3) (by omega)
            have hadd : (q + 1) * p3 = q * p3 + p3 := by ring
            rw [hadd]
            exact hlt
          have hk_mul_le : k * p3 ≤ Δ - 37 := le_trans (Nat.mul_le_mul_right p3 hk_lo) hq_mul_le
          have hrem_lo : 37 ≤ Δ - k * p3 := by omega
          have hrem_hi : Δ - k * p3 ≤ U_2 := by
            have : (q + 1) * p3 ≤ (k + 2) * p3 := Nat.mul_le_mul_right p3 (by omega)
            have : (k + 2) * p3 = k * p3 + 2 * p3 := by ring
            omega
          rcases m0_small_k_cover k hk_le90 hk_ne2 hk_ne7 hk_ne11 hk_ne22 hk_ne36 with ⟨t, htM0, htsum⟩
          rcases hcov_2 (Δ - k * p3) hrem_lo hrem_hi with ⟨s, hs2, hssum⟩
          set tp := t.image (· * p3)
          have hdisj : Disjoint s tp := by
            rw [Finset.disjoint_left]
            intro x hxs hxtp
            rw [Finset.mem_image] at hxtp
            rcases hxtp with ⟨y, _, rfl⟩
            exact hp3_ndvd_m2 (y * p3) (hs2 hxs) (dvd_mul_left p3 y)
          have hsum_tp : ∑ i ∈ tp, i = k * p3 := by
            rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (by omega) h),
              ← Finset.sum_mul, htsum]
          refine hnot_sub (s ∪ tp) (Finset.union_subset (Finset.Subset.trans hs2 hm2_sub_n) (hp3_mul_sub t htM0)) ?_
          rw [Finset.sum_union hdisj, hssum, hsum_tp]
          omega
        · -- Subcase 2 * p3 + 37 > U_2: single divisor p3 puts Δ - p3 into [37, U_2]
          have h2p3_gt : U_2 < 2 * p3 + 37 := Nat.lt_of_not_ge h2p3
          have hU2_lo : 87 * m2 ≤ 100 * U_2 := by
            have hc1 : 87 * M0 ≤ 100 * U0 := by decide
            have h1 : 87 * m2 * M0 ≤ 100 * (U0 * m2) := by
              calc 87 * m2 * M0 = (87 * M0) * m2 := by ring
                _ ≤ (100 * U0) * m2 := Nat.mul_le_mul_right m2 hc1
                _ = 100 * (U0 * m2) := by ring
            rw [← hU2_rel] at h1
            have hmul : (87 * m2) * M0 ≤ (100 * U_2) * M0 := by
              calc (87 * m2) * M0 = 87 * m2 * M0 := by ring
                _ ≤ 100 * (M0 * U_2) := h1
                _ = (100 * U_2) * M0 := by ring
            exact Nat.le_of_mul_le_mul_right hmul (by decide)
          have hrem_lo : 37 ≤ Δ - p3 := by omega
          have hrem_hi : Δ - p3 ≤ U_2 := by omega
          rcases hcov_2 (Δ - p3) hrem_lo hrem_hi with ⟨s, hs2, hssum⟩
          have hp3_notin : p3 ∉ s := fun hmem => hp3_ndvd_m2 p3 (hs2 hmem) dvd_rfl
          have hp3_mem_n : p3 ∈ n.divisors := by
            rw [Nat.mem_divisors]
            exact ⟨dvd_trans (by rw [he3_one, pow_one]) (dvd_mul_left (p3 ^ e3) m2), by omega⟩
          refine hnot_sub (insert p3 s) (Finset.insert_subset_iff.mpr ⟨hp3_mem_n, Finset.Subset.trans hs2 hm2_sub_n⟩) ?_
          rw [Finset.sum_insert hp3_notin, hssum]
          omega
  -- Step 5: Parity of sigma(n) forces Δ to be even
  have hsig_even : (∑ x ∈ n.divisors, x) % 2 = 0 := by
    by_contra hodd
    have hodd' : (∑ x ∈ n.divisors, x) % 2 = 1 := by omega
    rw [hsig_n, hsig_m2, hsig_m1, hsig_m0, hsig_mb] at hodd'
    have ⟨h7, hs3⟩ := mod_two_eq_one_of_mul hodd'
    have ⟨h6, hs2⟩ := mod_two_eq_one_of_mul h7
    have ⟨h5, hs1⟩ := mod_two_eq_one_of_mul h6
    have ⟨h4, hs47⟩ := mod_two_eq_one_of_mul h5
    have ⟨h3, hs43⟩ := mod_two_eq_one_of_mul h4
    have ⟨h2, hs41⟩ := mod_two_eq_one_of_mul h3
    have ⟨_, hs5⟩ := mod_two_eq_one_of_mul h2
    rw [sigmaPE_mod_two (by decide)] at hs5 hs41 hs43 hs47
    rw [sigmaPE_mod_two (Nat.odd_iff.mp hp1_odd)] at hs1
    rw [sigmaPE_mod_two (Nat.odd_iff.mp hp2_odd)] at hs2
    rw [sigmaPE_mod_two (Nat.odd_iff.mp hp3_odd)] at hs3
    have hb2 : 2 ≤ b := by omega
    have hc2 : 2 ≤ c := by omega
    have hd2 : 2 ≤ d := by omega
    have he1_2 : 2 ≤ e1 := by omega
    have he2_2 : 2 ≤ e2 := by omega
    have he3_2 : 2 ≤ e3 := by omega
    have hsq : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 ≤ n := by
      have t0 : 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 ≤ mb :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) ha))
          (Nat.pow_le_pow_right (by decide) hb2)) (Nat.pow_le_pow_right (by decide) hc2)
      have t47 := Nat.mul_le_mul t0 (Nat.pow_le_pow_right (by decide : 0 < 47) hd2)
      have t1 : 53 ^ 2 ≤ p1 ^ e1 := (Nat.pow_le_pow_left hp1_53 2).trans (Nat.pow_le_pow_right (by omega) he1_2)
      have t2 : 59 ^ 2 ≤ p2 ^ e2 := (Nat.pow_le_pow_left hp2_59 2).trans (Nat.pow_le_pow_right (by omega) he2_2)
      have t3 : 61 ^ 2 ≤ p3 ^ e3 := (Nat.pow_le_pow_left hp3_61 2).trans (Nat.pow_le_pow_right (by omega) he3_2)
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t47 t1) t2) t3
    have hbig : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 := by
      norm_num [LIMIT]
    omega
  have hΔ_even : Even Δ := by rw [Nat.even_iff]; omega
  -- Small even cover leaves only Δ ∈ {2, 22, 36}
  have hΔ_cases : Δ = 2 ∨ Δ = 22 ∨ Δ = 36 := by
    by_contra h
    have h4 : 4 ≤ Δ := by rcases hΔ_even with ⟨r, hr⟩; omega
    have h34 : Δ ≤ 34 := by rcases hΔ_even with ⟨r, hr⟩; omega
    have hne22 : Δ ≠ 22 := by omega
    rcases m0_small_evens_cover Δ hΔ_even h4 h34 hne22 with ⟨s, hs, hsum⟩
    exact hnot_sub s (Finset.Subset.trans hs (divisors_subset_of_dvd hM0_dvd_n (by omega))) hsum
  have hsig_prod : ∑ x ∈ n.divisors, x =
      13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 := by
    rw [hsig_n, hsig_m2, hsig_m1, hsig_m0, hsig_mb]
  rcases hΔ_cases with h2 | h22 | h36
  · -- Δ = 2 or 22 -> Step 6
    have hΔ_2_22 : Δ = 2 ∨ Δ = 22 := Or.inl h2
    have h47_dvd_n : 47 ∣ n := by
      have h47_m0 : 47 ∣ m0 := dvd_mul_of_dvd_right (dvd_pow_self 47 (by omega)) mb
      exact dvd_trans h47_m0 (dvd_trans (dvd_mul_right m0 _) (dvd_trans (dvd_mul_right m1 _) (dvd_mul_right m2 _)))
    have hndvd_sig : ∀ q, q ∣ n → ¬ q ∣ 2 → ¬ q ∣ 22 → ¬ q ∣ ∑ x ∈ n.divisors, x := by
      intro q hqn hq2 hq22 hqs
      have hqΔ : q ∣ Δ := (Nat.dvd_add_left (dvd_mul_of_dvd_right hqn 2)).mp (hΔ_eq.symm ▸ hqs)
      rcases hΔ_2_22 with h | h <;> rw [h] at hqΔ
      · exact hq2 hqΔ
      · exact hq22 hqΔ
    have h3_ndvd : ¬ 3 ∣ ∑ x ∈ n.divisors, x := hndvd_sig 3 (dvd_trans (by decide : 3 ∣ M0) hM0_dvd_n) (by decide) (by decide)
    have h5_ndvd : ¬ 5 ∣ ∑ x ∈ n.divisors, x := hndvd_sig 5 (dvd_trans (by decide : 5 ∣ M0) hM0_dvd_n) (by decide) (by decide)
    have h41_ndvd : ¬ 41 ∣ ∑ x ∈ n.divisors, x := hndvd_sig 41 (dvd_trans (by decide : 41 ∣ M0) hM0_dvd_n) (by decide) (by decide)
    have h43_ndvd : ¬ 43 ∣ ∑ x ∈ n.divisors, x := hndvd_sig 43 (dvd_trans (by decide : 43 ∣ M0) hM0_dvd_n) (by decide) (by decide)
    have h47_ndvd : ¬ 47 ∣ ∑ x ∈ n.divisors, x := hndvd_sig 47 h47_dvd_n (by decide) (by decide)
    have hnb_of_dvd : ∀ f, f ∣ ∑ x ∈ n.divisors, x → badSig f = false := by
      intro f hf
      unfold badSig
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      refine ⟨⟨⟨⟨fun h => h3_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf),
        fun h => h5_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩,
        fun h => h41_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩,
        fun h => h43_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩,
        fun h => h47_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩
    have hnb5 : badSig (sigmaPE 5 a) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩)
    have hnb41 : badSig (sigmaPE 41 b) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩)
    have hnb43 : badSig (sigmaPE 43 c) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩)
    have hnb47 : badSig (sigmaPE 47 d) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩)
    have hnb1 : badSig (sigmaPE p1 e1) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩)
    have hnb2 : badSig (sigmaPE p2 e2) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p3 e3, by ring⟩)
    have hnb3 : badSig (sigmaPE p3 e3) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2, by ring⟩)
    have hdef1' : 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 <
        2 * (9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1) := by
      rw [hsig_m1, hsig_m0, hsig_mb] at hdef_m1; exact hdef_m1
    have hdef2' : 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 <
        2 * (9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2) := by
      rw [hsig_m2, hsig_m1, hsig_m0, hsig_mb] at hdef_m2; exact hdef_m2
    exact refute_delta_2_22 ha hb hc hd hp1 hp2 hp3 hp1_53 hp12 hp23 he1 he2 he3
      hn_lt hdef1' hdef2' hnb5 hnb41 hnb43 hnb47 hnb1 hnb2 hnb3
      (Or.inl (by rw [← hsig_prod]; change ∑ x ∈ n.divisors, x = 2 * n + 2; omega))
  · have hΔ_2_22 : Δ = 2 ∨ Δ = 22 := Or.inr h22
    have h47_dvd_n : 47 ∣ n := by
      have h47_m0 : 47 ∣ m0 := dvd_mul_of_dvd_right (dvd_pow_self 47 (by omega)) mb
      exact dvd_trans h47_m0 (dvd_trans (dvd_mul_right m0 _) (dvd_trans (dvd_mul_right m1 _) (dvd_mul_right m2 _)))
    have hndvd_sig : ∀ q, q ∣ n → ¬ q ∣ 2 → ¬ q ∣ 22 → ¬ q ∣ ∑ x ∈ n.divisors, x := by
      intro q hqn hq2 hq22 hqs
      have hqΔ : q ∣ Δ := (Nat.dvd_add_left (dvd_mul_of_dvd_right hqn 2)).mp (hΔ_eq.symm ▸ hqs)
      rcases hΔ_2_22 with h | h <;> rw [h] at hqΔ
      · exact hq2 hqΔ
      · exact hq22 hqΔ
    have h3_ndvd : ¬ 3 ∣ ∑ x ∈ n.divisors, x := hndvd_sig 3 (dvd_trans (by decide : 3 ∣ M0) hM0_dvd_n) (by decide) (by decide)
    have h5_ndvd : ¬ 5 ∣ ∑ x ∈ n.divisors, x := hndvd_sig 5 (dvd_trans (by decide : 5 ∣ M0) hM0_dvd_n) (by decide) (by decide)
    have h41_ndvd : ¬ 41 ∣ ∑ x ∈ n.divisors, x := hndvd_sig 41 (dvd_trans (by decide : 41 ∣ M0) hM0_dvd_n) (by decide) (by decide)
    have h43_ndvd : ¬ 43 ∣ ∑ x ∈ n.divisors, x := hndvd_sig 43 (dvd_trans (by decide : 43 ∣ M0) hM0_dvd_n) (by decide) (by decide)
    have h47_ndvd : ¬ 47 ∣ ∑ x ∈ n.divisors, x := hndvd_sig 47 h47_dvd_n (by decide) (by decide)
    have hnb_of_dvd : ∀ f, f ∣ ∑ x ∈ n.divisors, x → badSig f = false := by
      intro f hf
      unfold badSig
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      refine ⟨⟨⟨⟨fun h => h3_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf),
        fun h => h5_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩,
        fun h => h41_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩,
        fun h => h43_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩,
        fun h => h47_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩
    have hnb5 : badSig (sigmaPE 5 a) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩)
    have hnb41 : badSig (sigmaPE 41 b) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩)
    have hnb43 : badSig (sigmaPE 43 c) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩)
    have hnb47 : badSig (sigmaPE 47 d) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩)
    have hnb1 : badSig (sigmaPE p1 e1) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩)
    have hnb2 : badSig (sigmaPE p2 e2) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p3 e3, by ring⟩)
    have hnb3 : badSig (sigmaPE p3 e3) = false := hnb_of_dvd _ (by rw [hsig_prod]; exact ⟨13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2, by ring⟩)
    have hdef1' : 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 <
        2 * (9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1) := by
      rw [hsig_m1, hsig_m0, hsig_mb] at hdef_m1; exact hdef_m1
    have hdef2' : 13 * sigmaPE 5 a * sigmaPE 41 b * sigmaPE 43 c * sigmaPE 47 d * sigmaPE p1 e1 * sigmaPE p2 e2 <
        2 * (9 * 5 ^ a * 41 ^ b * 43 ^ c * 47 ^ d * p1 ^ e1 * p2 ^ e2) := by
      rw [hsig_m2, hsig_m1, hsig_m0, hsig_mb] at hdef_m2; exact hdef_m2
    exact refute_delta_2_22 ha hb hc hd hp1 hp2 hp3 hp1_53 hp12 hp23 he1 he2 he3
      hn_lt hdef1' hdef2' hnb5 hnb41 hnb43 hnb47 hnb1 hnb2 hnb3
      (Or.inr (by rw [← hsig_prod]; change ∑ x ∈ n.divisors, x = 2 * n + 22; omega))
  · exact refute_delta_36 ha hb hc hd hp1 hp2 hp3 hp1_odd hp2_odd hp3_odd hp1_53 hp12 hp23
      he1 he2 he3 hn_lt (by rw [← hsig_prod]; change ∑ x ∈ n.divisors, x = 2 * n + 36; omega)

end Erdos470_41_43_47_H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hweird hdef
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
          | nil => cases hxs with | cons _ h => cases h with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons _ h4 => cases h4
          | cons x5 xs5 =>
            cases xs5 with
            | cons _ _ =>
              cases hxs with | cons _ h => cases h with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons _ h4 => cases h4 with | cons _ h5 => cases h5
            | nil =>
              rcases x1 with ⟨q1, k1⟩
              rcases x2 with ⟨q2, k2⟩
              rcases x3 with ⟨q3, k3⟩
              rcases x4 with ⟨q4, k4⟩
              rcases x5 with ⟨q5, k5⟩
              cases hxs with
              | cons hx1 hxs1 =>
                cases hxs1 with
                | cons hx2 hxs2 =>
                  cases hxs2 with
                  | cons hx3 hxs3 =>
                    cases hxs3 with
                    | cons hx4 hxs4 =>
                      cases hxs4 with
                      | cons hx5 _ =>
                        rcases hx1 with ⟨_, hq1, _, hk1⟩
                        rcases hx2 with ⟨_, hq2, ha, _⟩
                        rcases hx3 with ⟨_, hq3, hb, _⟩
                        rcases hx4 with ⟨_, hq4, hc, _⟩
                        rcases hx5 with ⟨_, hq5, hd, _⟩
                        have hk1_eq : 2 = k1 := hk1 rfl
                        subst hq1; subst hq2; subst hq3; subst hq4; subst hq5; subst hk1_eq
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
                              | cons _ _ => simp at hlen
                              | nil =>
                                rcases y1 with ⟨p1, e1⟩
                                rcases y2 with ⟨p2, e2⟩
                                rcases y3 with ⟨p3, e3⟩
                                rcases hys with ⟨hp1_ge, _, hp1_pr, hp1_odd, he1,
                                  hp2_ge, _, hp2_pr, hp2_odd, he2,
                                  hp3_ge, _, hp3_pr, hp3_odd, he3, _⟩
                                dsimp only [n] at hn_lt hweird hdef
                                have hprod :
                                    ((([(3, 2), (5, k2), (41, k3), (43, k4), (47, k5)] ++
                                      [(p1, e1), (p2, e2), (p3, e3)]).map
                                        fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) =
                                    3 ^ 2 * 5 ^ k2 * 41 ^ k3 * 43 ^ k4 * 47 ^ k5 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
                                  simp only [List.cons_append, List.nil_append, List.map_cons,
                                    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
                                  ring
                                rw [hprod] at hn_lt hweird hdef
                                exact Erdos470_41_43_47_H3.refute_main ha hb hc hd
                                  hp1_pr hp2_pr hp3_pr
                                  hp1_odd hp2_odd hp3_odd
                                  hp1_ge hp2_ge hp3_ge
                                  he1 he2 he3 hn_lt hweird hdef
