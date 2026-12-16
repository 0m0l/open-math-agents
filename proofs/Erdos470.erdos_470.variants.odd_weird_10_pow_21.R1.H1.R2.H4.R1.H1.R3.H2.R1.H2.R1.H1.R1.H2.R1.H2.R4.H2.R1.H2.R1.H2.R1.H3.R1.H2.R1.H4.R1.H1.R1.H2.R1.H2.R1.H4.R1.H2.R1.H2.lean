import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd Weird Numbers Below `10^21`: Cutoff-193 `H2` Closure

Proves `OMA.R_Erdos470_..._R1_H4_R1_H2_R1.H2`:
`closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (79, 1, false)] 193 3 (10 ^ 21)`.

## Attribution
- Problem: Erdős Problem #470 (`odd_weird_10_pow_21`).
- Prior mathematics: Wenjie Fang, *There is no odd weird number below `10^21`*
  (`arXiv:2207.12906`), Section 3 primitive-abundant / odd-weird branch-and-bound.
- Defining reduction: `reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean`
  (parent `7e69620c405eb16603346706191e652cf4c08e66`).
- Proof adaptation: adapted by `@bdolan02` from prior checked Erdős #470 interval-lifting
  and recursive small-excess DFS certificates (including cutoff 273 `H3`, cutoff 69 `H3`,
  cutoff 75 `H1`, cutoff 721 `H2`, and cutoff 741 `H4`).

## Proof Overview
1. Since `193` is prime and `195 = 3 * 65` is composite, any three odd primes
   `193 ≤ q1 < q2 < q3` satisfy `193 ≤ q1`, `197 ≤ q2`, and `199 ≤ q3`.
2. Every admissible `n < 10^21` satisfies the uniform geometric-series ceiling
   `10 * σ(n) < 21 * n`, i.e., `10 * Δ < n` where `Δ = σ(n) - 2n`.
3. **Large excess (`Δ ≥ 50`):** Base `3,705 = 3 * 5 * 13 * 19` certifies
   `CoversDiv 3705 50 2965` via `seed9 = [1, 3, 5, 13, 15, 19, 39, 57, 65]` (`[50, 167]`)
   and `rest6 = [95, 195, 247, 285, 741, 1235]` (`decide +kernel`). Residue-complete
   lifting (`coversDiv_mul_res` with `R19List = [1, 3, 5, 13, 15, 39]`) lifts across
   `19^(e19 - 1)`, and multiplicative lifting (`coversDiv_mul_pow` via `coversFinset_mul_add`)
   lifts across `23^e23, 31^e31, 79^e79, q1^e1, q2^e2, q3^e3` with uniform `< 10^21` bounds
   `q1 ≤ 16859`, `q2 ≤ 157569`, `q3 ≤ 126029331`, giving `2965 * n ≤ 3705 * U6`, hence
   `Δ < n / 10 ≤ U6`, contradicting `n.Weird`.
4. **Small excess (`Δ < 50`):** `336 = σ(195) ∣ σ(n)` gives `12 ∣ σ(n)`, while `3 ∣ n` and
   `Odd n`, forcing `Δ % 12 = 6`, so `Δ ∈ {6, 18, 30, 42}`. Proper two-divisor subsets
   `{1, 5}`, `{5, 13}`, and `{19, 23}` close `Δ = 6, 18, 42` (`pair_close_weird`), leaving
   uniquely `Δ = 30`.
5. **Exact `Δ = 30` recursive 3-tail DFS (`close_delta30`):** A verified recursive checker
   (`checkExpFor`, `checkLeaf`, `checkQ1Loop`, `checkE1Loop`, `checkQ2Loop`, `checkE2Loop`,
   `checkE3Loop`) pruned by `badMod` (`13, 19, 23, 31, 79 ∤ σ(n)`), 3-tail and 2-tail
   abundance upper bounds (`q1_3_lt_of_ab`, `q1_lt_of_ab`), proper-divisor deficiency,
   `D2 ∣ (S2 - 30)` at `e3 = 1`, and `unique_q3_of_delta30_ge2` at `e3 ≥ 2` exhausts all
   30 surviving `(e19, e23, e31, e79)` prefixes below `10^21` in seven pure `decide +kernel`
   shards.
-/

namespace Erdos470S193H2

private abbrev BOUND : ℕ := 10 ^ 21

/- ### Part 1: Arithmetic helpers for `sigmaPE`, divisors, and deficiency -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih => simp only [sigmaPE]; omega

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = p * sigmaPE p e + 1 := by
  induction e with
  | zero => simp [sigmaPE]; ring
  | succ k ih =>
    change sigmaPE p (k + 1) + p ^ (k + 2) = p * sigmaPE p (k + 1) + 1
    have hp : p ^ (k + 2) = p * p ^ (k + 1) := by ring
    calc sigmaPE p (k + 1) + p ^ (k + 2)
        = (p * sigmaPE p k + 1) + p * p ^ (k + 1) := by rw [ih, hp]
      _ = p * (sigmaPE p k + p ^ (k + 1)) + 1 := by ring
      _ = p * sigmaPE p (k + 1) + 1 := rfl

private lemma sigmaPE_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    have hstep : sigmaPE p (k + 1) * (p - 1) + 1 =
        (sigmaPE p k * (p - 1) + 1) + p ^ (k + 1) * (p - 1) := by
      simp only [sigmaPE]; ring
    rw [hstep, ih]
    have hmul : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * p := by
      calc p ^ (k + 1) * (p - 1) + p ^ (k + 1)
          = p ^ (k + 1) * ((p - 1) + 1) := by ring
        _ = p ^ (k + 1) * p := by rw [Nat.sub_add_cancel hp]
    have hp2 : p ^ (k + 1 + 1) = p ^ (k + 1) * p := by ring
    omega

private lemma sigmaPE_lt_mul (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  have h := sigmaPE_mul_pred p e (by omega)
  have hpow : p ^ (e + 1) = p * p ^ e := by ring
  rw [hpow] at h
  have : (p - 1) * sigmaPE p e = sigmaPE p e * (p - 1) := mul_comm _ _
  omega

private lemma sigmaPE_lt_mul_of_le {q r e : ℕ} (hq : 2 ≤ q) (hle : q ≤ r) :
    (q - 1) * sigmaPE r e < q * r ^ e := by
  have h1 : (r - 1) * sigmaPE r e < r * r ^ e := sigmaPE_lt_mul r e (by omega)
  have h2 : (q - 1) * r ≤ q * (r - 1) := by
    have hq1 : q = (q - 1) + 1 := by omega
    have hr1 : r = (r - 1) + 1 := by omega
    nlinarith
  have h3 : (q - 1) * r * sigmaPE r e ≤ q * ((r - 1) * sigmaPE r e) := by
    calc (q - 1) * r * sigmaPE r e = ((q - 1) * r) * sigmaPE r e := rfl
      _ ≤ (q * (r - 1)) * sigmaPE r e := Nat.mul_le_mul_right _ h2
      _ = q * ((r - 1) * sigmaPE r e) := by ring
  have h4 : q * ((r - 1) * sigmaPE r e) < q * (r * r ^ e) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h5 : r * ((q - 1) * sigmaPE r e) < r * (q * r ^ e) := by
    calc r * ((q - 1) * sigmaPE r e) = (q - 1) * r * sigmaPE r e := by ring
      _ < q * (r * r ^ e) := lt_of_le_of_lt h3 h4
      _ = r * (q * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left h5

private lemma sigmaPE_ge_add_one {p e : ℕ} (he : 1 ≤ e) : p + 1 ≤ sigmaPE p e := by
  rcases Nat.exists_eq_add_of_le he with ⟨k, rfl⟩
  induction k with
  | zero => simp [sigmaPE]
  | succ m ih =>
    have h : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [h]; simp only [sigmaPE]; omega

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ k => simp only [sigmaPE]; omega

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rfl

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hmul := h1.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using hmul

private lemma prime_coprime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)

private lemma prime_mod_ne_zero {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : p < q) :
    q % p ≠ 0 := by
  intro h0
  have hd : p ∣ q := Nat.dvd_of_mod_eq_zero h0
  rcases hq.eq_one_or_self_of_dvd p hd with h1 | h2
  · exact hp.ne_one h1
  · omega

private lemma pseudoperfect_of_excess_sum {n : ℕ} (hn_pos : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (T : Finset ℕ) (hT_sub : T ⊆ n.properDivisors)
    (hT_sum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsum_all : ∑ d ∈ n.divisors, d = n + ∑ d ∈ n.properDivisors, d := by
    rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
  refine ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT_sub
  omega

private lemma deficient_mul_lt {d n : ℕ} (hd_dvd : d ∣ n) (hd_lt : d < n)
    (hD : ∀ x ∈ n.properDivisors, x.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩
  have hdef : d.Deficient := hD d hmem
  have h1 : ∑ x ∈ d.properDivisors, x < d := by simpa [Nat.Deficient] using hdef
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    subst this; rw [zero_dvd_iff] at hd_dvd; omega
  have hdiv : ∑ x ∈ d.divisors, x = d + ∑ x ∈ d.properDivisors, x := by
    rw [← Nat.cons_self_properDivisors hd_pos.ne', Finset.sum_cons]
  have hprop : ∑ x ∈ d.properDivisors, x < d := h1
  omega

private lemma def_of_mul_factor {d n S : ℕ} (k : ℕ) (hd : 0 < d) (hk : 1 < k)
    (hn : n = d * k) (hsig : ∑ x ∈ d.divisors, x = S)
    (hD : ∀ x ∈ n.properDivisors, x.Deficient) : S < 2 * d := by
  rw [← hsig]
  exact deficient_mul_lt ⟨k, hn⟩ (hn ▸ lt_mul_of_one_lt_right hd hk) hD

/- ### Part 2: Certified base-`3705` divisor interval, residue lifting, and multiplicative lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | x :: xs =>
    if iv.2 + 1 < x.1 then iv :: x :: xs
    else if x.2 + 1 < iv.1 then x :: insertIv iv xs
    else insertIv (min iv.1 x.1, max iv.2 x.2) xs

private def unionIvs (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => acc
  | iv :: rest => unionIvs (insertIv iv acc) rest

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | d :: ds =>
    let ivs := subsetSumIvs ds
    unionIvs ivs (ivs.map fun (a, b) => (a + d, b + d))

private def inIvs (ivs : List (ℕ × ℕ)) (t : ℕ) : Prop :=
  ∃ iv ∈ ivs, iv.1 ≤ t ∧ t ≤ iv.2

private lemma inIvs_insertIv : ∀ {iv : ℕ × ℕ} {xs : List (ℕ × ℕ)} {t : ℕ},
    inIvs (insertIv iv xs) t → (iv.1 ≤ t ∧ t ≤ iv.2) ∨ inIvs xs t
  | iv, [], t, h => by
    rcases h with ⟨x, hx, h1, h2⟩
    simp only [insertIv, List.mem_singleton] at hx
    subst hx
    exact Or.inl ⟨h1, h2⟩
  | iv, x :: xs, t, h => by
    unfold insertIv at h
    split_ifs at h with h1 h2
    · rcases h with ⟨y, hy, hy1, hy2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl ⟨hy1, hy2⟩
      · exact Or.inr ⟨y, hy', hy1, hy2⟩
    · rcases h with ⟨y, hy, hy1, hy2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr ⟨y, List.mem_cons_self, hy1, hy2⟩
      · rcases inIvs_insertIv ⟨y, hy', hy1, hy2⟩ with hiv | hxs
        · exact Or.inl hiv
        · rcases hxs with ⟨z, hz, hz1, hz2⟩
          exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hz1, hz2⟩
    · rcases inIvs_insertIv h with ⟨hlo, hhi⟩ | hxs
      · by_cases ht : t ≤ iv.2
        · by_cases ht' : iv.1 ≤ t
          · exact Or.inl ⟨ht', ht⟩
          · exact Or.inr ⟨x, List.mem_cons_self, by omega, by omega⟩
        · exact Or.inr ⟨x, List.mem_cons_self, by omega, by omega⟩
      · rcases hxs with ⟨z, hz, hz1, hz2⟩
        exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hz1, hz2⟩

private lemma inIvs_unionIvs {acc rest : List (ℕ × ℕ)} {t : ℕ}
    (h : inIvs (unionIvs acc rest) t) : inIvs rest t ∨ inIvs acc t := by
  induction rest generalizing acc with
  | nil => exact Or.inr h
  | cons iv rest ih =>
    rcases ih h with hR | hA
    · rcases hR with ⟨x, hx, h1, h2⟩
      exact Or.inl ⟨x, List.mem_cons_of_mem iv hx, h1, h2⟩
    · rcases inIvs_insertIv hA with ⟨h1, h2⟩ | hAcc
      · exact Or.inl ⟨iv, List.mem_cons_self, h1, h2⟩
      · exact Or.inr hAcc

private lemma subsetSumIvs_sound :
    ∀ (l : List ℕ), l.Nodup → ∀ t, inIvs (subsetSumIvs l) t →
      ∃ T ⊆ l.toFinset, ∑ x ∈ T, x = t
  | [], _, t, h => by
    rcases h with ⟨iv, hiv, hlo, hhi⟩
    simp only [subsetSumIvs, List.mem_singleton] at hiv
    subst hiv
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp only [Finset.sum_empty]; omega
  | d :: ds, hnd, t, h => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_nmem, hds_nd⟩
    unfold subsetSumIvs at h
    rcases inIvs_unionIvs h with hshift | hkeep
    · rcases hshift with ⟨iv, hiv, hlo, hhi⟩
      rcases List.mem_map.mp hiv with ⟨⟨a, b⟩, hab, rfl⟩
      dsimp only at hlo hhi
      have hge : d ≤ t := by omega
      obtain ⟨T, hT_sub, hT_sum⟩ :=
        subsetSumIvs_sound ds hds_nd (t - d) ⟨(a, b), hab, by omega, by omega⟩
      have hd_nmemT : d ∉ T := fun hdT =>
        hd_nmem (List.mem_toFinset.mp (hT_sub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hxT)))
      · rw [Finset.sum_insert hd_nmemT, hT_sum]; omega
    · obtain ⟨T, hT_sub, hT_sum⟩ := subsetSumIvs_sound ds hds_nd t hkeep
      refine ⟨T, ?_, hT_sum⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hx)))

private def CoversFinset (S : Finset ℕ) (L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def CoversDiv (m L U : ℕ) : Prop :=
  CoversFinset m.divisors L U

private lemma coversFinset_insert {S : Finset ℕ} {x L U : ℕ}
    (hcov : CoversFinset S L U) (hx_nmem : x ∉ S) (hx_le : x + L ≤ U + 1) :
    CoversFinset (insert x S) L (U + x) := by
  intro t hlo hhi
  by_cases hle : t ≤ U
  · obtain ⟨T, hT_sub, hT_sum⟩ := hcov t hlo hle
    exact ⟨T, Finset.Subset.trans hT_sub (Finset.subset_insert x S), hT_sum⟩
  · have hlo' : L ≤ t - x := by omega
    have hhi' : t - x ≤ U := by omega
    obtain ⟨T, hT_sub, hT_sum⟩ := hcov (t - x) hlo' hhi'
    have hx_nmemT : x ∉ T := fun hxT => hx_nmem (hT_sub hxT)
    refine ⟨insert x T, Finset.insert_subset_insert x hT_sub, ?_⟩
    rw [Finset.sum_insert hx_nmemT, hT_sum]; omega

private def checkInsertChain (L : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | U, x :: xs => decide (x + L ≤ U + 1) && checkInsertChain L (U + x) xs

private lemma coversFinset_chain {L : ℕ} :
    ∀ (ds : List ℕ) (S : Finset ℕ) (U : ℕ),
      CoversFinset S L U →
      ds.Nodup →
      (∀ x ∈ ds, x ∉ S) →
      checkInsertChain L U ds = true →
      CoversFinset (ds.toFinset ∪ S) L (U + ds.sum)
  | [], S, U, hcov, _, _, _ => by simpa using hcov
  | x :: xs, S, U, hcov, hnd, hdisj, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [checkInsertChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have h1 := coversFinset_insert hcov (hdisj x List.mem_cons_self) hchk.1
    have hdisj' : ∀ y ∈ xs, y ∉ insert x S := by
      intro y hy hmem
      rcases Finset.mem_insert.mp hmem with rfl | hyS
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem x hy) hyS
    have h2 := coversFinset_chain xs (insert x S) (U + x) h1 hnd.2 hdisj' hchk.2
    have hset : xs.toFinset ∪ insert x S = (x :: xs).toFinset ∪ S := by
      ext z; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hsum : U + x + xs.sum = U + (x :: xs).sum := by simp [add_assoc]
    rwa [hset, hsum] at h2

private def seed9 : List ℕ := [1, 3, 5, 13, 15, 19, 39, 57, 65]
private def rest6 : List ℕ := [95, 195, 247, 285, 741, 1235]

private lemma seed_3705_ok :
    seed9.Nodup ∧ (50, 167) ∈ subsetSumIvs seed9 ∧
    rest6.Nodup ∧ (∀ x ∈ rest6, x ∉ seed9) ∧
    checkInsertChain 50 167 rest6 = true ∧ 167 + rest6.sum = 2965 ∧
    (∀ d ∈ rest6 ++ seed9, d ∣ 3705) := by
  decide +kernel

private lemma coversDiv_3705 : CoversDiv 3705 50 2965 := by
  have hseed : CoversFinset seed9.toFinset 50 167 := by
    intro t hlo hhi
    exact subsetSumIvs_sound seed9 seed_3705_ok.1 t ⟨(50, 167), seed_3705_ok.2.1, hlo, hhi⟩
  have hdisj : ∀ x ∈ rest6, x ∉ seed9.toFinset := fun x hx hmem =>
    seed_3705_ok.2.2.2.1 x hx (List.mem_toFinset.mp hmem)
  have hchain := coversFinset_chain rest6 seed9.toFinset 167 hseed
    seed_3705_ok.2.2.1 hdisj seed_3705_ok.2.2.2.2.1
  rw [seed_3705_ok.2.2.2.2.2.1] at hchain
  have hsub : rest6.toFinset ∪ seed9.toFinset ⊆ (3705 : ℕ).divisors := by
    intro d hd
    rw [Nat.mem_divisors]
    have hmem : d ∈ rest6 ++ seed9 := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    exact ⟨seed_3705_ok.2.2.2.2.2.2 d hmem, by decide⟩
  intro t hlo hhi
  obtain ⟨T, hT_sub, hT_sum⟩ := hchain t hlo hhi
  exact ⟨T, Finset.Subset.trans hT_sub hsub, hT_sum⟩

private def subsetSumsMod (q : ℕ) : List ℕ → List ℕ
  | [] => [0]
  | d :: ds =>
    let ss := subsetSumsMod q ds
    ss ++ ss.map (fun r => (r + d) % q)

private lemma subsetSumsMod_sound {q : ℕ} (hq : 0 < q) :
    ∀ (l : List ℕ), l.Nodup → ∀ rem ∈ subsetSumsMod q l,
      ∃ S ⊆ l.toFinset, (∑ d ∈ S, d) % q = rem
  | [], _, rem, hmem => by
    simp only [subsetSumsMod, List.mem_singleton] at hmem
    subst hmem
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, hnd, rem, hmem => by
    rw [List.nodup_cons] at hnd
    unfold subsetSumsMod at hmem
    rcases List.mem_append.mp hmem with hL | hR
    · obtain ⟨S, hS_sub, hS_mod⟩ := subsetSumsMod_sound hq ds hnd.2 rem hL
      refine ⟨S, ?_, hS_mod⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hS_sub hx)))
    · rcases List.mem_map.mp hR with ⟨r, hr, rfl⟩
      obtain ⟨S, hS_sub, hS_mod⟩ := subsetSumsMod_sound hq ds hnd.2 r hr
      have hd_nmem : d ∉ S := fun hdS => hnd.1 (List.mem_toFinset.mp (hS_sub hdS))
      refine ⟨insert d S, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hS_sub hxS)))
      · rw [Finset.sum_insert hd_nmem, add_comm d, Nat.add_mod, hS_mod]; simp [Nat.add_mod]

private def R19List : List ℕ := [1, 3, 5, 13, 15, 39]

private lemma R19_ok :
    R19List.Nodup ∧ (∀ d ∈ R19List, d ∣ 3705 ∧ ¬ 19 ∣ d) ∧
    (∀ rem ∈ List.range 19, rem ∈ subsetSumsMod 19 R19List) ∧ R19List.sum = 76 := by
  decide +kernel

private lemma coversDiv_mul_res {m q L U : ℕ} {R : Finset ℕ} (r : ℕ)
    (hm : 0 < m) (hq : 2 ≤ q) (hcov : CoversDiv m L U)
    (hR_sub : ∀ d ∈ R, d ∣ m ∧ ¬ q ∣ d)
    (hR_res : ∀ rem < q, ∃ S ⊆ R, (∑ d ∈ S, d) % q = rem)
    (hstep : q * L + ∑ d ∈ R, d ≤ U + 1) :
    CoversDiv (m * q ^ r) L (q ^ r * U) := by
  induction r with
  | zero => simpa using hcov
  | succ r ih =>
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by omega))
    have hU_le : U ≤ q ^ r * U := Nat.le_mul_of_pos_left U hqpow_pos
    have hmul_eq : m * q ^ (r + 1) = m * q ^ r * q := by ring
    have hU_eq : q ^ (r + 1) * U = q * (q ^ r * U) := by ring
    rw [hmul_eq, hU_eq]
    intro t hlo hhi
    by_cases hle : t ≤ q ^ r * U
    · obtain ⟨T, hT_sub, hT_sum⟩ := ih t hlo hle
      refine ⟨T, ?_, hT_sum⟩
      intro x hx
      have hx' := Nat.mem_divisors.mp (hT_sub hx)
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hx'.1 q, Nat.mul_ne_zero hx'.2 (by omega)⟩
    · obtain ⟨S, hS_sub, hS_mod⟩ := hR_res (t % q) (Nat.mod_lt t (by omega))
      have hS_le : ∑ d ∈ S, d ≤ ∑ d ∈ R, d := Finset.sum_le_sum_of_subset hS_sub
      have hdiff_ge : q * L ≤ t - ∑ d ∈ S, d := by omega
      have hdiff_le : t - ∑ d ∈ S, d ≤ q * (q ^ r * U) := by omega
      have hS_le_t : ∑ d ∈ S, d ≤ t := by omega
      have hdvd : q ∣ t - ∑ d ∈ S, d := by
        have ht_dm : q * (t / q) + t % q = t := Nat.div_add_mod t q
        have hS_dm : q * ((∑ d ∈ S, d) / q) + (∑ d ∈ S, d) % q = ∑ d ∈ S, d :=
          Nat.div_add_mod (∑ d ∈ S, d) q
        refine ⟨t / q - (∑ d ∈ S, d) / q, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      obtain ⟨k, hk⟩ := hdvd
      have hk_lo : L ≤ k := by
        by_contra hlt
        have : q * k < q * L := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      have hk_hi : k ≤ q ^ r * U := by
        by_contra hgt
        have : q * (q ^ r * U) < q * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      obtain ⟨T, hT_sub, hT_sum⟩ := ih k hk_lo hk_hi
      let Tq : Finset ℕ := T.image (fun x => q * x)
      have hdisj : Disjoint Tq S := by
        rw [Finset.disjoint_left]
        intro x hxTq hxS
        rcases Finset.mem_image.mp hxTq with ⟨y, _, rfl⟩
        exact (hR_sub (q * y) (hS_sub hxS)).2 ⟨y, rfl⟩
      have hTq_sum : ∑ x ∈ Tq, x = q * k := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h),
          ← Finset.mul_sum, hT_sum]
      refine ⟨Tq ∪ S, ?_, ?_⟩
      · intro x hx
        rw [Nat.mem_divisors]
        rcases Finset.mem_union.mp hx with hxTq | hxS
        · rcases Finset.mem_image.mp hxTq with ⟨y, hyT, rfl⟩
          have hy := Nat.mem_divisors.mp (hT_sub hyT)
          exact ⟨by rw [mul_comm]; exact Nat.mul_dvd_mul hy.1 (dvd_refl q),
            Nat.mul_ne_zero hy.2 (by omega)⟩
        · have hxR := (hR_sub x (hS_sub hxS)).1
          exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hxR (q ^ r)) q,
            Nat.mul_ne_zero (Nat.mul_ne_zero hm.ne' hqpow_pos.ne') (by omega)⟩
      · rw [Finset.sum_union hdisj, hTq_sum]; omega

private lemma coversFinset_mul_add {A B : Finset ℕ} {p L UA UB : ℕ}
    (hp : 2 ≤ p) (hL : 1 ≤ L) (hLA : L ≤ UA)
    (hA : CoversFinset A L UA) (hB : CoversFinset B L UB)
    (hdisj : Disjoint (A.image (p * ·)) B)
    (hstep : p * L + L ≤ UB + 1) :
    CoversFinset (A.image (p * ·) ∪ B) L (p * UA + UB) := by
  intro t hlo hhi
  by_cases hle : t ≤ UB
  · obtain ⟨TB, hTB_sub, hTB_sum⟩ := hB t hlo hle
    exact ⟨TB, Finset.Subset.trans hTB_sub Finset.subset_union_right, hTB_sum⟩
  · have hpl_le : p * L ≤ t - L := by omega
    set q := (t - L) / p
    set k := min UA q
    have hq_ge : L ≤ q := by
      have : p * L / p ≤ (t - L) / p := Nat.div_le_div_right hpl_le
      rwa [Nat.mul_div_cancel_left L (by omega : 0 < p)] at this
    have hk_lo : L ≤ k := le_min hLA hq_ge
    have hk_hi : k ≤ UA := min_le_left UA q
    have hpk_le : p * k ≤ t - L := by
      calc p * k ≤ p * q := Nat.mul_le_mul_left p (min_le_right UA q)
        _ ≤ t - L := Nat.mul_div_le (t - L) p
    have hr_lo : L ≤ t - p * k := by omega
    have hr_hi : t - p * k ≤ UB := by
      by_cases hmin : UA ≤ q
      · have hk_eq : k = UA := min_eq_left hmin
        rw [hk_eq]; omega
      · have hk_eq : k = q := min_eq_right (le_of_not_ge hmin)
        rw [hk_eq]
        have hdm : p * q + (t - L) % p = t - L := Nat.div_add_mod (t - L) p
        have hmod : (t - L) % p < p := Nat.mod_lt (t - L) (by omega)
        have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
        omega
    obtain ⟨TA, hTA_sub, hTA_sum⟩ := hA k hk_lo hk_hi
    obtain ⟨TB, hTB_sub, hTB_sum⟩ := hB (t - p * k) hr_lo hr_hi
    have hdisjT : Disjoint (TA.image (p * ·)) TB :=
      Disjoint.mono (Finset.image_subset_image hTA_sub) hTB_sub hdisj
    refine ⟨TA.image (p * ·) ∪ TB,
      Finset.union_subset_union (Finset.image_subset_image hTA_sub) hTB_sub, ?_⟩
    rw [Finset.sum_union hdisjT]
    have hinj : Function.Injective (fun d : ℕ => p * d) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left (by omega) h
    rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum, hTA_sum, hTB_sum]
    omega

private lemma coversDiv_mul_pow {m p L U : ℕ} (e : ℕ)
    (hm : 0 < m) (hp : 2 ≤ p) (hcop : m.Coprime p)
    (hL : 1 ≤ L) (hLU : L ≤ U) (hcov : CoversDiv m L U)
    (hstep : p * L + L ≤ U + 1) :
    CoversDiv (m * p ^ e) L (sigmaPE p e * U) := by
  induction e with
  | zero => simpa [sigmaPE] using hcov
  | succ k ih =>
    have hLA : L ≤ sigmaPE p k * U :=
      le_trans hLU (Nat.le_mul_of_pos_left U (sigmaPE_pos p k))
    have hdisj : Disjoint ((m * p ^ k).divisors.image (p * ·)) m.divisors := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨d, _, rfl⟩
      have hdm : p * d ∣ m := (Nat.mem_divisors.mp hx2).1
      have hpm : p ∣ m := dvd_trans (dvd_mul_right p d) hdm
      have hp1 : p ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd hpm (dvd_refl p)
      have := Nat.le_of_dvd (by decide) hp1
      omega
    have hcomb := coversFinset_mul_add hp hL hLA ih hcov hdisj hstep
    have hsub : (m * p ^ k).divisors.image (p * ·) ∪ m.divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      rw [Nat.mem_divisors]
      have hne : m * p ^ (k + 1) ≠ 0 :=
        Nat.mul_ne_zero hm.ne' (pow_ne_zero (k + 1) (by omega))
      refine ⟨?_, hne⟩
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ m * p ^ k := (Nat.mem_divisors.mp hd).1
        have hmul : m * p ^ (k + 1) = p * (m * p ^ k) := by ring
        rw [hmul]
        exact Nat.mul_dvd_mul_left p hd_dvd
      · exact dvd_mul_of_dvd_left (Nat.mem_divisors.mp hx2).1 (p ^ (k + 1))
    have hU_eq : p * (sigmaPE p k * U) + U = sigmaPE p (k + 1) * U := by
      rw [sigmaPE_succ_eq]; ring
    intro t hlo hhi
    rw [← hU_eq] at hhi
    obtain ⟨T, hT_sub, hT_sum⟩ := hcomb t hlo hhi
    exact ⟨T, Finset.Subset.trans hT_sub hsub, hT_sum⟩

/- ### Part 3: Abundance upper bounds (2-tail and 3-tail) and large-excess closure (`Δ ≥ 50`) -/

private lemma q2_abundance_bound {P1 S1 q2 q3 e2 e3 : ℕ}
    (hS1 : 0 < S1) (hq2 : 2 ≤ q2) (hq3 : q2 + 2 ≤ q3)
    (hab : 2 * (P1 * q2 ^ e2 * q3 ^ e3) < S1 * sigmaPE q2 e2 * sigmaPE q3 e3) :
    2 * P1 * (q2 - 1) * (q2 + 1) < S1 * q2 * (q2 + 2) := by
  have h1 : (q2 - 1) * sigmaPE q2 e2 < q2 * q2 ^ e2 := sigmaPE_lt_mul q2 e2 hq2
  have h2 : (q2 + 1) * sigmaPE q3 e3 < (q2 + 2) * q3 ^ e3 := by
    have := sigmaPE_lt_mul_of_le (q := q2 + 2) (r := q3) (e := e3) (by omega) hq3
    simpa [show q2 + 2 - 1 = q2 + 1 by omega] using this
  have hmul : ((q2 - 1) * (q2 + 1)) * (2 * (P1 * q2 ^ e2 * q3 ^ e3)) <
      ((q2 - 1) * (q2 + 1)) * (S1 * sigmaPE q2 e2 * sigmaPE q3 e3) :=
    Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (by omega) (by omega))
  have hprod : ((q2 - 1) * sigmaPE q2 e2) * ((q2 + 1) * sigmaPE q3 e3) <
      (q2 * q2 ^ e2) * ((q2 + 2) * q3 ^ e3) :=
    Nat.mul_lt_mul'' h1 h2
  have hstep : (2 * P1 * (q2 - 1) * (q2 + 1)) * (q2 ^ e2 * q3 ^ e3) <
      (S1 * q2 * (q2 + 2)) * (q2 ^ e2 * q3 ^ e3) := by
    calc (2 * P1 * (q2 - 1) * (q2 + 1)) * (q2 ^ e2 * q3 ^ e3)
        = ((q2 - 1) * (q2 + 1)) * (2 * (P1 * q2 ^ e2 * q3 ^ e3)) := by ring
      _ < ((q2 - 1) * (q2 + 1)) * (S1 * sigmaPE q2 e2 * sigmaPE q3 e3) := hmul
      _ = S1 * (((q2 - 1) * sigmaPE q2 e2) * ((q2 + 1) * sigmaPE q3 e3)) := by ring
      _ < S1 * ((q2 * q2 ^ e2) * ((q2 + 2) * q3 ^ e3)) := Nat.mul_lt_mul_of_pos_left hprod hS1
      _ = (S1 * q2 * (q2 + 2)) * (q2 ^ e2 * q3 ^ e3) := by ring
  exact Nat.lt_of_mul_lt_mul_right hstep

private lemma q2_lt_of_ab {P1 S1 B q2 : ℕ}
    (hB : 2 ≤ B)
    (hquad : S1 * B * (B + 2) ≤ 2 * P1 * (B - 1) * (B + 1))
    (hqab : 2 * P1 * (q2 - 1) * (q2 + 1) < S1 * q2 * (q2 + 2)) : q2 < B := by
  have hmono : S1 * (B + 1) ≤ 2 * P1 * B := by
    have h1 : S1 * (B + 1) * B ≤ 2 * P1 * B * B := by
      have hl : S1 * (B + 1) * B ≤ S1 * B * (B + 2) := by
        have hbb : (B + 1) * B ≤ B * (B + 2) := by
          have : B * (B + 2) = (B + 1) * B + B := by ring
          omega
        calc S1 * (B + 1) * B = S1 * ((B + 1) * B) := by ring
          _ ≤ S1 * (B * (B + 2)) := Nat.mul_le_mul_left S1 hbb
          _ = S1 * B * (B + 2) := by ring
      have hr : 2 * P1 * (B - 1) * (B + 1) ≤ 2 * P1 * B * B := by
        have hsub : (B - 1) * (B + 1) ≤ B * B := by
          set u := B - 1
          have hBeq : B = u + 1 := by omega
          rw [hBeq]
          have : (u + 1) * (u + 1) = u * (u + 1 + 1) + 1 := by ring
          omega
        calc 2 * P1 * (B - 1) * (B + 1) = 2 * P1 * ((B - 1) * (B + 1)) := by ring
          _ ≤ 2 * P1 * (B * B) := Nat.mul_le_mul_left (2 * P1) hsub
          _ = 2 * P1 * B * B := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  by_contra hge
  set d := q2 - B
  set u := B - 1
  have hB_eq : B = u + 1 := by omega
  have hq2_eq : q2 = u + 1 + d := by omega
  have hq2_m1 : q2 - 1 = u + d := by omega
  rw [hB_eq] at hmono hquad
  rw [hq2_m1, hq2_eq] at hqab
  have hS_le_2P : S1 ≤ 2 * P1 := by
    have h1 : S1 * (u + 1) ≤ 2 * P1 * (u + 1) := by
      calc S1 * (u + 1) ≤ S1 * (u + 1 + 1) := Nat.mul_le_mul_left S1 (by omega)
        _ ≤ 2 * P1 * (u + 1) := hmono
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hterm1 : d * (S1 * (2 * u + 4)) ≤ d * (2 * P1 * (2 * u + 2)) := by
    have h1 : S1 * (2 * u + 4) ≤ 2 * P1 * (2 * u + 2) := by
      have hl : S1 * (2 * u + 4) = 2 * (S1 * (u + 1 + 1)) := by ring
      have hr : 2 * P1 * (2 * u + 2) = 2 * (2 * P1 * (u + 1)) := by ring
      omega
    exact Nat.mul_le_mul_left d h1
  have hterm2 : S1 * (d * d) ≤ (2 * P1) * (d * d) := Nat.mul_le_mul_right (d * d) hS_le_2P
  have hlhs : 2 * P1 * (u + d) * (u + 1 + d + 1) =
      2 * P1 * u * (u + 1 + 1) + d * (2 * P1 * (2 * u + 2)) + (2 * P1) * (d * d) := by ring
  have hrhs : S1 * (u + 1 + d) * (u + 1 + d + 2) =
      S1 * (u + 1) * (u + 1 + 2) + d * (S1 * (2 * u + 4)) + S1 * (d * d) := by ring
  omega

private lemma q1_3_abundance_bound {P S q1 q2 q3 e1 e2 e3 : ℕ}
    (hS : 0 < S) (hq1 : 2 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3)
    (hab : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) :
    2 * P * (q1 - 1) * (q1 + 1) * (q1 + 3) < S * q1 * (q1 + 2) * (q1 + 4) := by
  have h1 : (q1 - 1) * sigmaPE q1 e1 < q1 * q1 ^ e1 := sigmaPE_lt_mul q1 e1 hq1
  have h2 : (q1 + 1) * sigmaPE q2 e2 < (q1 + 2) * q2 ^ e2 := by
    have := sigmaPE_lt_mul_of_le (q := q1 + 2) (r := q2) (e := e2) (by omega) hq2
    simpa [show q1 + 2 - 1 = q1 + 1 by omega] using this
  have h3 : (q1 + 3) * sigmaPE q3 e3 < (q1 + 4) * q3 ^ e3 := by
    have := sigmaPE_lt_mul_of_le (q := q1 + 4) (r := q3) (e := e3) (by omega) (by omega)
    simpa [show q1 + 4 - 1 = q1 + 3 by omega] using this
  have hmul : ((q1 - 1) * (q1 + 1) * (q1 + 3)) * (2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) <
      ((q1 - 1) * (q1 + 1) * (q1 + 3)) * (S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) :=
    Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hprod : ((q1 - 1) * sigmaPE q1 e1) * (((q1 + 1) * sigmaPE q2 e2) * ((q1 + 3) * sigmaPE q3 e3)) <
      (q1 * q1 ^ e1) * (((q1 + 2) * q2 ^ e2) * ((q1 + 4) * q3 ^ e3)) :=
    Nat.mul_lt_mul'' h1 (Nat.mul_lt_mul'' h2 h3)
  have hstep : (2 * P * (q1 - 1) * (q1 + 1) * (q1 + 3)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
      (S * q1 * (q1 + 2) * (q1 + 4)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
    calc (2 * P * (q1 - 1) * (q1 + 1) * (q1 + 3)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
        = ((q1 - 1) * (q1 + 1) * (q1 + 3)) * (2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) := by ring
      _ < ((q1 - 1) * (q1 + 1) * (q1 + 3)) *
            (S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) := hmul
      _ = S * (((q1 - 1) * sigmaPE q1 e1) *
            (((q1 + 1) * sigmaPE q2 e2) * ((q1 + 3) * sigmaPE q3 e3))) := by ring
      _ < S * ((q1 * q1 ^ e1) * (((q1 + 2) * q2 ^ e2) * ((q1 + 4) * q3 ^ e3))) :=
            Nat.mul_lt_mul_of_pos_left hprod hS
      _ = (S * q1 * (q1 + 2) * (q1 + 4)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by ring
  exact Nat.lt_of_mul_lt_mul_right hstep

private lemma q1_3_lt_of_ab {P S B q1 : ℕ}
    (hB : 2 ≤ B)
    (hcub : S * B * (B + 2) * (B + 4) ≤ 2 * P * (B - 1) * (B + 1) * (B + 3))
    (hqab : 2 * P * (q1 - 1) * (q1 + 1) * (q1 + 3) < S * q1 * (q1 + 2) * (q1 + 4)) : q1 < B := by
  by_contra hge
  set d := q1 - B
  set u := B - 1
  have hu_pos : 0 < u := by omega
  have hB_eq : B = u + 1 := by omega
  have hq1_eq : q1 = u + 1 + d := by omega
  have hq1_m1 : q1 - 1 = u + d := by omega
  rw [hB_eq] at hcub
  have hcub' : S * ((u + 1) * (u + 3) * (u + 5)) ≤ 2 * P * (u * (u + 2) * (u + 4)) := by
    have hl : S * ((u + 1) * (u + 3) * (u + 5)) = S * (u + 1) * (u + 1 + 2) * (u + 1 + 4) := by ring
    have hr : 2 * P * (u * (u + 2) * (u + 4)) =
        2 * P * (u + 1 - 1) * (u + 1 + 1) * (u + 1 + 3) := by
      have : u + 1 - 1 = u := by omega
      rw [this]; ring
    rw [hl, hr]; exact hcub
  have hden_pos : 0 < u * (u + 2) * (u + 4) := by positivity
  have hS_le_2P : S ≤ 2 * P := by
    have h1 : u * (u + 2) * (u + 4) ≤ (u + 1) * (u + 3) * (u + 5) := by
      have : (u + 1) * (u + 3) * (u + 5) = u * (u + 2) * (u + 4) + (3 * u * u + 15 * u + 15) := by ring
      omega
    have h2 : S * (u * (u + 2) * (u + 4)) ≤ 2 * P * (u * (u + 2) * (u + 4)) :=
      le_trans (Nat.mul_le_mul_left S h1) hcub'
    exact Nat.le_of_mul_le_mul_right h2 hden_pos
  have hc2 : S * (3 * u + 9) ≤ 2 * P * (3 * u + 6) := by
    have h1 : (3 * u + 9) * (u * (u + 2) * (u + 4)) ≤
        (3 * u + 6) * ((u + 1) * (u + 3) * (u + 5)) := by
      have : (3 * u + 6) * ((u + 1) * (u + 3) * (u + 5)) =
          (3 * u + 9) * (u * (u + 2) * (u + 4)) + (6 * u ^ 3 + 45 * u ^ 2 + 111 * u + 90) := by ring
      omega
    have h2 : (S * (3 * u + 9)) * (u * (u + 2) * (u + 4)) ≤
        (2 * P * (3 * u + 6)) * (u * (u + 2) * (u + 4)) := by
      calc (S * (3 * u + 9)) * (u * (u + 2) * (u + 4))
          = S * ((3 * u + 9) * (u * (u + 2) * (u + 4))) := by ring
        _ ≤ S * ((3 * u + 6) * ((u + 1) * (u + 3) * (u + 5))) := Nat.mul_le_mul_left S h1
        _ = (3 * u + 6) * (S * ((u + 1) * (u + 3) * (u + 5))) := by ring
        _ ≤ (3 * u + 6) * (2 * P * (u * (u + 2) * (u + 4))) := Nat.mul_le_mul_left _ hcub'
        _ = (2 * P * (3 * u + 6)) * (u * (u + 2) * (u + 4)) := by ring
    exact Nat.le_of_mul_le_mul_right h2 hden_pos
  have hc1 : S * (3 * u ^ 2 + 18 * u + 23) ≤ 2 * P * (3 * u ^ 2 + 12 * u + 8) := by
    have h1 : (3 * u ^ 2 + 18 * u + 23) * (u * (u + 2) * (u + 4)) ≤
        (3 * u ^ 2 + 12 * u + 8) * ((u + 1) * (u + 3) * (u + 5)) := by
      have : (3 * u ^ 2 + 12 * u + 8) * ((u + 1) * (u + 3) * (u + 5)) =
          (3 * u ^ 2 + 18 * u + 23) * (u * (u + 2) * (u + 4)) +
          (3 * u ^ 4 + 30 * u ^ 3 + 111 * u ^ 2 + 180 * u + 120) := by ring
      omega
    have h2 : (S * (3 * u ^ 2 + 18 * u + 23)) * (u * (u + 2) * (u + 4)) ≤
        (2 * P * (3 * u ^ 2 + 12 * u + 8)) * (u * (u + 2) * (u + 4)) := by
      calc (S * (3 * u ^ 2 + 18 * u + 23)) * (u * (u + 2) * (u + 4))
          = S * ((3 * u ^ 2 + 18 * u + 23) * (u * (u + 2) * (u + 4))) := by ring
        _ ≤ S * ((3 * u ^ 2 + 12 * u + 8) * ((u + 1) * (u + 3) * (u + 5))) :=
            Nat.mul_le_mul_left S h1
        _ = (3 * u ^ 2 + 12 * u + 8) * (S * ((u + 1) * (u + 3) * (u + 5))) := by ring
        _ ≤ (3 * u ^ 2 + 12 * u + 8) * (2 * P * (u * (u + 2) * (u + 4))) :=
            Nat.mul_le_mul_left _ hcub'
        _ = (2 * P * (3 * u ^ 2 + 12 * u + 8)) * (u * (u + 2) * (u + 4)) := by ring
    exact Nat.le_of_mul_le_mul_right h2 hden_pos
  rw [hq1_m1, hq1_eq] at hqab
  have hlhs : 2 * P * (u + d) * (u + 1 + d + 1) * (u + 1 + d + 3) =
      2 * P * (u * (u + 2) * (u + 4)) + d * (2 * P * (3 * u ^ 2 + 12 * u + 8)) +
      d ^ 2 * (2 * P * (3 * u + 6)) + d ^ 3 * (2 * P) := by ring
  have hrhs : S * (u + 1 + d) * (u + 1 + d + 2) * (u + 1 + d + 4) =
      S * ((u + 1) * (u + 3) * (u + 5)) + d * (S * (3 * u ^ 2 + 18 * u + 23)) +
      d ^ 2 * (S * (3 * u + 9)) + d ^ 3 * S := by ring
  have ht1 : d * (S * (3 * u ^ 2 + 18 * u + 23)) ≤ d * (2 * P * (3 * u ^ 2 + 12 * u + 8)) :=
    Nat.mul_le_mul_left d hc1
  have ht2 : d ^ 2 * (S * (3 * u + 9)) ≤ d ^ 2 * (2 * P * (3 * u + 6)) :=
    Nat.mul_le_mul_left (d ^ 2) hc2
  have ht3 : d ^ 3 * S ≤ d ^ 3 * (2 * P) := Nat.mul_le_mul_left (d ^ 3) hS_le_2P
  omega

private lemma close_large_excess {e19 e23 e31 e79 q1 e1 q2 e2 q3 e3 n SN : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he79 : 1 ≤ e79)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1_193 : 193 ≤ q1) (hq2_197 : 197 ≤ q2) (hq3_199 : 199 ≤ q3)
    (hq1_lt_q2 : q1 < q2) (hq2_lt_q3 : q2 < q3)
    (hq1P : q1.Prime) (hq2P : q2.Prime) (hq3P : q3.Prime)
    (hn_eq : n = 195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 *
      q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (hSN_def : SN = ∑ d ∈ n.divisors, d)
    (hn_pos : 0 < n) (hn_lt : n < BOUND) (hab : 2 * n < SN)
    (h10_SN : 10 * SN < 21 * n) (hDelta50 : 50 ≤ SN - 2 * n)
    (hW : n.Weird) : False := by
  have hP3  : Nat.Prime 3  := by decide
  have hP5  : Nat.Prime 5  := by decide
  have hP13 : Nat.Prime 13 := by decide
  have hP19 : Nat.Prime 19 := by decide
  have hP23 : Nat.Prime 23 := by decide
  have hP31 : Nat.Prime 31 := by decide
  have hP79 : Nat.Prime 79 := by decide
  have hR19_sub : ∀ d ∈ R19List.toFinset, d ∣ 3705 ∧ ¬ 19 ∣ d := fun d hd =>
    R19_ok.2.1 d (List.mem_toFinset.mp hd)
  have hR19_res : ∀ rem < 19, ∃ S ⊆ R19List.toFinset, (∑ d ∈ S, d) % 19 = rem := fun rem hrem =>
    subsetSumsMod_sound (by decide) R19List R19_ok.1 rem
      (R19_ok.2.2.1 rem (List.mem_range.mpr hrem))
  have hR19_sum : ∑ d ∈ R19List.toFinset, d = 76 := by
    rw [List.sum_toFinset _ R19_ok.1]; exact R19_ok.2.2.2
  have hc0_raw : CoversDiv (3705 * 19 ^ (e19 - 1)) 50 (19 ^ (e19 - 1) * 2965) :=
    coversDiv_mul_res (e19 - 1) (by decide) (by decide) coversDiv_3705
      hR19_sub hR19_res (by rw [hR19_sum]; decide)
  set M0 := 195 * 19 ^ e19
  set U0 := 19 ^ (e19 - 1) * 2965
  have hM0_eq : 3705 * 19 ^ (e19 - 1) = M0 := by
    have h19 : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by
      have : e19 = 1 + (e19 - 1) := by omega
      conv_rhs => rw [this, pow_add, pow_one]
    calc 3705 * 19 ^ (e19 - 1) = 195 * (19 * 19 ^ (e19 - 1)) := by ring
      _ = M0 := by rw [h19]
  have hc0 : CoversDiv M0 50 U0 := hM0_eq ▸ hc0_raw
  have hM0_pos : 0 < M0 := by dsimp only [M0]; positivity
  have hU0_ge : 2965 ≤ U0 := by
    have : 0 < 19 ^ (e19 - 1) := by positivity
    exact Nat.le_mul_of_pos_left 2965 this
  have hcop_M0 : ∀ {q : ℕ}, q.Prime → 19 < q → M0.Coprime q := by
    intro q hq hgt
    dsimp only [M0]
    have h195 : (195 : ℕ) = 3 * 5 * 13 := by norm_num
    rw [h195]
    exact (((prime_coprime_of_lt hP3 hq (by omega)).mul_left
      (prime_coprime_of_lt hP5 hq (by omega))).mul_left
      (prime_coprime_of_lt hP13 hq (by omega))).mul_left
      ((prime_coprime_of_lt hP19 hq (by omega)).pow_left e19)
  -- Lift across 23^e23, 31^e31, 79^e79
  set U1 := sigmaPE 23 e23 * U0
  have hc1 : CoversDiv (M0 * 23 ^ e23) 50 U1 :=
    coversDiv_mul_pow e23 hM0_pos (by decide) (hcop_M0 hP23 (by decide))
      (by decide) (by omega) hc0 (by omega)
  have h23_sig : 24 ≤ sigmaPE 23 e23 := sigmaPE_ge_add_one (p := 23) he23
  have hU1_ge : 71160 ≤ U1 := by
    have := Nat.mul_le_mul h23_sig hU0_ge; omega
  set U2 := sigmaPE 31 e31 * U1
  have hc2 : CoversDiv (M0 * 23 ^ e23 * 31 ^ e31) 50 U2 :=
    coversDiv_mul_pow e31 (by positivity) (by decide)
      ((hcop_M0 hP31 (by decide)).mul_left
        ((prime_coprime_of_lt hP23 hP31 (by decide)).pow_left e23))
      (by decide) (by omega) hc1 (by omega)
  have h31_sig : 32 ≤ sigmaPE 31 e31 := sigmaPE_ge_add_one (p := 31) he31
  have hU2_ge : 2277120 ≤ U2 := by
    have := Nat.mul_le_mul h31_sig hU1_ge; omega
  set U3 := sigmaPE 79 e79 * U2
  have hc3 : CoversDiv (M0 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79) 50 U3 :=
    coversDiv_mul_pow e79 (by positivity) (by decide)
      (((hcop_M0 hP79 (by decide)).mul_left
        ((prime_coprime_of_lt hP23 hP79 (by decide)).pow_left e23)).mul_left
        ((prime_coprime_of_lt hP31 hP79 (by decide)).pow_left e31))
      (by decide) (by omega) hc2 (by omega)
  have h79_sig : 80 ≤ sigmaPE 79 e79 := sigmaPE_ge_add_one (p := 79) he79
  have hU3_ge : 182169600 ≤ U3 := by
    have := Nat.mul_le_mul h79_sig hU2_ge; omega
  -- Size lower bound on P = M0 * 23^e23 * 31^e31 * 79^e79
  set P := M0 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hP_ge : 208691535 ≤ P := by
    have h1 : 3705 ≤ M0 := by
      rw [← hM0_eq]
      exact Nat.le_mul_of_pos_right 3705 (by positivity)
    have h2 : 23 ≤ 23 ^ e23 := by
      calc 23 = 23 ^ 1 := by norm_num
        _ ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23
    have h3 : 31 ≤ 31 ^ e31 := by
      calc 31 = 31 ^ 1 := by norm_num
        _ ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) he31
    have h4 : 79 ≤ 79 ^ e79 := by
      calc 79 = 79 ^ 1 := by norm_num
        _ ≤ 79 ^ e79 := Nat.pow_le_pow_right (by decide) he79
    have h12 := Nat.mul_le_mul h1 h2
    have h123 := Nat.mul_le_mul h12 h3
    have h1234 := Nat.mul_le_mul h123 h4
    omega
  have hq1_pow : q1 ≤ q1 ^ e1 := by
    calc q1 = q1 ^ 1 := (pow_one q1).symm
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1
  have hq2_pow : q2 ≤ q2 ^ e2 := by
    calc q2 = q2 ^ 1 := (pow_one q2).symm
      _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2
  have hq3_pow : q3 ≤ q3 ^ e3 := by
    calc q3 = q3 ^ 1 := (pow_one q3).symm
      _ ≤ q3 ^ e3 := Nat.pow_le_pow_right (by omega) he3
  -- Lift across q1^e1
  have hq1_bound : q1 * 50 + 50 ≤ U3 + 1 := by
    have hcube : 208691535 * (q1 * q1 * q1) < BOUND := by
      have h1 : q1 * q1 * q1 ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul hq1_pow (le_trans (le_of_lt hq1_lt_q2) hq2_pow))
          (le_trans (le_of_lt (lt_trans hq1_lt_q2 hq2_lt_q3)) hq3_pow)
      have h2 := Nat.mul_le_mul hP_ge h1
      have h3 : P * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) = n := by rw [hn_eq]; dsimp only [P, M0]; ring
      omega
    have hq1_le : q1 ≤ 16859 := by
      by_contra hgt
      have h1 : 16860 ≤ q1 := by omega
      have h2 : 16860 * 16860 * 16860 ≤ q1 * q1 * q1 :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1
      have h3 := Nat.mul_le_mul_left 208691535 h2
      have hbd : BOUND < 208691535 * (16860 * 16860 * 16860) := by norm_num [BOUND]
      linarith
    omega
  set U4 := sigmaPE q1 e1 * U3
  have hc4 : CoversDiv (P * q1 ^ e1) 50 U4 :=
    coversDiv_mul_pow e1 hP_pos (by omega)
      ((((hcop_M0 hq1P (by omega)).mul_left
        ((prime_coprime_of_lt hP23 hq1P (by omega)).pow_left e23)).mul_left
        ((prime_coprime_of_lt hP31 hq1P (by omega)).pow_left e31)).mul_left
        ((prime_coprime_of_lt hP79 hq1P (by omega)).pow_left e79))
      (by decide) (by omega) hc3 hq1_bound
  have hq1_sig : 194 ≤ sigmaPE q1 e1 := le_trans (by omega) (sigmaPE_ge_add_one he1)
  have hU4_ge : 35340902400 ≤ U4 := by
    have := Nat.mul_le_mul hq1_sig hU3_ge; omega
  -- Lift across q2^e2
  have hq2_bound : q2 * 50 + 50 ≤ U4 + 1 := by
    have hsq : 40277466255 * (q2 * q2) < BOUND := by
      have h1 : 193 * (q2 * q2) ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
        have ha : 193 ≤ q1 ^ e1 := le_trans hq1_193 hq1_pow
        have hb : q2 * q2 ≤ q2 ^ e2 * q3 ^ e3 :=
          Nat.mul_le_mul hq2_pow (le_trans (le_of_lt hq2_lt_q3) hq3_pow)
        calc 193 * (q2 * q2) ≤ q1 ^ e1 * (q2 ^ e2 * q3 ^ e3) := Nat.mul_le_mul ha hb
          _ = q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
      have h2 := Nat.mul_le_mul hP_ge h1
      have h3 : P * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) = n := by rw [hn_eq]; dsimp only [P, M0]; ring
      have h4 : 208691535 * (193 * (q2 * q2)) = 40277466255 * (q2 * q2) := by ring
      omega
    have hq2_le : q2 ≤ 157569 := by
      by_contra hgt
      have h1 : 157570 ≤ q2 := by omega
      have h2 : 157570 * 157570 ≤ q2 * q2 := Nat.mul_le_mul h1 h1
      have h3 := Nat.mul_le_mul_left 40277466255 h2
      have hbd : BOUND < 40277466255 * (157570 * 157570) := by norm_num [BOUND]
      linarith
    omega
  set U5 := sigmaPE q2 e2 * U4
  have hPq1_pos : 0 < P * q1 ^ e1 :=
    Nat.mul_pos hP_pos (Nat.pos_of_ne_zero (pow_ne_zero _ hq1P.ne_zero))
  have hc5 : CoversDiv (P * q1 ^ e1 * q2 ^ e2) 50 U5 :=
    coversDiv_mul_pow e2 hPq1_pos (by omega)
      (((((hcop_M0 hq2P (by omega)).mul_left
        ((prime_coprime_of_lt hP23 hq2P (by omega)).pow_left e23)).mul_left
        ((prime_coprime_of_lt hP31 hq2P (by omega)).pow_left e31)).mul_left
        ((prime_coprime_of_lt hP79 hq2P (by omega)).pow_left e79)).mul_left
        ((prime_coprime_of_lt hq1P hq2P hq1_lt_q2).pow_left e1))
      (by decide) (by omega) hc4 hq2_bound
  have hq2_sig : 198 ≤ sigmaPE q2 e2 := le_trans (by omega) (sigmaPE_ge_add_one he2)
  have hU5_ge : 6997498675200 ≤ U5 := by
    have := Nat.mul_le_mul hq2_sig hU4_ge; omega
  -- Lift across q3^e3
  have hq3_bound : q3 * 50 + 50 ≤ U5 + 1 := by
    have hlin : 7934660852235 * q3 < BOUND := by
      have h1 : 193 * 197 * q3 ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq1_193 hq1_pow) (le_trans hq2_197 hq2_pow))
          hq3_pow
      have h2 := Nat.mul_le_mul hP_ge h1
      have h3 : P * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) = n := by rw [hn_eq]; dsimp only [P, M0]; ring
      have h4 : 208691535 * (193 * 197 * q3) = 7934660852235 * q3 := by ring
      omega
    have hq3_le : q3 ≤ 126029331 := by
      by_contra hgt
      have h1 : 126029332 ≤ q3 := by omega
      have h2 := Nat.mul_le_mul_left 7934660852235 h1
      have hbd : BOUND < 7934660852235 * 126029332 := by norm_num [BOUND]
      linarith
    omega
  set U6 := sigmaPE q3 e3 * U5
  have hPq12_pos : 0 < P * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_pos hPq1_pos (Nat.pos_of_ne_zero (pow_ne_zero _ hq2P.ne_zero))
  have hc6_raw : CoversDiv (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) 50 U6 :=
    coversDiv_mul_pow e3 hPq12_pos (by omega)
      ((((((hcop_M0 hq3P (by omega)).mul_left
        ((prime_coprime_of_lt hP23 hq3P (by omega)).pow_left e23)).mul_left
        ((prime_coprime_of_lt hP31 hq3P (by omega)).pow_left e31)).mul_left
        ((prime_coprime_of_lt hP79 hq3P (by omega)).pow_left e79)).mul_left
        ((prime_coprime_of_lt hq1P hq3P (lt_trans hq1_lt_q2 hq2_lt_q3)).pow_left e1)).mul_left
        ((prime_coprime_of_lt hq2P hq3P hq2_lt_q3).pow_left e2))
      (by decide) (by omega) hc5 hq3_bound
  have hn_P : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 = n := by rw [hn_eq]
  have hc6 : CoversDiv n 50 U6 := hn_P ▸ hc6_raw
  have hU0_rel : 2965 * M0 = 3705 * U0 := by
    rw [← hM0_eq]; dsimp only [U0]; ring
  have hU6_rel : 2965 * n ≤ 3705 * U6 := by
    have hpow_le : 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 ≤
        sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
          sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (sigmaPE_ge_pow 23 e23) (sigmaPE_ge_pow 31 e31))
        (sigmaPE_ge_pow 79 e79)) (sigmaPE_ge_pow q1 e1)) (sigmaPE_ge_pow q2 e2))
        (sigmaPE_ge_pow q3 e3)
    calc 2965 * n
        = (2965 * M0) * (23 ^ e23 * 31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
            rw [← hn_P]; dsimp only [P]; ring
      _ = (3705 * U0) * (23 ^ e23 * 31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
            rw [hU0_rel]
      _ ≤ (3705 * U0) * (sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
            sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) := Nat.mul_le_mul_left _ hpow_le
      _ = 3705 * U6 := by dsimp only [U6, U5, U4, U3, U2, U1]; ring
  have hDelta_le_U6 : SN - 2 * n ≤ U6 := by omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hc6 (SN - 2 * n) hDelta50 hDelta_le_U6
  have hT_prop : T ⊆ n.properDivisors := by
    intro x hx
    have hx_div := Nat.mem_divisors.mp (hT_sub hx)
    rw [Nat.mem_properDivisors]
    refine ⟨hx_div.1, ?_⟩
    have hx_le_sum : x ≤ ∑ d ∈ T, d := by
      simpa using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    omega
  subst hSN_def
  exact hW.2 (pseudoperfect_of_excess_sum hn_pos hab T hT_prop hT_sum)

/- ### Part 4: Exact `Δ = 30` recursive 3-tail DFS certificate -/

private def badMod (S : ℕ) : Bool :=
  S % 13 == 0 || S % 19 == 0 || S % 23 == 0 || S % 31 == 0 || S % 79 == 0

private lemma not_mod_zero_of_dvd {m n SN S : ℕ}
    (hm_n : m ∣ n) (hS_dvd : S ∣ SN) (hSN : SN = 2 * n + 30) (hnd : ¬ m ∣ 30) : S % m ≠ 0 := by
  intro h0
  have hm_30 : m ∣ 30 := by
    have : 30 = SN - 2 * n := by omega
    rw [this]
    exact Nat.dvd_sub (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hS_dvd) (dvd_mul_of_dvd_right hm_n 2)
  exact hnd hm_30

private lemma badMod_false {n SN S : ℕ}
    (h13 : 13 ∣ n) (h19 : 19 ∣ n) (h23 : 23 ∣ n) (h31 : 31 ∣ n) (h79 : 79 ∣ n)
    (hS_dvd : S ∣ SN) (hSN : SN = 2 * n + 30) : badMod S = false := by
  have h1 : S % 13 ≠ 0 := not_mod_zero_of_dvd h13 hS_dvd hSN (by decide)
  have h2 : S % 19 ≠ 0 := not_mod_zero_of_dvd h19 hS_dvd hSN (by decide)
  have h3 : S % 23 ≠ 0 := not_mod_zero_of_dvd h23 hS_dvd hSN (by decide)
  have h4 : S % 31 ≠ 0 := not_mod_zero_of_dvd h31 hS_dvd hSN (by decide)
  have h5 : S % 79 ≠ 0 := not_mod_zero_of_dvd h79 hS_dvd hSN (by decide)
  simp [badMod, h1, h2, h3, h4, h5]

private def checkE3Loop (P2 S2 q3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p3, s3 =>
    if BOUND ≤ P2 * p3 then true
    else decide (S2 * s3 ≠ 2 * (P2 * p3) + 30) &&
         checkE3Loop P2 S2 q3 fuel (p3 * q3) (s3 + p3 * q3)

private lemma checkE3Loop_sound {P2 S2 q3 e3 : ℕ}
    (hq3 : 2 ≤ q3) (hlt : P2 * q3 ^ e3 < BOUND)
    (hSN : S2 * sigmaPE q3 e3 = 2 * (P2 * q3 ^ e3) + 30) :
    ∀ (fuel e : ℕ), e ≤ e3 →
      checkE3Loop P2 S2 q3 fuel (q3 ^ e) (sigmaPE q3 e) = true → False
  | 0, _, _, hchk => by simp [checkE3Loop] at hchk
  | fuel + 1, e, he, hchk => by
    unfold checkE3Loop at hchk
    by_cases hbig : BOUND ≤ P2 * q3 ^ e
    · have hpow : q3 ^ e ≤ q3 ^ e3 := Nat.pow_le_pow_right (by omega) he
      have hle : P2 * q3 ^ e ≤ P2 * q3 ^ e3 := Nat.mul_le_mul_left P2 hpow
      omega
    · rw [if_neg hbig] at hchk
      rcases (Bool.and_eq_true _ _).mp hchk with ⟨hne, hnext⟩
      by_cases hEq : e = e3
      · subst hEq; exact (decide_eq_true_iff.mp hne) hSN
      · have hpow : q3 ^ e * q3 = q3 ^ (e + 1) := by ring
        have hsig : sigmaPE q3 e + q3 ^ (e + 1) = sigmaPE q3 (e + 1) := rfl
        rw [hpow, hsig] at hnext
        exact checkE3Loop_sound hq3 hlt hSN fuel (e + 1) (by omega) hnext

private lemma unique_q3_of_delta30_ge2 {P2 S2 q3 e3 : ℕ}
    (hq3 : 2 ≤ q3) (he3 : 2 ≤ e3) (hdef2 : S2 < 2 * P2) (hS2_gt : 30 < S2)
    (hdef_q3 : S2 * (q3 + 1) < 2 * (P2 * q3))
    (hSN : S2 * sigmaPE q3 e3 = 2 * (P2 * q3 ^ e3) + 30) :
    q3 = S2 / (2 * P2 - S2) + 1 ∧ (S2 - 30) % q3 = 0 := by
  set D2 := 2 * P2 - S2
  have h2P2 : 2 * P2 = S2 + D2 := by omega
  have hD2_pos : 0 < D2 := by omega
  have hpred : sigmaPE q3 e3 * (q3 - 1) + 1 = q3 * q3 ^ e3 := by
    have h := sigmaPE_mul_pred q3 e3 (by omega)
    have hp : q3 ^ (e3 + 1) = q3 * q3 ^ e3 := by ring
    omega
  have hid : S2 * q3 ^ e3 = D2 * (q3 - 1) * q3 ^ e3 + 30 * (q3 - 1) + S2 := by
    have hmul : S2 * (q3 * q3 ^ e3) = (2 * (P2 * q3 ^ e3) + 30) * (q3 - 1) + S2 := by
      calc S2 * (q3 * q3 ^ e3)
          = S2 * (sigmaPE q3 e3 * (q3 - 1) + 1) := by rw [hpred]
        _ = (S2 * sigmaPE q3 e3) * (q3 - 1) + S2 := by ring
        _ = (2 * (P2 * q3 ^ e3) + 30) * (q3 - 1) + S2 := by rw [hSN]
    have hq3_split : q3 = (q3 - 1) + 1 := by omega
    have hS2q3 : S2 * q3 = S2 * ((q3 - 1) + 1) := by rw [← hq3_split]
    have hlhs : S2 * (q3 * q3 ^ e3) = S2 * (q3 - 1) * q3 ^ e3 + S2 * q3 ^ e3 := by
      calc S2 * (q3 * q3 ^ e3) = (S2 * q3) * q3 ^ e3 := by ring
        _ = (S2 * ((q3 - 1) + 1)) * q3 ^ e3 := by rw [hS2q3]
        _ = S2 * (q3 - 1) * q3 ^ e3 + S2 * q3 ^ e3 := by ring
    have hrhs : (2 * (P2 * q3 ^ e3) + 30) * (q3 - 1) + S2 =
        S2 * (q3 - 1) * q3 ^ e3 + D2 * (q3 - 1) * q3 ^ e3 + 30 * (q3 - 1) + S2 := by
      have h2p : 2 * (P2 * q3 ^ e3) = (S2 + D2) * q3 ^ e3 := by
        calc 2 * (P2 * q3 ^ e3) = (2 * P2) * q3 ^ e3 := by ring
          _ = (S2 + D2) * q3 ^ e3 := by rw [h2P2]
      rw [h2p]; ring
    omega
  have hlt1 : D2 * (q3 - 1) < S2 := by
    have h1 : D2 * (q3 - 1) * q3 ^ e3 < S2 * q3 ^ e3 := by omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hlt2 : S2 < D2 * q3 := by
    have h1 : S2 * q3 + S2 < S2 * q3 + D2 * q3 := by
      calc S2 * q3 + S2 = S2 * (q3 + 1) := by ring
        _ < 2 * (P2 * q3) := hdef_q3
        _ = (2 * P2) * q3 := by ring
        _ = (S2 + D2) * q3 := by rw [h2P2]
        _ = S2 * q3 + D2 * q3 := by ring
    omega
  have hq3_eq : q3 = S2 / D2 + 1 := by
    have hdm : D2 * (S2 / D2) + S2 % D2 = S2 := Nat.div_add_mod S2 D2
    have hmod_lt : S2 % D2 < D2 := Nat.mod_lt S2 hD2_pos
    have hle_div : q3 - 1 ≤ S2 / D2 := by
      by_contra hlt_d
      have hle_m : S2 / D2 + 1 ≤ q3 - 1 := by omega
      have hmul := Nat.mul_le_mul_left D2 hle_m
      have hexp : D2 * (S2 / D2 + 1) = D2 * (S2 / D2) + D2 := by ring
      omega
    have hlt_div : S2 / D2 < q3 := by
      by_contra hge_d
      have := Nat.mul_le_mul_left D2 (by omega : q3 ≤ S2 / D2)
      omega
    omega
  have hdvd : q3 ∣ S2 - 30 := by
    obtain ⟨k, rfl⟩ : ∃ k, e3 = k + 1 := ⟨e3 - 1, by omega⟩
    have hsig : sigmaPE q3 (k + 1) = q3 * sigmaPE q3 k + 1 := sigmaPE_succ_eq q3 k
    have hpow : q3 ^ (k + 1) = q3 * q3 ^ k := by ring
    rw [hsig, hpow] at hSN
    refine ⟨2 * P2 * q3 ^ k - S2 * sigmaPE q3 k, ?_⟩
    have hle_sub : S2 * sigmaPE q3 k ≤ 2 * P2 * q3 ^ k := by
      have h1 : q3 * (S2 * sigmaPE q3 k) ≤ q3 * (2 * P2 * q3 ^ k) := by
        have h2 : S2 * (q3 * sigmaPE q3 k + 1) = q3 * (S2 * sigmaPE q3 k) + S2 := by ring
        have h3 : 2 * (P2 * (q3 * q3 ^ k)) + 30 = q3 * (2 * P2 * q3 ^ k) + 30 := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    rw [Nat.mul_sub_left_distrib]
    have h2 : S2 * (q3 * sigmaPE q3 k + 1) = q3 * (S2 * sigmaPE q3 k) + S2 := by ring
    have h3 : 2 * (P2 * (q3 * q3 ^ k)) + 30 = q3 * (2 * P2 * q3 ^ k) + 30 := by ring
    omega
  exact ⟨hq3_eq, Nat.mod_eq_zero_of_dvd hdvd⟩

private def checkLast (P2 S2 q2 : ℕ) : Bool :=
  if badMod S2 then true
  else if 30 < S2 then
    let D2 := 2 * P2 - S2
    let ok1 :=
      if (S2 - 30) % D2 == 0 then
        let q3 := (S2 - 30) / D2
        decide (q3 < q2 + 2 ∨ BOUND ≤ P2 * q3)
      else true
    let ok2 :=
      if BOUND ≤ P2 * (q2 + 2) * (q2 + 2) then true
      else
        let q3 := S2 / D2 + 1
        if (S2 - 30) % q3 == 0 && decide (q2 + 2 ≤ q3) && decide (P2 * q3 * q3 < BOUND) then
          checkE3Loop P2 S2 q3 4 (q3 * q3) (1 + q3 + q3 * q3)
        else true
    ok1 && ok2
  else false

private lemma checkLast_sound {P2 S2 q2 q3 e3 : ℕ}
    (hq3_lo : q2 + 2 ≤ q3) (he3_pos : 1 ≤ e3)
    (hbad_S2 : badMod S2 = false)
    (hdef2 : S2 < 2 * P2)
    (hlt : P2 * q3 ^ e3 < BOUND)
    (hSN : S2 * sigmaPE q3 e3 = 2 * (P2 * q3 ^ e3) + 30)
    (hdef_q3 : 2 ≤ e3 → S2 * (q3 + 1) < 2 * (P2 * q3))
    (hchk : checkLast P2 S2 q2 = true) : False := by
  unfold checkLast at hchk
  dsimp only at hchk
  have hnb : ¬ badMod S2 = true := by rw [hbad_S2]; decide
  rw [if_neg hnb] at hchk
  by_cases hgt : 30 < S2
  · rw [if_pos hgt] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok1, hok2⟩
    set D2 := 2 * P2 - S2
    by_cases he3_1 : e3 = 1
    · subst he3_1
      have hsig3 : sigmaPE q3 1 = q3 + 1 := by simp [sigmaPE]; ring
      rw [hsig3, pow_one] at hSN
      rw [pow_one] at hlt
      have hmul : D2 * q3 = S2 - 30 := by
        have h1 : 2 * P2 = S2 + D2 := by omega
        have h2 : S2 * q3 + S2 = (S2 + D2) * q3 + 30 := by
          calc S2 * q3 + S2 = S2 * (q3 + 1) := by ring
            _ = 2 * (P2 * q3) + 30 := hSN
            _ = (2 * P2) * q3 + 30 := by ring
            _ = (S2 + D2) * q3 + 30 := by rw [h1]
        have h3 : S2 * q3 + S2 = S2 * q3 + D2 * q3 + 30 := by
          calc S2 * q3 + S2 = (S2 + D2) * q3 + 30 := h2
            _ = S2 * q3 + D2 * q3 + 30 := by ring
        omega
      have hmod0 : (S2 - 30) % D2 = 0 := Nat.mod_eq_zero_of_dvd ⟨q3, hmul.symm⟩
      have hdiv : (S2 - 30) / D2 = q3 := by
        rw [← hmul, Nat.mul_div_cancel_left q3 (by omega)]
      simp only [hmod0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, hdiv] at hok1
      omega
    · have he3_ge2 : 2 ≤ e3 := by omega
      have hq3_sq : q3 * q3 ≤ q3 ^ e3 := by
        calc q3 * q3 = q3 ^ 2 := by ring
          _ ≤ q3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_ge2
      have hnotbig : ¬ BOUND ≤ P2 * (q2 + 2) * (q2 + 2) := by
        have h1 : (q2 + 2) * (q2 + 2) ≤ q3 * q3 := Nat.mul_le_mul hq3_lo hq3_lo
        have h2 : P2 * (q2 + 2) * (q2 + 2) ≤ P2 * q3 ^ e3 := by
          calc P2 * (q2 + 2) * (q2 + 2) = P2 * ((q2 + 2) * (q2 + 2)) := by ring
            _ ≤ P2 * (q3 ^ e3) := Nat.mul_le_mul_left P2 (le_trans h1 hq3_sq)
        omega
      rw [if_neg hnotbig] at hok2
      obtain ⟨hq3_eq, hmod0⟩ :=
        unique_q3_of_delta30_ge2 (by omega) he3_ge2 hdef2 hgt (hdef_q3 he3_ge2) hSN
      have hP2q3sq : P2 * q3 * q3 < BOUND := by
        have h1 : P2 * q3 * q3 ≤ P2 * q3 ^ e3 := by
          calc P2 * q3 * q3 = P2 * (q3 * q3) := by ring
            _ ≤ P2 * q3 ^ e3 := Nat.mul_le_mul_left P2 hq3_sq
        omega
      have hcond : ((S2 - 30) % (S2 / D2 + 1) == 0 &&
          decide (q2 + 2 ≤ S2 / D2 + 1) &&
          decide (P2 * (S2 / D2 + 1) * (S2 / D2 + 1) < BOUND)) = true := by
        rw [← hq3_eq]
        simp [hmod0, hq3_lo, hP2q3sq]
      rw [if_pos hcond, ← hq3_eq] at hok2
      have hok2' : checkE3Loop P2 S2 q3 4 (q3 ^ 2) (sigmaPE q3 2) = true := by
        have h1 : q3 ^ 2 = q3 * q3 := by ring
        have h2 : sigmaPE q3 2 = 1 + q3 + q3 * q3 := by simp [sigmaPE]; ring
        simpa only [h1, h2] using hok2
      exact checkE3Loop_sound (by omega) hlt hSN 4 2 he3_ge2 hok2'
  · rw [if_neg hgt] at hchk; exact Bool.false_ne_true hchk

private def checkE2Loop (P1 S1 q2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p2, s2 =>
    let P2 := P1 * p2
    let S2 := S1 * s2
    if BOUND ≤ P2 * (q2 + 2) then true
    else if 2 * P2 ≤ S2 then true
    else checkLast P2 S2 q2 && checkE2Loop P1 S1 q2 fuel (p2 * q2) (s2 + p2 * q2)

private lemma checkE2Loop_sound {P1 S1 q2 q3 e2 e3 : ℕ}
    (hq2 : 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3) (he3_pos : 1 ≤ e3)
    (hbad_S2 : badMod (S1 * sigmaPE q2 e2) = false)
    (hlt : P1 * q2 ^ e2 * q3 ^ e3 < BOUND)
    (hSN : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (P1 * q2 ^ e2 * q3 ^ e3) + 30)
    (hdef_e2 : ∀ k ≤ e2, S1 * sigmaPE q2 k < 2 * (P1 * q2 ^ k))
    (hdef_q3 : 2 ≤ e3 → S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P1 * q2 ^ e2 * q3)) :
    ∀ (fuel e : ℕ), e ≤ e2 →
      checkE2Loop P1 S1 q2 fuel (q2 ^ e) (sigmaPE q2 e) = true → False
  | 0, _, _, hchk => by simp [checkE2Loop] at hchk
  | fuel + 1, e, he, hchk => by
    unfold checkE2Loop at hchk
    dsimp only at hchk
    have hq3_pow_ge : q3 ≤ q3 ^ e3 := by
      calc q3 = q3 ^ 1 := (pow_one q3).symm
        _ ≤ q3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_pos
    by_cases hbig : BOUND ≤ P1 * q2 ^ e * (q2 + 2)
    · have h1 : q2 ^ e * (q2 + 2) ≤ q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) (by omega)
      have h2 : P1 * q2 ^ e * (q2 + 2) ≤ P1 * q2 ^ e2 * q3 ^ e3 := by
        calc P1 * q2 ^ e * (q2 + 2) = P1 * (q2 ^ e * (q2 + 2)) := by ring
          _ ≤ P1 * (q2 ^ e2 * q3 ^ e3) := Nat.mul_le_mul_left P1 h1
          _ = P1 * q2 ^ e2 * q3 ^ e3 := by ring
      omega
    · rw [if_neg hbig] at hchk
      by_cases hab_p : 2 * (P1 * q2 ^ e) ≤ S1 * sigmaPE q2 e
      · have := hdef_e2 e he; omega
      · rw [if_neg hab_p] at hchk
        rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
        by_cases hEq : e = e2
        · subst hEq
          exact checkLast_sound hq3_lo he3_pos hbad_S2 (hdef_e2 e (le_refl e)) hlt hSN hdef_q3 hok
        · have hpow : q2 ^ e * q2 = q2 ^ (e + 1) := by ring
          have hsig : sigmaPE q2 e + q2 ^ (e + 1) = sigmaPE q2 (e + 1) := rfl
          rw [hpow, hsig] at hnext
          exact checkE2Loop_sound hq2 hq3_lo he3_pos hbad_S2 hlt hSN hdef_e2 hdef_q3
            fuel (e + 1) (by omega) hnext

private def checkQ2Loop (P1 S1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q2 =>
    if BOUND ≤ P1 * q2 * (q2 + 2) then true
    else if S1 * q2 * (q2 + 2) ≤ 2 * P1 * (q2 - 1) * (q2 + 1) then true
    else
      let ok :=
        if q2 % 3 == 0 || q2 % 5 == 0 || q2 % 7 == 0 || q2 % 11 == 0 ||
            q2 % 13 == 0 || q2 % 17 == 0 || 2 * (P1 * q2) ≤ S1 * (q2 + 1) then true
        else checkE2Loop P1 S1 q2 5 q2 (q2 + 1)
      ok && checkQ2Loop P1 S1 fuel (q2 + 2)

private lemma checkQ2Loop_sound {P1 S1 q2 q3 e2 e3 : ℕ}
    (hS1_pos : 0 < S1) (hq2P : q2.Prime) (hq2Odd : Odd q2)
    (hq3_lo : q2 + 2 ≤ q3) (he2_pos : 1 ≤ e2) (he3_pos : 1 ≤ e3)
    (hbad_S2 : badMod (S1 * sigmaPE q2 e2) = false)
    (hlt : P1 * q2 ^ e2 * q3 ^ e3 < BOUND)
    (hSN : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (P1 * q2 ^ e2 * q3 ^ e3) + 30)
    (hdef_e2 : ∀ k ≤ e2, S1 * sigmaPE q2 k < 2 * (P1 * q2 ^ k))
    (hdef_q3 : 2 ≤ e3 → S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P1 * q2 ^ e2 * q3)) :
    ∀ (fuel qlo : ℕ), Odd qlo → 195 ≤ qlo → qlo ≤ q2 →
      checkQ2Loop P1 S1 fuel qlo = true → False
  | 0, _, _, _, _, hchk => by simp [checkQ2Loop] at hchk
  | fuel + 1, qlo, hqlo_odd, hqlo_195, hqlo_le, hchk => by
    unfold checkQ2Loop at hchk
    dsimp only at hchk
    have hq2_pow_ge : q2 ≤ q2 ^ e2 := by
      calc q2 = q2 ^ 1 := (pow_one q2).symm
        _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
    have hq3_pow_ge : q3 ≤ q3 ^ e3 := by
      calc q3 = q3 ^ 1 := (pow_one q3).symm
        _ ≤ q3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_pos
    by_cases hbig : BOUND ≤ P1 * qlo * (qlo + 2)
    · have h1 : qlo * (qlo + 2) ≤ q2 ^ e2 * q3 ^ e3 := Nat.mul_le_mul (by omega) (by omega)
      have h2 : P1 * qlo * (qlo + 2) ≤ P1 * q2 ^ e2 * q3 ^ e3 := by
        calc P1 * qlo * (qlo + 2) = P1 * (qlo * (qlo + 2)) := by ring
          _ ≤ P1 * (q2 ^ e2 * q3 ^ e3) := Nat.mul_le_mul_left P1 h1
          _ = P1 * q2 ^ e2 * q3 ^ e3 := by ring
      omega
    · rw [if_neg hbig] at hchk
      by_cases hquad : S1 * qlo * (qlo + 2) ≤ 2 * P1 * (qlo - 1) * (qlo + 1)
      · have hab : 2 * (P1 * q2 ^ e2 * q3 ^ e3) < S1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by omega
        have hqab := q2_abundance_bound hS1_pos (by omega) hq3_lo hab
        have hlt_q := q2_lt_of_ab (by omega) hquad hqab
        omega
      · rw [if_neg hquad] at hchk
        rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
        by_cases hEq : q2 = qlo
        · subst hEq
          have hm3  : q2 % 3  ≠ 0 := prime_mod_ne_zero hq2P (by decide) (by omega)
          have hm5  : q2 % 5  ≠ 0 := prime_mod_ne_zero hq2P (by decide) (by omega)
          have hm7  : q2 % 7  ≠ 0 := prime_mod_ne_zero hq2P (by decide) (by omega)
          have hm11 : q2 % 11 ≠ 0 := prime_mod_ne_zero hq2P (by decide) (by omega)
          have hm13 : q2 % 13 ≠ 0 := prime_mod_ne_zero hq2P (by decide) (by omega)
          have hm17 : q2 % 17 ≠ 0 := prime_mod_ne_zero hq2P (by decide) (by omega)
          have hdef1 := hdef_e2 1 he2_pos
          have hsig1 : sigmaPE q2 1 = q2 + 1 := by simp [sigmaPE]; ring
          rw [hsig1, pow_one] at hdef1
          have hskip : ¬ (q2 % 3 == 0 || q2 % 5 == 0 || q2 % 7 == 0 || q2 % 11 == 0 ||
              q2 % 13 == 0 || q2 % 17 == 0 ||
              decide (2 * (P1 * q2) ≤ S1 * (q2 + 1))) = true := by
            simp [hm3, hm5, hm7, hm11, hm13, hm17, not_le.mpr hdef1]
          rw [if_neg hskip] at hok
          have hok' : checkE2Loop P1 S1 q2 5 (q2 ^ 1) (sigmaPE q2 1) = true := by
            simpa only [pow_one, hsig1] using hok
          exact checkE2Loop_sound (by omega) hq3_lo he3_pos hbad_S2 hlt hSN hdef_e2 hdef_q3
            5 1 he2_pos hok'
        · have hqlo2_odd : Odd (qlo + 2) := by
            rcases hqlo_odd with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩
          have hqlo2_le : qlo + 2 ≤ q2 := by
            rcases hqlo_odd with ⟨a, rfl⟩
            rcases hq2Odd with ⟨b, rfl⟩
            omega
          exact checkQ2Loop_sound hS1_pos hq2P hq2Odd hq3_lo he2_pos he3_pos hbad_S2 hlt hSN
            hdef_e2 hdef_q3 fuel (qlo + 2) hqlo2_odd (by omega) hqlo2_le hnext

private def checkE1Loop (P S q1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p1, s1 =>
    let P1 := P * p1
    let S1 := S * s1
    if BOUND ≤ P1 * (q1 + 2) * (q1 + 4) then true
    else if 2 * P1 ≤ S1 then true
    else
      let ok := if badMod S1 then true else checkQ2Loop P1 S1 750 (q1 + 2)
      ok && checkE1Loop P S q1 fuel (p1 * q1) (s1 + p1 * q1)

private lemma checkE1Loop_sound {P S q1 q2 q3 e1 e2 e3 : ℕ}
    (hS_pos : 0 < S) (hq1_193 : 193 ≤ q1) (hq1Odd : Odd q1)
    (hq2P : q2.Prime) (hq2Odd : Odd q2)
    (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (he2_pos : 1 ≤ e2) (he3_pos : 1 ≤ e3)
    (hbad_S1 : badMod (S * sigmaPE q1 e1) = false)
    (hbad_S2 : badMod (S * sigmaPE q1 e1 * sigmaPE q2 e2) = false)
    (hlt : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < BOUND)
    (hSN : S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
      2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + 30)
    (hdef_e1 : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k))
    (hdef_e2 : ∀ k ≤ e2, S * sigmaPE q1 e1 * sigmaPE q2 k < 2 * (P * q1 ^ e1 * q2 ^ k))
    (hdef_q3 : 2 ≤ e3 →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3)) :
    ∀ (fuel e : ℕ), e ≤ e1 →
      checkE1Loop P S q1 fuel (q1 ^ e) (sigmaPE q1 e) = true → False
  | 0, _, _, hchk => by simp [checkE1Loop] at hchk
  | fuel + 1, e, he, hchk => by
    unfold checkE1Loop at hchk
    dsimp only at hchk
    have hq2_pow_ge : q2 ≤ q2 ^ e2 := by
      calc q2 = q2 ^ 1 := (pow_one q2).symm
        _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
    have hq3_pow_ge : q3 ≤ q3 ^ e3 := by
      calc q3 = q3 ^ 1 := (pow_one q3).symm
        _ ≤ q3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_pos
    by_cases hbig : BOUND ≤ P * q1 ^ e * (q1 + 2) * (q1 + 4)
    · have h1 : q1 ^ e * (q1 + 2) * (q1 + 4) ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) (by omega)) (by omega)
      have h2 : P * q1 ^ e * (q1 + 2) * (q1 + 4) ≤ P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
        calc P * q1 ^ e * (q1 + 2) * (q1 + 4) = P * (q1 ^ e * (q1 + 2) * (q1 + 4)) := by ring
          _ ≤ P * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := Nat.mul_le_mul_left P h1
          _ = P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
      omega
    · rw [if_neg hbig] at hchk
      by_cases hab_p : 2 * (P * q1 ^ e) ≤ S * sigmaPE q1 e
      · have := hdef_e1 e he; omega
      · rw [if_neg hab_p] at hchk
        rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
        by_cases hEq : e = e1
        · subst hEq
          have hnb : ¬ badMod (S * sigmaPE q1 e) = true := by rw [hbad_S1]; decide
          rw [if_neg hnb] at hok
          have hS1_pos : 0 < S * sigmaPE q1 e := Nat.mul_pos hS_pos (sigmaPE_pos q1 e)
          have hq1_2_odd : Odd (q1 + 2) := by
            rcases hq1Odd with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩
          exact checkQ2Loop_sound hS1_pos hq2P hq2Odd hq3_lo he2_pos he3_pos hbad_S2 hlt hSN
            hdef_e2 hdef_q3 750 (q1 + 2) hq1_2_odd (by omega) hq2_lo hok
        · have hpow : q1 ^ e * q1 = q1 ^ (e + 1) := by ring
          have hsig : sigmaPE q1 e + q1 ^ (e + 1) = sigmaPE q1 (e + 1) := rfl
          rw [hpow, hsig] at hnext
          exact checkE1Loop_sound hS_pos hq1_193 hq1Odd hq2P hq2Odd hq2_lo hq3_lo he2_pos he3_pos
            hbad_S1 hbad_S2 hlt hSN hdef_e1 hdef_e2 hdef_q3 fuel (e + 1) (by omega) hnext

private def checkQ1Loop (P S : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q1 =>
    if BOUND ≤ P * q1 * (q1 + 2) * (q1 + 4) then true
    else if S * q1 * (q1 + 2) * (q1 + 4) ≤ 2 * P * (q1 - 1) * (q1 + 1) * (q1 + 3) then true
    else
      let ok :=
        if q1 % 3 == 0 || q1 % 5 == 0 || q1 % 7 == 0 || q1 % 11 == 0 ||
            q1 % 13 == 0 || q1 % 17 == 0 || 2 * (P * q1) ≤ S * (q1 + 1) then true
        else checkE1Loop P S q1 5 q1 (q1 + 1)
      ok && checkQ1Loop P S fuel (q1 + 2)

private lemma checkQ1Loop_sound {P S q1 q2 q3 e1 e2 e3 : ℕ}
    (hS_pos : 0 < S) (hq1P : q1.Prime) (hq1Odd : Odd q1)
    (hq2P : q2.Prime) (hq2Odd : Odd q2)
    (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (he1_pos : 1 ≤ e1) (he2_pos : 1 ≤ e2) (he3_pos : 1 ≤ e3)
    (hbad_S1 : badMod (S * sigmaPE q1 e1) = false)
    (hbad_S2 : badMod (S * sigmaPE q1 e1 * sigmaPE q2 e2) = false)
    (hlt : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < BOUND)
    (hSN : S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
      2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + 30)
    (hdef_e1 : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k))
    (hdef_e2 : ∀ k ≤ e2, S * sigmaPE q1 e1 * sigmaPE q2 k < 2 * (P * q1 ^ e1 * q2 ^ k))
    (hdef_q3 : 2 ≤ e3 →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3)) :
    ∀ (fuel qlo : ℕ), Odd qlo → 193 ≤ qlo → qlo ≤ q1 →
      checkQ1Loop P S fuel qlo = true → False
  | 0, _, _, _, _, hchk => by simp [checkQ1Loop] at hchk
  | fuel + 1, qlo, hqlo_odd, hqlo_193, hqlo_le, hchk => by
    unfold checkQ1Loop at hchk
    dsimp only at hchk
    have hq1_pow_ge : q1 ≤ q1 ^ e1 := by
      calc q1 = q1 ^ 1 := (pow_one q1).symm
        _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1_pos
    have hq2_pow_ge : q2 ≤ q2 ^ e2 := by
      calc q2 = q2 ^ 1 := (pow_one q2).symm
        _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
    have hq3_pow_ge : q3 ≤ q3 ^ e3 := by
      calc q3 = q3 ^ 1 := (pow_one q3).symm
        _ ≤ q3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_pos
    by_cases hbig : BOUND ≤ P * qlo * (qlo + 2) * (qlo + 4)
    · have h1 : qlo * (qlo + 2) * (qlo + 4) ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      have h2 : P * qlo * (qlo + 2) * (qlo + 4) ≤ P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
        calc P * qlo * (qlo + 2) * (qlo + 4) = P * (qlo * (qlo + 2) * (qlo + 4)) := by ring
          _ ≤ P * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := Nat.mul_le_mul_left P h1
          _ = P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
      omega
    · rw [if_neg hbig] at hchk
      by_cases hcub : S * qlo * (qlo + 2) * (qlo + 4) ≤ 2 * P * (qlo - 1) * (qlo + 1) * (qlo + 3)
      · have hab : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
            S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by omega
        have hqab := q1_3_abundance_bound hS_pos (by omega) hq2_lo hq3_lo hab
        have hlt_q := q1_3_lt_of_ab (by omega) hcub hqab
        omega
      · rw [if_neg hcub] at hchk
        rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
        by_cases hEq : q1 = qlo
        · subst hEq
          have hm3  : q1 % 3  ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hm5  : q1 % 5  ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hm7  : q1 % 7  ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hm11 : q1 % 11 ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hm13 : q1 % 13 ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hm17 : q1 % 17 ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hdef1 := hdef_e1 1 he1_pos
          have hsig1 : sigmaPE q1 1 = q1 + 1 := by simp [sigmaPE]; ring
          rw [hsig1, pow_one] at hdef1
          have hskip : ¬ (q1 % 3 == 0 || q1 % 5 == 0 || q1 % 7 == 0 || q1 % 11 == 0 ||
              q1 % 13 == 0 || q1 % 17 == 0 ||
              decide (2 * (P * q1) ≤ S * (q1 + 1))) = true := by
            simp [hm3, hm5, hm7, hm11, hm13, hm17, not_le.mpr hdef1]
          rw [if_neg hskip] at hok
          have hok' : checkE1Loop P S q1 5 (q1 ^ 1) (sigmaPE q1 1) = true := by
            simpa only [pow_one, hsig1] using hok
          exact checkE1Loop_sound hS_pos hqlo_193 hq1Odd hq2P hq2Odd hq2_lo hq3_lo he2_pos he3_pos
            hbad_S1 hbad_S2 hlt hSN hdef_e1 hdef_e2 hdef_q3 5 1 he1_pos hok'
        · have hqlo2_odd : Odd (qlo + 2) := by
            rcases hqlo_odd with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩
          have hqlo2_le : qlo + 2 ≤ q1 := by
            rcases hqlo_odd with ⟨a, rfl⟩
            rcases hq1Odd with ⟨b, rfl⟩
            omega
          exact checkQ1Loop_sound hS_pos hq1P hq1Odd hq2P hq2Odd hq2_lo hq3_lo
            he1_pos he2_pos he3_pos hbad_S1 hbad_S2 hlt hSN hdef_e1 hdef_e2 hdef_q3
            fuel (qlo + 2) hqlo2_odd (by omega) hqlo2_le hnext

private def checkLeaf (P S : ℕ) : Bool :=
  if badMod S then true
  else if BOUND ≤ P * 193 * 197 * 199 then true
  else if 2 * P ≤ S then true
  else checkQ1Loop P S 160 193

private lemma checkLeaf_sound {P S q1 q2 q3 e1 e2 e3 : ℕ}
    (hS_pos : 0 < S) (hq1P : q1.Prime) (hq1Odd : Odd q1)
    (hq2P : q2.Prime) (hq2Odd : Odd q2)
    (hq1_193 : 193 ≤ q1) (hq2_197 : 197 ≤ q2) (hq3_199 : 199 ≤ q3)
    (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (he1_pos : 1 ≤ e1) (he2_pos : 1 ≤ e2) (he3_pos : 1 ≤ e3)
    (hbad_P : badMod S = false)
    (hbad_S1 : badMod (S * sigmaPE q1 e1) = false)
    (hbad_S2 : badMod (S * sigmaPE q1 e1 * sigmaPE q2 e2) = false)
    (hlt : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < BOUND)
    (hSN : S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
      2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + 30)
    (hdef_P : S < 2 * P)
    (hdef_e1 : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k))
    (hdef_e2 : ∀ k ≤ e2, S * sigmaPE q1 e1 * sigmaPE q2 k < 2 * (P * q1 ^ e1 * q2 ^ k))
    (hdef_q3 : 2 ≤ e3 →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3))
    (hchk : checkLeaf P S = true) : False := by
  unfold checkLeaf at hchk
  have hnb : ¬ badMod S = true := by rw [hbad_P]; decide
  rw [if_neg hnb] at hchk
  have hq1_pow_ge : q1 ≤ q1 ^ e1 := by
    calc q1 = q1 ^ 1 := (pow_one q1).symm
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1_pos
  have hq2_pow_ge : q2 ≤ q2 ^ e2 := by
    calc q2 = q2 ^ 1 := (pow_one q2).symm
      _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
  have hq3_pow_ge : q3 ≤ q3 ^ e3 := by
    calc q3 = q3 ^ 1 := (pow_one q3).symm
      _ ≤ q3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_pos
  by_cases hbig : BOUND ≤ P * 193 * 197 * 199
  · have h1 : 193 * 197 * 199 ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : P * 193 * 197 * 199 ≤ P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
      calc P * 193 * 197 * 199 = P * (193 * 197 * 199) := by ring
        _ ≤ P * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := Nat.mul_le_mul_left P h1
        _ = P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    omega
  · rw [if_neg hbig] at hchk
    by_cases hab_P : 2 * P ≤ S
    · omega
    · rw [if_neg hab_P] at hchk
      exact checkQ1Loop_sound hS_pos hq1P hq1Odd hq2P hq2Odd hq2_lo hq3_lo
        he1_pos he2_pos he3_pos hbad_S1 hbad_S2 hlt hSN hdef_e1 hdef_e2 hdef_q3
        160 193 (by decide) (le_refl 193) hq1_193 hchk

private def checkExpFor (p remMin : ℕ) (cont : ℕ → ℕ → Bool) (P S : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pp, sp =>
    if BOUND ≤ P * pp * remMin then true
    else
      let ok := if badMod (S * sp) then true else cont (P * pp) (S * sp)
      ok && checkExpFor p remMin cont P S fuel (pp * p) (sp + pp * p)

private lemma checkExpFor_sound {p remMin : ℕ} {cont : ℕ → ℕ → Bool} {P S remProd e_target : ℕ}
    (hp : 2 ≤ p) (hrem : remMin ≤ remProd)
    (hlt : P * p ^ e_target * remProd < BOUND)
    (hbad : badMod (S * sigmaPE p e_target) = false) :
    ∀ (fuel e : ℕ), e ≤ e_target →
      checkExpFor p remMin cont P S fuel (p ^ e) (sigmaPE p e) = true →
      cont (P * p ^ e_target) (S * sigmaPE p e_target) = true
  | 0, _, _, hchk => by simp [checkExpFor] at hchk
  | fuel + 1, e, he, hchk => by
    unfold checkExpFor at hchk
    dsimp only at hchk
    by_cases hbig : BOUND ≤ P * p ^ e * remMin
    · have h1 : p ^ e * remMin ≤ p ^ e_target * remProd :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) hrem
      have h2 : P * p ^ e * remMin ≤ P * p ^ e_target * remProd := by
        calc P * p ^ e * remMin = P * (p ^ e * remMin) := by ring
          _ ≤ P * (p ^ e_target * remProd) := Nat.mul_le_mul_left P h1
          _ = P * p ^ e_target * remProd := by ring
      omega
    · rw [if_neg hbig] at hchk
      rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
      by_cases hEq : e = e_target
      · subst hEq
        have hnb : ¬ badMod (S * sigmaPE p e) = true := by rw [hbad]; decide
        rw [if_neg hnb] at hok
        exact hok
      · have hpow : p ^ e * p = p ^ (e + 1) := by ring
        have hsig : sigmaPE p e + p ^ (e + 1) = sigmaPE p (e + 1) := rfl
        rw [hpow, hsig] at hnext
        exact checkExpFor_sound hp hrem hlt hbad fuel (e + 1) (by omega) hnext

private def check79 (P S : ℕ) : Bool := checkExpFor 79 (193 * 197 * 199) checkLeaf P S 6 79 80
private def check31 (P S : ℕ) : Bool := checkExpFor 31 (79 * 193 * 197 * 199) check79 P S 6 31 32
private def check23 (P S : ℕ) : Bool := checkExpFor 23 (31 * 79 * 193 * 197 * 199) check31 P S 6 23 24

private lemma chk_1_1 : check31 (195 * 19 ^ 1 * 23 ^ 1) (336 * sigmaPE 19 1 * sigmaPE 23 1) = true := by
  decide +kernel

private lemma chk_1_ge2 :
    checkExpFor 23 (31 * 79 * 193 * 197 * 199) check31
      (195 * 19 ^ 1) (336 * sigmaPE 19 1) 5 (23 ^ 2) (sigmaPE 23 2) = true := by
  decide +kernel

private lemma chk_2_1_1 :
    check79 (195 * 19 ^ 2 * 23 ^ 1 * 31 ^ 1)
      (336 * sigmaPE 19 2 * sigmaPE 23 1 * sigmaPE 31 1) = true := by
  decide +kernel

private lemma chk_2_1_ge2 :
    checkExpFor 31 (79 * 193 * 197 * 199) check79
      (195 * 19 ^ 2 * 23 ^ 1) (336 * sigmaPE 19 2 * sigmaPE 23 1) 5 (31 ^ 2) (sigmaPE 31 2) = true := by
  decide +kernel

private lemma chk_2_ge2 :
    checkExpFor 23 (31 * 79 * 193 * 197 * 199) check31
      (195 * 19 ^ 2) (336 * sigmaPE 19 2) 5 (23 ^ 2) (sigmaPE 23 2) = true := by
  decide +kernel

private lemma chk_3 : check23 (195 * 19 ^ 3) (336 * sigmaPE 19 3) = true := by
  decide +kernel

private lemma chk_ge4 :
    checkExpFor 19 (23 * 31 * 79 * 193 * 197 * 199) check23
      195 336 4 (19 ^ 4) (sigmaPE 19 4) = true := by
  decide +kernel

private lemma checkLeaf_of_exps {e19 e23 e31 e79 q1 e1 q2 e2 q3 e3 : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he79 : 1 ≤ e79)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1 : 193 ≤ q1) (hq2 : 197 ≤ q2) (hq3 : 199 ≤ q3)
    (hlt : 195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 *
      q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < BOUND)
    (hb19 : badMod (336 * sigmaPE 19 e19) = false)
    (hb23 : badMod (336 * sigmaPE 19 e19 * sigmaPE 23 e23) = false)
    (hb31 : badMod (336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31) = false)
    (hb79 : badMod (336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 *
      sigmaPE 79 e79) = false) :
    checkLeaf (195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79)
      (336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79) = true := by
  have h23_ge : 23 ≤ 23 ^ e23 := by
    calc 23 = 23 ^ 1 := by norm_num
      _ ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23
  have h31_ge : 31 ≤ 31 ^ e31 := by
    calc 31 = 31 ^ 1 := by norm_num
      _ ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) he31
  have h79_ge : 79 ≤ 79 ^ e79 := by
    calc 79 = 79 ^ 1 := by norm_num
      _ ≤ 79 ^ e79 := Nat.pow_le_pow_right (by decide) he79
  have hq1_ge : 193 ≤ q1 ^ e1 := by
    calc 193 ≤ q1 := hq1
      _ = q1 ^ 1 := (pow_one q1).symm
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1
  have hq2_ge : 197 ≤ q2 ^ e2 := by
    calc 197 ≤ q2 := hq2
      _ = q2 ^ 1 := (pow_one q2).symm
      _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2
  have hq3_ge : 199 ≤ q3 ^ e3 := by
    calc 199 ≤ q3 := hq3
      _ = q3 ^ 1 := (pow_one q3).symm
      _ ≤ q3 ^ e3 := Nat.pow_le_pow_right (by omega) he3
  have hrem79 : 193 * 197 * 199 ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul (Nat.mul_le_mul hq1_ge hq2_ge) hq3_ge
  have hrem31 : 79 * 193 * 197 * 199 ≤ 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h79_ge hq1_ge) hq2_ge) hq3_ge
  have hrem23 : 31 * 79 * 193 * 197 * 199 ≤ 31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h31_ge h79_ge) hq1_ge) hq2_ge)
      hq3_ge
  have hrem19 : 23 * 31 * 79 * 193 * 197 * 199 ≤
      23 ^ e23 * 31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h23_ge h31_ge)
      h79_ge) hq1_ge) hq2_ge) hq3_ge
  have hlt19 : 195 * 19 ^ e19 * (23 ^ e23 * 31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
      BOUND := by
    have : 195 * 19 ^ e19 * (23 ^ e23 * 31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    omega
  have hlt23 : (195 * 19 ^ e19) * 23 ^ e23 *
      (31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) < BOUND := by
    have : (195 * 19 ^ e19) * 23 ^ e23 * (31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    omega
  have hlt31 : (195 * 19 ^ e19 * 23 ^ e23) * 31 ^ e31 *
      (79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) < BOUND := by
    have : (195 * 19 ^ e19 * 23 ^ e23) * 31 ^ e31 * (79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    omega
  have hlt79 : (195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31) * 79 ^ e79 *
      (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) < BOUND := by
    have : (195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31) * 79 ^ e79 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    omega
  have h79 : check79 (195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31)
      (336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31) = true := by
    by_cases h1 : e19 = 1
    · subst h1
      have h31 : check31 (195 * 19 ^ 1 * 23 ^ e23) (336 * sigmaPE 19 1 * sigmaPE 23 e23) = true := by
        by_cases h23_1 : e23 = 1
        · subst h23_1; exact chk_1_1
        · exact checkExpFor_sound (p := 23) (by decide) hrem23 hlt23 hb23 5 2 (by omega) chk_1_ge2
      exact checkExpFor_sound (p := 31) (by decide) hrem31 hlt31 hb31 6 1 he31 h31
    · by_cases h2 : e19 = 2
      · subst h2
        by_cases h23_1 : e23 = 1
        · subst h23_1
          by_cases h31_1 : e31 = 1
          · subst h31_1; exact chk_2_1_1
          · exact checkExpFor_sound (p := 31) (by decide) hrem31 hlt31 hb31 5 2 (by omega)
              chk_2_1_ge2
        · have h31 : check31 (195 * 19 ^ 2 * 23 ^ e23)
              (336 * sigmaPE 19 2 * sigmaPE 23 e23) = true :=
            checkExpFor_sound (p := 23) (by decide) hrem23 hlt23 hb23 5 2 (by omega) chk_2_ge2
          exact checkExpFor_sound (p := 31) (by decide) hrem31 hlt31 hb31 6 1 he31 h31
      · have h23 : check23 (195 * 19 ^ e19) (336 * sigmaPE 19 e19) = true := by
          by_cases h3 : e19 = 3
          · subst h3; exact chk_3
          · exact checkExpFor_sound (p := 19) (by decide) hrem19 hlt19 hb19 4 4 (by omega) chk_ge4
        have h31 := checkExpFor_sound (p := 23) (by decide) hrem23 hlt23 hb23 6 1 he23 h23
        exact checkExpFor_sound (p := 31) (by decide) hrem31 hlt31 hb31 6 1 he31 h31
  exact checkExpFor_sound (p := 79) (by decide) hrem79 hlt79 hb79 6 1 he79 h79

/- ### Part 5: Small-excess closure and main theorem -/

private lemma pair_close_weird {n u v : ℕ} (hn_pos : 0 < n) (hW : n.Weird)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hne : u ≠ v) (hu : u ∣ n) (hv : v ∣ n) (hu_lt : u < n) (hv_lt : v < n)
    (hsum : (∑ d ∈ n.divisors, d) - 2 * n = u + v) : False := by
  have hsub : ({u, v} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    rw [Nat.mem_properDivisors]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨hu, hu_lt⟩
    · rw [Finset.mem_singleton] at hx'; subst hx'
      exact ⟨hv, hv_lt⟩
  have hT_sum : ∑ x ∈ ({u, v} : Finset ℕ), x = (∑ d ∈ n.divisors, d) - 2 * n := by
    rw [Finset.sum_pair hne, hsum]
  exact hW.2 (pseudoperfect_of_excess_sum hn_pos hab {u, v} hsub hT_sum)

private lemma close_delta30 {e19 e23 e31 e79 q1 e1 q2 e2 q3 e3 n SN : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he79 : 1 ≤ e79)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1_193 : 193 ≤ q1) (hq2_197 : 197 ≤ q2) (hq3_199 : 199 ≤ q3)
    (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hq1P : q1.Prime) (hq2P : q2.Prime) (hq3P : q3.Prime)
    (hq1Odd : Odd q1) (hq2Odd : Odd q2)
    (hP_pos : 0 < 195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79)
    (hS_pos : 0 < 336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79)
    (hn_eq : n = 195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 *
      q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (hSN_eq : SN = 336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3)
    (hsig_P : ∑ d ∈ (195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79).divisors, d =
      336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79)
    (hcop_P_q : ∀ {q : ℕ}, q.Prime → 79 < q →
      (195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79).Coprime q)
    (hn_lt : n < BOUND) (hab : 2 * n < SN) (h30 : SN - 2 * n = 30)
    (hD : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  set P := 195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79
  set S := 336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79
  have hSN_30_n : SN = 2 * n + 30 :=
    calc SN = 30 + 2 * n := (Nat.sub_eq_iff_eq_add (le_of_lt hab)).mp h30
      _ = 2 * n + 30 := Nat.add_comm _ _
  have hSN_30 : S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
      2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + 30 := by
    calc S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 = SN := hSN_eq.symm
      _ = 2 * n + 30 := hSN_30_n
      _ = 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + 30 := by rw [hn_eq]
  have h13_n : 13 ∣ n := by
    rw [hn_eq]; dsimp only [P]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (by decide : 13 ∣ 195) _) _) _) _) _) _) _
  have h19_n : 19 ∣ n := by
    rw [hn_eq]; dsimp only [P]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_pow_self 19 (Nat.ne_of_gt he19)) _) _) _) _) _) _) _
  have h23_n : 23 ∣ n := by
    rw [hn_eq]; dsimp only [P]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 23 (Nat.ne_of_gt he23)) _)
        _) _) _) _) _
  have h31_n : 31 ∣ n := by
    rw [hn_eq]; dsimp only [P]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 31 (Nat.ne_of_gt he31)) _) _) _) _) _
  have h79_n : 79 ∣ n := by
    rw [hn_eq]; dsimp only [P]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 79 (Nat.ne_of_gt he79)) _) _) _) _
  have hq1_pow_ge : 193 ≤ q1 ^ e1 := by
    calc 193 ≤ q1 := hq1_193
      _ = q1 ^ 1 := (pow_one q1).symm
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_right hq1P.pos he1
  have hq2_pow_ge : 197 ≤ q2 ^ e2 := by
    calc 197 ≤ q2 := hq2_197
      _ = q2 ^ 1 := (pow_one q2).symm
      _ ≤ q2 ^ e2 := Nat.pow_le_pow_right hq2P.pos he2
  have hq3_pow_ge : 199 ≤ q3 ^ e3 := by
    calc 199 ≤ q3 := hq3_199
      _ = q3 ^ 1 := (pow_one q3).symm
      _ ≤ q3 ^ e3 := Nat.pow_le_pow_right hq3P.pos he3
  have h79_lt_q1 : 79 < q1 := lt_of_lt_of_le (by decide : 79 < 193) hq1_193
  have h79_lt_q2 : 79 < q2 := lt_of_lt_of_le (by decide : 79 < 197) hq2_197
  have h79_lt_q3 : 79 < q3 := lt_of_lt_of_le (by decide : 79 < 199) hq3_199
  have hq1_lt_q2 : q1 < q2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hq2_lo
  have hq2_lt_q3 : q2 < q3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hq3_lo
  have hq1_lt_q3 : q1 < q3 := lt_trans hq1_lt_q2 hq2_lt_q3
  have hdef_P : S < 2 * P := by
    have hsplit : n = P * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by rw [hn_eq]; ring
    have hk_gt1 : 1 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
      lt_of_lt_of_le (by decide : 1 < 193 * 197 * 199)
        (Nat.mul_le_mul (Nat.mul_le_mul hq1_pow_ge hq2_pow_ge) hq3_pow_ge)
    exact def_of_mul_factor _ hP_pos hk_gt1 hsplit hsig_P hD
  have hdef_e1 : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k) := by
    intro k hk
    have hsplit : n = (P * q1 ^ k) * (q1 ^ (e1 - k) * q2 ^ e2 * q3 ^ e3) := by
      rw [hn_eq]
      have hq1s : q1 ^ e1 = q1 ^ k * q1 ^ (e1 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hq1s]; ring
    have hd_pos : 0 < P * q1 ^ k :=
      Nat.mul_pos hP_pos (Nat.pos_of_ne_zero (pow_ne_zero _ hq1P.ne_zero))
    have hk_gt1 : 1 < q1 ^ (e1 - k) * q2 ^ e2 * q3 ^ e3 :=
      lt_of_lt_of_le (by decide : 1 < 1 * 197 * 199)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pos_of_ne_zero (pow_ne_zero _ hq1P.ne_zero))
          hq2_pow_ge) hq3_pow_ge)
    have hsig_k : ∑ x ∈ (P * q1 ^ k).divisors, x = S * sigmaPE q1 k := by
      rw [sum_divisors_mul_coprime ((hcop_P_q hq1P h79_lt_q1).pow_right k), hsig_P,
        sum_divisors_prime_pow hq1P]
    exact def_of_mul_factor _ hd_pos hk_gt1 hsplit hsig_k hD
  have hdef_e2 : ∀ k ≤ e2, S * sigmaPE q1 e1 * sigmaPE q2 k < 2 * (P * q1 ^ e1 * q2 ^ k) := by
    intro k hk
    have hsplit : n = (P * q1 ^ e1 * q2 ^ k) * (q2 ^ (e2 - k) * q3 ^ e3) := by
      rw [hn_eq]
      have hq2s : q2 ^ e2 = q2 ^ k * q2 ^ (e2 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hq2s]; ring
    have hd_pos : 0 < P * q1 ^ e1 * q2 ^ k :=
      Nat.mul_pos (Nat.mul_pos hP_pos (Nat.pos_of_ne_zero (pow_ne_zero _ hq1P.ne_zero)))
        (Nat.pos_of_ne_zero (pow_ne_zero _ hq2P.ne_zero))
    have hk_gt1 : 1 < q2 ^ (e2 - k) * q3 ^ e3 :=
      lt_of_lt_of_le (by decide : 1 < 1 * 199)
        (Nat.mul_le_mul (Nat.pos_of_ne_zero (pow_ne_zero _ hq2P.ne_zero)) hq3_pow_ge)
    have hsig_k : ∑ x ∈ (P * q1 ^ e1 * q2 ^ k).divisors, x = S * sigmaPE q1 e1 * sigmaPE q2 k := by
      have hc1 : P.Coprime (q1 ^ e1) := (hcop_P_q hq1P h79_lt_q1).pow_right e1
      have hc2 : (P * q1 ^ e1).Coprime (q2 ^ k) :=
        ((hcop_P_q hq2P h79_lt_q2).mul_left
          ((prime_coprime_of_lt hq1P hq2P hq1_lt_q2).pow_left e1)).pow_right k
      rw [sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1, hsig_P,
        sum_divisors_prime_pow hq1P, sum_divisors_prime_pow hq2P]
    exact def_of_mul_factor _ hd_pos hk_gt1 hsplit hsig_k hD
  have hdef_q3 : 2 ≤ e3 →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3) := by
    intro he3_ge2
    have hsplit : n = (P * q1 ^ e1 * q2 ^ e2 * q3) * q3 ^ (e3 - 1) := by
      rw [hn_eq]
      have hq3s : q3 ^ e3 = q3 * q3 ^ (e3 - 1) := by
        conv_lhs => rw [(Nat.add_sub_of_le he3).symm, pow_add, pow_one]
      rw [hq3s]; ring
    have hd_pos : 0 < P * q1 ^ e1 * q2 ^ e2 * q3 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hP_pos
        (Nat.pos_of_ne_zero (pow_ne_zero _ hq1P.ne_zero)))
        (Nat.pos_of_ne_zero (pow_ne_zero _ hq2P.ne_zero))) hq3P.pos
    have hk_gt1 : 1 < q3 ^ (e3 - 1) := by
      have hge1 : 1 ≤ e3 - 1 := Nat.le_sub_of_add_le he3_ge2
      exact lt_of_lt_of_le (lt_of_lt_of_le (by decide : 1 < 199) hq3_199)
        (calc q3 = q3 ^ 1 := (pow_one q3).symm
          _ ≤ q3 ^ (e3 - 1) := Nat.pow_le_pow_right hq3P.pos hge1)
    have hsig_q3 : ∑ x ∈ (P * q1 ^ e1 * q2 ^ e2 * q3).divisors, x =
        S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) := by
      have hc1 : P.Coprime (q1 ^ e1) := (hcop_P_q hq1P h79_lt_q1).pow_right e1
      have hc2 : (P * q1 ^ e1).Coprime (q2 ^ e2) :=
        ((hcop_P_q hq2P h79_lt_q2).mul_left
          ((prime_coprime_of_lt hq1P hq2P hq1_lt_q2).pow_left e1)).pow_right e2
      have hc3 : (P * q1 ^ e1 * q2 ^ e2).Coprime q3 :=
        ((hcop_P_q hq3P h79_lt_q3).mul_left
          ((prime_coprime_of_lt hq1P hq3P hq1_lt_q3).pow_left e1)).mul_left
          ((prime_coprime_of_lt hq2P hq3P hq2_lt_q3).pow_left e2)
      rw [sum_divisors_mul_coprime hc3, sum_divisors_mul_coprime hc2,
        sum_divisors_mul_coprime hc1, hsig_P,
        sum_divisors_prime_pow hq1P, sum_divisors_prime_pow hq2P]
      have hsq3 : ∑ d ∈ q3.divisors, d = q3 + 1 := by
        have h := sum_divisors_prime_pow hq3P 1
        simpa [sigmaPE, add_comm] using h
      rw [hsq3]
    exact def_of_mul_factor _ hd_pos hk_gt1 hsplit hsig_q3 hD
  have hb19 : badMod (336 * sigmaPE 19 e19) = false :=
    badMod_false h13_n h19_n h23_n h31_n h79_n
      (by rw [hSN_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
      hSN_30_n
  have hb23 : badMod (336 * sigmaPE 19 e19 * sigmaPE 23 e23) = false :=
    badMod_false h13_n h19_n h23_n h31_n h79_n
      (by rw [hSN_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
      hSN_30_n
  have hb31 : badMod (336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31) = false :=
    badMod_false h13_n h19_n h23_n h31_n h79_n
      (by rw [hSN_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
      hSN_30_n
  have hb79 : badMod S = false :=
    badMod_false h13_n h19_n h23_n h31_n h79_n
      (by rw [hSN_eq]; dsimp only [S]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
      hSN_30_n
  have hbS1 : badMod (S * sigmaPE q1 e1) = false :=
    badMod_false h13_n h19_n h23_n h31_n h79_n
      (by rw [hSN_eq]; dsimp only [S]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_refl _) _) _)
      hSN_30_n
  have hbS2 : badMod (S * sigmaPE q1 e1 * sigmaPE q2 e2) = false :=
    badMod_false h13_n h19_n h23_n h31_n h79_n
      (by rw [hSN_eq]; dsimp only [S]; exact dvd_mul_of_dvd_left (dvd_refl _) _)
      hSN_30_n
  have hleaf := checkLeaf_of_exps he19 he23 he31 he79 he1 he2 he3 hq1_193 hq2_197 hq3_199
    (hn_eq ▸ hn_lt) hb19 hb23 hb31 hb79
  exact checkLeaf_sound hS_pos hq1P hq1Odd hq2P hq2Odd hq1_193 hq2_197 hq3_199 hq2_lo hq3_lo
    he1 he2 he3 hb79 hbS1 hbS2 (hn_eq ▸ hn_lt) hSN_30 hdef_P hdef_e1 hdef_e2 hdef_q3 hleaf

private lemma h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _
  dsimp only
  intro hn_lt_pow hW hD
  -- Unpack 7 fixed slots: (3,1,true),(5,1,true),(13,1,true),(19,1,false),(23,1,false),(31,1,false),(79,1,false)
  rcases xs with _ | ⟨⟨p3, e3⟩, xs1⟩; · simp at hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hp3_eq, _, he3_eq⟩, hxs1⟩
  dsimp only at hp3_eq he3_eq; subst hp3_eq; have he3_1 : e3 = 1 := (he3_eq rfl).symm; subst he3_1
  rcases xs1 with _ | ⟨⟨p5, e5⟩, xs2⟩; · simp at hxs1
  rcases List.forall₂_cons.mp hxs1 with ⟨⟨_, hp5_eq, _, he5_eq⟩, hxs2⟩
  dsimp only at hp5_eq he5_eq; subst hp5_eq; have he5_1 : e5 = 1 := (he5_eq rfl).symm; subst he5_1
  rcases xs2 with _ | ⟨⟨p13, e13⟩, xs3⟩; · simp at hxs2
  rcases List.forall₂_cons.mp hxs2 with ⟨⟨_, hp13_eq, _, he13_eq⟩, hxs3⟩
  dsimp only at hp13_eq he13_eq; subst hp13_eq; have he13_1 : e13 = 1 := (he13_eq rfl).symm; subst he13_1
  rcases xs3 with _ | ⟨⟨p19, e19⟩, xs4⟩; · simp at hxs3
  rcases List.forall₂_cons.mp hxs3 with ⟨⟨_, hp19_eq, he19_ge, _⟩, hxs4⟩
  dsimp only at hp19_eq he19_ge; subst hp19_eq
  rcases xs4 with _ | ⟨⟨p23, e23⟩, xs5⟩; · simp at hxs4
  rcases List.forall₂_cons.mp hxs4 with ⟨⟨_, hp23_eq, he23_ge, _⟩, hxs5⟩
  dsimp only at hp23_eq he23_ge; subst hp23_eq
  rcases xs5 with _ | ⟨⟨p31, e31⟩, xs6⟩; · simp at hxs5
  rcases List.forall₂_cons.mp hxs5 with ⟨⟨_, hp31_eq, he31_ge, _⟩, hxs6⟩
  dsimp only at hp31_eq he31_ge; subst hp31_eq
  rcases xs6 with _ | ⟨⟨p79, e79⟩, xs7⟩; · simp at hxs6
  rcases List.forall₂_cons.mp hxs6 with ⟨⟨_, hp79_eq, he79_ge, _⟩, hxs7⟩
  dsimp only at hp79_eq he79_ge; subst hp79_eq
  rcases xs7 with _ | ⟨_, _⟩; swap; · simp at hxs7
  -- Unpack 3 tail primes
  rcases ys with _ | ⟨⟨q1, e1⟩, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨⟨q2, e2⟩, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨⟨q3, e3⟩, ys3⟩; · simp at hys_len
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hys_len
  dsimp only [List.foldr] at hys_fold
  rcases hys_fold with
    ⟨hq1_193, _, hq1P, hq1Odd, he1_pos,
     hq2_lo, _, hq2P, hq2Odd, he2_pos,
     hq3_lo, _, hq3P, hq3Odd, he3_pos, _⟩
  -- Composite cutoff exclusion: 195 = 3*65, 196 even
  have hq2_197 : 197 ≤ q2 := by
    by_contra hlt
    have : q2 = 195 ∨ q2 = 196 := by omega
    rcases this with rfl | rfl <;> exact absurd hq2P (by norm_num)
  have hq3_199 : 199 ≤ q3 := by omega
  -- Express n and σ(n)
  set n := (List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
    ([(3, 1), (5, 1), (13, 1), (19, e19), (23, e23), (31, e31), (79, e79)] ++
     [(q1, e1), (q2, e2), (q3, e3)])).prod
  have hn_lt : n < BOUND := hn_lt_pow
  have hP3  : Nat.Prime 3  := by decide
  have hP5  : Nat.Prime 5  := by decide
  have hP13 : Nat.Prime 13 := by decide
  have hP19 : Nat.Prime 19 := by decide
  have hP23 : Nat.Prime 23 := by decide
  have hP31 : Nat.Prime 31 := by decide
  have hP79 : Nat.Prime 79 := by decide
  have hsig_195 : ∑ d ∈ (195 : ℕ).divisors, d = 336 := by decide
  have hcop_195_p : ∀ {p : ℕ}, p.Prime → 13 < p → (195 : ℕ).Coprime p := fun hp hgt => by
    have h195 : (195 : ℕ) = 3 * 5 * 13 := by norm_num
    rw [h195]
    exact ((prime_coprime_of_lt hP3 hp (by omega)).mul_left
      (prime_coprime_of_lt hP5 hp (by omega))).mul_left
      (prime_coprime_of_lt hP13 hp (by omega))
  set P := 195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79
  have hn_eq : n = P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    dsimp only [n, P]; simp [List.prod_cons]; ring
  set S := 336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79
  have hsig_P : ∑ d ∈ P.divisors, d = S := by
    dsimp only [P, S]
    have c1 : (195 : ℕ).Coprime (19 ^ e19) := (hcop_195_p hP19 (by decide)).pow_right e19
    have c2 : (195 * 19 ^ e19).Coprime (23 ^ e23) :=
      ((hcop_195_p hP23 (by decide)).mul_left
        ((prime_coprime_of_lt hP19 hP23 (by decide)).pow_left e19)).pow_right e23
    have c3 : (195 * 19 ^ e19 * 23 ^ e23).Coprime (31 ^ e31) :=
      (((hcop_195_p hP31 (by decide)).mul_left
        ((prime_coprime_of_lt hP19 hP31 (by decide)).pow_left e19)).mul_left
        ((prime_coprime_of_lt hP23 hP31 (by decide)).pow_left e23)).pow_right e31
    have c4 : (195 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31).Coprime (79 ^ e79) :=
      ((((hcop_195_p hP79 (by decide)).mul_left
        ((prime_coprime_of_lt hP19 hP79 (by decide)).pow_left e19)).mul_left
        ((prime_coprime_of_lt hP23 hP79 (by decide)).pow_left e23)).mul_left
        ((prime_coprime_of_lt hP31 hP79 (by decide)).pow_left e31)).pow_right e79
    rw [sum_divisors_mul_coprime c4, sum_divisors_mul_coprime c3,
      sum_divisors_mul_coprime c2, sum_divisors_mul_coprime c1, hsig_195,
      sum_divisors_prime_pow hP19, sum_divisors_prime_pow hP23,
      sum_divisors_prime_pow hP31, sum_divisors_prime_pow hP79]
  have hcop_P_q : ∀ {q : ℕ}, q.Prime → 79 < q → P.Coprime q := by
    intro q hq hgt
    dsimp only [P]
    exact ((((hcop_195_p hq (by omega)).mul_left
      ((prime_coprime_of_lt hP19 hq (by omega)).pow_left e19)).mul_left
      ((prime_coprime_of_lt hP23 hq (by omega)).pow_left e23)).mul_left
      ((prime_coprime_of_lt hP31 hq (by omega)).pow_left e31)).mul_left
      ((prime_coprime_of_lt hP79 hq (by omega)).pow_left e79)
  set SN := ∑ d ∈ n.divisors, d
  have hSN_P : SN = S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    dsimp only [SN]
    rw [hn_eq]
    have hc1 : P.Coprime (q1 ^ e1) := (hcop_P_q hq1P (by omega)).pow_right e1
    have hc2 : (P * q1 ^ e1).Coprime (q2 ^ e2) :=
      ((hcop_P_q hq2P (by omega)).mul_left
        ((prime_coprime_of_lt hq1P hq2P (by omega)).pow_left e1)).pow_right e2
    have hc3 : (P * q1 ^ e1 * q2 ^ e2).Coprime (q3 ^ e3) :=
      (((hcop_P_q hq3P (by omega)).mul_left
        ((prime_coprime_of_lt hq1P hq3P (by omega)).pow_left e1)).mul_left
        ((prime_coprime_of_lt hq2P hq3P (by omega)).pow_left e2)).pow_right e3
    rw [sum_divisors_mul_coprime hc3, sum_divisors_mul_coprime hc2,
      sum_divisors_mul_coprime hc1, hsig_P,
      sum_divisors_prime_pow hq1P, sum_divisors_prime_pow hq2P, sum_divisors_prime_pow hq3P]
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hS_pos : 0 < S := by
    dsimp only [S]
    have := sigmaPE_pos 19 e19; have := sigmaPE_pos 23 e23
    have := sigmaPE_pos 31 e31; have := sigmaPE_pos 79 e79
    positivity
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hP_pos
      (Nat.pos_of_ne_zero (pow_ne_zero _ hq1P.ne_zero)))
      (Nat.pos_of_ne_zero (pow_ne_zero _ hq2P.ne_zero)))
      (Nat.pos_of_ne_zero (pow_ne_zero _ hq3P.ne_zero))
  have hab : 2 * n < SN := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := hW.1
    have h2 : SN = n + ∑ d ∈ n.properDivisors, d := by
      dsimp only [SN]
      rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
    omega
  -- Uniform abundancy ceiling: 10 * SN < 21 * n
  have h10_SN : 10 * SN < 21 * n := by
    have b19 : 18 * sigmaPE 19 e19 < 19 * 19 ^ e19 := sigmaPE_lt_mul 19 e19 (by decide)
    have b23 : 22 * sigmaPE 23 e23 < 23 * 23 ^ e23 := sigmaPE_lt_mul 23 e23 (by decide)
    have b31 : 30 * sigmaPE 31 e31 < 31 * 31 ^ e31 := sigmaPE_lt_mul 31 e31 (by decide)
    have b79 : 78 * sigmaPE 79 e79 < 79 * 79 ^ e79 := sigmaPE_lt_mul 79 e79 (by decide)
    have bq1 : 192 * sigmaPE q1 e1 < 193 * q1 ^ e1 :=
      sigmaPE_lt_mul_of_le (q := 193) (r := q1) (e := e1) (by decide) hq1_193
    have bq2 : 196 * sigmaPE q2 e2 < 197 * q2 ^ e2 :=
      sigmaPE_lt_mul_of_le (q := 197) (r := q2) (e := e2) (by decide) hq2_197
    have bq3 : 198 * sigmaPE q3 e3 < 199 * q3 ^ e3 :=
      sigmaPE_lt_mul_of_le (q := 199) (r := q3) (e := e3) (by decide) hq3_199
    have bAll := Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' b19 b23) (Nat.mul_lt_mul'' b31 b79))
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' bq1 bq2) bq3)
    have hmul : (195 * 18 * 22 * 30 * 78 * 192 * 196 * 198) * (10 * SN) <
        (195 * 18 * 22 * 30 * 78 * 192 * 196 * 198) * (21 * n) := by
      have h1 : (195 * 18 * 22 * 30 * 78 * 192 * 196 * 198) * (10 * SN) <
          (336 * 19 * 23 * 31 * 79 * 193 * 197 * 199 * 10) * n := by
        calc (195 * 18 * 22 * 30 * 78 * 192 * 196 * 198) * (10 * SN)
            = (336 * 195 * 10) *
                (((18 * sigmaPE 19 e19 * (22 * sigmaPE 23 e23)) *
                  (30 * sigmaPE 31 e31 * (78 * sigmaPE 79 e79))) *
                 ((192 * sigmaPE q1 e1 * (196 * sigmaPE q2 e2)) *
                  (198 * sigmaPE q3 e3))) := by rw [hSN_P]; dsimp only [S]; ring
          _ < (336 * 195 * 10) *
                (((19 * 19 ^ e19 * (23 * 23 ^ e23)) * (31 * 31 ^ e31 * (79 * 79 ^ e79))) *
                 ((193 * q1 ^ e1 * (197 * q2 ^ e2)) * (199 * q3 ^ e3))) :=
                Nat.mul_lt_mul_of_pos_left bAll (by decide)
          _ = (336 * 19 * 23 * 31 * 79 * 193 * 197 * 199 * 10) * n := by
                rw [hn_eq]; dsimp only [P]; ring
      have hconst : 336 * 19 * 23 * 31 * 79 * 193 * 197 * 199 * 10 ≤
          (195 * 18 * 22 * 30 * 78 * 192 * 196 * 198) * 21 := by decide
      calc (195 * 18 * 22 * 30 * 78 * 192 * 196 * 198) * (10 * SN)
          < (336 * 19 * 23 * 31 * 79 * 193 * 197 * 199 * 10) * n := h1
        _ ≤ ((195 * 18 * 22 * 30 * 78 * 192 * 196 * 198) * 21) * n :=
            Nat.mul_le_mul_right n hconst
        _ = (195 * 18 * 22 * 30 * 78 * 192 * 196 * 198) * (21 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Case split: Δ ≥ 50 vs Δ < 50
  by_cases hDelta50 : 50 ≤ SN - 2 * n
  · exact close_large_excess he19_ge he23_ge he31_ge he79_ge he1_pos he2_pos he3_pos
      hq1_193 hq2_197 hq3_199 (by omega) (by omega) hq1P hq2P hq3P
      hn_eq rfl hn_pos hn_lt hab h10_SN hDelta50 hW
  · -- Small excess: 12 ∣ SN, 3 ∣ n, Odd n -> Δ % 12 = 6 -> Δ ∈ {6, 18, 30, 42}
    have h12_SN : 12 ∣ SN := by
      rw [hSN_P]; dsimp only [S]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by decide : 12 ∣ 336) _) _) _) _) _) _) _
    have h3_n : 3 ∣ n := by
      rw [hn_eq]; dsimp only [P]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by decide : 3 ∣ 195) _) _) _) _) _) _) _
    have hn_odd : Odd n := by
      rw [hn_eq]; dsimp only [P]
      exact (((((((by decide : Odd 195).mul (Odd.pow (by decide : Odd 19))).mul
        (Odd.pow (by decide : Odd 23))).mul (Odd.pow (by decide : Odd 31))).mul
        (Odd.pow (by decide : Odd 79))).mul (Odd.pow hq1Odd)).mul (Odd.pow hq2Odd)).mul
        (Odd.pow hq3Odd)
    have hDelta_cases : SN - 2 * n = 6 ∨ SN - 2 * n = 18 ∨ SN - 2 * n = 30 ∨ SN - 2 * n = 42 := by
      rcases h12_SN with ⟨a, ha⟩
      rcases h3_n with ⟨b, hb⟩
      rcases hn_odd with ⟨c, hc⟩
      omega
    have h1_dvd : (1 : ℕ) ∣ n := one_dvd n
    have h5_dvd : (5 : ℕ) ∣ n := by
      rw [hn_eq]; dsimp only [P]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by decide : 5 ∣ 195) _) _) _) _) _) _) _
    have h13_dvd : (13 : ℕ) ∣ n := by
      rw [hn_eq]; dsimp only [P]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by decide : 13 ∣ 195) _) _) _) _) _) _) _
    have h19_dvd : (19 : ℕ) ∣ n := by
      rw [hn_eq]; dsimp only [P]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (dvd_pow_self 19 (Nat.ne_of_gt he19_ge)) _) _) _) _) _) _) _
    have h23_dvd : (23 : ℕ) ∣ n := by
      rw [hn_eq]; dsimp only [P]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 23 (Nat.ne_of_gt he23_ge)) _)
          _) _) _) _) _
    have hn_gt23 : 23 < n := by
      have hq1_ge : 193 ≤ q1 ^ e1 := by
        calc 193 ≤ q1 := hq1_193
          _ = q1 ^ 1 := (pow_one q1).symm
          _ ≤ q1 ^ e1 := Nat.pow_le_pow_right hq1P.pos he1_pos
      have hq2_ge : 197 ≤ q2 ^ e2 := by
        calc 197 ≤ q2 := hq2_197
          _ = q2 ^ 1 := (pow_one q2).symm
          _ ≤ q2 ^ e2 := Nat.pow_le_pow_right hq2P.pos he2_pos
      have hq3_ge : 199 ≤ q3 ^ e3 := by
        calc 199 ≤ q3 := hq3_199
          _ = q3 ^ 1 := (pow_one q3).symm
          _ ≤ q3 ^ e3 := Nat.pow_le_pow_right hq3P.pos he3_pos
      have h1 : 1 * 193 ≤ P * q1 ^ e1 := Nat.mul_le_mul hP_pos hq1_ge
      have h2 : 1 * 193 * 197 ≤ P * q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul h1 hq2_ge
      have h3 : 1 * 193 * 197 * 199 ≤ P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Nat.mul_le_mul h2 hq3_ge
      calc 23 < 1 * 193 * 197 * 199 := by decide
        _ ≤ P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := h3
        _ = n := hn_eq.symm
    rcases hDelta_cases with h6 | h18 | h30 | h42
    · exact pair_close_weird hn_pos hW hab (by decide) h1_dvd h5_dvd
        (lt_trans (by decide : 1 < 23) hn_gt23) (lt_trans (by decide : 5 < 23) hn_gt23) h6
    · exact pair_close_weird hn_pos hW hab (by decide) h5_dvd h13_dvd
        (lt_trans (by decide : 5 < 23) hn_gt23) (lt_trans (by decide : 13 < 23) hn_gt23) h18
    · exact close_delta30 he19_ge he23_ge he31_ge he79_ge he1_pos he2_pos he3_pos
        hq1_193 hq2_197 hq3_199 hq2_lo hq3_lo hq1P hq2P hq3P hq1Odd hq2Odd
        hP_pos hS_pos hn_eq hSN_P hsig_P hcop_P_q hn_lt hab h30 hD
    · exact pair_close_weird hn_pos hW hab (by decide) h19_dvd h23_dvd
        (lt_trans (by decide : 19 < 23) hn_gt23) hn_gt23 h42

end Erdos470S193H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 :=
  Erdos470S193H2.h2_proof
