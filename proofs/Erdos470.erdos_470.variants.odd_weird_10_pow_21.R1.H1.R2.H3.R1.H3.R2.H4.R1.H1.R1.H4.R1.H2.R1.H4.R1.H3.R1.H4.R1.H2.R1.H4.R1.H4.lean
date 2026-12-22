import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H4:
-- hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4.R1
-- Credit: @bdolan02
-- Erdos Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction (blob fa91dda0fa4c66a9341bfb77f0872a5b58889aa6, extending the Erdos #470 box-closure framework);
-- unified pure symbolic proof closing both H4 conjuncts simultaneously via 26325.properDivisors coverage,
-- squarefree forcing from n < 10^21, mod-3 exclusion of excess 2, and five single-step prime lifts.

/-!
# Two-Conjunct Box Closure (`3^4, 5^2, 13` with Five Primes `>= 751`) for Erdos #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4`:
both `closes [(3, 4, true), (5, 2, true), (13, 1, true), (751, 1, false)] 753 4 (10 ^ 21)`
and `closes [(3, 4, true), (5, 2, true), (13, 1, true)] 753 5 (10 ^ 21)`.

## Unified proof structure (zero enumeration / zero DFS)
Both conjuncts have the form `n = 26325 * p0^a0 * p1^a1 * p2^a2 * p3^a3 * p4^a4 < 10^21`
with `26325 = 3^4 * 5^2 * 13`, `sigma(26325) = 121 * 31 * 14 = 52514`, and odd primes
`751 <= p0 < p1 < p2 < p3 < p4` (hence `757 <= p1`, `761 <= p2`, `769 <= p3`, `773 <= p4`).

1. **Squarefree tail and upper bound from `n < 10^21`:**
   Because `26325 * 751 * 757 * 761 * 769 * 773 * 751 > 10^21`, every tail exponent is forced to
   `a0 = a1 = a2 = a3 = a4 = 1`. Similarly `26325 * 751 * 757 * 761 * 769 * 115000 > 10^21` gives
   `p1 < p2 < p3 < p4 < 115000`.
2. **Abundance cap on `p0` and excess ratio:**
   With `sigma(n) = 52514 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)`, abundance
   `2 * n < sigma(n)` forces `p0 < 1930` and `2 * Delta(n) < n` (`2 * sigma(n) < 5 * n`).
3. **Exclusion of `Delta(n) = 2` modulo 3:**
   Since `2 | 52514 | sigma(n)`, `Delta(n) = sigma(n) - 2 * n` is even. If `Delta(n) = 2`, then
   `sigma(n) = 2 * n + 2 = 2 (mod 3)` (as `3 | 26325 | n`), so `3` divides no `p_i + 1`; since each
   `p_i > 3` is prime, every `p_i = 1 (mod 3)`, giving `sigma(n) = 52514 * 2^5 = 1 (mod 3)`, contradiction.
   Hence `4 <= Delta(n)` and `2 | Delta(n)`.
4. **Base coverage of `26325.properDivisors` and five single-step prime lifts:**
   The 29 proper divisors of `26325` cover `[3, 6]`, `[8, 10]`, and `[12, 26177]` directly.
   Even excesses `4 <= Delta(n) <= 10` are immediately covered in `26325.properDivisors`.
   For `12 <= Delta(n)`, lifting `[12, 26177]` successively by `p0 < 1930` (`12 + 1929 * 12 = 23160 <= 26177`,
   reaching `U1 >= 19658927`) and then by `p1, p2, p3, p4 < 115000` (`12 + 115000 * 12 = 1380012 <= U1`)
   covers `[12, 26177 * p0 * p1 * p2 * p3 * p4]` inside `n.properDivisors`. Since `26325 <= 2 * 26177`
   and `2 * Delta(n) < n`, we obtain `Delta(n) <= 26177 * p0 * p1 * p2 * p3 * p4`, hence `n.Pseudoperfect`.
-/

namespace Erdos470Box26325Cut751H4

/- ### Part 1: Divisor-sum identities, complement pseudoperfectness, and abundance bounds -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ {L : List ℕ}, (∀ b ∈ L, a.Coprime b) → a.Coprime L.prod
  | [], _ => Nat.coprime_one_right a
  | b :: rest, h => by
    rw [List.prod_cons]
    exact (h b (List.mem_cons_self ..)).mul_right
      (coprime_list_prod_right (fun c hc => h c (List.mem_cons_of_mem _ hc)))

private lemma sum_divisors_pair_list :
    ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => a.1 < b.1) → (∀ x ∈ L, x.1.Prime) →
      ∑ d ∈ (L.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
        (L.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: rest, hpw, hp => by
    rw [List.pairwise_cons] at hpw
    have hp0 : p.Prime := hp (p, e) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1.Prime := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hcop : (p ^ e).Coprime (rest.map fun x => x.1 ^ x.2).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_list_prod_right
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨q, eq⟩, hq, rfl⟩
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hp0 (hrest (q, eq) hq)).mpr (ne_of_lt (hpw.1 (q, eq) hq))
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      hcop.sum_divisors_mul, sum_divisors_prime_pow_eq_sigmaPE hp0,
      sum_divisors_pair_list rest hpw.2 hrest]

private lemma pseudoperfect_of_complement {n : ℕ} (hnpos : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hTsub : T ⊆ n.properDivisors)
    (hTsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    have h1 : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hnpos.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := id) hTsub; simp only [id] at hs
  omega

private lemma succ_mul_le_of_le {b p : ℕ} (hbp : b ≤ p) :
    (p + 1) * b ≤ p * (b + 1) := by
  have h1 : (p + 1) * b = p * b + b := by ring
  have h2 : p * (b + 1) = p * b + p := by ring
  omega

private lemma sqfree_prod_le {p0 p1 p2 p3 p4 b0 b1 b2 b3 b4 : ℕ}
    (h0 : b0 ≤ p0) (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) (h4 : b4 ≤ p4) :
    (52514 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) *
      (26325 * b0 * b1 * b2 * b3 * b4) ≤
    (26325 * p0 * p1 * p2 * p3 * p4) *
      (52514 * (b0 + 1) * (b1 + 1) * (b2 + 1) * (b3 + 1) * (b4 + 1)) := by
  have m0 := succ_mul_le_of_le h0
  have m1 := succ_mul_le_of_le h1
  have m2 := succ_mul_le_of_le h2
  have m3 := succ_mul_le_of_le h3
  have m4 := succ_mul_le_of_le h4
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m0 m1) m2) m3) m4
  have hsc := Nat.mul_le_mul_left (52514 * 26325) hm
  calc (52514 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) *
        (26325 * b0 * b1 * b2 * b3 * b4)
      = (52514 * 26325) * ((((((p0 + 1) * b0) * ((p1 + 1) * b1)) *
          ((p2 + 1) * b2)) * ((p3 + 1) * b3)) * ((p4 + 1) * b4)) := by ring
    _ ≤ (52514 * 26325) * (((((p0 * (b0 + 1)) * (p1 * (b1 + 1))) *
          (p2 * (b2 + 1))) * (p3 * (b3 + 1))) * (p4 * (b4 + 1))) := hsc
    _ = (26325 * p0 * p1 * p2 * p3 * p4) *
        (52514 * (b0 + 1) * (b1 + 1) * (b2 + 1) * (b3 + 1) * (b4 + 1)) := by ring

/- ### Part 2: Subset-sum interval coverage and single-step prime lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | x :: rest => if iv.1 ≤ x.1 then iv :: x :: rest else x :: insertIv iv rest

private def coalesceGo (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | b :: rest =>
    if cur.1 ≤ b.1 && b.1 ≤ cur.2 + 1 then
      coalesceGo (cur.1, max cur.2 b.2) rest
    else
      cur :: coalesceGo b rest

private def coalesce : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: rest => coalesceGo a rest

private def stepIvs (x : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coalesce (ivs.foldl (fun acc iv => insertIv (iv.1 + x, iv.2 + x) acc) ivs)

private def buildIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: rest => stepIvs x (buildIvs rest)

private def coversInterval (L : List ℕ) (lo hi : ℕ) : Bool :=
  (buildIvs L).any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2))

private def ValidIvs (L : List ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t

private lemma validIvs_insertIv {L : List ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t)
    (h : ValidIvs L ivs) : ValidIvs L (insertIv iv ivs) := by
  induction ivs with
  | nil =>
    intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hiv
  | cons y rest ih =>
    intro x hx; simp only [insertIv] at hx; split at hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hiv
      · exact h x hx'
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact h x (List.mem_cons_self ..)
      · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) x hx'

private lemma validIvs_coalesceGo {L : List ℕ} :
    ∀ (rest : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t) →
      ValidIvs L rest → ValidIvs L (coalesceGo cur rest)
  | [], cur, hcur, _ => by
    intro x hx; simp only [coalesceGo, List.mem_singleton] at hx; subst hx; exact hcur
  | b :: rest, cur, hcur, hrest => by
    simp only [coalesceGo]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      apply validIvs_coalesceGo rest (cur.1, max cur.2 b.2)
      · intro t ht1 ht2
        by_cases htb : t ≤ cur.2
        · exact hcur t ht1 htb
        · have ht_lo : b.1 ≤ t := by omega
          have ht_hi : t ≤ b.2 := by have := max_def cur.2 b.2; omega
          exact hrest b (List.mem_cons_self ..) t ht_lo ht_hi
      · exact fun z hz => hrest z (List.mem_cons_of_mem _ hz)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hcur
      · exact validIvs_coalesceGo rest b
          (hrest b (List.mem_cons_self ..))
          (fun z hz => hrest z (List.mem_cons_of_mem _ hz)) x hx'

private lemma validIvs_coalesce {L : List ℕ} :
    ∀ (ivs : List (ℕ × ℕ)), ValidIvs L ivs → ValidIvs L (coalesce ivs)
  | [], _ => fun _ hx => by simp [coalesce] at hx
  | a :: rest, h =>
    validIvs_coalesceGo rest a
      (h a (List.mem_cons_self ..)) (fun z hz => h z (List.mem_cons_of_mem _ hz))

private lemma validIvs_buildIvs : ∀ (L : List ℕ), ValidIvs L (buildIvs L)
  | [] => by
    intro iv hiv t ht1 ht2
    rcases List.mem_singleton.mp hiv with rfl
    have ht0 : t = 0 := by omega
    subst ht0; exact ⟨[], List.Sublist.slnil, rfl⟩
  | x :: rest => by
    have ih := validIvs_buildIvs rest
    have hcons : ValidIvs (x :: rest) (buildIvs rest) := by
      intro iv hiv t ht1 ht2
      obtain ⟨sub, hsub, hsum⟩ := ih iv hiv t ht1 ht2
      exact ⟨sub, List.Sublist.cons x hsub, hsum⟩
    have hfold : ∀ (src acc : List (ℕ × ℕ)),
        ValidIvs rest src → ValidIvs (x :: rest) acc →
        ValidIvs (x :: rest) (src.foldl (fun a iv => insertIv (iv.1 + x, iv.2 + x) a) acc) := by
      intro src
      induction src with
      | nil => intro acc _ hacc; exact hacc
      | cons iv src' ihs =>
        intro acc hsrc hacc
        apply ihs _ (fun z hz => hsrc z (List.mem_cons_of_mem _ hz))
        apply validIvs_insertIv _ hacc
        intro t ht1 ht2
        obtain ⟨sub, hsub, hsum⟩ := hsrc iv (List.mem_cons_self ..) (t - x) (by omega) (by omega)
        refine ⟨x :: sub, List.Sublist.cons_cons x hsub, ?_⟩
        simp only [List.sum_cons]; omega
    exact validIvs_coalesce _ (hfold (buildIvs rest) (buildIvs rest) ih hcons)

private lemma finset_cover_of_coversInterval {L : List ℕ} {lo hi : ℕ}
    (hnd : L.Nodup) (hcov : coversInterval L lo hi = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
  rw [coversInterval, List.any_eq_true] at hcov
  obtain ⟨iv, hiv_mem, hiv_ok⟩ := hcov
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
  intro t ht1 ht2
  obtain ⟨sub, hsub, hsum⟩ := validIvs_buildIvs L iv hiv_mem t
    (le_trans hiv_ok.1 ht1) (le_trans ht2 hiv_ok.2)
  refine ⟨sub.toFinset, fun x hx => by rw [List.mem_toFinset] at hx ⊢; exact hsub.subset hx, ?_⟩
  simpa [hsum] using List.sum_toFinset id (hnd.sublist hsub)

private lemma properDivisors_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd ⊢
  exact ⟨dvd_trans hd.1 hab, lt_of_lt_of_le hd.2 (Nat.le_of_dvd hb hab)⟩

private lemma cover_mul_prime_one {m q L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (hL : 1 ≤ L) (hndvd : ¬ q ∣ m)
    (hU_lo : L + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U * q → ∃ T ⊆ (m * q).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle : t ≤ U
  · obtain ⟨T, hT, hsum⟩ := hcov t ht1 hle
    exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hm (by omega)) ⟨q, rfl⟩), hsum⟩
  · have ht_ge : L + q * L ≤ t := by omega
    set b := (t - L) / q
    set r := t - q * b
    have hqb_le : q * b ≤ t - L := Nat.mul_div_le (t - L) q
    have hr_lo : L ≤ r := by omega
    have hr_hi : r ≤ L + q - 1 := by
      have hmod := Nat.div_add_mod (t - L) q
      have hmlt : (t - L) % q < q := Nat.mod_lt _ (by omega)
      have : r = L + (t - L) % q := by dsimp only [r, b]; omega
      omega
    have hr_le_U : r ≤ U := by
      have : q ≤ q * L := Nat.le_mul_of_pos_right q hL
      omega
    have hb_lo : L ≤ b := by
      have h1 : q * L ≤ t - L := by omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by simpa [mul_comm] using h1)
    have hb_hi : b ≤ U := by
      have h1 : t - L ≤ U * q := by omega
      exact Nat.div_le_of_le_mul (by simpa [mul_comm] using h1)
    obtain ⟨T1, hT1m, hT1sum⟩ := hcov r hr_lo hr_le_U
    obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
    let T2' := T2.image (· * q)
    have hT1_sub : T1 ⊆ (m * q).properDivisors :=
      Finset.Subset.trans hT1m (properDivisors_subset_of_dvd (Nat.mul_pos hm (by omega)) ⟨q, rfl⟩)
    have hT2'_sub : T2' ⊆ (m * q).properDivisors := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxm := Nat.mem_properDivisors.mp (hT2m hx)
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hxm.1 q, Nat.mul_lt_mul_of_pos_right hxm.2 (by omega)⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
      exact hndvd (dvd_trans ⟨y, mul_comm y q⟩ (Nat.mem_properDivisors.mp (hT1m hx1)).1)
    have hT2'_sum : ∑ d ∈ T2', d = q * b := by
      rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
      rw [← Finset.sum_mul, hT2sum, mul_comm]
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega

/- ### Part 3: Proper divisors of `26325 = 3^4 * 5^2 * 13` -/

private def divList26325Prop : List ℕ :=
  [8775, 5265, 2925, 2025, 1755, 1053, 975, 675, 585, 405, 351, 325, 225, 195,
   135, 117, 81, 75, 65, 45, 39, 27, 25, 15, 13, 9, 5, 3, 1]

private lemma divList26325Prop_nodup : divList26325Prop.Nodup := by decide

private lemma divList26325Prop_sub : divList26325Prop.toFinset ⊆ (26325 : ℕ).properDivisors := by
  intro x hx
  have hall : divList26325Prop.all (fun y => decide (26325 % y == 0) && decide (y < 26325)) = true := by decide
  have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma cov_26325_a : ∀ t, 3 ≤ t → t ≤ 6 → ∃ T ⊆ (26325 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ :=
    finset_cover_of_coversInterval divList26325Prop_nodup (by decide : coversInterval divList26325Prop 3 6 = true) t ht1 ht2
  exact ⟨T, Finset.Subset.trans hT divList26325Prop_sub, hs⟩

private lemma cov_26325_b : ∀ t, 8 ≤ t → t ≤ 10 → ∃ T ⊆ (26325 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ :=
    finset_cover_of_coversInterval divList26325Prop_nodup (by decide : coversInterval divList26325Prop 8 10 = true) t ht1 ht2
  exact ⟨T, Finset.Subset.trans hT divList26325Prop_sub, hs⟩

private lemma cov_26325_main : ∀ t, 12 ≤ t → t ≤ 26177 → ∃ T ⊆ (26325 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ :=
    finset_cover_of_coversInterval divList26325Prop_nodup (by decide : coversInterval divList26325Prop 12 26177 = true) t ht1 ht2
  exact ⟨T, Finset.Subset.trans hT divList26325Prop_sub, hs⟩

/- ### Part 4: Prime lower bounds, mod-3 exclusion of excess 2, and unified closure -/

private lemma prime_ge_757 {p : ℕ} (hp : p.Prime) (h : 753 ≤ p) : 757 ≤ p := by
  by_contra hlt
  have : p < 757 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_761 {p : ℕ} (hp : p.Prime) (h : 759 ≤ p) : 761 ≤ p := by
  by_contra hlt
  have : p < 761 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_769 {p : ℕ} (hp : p.Prime) (h : 763 ≤ p) : 769 ≤ p := by
  by_contra hlt
  have : p < 769 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_773 {p : ℕ} (hp : p.Prime) (h : 771 ≤ p) : 773 ≤ p := by
  by_contra hlt
  have : p < 773 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma not_dvd_26325_of_gt {q : ℕ} (hq : q.Prime) (hgt : 13 < q) : ¬ q ∣ 26325 := by
  intro hd
  have hfact : (26325 : ℕ) = 3 ^ 4 * 5 ^ 2 * 13 := by norm_num
  rw [hfact] at hd
  rcases hq.dvd_mul.mp hd with h1 | h13
  · rcases hq.dvd_mul.mp h1 with h3 | h5
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h3); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h5); omega
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h13; omega

private lemma prime_mod3_eq_one {p : ℕ} (hp : p.Prime) (hgt : 3 < p) (hndvd : ¬ 3 ∣ p + 1) :
    p % 3 = 1 := by
  have hne0 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega
  have hne2 : p % 3 ≠ 2 := by
    intro h2
    exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
  omega

private lemma delta_ne_two {p0 p1 p2 p3 p4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h0 : 751 ≤ p0) (h1 : 757 ≤ p1) (h2 : 761 ≤ p2) (h3 : 769 ≤ p3) (h4 : 773 ≤ p4) :
    52514 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) -
      2 * (26325 * p0 * p1 * p2 * p3 * p4) ≠ 2 := by
  intro heq
  set n := 26325 * p0 * p1 * p2 * p3 * p4
  set s := 52514 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)
  have hs_eq : s = 2 * n + 2 := by omega
  have h3n : n % 3 = 0 := by
    have : 3 ∣ n := ⟨8775 * p0 * p1 * p2 * p3 * p4, by dsimp only [n]; ring⟩
    exact Nat.mod_eq_zero_of_dvd this
  have hs_mod3 : s % 3 = 2 := by omega
  have hndvd_s : ¬ 3 ∣ s := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
  have hnd0 : ¬ 3 ∣ p0 + 1 := fun hd => hndvd_s (dvd_trans hd ⟨52514 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by dsimp only [s]; ring⟩)
  have hnd1 : ¬ 3 ∣ p1 + 1 := fun hd => hndvd_s (dvd_trans hd ⟨52514 * (p0 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by dsimp only [s]; ring⟩)
  have hnd2 : ¬ 3 ∣ p2 + 1 := fun hd => hndvd_s (dvd_trans hd ⟨52514 * (p0 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1), by dsimp only [s]; ring⟩)
  have hnd3 : ¬ 3 ∣ p3 + 1 := fun hd => hndvd_s (dvd_trans hd ⟨52514 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1), by dsimp only [s]; ring⟩)
  have hnd4 : ¬ 3 ∣ p4 + 1 := fun hd => hndvd_s (dvd_trans hd ⟨52514 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1), by dsimp only [s]; ring⟩)
  have hm0 := prime_mod3_eq_one hp0 (by omega) hnd0
  have hm1 := prime_mod3_eq_one hp1 (by omega) hnd1
  have hm2 := prime_mod3_eq_one hp2 (by omega) hnd2
  have hm3 := prime_mod3_eq_one hp3 (by omega) hnd3
  have hm4 := prime_mod3_eq_one hp4 (by omega) hnd4
  have hmod_mul : ∀ a b : ℕ, a % 3 = 2 → b % 3 = 2 → (a * b) % 3 = 1 := fun a b ha hb => by
    rw [Nat.mul_mod, ha, hb]
  have hmod_mul1 : ∀ a b : ℕ, a % 3 = 1 → b % 3 = 2 → (a * b) % 3 = 2 := fun a b ha hb => by
    rw [Nat.mul_mod, ha, hb]
  have h01 : (52514 * (p0 + 1)) % 3 = 1 := hmod_mul _ _ (by decide) (by omega)
  have h02 : (52514 * (p0 + 1) * (p1 + 1)) % 3 = 2 := hmod_mul1 _ _ h01 (by omega)
  have h03 : (52514 * (p0 + 1) * (p1 + 1) * (p2 + 1)) % 3 = 1 := hmod_mul _ _ h02 (by omega)
  have h04 : (52514 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) % 3 = 2 := hmod_mul1 _ _ h03 (by omega)
  have hs_mod3' : s % 3 = 1 := hmod_mul _ _ h04 (by omega)
  omega

private lemma close_26325_five {p0 a0 p1 a1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp0_lo : 751 ≤ p0) (hp01 : p0 + 2 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hn_eq : n = 26325 * p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      52514 * sigmaPE p0 a0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hn_lt : n < 10 ^ 21) (hweird : n.Weird) : False := by
  have hp1_757 : 757 ≤ p1 := prime_ge_757 hp1 (by omega)
  have hp2_761 : 761 ≤ p2 := prime_ge_761 hp2 (by omega)
  have hp3_769 : 769 ≤ p3 := prime_ge_769 hp3 (by omega)
  have hp4_773 : 773 ≤ p4 := prime_ge_773 hp4 (by omega)
  have hpow0 : p0 ≤ p0 ^ a0 := by simpa using Nat.pow_le_pow_right hp0.pos ha0
  have hpow1 : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1.pos ha1
  have hpow2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2.pos ha2
  have hpow3 : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3.pos ha3
  have hpow4 : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4.pos ha4
  -- Every exponent a0..a4 must equal 1 from n < 10^21
  have hbig_sq : 10 ^ 21 ≤ 26325 * 751 * 757 * 761 * 769 * 773 * 751 := by norm_num
  have ha0_eq : a0 = 1 := by
    by_contra hne
    have h2 : 2 ≤ a0 := by omega
    have hsq : 751 * 751 ≤ p0 ^ a0 := le_trans (Nat.mul_le_mul hp0_lo hp0_lo)
      (by simpa [pow_two] using Nat.pow_le_pow_right hp0.pos h2)
    have hlb : 26325 * (751 * 751) * 757 * 761 * 769 * 773 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 26325 hsq) (le_trans hp1_757 hpow1)) (le_trans hp2_761 hpow2))
        (le_trans hp3_769 hpow3)) (le_trans hp4_773 hpow4)
    have hre : 26325 * (751 * 751) * 757 * 761 * 769 * 773 =
        26325 * 751 * 757 * 761 * 769 * 773 * 751 := by ring
    omega
  have ha1_eq : a1 = 1 := by
    by_contra hne
    have h2 : 2 ≤ a1 := by omega
    have hsq : 757 * 751 ≤ p1 ^ a1 := le_trans (Nat.mul_le_mul hp1_757 (by omega : 751 ≤ p1))
      (by simpa [pow_two] using Nat.pow_le_pow_right hp1.pos h2)
    have hlb : 26325 * 751 * (757 * 751) * 761 * 769 * 773 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 26325 (le_trans hp0_lo hpow0)) hsq) (le_trans hp2_761 hpow2))
        (le_trans hp3_769 hpow3)) (le_trans hp4_773 hpow4)
    have hre : 26325 * 751 * (757 * 751) * 761 * 769 * 773 =
        26325 * 751 * 757 * 761 * 769 * 773 * 751 := by ring
    omega
  have ha2_eq : a2 = 1 := by
    by_contra hne
    have h2 : 2 ≤ a2 := by omega
    have hsq : 761 * 751 ≤ p2 ^ a2 := le_trans (Nat.mul_le_mul hp2_761 (by omega : 751 ≤ p2))
      (by simpa [pow_two] using Nat.pow_le_pow_right hp2.pos h2)
    have hlb : 26325 * 751 * 757 * (761 * 751) * 769 * 773 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 26325 (le_trans hp0_lo hpow0)) (le_trans hp1_757 hpow1)) hsq)
        (le_trans hp3_769 hpow3)) (le_trans hp4_773 hpow4)
    have hre : 26325 * 751 * 757 * (761 * 751) * 769 * 773 =
        26325 * 751 * 757 * 761 * 769 * 773 * 751 := by ring
    omega
  have ha3_eq : a3 = 1 := by
    by_contra hne
    have h2 : 2 ≤ a3 := by omega
    have hsq : 769 * 751 ≤ p3 ^ a3 := le_trans (Nat.mul_le_mul hp3_769 (by omega : 751 ≤ p3))
      (by simpa [pow_two] using Nat.pow_le_pow_right hp3.pos h2)
    have hlb : 26325 * 751 * 757 * 761 * (769 * 751) * 773 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 26325 (le_trans hp0_lo hpow0)) (le_trans hp1_757 hpow1))
        (le_trans hp2_761 hpow2)) hsq) (le_trans hp4_773 hpow4)
    have hre : 26325 * 751 * 757 * 761 * (769 * 751) * 773 =
        26325 * 751 * 757 * 761 * 769 * 773 * 751 := by ring
    omega
  have ha4_eq : a4 = 1 := by
    by_contra hne
    have h2 : 2 ≤ a4 := by omega
    have hsq : 773 * 751 ≤ p4 ^ a4 := le_trans (Nat.mul_le_mul hp4_773 (by omega : 751 ≤ p4))
      (by simpa [pow_two] using Nat.pow_le_pow_right hp4.pos h2)
    have hlb : 26325 * 751 * 757 * 761 * 769 * (773 * 751) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 26325 (le_trans hp0_lo hpow0)) (le_trans hp1_757 hpow1))
        (le_trans hp2_761 hpow2)) (le_trans hp3_769 hpow3)) hsq
    have hre : 26325 * 751 * 757 * 761 * 769 * (773 * 751) =
        26325 * 751 * 757 * 761 * 769 * 773 * 751 := by ring
    omega
  subst ha0_eq; subst ha1_eq; subst ha2_eq; subst ha3_eq; subst ha4_eq
  have hn_sf : n = 26325 * p0 * p1 * p2 * p3 * p4 := by simpa only [pow_one] using hn_eq
  have hsig_sf : ∑ d ∈ n.divisors, d =
      52514 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    have h1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    simpa only [h1] using hsig_eq
  have hn_pos : 0 < n := by rw [hn_sf]; positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  -- Upper bound p4 < 115000 from n < 10^21
  have hp4_hi : p4 < 115000 := by
    have hlb : 26325 * 751 * 757 * 761 * 769 * p4 ≤ n := by
      rw [hn_sf]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 26325 hp0_lo) hp1_757) hp2_761) hp3_769) le_rfl
    have h10 : 10 ^ 21 ≤ 26325 * 751 * 757 * 761 * 769 * 115000 := by norm_num
    by_contra hge
    have : 26325 * 751 * 757 * 761 * 769 * 115000 ≤ 26325 * 751 * 757 * 761 * 769 * p4 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- Abundance cap p0 < 1930
  have hp0_hi : p0 < 1930 := by
    by_contra hge
    have hle := sqfree_prod_le (p0 := p0) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
      (b0 := 1930) (b1 := 1932) (b2 := 1934) (b3 := 1936) (b4 := 1938)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← hn_sf, ← hsig_sf] at hle
    have hconst : 52514 * 1931 * 1933 * 1935 * 1937 * 1939 ≤
        2 * (26325 * 1930 * 1932 * 1934 * 1936 * 1938) := by norm_num
    have hbound : (∑ d ∈ n.divisors, d) * (26325 * 1930 * 1932 * 1934 * 1936 * 1938) ≤
        (2 * n) * (26325 * 1930 * 1932 * 1934 * 1936 * 1938) := by
      calc (∑ d ∈ n.divisors, d) * (26325 * 1930 * 1932 * 1934 * 1936 * 1938)
          ≤ n * (52514 * 1931 * 1933 * 1935 * 1937 * 1939) := hle
        _ ≤ n * (2 * (26325 * 1930 * 1932 * 1934 * 1936 * 1938)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (26325 * 1930 * 1932 * 1934 * 1936 * 1938) := by ring
    have := Nat.le_of_mul_le_mul_right hbound (by decide : 0 < 26325 * 1930 * 1932 * 1934 * 1936 * 1938)
    omega
  -- Excess bound 2 * Delta < n
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have h2Δ_lt : 2 * Δ < n := by
    have hle := sqfree_prod_le (p0 := p0) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
      (b0 := 751) (b1 := 757) (b2 := 761) (b3 := 769) (b4 := 773)
      hp0_lo hp1_757 hp2_761 hp3_769 hp4_773
    rw [← hn_sf, ← hsig_sf] at hle
    have hconst : 2 * (52514 * 752 * 758 * 762 * 770 * 774) <
        5 * (26325 * 751 * 757 * 761 * 769 * 773) := by norm_num
    have hlt : (2 * ∑ d ∈ n.divisors, d) * (26325 * 751 * 757 * 761 * 769 * 773) <
        (5 * n) * (26325 * 751 * 757 * 761 * 769 * 773) := by
      calc (2 * ∑ d ∈ n.divisors, d) * (26325 * 751 * 757 * 761 * 769 * 773)
          = 2 * ((∑ d ∈ n.divisors, d) * (26325 * 751 * 757 * 761 * 769 * 773)) := by ring
        _ ≤ 2 * (n * (52514 * 752 * 758 * 762 * 770 * 774)) := Nat.mul_le_mul_left 2 hle
        _ = n * (2 * (52514 * 752 * 758 * 762 * 770 * 774)) := by ring
        _ < n * (5 * (26325 * 751 * 757 * 761 * 769 * 773)) := Nat.mul_lt_mul_of_pos_left hconst hn_pos
        _ = (5 * n) * (26325 * 751 * 757 * 761 * 769 * 773) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    dsimp only [Δ]; omega
  -- Evenness and exclusion of Delta = 2
  have hΔ_even : Δ % 2 = 0 := by
    have h2s : 2 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_sf]
      exact ⟨26257 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩
    rcases h2s with ⟨k, hk⟩
    dsimp only [Δ]; omega
  have hΔ_ne2 : Δ ≠ 2 := by
    dsimp only [Δ]; rw [hsig_sf, hn_sf]
    exact delta_ne_two hp0 hp1 hp2 hp3 hp4 hp0_lo hp1_757 hp2_761 hp3_769 hp4_773
  have hΔ_ge4 : 4 ≤ Δ := by dsimp only [Δ] at hΔ_even hΔ_ne2 ⊢; omega
  -- Small excess 4 <= Δ <= 10 resolved directly by 26325.properDivisors
  by_cases hsmall : Δ ≤ 10
  · have hsub : (26325 : ℕ).properDivisors ⊆ n.properDivisors :=
      properDivisors_subset_of_dvd hn_pos ⟨p0 * p1 * p2 * p3 * p4, by rw [hn_sf]; ring⟩
    by_cases h6 : Δ ≤ 6
    · obtain ⟨T, hT, hs⟩ := cov_26325_a Δ (by omega) h6
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div (Finset.Subset.trans hT hsub) hs)
    · obtain ⟨T, hT, hs⟩ := cov_26325_b Δ (by omega) hsmall
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div (Finset.Subset.trans hT hsub) hs)
  · have h12 : 12 ≤ Δ := by omega
    -- Five single-step prime lifts starting from m0 = 26325, U0 = 26177
    set m1 := 26325 * p0
    set m2 := m1 * p1
    set m3 := m2 * p2
    set m4 := m3 * p3
    have hm1_pos : 0 < m1 := by dsimp only [m1]; positivity
    have hm2_pos : 0 < m2 := by dsimp only [m2]; positivity
    have hm3_pos : 0 < m3 := by dsimp only [m3]; positivity
    have hm4_pos : 0 < m4 := by dsimp only [m4]; positivity
    have hnd0 : ¬ p0 ∣ 26325 := not_dvd_26325_of_gt hp0 (by omega)
    have hcov1 : ∀ t, 12 ≤ t → t ≤ 26177 * p0 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_prime_one (by decide) (by omega) (by decide) hnd0 (by omega) cov_26325_main
    have hU1_ge : 19658927 ≤ 26177 * p0 :=
      le_trans (by norm_num : 19658927 ≤ 26177 * 751) (Nat.mul_le_mul_left 26177 hp0_lo)
    have hnd1 : ¬ p1 ∣ m1 := by
      intro hd; rcases hp1.dvd_mul.mp hd with h26 | h0
      · exact not_dvd_26325_of_gt hp1 (by omega) h26
      · have := (Nat.prime_dvd_prime_iff_eq hp1 hp0).mp h0; omega
    have hcov2 : ∀ t, 12 ≤ t → t ≤ 26177 * p0 * p1 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_prime_one hm1_pos (by omega) (by decide) hnd1 (by omega) hcov1
    have hU2_ge : 19658927 ≤ 26177 * p0 * p1 :=
      le_trans hU1_ge (Nat.le_mul_of_pos_right _ hp1.pos)
    have hnd2 : ¬ p2 ∣ m2 := by
      intro hd; rcases hp2.dvd_mul.mp hd with h1' | h1p
      · rcases hp2.dvd_mul.mp h1' with h26 | h0p
        · exact not_dvd_26325_of_gt hp2 (by omega) h26
        · have := (Nat.prime_dvd_prime_iff_eq hp2 hp0).mp h0p; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp2 hp1).mp h1p; omega
    have hcov3 : ∀ t, 12 ≤ t → t ≤ 26177 * p0 * p1 * p2 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_prime_one hm2_pos (by omega) (by decide) hnd2 (by omega) hcov2
    have hU3_ge : 19658927 ≤ 26177 * p0 * p1 * p2 :=
      le_trans hU2_ge (Nat.le_mul_of_pos_right _ hp2.pos)
    have hnd3 : ¬ p3 ∣ m3 := by
      intro hd; rcases hp3.dvd_mul.mp hd with h2' | h2p
      · rcases hp3.dvd_mul.mp h2' with h1' | h1p
        · rcases hp3.dvd_mul.mp h1' with h26 | h0p
          · exact not_dvd_26325_of_gt hp3 (by omega) h26
          · have := (Nat.prime_dvd_prime_iff_eq hp3 hp0).mp h0p; omega
        · have := (Nat.prime_dvd_prime_iff_eq hp3 hp1).mp h1p; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp3 hp2).mp h2p; omega
    have hcov4 : ∀ t, 12 ≤ t → t ≤ 26177 * p0 * p1 * p2 * p3 → ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_prime_one hm3_pos (by omega) (by decide) hnd3 (by omega) hcov3
    have hU4_ge : 19658927 ≤ 26177 * p0 * p1 * p2 * p3 :=
      le_trans hU3_ge (Nat.le_mul_of_pos_right _ hp3.pos)
    have hnd4 : ¬ p4 ∣ m4 := by
      intro hd; rcases hp4.dvd_mul.mp hd with h3' | h3p
      · rcases hp4.dvd_mul.mp h3' with h2' | h2p
        · rcases hp4.dvd_mul.mp h2' with h1' | h1p
          · rcases hp4.dvd_mul.mp h1' with h26 | h0p
            · exact not_dvd_26325_of_gt hp4 (by omega) h26
            · have := (Nat.prime_dvd_prime_iff_eq hp4 hp0).mp h0p; omega
          · have := (Nat.prime_dvd_prime_iff_eq hp4 hp1).mp h1p; omega
        · have := (Nat.prime_dvd_prime_iff_eq hp4 hp2).mp h2p; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp4 hp3).mp h3p; omega
    have hcov5 : ∀ t, 12 ≤ t → t ≤ 26177 * p0 * p1 * p2 * p3 * p4 →
        ∃ T ⊆ (m4 * p4).properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_prime_one hm4_pos (by omega) (by decide) hnd4 (by omega) hcov4
    have hΔ_le : Δ ≤ 26177 * p0 * p1 * p2 * p3 * p4 := by
      have hratio : n ≤ 2 * (26177 * p0 * p1 * p2 * p3 * p4) := by
        rw [hn_sf]
        have h1 : (26325 : ℕ) ≤ 2 * 26177 := by decide
        have hmul := Nat.mul_le_mul_right (p0 * p1 * p2 * p3 * p4) h1
        calc 26325 * p0 * p1 * p2 * p3 * p4 = 26325 * (p0 * p1 * p2 * p3 * p4) := by ring
          _ ≤ (2 * 26177) * (p0 * p1 * p2 * p3 * p4) := hmul
          _ = 2 * (26177 * p0 * p1 * p2 * p3 * p4) := by ring
      omega
    obtain ⟨T, hT, hs⟩ := hcov5 Δ h12 hΔ_le
    have hm4p4 : m4 * p4 = n := hn_sf.symm
    rw [hm4p4] at hT
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

private theorem h4_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4 := by
  constructor
  · -- Conjunct 1: fixed 751^(>=1) and 4 primes >= 753
    intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _
    rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
    rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e5⟩, xs2, hx2, h2, rfl⟩
    rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e13⟩, xs3, hx3, h3, rfl⟩
    rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, a0⟩, xs4, hx4, h4, rfl⟩
    rcases List.forall₂_nil_left_iff.mp h4 with rfl
    have hx1_eq : x1 = 3 := hx1.2.1.symm
    have he3_eq : e3 = 4 := (hx1.2.2.2 rfl).symm
    have hx2_eq : x2 = 5 := hx2.2.1.symm
    have he5_eq : e5 = 2 := (hx2.2.2.2 rfl).symm
    have hx3_eq : x3 = 13 := hx3.2.1.symm
    have he13_eq : e13 = 1 := (hx3.2.2.2 rfl).symm
    have hx4_eq : x4 = 751 := hx4.2.1.symm
    have ha0_lo : 1 ≤ a0 := hx4.2.2.1
    subst hx1_eq; subst he3_eq; subst hx2_eq; subst he5_eq; subst hx3_eq; subst he13_eq; subst hx4_eq
    rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩ <;> try simp at hlen
    simp only [List.foldr] at htail
    obtain ⟨hp1_753, _, hp1_p, _, ha1_pos, hp12, _, hp2_p, _, ha2_pos,
      hp23, _, hp3_p, _, ha3_pos, hp34, _, hp4_p, _, ha4_pos, _⟩ := htail
    have hn_eq : n = 26325 * 751 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      ring
    have hsig_eq : ∑ d ∈ n.divisors, d =
        52514 * sigmaPE 751 a0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      have hsig := sum_divisors_pair_list _ hpw hprimes
      change ∑ d ∈ n.divisors, d = _ at hsig
      rw [hsig]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 4 = 121 := by decide
      have h5s : sigmaPE 5 2 = 31 := by decide
      have h13s : sigmaPE 13 1 = 14 := by decide
      rw [h3s, h5s, h13s]; ring
    exact close_26325_five (by norm_num) hp1_p hp2_p hp3_p hp4_p le_rfl hp1_753 hp12 hp23 hp34
      ha0_lo ha1_pos ha2_pos ha3_pos ha4_pos hn_eq hsig_eq hn_lt hweird
  · -- Conjunct 2: 5 primes >= 753
    intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _
    rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
    rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e5⟩, xs2, hx2, h2, rfl⟩
    rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e13⟩, xs3, hx3, h3, rfl⟩
    rcases List.forall₂_nil_left_iff.mp h3 with rfl
    have hx1_eq : x1 = 3 := hx1.2.1.symm
    have he3_eq : e3 = 4 := (hx1.2.2.2 rfl).symm
    have hx2_eq : x2 = 5 := hx2.2.1.symm
    have he5_eq : e5 = 2 := (hx2.2.2.2 rfl).symm
    have hx3_eq : x3 = 13 := hx3.2.1.symm
    have he13_eq : e13 = 1 := (hx3.2.2.2 rfl).symm
    subst hx1_eq; subst he3_eq; subst hx2_eq; subst he5_eq; subst hx3_eq; subst he13_eq
    rcases ys with _ | ⟨⟨p0, a0⟩, _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩⟩ <;> try simp at hlen
    simp only [List.foldr] at htail
    obtain ⟨hp0_753, _, hp0_p, _, ha0_pos, hp01, _, hp1_p, _, ha1_pos,
      hp12, _, hp2_p, _, ha2_pos, hp23, _, hp3_p, _, ha3_pos, hp34, _, hp4_p, _, ha4_pos, _⟩ := htail
    have hn_eq : n = 26325 * p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      ring
    have hsig_eq : ∑ d ∈ n.divisors, d =
        52514 * sigmaPE p0 a0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      have hsig := sum_divisors_pair_list _ hpw hprimes
      change ∑ d ∈ n.divisors, d = _ at hsig
      rw [hsig]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 4 = 121 := by decide
      have h5s : sigmaPE 5 2 = 31 := by decide
      have h13s : sigmaPE 13 1 = 14 := by decide
      rw [h3s, h5s, h13s]; ring
    exact close_26325_five hp0_p hp1_p hp2_p hp3_p hp4_p (by omega) hp01 hp12 hp23 hp34
      ha0_pos ha1_pos ha2_pos ha3_pos ha4_pos hn_eq hsig_eq hn_lt hweird

end Erdos470Box26325Cut751H4

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4 :=
  Erdos470Box26325Cut751H4.h4_proof
