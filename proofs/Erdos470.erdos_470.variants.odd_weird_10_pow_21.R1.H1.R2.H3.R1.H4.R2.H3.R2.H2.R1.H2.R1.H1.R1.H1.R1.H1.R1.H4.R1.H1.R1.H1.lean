import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1:
-- hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1
-- Credit: @bdolan02
-- Erdos Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction (blob 22635c8124da4f254a15e91b6a1f4cde9fd6c3af);
-- pure symbolic zero-enumeration proof reusing the 1155 multi-layer divisor-sum interval-lifting method.

/-!
# Box Closure (`3, 5, 7, 11` with Head Band `[1279, 1283)` and Five Tail Primes) for Erdos #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1`:
`closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1279 1283 5 (10 ^ 21)`.

## Unified symbolic proof structure (zero finite prime-tuple enumeration)
Every candidate has `n = 1155 * p0^a0 * p1^a1 * p2^a2 * p3^a3 * p4^a4 < 10^21` with
`1155 = 3 * 5 * 7 * 11`, `sigma(1155) = 2304`, `a0..a4 >= 1`, and odd primes
`1279 <= p0 < 1283` (forcing `p0 = 1279`), `1283 <= p1`, `1289 <= p2`, `1291 <= p3`, `1297 <= p4`.

1. **Squarefree forcing, abundance/size caps, and mod-36 excess filter:**
   `1155 * 1279 * 1283 * 1289 * 1291 * 1297 * 1279 >= 10^21` forces `a0 = a1 = a2 = a3 = a4 = 1`.
   Abundance `sigma(n) > 2 * n` forces `p1 <= 2198`, `p2 <= 2882`, `p3 <= 7556`, and `2 * sigma(n) < 5 * n`
   (`2 * Delta < n`). Size `n < 10^21` forces `p4 <= 317060`.
   Because `12 | 2304 | sigma(n)`, `9 | 2304 | sigma(n)`, `3 | n`, `¬ 9 | n`, and `Odd n`,
   we obtain `Delta % 12 = 6` and `Delta % 9 ≠ 0`.
2. **Low excesses `6 <= Delta <= 7674` (`Delta % 12 = 6`, `Delta % 9 ≠ 0`):**
   `1155.divisors` covers `{0, 1} U [3, 1146] U [1158, 2301]`. Combining four disjoint divisor
   layers `b + 1279 * a + p1 * c + p2 * e` inside `n.properDivisors` (plus single-prime shifts
   `b + p3` and `b + p4` when `t - 1279 - p1` and `t - p2` both land in `[1147, 1157]`) resolves
   every admissible low excess without enumerating prime tuples.
3. **High excesses `7674 <= Delta`:**
   Inside `(1155 * 1279 * p1).properDivisors`, the three layers `b + 1279 * a + p1 * c` (using a
   single `p1` shift for `p1 >= 1291` and a triple `p1` shift for `1283 <= p1 <= 1290` to clear
   `[1147, 1157]`) cover `[7674, 2 * 1279 * p1 + 7674]` in seven chained bands. Adding the fourth
   layer `e * (1279 * p1)` with `e in 1155.properDivisors` reaches `[7674, 1146 * 1279 * p1]`, and
   three single-step prime lifts for `p2 <= 2882`, `p3 <= 7556`, `p4 <= 317060` reach
   `U5 = 1146 * 1279 * p1 * p2 * p3 * p4 >= n / 2 > Delta`, proving `n.Pseudoperfect`.
-/

namespace Erdos470Box1155Band1279H1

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

private lemma sqfree_prod_le {p1 p2 p3 p4 b1 b2 b3 b4 : ℕ}
    (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) (h4 : b4 ≤ p4) :
    (2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) *
      (1155 * 1279 * b1 * b2 * b3 * b4) ≤
    (1155 * 1279 * p1 * p2 * p3 * p4) *
      (2304 * 1280 * (b1 + 1) * (b2 + 1) * (b3 + 1) * (b4 + 1)) := by
  have m1 := succ_mul_le_of_le h1
  have m2 := succ_mul_le_of_le h2
  have m3 := succ_mul_le_of_le h3
  have m4 := succ_mul_le_of_le h4
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m1 m2) m3) m4
  have hsc := Nat.mul_le_mul_left (2304 * 1280 * 1155 * 1279) hm
  calc (2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) *
        (1155 * 1279 * b1 * b2 * b3 * b4)
      = (2304 * 1280 * 1155 * 1279) * (((((p1 + 1) * b1) * ((p2 + 1) * b2)) *
          ((p3 + 1) * b3)) * ((p4 + 1) * b4)) := by ring
    _ ≤ (2304 * 1280 * 1155 * 1279) * ((((p1 * (b1 + 1)) * (p2 * (b2 + 1))) *
          (p3 * (b3 + 1))) * (p4 * (b4 + 1))) := hsc
    _ = (1155 * 1279 * p1 * p2 * p3 * p4) *
        (2304 * 1280 * (b1 + 1) * (b2 + 1) * (b3 + 1) * (b4 + 1)) := by ring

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

/- ### Part 3: Divisors and proper divisors of `1155 = 3 * 5 * 7 * 11` -/

private def divList1155All : List ℕ :=
  [1155, 385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1]

private def divList1155Prop : List ℕ :=
  [385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1]

private lemma divList1155All_nodup : divList1155All.Nodup := by decide
private lemma divList1155Prop_nodup : divList1155Prop.Nodup := by decide

private lemma divList1155All_sub : divList1155All.toFinset ⊆ (1155 : ℕ).divisors := by
  intro x hx
  have hall : divList1155All.all (fun y => decide (1155 % y == 0)) = true := by decide
  have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [decide_eq_true_eq, beq_iff_eq] at h1
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, by decide⟩

private lemma divList1155Prop_sub : divList1155Prop.toFinset ⊆ (1155 : ℕ).properDivisors := by
  intro x hx
  have hall : divList1155Prop.all (fun y => decide (1155 % y == 0) && decide (y < 1155)) = true := by decide
  have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma cov_1155_all {x : ℕ}
    (hx : x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301)) :
    ∃ T ⊆ (1155 : ℕ).divisors, ∑ d ∈ T, d = x := by
  rcases hx with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨one_dvd _, by decide⟩), by simp⟩
  · obtain ⟨T, hT, hs⟩ :=
      finset_cover_of_coversInterval divList1155All_nodup (by decide : coversInterval divList1155All 3 1146 = true) x h1 h2
    exact ⟨T, Finset.Subset.trans hT divList1155All_sub, hs⟩
  · obtain ⟨T, hT, hs⟩ :=
      finset_cover_of_coversInterval divList1155All_nodup (by decide : coversInterval divList1155All 1158 2301 = true) x h1 h2
    exact ⟨T, Finset.Subset.trans hT divList1155All_sub, hs⟩

private lemma cov_1155_prop {x : ℕ}
    (hx : x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 1146)) :
    ∃ T ⊆ (1155 : ℕ).properDivisors, ∑ d ∈ T, d = x := by
  rcases hx with rfl | rfl | ⟨h1, h2⟩
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, Finset.singleton_subset_iff.mpr (Nat.mem_properDivisors.mpr ⟨one_dvd _, by decide⟩), by simp⟩
  · obtain ⟨T, hT, hs⟩ :=
      finset_cover_of_coversInterval divList1155Prop_nodup (by decide : coversInterval divList1155Prop 3 1146 = true) x h1 h2
    exact ⟨T, Finset.Subset.trans hT divList1155Prop_sub, hs⟩

private lemma not_dvd_1155_of_gt {q : ℕ} (hq : q.Prime) (hgt : 11 < q) : ¬ q ∣ 1155 := by
  intro hd
  have hfact : (1155 : ℕ) = 3 * 5 * 7 * 11 := by decide
  rw [hfact] at hd
  rcases hq.dvd_mul.mp hd with h1 | h11
  · rcases hq.dvd_mul.mp h1 with h2 | h7
    · rcases hq.dvd_mul.mp h2 with h3 | h5
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7; omega
  · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11; omega

/- ### Part 4: Multi-layer divisor subset-sum combinators -/

private lemma sum_n_add_prime {n q b : ℕ}
    (hq : q.Prime) (hgt : 11 < q) (h1155 : 1155 ∣ n) (hqn : q ∣ n) (h1155_lt : 1155 < n) (hq_lt : q < n)
    (hb : b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ 1146) ∨ (1158 ≤ b ∧ b ≤ 2301)) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = b + q := by
  obtain ⟨T0, hT0, hs0⟩ := cov_1155_all hb
  have hq_nd : ¬ q ∣ 1155 := not_dvd_1155_of_gt hq hgt
  have hT0_sub : T0 ⊆ n.properDivisors := by
    intro x hx
    have hxm := (Nat.mem_divisors.mp (hT0 hx)).1
    have hxle : x ≤ 1155 := Nat.le_of_dvd (by decide) hxm
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxm h1155, lt_of_le_of_lt hxle h1155_lt⟩
  have hq_not_mem : q ∉ T0 := fun hq0 => hq_nd (Nat.mem_divisors.mp (hT0 hq0)).1
  refine ⟨insert q T0, Finset.insert_subset (Nat.mem_properDivisors.mpr ⟨hqn, hq_lt⟩) hT0_sub, ?_⟩
  rw [Finset.sum_insert hq_not_mem, hs0]; omega

private lemma sum_n_four_layers {p1 p2 p3 p4 b a c e : ℕ}
    (hp0 : (1279 : ℕ).Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (h1 : 1283 ≤ p1) (h12 : p1 < p2) (h3 : 1291 ≤ p3) (h4 : 1297 ≤ p4)
    (hb : b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ 1146) ∨ (1158 ≤ b ∧ b ≤ 2301))
    (ha : a = 0 ∨ a = 1 ∨ (3 ≤ a ∧ a ≤ 1146) ∨ (1158 ≤ a ∧ a ≤ 2301))
    (hc : c = 0 ∨ c = 1 ∨ (3 ≤ c ∧ c ≤ 1146) ∨ (1158 ≤ c ∧ c ≤ 2301))
    (he : e = 0 ∨ e = 1 ∨ (3 ≤ e ∧ e ≤ 1146) ∨ (1158 ≤ e ∧ e ≤ 2301)) :
    ∃ T ⊆ (1155 * 1279 * p1 * p2 * p3 * p4).properDivisors,
      ∑ d ∈ T, d = b + 1279 * a + p1 * c + p2 * e := by
  obtain ⟨T0, hT0, hs0⟩ := cov_1155_all hb
  obtain ⟨T1, hT1, hs1⟩ := cov_1155_all ha
  obtain ⟨T2, hT2, hs2⟩ := cov_1155_all hc
  obtain ⟨T3, hT3, hs3⟩ := cov_1155_all he
  set n := 1155 * 1279 * p1 * p2 * p3 * p4
  let S0 := T0
  let S1 := T1.image (· * 1279)
  let S2 := T2.image (· * p1)
  let S3 := T3.image (· * p2)
  have h1279_nd : ¬ 1279 ∣ 1155 := not_dvd_1155_of_gt hp0 (by decide)
  have hp1_nd : ¬ p1 ∣ 1155 := not_dvd_1155_of_gt hp1 (by omega)
  have hp2_nd : ¬ p2 ∣ 1155 := not_dvd_1155_of_gt hp2 (by omega)
  have h1155_le : ∀ x ∈ (1155 : ℕ).divisors, x ≤ 1155 := fun x hx =>
    Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx).1
  have hprod_0134 : 2 ≤ 1279 * p1 * p3 * p4 := by
    have : 1279 * 1283 * 1291 * 1297 ≤ 1279 * p1 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1279 h1) h3) h4
    omega
  have hprod_1234 : 2 ≤ p1 * p2 * p3 * p4 := by
    have : 1283 * 1284 * 1291 * 1297 ≤ p1 * p2 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) h3) h4
    omega
  have hprod_0234 : 2 ≤ 1279 * p2 * p3 * p4 := by
    have : 1279 * 1284 * 1291 * 1297 ≤ 1279 * p2 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1279 (by omega)) h3) h4
    omega
  have hprod_all : 2 ≤ 1279 * p1 * p2 * p3 * p4 := by
    have : 1279 * 2 ≤ 1279 * (p1 * p2 * p3 * p4) := Nat.mul_le_mul_left 1279 hprod_1234
    have : 1279 * (p1 * p2 * p3 * p4) = 1279 * p1 * p2 * p3 * p4 := by ring
    omega
  have hS0_sub : S0 ⊆ n.properDivisors := by
    intro x hx
    have hxm := (Nat.mem_divisors.mp (hT0 hx)).1
    have hxle := h1155_le x (hT0 hx)
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans hxm ⟨1279 * p1 * p2 * p3 * p4, by dsimp only [n]; ring⟩, ?_⟩
    have hlt : 1155 < n := by
      have : 1155 * 2 ≤ 1155 * (1279 * p1 * p2 * p3 * p4) :=
        Nat.mul_le_mul_left 1155 hprod_all
      have : n = 1155 * (1279 * p1 * p2 * p3 * p4) := by dsimp only [n]; ring
      omega
    exact lt_of_le_of_lt hxle hlt
  have hS1_sub : S1 ⊆ n.properDivisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxm := (Nat.mem_divisors.mp (hT1 hx)).1
    have hxle := h1155_le x (hT1 hx)
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_right hxm 1279) ⟨p1 * p2 * p3 * p4, by dsimp only [n]; ring⟩, ?_⟩
    have hlt : 1155 * 1279 < n := by
      have : (1155 * 1279) * 2 ≤ (1155 * 1279) * (p1 * p2 * p3 * p4) :=
        Nat.mul_le_mul_left _ hprod_1234
      have : n = (1155 * 1279) * (p1 * p2 * p3 * p4) := by dsimp only [n]; ring
      omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right 1279 hxle) hlt
  have hS2_sub : S2 ⊆ n.properDivisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxm := (Nat.mem_divisors.mp (hT2 hx)).1
    have hxle := h1155_le x (hT2 hx)
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_right hxm p1) ⟨1279 * p2 * p3 * p4, by dsimp only [n]; ring⟩, ?_⟩
    have hlt : 1155 * p1 < n := by
      have : (1155 * p1) * 2 ≤ (1155 * p1) * (1279 * p2 * p3 * p4) :=
        Nat.mul_le_mul_left _ hprod_0234
      have : n = (1155 * p1) * (1279 * p2 * p3 * p4) := by dsimp only [n]; ring
      omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right p1 hxle) hlt
  have hS3_sub : S3 ⊆ n.properDivisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxm := (Nat.mem_divisors.mp (hT3 hx)).1
    have hxle := h1155_le x (hT3 hx)
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_right hxm p2) ⟨1279 * p1 * p3 * p4, by dsimp only [n]; ring⟩, ?_⟩
    have hlt : 1155 * p2 < n := by
      have : (1155 * p2) * 2 ≤ (1155 * p2) * (1279 * p1 * p3 * p4) :=
        Nat.mul_le_mul_left _ hprod_0134
      have : n = (1155 * p2) * (1279 * p1 * p3 * p4) := by dsimp only [n]; ring
      omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right p2 hxle) hlt
  have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun y hy0 hy1 => by
    rcases Finset.mem_image.mp hy1 with ⟨x, _, rfl⟩
    exact h1279_nd (dvd_trans ⟨x, mul_comm x 1279⟩ (Nat.mem_divisors.mp (hT0 hy0)).1)
  have hd02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun y hy0 hy2 => by
    rcases Finset.mem_image.mp hy2 with ⟨x, _, rfl⟩
    exact hp1_nd (dvd_trans ⟨x, mul_comm x p1⟩ (Nat.mem_divisors.mp (hT0 hy0)).1)
  have hd03 : Disjoint S0 S3 := Finset.disjoint_left.mpr fun y hy0 hy3 => by
    rcases Finset.mem_image.mp hy3 with ⟨x, _, rfl⟩
    exact hp2_nd (dvd_trans ⟨x, mul_comm x p2⟩ (Nat.mem_divisors.mp (hT0 hy0)).1)
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun y hy1 hy2 => by
    rcases Finset.mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨x2, _, heq⟩
    have hd : p1 ∣ x1 * 1279 := ⟨x2, by linarith⟩
    rcases hp1.dvd_mul.mp hd with hx | h1279
    · exact hp1_nd (dvd_trans hx (Nat.mem_divisors.mp (hT1 hx1)).1)
    · have := (Nat.prime_dvd_prime_iff_eq hp1 hp0).mp h1279; omega
  have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun y hy1 hy3 => by
    rcases Finset.mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
    rcases Finset.mem_image.mp hy3 with ⟨x3, _, heq⟩
    have hd : p2 ∣ x1 * 1279 := ⟨x3, by linarith⟩
    rcases hp2.dvd_mul.mp hd with hx | h1279
    · exact hp2_nd (dvd_trans hx (Nat.mem_divisors.mp (hT1 hx1)).1)
    · have := (Nat.prime_dvd_prime_iff_eq hp2 hp0).mp h1279; omega
  have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun y hy2 hy3 => by
    rcases Finset.mem_image.mp hy2 with ⟨x2, hx2, rfl⟩
    rcases Finset.mem_image.mp hy3 with ⟨x3, _, heq⟩
    have hd : p2 ∣ x2 * p1 := ⟨x3, by linarith⟩
    rcases hp2.dvd_mul.mp hd with hx | hp1'
    · exact hp2_nd (dvd_trans hx (Nat.mem_divisors.mp (hT2 hx2)).1)
    · have := (Nat.prime_dvd_prime_iff_eq hp2 hp1).mp hp1'; omega
  have hS1_sum : ∑ d ∈ S1, d = 1279 * a := by
    rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by decide : 0 < 1279) h),
      ← Finset.sum_mul, hs1, mul_comm]
  have hS2_sum : ∑ d ∈ S2, d = p1 * c := by
    rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < p1) h),
      ← Finset.sum_mul, hs2, mul_comm]
  have hS3_sum : ∑ d ∈ S3, d = p2 * e := by
    rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < p2) h),
      ← Finset.sum_mul, hs3, mul_comm]
  refine ⟨((S0 ∪ S1) ∪ S2) ∪ S3,
    Finset.union_subset (Finset.union_subset (Finset.union_subset hS0_sub hS1_sub) hS2_sub) hS3_sub, ?_⟩
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩),
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
    Finset.sum_union hd01, hs0, hS1_sum, hS2_sum, hS3_sum]

private lemma sum_m2_layers {p1 b a c e : ℕ}
    (hp0 : (1279 : ℕ).Prime) (hp1 : p1.Prime) (h1 : 1283 ≤ p1)
    (hb : b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ 1146) ∨ (1158 ≤ b ∧ b ≤ 2301))
    (ha : a = 0 ∨ a = 1 ∨ (3 ≤ a ∧ a ≤ 1146) ∨ (1158 ≤ a ∧ a ≤ 2301))
    (hc : c = 0 ∨ c = 1 ∨ (3 ≤ c ∧ c ≤ 1146) ∨ (1158 ≤ c ∧ c ≤ 2301))
    (he : e = 0 ∨ e = 1 ∨ (3 ≤ e ∧ e ≤ 1146)) :
    ∃ T ⊆ (1155 * 1279 * p1).properDivisors,
      ∑ d ∈ T, d = b + 1279 * a + p1 * c + (1279 * p1) * e := by
  obtain ⟨T0, hT0, hs0⟩ := cov_1155_all hb
  obtain ⟨T1, hT1, hs1⟩ := cov_1155_all ha
  obtain ⟨T2, hT2, hs2⟩ := cov_1155_all hc
  obtain ⟨T3, hT3, hs3⟩ := cov_1155_prop he
  set m2 := 1155 * 1279 * p1
  let S0 := T0
  let S1 := T1.image (· * 1279)
  let S2 := T2.image (· * p1)
  let S3 := T3.image (· * (1279 * p1))
  have h1279_nd : ¬ 1279 ∣ 1155 := not_dvd_1155_of_gt hp0 (by decide)
  have hp1_nd : ¬ p1 ∣ 1155 := not_dvd_1155_of_gt hp1 (by omega)
  have h1155_le : ∀ x ∈ (1155 : ℕ).divisors, x ≤ 1155 := fun x hx =>
    Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx).1
  have hS0_sub : S0 ⊆ m2.properDivisors := by
    intro x hx
    have hxm := (Nat.mem_divisors.mp (hT0 hx)).1
    have hxle := h1155_le x (hT0 hx)
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans hxm ⟨1279 * p1, by dsimp only [m2]; ring⟩, ?_⟩
    have : 1155 * 2 ≤ 1155 * (1279 * p1) := Nat.mul_le_mul_left 1155 (by omega)
    have : m2 = 1155 * (1279 * p1) := by dsimp only [m2]; ring
    omega
  have hS1_sub : S1 ⊆ m2.properDivisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxm := (Nat.mem_divisors.mp (hT1 hx)).1
    have hxle := h1155_le x (hT1 hx)
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_right hxm 1279) ⟨p1, rfl⟩, ?_⟩
    have : x * 1279 ≤ 1155 * 1279 := Nat.mul_le_mul_right 1279 hxle
    have : (1155 * 1279) * 2 ≤ (1155 * 1279) * p1 := Nat.mul_le_mul_left _ (by omega)
    dsimp only [m2]; omega
  have hS2_sub : S2 ⊆ m2.properDivisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxm := (Nat.mem_divisors.mp (hT2 hx)).1
    have hxle := h1155_le x (hT2 hx)
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_right hxm p1) ⟨1279, by dsimp only [m2]; ring⟩, ?_⟩
    have : x * p1 ≤ 1155 * p1 := Nat.mul_le_mul_right p1 hxle
    have : (1155 * p1) * 2 ≤ (1155 * p1) * 1279 := Nat.mul_le_mul_left _ (by decide)
    have : m2 = (1155 * p1) * 1279 := by dsimp only [m2]; ring
    omega
  have hS3_sub : S3 ⊆ m2.properDivisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxm := Nat.mem_properDivisors.mp (hT3 hx)
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · have : m2 = 1155 * (1279 * p1) := by dsimp only [m2]; ring
      rw [this]; exact mul_dvd_mul_right hxm.1 (1279 * p1)
    · have : m2 = 1155 * (1279 * p1) := by dsimp only [m2]; ring
      rw [this]; exact Nat.mul_lt_mul_of_pos_right hxm.2 (by positivity)
  have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun y hy0 hy1 => by
    rcases Finset.mem_image.mp hy1 with ⟨x, _, rfl⟩
    exact h1279_nd (dvd_trans ⟨x, mul_comm x 1279⟩ (Nat.mem_divisors.mp (hT0 hy0)).1)
  have hd02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun y hy0 hy2 => by
    rcases Finset.mem_image.mp hy2 with ⟨x, _, rfl⟩
    exact hp1_nd (dvd_trans ⟨x, mul_comm x p1⟩ (Nat.mem_divisors.mp (hT0 hy0)).1)
  have hd03 : Disjoint S0 S3 := Finset.disjoint_left.mpr fun y hy0 hy3 => by
    rcases Finset.mem_image.mp hy3 with ⟨x, _, rfl⟩
    exact hp1_nd (dvd_trans ⟨x * 1279, by ring⟩ (Nat.mem_divisors.mp (hT0 hy0)).1)
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun y hy1 hy2 => by
    rcases Finset.mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨x2, _, heq⟩
    have hd : p1 ∣ x1 * 1279 := ⟨x2, by linarith⟩
    rcases hp1.dvd_mul.mp hd with hx | h1279
    · exact hp1_nd (dvd_trans hx (Nat.mem_divisors.mp (hT1 hx1)).1)
    · have := (Nat.prime_dvd_prime_iff_eq hp1 hp0).mp h1279; omega
  have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun y hy1 hy3 => by
    rcases Finset.mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
    rcases Finset.mem_image.mp hy3 with ⟨x3, _, heq⟩
    have hd : p1 ∣ x1 * 1279 := ⟨x3 * 1279, by linarith⟩
    rcases hp1.dvd_mul.mp hd with hx | h1279
    · exact hp1_nd (dvd_trans hx (Nat.mem_divisors.mp (hT1 hx1)).1)
    · have := (Nat.prime_dvd_prime_iff_eq hp1 hp0).mp h1279; omega
  have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun y hy2 hy3 => by
    rcases Finset.mem_image.mp hy2 with ⟨x2, hx2, rfl⟩
    rcases Finset.mem_image.mp hy3 with ⟨x3, _, heq⟩
    have hd : 1279 ∣ x2 * p1 := ⟨x3 * p1, by linarith⟩
    rcases hp0.dvd_mul.mp hd with hx | hp1'
    · exact h1279_nd (dvd_trans hx (Nat.mem_divisors.mp (hT2 hx2)).1)
    · have := (Nat.prime_dvd_prime_iff_eq hp0 hp1).mp hp1'; omega
  have hS1_sum : ∑ d ∈ S1, d = 1279 * a := by
    rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by decide : 0 < 1279) h),
      ← Finset.sum_mul, hs1, mul_comm]
  have hS2_sum : ∑ d ∈ S2, d = p1 * c := by
    rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < p1) h),
      ← Finset.sum_mul, hs2, mul_comm]
  have hS3_sum : ∑ d ∈ S3, d = (1279 * p1) * e := by
    rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 1279 * p1) h),
      ← Finset.sum_mul, hs3, mul_comm]
  refine ⟨((S0 ∪ S1) ∪ S2) ∪ S3,
    Finset.union_subset (Finset.union_subset (Finset.union_subset hS0_sub hS1_sub) hS2_sub) hS3_sub, ?_⟩
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩),
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
    Finset.sum_union hd01, hs0, hS1_sum, hS2_sum, hS3_sum]

/- ### Part 5: Constructive coverage of `[6, 7674]` (`t % 12 = 6`, `t % 9 ≠ 0`) and `[7674, 1146 * 1279 * p1]` -/

private lemma no_close_primes_2552_2584 {p2 p3 : ℕ}
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hlo : 2552 ≤ p2) (hhi : p3 ≤ 2584)
    (hlt : p2 < p3) (hdiff : p3 - p2 ≤ 10) : False := by
  have hp2_cases : p2 = 2557 ∨ p2 = 2579 := by
    have : p2 ≤ 2584 := by omega
    interval_cases p2 <;> first | (left; rfl) | (right; rfl) | norm_num at hp2
  have hp3_cases : p3 = 2557 ∨ p3 = 2579 := by
    have : 2552 ≤ p3 := by omega
    interval_cases p3 <;> first | (left; rfl) | (right; rfl) | norm_num at hp3
  omega

private lemma no_prime_1410_1422 {p1 : ℕ} (hp1 : p1.Prime) (hlo : 1410 ≤ p1) (hhi : p1 ≤ 1422) :
    False := by
  interval_cases p1 <;> norm_num at hp1

private lemma cov_low_mod12 {p1 p2 p3 p4 t : ℕ}
    (hp0 : (1279 : ℕ).Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_odd : Odd p1)
    (h1 : 1283 ≤ p1) (h1_hi : p1 ≤ 2198) (h2 : 1289 ≤ p2) (h2_hi : p2 ≤ 2882)
    (h3 : 1291 ≤ p3) (h4 : 1297 ≤ p4) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (hAb : 2 * (1155 * 1279 * p1 * p2 * p3 * p4) <
        2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (ht_eq : t = 2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) -
        2 * (1155 * 1279 * p1 * p2 * p3 * p4))
    (ht_mod : t % 12 = 6) (ht_mod9 : t % 9 ≠ 0) (ht_hi : t ≤ 7674) :
    ∃ T ⊆ (1155 * 1279 * p1 * p2 * p3 * p4).properDivisors, ∑ d ∈ T, d = t := by
  have h12_lt : p1 < p2 := by omega
  have h23_lt : p2 < p3 := by omega
  set n := 1155 * 1279 * p1 * p2 * p3 * p4
  set S := 2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  have hn_ge : 4000000000000000000 ≤ n := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (1155 * 1279) h1) h2) h3) h4
    have hconst : 4000000000000000000 ≤ 1155 * 1279 * 1283 * 1289 * 1291 * 1297 := by norm_num
    dsimp only [n]; omega
  by_cases hc0 : t ≤ 2301
  · obtain ⟨T, hT, hs⟩ := sum_n_four_layers hp0 hp1 hp2 h1 h12_lt h3 h4 (b := t) (a := 0) (c := 0) (e := 0)
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨T, hT, by omega⟩
  · by_cases hc1 : t ≤ 3580
    · obtain ⟨T, hT, hs⟩ := sum_n_four_layers hp0 hp1 hp2 h1 h12_lt h3 h4 (b := t - 1279) (a := 1) (c := 0) (e := 0)
        (by omega) (by omega) (by omega) (by omega)
      exact ⟨T, hT, by omega⟩
    · by_cases hc2 : t ≤ 4862
      · by_cases hg1 : 1147 ≤ t - 1279 - p1 ∧ t - 1279 - p1 ≤ 1157
        · rcases hp1_odd with ⟨k1, hk1⟩
          by_cases h2a : 2302 ≤ t - p2
          · obtain ⟨T, hT, hs⟩ := sum_n_four_layers hp0 hp1 hp2 h1 h12_lt h3 h4
              (b := t - p1 - p2) (a := 0) (c := 1) (e := 1)
              (by omega) (by omega) (by omega) (by omega)
            exact ⟨T, hT, by omega⟩
          · by_cases hg2 : 1147 ≤ t - p2 ∧ t - p2 ≤ 1157
            · have hp2_ge : 2552 ≤ p2 := by omega
              have hp3_le : p3 ≤ 3083 := by
                by_contra hgt
                have hle := sqfree_prod_le (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
                  (b1 := 1283) (b2 := 2552) (b3 := 3084) (b4 := 3086)
                  h1 hp2_ge (by omega) (by omega)
                have hconst : 2304 * 1280 * 1284 * 2553 * 3085 * 3087 ≤
                    2 * (1155 * 1279 * 1283 * 2552 * 3084 * 3086) := by norm_num
                have h2' : S * (1155 * 1279 * 1283 * 2552 * 3084 * 3086) ≤
                    (2 * n) * (1155 * 1279 * 1283 * 2552 * 3084 * 3086) := by
                  calc S * (1155 * 1279 * 1283 * 2552 * 3084 * 3086)
                      ≤ n * (2304 * 1280 * 1284 * 2553 * 3085 * 3087) := hle
                    _ ≤ n * (2 * (1155 * 1279 * 1283 * 2552 * 3084 * 3086)) := Nat.mul_le_mul_left n hconst
                    _ = (2 * n) * (1155 * 1279 * 1283 * 2552 * 3084 * 3086) := by ring
                have := Nat.le_of_mul_le_mul_right h2' (by positivity)
                omega
              by_cases hg3 : 1147 ≤ t - p3 ∧ t - p3 ≤ 1157
              · by_cases hp1_sm : p1 ≤ 1295
                · exact False.elim (no_close_primes_2552_2584 hp2 hp3 hp2_ge (by omega) h23_lt (by omega))
                · have hp1_ge : 1297 ≤ p1 := by omega
                  have hp4_le : p4 ≤ 3720 := by
                    by_contra hgt
                    have hle := sqfree_prod_le (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
                      (b1 := 1297) (b2 := 2566) (b3 := 2568) (b4 := 3721)
                      hp1_ge (by omega) (by omega) (by omega)
                    have hconst : 2304 * 1280 * 1298 * 2567 * 2569 * 3722 ≤
                        2 * (1155 * 1279 * 1297 * 2566 * 2568 * 3721) := by norm_num
                    have h2' : S * (1155 * 1279 * 1297 * 2566 * 2568 * 3721) ≤
                        (2 * n) * (1155 * 1279 * 1297 * 2566 * 2568 * 3721) := by
                      calc S * (1155 * 1279 * 1297 * 2566 * 2568 * 3721)
                          ≤ n * (2304 * 1280 * 1298 * 2567 * 2569 * 3722) := hle
                        _ ≤ n * (2 * (1155 * 1279 * 1297 * 2566 * 2568 * 3721)) := Nat.mul_le_mul_left n hconst
                        _ = (2 * n) * (1155 * 1279 * 1297 * 2566 * 2568 * 3721) := by ring
                    have := Nat.le_of_mul_le_mul_right h2' (by positivity)
                    omega
                  by_cases hg4 : 1147 ≤ t - p4 ∧ t - p4 ≤ 1157
                  · by_cases hp1_lo : p1 ≤ 1409
                    · have hle := sqfree_prod_le (p1 := 1409) (p2 := 2698) (p3 := 2698) (p4 := 2698)
                        (b1 := p1) (b2 := p2) (b3 := p3) (b4 := p4)
                        hp1_lo (by omega) (by omega) (by omega)
                      have hconst : 1000001 * (1155 * 1279 * 1409 * 2698 * 2698 * 2698) <
                          500000 * (2304 * 1280 * 1410 * 2699 * 2699 * 2699) := by norm_num
                      have hbig : (1000001 * n) * (1155 * 1279 * 1409 * 2698 * 2698 * 2698) <
                          (500000 * S) * (1155 * 1279 * 1409 * 2698 * 2698 * 2698) := by
                        calc (1000001 * n) * (1155 * 1279 * 1409 * 2698 * 2698 * 2698)
                            = n * (1000001 * (1155 * 1279 * 1409 * 2698 * 2698 * 2698)) := by ring
                          _ < n * (500000 * (2304 * 1280 * 1410 * 2699 * 2699 * 2699)) :=
                              Nat.mul_lt_mul_of_pos_left hconst hn_pos
                          _ = 500000 * ((2304 * 1280 * 1410 * 2699 * 2699 * 2699) * n) := by ring
                          _ ≤ 500000 * ((1155 * 1279 * 1409 * 2698 * 2698 * 2698) * S) :=
                              Nat.mul_le_mul_left 500000 hle
                          _ = (500000 * S) * (1155 * 1279 * 1409 * 2698 * 2698 * 2698) := by ring
                      have hlt' : 1000001 * n < 500000 * S := Nat.lt_of_mul_lt_mul_right hbig
                      omega
                    · by_cases hp1_mid : p1 ≤ 1422
                      · exact False.elim (no_prime_1410_1422 hp1 (by omega) hp1_mid)
                      · have hle := sqfree_prod_le (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
                          (b1 := 1423) (b2 := 2692) (b3 := 2694) (b4 := 2696)
                          (by omega) (by omega) (by omega) (by omega)
                        have hconst : 2304 * 1280 * 1424 * 2693 * 2695 * 2697 ≤
                            2 * (1155 * 1279 * 1423 * 2692 * 2694 * 2696) := by norm_num
                        have h2' : S * (1155 * 1279 * 1423 * 2692 * 2694 * 2696) ≤
                            (2 * n) * (1155 * 1279 * 1423 * 2692 * 2694 * 2696) := by
                          calc S * (1155 * 1279 * 1423 * 2692 * 2694 * 2696)
                              ≤ n * (2304 * 1280 * 1424 * 2693 * 2695 * 2697) := hle
                            _ ≤ n * (2 * (1155 * 1279 * 1423 * 2692 * 2694 * 2696)) := Nat.mul_le_mul_left n hconst
                            _ = (2 * n) * (1155 * 1279 * 1423 * 2692 * 2694 * 2696) := by ring
                        have := Nat.le_of_mul_le_mul_right h2' (by positivity)
                        omega
                  · obtain ⟨T, hT, hs⟩ := sum_n_add_prime (n := n) (q := p4) (b := t - p4)
                      hp4 (by omega) ⟨1279 * p1 * p2 * p3 * p4, by dsimp only [n]; ring⟩
                      ⟨1155 * 1279 * p1 * p2 * p3, by dsimp only [n]; ring⟩
                      (by omega) (by omega) (by omega)
                    exact ⟨T, hT, by omega⟩
              · obtain ⟨T, hT, hs⟩ := sum_n_add_prime (n := n) (q := p3) (b := t - p3)
                  hp3 (by omega) ⟨1279 * p1 * p2 * p3 * p4, by dsimp only [n]; ring⟩
                  ⟨1155 * 1279 * p1 * p2 * p4, by dsimp only [n]; ring⟩
                  (by omega) (by omega) (by omega)
                exact ⟨T, hT, by omega⟩
            · obtain ⟨T, hT, hs⟩ := sum_n_four_layers hp0 hp1 hp2 h1 h12_lt h3 h4
                (b := t - p2) (a := 0) (c := 0) (e := 1)
                (by omega) (by omega) (by omega) (by omega)
              exact ⟨T, hT, by omega⟩
        · obtain ⟨T, hT, hs⟩ := sum_n_four_layers hp0 hp1 hp2 h1 h12_lt h3 h4
            (b := t - 1279 - p1) (a := 1) (c := 1) (e := 0)
            (by omega) (by omega) (by omega) (by omega)
          exact ⟨T, hT, by omega⟩
      · by_cases hc3 : t ≤ 6138
        · obtain ⟨T, hT, hs⟩ := sum_n_four_layers hp0 hp1 hp2 h1 h12_lt h3 h4
            (b := t - 3837) (a := 3) (c := 0) (e := 0)
            (by omega) (by omega) (by omega) (by omega)
          exact ⟨T, hT, by omega⟩
        · by_cases hc4 : t ≤ 7417
          · by_cases ht6270 : t = 6270
            · by_cases hp1_87 : 1287 ≤ p1
              · obtain ⟨T, hT, hs⟩ := sum_n_four_layers hp0 hp1 hp2 h1 h12_lt h3 h4
                  (b := t - 3837 - p1) (a := 3) (c := 1) (e := 0)
                  (by omega) (by omega) (by omega) (by omega)
                exact ⟨T, hT, by omega⟩
              · obtain ⟨T, hT, hs⟩ := sum_n_four_layers hp0 hp1 hp2 h1 h12_lt h3 h4
                  (b := t - 1279 - 3 * p1) (a := 1) (c := 3) (e := 0)
                  (by omega) (by omega) (by omega) (by omega)
                exact ⟨T, hT, by omega⟩
            · obtain ⟨T, hT, hs⟩ := sum_n_four_layers hp0 hp1 hp2 h1 h12_lt h3 h4
                (b := t - 5116) (a := 4) (c := 0) (e := 0)
                (by omega) (by omega) (by omega) (by omega)
              exact ⟨T, hT, by omega⟩
          · obtain ⟨T, hT, hs⟩ := sum_n_four_layers hp0 hp1 hp2 h1 h12_lt h3 h4
              (b := t - 6395) (a := 5) (c := 0) (e := 0)
              (by omega) (by omega) (by omega) (by omega)
            exact ⟨T, hT, by omega⟩

private lemma cov_m2_piece {p1 c0 a_lo a_hi t : ℕ}
    (h1 : 1283 ≤ p1) (h1_hi : p1 ≤ 2198)
    (ha_rng : (a_lo = 6 ∧ a_hi = 1146) ∨ (a_lo = 1161 ∧ a_hi = 2301))
    (hc0 : c0 = 0 ∨ c0 = 1 ∨ (3 ≤ c0 ∧ c0 ≤ 1146) ∨ (1158 ≤ c0 ∧ c0 ≤ 2301))
    (hc1 : c0 + 1 = 0 ∨ c0 + 1 = 1 ∨ (3 ≤ c0 + 1 ∧ c0 + 1 ≤ 1146) ∨ (1158 ≤ c0 + 1 ∧ c0 + 1 ≤ 2301))
    (hc3 : c0 + 3 = 0 ∨ c0 + 3 = 1 ∨ (3 ≤ c0 + 3 ∧ c0 + 3 ≤ 1146) ∨ (1158 ≤ c0 + 3 ∧ c0 + 3 ≤ 2301))
    (ht_lo : c0 * p1 + a_lo * 1279 ≤ t) (ht_hi : t ≤ c0 * p1 + a_hi * 1279) :
    ∃ b a c : ℕ,
      (b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ 1146) ∨ (1158 ≤ b ∧ b ≤ 2301)) ∧
      (a = 0 ∨ a = 1 ∨ (3 ≤ a ∧ a ≤ 1146) ∨ (1158 ≤ a ∧ a ≤ 2301)) ∧
      (c = 0 ∨ c = 1 ∨ (3 ≤ c ∧ c ≤ 1146) ∨ (1158 ≤ c ∧ c ≤ 2301)) ∧
      b + 1279 * a + p1 * c = t := by
  set u := t - c0 * p1
  set q := u / 1279
  set r := u % 1279
  have hu_eq : 1279 * q + r = u := Nat.div_add_mod u 1279
  have hr_lt : r < 1279 := Nat.mod_lt u (by decide)
  have hq_lo : a_lo ≤ q := by omega
  have hq_hi : q ≤ a_hi := by omega
  by_cases hr2 : r = 2
  · refine ⟨1281, q - 1, c0, by omega, by omega, hc0, ?_⟩
    have : p1 * c0 = c0 * p1 := mul_comm p1 c0
    omega
  · by_cases hrg : 1147 ≤ r ∧ r ≤ 1157
    · by_cases hp1_big : 1291 ≤ p1
      · refine ⟨r + 1279 - p1, q - 1, c0 + 1, by omega, by omega, hc1, ?_⟩
        have : p1 * (c0 + 1) = c0 * p1 + p1 := by ring
        omega
      · refine ⟨r + 3 * 1279 - 3 * p1, q - 3, c0 + 3, by omega, by omega, hc3, ?_⟩
        have : p1 * (c0 + 3) = c0 * p1 + 3 * p1 := by ring
        omega
    · refine ⟨r, q, c0, by omega, by omega, hc0, ?_⟩
      have : p1 * c0 = c0 * p1 := mul_comm p1 c0
      omega

private lemma cov_m2_band {p1 t : ℕ}
    (h1 : 1283 ≤ p1) (h1_hi : p1 ≤ 2198)
    (ht_lo : 7674 ≤ t) (ht_hi : t ≤ 2 * (1279 * p1) + 7674) :
    ∃ b a c : ℕ,
      (b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ 1146) ∨ (1158 ≤ b ∧ b ≤ 2301)) ∧
      (a = 0 ∨ a = 1 ∨ (3 ≤ a ∧ a ≤ 1146) ∨ (1158 ≤ a ∧ a ≤ 2301)) ∧
      (c = 0 ∨ c = 1 ∨ (3 ≤ c ∧ c ≤ 1146) ∨ (1158 ≤ c ∧ c ≤ 2301)) ∧
      b + 1279 * a + p1 * c = t := by
  by_cases hA : t ≤ 0 * p1 + 1146 * 1279
  · exact cov_m2_piece (c0 := 0) h1 h1_hi (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega) hA
  · by_cases hB : t ≤ 100 * p1 + 1146 * 1279
    · exact cov_m2_piece (c0 := 100) h1 h1_hi (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega) hB
    · by_cases hC : t ≤ 0 * p1 + 2301 * 1279
      · exact cov_m2_piece (c0 := 0) h1 h1_hi (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega) hC
      · by_cases hD : t ≤ 600 * p1 + 2301 * 1279
        · exact cov_m2_piece (c0 := 600) h1 h1_hi (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega) hD
        · by_cases hE : t ≤ 1200 * p1 + 2301 * 1279
          · exact cov_m2_piece (c0 := 1200) h1 h1_hi (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega) hE
          · by_cases hF : t ≤ 1800 * p1 + 2301 * 1279
            · exact cov_m2_piece (c0 := 1800) h1 h1_hi (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega) hF
            · exact cov_m2_piece (c0 := 2200) h1 h1_hi (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma cov_m2_full {p1 : ℕ}
    (hp0 : (1279 : ℕ).Prime) (hp1 : p1.Prime) (h1 : 1283 ≤ p1) (h1_hi : p1 ≤ 2198) :
    ∀ t, 7674 ≤ t → t ≤ 1146 * 1279 * p1 →
      ∃ T ⊆ (1155 * 1279 * p1).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht_lo ht_hi
  set Q := 1279 * p1
  have hQ_pos : 0 < Q := by dsimp only [Q]; omega
  by_cases hA : t ≤ 2 * Q + 7674
  · obtain ⟨b, a, c, hb, ha, hc, hsum⟩ := cov_m2_band h1 h1_hi ht_lo hA
    obtain ⟨T, hT, hs⟩ := sum_m2_layers hp0 hp1 h1 hb ha hc (e := 0) (by omega)
    exact ⟨T, hT, by omega⟩
  · by_cases hB : t ≤ 3 * Q + 7674
    · obtain ⟨b, a, c, hb, ha, hc, hsum⟩ := cov_m2_band h1 h1_hi (t := t - Q) (by omega) (by omega)
      obtain ⟨T, hT, hs⟩ := sum_m2_layers hp0 hp1 h1 hb ha hc (e := 1) (by omega)
      exact ⟨T, hT, by dsimp only [Q] at *; omega⟩
    · set e := (t - 7674) / Q
      set t' := t - Q * e
      have hQe_le : Q * e ≤ t - 7674 := Nat.mul_div_le (t - 7674) Q
      have he_lo : 3 ≤ e := (Nat.le_div_iff_mul_le hQ_pos).mpr (by omega)
      have he_hi : e ≤ 1146 := by
        have h1' : t - 7674 ≤ 1146 * Q := by
          have : 1146 * Q = 1146 * 1279 * p1 := by dsimp only [Q]; ring
          omega
        exact Nat.div_le_of_le_mul (by linarith)
      have ht'_lo : 7674 ≤ t' := by omega
      have ht'_hi : t' ≤ 2 * Q + 7674 := by
        have hmod := Nat.div_add_mod (t - 7674) Q
        have hmlt : (t - 7674) % Q < Q := Nat.mod_lt _ hQ_pos
        have : t' = 7674 + (t - 7674) % Q := by dsimp only [t', e]; omega
        omega
      obtain ⟨b, a, c, hb, ha, hc, hsum⟩ := cov_m2_band h1 h1_hi ht'_lo ht'_hi
      obtain ⟨T, hT, hs⟩ := sum_m2_layers hp0 hp1 h1 hb ha hc (e := e) (by omega)
      exact ⟨T, hT, by dsimp only [Q, t'] at *; omega⟩

/- ### Part 6: Prime lower bounds and full H1 closure -/

private lemma prime_eq_1279 {p : ℕ} (hp : p.Prime) (hlo : 1279 ≤ p) (hlt : p < 1283) : p = 1279 := by
  interval_cases p <;> first | rfl | norm_num at hp

private lemma prime_ge_1283 {p : ℕ} (hp : p.Prime) (h : 1281 ≤ p) : 1283 ≤ p := by
  by_contra hlt
  have : p < 1283 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1289 {p : ℕ} (hp : p.Prime) (h : 1285 ≤ p) : 1289 ≤ p := by
  by_contra hlt
  have : p < 1289 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1297 {p : ℕ} (hp : p.Prime) (h : 1293 ≤ p) : 1297 ≤ p := by
  by_contra hlt
  have : p < 1297 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma delta_mod9_ne_zero {p1 p2 p3 p4 : ℕ}
    (hp1_pr : p1.Prime) (hp2_pr : p2.Prime) (hp3_pr : p3.Prime) (hp4_pr : p4.Prime)
    (hp1_1283 : 1283 ≤ p1) (hp2_1289 : 1289 ≤ p2) (hp3_1291 : 1291 ≤ p3) (hp4_1297 : 1297 ≤ p4)
    (hAb : 2 * (1155 * 1279 * p1 * p2 * p3 * p4) <
        2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) :
    (2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) -
        2 * (1155 * 1279 * p1 * p2 * p3 * p4)) % 9 ≠ 0 := by
  set n := 1155 * 1279 * p1 * p2 * p3 * p4
  set S := 2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)
  intro h9d
  have h9_dvd_Δ : 9 ∣ S - 2 * n := Nat.dvd_of_mod_eq_zero h9d
  have h9s : 9 ∣ S := ⟨256 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by dsimp only [S]; ring⟩
  have h9_2n : 9 ∣ 2 * n := by
    rcases h9_dvd_Δ with ⟨a, ha⟩
    rcases h9s with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← hb, ← ha]
    exact (Nat.sub_sub_self (le_of_lt hAb)).symm
  have h9n : 9 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9_2n
  have h3m : 3 ∣ 385 * 1279 * p1 * p2 * p3 * p4 := by
    rcases h9n with ⟨k, hk⟩
    have hmul : 3 * (385 * 1279 * p1 * p2 * p3 * p4) = 3 * (3 * k) := by
      calc 3 * (385 * 1279 * p1 * p2 * p3 * p4) = n := by dsimp only [n]; ring
        _ = 9 * k := hk
        _ = 3 * (3 * k) := by ring
    exact ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul⟩
  have h3pr : (3 : ℕ).Prime := by decide
  rcases h3pr.dvd_mul.mp h3m with h3a | h3p4
  · rcases h3pr.dvd_mul.mp h3a with h3b | h3p3
    · rcases h3pr.dvd_mul.mp h3b with h3c | h3p2
      · rcases h3pr.dvd_mul.mp h3c with h3d | h3p1
        · exact (by norm_num : ¬ 3 ∣ 385 * 1279) h3d
        · have h3eq := (Nat.prime_dvd_prime_iff_eq h3pr hp1_pr).mp h3p1
          rw [← h3eq] at hp1_1283; exact absurd hp1_1283 (by decide)
      · have h3eq := (Nat.prime_dvd_prime_iff_eq h3pr hp2_pr).mp h3p2
        rw [← h3eq] at hp2_1289; exact absurd hp2_1289 (by decide)
    · have h3eq := (Nat.prime_dvd_prime_iff_eq h3pr hp3_pr).mp h3p3
      rw [← h3eq] at hp3_1291; exact absurd hp3_1291 (by decide)
  · have h3eq := (Nat.prime_dvd_prime_iff_eq h3pr hp4_pr).mp h3p4
    rw [← h3eq] at hp4_1297; exact absurd hp4_1297 (by decide)

private lemma close_1279_sf {n p1 p2 p3 p4 : ℕ}
    (hp0_pr : (1279 : ℕ).Prime) (hp1_pr : p1.Prime) (hp2_pr : p2.Prime) (hp3_pr : p3.Prime) (hp4_pr : p4.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3) (hp4_odd : Odd p4)
    (hp1_1283 : 1283 ≤ p1) (hp2_1289 : 1289 ≤ p2) (hp3_1291 : 1291 ≤ p3) (hp4_1297 : 1297 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_lt : n < 10 ^ 21) (hweird : n.Weird)
    (hn_sf : n = 1155 * 1279 * p1 * p2 * p3 * p4)
    (hsig_sf : ∑ d ∈ n.divisors, d =
        2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) : False := by
  have hn_pos : 0 < n := by rw [hn_sf]; positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  -- Abundance bounds: p1 <= 2198, p2 <= 2882, p3 <= 7556; size bound: p4 <= 317060
  have hp1_le : p1 ≤ 2198 := by
    by_contra hgt
    have hp1_ge : 2199 ≤ p1 := by omega
    have hle := sqfree_prod_le (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
      (b1 := 2199) (b2 := 2201) (b3 := 2203) (b4 := 2205)
      hp1_ge (by omega) (by omega) (by omega)
    rw [← hn_sf, ← hsig_sf] at hle
    have hconst : 2304 * 1280 * 2200 * 2202 * 2204 * 2206 ≤
        2 * (1155 * 1279 * 2199 * 2201 * 2203 * 2205) := by norm_num
    have h2 : (∑ d ∈ n.divisors, d) * (1155 * 1279 * 2199 * 2201 * 2203 * 2205) ≤
        (2 * n) * (1155 * 1279 * 2199 * 2201 * 2203 * 2205) := by
      calc (∑ d ∈ n.divisors, d) * (1155 * 1279 * 2199 * 2201 * 2203 * 2205)
          ≤ n * (2304 * 1280 * 2200 * 2202 * 2204 * 2206) := hle
        _ ≤ n * (2 * (1155 * 1279 * 2199 * 2201 * 2203 * 2205)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (1155 * 1279 * 2199 * 2201 * 2203 * 2205) := by ring
    have := Nat.le_of_mul_le_mul_right h2 (by positivity)
    omega
  have hp2_le : p2 ≤ 2882 := by
    by_contra hgt
    have hp2_ge : 2883 ≤ p2 := by omega
    have hle := sqfree_prod_le (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
      (b1 := 1283) (b2 := 2883) (b3 := 2885) (b4 := 2887)
      hp1_1283 hp2_ge (by omega) (by omega)
    rw [← hn_sf, ← hsig_sf] at hle
    have hconst : 2304 * 1280 * 1284 * 2884 * 2886 * 2888 ≤
        2 * (1155 * 1279 * 1283 * 2883 * 2885 * 2887) := by norm_num
    have h2 : (∑ d ∈ n.divisors, d) * (1155 * 1279 * 1283 * 2883 * 2885 * 2887) ≤
        (2 * n) * (1155 * 1279 * 1283 * 2883 * 2885 * 2887) := by
      calc (∑ d ∈ n.divisors, d) * (1155 * 1279 * 1283 * 2883 * 2885 * 2887)
          ≤ n * (2304 * 1280 * 1284 * 2884 * 2886 * 2888) := hle
        _ ≤ n * (2 * (1155 * 1279 * 1283 * 2883 * 2885 * 2887)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (1155 * 1279 * 1283 * 2883 * 2885 * 2887) := by ring
    have := Nat.le_of_mul_le_mul_right h2 (by positivity)
    omega
  have hp3_le : p3 ≤ 7556 := by
    by_contra hgt
    have hp3_ge : 7557 ≤ p3 := by omega
    have hle := sqfree_prod_le (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
      (b1 := 1283) (b2 := 1289) (b3 := 7557) (b4 := 7559)
      hp1_1283 hp2_1289 hp3_ge (by omega)
    rw [← hn_sf, ← hsig_sf] at hle
    have hconst : 2304 * 1280 * 1284 * 1290 * 7558 * 7560 ≤
        2 * (1155 * 1279 * 1283 * 1289 * 7557 * 7559) := by norm_num
    have h2 : (∑ d ∈ n.divisors, d) * (1155 * 1279 * 1283 * 1289 * 7557 * 7559) ≤
        (2 * n) * (1155 * 1279 * 1283 * 1289 * 7557 * 7559) := by
      calc (∑ d ∈ n.divisors, d) * (1155 * 1279 * 1283 * 1289 * 7557 * 7559)
          ≤ n * (2304 * 1280 * 1284 * 1290 * 7558 * 7560) := hle
        _ ≤ n * (2 * (1155 * 1279 * 1283 * 1289 * 7557 * 7559)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (1155 * 1279 * 1283 * 1289 * 7557 * 7559) := by ring
    have := Nat.le_of_mul_le_mul_right h2 (by positivity)
    omega
  have hp4_le : p4 ≤ 317060 := by
    by_contra hgt
    have hp4_ge : 317061 ≤ p4 := by omega
    have hlb : 1155 * 1279 * 1283 * 1289 * 1291 * 317061 ≤ n := by
      rw [hn_sf]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (1155 * 1279) hp1_1283) hp2_1289) hp3_1291) hp4_ge
    have hconst : 10 ^ 21 ≤ 1155 * 1279 * 1283 * 1289 * 1291 * 317061 := by norm_num
    omega
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have h2Δ_lt : 2 * Δ < n := by
    have hle := sqfree_prod_le (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4)
      (b1 := 1283) (b2 := 1289) (b3 := 1291) (b4 := 1297)
      hp1_1283 hp2_1289 hp3_1291 hp4_1297
    rw [← hn_sf, ← hsig_sf] at hle
    have hconst : 2 * (2304 * 1280 * 1284 * 1290 * 1292 * 1298) <
        5 * (1155 * 1279 * 1283 * 1289 * 1291 * 1297) := by norm_num
    have hlt : (2 * ∑ d ∈ n.divisors, d) * (1155 * 1279 * 1283 * 1289 * 1291 * 1297) <
        (5 * n) * (1155 * 1279 * 1283 * 1289 * 1291 * 1297) := by
      calc (2 * ∑ d ∈ n.divisors, d) * (1155 * 1279 * 1283 * 1289 * 1291 * 1297)
          = 2 * ((∑ d ∈ n.divisors, d) * (1155 * 1279 * 1283 * 1289 * 1291 * 1297)) := by ring
        _ ≤ 2 * (n * (2304 * 1280 * 1284 * 1290 * 1292 * 1298)) := Nat.mul_le_mul_left 2 hle
        _ = n * (2 * (2304 * 1280 * 1284 * 1290 * 1292 * 1298)) := by ring
        _ < n * (5 * (1155 * 1279 * 1283 * 1289 * 1291 * 1297)) := Nat.mul_lt_mul_of_pos_left hconst hn_pos
        _ = (5 * n) * (1155 * 1279 * 1283 * 1289 * 1291 * 1297) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    dsimp only [Δ]; omega
  -- Congruences Delta % 12 = 6 and Delta % 9 ≠ 0
  have hΔ_mod12 : Δ % 12 = 6 := by
    have h12s : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_sf]
      exact ⟨192 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩
    have h3n : 3 ∣ n := ⟨385 * 1279 * p1 * p2 * p3 * p4, by rw [hn_sf]; ring⟩
    have hodd_n : Odd n := by
      rw [hn_sf]
      have h1' : Odd (1155 * 1279) := by decide
      exact (((h1'.mul hp1_odd).mul hp2_odd).mul hp3_odd).mul hp4_odd
    rcases h12s with ⟨j, hj⟩
    rcases h3n with ⟨q3, hq3⟩
    rcases hodd_n with ⟨k, hk⟩
    dsimp only [Δ]; omega
  have hAb_raw : 2 * (1155 * 1279 * p1 * p2 * p3 * p4) <
      2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    rw [← hn_sf, ← hsig_sf]; exact hAb_div
  have hΔ_raw : Δ = 2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) -
      2 * (1155 * 1279 * p1 * p2 * p3 * p4) := by
    dsimp only [Δ]; rw [hsig_sf, hn_sf]
  have hΔ_mod9 : Δ % 9 ≠ 0 := by
    rw [hΔ_raw]
    exact delta_mod9_ne_zero hp1_pr hp2_pr hp3_pr hp4_pr hp1_1283 hp2_1289 hp3_1291 hp4_1297 hAb_raw
  -- Resolve Delta <= 7674 directly via 4-layer cover, and Delta >= 7674 via 3 prime lifts
  by_cases hlow : Δ ≤ 7674
  · obtain ⟨T, hT, hs⟩ := cov_low_mod12 hp0_pr hp1_pr hp2_pr hp3_pr hp4_pr hp1_odd
      hp1_1283 hp1_le hp2_1289 hp2_le hp3_1291 hp4_1297 hp12 hp23 hp34
      hAb_raw hΔ_raw hΔ_mod12 hΔ_mod9 hlow
    rw [← hn_sf] at hT
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)
  · have hΔ_ge : 7674 ≤ Δ := by omega
    set m2 := 1155 * 1279 * p1
    set m3 := m2 * p2
    set m4 := m3 * p3
    have hm2_pos : 0 < m2 := by dsimp only [m2]; positivity
    have hm3_pos : 0 < m3 := by dsimp only [m3]; positivity
    have hm4_pos : 0 < m4 := by dsimp only [m4]; positivity
    have hcov2 := cov_m2_full hp0_pr hp1_pr hp1_1283 hp1_le
    have hU2_ge : 1880536722 ≤ 1146 * 1279 * p1 := by
      have : 1146 * 1279 * 1283 = 1880536722 := by decide
      have := Nat.mul_le_mul_left (1146 * 1279) hp1_1283
      omega
    have hnd2 : ¬ p2 ∣ m2 := by
      intro hd; dsimp only [m2] at hd
      rcases hp2_pr.dvd_mul.mp hd with h1' | hp1'
      · rcases hp2_pr.dvd_mul.mp h1' with h1155 | h1279
        · exact not_dvd_1155_of_gt hp2_pr (by omega) h1155
        · have := (Nat.prime_dvd_prime_iff_eq hp2_pr hp0_pr).mp h1279; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp2_pr hp1_pr).mp hp1'; omega
    have hcov3 : ∀ t, 7674 ≤ t → t ≤ 1146 * 1279 * p1 * p2 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_prime_one hm2_pos (by omega) (by decide) hnd2 (by omega) hcov2
    have hU3_ge : 2424011834658 ≤ 1146 * 1279 * p1 * p2 := by
      have : 1880536722 * 1289 = 2424011834658 := by norm_num
      have := Nat.mul_le_mul hU2_ge hp2_1289
      omega
    have hnd3 : ¬ p3 ∣ m3 := by
      intro hd; dsimp only [m3, m2] at hd
      rcases hp3_pr.dvd_mul.mp hd with h2' | hp2'
      · rcases hp3_pr.dvd_mul.mp h2' with h1' | hp1'
        · rcases hp3_pr.dvd_mul.mp h1' with h1155 | h1279
          · exact not_dvd_1155_of_gt hp3_pr (by omega) h1155
          · have := (Nat.prime_dvd_prime_iff_eq hp3_pr hp0_pr).mp h1279; omega
        · have := (Nat.prime_dvd_prime_iff_eq hp3_pr hp1_pr).mp hp1'; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp3_pr hp2_pr).mp hp2'; omega
    have hcov4 : ∀ t, 7674 ≤ t → t ≤ 1146 * 1279 * p1 * p2 * p3 → ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_prime_one hm3_pos (by omega) (by decide) hnd3 (by omega) hcov3
    have hU4_ge : 2424011834658 ≤ 1146 * 1279 * p1 * p2 * p3 :=
      le_trans hU3_ge (Nat.le_mul_of_pos_right _ hp3_pr.pos)
    have hnd4 : ¬ p4 ∣ m4 := by
      intro hd; dsimp only [m4, m3, m2] at hd
      rcases hp4_pr.dvd_mul.mp hd with h3' | hp3'
      · rcases hp4_pr.dvd_mul.mp h3' with h2' | hp2'
        · rcases hp4_pr.dvd_mul.mp h2' with h1' | hp1'
          · rcases hp4_pr.dvd_mul.mp h1' with h1155 | h1279
            · exact not_dvd_1155_of_gt hp4_pr (by omega) h1155
            · have := (Nat.prime_dvd_prime_iff_eq hp4_pr hp0_pr).mp h1279; omega
          · have := (Nat.prime_dvd_prime_iff_eq hp4_pr hp1_pr).mp hp1'; omega
        · have := (Nat.prime_dvd_prime_iff_eq hp4_pr hp2_pr).mp hp2'; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp4_pr hp3_pr).mp hp3'; omega
    have hcov5 : ∀ t, 7674 ≤ t → t ≤ 1146 * 1279 * p1 * p2 * p3 * p4 →
        ∃ T ⊆ (m4 * p4).properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_prime_one hm4_pos (by omega) (by decide) hnd4 (by omega) hcov4
    have hΔ_le : Δ ≤ 1146 * 1279 * p1 * p2 * p3 * p4 := by
      have hratio : n ≤ 2 * (1146 * 1279 * p1 * p2 * p3 * p4) := by
        rw [hn_sf]
        have h1' : (1155 : ℕ) ≤ 2 * 1146 := by decide
        have hmul := Nat.mul_le_mul_right (1279 * p1 * p2 * p3 * p4) h1'
        calc 1155 * 1279 * p1 * p2 * p3 * p4 = 1155 * (1279 * p1 * p2 * p3 * p4) := by ring
          _ ≤ (2 * 1146) * (1279 * p1 * p2 * p3 * p4) := hmul
          _ = 2 * (1146 * 1279 * p1 * p2 * p3 * p4) := by ring
      omega
    obtain ⟨T, hT, hs⟩ := hcov5 Δ hΔ_ge hΔ_le
    have hm4p4 : m4 * p4 = n := hn_sf.symm
    rw [hm4p4] at hT
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

private lemma close_1279_h1 :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro xs ys hupper ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e5⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e7⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e11⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h4 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_eq : e3 = 1 := (hx1.2.2.2 rfl).symm
  have hx2_eq : x2 = 5 := hx2.2.1.symm
  have he5_eq : e5 = 1 := (hx2.2.2.2 rfl).symm
  have hx3_eq : x3 = 7 := hx3.2.1.symm
  have he7_eq : e7 = 1 := (hx3.2.2.2 rfl).symm
  have hx4_eq : x4 = 11 := hx4.2.1.symm
  have he11_eq : e11 = 1 := (hx4.2.2.2 rfl).symm
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst he5_eq; subst hx3_eq; subst he7_eq
  subst hx4_eq; subst he11_eq
  rcases ys with _ | ⟨⟨p0, a0⟩, _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩⟩ <;> try simp at hlen
  have hp0_lt : p0 < 1283 := by
    rcases hupper with h0 | hlt
    · omega
    · exact hlt (p0, a0) rfl
  simp only [List.foldr] at htail
  obtain ⟨hp0_lo, _, hp0_pr, _, ha0_pos, hp01, _, hp1_pr, hp1_odd, ha1_pos,
    hp12, _, hp2_pr, hp2_odd, ha2_pos, hp23, _, hp3_pr, hp3_odd, ha3_pos,
    hp34, _, hp4_pr, hp4_odd, ha4_pos, _⟩ := htail
  have hp0_eq : p0 = 1279 := prime_eq_1279 hp0_pr hp0_lo hp0_lt
  subst hp0_eq
  have hp1_1283 : 1283 ≤ p1 := prime_ge_1283 hp1_pr hp01
  have hp2_1289 : 1289 ≤ p2 := prime_ge_1289 hp2_pr (by omega)
  have hp3_1291 : 1291 ≤ p3 := by omega
  have hp4_1297 : 1297 ≤ p4 := prime_ge_1297 hp4_pr (by omega)
  have hn_eq : n = 1155 * 1279 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1279 a0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3s : sigmaPE 3 1 = 4 := by decide
    have h5s : sigmaPE 5 1 = 6 := by decide
    have h7s : sigmaPE 7 1 = 8 := by decide
    have h11s : sigmaPE 11 1 = 12 := by decide
    rw [h3s, h5s, h7s, h11s]; ring
  -- All exponents forced to 1 by n < 10^21
  have hpow0 : 1279 ≤ 1279 ^ a0 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1279) ha0_pos
  have hpow1 : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_pr.pos ha1_pos
  have hpow2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_pr.pos ha2_pos
  have hpow3 : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_pr.pos ha3_pos
  have hpow4 : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_pr.pos ha4_pos
  have hbig_sq : 10 ^ 21 ≤ 1155 * 1279 * 1283 * 1289 * 1291 * 1297 * 1279 := by norm_num
  have ha0_eq : a0 = 1 := by
    by_contra hne
    have hsq : 1279 * 1279 ≤ 1279 ^ a0 := by simpa [pow_two] using Nat.pow_le_pow_right (by decide : 0 < 1279) (by omega : 2 ≤ a0)
    have hlb : 1155 * (1279 * 1279) * 1283 * 1289 * 1291 * 1297 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1155 hsq) (le_trans hp1_1283 hpow1)) (le_trans hp2_1289 hpow2))
        (le_trans hp3_1291 hpow3)) (le_trans hp4_1297 hpow4)
    have hre : 1155 * (1279 * 1279) * 1283 * 1289 * 1291 * 1297 =
        1155 * 1279 * 1283 * 1289 * 1291 * 1297 * 1279 := by ring
    omega
  have ha1_eq : a1 = 1 := by
    by_contra hne
    have hsq : 1283 * 1279 ≤ p1 ^ a1 := le_trans (Nat.mul_le_mul hp1_1283 (by omega : 1279 ≤ p1))
      (by simpa [pow_two] using Nat.pow_le_pow_right hp1_pr.pos (by omega : 2 ≤ a1))
    have hlb : 1155 * 1279 * (1283 * 1279) * 1289 * 1291 * 1297 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1155 hpow0) hsq) (le_trans hp2_1289 hpow2))
        (le_trans hp3_1291 hpow3)) (le_trans hp4_1297 hpow4)
    have hre : 1155 * 1279 * (1283 * 1279) * 1289 * 1291 * 1297 =
        1155 * 1279 * 1283 * 1289 * 1291 * 1297 * 1279 := by ring
    omega
  have ha2_eq : a2 = 1 := by
    by_contra hne
    have hsq : 1289 * 1279 ≤ p2 ^ a2 := le_trans (Nat.mul_le_mul hp2_1289 (by omega : 1279 ≤ p2))
      (by simpa [pow_two] using Nat.pow_le_pow_right hp2_pr.pos (by omega : 2 ≤ a2))
    have hlb : 1155 * 1279 * 1283 * (1289 * 1279) * 1291 * 1297 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1155 hpow0) (le_trans hp1_1283 hpow1)) hsq)
        (le_trans hp3_1291 hpow3)) (le_trans hp4_1297 hpow4)
    have hre : 1155 * 1279 * 1283 * (1289 * 1279) * 1291 * 1297 =
        1155 * 1279 * 1283 * 1289 * 1291 * 1297 * 1279 := by ring
    omega
  have ha3_eq : a3 = 1 := by
    by_contra hne
    have hsq : 1291 * 1279 ≤ p3 ^ a3 := le_trans (Nat.mul_le_mul hp3_1291 (by omega : 1279 ≤ p3))
      (by simpa [pow_two] using Nat.pow_le_pow_right hp3_pr.pos (by omega : 2 ≤ a3))
    have hlb : 1155 * 1279 * 1283 * 1289 * (1291 * 1279) * 1297 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1155 hpow0) (le_trans hp1_1283 hpow1))
        (le_trans hp2_1289 hpow2)) hsq) (le_trans hp4_1297 hpow4)
    have hre : 1155 * 1279 * 1283 * 1289 * (1291 * 1279) * 1297 =
        1155 * 1279 * 1283 * 1289 * 1291 * 1297 * 1279 := by ring
    omega
  have ha4_eq : a4 = 1 := by
    by_contra hne
    have hsq : 1297 * 1279 ≤ p4 ^ a4 := le_trans (Nat.mul_le_mul hp4_1297 (by omega : 1279 ≤ p4))
      (by simpa [pow_two] using Nat.pow_le_pow_right hp4_pr.pos (by omega : 2 ≤ a4))
    have hlb : 1155 * 1279 * 1283 * 1289 * 1291 * (1297 * 1279) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1155 hpow0) (le_trans hp1_1283 hpow1))
        (le_trans hp2_1289 hpow2)) (le_trans hp3_1291 hpow3)) hsq
    have hre : 1155 * 1279 * 1283 * 1289 * 1291 * (1297 * 1279) =
        1155 * 1279 * 1283 * 1289 * 1291 * 1297 * 1279 := by ring
    omega
  subst ha0_eq; subst ha1_eq; subst ha2_eq; subst ha3_eq; subst ha4_eq
  have hn_sf : n = 1155 * 1279 * p1 * p2 * p3 * p4 := by simpa only [pow_one] using hn_eq
  have hsig_sf : ∑ d ∈ n.divisors, d =
      2304 * 1280 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    have h1s : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    simpa only [h1s] using hsig_eq
  exact close_1279_sf hp0_pr hp1_pr hp2_pr hp3_pr hp4_pr hp1_odd hp2_odd hp3_odd hp4_odd
    hp1_1283 hp2_1289 hp3_1291 hp4_1297 hp12 hp23 hp34 hn_lt hweird hn_sf hsig_sf

end Erdos470Box1155Band1279H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 :=
  Erdos470Box1155Band1279H1.close_1279_h1
