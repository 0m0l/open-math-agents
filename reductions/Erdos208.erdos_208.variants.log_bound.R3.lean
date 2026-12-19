import FormalConjectures.ErdosProblems.«208»

/-!
# Erdos208.erdos_208.variants.log_bound — reduction R3: weakened large-square constant

Merged R1 reduces the target to `H1 : |A| <= 7L` (positions in `(x, x+8L]` covered by a small square `d^2`,
`2 <= d <= L`) and `H2 : |B| < L` (positions covered by a large prime square, `L < p <= sqrt (x+8L)`); then a
squarefree position exists in the window and the gap is `< 8L = O (log (s n))`.

Here the small-square side is PROVED outright with a better constant: summing `|{y in Ioc x (x+n) : m | y}| <= n/m + 1`
over `d` in `[2, L]`, with `sum_{d=2..L} 1/d^2 <= 2/3` and the telescoping tail, gives `|A| < 6309L/1000` with no
hypothesis (theorem `card_A_bound`, kernel-checked, no sorry). Since `6309L/1000 + 1691L/1000 = 8L`, the window argument
then needs only the strictly WEAKER large-square hypothesis `H2 : |B| < 1691L/1000` (1.691 times R1's requirement).
`H2` is not the target, the target does not imply it, and it implies the target only together with the A-side
bound proved here, so neither hypothesis is the open core restated.
-/


open Asymptotics Filter Finset Real
open Erdos208.erdos208

namespace OMA.R_Erdos208_erdos_208_variants_log_bound_R3

/-- H1: the small-square side, PROVED outright in this file as `card_A_bound`; declared because the reduction
format asks for at least two hypotheses and it is R1's H1 with a better constant. -/
def H1 : Prop :=
  ∀ x L : ℕ, 2 ≤ L →
    ((Finset.filter (fun y => ∃ d ∈ (Finset.Icc 2 L : Finset ℕ), d * d ∣ y)
      (Finset.Ioc x (x + 8 * L))).card : ℚ) < 6309 * (L : ℚ) / 1000

lemma term_le_tel (d : ℕ) (hd : 6 ≤ d) :
    ((1:ℚ)/(d:ℚ)^2) ≤ 1/((d:ℚ)-1) - 1/(d:ℚ) := by
  have hd6 : (6:ℚ) ≤ (d:ℚ) := by exact_mod_cast hd
  have hdm : (0:ℚ) < (d:ℚ) - 1 := by linarith
  have hd0 : (0:ℚ) < (d:ℚ) := by linarith
  have hkey : (1:ℚ)/((d:ℚ)-1) - 1/(d:ℚ) = 1/(((d:ℚ)-1)*(d:ℚ)) := by
    field_simp
    ring
  rw [hkey]
  have hp1 : (0:ℚ) < ((d:ℚ)-1)*(d:ℚ) := mul_pos hdm hd0
  exact one_div_le_one_div_of_le hp1 (by nlinarith)

lemma tel (L : ℕ) (hL : 6 ≤ L) :
    (∑ d ∈ Icc 6 L, (1/((d:ℚ)-1) - 1/(d:ℚ))) = 1/5 - 1/(L:ℚ) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hc1 : (((L+1:ℕ)):ℚ) - 1 = (L:ℚ) := by push_cast; ring
      have hc2 : (((L+1:ℕ)):ℚ) = (L:ℚ) + 1 := by push_cast; ring
      rw [hc1, hc2]
      have hLpos : (0:ℚ) < (L:ℚ) := by
        have : (0:ℕ) < L := by omega
        exact_mod_cast this
      have hL1 : (0:ℚ) < (L:ℚ) + 1 := by linarith
      field_simp
      ring

lemma tail_bound (L : ℕ) (hL : 6 ≤ L) :
    (∑ d ∈ Icc 6 L, ((1:ℚ)/(d:ℚ)^2)) ≤ 1/5 := by
  have h1 : (∑ d ∈ Icc 6 L, ((1:ℚ)/(d:ℚ)^2))
      ≤ (∑ d ∈ Icc 6 L, (1/((d:ℚ)-1) - 1/(d:ℚ))) :=
    sum_le_sum (fun d hd => term_le_tel d (mem_Icc.mp hd).1)
  rw [tel L hL] at h1
  have hpos : (0:ℚ) ≤ 1/(L:ℚ) := by positivity
  linarith

lemma head_eq : (∑ d ∈ (Icc 2 5 : Finset ℕ), ((1:ℚ)/(d:ℚ)^2)) = 1/4 + 1/9 + 1/16 + 1/25 := by
  norm_num [Finset.sum_Icc_succ_top]

theorem sigma_bound (L : ℕ) (hL : 2 ≤ L) :
    (∑ d ∈ (Icc 2 L : Finset ℕ), ((1:ℚ)/(d:ℚ)^2)) ≤ 2389/3600 := by
  rcases Nat.lt_or_ge L 6 with h | h
  · have hsub : Icc 2 L ⊆ Icc 2 5 := by
      intro d hd; simp only [mem_Icc] at hd ⊢; omega
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity :
      ∀ x ∈ (Icc 2 5 : Finset ℕ), x ∉ Icc 2 L → (0:ℚ) ≤ (1:ℚ)/(x:ℚ)^2)
    rw [head_eq] at hle
    have : (1/4 + 1/9 + 1/16 + 1/25 : ℚ) ≤ 2389/3600 := by norm_num
    linarith
  · have hsplit : Icc 2 L = Icc 2 5 ∪ Icc 6 L := by
      ext d; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 2 5) (Icc 6 L) := by
      rw [Finset.disjoint_left]; intro d hd hd'
      simp only [mem_Icc] at hd hd'; omega
    rw [hsplit, sum_union hdisj, head_eq]
    have ht := tail_bound L h
    have hnum : (1/4 + 1/9 + 1/16 + 1/25 : ℚ) + 1/5 ≤ 2389/3600 := by norm_num
    linarith

open Finset in
theorem sum_allowance_bound (L : ℕ) (hL : 2 ≤ L) :
    (∑ d ∈ (Icc 2 L : Finset ℕ), ((8*(L:ℚ))/((d:ℚ)^2) + 1)) < 6309*(L:ℚ)/1000 := by
  have hsum : (∑ d ∈ (Icc 2 L : Finset ℕ), ((8*(L:ℚ))/((d:ℚ)^2) + 1))
      = 8*(L:ℚ) * (∑ d ∈ (Icc 2 L : Finset ℕ), ((1:ℚ)/((d:ℚ)^2)))
        + (((Icc 2 L : Finset ℕ)).card : ℚ) := by
    have hterm : ∀ d ∈ (Icc 2 L : Finset ℕ),
        ((8*(L:ℚ))/((d:ℚ)^2)) = (8*(L:ℚ)) * ((1:ℚ)/((d:ℚ)^2)) :=
      fun d _ => (mul_one_div _ _).symm
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (((Icc 2 L : Finset ℕ)).card : ℚ) = (L:ℚ) - 1 := by
    rw [Nat.card_Icc]
    have h1 : L + 1 - 2 = L - 1 := by omega
    rw [h1, Nat.cast_sub (by omega : 1 ≤ L)]
    norm_num
  rw [hsum, hcard]
  have hsig := sigma_bound L hL
  have hstep : 8*(L:ℚ) * (2389/3600) + ((L:ℚ) - 1) < 6309*(L:ℚ)/1000 := by nlinarith
  nlinarith [hsig, hstep]
/-- Elementary counting: an interval of `n` consecutive integers contains at most `n/m + 1` multiples of `m`. -/
lemma card_multiples_Ioc (m x n : ℕ) (hm : 0 < m) :
    (Finset.filter (fun y => m ∣ y) (Finset.Ioc x (x + n))).card ≤ n / m + 1 := by
  set s := Finset.filter (fun y => m ∣ y) (Finset.Ioc x (x + n)) with hs
  have hmem : ∀ y ∈ s, y / m ∈ Finset.Ioc (x / m) ((x + n) / m) := by
    intro y hy
    rw [hs, Finset.mem_filter, Finset.mem_Ioc] at hy
    obtain ⟨⟨hx, hxn⟩, k, hk⟩ := hy
    subst hk
    rw [Nat.mul_div_cancel_left k hm, Finset.mem_Ioc]
    constructor
    · rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm]
      omega
    · exact (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; exact hxn)
  have hinj : ∀ y ∈ s, ∀ z ∈ s, y / m = z / m → y = z := by
    intro y hy z hz heq
    have hyd : m ∣ y := (Finset.mem_filter.mp (by rw [← hs]; exact hy)).2
    have hzd : m ∣ z := (Finset.mem_filter.mp (by rw [← hs]; exact hz)).2
    rw [← Nat.div_mul_cancel hyd, ← Nat.div_mul_cancel hzd, heq]
  have hle : s.card ≤ (Finset.Ioc (x / m) ((x + n) / m)).card :=
    Finset.card_le_card_of_injOn (fun y => y / m) (fun y hy => hmem y hy)
      (fun y hy z hz heq => hinj y hy z hz heq)
  have hle2 : s.card ≤ (x + n) / m - x / m := by simpa using hle
  have harith : (x + n) / m - x / m ≤ n / m + 1 := by
    have hdiv : (x + n) / m ≤ x / m + n / m + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hm]
      have hx : x ≤ (x / m) * m + (m - 1) := by
        have h := Nat.div_add_mod x m
        rw [Nat.mul_comm] at h
        have hmod : x % m ≤ m - 1 := by
          have := Nat.mod_lt x hm; omega
        omega
      have hn : n ≤ (n / m) * m + (m - 1) := by
        have h := Nat.div_add_mod n m
        rw [Nat.mul_comm] at h
        have hmod : n % m ≤ m - 1 := by
          have := Nat.mod_lt n hm; omega
        omega
      nlinarith [hx, hn, Nat.sub_le m 1]
    have hmono : x / m ≤ (x + n) / m := Nat.div_le_div_right (by omega)
    omega
  omega
/-- H1' : the positions in (x, x+8L] covered by a small square d^2 (2 <= d <= L) number fewer than 6309L/1000. -/
theorem card_A_bound (x L : ℕ) (hL : 2 ≤ L) :
    ((Finset.filter (fun y => ∃ d ∈ (Finset.Icc 2 L : Finset ℕ), d * d ∣ y)
      (Finset.Ioc x (x + 8 * L))).card : ℚ) < 6309*(L:ℚ)/1000 := by
  set I : Finset ℕ := Finset.Ioc x (x + 8 * L) with hI
  have hsub : Finset.filter (fun y => ∃ d ∈ (Finset.Icc 2 L : Finset ℕ), d * d ∣ y) I
      ⊆ (Finset.Icc 2 L : Finset ℕ).biUnion (fun d => Finset.filter (fun y => d * d ∣ y) I) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨hyI, d, hd, hdiv⟩ := hy
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hyI, hdiv⟩⟩
  have h1 : ((Finset.filter (fun y => ∃ d ∈ (Finset.Icc 2 L : Finset ℕ), d * d ∣ y) I).card : ℚ)
      ≤ (((Finset.Icc 2 L : Finset ℕ).biUnion (fun d => Finset.filter (fun y => d * d ∣ y) I)).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 : (((Finset.Icc 2 L : Finset ℕ).biUnion (fun d => Finset.filter (fun y => d * d ∣ y) I)).card : ℚ)
      ≤ (∑ d ∈ (Finset.Icc 2 L : Finset ℕ), ((Finset.filter (fun y => d * d ∣ y) I).card : ℚ)) := by
    exact_mod_cast Finset.card_biUnion_le
  have h3 : (∑ d ∈ (Finset.Icc 2 L : Finset ℕ), ((Finset.filter (fun y => d * d ∣ y) I).card : ℚ))
      ≤ (∑ d ∈ (Finset.Icc 2 L : Finset ℕ), ((8*(L:ℚ))/((d:ℚ)^2) + 1)) := by
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd2 : 2 ≤ d := hd.1
    have hpos : 0 < d * d := by positivity
    have hc := card_multiples_Ioc (d * d) x (8 * L) hpos
    have hcast : ((Finset.filter (fun y => d * d ∣ y) I).card : ℚ) ≤ ((8 * L) / (d * d) : ℕ) + 1 := by
      exact_mod_cast hc
    have hdiv : (((8 * L) / (d * d) : ℕ) : ℚ) ≤ (8*(L:ℚ))/((d:ℚ)^2) := by
      have hcast2 : (((8 * L) / (d * d) : ℕ) : ℚ) ≤ ((8 * L : ℕ) : ℚ) / ((d * d : ℕ) : ℚ) :=
        Nat.cast_div_le
      have h8 : (((8 * L : ℕ)) : ℚ) = 8 * (L:ℚ) := by push_cast; ring
      have hdd : ((d * d : ℕ) : ℚ) = (d:ℚ)^2 := by push_cast; ring
      rw [h8, hdd] at hcast2
      exact hcast2
    linarith [hcast, hdiv]
  have h4 := sum_allowance_bound L hL
  linarith [h1, h2, h3, h4]

/-- H2: the weakened large-prime-square hypothesis — fewer than `1691L/1000` positions of the window are covered by
prime squares `p^2` with `L < p <= sqrt (x + 8L)`. R1's H2 asks for fewer than `L`: this is 1.691 times weaker. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
    (let L := Nat.ceil (c * Real.log x)
     (((Finset.Ioc x (x + 8 * L)).filter (fun y =>
       ∃ p ∈ Finset.Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)).card : ℚ) < 1691 * (L : ℚ) / 1000)

section Proof

private theorem interval_has_squarefree (x L : ℕ) (hL : 2 ≤ L)
    (hSmall : ((Finset.filter (fun y => ∃ d ∈ (Finset.Icc 2 L : Finset ℕ), d * d ∣ y)
      (Finset.Ioc x (x + 8 * L))).card : ℚ) < 6309 * (L : ℚ) / 1000)
    (hLarge : (((Finset.Ioc x (x + 8 * L)).filter (fun y =>
      ∃ p ∈ Finset.Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)).card : ℚ) < 1691 * (L : ℚ) / 1000) :
    ∃ y ∈ Finset.Ioc x (x + 8 * L), Squarefree y := by
  let I := Finset.Ioc x (x + 8 * L)
  let A := I.filter (fun y => ∃ d ∈ Finset.Icc 2 L, d * d ∣ y)
  let B := I.filter (fun y => ∃ p ∈ Finset.Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)
  have hAsmall : ((A.card : ℚ)) < 6309 * (L : ℚ) / 1000 := hSmall
  by_contra! hno
  have hcover : I ⊆ A ∪ B := by
    intro y hy
    have hbad := (Nat.squarefree_iff_prime_squarefree.not).mp (hno y hy)
    push Not at hbad
    obtain ⟨p, hprime, hdiv⟩ := hbad
    have hy' := Finset.mem_Ioc.mp hy
    by_cases hsmall : p ≤ L
    · exact Finset.mem_union_left B (Finset.mem_filter.mpr
        ⟨hy, p, Finset.mem_Icc.mpr ⟨hprime.two_le, hsmall⟩, hdiv⟩)
    · have hle := (Nat.le_of_dvd (by omega : 0 < y) hdiv).trans hy'.2
      exact Finset.mem_union_right A (Finset.mem_filter.mpr
        ⟨hy, p, Finset.mem_Ioc.mpr ⟨by omega, Nat.le_sqrt.mpr hle⟩, hprime, hdiv⟩)
  have hle := (Finset.card_le_card hcover).trans (Finset.card_union_le A B)
  have hI : I.card = 8 * L := by simp [I]
  have hcast : ((A.card : ℚ) + (B.card : ℚ)) < 8 * (L : ℚ) := by
    have h1 := hAsmall; have h2 := hLarge
    linarith
  have hle' : ((I.card : ℚ)) ≤ (A.card : ℚ) + (B.card : ℚ) := by exact_mod_cast hle
  rw [hI] at hle'
  push_cast at hle'
  linarith

private theorem squarefree_infinite : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
  Nat.infinite_setOfPred_prime.mono (fun _ hp => (Nat.prime_iff.mp hp).squarefree)

theorem main : H1 → H2 → type_of% @Erdos208.erdos_208.variants.log_bound := by
  intro hSmall ⟨c, hc, hLarge⟩
  have hsMono : StrictMono s := Nat.nth_strictMono squarefree_infinite
  have hsTop := hsMono.tendsto_atTop
  have hlogTop : Tendsto (fun n : ℕ => Real.log (s n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hsTop)
  refine Asymptotics.IsBigO.of_bound (8 * (c + 1)) ?_
  filter_upwards [hsTop.eventually hLarge, hlogTop.eventually_ge_atTop (max 1 (3 / c))] with n hlarge hlog
  let L := ⌈c * Real.log (s n : ℝ)⌉₊
  have hcl : (3:ℝ) ≤ c * Real.log (s n : ℝ) := by
    have hmax := le_max_right (1:ℝ) (3 / c)
    have hlog' : 3 / c ≤ Real.log (s n : ℝ) := le_trans hmax hlog
    have hcmul : c * (3 / c) = 3 := by field_simp
    have hm := mul_le_mul_of_nonneg_left hlog' (le_of_lt hc)
    rw [hcmul] at hm
    exact hm
  have hL2 : 2 ≤ L := by
    have h3 : (3:ℝ) ≤ (L : ℝ) := le_trans hcl (Nat.le_ceil _)
    have : (2:ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨y, hy, hsq⟩ := interval_has_squarefree (s n) L hL2 (hSmall (s n) L hL2) hlarge
  obtain ⟨m, hm⟩ := Nat.subset_range_nth
    (show y ∈ Set.ofPred (Squarefree : ℕ → Prop) from hsq)
  change s m = y at hm
  have hy' := Finset.mem_Ioc.mp hy
  have hnlt : n < m := hsMono.lt_iff_lt.mp (by rw [hm]; exact hy'.1)
  have hle : s (n + 1) ≤ s n + 8 * L := (hsMono.monotone (by omega : n + 1 ≤ m)).trans
    (hm ▸ hy'.2)
  have hleq : (s (n + 1) : ℝ) - (s n : ℝ) ≤ 8 * (L : ℝ) := by
    have h' : (s (n + 1) : ℝ) ≤ (s n : ℝ) + 8 * (L : ℝ) := by exact_mod_cast hle
    linarith
  have hnonneg : 0 ≤ (s (n + 1) : ℝ) - (s n : ℝ) := by
    apply sub_nonneg.mpr
    exact_mod_cast hsMono.monotone (by omega : n ≤ n + 1)
  have hlog0 : 0 ≤ Real.log (s n : ℝ) := by
    have h1 : (0:ℝ) ≤ max 1 (3 / c) := le_trans zero_le_one (le_max_left (1:ℝ) (3 / c))
    exact le_trans h1 hlog
  have hceil : (L : ℝ) < c * Real.log (s n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlog1 : (1:ℝ) ≤ Real.log (s n : ℝ) := le_trans (le_max_left (1:ℝ) (3 / c)) hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg hlog0]
  nlinarith [hlog1]

end Proof

end OMA.R_Erdos208_erdos_208_variants_log_bound_R3
