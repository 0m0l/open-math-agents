import OMAStatements.S_oeis_a158979

/-!
# A158979 via local roots and two ranges of the Möbius sum

Credit: @teamwong111

Write N = (D!)^15. On [N,2N), average the identity
  -Λ(m) = ∑_{d ∣ m} μ(d) log d
with m = f(i). Below D inclusive each period divides N, so this part of
the mean is exactly a sum of local root densities. The two remaining
ranges are separated at the length N of the interval.

The progressions mod 7 exclude cubes. Fermat's descent excludes squares.
Consequently a nonprime with nonzero weight has exponent at least five.
The proof bounds their total weight by 102400 (D!)^14 using only size
and injectivity. The exponent 15 leaves room for the elementary bounds
on the number of possible exponents and the weight of each power.

All three estimates below are hypotheses. In particular cancellation for
divisors larger than the length of the interval remains an open input.
-/

namespace OMA.R_oeis_a158979_R2

open Finset
open scoped ArithmeticFunction

/-- The local sum, with each root counted once per period, is bounded
away from zero on the negative side along unbounded cutoffs. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, (f = (fun i => (7*i+1)^4 + (7*i+2)^4) ∨
    ∃ a : ℕ, 0 < a ∧ f = (fun i => a^4 + (7*i + if a % 7 = 0 then 2 else 1)^4)) →
  ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, ∃ D : ℕ, L ≤ D ∧
    (∑ d ∈ Icc 1 D, (∑ i ∈ range d, if d ∣ f i then (ArithmeticFunction.moebius d : ℝ) * Real.log d else 0) /
      (d : ℝ)) < -c

/-- One-sided cancellation for intermediate divisors up to the interval length. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, (f = (fun i => (7*i+1)^4 + (7*i+2)^4) ∨
    ∃ a : ℕ, 0 < a ∧ f = (fun i => a^4 + (7*i + if a % 7 = 0 then 2 else 1)^4)) →
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ D : ℕ, L ≤ D →
    let N := D.factorial ^ 15
    (∑ i ∈ range N, ∑ d ∈ (f (N+i)).divisors with D < d ∧ d ≤ N,
      (ArithmeticFunction.moebius d : ℝ) * Real.log d) ≤ ε * N

/-- One-sided cancellation for divisors longer than the interval. -/
def H3 : Prop :=
  ∀ f : ℕ → ℕ, (f = (fun i => (7*i+1)^4 + (7*i+2)^4) ∨
    ∃ a : ℕ, 0 < a ∧ f = (fun i => a^4 + (7*i + if a % 7 = 0 then 2 else 1)^4)) →
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ D : ℕ, L ≤ D →
    let N := D.factorial ^ 15
    (∑ i ∈ range N, ∑ d ∈ (f (N+i)).divisors with N < d,
      (ArithmeticFunction.moebius d : ℝ) * Real.log d) ≤ ε * N

lemma noncube (a x y : ℕ) (hx : x % 7 = if a % 7 = 0 then 2 else 1) :
    a ^ 4 + x ^ 4 ≠ y ^ 3 := by
  have h : ∀ u v : Fin 7,
      (u.val ^ 4 + (if u.val = 0 then 2 else 1) ^ 4) % 7 ≠ v.val ^ 3 % 7 := by decide
  intro he
  apply h ⟨a % 7, Nat.mod_lt _ (by decide)⟩ ⟨y % 7, Nat.mod_lt _ (by decide)⟩
  change ((a % 7) ^ 4 + (if a % 7 = 0 then 2 else 1) ^ 4) % 7 = (y % 7) ^ 3 % 7
  rw [← hx, Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, he, ← Nat.pow_mod]

lemma adjacent_noncube (x y : ℕ) (hx : x % 7 = 1) :
    x ^ 4 + (x + 1) ^ 4 ≠ y ^ 3 := by
  have h : ∀ v : Fin 7, (1 ^ 4 + 2 ^ 4) % 7 ≠ v.val ^ 3 % 7 := by decide
  intro he
  apply h ⟨y % 7, Nat.mod_lt _ (by decide)⟩
  have hx' : (x + 1) % 7 = 2 := by rw [Nat.add_mod, hx]
  change (1 ^ 4 + 2 ^ 4) % 7 = (y % 7) ^ 3 % 7
  rw [← hx, ← hx', Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, he, ← Nat.pow_mod]

lemma higher_power (n : ℕ) (hp : IsPrimePow n) (hn : ¬ n.Prime)
    (hs : ∀ y : ℕ, n ≠ y ^ 2) (hc : ∀ y : ℕ, n ≠ y ^ 3) :
    ∃ p k : ℕ, p.Prime ∧ 5 ≤ k ∧ n = p ^ k := by
  obtain ⟨p, k, hpr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hp
  refine ⟨p, k, hpr, ?_, rfl⟩
  by_contra! hk'
  interval_cases k
  · exact hn (by simpa using hpr)
  · exact hs p rfl
  · exact hc p rfl
  · exact hs (p ^ 2) (by ring)

/-- An elementary bound for all the nonprime contributions to a Mangoldt sum.
The two size bounds control the bases and the exponents respectively. -/
lemma weight_bound (t : ℕ) (g : ℕ → ℕ) (hmono : Function.Injective g)
    (hs : ∀ i y : ℕ, g i ≠ y ^ 2) (hc : ∀ i y : ℕ, g i ≠ y ^ 3)
    (hsize : ∀ i ∈ range (t ^ 15), g i ≤ (16 * t ^ 12) ^ 5)
    (hn : ∀ i ∈ range (t ^ 15), ¬ (g i).Prime) :
    (∑ i ∈ range (t ^ 15), Λ (g i)) ≤ 102400 * (t : ℝ) ^ 14 := by
  classical
  have hexp : (16 * t ^ 12) ^ 5 ≤ 2 ^ (80 * t) := by
    have h : 16 * t ^ 12 ≤ 2 ^ (16 * t) := by
      by_cases ht : t = 0
      · simp [ht]
      calc
        _ ≤ 2 ^ 4 * (2 ^ t) ^ 12 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 12)
        _ = 2 ^ (4 + t * 12) := by rw [pow_add, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.pow_le_pow_left h 5).trans_eq (by rw [← pow_mul]; ring_nf)
  let S := (range (t ^ 15)).filter (fun i => IsPrimePow (g i))
  let B := Icc 1 (16 * t ^ 12) ×ˢ Icc 1 (80 * t)
  have hsub : S.image g ⊆ B.image (fun z => z.1 ^ z.2) := by
    intro n h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    obtain ⟨hit, hip⟩ := mem_filter.mp hi
    obtain ⟨p, k, hpr, hk, hpk⟩ :=
      higher_power _ hip (hn i hit) (hs i) (hc i)
    have he := hsize i hit
    rw [hpk] at he
    have hbase : p ≤ 16 * t ^ 12 :=
      (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
        ((Nat.pow_le_pow_right hpr.pos hk).trans he)
    have hk' : k ≤ 80 * t :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.pow_le_pow_left hpr.two_le k).trans (he.trans hexp))
    exact mem_image.mpr ⟨(p, k), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hpr.pos, hbase⟩, mem_Icc.mpr ⟨by omega, hk'⟩⟩, hpk.symm⟩
  have hcard : S.card ≤ 16 * t ^ 12 * (80 * t) := by
    have hh := (card_le_card hsub).trans card_image_le
    simpa [card_image_of_injective _ hmono, B] using hh
  have hw : ∀ i ∈ S, Λ (g i) ≤ (80 : ℝ) * t := by
    intro i hi
    obtain ⟨hit, hip⟩ := mem_filter.mp hi
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    have hg : 0 < (g i : ℝ) := by exact_mod_cast hip.pos
    have hb : (g i : ℝ) ≤ (2 : ℝ) ^ (80 * t) := by exact_mod_cast (hsize i hit).trans hexp
    refine (Real.log_le_log hg hb).trans ?_
    rw [Real.log_pow]
    push_cast
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    exact mul_le_of_le_one_right (by positivity) (by linarith only [hlog])
  calc
    _ = ∑ i ∈ S, Λ (g i) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro i hi his
      apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      exact fun hh => his (mem_filter.mpr ⟨hi, hh⟩)
    _ ≤ ∑ _i ∈ S, (80 : ℝ) * t := sum_le_sum hw
    _ = (S.card : ℝ) * (80 * t) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (16 * (t : ℝ) ^ 12 * (80 * t)) * (80 * t) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

/-- Average one periodic weight over an integral number of periods. -/
lemma blocks (w : ℕ → ℝ) {d N : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    (hw : ∀ u i, d ∣ u → w (u + i) = w i) :
    (∑ i ∈ range N, w (N + i)) = (N : ℝ) * ((∑ i ∈ range d, w i) / d) := by
  have repeat_sum (k : ℕ) :
      (∑ i ∈ range (d * k), w i) = (k : ℝ) * ∑ i ∈ range d, w i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      exact congrArg (_ + ·) (sum_congr rfl fun i _ => hw _ i (dvd_mul_right d k))
  calc
    _ = ∑ i ∈ range N, w i := sum_congr rfl fun i _ => hw N i hdN
    _ = _ := by
      obtain ⟨k, rfl⟩ := hdN
      rw [repeat_sum, Nat.cast_mul]
      have hd' : (d : ℝ) ≠ 0 := by positivity
      field_simp

/-- Evaluate the small-divisor sum solely in terms of roots modulo d. -/
lemma small_sum (f : ℕ → ℕ) (D N : ℕ)
    (hf : ∀ i, 0 < f i)
    (hcong : ∀ d i j, Nat.ModEq d i j → Nat.ModEq d (f i) (f j))
    (hm : D.factorial ∣ N) (w : ℕ → ℝ) :
    (∑ i ∈ range N, ∑ d ∈ (f (N+i)).divisors with d ≤ D, w d) =
    (N : ℝ) * ∑ d ∈ Icc 1 D, (∑ i ∈ range d, if d ∣ f i then w d else 0) / (d : ℝ) := by
  have hset (x : ℕ) : (f x).divisors.filter (fun d => d ≤ D) =
      (Icc 1 D).filter (fun d => d ∣ f x) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (hf x), h.2⟩, h.1.1⟩,
      fun h => ⟨⟨h.2, (hf x).ne'⟩, h.1.2⟩⟩
  simp_rw [hset, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro d hd
  obtain ⟨h1, h2⟩ := mem_Icc.mp hd
  refine blocks (fun i => if d ∣ f i then w d else 0) h1
    ((Nat.dvd_factorial h1 h2).trans hm) ?_
  intro u i hu
  have hmod : Nat.ModEq d (u + i) i := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hu).add_right i
  simp only [(hcong d _ _ hmod).dvd_iff (dvd_refl d)]

lemma split_sum (m D N : ℕ) (h : D ≤ N) (w : ℕ → ℝ) :
    (∑ d ∈ m.divisors, w d) =
    (∑ d ∈ m.divisors with d ≤ D, w d) +
    (∑ d ∈ m.divisors with D < d ∧ d ≤ N, w d) +
    (∑ d ∈ m.divisors with N < d, w d) := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro d _
  by_cases hd : d ≤ D
  · simp [hd, not_lt.mpr hd, not_lt.mpr (hd.trans h)]
  · simp only [hd, if_false, zero_add, lt_of_not_ge hd, true_and]
    by_cases hn : d ≤ N
    · simp [hn, not_lt.mpr hn]
    · simp [hn, lt_of_not_ge hn]

lemma averaged_identity (f : ℕ → ℕ) (D N : ℕ)
    (hf : ∀ i, 0 < f i)
    (hcong : ∀ d i j, Nat.ModEq d i j → Nat.ModEq d (f i) (f j))
    (hm : D.factorial ∣ N) (hle : D ≤ N) :
    (N : ℝ) * (∑ d ∈ Icc 1 D, (∑ i ∈ range d, if d ∣ f i then
      (ArithmeticFunction.moebius d : ℝ) * Real.log d else 0) / (d : ℝ)) +
    (∑ i ∈ range N, ∑ d ∈ (f (N+i)).divisors with D < d ∧ d ≤ N,
      (ArithmeticFunction.moebius d : ℝ) * Real.log d) +
    (∑ i ∈ range N, ∑ d ∈ (f (N+i)).divisors with N < d,
      (ArithmeticFunction.moebius d : ℝ) * Real.log d) =
    -(∑ i ∈ range N, Λ (f (N+i))) := by
  let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log d
  rw [← small_sum f D N hf hcong hm w, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro i _
  exact (split_sum (f (N+i)) D N hle w).symm.trans ArithmeticFunction.sum_moebius_mul_log_eq

/-- The estimates force a prime value above any prescribed starting index. -/
lemma prime_past (h1 : H1) (h2 : H2) (h3 : H3) (f : ℕ → ℕ)
    (hshape : f = (fun i => (7*i+1)^4 + (7*i+2)^4) ∨
      ∃ a : ℕ, 0 < a ∧ f = (fun i => a^4 + (7*i + if a % 7 = 0 then 2 else 1)^4))
    (hf : ∀ i, 0 < f i) (hinj : Function.Injective f)
    (hcong : ∀ d i j, Nat.ModEq d i j → Nat.ModEq d (f i) (f j))
    (hs : ∀ i y : ℕ, f i ≠ y ^ 2) (hcube : ∀ i y : ℕ, f i ≠ y ^ 3)
    (B : ℕ) (hsize : ∀ i, B < i → f i ≤ 2 * (7 * i + 2) ^ 4) :
    ∃ i, B < i ∧ (f i).Prime := by
  obtain ⟨c, hc, hloc⟩ := h1 f hshape
  obtain ⟨L, hmid⟩ := h2 f hshape (c/4) (by positivity)
  obtain ⟨M, hlong⟩ := h3 f hshape (c/4) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (409600 / c)
  obtain ⟨D, hD, hshort⟩ := hloc (L + M + K + B + 1)
  let t := D.factorial
  let N := t ^ 15
  have ht : 0 < t := Nat.factorial_pos D
  have hdt : D ≤ t := Nat.self_le_factorial D
  have hm : t ∣ N := dvd_pow_self t (by decide : 15 ≠ 0)
  have hn : 0 < N := pow_pos ht _
  have hdn : D ≤ N := hdt.trans (Nat.le_of_dvd hn hm)
  have hbn : B < N := by omega
  have ha := averaged_identity f D N hf hcong hm hdn
  have hb := hmid D (by omega)
  have hl := hlong D (by omega)
  have hneg := mul_lt_mul_of_pos_left hshort (by exact_mod_cast hn : 0 < (N : ℝ))
  have hmass : c / 2 * N < ∑ i ∈ range N, Λ (f (N+i)) := by
    dsimp only at hb hl
    linarith only [ha, hb, hl, hneg]
  by_contra! hno
  have hg : Function.Injective (fun i => f (N+i)) :=
    fun _ _ he => Nat.add_left_cancel (hinj he)
  have hmax (i : ℕ) (hi : i ∈ range (t ^ 15)) :
      f (N+i) ≤ (16 * t ^ 12) ^ 5 := by
    have hi' : i < N := mem_range.mp hi
    have h : 7 * (N+i) + 2 ≤ 16 * N := by omega
    calc
      _ ≤ 2 * (7 * (N+i) + 2) ^ 4 := hsize _ (by omega)
      _ ≤ 2 * (16 * N) ^ 4 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 4)
      _ ≤ (16 * t ^ 12) ^ 5 := by dsimp [N]; ring_nf; omega
  have hbound : (∑ i ∈ range N, Λ (f (N+i))) ≤ 102400 * (t : ℝ) ^ 14 :=
    weight_bound t (fun i => f (N+i)) hg (fun i => hs (N+i)) (fun i => hcube (N+i))
      hmax (fun i _ => hno _ (by omega))
  have hlarge : 409600 < (t : ℝ) * c := by
    apply (div_lt_iff₀ hc).mp
    exact hK.trans_le (by exact_mod_cast (show K ≤ t by omega))
  have herr : 102400 * (t : ℝ) ^ 14 < c / 2 * N := by
    rw [show (N : ℝ) = (t : ℝ) ^ 15 by simp [N]]
    have hpow : 0 < (t : ℝ) ^ 14 := by positivity
    linarith only [hpow, mul_lt_mul_of_pos_right hlarge hpow]
  exact (not_lt_of_ge hbound) (herr.trans hmass)

lemma no_square (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (y : ℕ) : u^4 + v^4 ≠ y^2 := by
  intro h
  exact not_fermat_42 (a := (u : ℤ)) (b := (v : ℤ)) (c := (y : ℤ))
    (by positivity) (by positivity) (by exact_mod_cast h)

lemma growth (u v i : ℕ) (hu : u ≤ 7*i+2) (hv : v ≤ 7*i+2) :
    u^4 + v^4 ≤ 2 * (7*i+2)^4 := by
  rw [two_mul]
  exact Nat.add_le_add (Nat.pow_le_pow_left hu _) (Nat.pow_le_pow_left hv _)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a158979.main := by
  intro h1 h2 h3
  constructor
  · intro a ha
    let r : ℕ := if a % 7 = 0 then 2 else 1
    have hr : 1 ≤ r ∧ r ≤ 2 := by unfold r; split <;> decide
    let f := fun i : ℕ => a^4 + (7*i+r)^4
    have hf : ∀ i, 0 < f i := by intro i; unfold f; positivity
    have hmono : StrictMono f := by
      intro i j hij
      exact Nat.add_lt_add_left (Nat.pow_lt_pow_left (by omega : 7*i+r < 7*j+r) (by decide : 4 ≠ 0)) _
    have hcong (d i j : ℕ) (h : Nat.ModEq d i j) : Nat.ModEq d (f i) (f j) :=
      (((h.mul_left 7).add_right r).pow 4).add_left _
    have hs (i : ℕ) := no_square a (7*i+r) ha (by omega)
    have hc (i y : ℕ) : f i ≠ y^3 := by
      refine noncube a (7*i+r) y ?_
      change (7*i+r) % 7 = r
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt (by omega : r < 7),
        Nat.mod_eq_of_lt (by omega : r < 7)]
    obtain ⟨i, hi, hp⟩ := prime_past h1 h2 h3 f (.inr ⟨a, ha, rfl⟩)
      hf hmono.injective hcong hs hc a (fun i hi => growth a (7*i+r) i (by omega) (by omega))
    exact ⟨7*i+r, by omega, hp⟩
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨b, hb⟩
    let f := fun i : ℕ => (7*i+1)^4 + (7*i+2)^4
    have hf : ∀ i, 0 < f i := by intro i; unfold f; positivity
    have hmono : StrictMono f := by
      intro i j hij
      exact Nat.add_lt_add (Nat.pow_lt_pow_left (by omega : 7*i+1 < 7*j+1) (by decide : 4 ≠ 0))
        (Nat.pow_lt_pow_left (by omega : 7*i+2 < 7*j+2) (by decide : 4 ≠ 0))
    have hcong (d i j : ℕ) (h : Nat.ModEq d i j) : Nat.ModEq d (f i) (f j) :=
      (((h.mul_left 7).add_right 1).pow 4).add (((h.mul_left 7).add_right 2).pow 4)
    have hs (i : ℕ) := no_square (7*i+1) (7*i+2) (by omega) (by omega)
    have hc (i y : ℕ) : f i ≠ y^3 :=
      adjacent_noncube (7*i+1) y (by rw [Nat.add_mod, Nat.mul_mod_right])
    obtain ⟨i, hi, hp⟩ := prime_past h1 h2 h3 f (.inl rfl)
      hf hmono.injective hcong hs hc b (fun i _ => growth (7*i+1) (7*i+2) i (by omega) le_rfl)
    exact (not_le_of_gt (by omega : b < 7*i+1)) (@hb (7*i+1) hp)

end OMA.R_oeis_a158979_R2
