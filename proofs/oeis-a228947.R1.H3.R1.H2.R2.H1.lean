import OMAReductions.R_oeis_a228947_R1_H3_R1_H2_R2

-- Source of the problem and four-factor ratio argument: the merged
-- reductions/oeis-a228947.R1.H3.R1.H2.R2.lean, under Apache-2.0.
-- Here five prime bases and their exponents vary independently in boxes.
-- A zero upper endpoint denotes an unbounded interval.

namespace FiveFactors

def geom (p n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | n + 1 => p * geom p n + 1

lemma geom_eq (p n : ℕ) : geom p n = ∑ j ∈ Finset.range (n + 1), p ^ j := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, ih, Finset.mul_sum]
    nth_rw 2 [Finset.sum_range_succ']
    simp [pow_succ']

def S (p e : ℕ) : ℚ := (geom p (2 * e) : ℚ) / (p ^ (2 * e) : ℕ)
def F (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹
def U (p : ℕ) : ℚ := (p : ℚ) / (p - 1 : ℕ)

lemma geom_ratio (p n : ℕ) (hp : 0 < p) :
    (geom p n : ℚ) / (p ^ n : ℕ) = ∑ j ∈ Finset.range (n + 1), ((p : ℚ)⁻¹) ^ j := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, geom]
    push_cast
    have h : (p : ℚ) ≠ 0 := by positivity
    rw [inv_pow]
    field_simp
    ring

lemma s_le {p q e f : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hef : e ≤ f) : S q e ≤ S p f := by
  simp only [S, geom_ratio _ _ hp, geom_ratio _ _ (lt_of_lt_of_le hp hpq)]
  refine le_trans (Finset.sum_le_sum (g := fun j => ((p : ℚ)⁻¹)^j) fun j _ => ?_) ?_
  · gcongr
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intros
    positivity

lemma s_one {p e : ℕ} (hp : 0 < p) : 1 ≤ S p e := by
  simpa [S, geom] using s_le (p := p) (q := p) (e := 0) (f := e) hp le_rfl (Nat.zero_le _)

lemma s_upper {p e : ℕ} (hp : 2 ≤ p) : S p e ≤ U p := by
  have h := geom_sum_mul_add (p - 1) (2 * e + 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), ← geom_eq] at h
  rw [S, U, div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < p - 1))]
  exact_mod_cast (show geom p (2*e) * (p-1) ≤ p * p ^ (2*e) by rw [pow_succ'] at h; omega)

lemma f_le {p q : ℕ} (hp : 0 < p) (h : p ≤ q) : F p ≤ F q := by
  unfold F
  gcongr

lemma f_nonneg {p : ℕ} (hp : 0 < p) : 0 ≤ F p := by
  simpa [F] using f_le (p := 1) (q := p) (by decide) hp

structure Box where
  lo : ℕ
  hi : ℕ
  a : ℕ
  b : ℕ

def Fits (z : Box) (p e : ℕ) : Prop :=
  2 ≤ z.lo ∧ z.lo ≤ p ∧ (z.hi = 0 ∨ p ≤ z.hi) ∧ z.a ≤ e ∧ (z.b = 0 ∨ e ≤ z.b)

def sl (z : Box) : ℚ := if z.hi = 0 then 1 else S z.hi z.a
def su (z : Box) : ℚ := if z.b = 0 then U z.lo else S z.lo z.b
def fl (z : Box) : ℚ := F z.lo
def fu (z : Box) : ℚ := if z.hi = 0 then 1 else F z.hi

lemma bounds {p e : ℕ} {z : Box} (h : Fits z p e) :
    0 ≤ sl z ∧ sl z ≤ S p e ∧ S p e ≤ su z ∧ 0 ≤ fl z ∧ fl z ≤ F p ∧ F p ≤ fu z := by
  rcases h with ⟨hz, hlo, hhi, ha, hb⟩
  have hp : 0 < p := by omega
  have hz' : 0 < z.lo := by omega
  unfold sl su fl fu
  refine ⟨?_, ?_, ?_, f_nonneg hz', f_le hz' hlo, ?_⟩
  · split_ifs with hh
    · norm_num
    · exact (by norm_num : (0 : ℚ) ≤ 1).trans (s_one (by omega))
  · split_ifs with hh
    · exact s_one hp
    · exact s_le hp (by omega) ha
  · split_ifs with hh
    · exact (s_le hz' hlo (le_refl e)).trans (s_upper hz)
    · exact s_le hz' hlo (by omega)
  · split_ifs with hh
    · unfold F
      have : 0 ≤ (p : ℚ)⁻¹ := by positivity
      linarith
    · exact f_le hp (by omega)

end FiveFactors
namespace FiveFactors

abbrev State := Fin 5 → Box
def mul5 (f : Fin 5 → ℚ) : ℚ := f 0 * f 1 * f 2 * f 3 * f 4

lemma mul5_mono {f g : Fin 5 → ℚ} (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    mul5 f ≤ mul5 g := by
  simpa [Fin.prod_univ_five, mul5] using Finset.prod_le_prod
    (s := Finset.univ) (fun i _ => h0 i) (fun i _ => h i)

def compatible (s : State) (p e : Fin 5 → ℕ) := ∀ i, Fits (s i) (p i) (e i)

lemma compatible_update {s : State} {p e : Fin 5 → ℕ} (hf : compatible s p e) (i : Fin 5)
    {z : Box} (hz : Fits z (p i) (e i)) : compatible (Function.update s i z) p e := by
  intro j
  by_cases h : j = i
  · subst j
    simpa using hz
  · simpa [Function.update_of_ne h] using hf j

def hasDiv (x d : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => (decide (1 < d ∧ d < x ∧ x % d = 0)) || hasDiv x (d+1) n

lemma hasDiv_sound (x d n : ℕ) (h : hasDiv x d n = true) : ¬ x.Prime := by
  intro hp
  induction n generalizing d with
  | zero => simp [hasDiv] at h
  | succ n ih =>
    simp only [hasDiv, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hd, hx, hmod⟩ | h
    · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · exact ih _ h

def gap (k n : ℕ) : Bool :=
  (List.range (n - (k + 1))).all (fun t => hasDiv (k+1+t) 2 512)

lemma next_le {k n p : ℕ} (hp : p.Prime) (hlt : k < p) (hg : gap k n = true) : n ≤ p := by
  by_contra! h
  have ht : p - (k + 1) ∈ List.range (n - (k + 1)) := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp hg _ ht
  have : k + 1 + (p - (k + 1)) = p := by omega
  exact (hasDiv_sound _ _ _ hh) (by rwa [this])

inductive Tree where
  | low
  | high
  | disord (i j : Fin 5)
  | prime (i : Fin 5) (k n : ℕ) (l r : Tree)
  | expo (i : Fin 5) (k : ℕ) (l r : Tree)

def verify : Tree → State → Bool
  | .low, s => decide (mul5 (su ∘ s) < 1 + mul5 (fl ∘ s))
  | .high, s => decide (1 + mul5 (fu ∘ s) < mul5 (sl ∘ s))
  | .disord i j, s => decide (i < j ∧ (s j).hi ≠ 0 ∧ (s j).hi ≤ (s i).lo)
  | .prime i k n l r, s =>
      gap k n && verify l (Function.update s i {s i with hi := k}) &&
      verify r (Function.update s i {s i with lo := max 2 n})
  | .expo i k l r, s =>
      verify l (Function.update s i {s i with b := k}) &&
      verify r (Function.update s i {s i with a := k + 1})

lemma sound (p e : Fin 5 → ℕ) (hp : ∀ i, (p i).Prime) (hs : StrictMono p)
    (heq : mul5 (fun i => S (p i) (e i)) = 1 + mul5 (F ∘ p))
    (t : Tree) (s : State) (h : verify t s = true) (hf : compatible s p e) : False := by
  induction t generalizing s with
  | low =>
    have hl := of_decide_eq_true h
    have hb i := bounds (hf i)
    have h1 := mul5_mono (fun i => (hb i).1.trans (hb i).2.1) (fun i => (hb i).2.2.1)
    have h2 := mul5_mono (fun i => (hb i).2.2.2.1) (fun i => (hb i).2.2.2.2.1)
    change mul5 (fun i => S (p i) (e i)) ≤ mul5 (su ∘ s) at h1
    change mul5 (fl ∘ s) ≤ mul5 (F ∘ p) at h2
    change mul5 (su ∘ s) < 1 + mul5 (fl ∘ s) at hl
    linarith
  | high =>
    have hl := of_decide_eq_true h
    have hb i := bounds (hf i)
    have h1 := mul5_mono (fun i => (hb i).1) (fun i => (hb i).2.1)
    have h2 := mul5_mono (fun i => (hb i).2.2.2.1.trans (hb i).2.2.2.2.1)
      (fun i => (hb i).2.2.2.2.2)
    change mul5 (sl ∘ s) ≤ mul5 (fun i => S (p i) (e i)) at h1
    change mul5 (F ∘ p) ≤ mul5 (fu ∘ s) at h2
    change 1 + mul5 (fu ∘ s) < mul5 (sl ∘ s) at hl
    linarith
  | disord i j =>
    obtain ⟨hij, hpos, hbad⟩ : i < j ∧ (s j).hi ≠ 0 ∧ (s j).hi ≤ (s i).lo := of_decide_eq_true h
    have := hs hij
    have := (hf i).2.1
    have := (hf j).2.2.1
    omega
  | prime i k n l r il ir =>
    simp only [verify, Bool.and_eq_true] at h
    obtain ⟨hl, hlo, hhi, ha, hb⟩ := hf i
    by_cases hk : p i ≤ k
    · exact il _ h.1.2 (compatible_update hf i ⟨hl, hlo, Or.inr hk, ha, hb⟩)
    · have hn := next_le (hp i) (by omega : k < p i) h.1.1
      exact ir _ h.2 (compatible_update hf i ⟨le_max_left _ _, max_le (by omega) hn, hhi, ha, hb⟩)
  | expo i k l r il ir =>
    simp only [verify, Bool.and_eq_true] at h
    obtain ⟨hl, hlo, hhi, ha, hb⟩ := hf i
    by_cases hk : e i ≤ k
    · exact il _ h.1 (compatible_update hf i ⟨hl, hlo, hhi, ha, Or.inr hk⟩)
    · exact ir _ h.2 (compatible_update hf i ⟨hl, hlo, hhi, Nat.lt_of_not_ge hk, hb⟩)

end FiveFactors
namespace FiveFactors

lemma normalized {m : ℕ} (hm : m ≠ 0)
    (heq : ArithmeticFunction.sigma 1 (m^2) = m^2 + Nat.totient (m^2)) :
    (∏ p ∈ m.primeFactors, S p (m.factorization p)) = 1 + ∏ p ∈ m.primeFactors, F p := by
  have h2 := pow_ne_zero 2 hm
  have hset := Nat.primeFactors_pow m (by decide : 2 ≠ 0)
  have hfac (p : ℕ) : (m^2).factorization p = 2 * m.factorization p := by
    simp [Nat.factorization_pow]
  have hs := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k := 1) h2
  simp only [hset, hfac, mul_one, ← geom_eq] at hs
  have hn := Nat.prod_primeFactors_pow_factorization h2
  simp only [hset, hfac] at hn
  have ht := Nat.totient_eq_mul_prod_factors (m^2)
  rw [hset] at ht
  rw [show (∏ p ∈ m.primeFactors, S p (m.factorization p)) =
      (ArithmeticFunction.sigma 1 (m^2) : ℚ) / (m^2 : ℕ) by
    simp only [S, Finset.prod_div_distrib, ← Nat.cast_prod, ← hs, ← hn]]
  rw [heq, Nat.cast_add, ht]
  change ((m ^ 2 : ℕ) + (m ^ 2 : ℕ) * _) / ((m ^ 2 : ℕ) : ℚ) = _
  have hm' : ((m ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h2
  unfold F
  field_simp

end FiveFactors
namespace FiveFactors
private def tree0 : Tree :=
  (.prime 3 43 47
    (.prime 2 13 17
      .high
      (.prime 4 29 31
        .high
        (.prime 3 29 31
          .high
          (.prime 4 31 37
            (.disord 3 4)
            (.prime 3 31 37
              (.prime 2 17 19
                .high
                (.expo 0 1
                  (.prime 4 37 41
                    .high
                    (.expo 1 1
                      .low
                      .high))
                  .high))
              (.prime 2 17 19
                (.expo 0 1
                  (.prime 4 37 41
                    (.disord 3 4)
                    (.prime 3 37 41
                      (.expo 1 1
                        (.prime 4 41 43
                          .high
                          .low)
                        .high)
                      (.expo 1 1
                        .low
                        (.prime 4 41 43
                          (.disord 3 4)
                          .low))))
                  .high)
                (.expo 0 1
                  .low
                  (.prime 4 37 41
                    (.disord 3 4)
                    (.prime 3 37 41
                      (.expo 1 1
                        (.prime 4 41 43
                          (.expo 0 2
                            .low
                            (.expo 2 1
                              (.expo 3 1
                                (.expo 0 3
                                  .low
                                  (.expo 4 1
                                    .low
                                    .high))
                                .high)
                              .high))
                          .low)
                        .high)
                      .low)))))))))
    (.disord 3 4))
private def tree1 : Tree :=
  (.prime 3 37 41
    (.prime 4 257 263
      (.expo 1 1
        (.prime 4 223 227
          (.prime 4 199 211
            .high
            (.prime 4 211 223
              .high
              (.expo 2 1
                .low
                .high)))
          (.prime 4 241 251
            (.prime 4 233 239
              (.expo 2 1
                .low
                (.prime 4 229 233
                  (.prime 4 227 229
                    (.expo 3 1
                      .low
                      .high)
                    .low)
                  .low))
              .low)
            .low))
        .high)
      (.expo 1 1
        .low
        (.prime 4 313 317
          .high
          (.prime 4 349 353
            .high
            (.prime 4 367 373
              .high
              (.expo 2 1
                (.prime 4 379 383
                  (.prime 4 373 379
                    .high
                    (.expo 1 2
                      .low
                      .high))
                  .low)
                .high))))))
    (.prime 4 257 263
      (.expo 1 1
        .low
        (.prime 4 223 227
          (.prime 3 41 43
            (.prime 4 199 211
              (.expo 2 1
                .low
                (.prime 4 197 199
                  .high
                  (.expo 1 2
                    .low
                    .high)))
              .low)
            .low)
          .low))
      .low))
private def tree2 : Tree :=
  (.prime 4 641 643
    (.prime 4 577 587
      (.expo 2 1
        (.expo 0 2
          .low
          .high)
        .high)
      (.expo 2 1
        (.expo 0 2
          .low
          (.prime 4 607 613
            .high
            (.prime 4 619 631
              (.prime 4 613 617
                (.expo 0 3
                  .low
                  (.expo 3 1
                    .low
                    .high))
                .low)
              .low)))
        .high))
    (.prime 4 701 709
      (.expo 2 1
        .low
        (.expo 0 2
          (.prime 4 661 673
            (.prime 4 647 653
              .high
              (.prime 4 653 659
                (.expo 3 1
                  .low
                  .high)
                .low))
            .low)
          .high))
      (.expo 2 1
        .low
        (.expo 0 2
          .low
          (.prime 4 743 751
            .high
            (.prime 4 761 769
              (.prime 4 751 757
                .high
                (.expo 0 3
                  (.expo 3 1
                    (.prime 4 757 761
                      .high
                      .low)
                    .high)
                  .high))
              (.prime 4 773 787
                (.expo 0 3
                  .low
                  (.expo 3 1
                    .low
                    (.prime 4 769 773
                      .high
                      .low)))
                .low)))))))
private def tree3 : Tree :=
  (.prime 4 1409 1423
    (.prime 4 1327 1361
      .high
      (.expo 1 2
        (.prime 4 1381 1399
          (.prime 4 1367 1373
            (.expo 0 3
              (.expo 3 1
                .low
                .high)
              .high)
            (.expo 0 3
              (.expo 3 1
                .low
                (.prime 4 1373 1381
                  .high
                  .low))
              (.expo 3 1
                (.prime 4 1373 1381
                  .high
                  .low)
                .high)))
          .low)
        .high))
    (.prime 4 1493 1499
      (.expo 1 2
        .low
        (.prime 4 1453 1459
          (.prime 4 1433 1439
            .high
            (.expo 0 3
              (.prime 4 1439 1447
                .high
                (.expo 3 1
                  .low
                  .high))
              .high))
          (.prime 4 1471 1481
            (.expo 0 3
              (.expo 3 1
                .low
                (.prime 4 1459 1471
                  .high
                  .low))
              (.expo 3 1
                (.prime 4 1459 1471
                  .high
                  .low)
                .high))
            (.expo 0 3
              .low
              (.expo 3 1
                .low
                (.prime 4 1483 1487
                  (.prime 4 1481 1483
                    .high
                    (.expo 1 3
                      .low
                      .high))
                  .low))))))
      .low))
private def tree4 : Tree :=
  (.prime 4 2689 2693
    (.expo 1 2
      (.prime 4 2621 2633
        (.prime 4 2579 2591
          (.expo 0 3
            .low
            (.expo 3 1
              .low
              (.prime 4 2557 2579
                .high
                (.expo 2 2
                  .low
                  (.expo 0 4
                    (.expo 2 3
                      .low
                      .high)
                    .high)))))
          .low)
        .low)
      .high)
    (.expo 1 2
      .low
      (.prime 4 2753 2767
        (.prime 4 2719 2729
          .high
          (.expo 0 3
            (.expo 3 1
              (.prime 4 2731 2741
                .high
                (.prime 4 2741 2749
                  (.expo 2 2
                    (.expo 1 3
                      .low
                      .high)
                    .high)
                  (.expo 2 2
                    .low
                    (.expo 1 3
                      (.prime 4 2749 2753
                        .high
                        .low)
                      .high))))
              .high)
            .high))
        (.prime 4 2801 2803
          (.expo 0 3
            (.expo 3 1
              .low
              .high)
            .high)
          (.expo 0 3
            (.expo 3 1
              .low
              (.prime 4 2819 2833
                (.prime 4 2803 2819
                  .high
                  (.expo 2 2
                    .low
                    .high))
                .low))
            (.expo 3 1
              (.prime 4 2819 2833
                (.prime 4 2803 2819
                  .high
                  (.expo 2 2
                    .low
                    .high))
                .low)
              .high))))))
private def tree5 : Tree :=
  (.prime 4 2551 2557
    (.prime 4 2311 2333
      .high
      (.prime 4 2437 2441
        .high
        (.expo 1 2
          (.prime 4 2477 2503
            (.expo 0 3
              (.expo 3 1
                (.prime 4 2447 2459
                  .high
                  (.prime 4 2467 2473
                    (.expo 2 2
                      .low
                      (.prime 4 2459 2467
                        .high
                        .low))
                    .low))
                .high)
              .high)
            (.expo 0 3
              (.prime 4 2521 2531
                (.expo 3 1
                  .low
                  (.prime 4 2503 2521
                    .high
                    (.expo 2 2
                      .low
                      .high)))
                .low)
              (.prime 4 2521 2531
                (.expo 3 1
                  (.prime 4 2503 2521
                    .high
                    (.expo 2 2
                      .low
                      (.expo 0 4
                        .low
                        .high)))
                  .high)
                (.expo 3 1
                  .low
                  .high))))
          .high)))
    (.prime 4 2837 2843
      tree4
      (.prime 4 3001 3011
        (.expo 1 2
          .low
          (.prime 4 2917 2927
            (.prime 4 2879 2887
              (.expo 0 3
                .low
                (.expo 3 1
                  .low
                  (.prime 4 2857 2861
                    .high
                    (.prime 4 2861 2879
                      .high
                      (.expo 2 2
                        (.expo 1 3
                          (.expo 0 4
                            .low
                            .high)
                          .high)
                        .high)))))
              (.expo 0 3
                .low
                (.expo 3 1
                  .low
                  (.prime 4 2897 2903
                    (.expo 2 2
                      (.prime 4 2887 2897
                        (.expo 1 3
                          .low
                          (.expo 0 4
                            .low
                            .high))
                        .low)
                      (.prime 4 2887 2897
                        .high
                        (.expo 1 3
                          .low
                          .high)))
                    (.prime 4 2909 2917
                      (.expo 2 2
                        .low
                        (.prime 4 2903 2909
                          (.expo 1 3
                            .low
                            (.expo 0 4
                              .low
                              .high))
                          .low))
                      .low)))))
            .low))
        .low)))
private def tree6 : Tree :=
  (.prime 4 2113 2129
    (.expo 2 1
      .low
      (.expo 0 2
        (.prime 4 1811 1823
          (.prime 4 1697 1699
            (.prime 4 1637 1657
              (.expo 1 2
                (.prime 4 1613 1619
                  (.expo 3 1
                    .low
                    (.prime 4 1601 1607
                      .high
                      (.prime 4 1609 1613
                        .high
                        (.expo 2 2
                          .low
                          .high))))
                  .low)
                .high)
              (.expo 1 2
                .low
                .high))
            (.prime 4 1753 1759
              (.expo 1 2
                .low
                (.prime 4 1723 1733
                  (.prime 4 1709 1721
                    (.expo 3 1
                      (.prime 4 1699 1709
                        .high
                        (.expo 2 2
                          .low
                          (.expo 1 3
                            .low
                            .high)))
                      .high)
                    (.expo 3 1
                      .low
                      .high))
                  (.prime 4 1741 1747
                    (.expo 3 1
                      .low
                      (.prime 4 1733 1741
                        (.expo 2 2
                          .low
                          .high)
                        .low))
                    .low)))
              .low))
          .low)
        .high))
    (.expo 2 1
      .low
      (.expo 0 2
        .low
        tree5)))
private def tree7 : Tree :=
  (.prime 4 1583 1597
    (.prime 3 41 43
      .high
      (.prime 4 1051 1061
        (.prime 4 887 907
          .high
          (.expo 2 1
            (.expo 0 2
              (.prime 4 971 977
                .high
                (.prime 4 1009 1013
                  .high
                  (.prime 4 1031 1033
                    .high
                    (.expo 1 2
                      (.prime 4 1039 1049
                        .high
                        (.expo 3 1
                          .low
                          .high))
                      .high))))
              .high)
            .high))
        (.prime 4 1259 1277
          (.expo 2 1
            (.expo 0 2
              (.prime 4 1151 1153
                (.prime 4 1103 1109
                  (.prime 4 1069 1087
                    (.expo 1 2
                      .low
                      .high)
                    (.expo 1 2
                      .low
                      (.prime 4 1093 1097
                        (.expo 3 1
                          (.prime 4 1087 1091
                            .high
                            (.prime 4 1091 1093
                              .high
                              (.expo 1 3
                                .low
                                .high)))
                          .high)
                        (.expo 3 1
                          .low
                          .high))))
                  .low)
                .low)
              .high)
            .high)
          (.expo 2 1
            (.expo 0 2
              .low
              tree3)
            .high))))
    (.prime 3 41 43
      .high
      (.prime 4 3191 3203
        tree6
        .low)))
private def tree8 : Tree :=
  (.prime 4 389 397
    (.expo 0 1
      tree1
      (.prime 3 37 41
        .high
        (.prime 4 257 263
          .high
          (.expo 1 1
            (.prime 4 313 317
              .high
              (.prime 3 41 43
                .high
                (.prime 4 349 353
                  (.prime 4 331 337
                    (.expo 2 1
                      (.expo 0 2
                        (.prime 4 317 331
                          .high
                          (.expo 3 1
                            .low
                            .high))
                        .high)
                      .high)
                    (.expo 2 1
                      (.expo 0 2
                        .low
                        .high)
                      .high))
                  (.prime 4 367 373
                    (.expo 2 1
                      (.expo 0 2
                        .low
                        (.prime 4 359 367
                          (.prime 4 353 359
                            .high
                            (.expo 0 3
                              .low
                              (.expo 3 1
                                .low
                                .high)))
                          .low))
                      .high)
                    (.expo 2 1
                      .low
                      (.expo 0 2
                        .low
                        .high))))))
            .high))))
    (.expo 0 1
      (.prime 3 37 41
        (.prime 4 787 797
          (.expo 1 1
            .low
            (.prime 4 523 541
              (.prime 4 449 457
                (.prime 4 421 431
                  (.expo 2 1
                    .low
                    .high)
                  (.expo 2 1
                    .low
                    (.prime 4 439 443
                      (.prime 4 433 439
                        (.expo 1 2
                          .low
                          .high)
                        .low)
                      .low)))
                .low)
              .low))
          .low)
        .low)
      (.prime 3 37 41
        .high
        (.prime 4 787 797
          (.expo 1 1
            (.prime 4 523 541
              (.prime 3 41 43
                .high
                (.prime 4 449 457
                  (.prime 4 421 431
                    (.expo 2 1
                      .low
                      (.expo 0 2
                        .low
                        (.prime 4 401 409
                          .high
                          .low)))
                    .low)
                  .low))
              (.prime 3 41 43
                tree2
                .low))
            .high)
          (.expo 1 1
            .low
            tree7)))))
private def tree9 : Tree :=
  (.prime 2 11 13
    .high
    (.prime 4 193 197
      (.prime 3 31 37
        .high
        (.prime 4 127 131
          (.expo 0 1
            (.prime 3 37 41
              .high
              (.prime 4 109 113
                .high
                (.expo 1 1
                  (.prime 3 41 43
                    .high
                    (.prime 4 113 127
                      .high
                      .low))
                  .high)))
            .high)
          (.expo 0 1
            (.prime 3 37 41
              .high
              (.prime 4 151 157
                (.expo 1 1
                  (.prime 3 41 43
                    (.prime 4 139 149
                      (.prime 4 131 137
                        .high
                        (.expo 2 1
                          .low
                          .high))
                      .low)
                    .low)
                  .high)
                (.expo 1 1
                  .low
                  (.prime 4 173 179
                    (.prime 3 41 43
                      .high
                      (.prime 4 163 167
                        (.expo 2 1
                          .low
                          (.prime 4 157 163
                            .high
                            .low))
                        .low))
                    (.prime 3 41 43
                      (.prime 4 181 191
                        .high
                        (.expo 2 1
                          .low
                          .high))
                      .low)))))
            .high)))
      (.prime 3 31 37
        .high
        tree8)))
private def tree10 : Tree :=
  (.prime 4 61 67
    (.prime 3 23 29
      .high
      (.prime 2 17 19
        .high
        (.expo 0 1
          (.prime 4 53 59
            (.prime 4 47 53
              (.expo 1 1
                .low
                .high)
              .low)
            .low)
          (.prime 4 53 59
            .high
            (.expo 1 1
              (.prime 4 59 61
                (.expo 0 2
                  .low
                  .high)
                .low)
              .high)))))
    (.prime 3 23 29
      (.prime 2 17 19
        .high
        (.expo 0 1
          (.prime 4 73 79
            .high
            (.expo 1 1
              .low
              (.prime 4 83 89
                .high
                (.expo 2 1
                  .low
                  (.expo 3 1
                    (.expo 1 2
                      .low
                      .high)
                    .high)))))
          .high))
      (.prime 2 17 19
        (.expo 0 1
          (.prime 4 73 79
            (.expo 1 1
              .low
              (.prime 4 67 71
                .high
                (.prime 4 71 73
                  (.expo 2 1
                    (.expo 1 2
                      .low
                      (.expo 3 1
                        .low
                        .high))
                    .high)
                  .low)))
            .low)
          .high)
        (.expo 0 1
          .low
          (.prime 4 73 79
            (.expo 1 1
              .low
              (.prime 4 67 71
                (.expo 0 2
                  (.expo 2 1
                    .low
                    (.expo 1 2
                      (.expo 3 1
                        .low
                        .high)
                      .high))
                  .high)
                .low))
            .low)))))
private def tree11 : Tree :=
  (.prime 3 31 37
    (.prime 2 17 19
      (.expo 0 1
        (.prime 4 53 59
          .high
          (.expo 1 1
            .low
            (.prime 4 59 61
              .high
              (.expo 2 1
                (.expo 1 2
                  (.expo 3 1
                    .low
                    .high)
                  .high)
                .high))))
        .high)
      (.expo 0 1
        .low
        (.prime 4 53 59
          (.prime 4 47 53
            .high
            (.expo 1 1
              .low
              .high))
          (.expo 1 1
            .low
            (.prime 4 59 61
              (.expo 0 2
                .low
                (.expo 2 1
                  .low
                  (.expo 1 2
                    .low
                    (.expo 3 1
                      (.expo 0 3
                        (.expo 4 1
                          .low
                          (.expo 1 3
                            .low
                            .high))
                        .high)
                      .high))))
              .low)))))
    (.prime 2 17 19
      (.expo 0 1
        .low
        (.prime 4 53 59
          (.prime 3 37 41
            .high
            (.prime 4 47 53
              (.expo 1 1
                (.prime 3 41 43
                  .high
                  .low)
                .high)
              (.expo 1 1
                .low
                (.prime 3 41 43
                  .high
                  .low))))
          (.prime 3 37 41
            (.expo 1 1
              .low
              .high)
            .low)))
      .low))
private def tree12 : Tree :=
  (.prime 4 127 131
    (.expo 0 1
      .low
      (.prime 4 109 113
        .high
        (.expo 1 1
          (.prime 4 113 127
            .high
            (.expo 0 2
              (.expo 2 1
                (.expo 3 1
                  .low
                  .high)
                .high)
              .high))
          .high)))
    (.expo 0 1
      .low
      (.prime 4 151 157
        (.expo 1 1
          (.prime 4 139 149
            (.prime 4 131 137
              (.expo 0 2
                .low
                (.expo 2 1
                  (.expo 3 1
                    .low
                    .high)
                  .high))
              .low)
            .low)
          .high)
        (.expo 1 1
          .low
          (.prime 4 173 179
            (.prime 4 163 167
              .high
              (.prime 4 167 173
                .high
                (.expo 0 2
                  (.expo 2 1
                    (.expo 3 1
                      (.expo 1 2
                        .low
                        .high)
                      .high)
                    .high)
                  .high)))
            (.prime 4 181 191
              (.expo 0 2
                .low
                (.expo 2 1
                  (.prime 4 179 181
                    (.expo 3 1
                      (.expo 1 2
                        .low
                        .high)
                      .high)
                    (.expo 3 1
                      .low
                      (.expo 1 2
                        .low
                        .high)))
                  .high))
              .low))))))
private def tree13 : Tree :=
  (.prime 4 887 907
    (.expo 0 2
      (.prime 4 839 853
        (.expo 2 1
          .low
          (.prime 4 811 821
            (.expo 3 1
              (.prime 4 797 809
                .high
                .low)
              .high)
            (.expo 3 1
              .low
              .high)))
        .low)
      (.prime 4 839 853
        .high
        (.expo 2 1
          (.prime 4 863 877
            (.expo 3 1
              (.prime 4 857 859
                (.expo 0 3
                  (.prime 4 853 857
                    .high
                    .low)
                  .high)
                (.expo 0 3
                  .low
                  (.prime 4 859 863
                    .high
                    .low)))
              .high)
            (.expo 3 1
              .low
              .high))
          .high)))
    (.expo 0 2
      .low
      (.prime 4 971 977
        (.expo 2 1
          (.prime 4 937 941
            (.expo 3 1
              .low
              (.prime 4 919 929
                (.prime 4 911 919
                  (.expo 0 3
                    .low
                    (.prime 4 907 911
                      .high
                      .low))
                  .low)
                .low))
            .low)
          .high)
        (.expo 2 1
          .low
          (.prime 4 1009 1013
            (.expo 3 1
              (.prime 4 991 997
                (.prime 4 983 991
                  (.expo 0 3
                    (.prime 4 977 983
                      .high
                      .low)
                    .high)
                  .low)
                .low)
              .high)
            (.expo 3 1
              .low
              (.prime 4 1031 1033
                .high
                (.prime 4 1039 1049
                  (.expo 0 3
                    (.prime 4 1033 1039
                      .high
                      .low)
                    .high)
                  .low))))))))
private def tree14 : Tree :=
  (.prime 2 17 19
    (.prime 4 389 397
      (.expo 0 1
        (.prime 4 257 263
          (.expo 1 1
            .low
            (.prime 4 223 227
              (.prime 4 199 211
                .high
                (.prime 4 211 223
                  (.expo 2 1
                    .low
                    (.expo 3 1
                      (.expo 1 2
                        .low
                        .high)
                      .high))
                  .low))
              .low))
          .low)
        .high)
      (.expo 0 1
        .low
        (.prime 4 787 797
          (.expo 1 1
            (.prime 4 523 541
              .high
              (.prime 4 641 643
                .high
                (.prime 4 701 709
                  .high
                  (.expo 0 2
                    (.prime 4 743 751
                      (.expo 2 1
                        (.prime 4 719 727
                          (.expo 3 1
                            (.prime 4 709 719
                              .high
                              .low)
                            .high)
                          (.expo 3 1
                            .low
                            .high))
                        .high)
                      (.expo 2 1
                        .low
                        .high))
                    .high))))
            .high)
          (.expo 1 1
            (.prime 4 1583 1597
              (.prime 4 1051 1061
                tree13
                .low)
              .low)
            .high))))
    .low)
private def tree15 : Tree :=
  (.prime 4 89 97
    (.prime 3 29 31
      tree10
      (.prime 4 61 67
        tree11
        (.prime 3 31 37
          (.prime 2 17 19
            (.expo 0 1
              .low
              (.prime 4 73 79
                .high
                (.expo 1 1
                  (.prime 4 83 89
                    (.prime 4 79 83
                      (.expo 0 2
                        .low
                        (.expo 2 1
                          .low
                          .high))
                      .low)
                    .low)
                  .high)))
            .low)
          .low)))
    (.prime 3 29 31
      (.prime 4 193 197
        (.prime 3 23 29
          (.prime 2 17 19
            (.prime 4 127 131
              .high
              (.expo 0 1
                (.prime 4 151 157
                  (.expo 1 1
                    (.prime 4 139 149
                      .high
                      .low)
                    .high)
                  (.expo 1 1
                    .low
                    .high))
                .high))
            tree12)
          (.prime 2 17 19
            (.prime 4 127 131
              (.expo 0 1
                .low
                (.prime 4 109 113
                  (.expo 1 1
                    (.prime 4 101 103
                      (.prime 4 97 101
                        (.expo 0 2
                          .low
                          (.expo 2 1
                            .low
                            .high))
                        .low)
                      .low)
                    .high)
                  (.expo 1 1
                    .low
                    (.prime 4 113 127
                      .high
                      .low))))
              .low)
            .low))
        (.prime 3 23 29
          tree14
          .low))
      .low))
private def tree16 : Tree :=
  (.expo 0 1
    (.prime 4 73 79
      (.prime 3 73 79
        (.expo 1 1
          .low
          (.prime 4 67 71
            (.disord 3 4)
            .low))
        (.disord 3 4))
      .low)
    (.prime 4 73 79
      (.prime 3 73 79
        .high
        (.disord 3 4))
      (.prime 3 73 79
        (.expo 1 1
          (.prime 4 83 89
            (.prime 3 67 71
              .high
              (.prime 4 79 83
                (.prime 3 71 73
                  .high
                  (.expo 2 1
                    (.expo 0 2
                      .low
                      .high)
                    .high))
                (.prime 3 71 73
                  (.expo 2 1
                    .low
                    .high)
                  .low)))
            (.prime 3 67 71
              (.expo 2 1
                (.expo 0 2
                  .low
                  .high)
                .high)
              .low))
          .high)
        (.expo 1 1
          .low
          (.prime 4 83 89
            (.prime 3 83 89
              (.prime 4 79 83
                (.disord 3 4)
                (.prime 3 79 83
                  .high
                  (.disord 3 4)))
              (.disord 3 4))
            (.prime 3 83 89
              (.prime 3 79 83
                (.expo 2 1
                  .low
                  (.expo 0 2
                    .low
                    .high))
                .low)
              (.disord 3 4)))))))
private def tree17 : Tree :=
  (.prime 4 82307 82339
    (.expo 2 2
      (.prime 4 74827 74831
        (.expo 3 1
          .low
          .high)
        (.expo 3 1
          .low
          (.prime 4 78367 78401
            (.prime 4 76543 76561
              .high
              (.prime 4 77447 77471
                .high
                (.prime 4 77899 77929
                  .high
                  .low)))
            .low)))
      .high)
    (.expo 2 2
      .low
      (.prime 4 91463 91493
        (.expo 3 1
          (.prime 4 86629 86677
            (.prime 4 84421 84431
              .high
              (.prime 4 85513 85517
                .high
                (.prime 4 86069 86077
                  .high
                  (.prime 4 86351 86353
                    .high
                    (.prime 4 86477 86491
                      (.expo 2 3
                        (.prime 4 86413 86423
                          .high
                          (.prime 4 86441 86453
                            .high
                            (.prime 4 86461 86467
                              .high
                              .low)))
                        .high)
                      (.expo 2 3
                        .low
                        .high))))))
            (.prime 4 89003 89009
              (.prime 4 87811 87833
                (.prime 4 87223 87251
                  (.prime 4 86939 86951
                    (.prime 4 86783 86813
                      (.expo 2 3
                        .low
                        (.prime 4 86729 86743
                          .high
                          .low))
                      .low)
                    .low)
                  .low)
                .low)
              .low))
          .high)
        (.expo 3 1
          .low
          .high))))
private def tree18 : Tree :=
  (.prime 4 205721 205759
    (.prime 4 137153 137177
      (.expo 2 2
        .low
        (.prime 4 117563 117571
          (.expo 3 1
            .low
            .high)
          (.expo 3 1
            .low
            (.prime 4 126601 126611
              (.prime 4 121909 121921
                (.prime 4 119699 119701
                  (.prime 4 118621 118633
                    .high
                    (.prime 4 119159 119173
                      .high
                      (.prime 4 119429 119447
                        (.expo 2 3
                          (.prime 4 119299 119311
                            .high
                            (.prime 4 119363 119389
                              .high
                              (.prime 4 119389 119417
                                .high
                                (.prime 4 119419 119429
                                  (.expo 3 2
                                    .low
                                    .high)
                                  .low))))
                          .high)
                        (.expo 2 3
                          .low
                          .high))))
                  (.prime 4 120779 120811
                    (.prime 4 120233 120247
                      (.prime 4 119963 119971
                        (.expo 2 3
                          .low
                          (.prime 4 119831 119839
                            .high
                            (.prime 4 119891 119921
                              .high
                              (.prime 4 119929 119953
                                .high
                                (.prime 4 119953 119963
                                  (.expo 3 2
                                    .low
                                    .high)
                                  .low)))))
                        .low)
                      .low)
                    .low))
                .low)
              .low))))
      .low)
    .low)
private def tree19 : Tree :=
  (.prime 4 3191 3203
    (.prime 3 59 61
      .high
      (.expo 2 1
        (.prime 4 2113 2129
          (.prime 4 1811 1823
            (.prime 4 1697 1699
              .high
              (.prime 4 1753 1759
                .high
                (.prime 4 1783 1787
                  .high
                  (.prime 4 1789 1801
                    .high
                    (.prime 4 1801 1811
                      (.expo 3 1
                        .low
                        .high)
                      .low)))))
            .low)
          .low)
        .high))
    (.prime 3 59 61
      .high
      (.expo 2 1
        .low
        (.prime 4 6397 6421
          .high
          (.prime 4 12841 12853
            .high
            (.prime 4 25703 25717
              .high
              (.prime 4 51431 51437
                .high
                (.prime 4 102871 102877
                  (.prime 4 68581 68597
                    (.prime 4 58771 58787
                      .high
                      (.expo 2 2
                        (.prime 4 63299 63311
                          (.expo 3 1
                            (.prime 4 60953 60961
                              .high
                              (.prime 4 62099 62119
                                .high
                                (.prime 4 62701 62723
                                  (.prime 4 62401 62417
                                    (.prime 4 62233 62273
                                      .high
                                      (.prime 4 62327 62347
                                        .high
                                        (.prime 4 62351 62383
                                          .high
                                          (.prime 4 62383 62401
                                            .high
                                            .low))))
                                    .low)
                                  .low)))
                            .high)
                          (.expo 3 1
                            .low
                            .high))
                        .high))
                    tree17)
                  tree18))))))))
private def tree20 : Tree :=
  (.expo 1 1
    (.prime 3 83 89
      (.prime 4 313 317
        (.prime 3 79 83
          (.prime 4 283 293
            (.expo 2 1
              .low
              (.prime 4 271 277
                (.prime 4 263 269
                  .high
                  .low)
                .low))
            .low)
          .low)
        .low)
      .low)
    (.prime 3 83 89
      (.prime 4 313 317
        .high
        (.prime 3 79 83
          .high
          (.prime 4 349 353
            (.expo 2 1
              (.prime 4 331 337
                .high
                (.prime 4 337 347
                  .high
                  (.expo 1 2
                    .low
                    .high)))
              .high)
            (.expo 2 1
              .low
              .high))))
      (.prime 4 313 317
        (.prime 4 283 293
          (.expo 2 1
            (.prime 4 271 277
              (.prime 4 263 269
                .high
                (.expo 1 2
                  (.prime 4 269 271
                    .high
                    .low)
                  .high))
              .low)
            .high)
          (.expo 2 1
            .low
            .high))
        (.prime 4 349 353
          (.expo 2 1
            .low
            (.prime 4 331 337
              (.prime 4 317 331
                (.expo 1 2
                  .low
                  .high)
                .low)
              .low))
          .low))))
private def tree21 : Tree :=
  (.prime 3 73 79
    (.prime 4 257 263
      .high
      (.expo 1 1
        (.prime 4 313 317
          (.prime 3 67 71
            .high
            (.prime 4 283 293
              .high
              (.expo 2 1
                (.prime 3 71 73
                  .high
                  (.prime 4 293 307
                    .high
                    .low))
                .high)))
          (.prime 3 67 71
            .high
            (.prime 4 349 353
              (.expo 2 1
                (.prime 3 71 73
                  (.prime 4 331 337
                    .high
                    (.prime 4 337 347
                      .high
                      .low))
                  .low)
                .high)
              (.expo 2 1
                .low
                (.prime 3 71 73
                  .high
                  (.prime 4 367 373
                    (.prime 4 359 367
                      .high
                      .low)
                    .low))))))
        .high))
    (.prime 4 257 263
      (.expo 1 1
        (.prime 3 83 89
          (.prime 4 223 227
            (.prime 3 79 83
              .high
              (.prime 4 199 211
                .high
                (.expo 2 1
                  .low
                  .high)))
            (.prime 3 79 83
              (.prime 4 241 251
                (.expo 2 1
                  (.prime 4 233 239
                    (.prime 4 229 233
                      .high
                      .low)
                    .low)
                  .high)
                (.expo 2 1
                  .low
                  .high))
              .low))
          .low)
        .high)
      tree20))
private def tree22 : Tree :=
  (.expo 2 1
    (.prime 3 71 73
      (.prime 4 1259 1277
        (.prime 4 1151 1153
          .high
          (.prime 4 1201 1213
            .high
            (.expo 1 2
              .low
              .high)))
        (.prime 4 1409 1423
          (.prime 4 1327 1361
            (.expo 1 2
              .low
              (.prime 4 1301 1303
                (.prime 4 1283 1289
                  (.prime 4 1279 1283
                    (.expo 3 1
                      .low
                      (.prime 4 1277 1279
                        .high
                        .low))
                    .low)
                  .low)
                .low))
            .low)
          .low))
      .low)
    (.prime 3 71 73
      .high
      (.prime 4 1259 1277
        .high
        (.prime 4 1409 1423
          .high
          (.prime 4 1493 1499
            (.expo 1 2
              (.prime 4 1453 1459
                .high
                (.prime 4 1471 1481
                  .high
                  (.prime 4 1483 1487
                    (.expo 2 2
                      .low
                      .high)
                    (.expo 2 2
                      .low
                      (.prime 4 1489 1493
                        (.expo 3 1
                          .low
                          (.prime 4 1487 1489
                            .high
                            .low))
                        .low)))))
              .high)
            (.prime 4 1531 1543
              (.expo 1 2
                .low
                .high)
              (.expo 1 2
                .low
                (.prime 4 1559 1567
                  .high
                  (.prime 4 1571 1579
                    .high
                    (.expo 2 2
                      .low
                      .high))))))))))
private def tree23 : Tree :=
  (.prime 4 4093 4099
    (.prime 4 4013 4019
      .high
      (.prime 4 4051 4057
        .high
        (.expo 2 2
          (.prime 4 4073 4079
            .high
            (.expo 3 1
              (.prime 4 4079 4091
                (.expo 1 3
                  .low
                  .high)
                (.expo 1 3
                  .low
                  .high))
              .high))
          .high)))
    (.prime 4 4177 4201
      (.prime 4 4133 4139
        (.expo 2 2
          (.prime 4 4111 4127
            (.expo 3 1
              .low
              .high)
            (.expo 3 1
              .low
              (.expo 1 3
                .low
                (.prime 4 4129 4133
                  (.prime 4 4127 4129
                    .high
                    .low)
                  .low))))
          .high)
        (.expo 2 2
          .low
          (.prime 4 4157 4159
            (.expo 3 1
              (.prime 4 4139 4153
                .high
                (.expo 1 3
                  (.prime 4 4153 4157
                    .high
                    .low)
                  .high))
              .high)
            (.expo 3 1
              (.prime 4 4159 4177
                (.expo 1 3
                  .low
                  .high)
                .low)
              .high))))
      (.expo 2 2
        .low
        (.prime 4 4229 4231
          (.prime 4 4211 4217
            (.expo 3 1
              .low
              (.expo 1 3
                .low
                (.prime 4 4201 4211
                  .high
                  .low)))
            .low)
          .low))))
private def tree24 : Tree :=
  (.prime 4 3191 3203
    (.expo 2 1
      .low
      (.prime 3 71 73
        .high
        .low))
    (.expo 2 1
      .low
      (.prime 3 71 73
        (.prime 4 6397 6421
          (.prime 4 4261 4271
            (.prime 4 3643 3659
              (.prime 4 3407 3413
                .high
                (.expo 1 2
                  (.prime 4 3517 3527
                    (.prime 4 3463 3467
                      .high
                      (.prime 4 3491 3499
                        (.expo 2 2
                          (.prime 4 3469 3491
                            .high
                            (.expo 3 1
                              .low
                              .high))
                          .high)
                        (.expo 2 2
                          (.prime 4 3499 3511
                            (.expo 3 1
                              .low
                              .high)
                            .low)
                          .high)))
                    (.prime 4 3583 3593
                      (.prime 4 3547 3557
                        (.expo 2 2
                          .low
                          (.prime 4 3533 3539
                            .high
                            (.expo 3 1
                              .low
                              .high)))
                        (.expo 2 2
                          .low
                          (.prime 4 3559 3571
                            (.expo 3 1
                              .low
                              .high)
                            .low)))
                      .low))
                  .high))
              (.prime 4 3931 3943
                (.expo 1 2
                  .low
                  .high)
                (.expo 1 2
                  .low
                  tree23)))
            .low)
          .low)
        .low)))
private def tree25 : Tree :=
  (.prime 4 787 797
    (.expo 1 1
      (.prime 4 523 541
        (.prime 3 67 71
          (.prime 4 449 457
            .high
            (.expo 2 1
              (.prime 4 487 491
                .high
                .low)
              .high))
          (.prime 4 449 457
            (.expo 2 1
              .low
              (.prime 3 71 73
                (.prime 4 421 431
                  .high
                  .low)
                .low))
            .low))
        (.prime 3 67 71
          (.prime 4 641 643
            (.expo 2 1
              .low
              .high)
            (.expo 2 1
              .low
              (.prime 4 701 709
                (.prime 4 661 673
                  .high
                  .low)
                .low)))
          .low))
      .high)
    (.expo 1 1
      .low
      (.prime 4 1583 1597
        (.prime 3 67 71
          .high
          (.prime 4 1051 1061
            (.expo 2 1
              (.prime 3 71 73
                .high
                (.prime 4 887 907
                  (.prime 4 839 853
                    (.prime 4 811 821
                      .high
                      (.expo 1 2
                        (.prime 4 829 839
                          (.prime 4 823 827
                            (.prime 4 821 823
                              .high
                              .low)
                            .low)
                          .low)
                        .high))
                    .low)
                  .low))
              .high)
            tree22))
        (.prime 3 67 71
          .high
          tree24))))
private def tree26 : Tree :=
  (.expo 1 1
    .low
    (.prime 3 83 89
      (.prime 4 523 541
        (.prime 3 79 83
          (.prime 4 449 457
            (.expo 2 1
              (.prime 4 421 431
                .high
                (.prime 4 439 443
                  .high
                  (.expo 1 2
                    .low
                    (.prime 4 443 449
                      .high
                      (.expo 3 1
                        (.expo 1 3
                          .low
                          .high)
                        .high)))))
              .high)
            (.expo 2 1
              .low
              .high))
          (.prime 4 449 457
            (.expo 2 1
              .low
              (.prime 4 421 431
                .high
                (.prime 4 439 443
                  (.prime 4 433 439
                    (.expo 1 2
                      .low
                      .high)
                    .low)
                  .low)))
            .low))
        (.prime 3 79 83
          (.prime 4 641 643
            (.expo 2 1
              .low
              (.prime 4 577 587
                .high
                (.prime 4 607 613
                  (.prime 4 593 599
                    (.expo 1 2
                      .low
                      (.prime 4 587 593
                        .high
                        (.expo 2 2
                          .low
                          .high)))
                    .low)
                  .low)))
            .low)
          .low))
      .low))
private def tree27 : Tree :=
  (.prime 4 389 397
    (.expo 0 1
      tree21
      .high)
    (.expo 0 1
      (.prime 3 73 79
        tree25
        (.prime 4 787 797
          tree26
          .low))
      (.prime 3 73 79
        .high
        (.prime 4 787 797
          .high
          (.expo 1 1
            (.prime 3 83 89
              .high
              (.prime 4 1583 1597
                .high
                (.prime 4 3191 3203
                  .high
                  (.expo 2 1
                    (.prime 4 6397 6421
                      (.expo 0 2
                        (.prime 4 4261 4271
                          .high
                          (.prime 4 5119 5147
                            (.prime 4 4651 4657
                              .high
                              (.prime 4 4877 4889
                                .high
                                (.prime 4 4999 5003
                                  .high
                                  (.prime 4 5059 5077
                                    (.prime 4 5023 5039
                                      .high
                                      (.prime 4 5039 5051
                                        .high
                                        (.expo 3 1
                                          (.prime 4 5051 5059
                                            .high
                                            .low)
                                          .high)))
                                    (.prime 4 5087 5099
                                      (.expo 3 1
                                        .low
                                        (.prime 4 5081 5087
                                          .high
                                          .low))
                                      .low)))))
                            .low))
                        .high)
                      (.expo 0 2
                        .low
                        .high))
                    .high))))
            .high)))))
private def tree28 : Tree :=
  (.expo 0 1
    (.prime 3 53 59
      (.prime 4 109 113
        (.prime 3 47 53
          (.expo 1 1
            (.prime 4 101 103
              (.prime 4 97 101
                (.expo 2 1
                  .low
                  .high)
                .low)
              .low)
            .high)
          .low)
        (.prime 3 47 53
          (.expo 1 1
            .low
            (.prime 4 113 127
              .high
              .low))
          .low))
      .low)
    (.prime 3 53 59
      .high
      (.prime 4 109 113
        (.expo 1 1
          (.prime 4 101 103
            (.prime 3 59 61
              .high
              (.prime 4 97 101
                .high
                (.expo 2 1
                  (.expo 0 2
                    .low
                    .high)
                  .high)))
            (.prime 3 59 61
              (.prime 4 103 107
                .high
                (.expo 2 1
                  (.expo 0 2
                    .low
                    (.prime 4 107 109
                      .high
                      .low))
                  .high))
              (.prime 4 103 107
                (.expo 2 1
                  .low
                  .high)
                .low)))
          .high)
        (.expo 1 1
          .low
          (.prime 4 113 127
            .high
            (.prime 3 59 61
              .high
              (.expo 2 1
                (.expo 0 2
                  .low
                  .high)
                .high)))))))
private def tree29 : Tree :=
  (.prime 4 127 131
    tree28
    (.expo 0 1
      .low
      (.prime 3 53 59
        (.prime 4 151 157
          (.prime 3 47 53
            .high
            (.expo 1 1
              (.prime 4 139 149
                (.prime 4 131 137
                  .high
                  (.expo 2 1
                    (.expo 0 2
                      .low
                      (.prime 4 137 139
                        .high
                        .low))
                    .high))
                .low)
              .high))
          (.prime 3 47 53
            .high
            (.expo 1 1
              .low
              (.prime 4 173 179
                .high
                (.prime 4 181 191
                  .high
                  (.expo 2 1
                    (.expo 0 2
                      .low
                      (.prime 4 191 193
                        .high
                        (.expo 1 2
                          .low
                          .high)))
                    .high))))))
        (.prime 4 151 157
          (.expo 1 1
            .low
            (.prime 4 139 149
              (.prime 3 59 61
                (.prime 4 131 137
                  .high
                  (.expo 2 1
                    (.expo 0 2
                      .low
                      .high)
                    .high))
                (.prime 4 131 137
                  (.expo 2 1
                    .low
                    .high)
                  .low))
              .low))
          .low))))
private def tree30 : Tree :=
  (.prime 4 109 113
    (.expo 1 1
      .low
      (.prime 3 67 71
        (.prime 4 101 103
          .high
          (.prime 4 103 107
            .high
            (.expo 2 1
              (.expo 0 2
                .low
                (.prime 4 107 109
                  .high
                  (.expo 1 2
                    (.expo 0 3
                      .low
                      .high)
                    .high)))
              .high)))
        (.prime 4 101 103
          (.prime 4 97 101
            (.prime 3 71 73
              .high
              (.expo 2 1
                .low
                .high))
            (.prime 3 71 73
              (.expo 2 1
                .low
                (.expo 0 2
                  (.expo 1 2
                    .low
                    .high)
                  .high))
              .low))
          (.prime 4 103 107
            (.prime 3 71 73
              (.expo 2 1
                .low
                (.expo 0 2
                  .low
                  .high))
              .low)
            .low))))
    (.expo 1 1
      .low
      (.prime 3 67 71
        (.prime 4 113 127
          (.expo 2 1
            .low
            (.expo 0 2
              .low
              (.expo 1 2
                (.expo 0 3
                  .low
                  .high)
                .high)))
          .low)
        .low)))
private def tree31 : Tree :=
  (.prime 4 257 263
    (.prime 3 47 53
      (.expo 1 1
        (.prime 4 223 227
          (.prime 4 199 211
            (.expo 2 1
              (.expo 0 2
                (.prime 4 197 199
                  .high
                  .low)
                .high)
              .high)
            (.prime 4 211 223
              (.expo 2 1
                .low
                .high)
              (.expo 2 1
                .low
                (.expo 0 2
                  .low
                  (.expo 0 3
                    (.expo 3 1
                      .low
                      .high)
                    .high)))))
          .low)
        .high)
      (.expo 1 1
        .low
        (.prime 4 223 227
          (.prime 4 199 211
            (.expo 2 1
              .low
              (.expo 0 2
                (.prime 4 197 199
                  (.expo 1 2
                    .low
                    .high)
                  .low)
                .high))
            .low)
          .low)))
    (.prime 3 47 53
      (.expo 1 1
        .low
        (.prime 4 313 317
          .high
          (.prime 4 349 353
            (.prime 4 331 337
              .high
              (.expo 2 1
                (.expo 0 2
                  (.prime 4 337 347
                    (.expo 1 2
                      .low
                      .high)
                    .low)
                  .high)
                .high))
            (.prime 4 367 373
              (.expo 2 1
                (.expo 0 2
                  .low
                  (.prime 4 359 367
                    .high
                    (.expo 1 2
                      .low
                      .high)))
                .high)
              (.expo 2 1
                .low
                (.expo 0 2
                  (.prime 4 379 383
                    (.prime 4 373 379
                      .high
                      (.expo 1 2
                        .low
                        .high))
                    (.prime 4 383 389
                      (.expo 1 2
                        .low
                        .high)
                      .low))
                  .high))))))
      .low))
private def tree32 : Tree :=
  (.prime 4 193 197
    (.prime 3 61 67
      tree29
      (.prime 4 127 131
        (.expo 0 1
          .low
          (.prime 3 73 79
            tree30
            .low))
        .low))
    (.prime 3 61 67
      (.prime 4 389 397
        (.expo 0 1
          .low
          (.prime 3 53 59
            tree31
            .low))
        (.expo 0 1
          .low
          (.prime 3 53 59
            (.prime 4 787 797
              (.prime 3 47 53
                (.expo 1 1
                  .low
                  (.prime 4 523 541
                    (.prime 4 449 457
                      (.prime 4 421 431
                        (.expo 2 1
                          .low
                          (.expo 0 2
                            .low
                            (.prime 4 401 409
                              .high
                              (.prime 4 409 419
                                .high
                                (.expo 1 2
                                  .low
                                  (.prime 4 419 421
                                    .high
                                    (.expo 0 3
                                      (.expo 3 1
                                        .low
                                        (.expo 2 2
                                          .low
                                          (.expo 1 3
                                            .low
                                            .high)))
                                      (.expo 3 1
                                        (.expo 2 2
                                          (.expo 1 3
                                            .low
                                            .high)
                                          .high)
                                        .high))))))))
                        .low)
                      .low)
                    .low))
                .low)
              .low)
            .low)))
      .low))
private def tree33 : Tree :=
  (.prime 3 109 113
    (.expo 1 1
      (.prime 4 173 179
        (.prime 3 101 103
          (.prime 4 163 167
            (.expo 2 1
              .low
              (.prime 3 97 101
                (.prime 4 157 163
                  .high
                  .low)
                .low))
            .low)
          .low)
        .low)
      (.prime 4 173 179
        .high
        (.prime 3 101 103
          .high
          (.prime 3 103 107
            (.expo 2 1
              (.prime 4 181 191
                .high
                (.prime 4 191 193
                  (.expo 1 2
                    .low
                    .high)
                  .low))
              .high)
            (.expo 2 1
              (.prime 4 181 191
                (.prime 3 107 109
                  (.prime 4 179 181
                    (.expo 1 2
                      .low
                      .high)
                    .low)
                  .low)
                .low)
              (.prime 4 181 191
                .high
                (.prime 3 107 109
                  .high
                  (.prime 4 191 193
                    (.expo 1 2
                      (.expo 2 2
                        .low
                        (.expo 3 1
                          .low
                          .high))
                      .high)
                    .low))))))))
    (.expo 1 1
      .low
      (.prime 4 173 179
        (.prime 3 113 127
          (.prime 4 163 167
            .high
            (.expo 2 1
              .low
              .high))
          .low)
        (.prime 3 113 127
          (.expo 2 1
            .low
            (.prime 4 181 191
              (.prime 4 179 181
                .high
                (.expo 1 2
                  .low
                  .high))
              .low))
          .low))))
private def tree34 : Tree :=
  (.expo 0 1
    (.prime 4 151 157
      (.prime 3 109 113
        (.expo 1 1
          (.prime 3 101 103
            (.prime 4 139 149
              .high
              (.expo 2 1
                (.prime 3 97 101
                  (.prime 4 149 151
                    .high
                    .low)
                  .low)
                .high))
            (.prime 4 139 149
              (.prime 3 103 107
                (.prime 4 131 137
                  .high
                  (.expo 2 1
                    .low
                    .high))
                (.prime 4 131 137
                  (.expo 2 1
                    .low
                    .high)
                  (.expo 2 1
                    .low
                    (.prime 3 107 109
                      .high
                      (.prime 4 137 139
                        (.expo 2 2
                          (.expo 3 1
                            .low
                            .high)
                          .high)
                        .low)))))
              .low))
          .high)
        (.expo 1 1
          (.prime 4 139 149
            (.prime 3 113 127
              (.prime 4 131 137
                (.expo 2 1
                  .low
                  .high)
                .low)
              .low)
            .low)
          (.prime 4 139 149
            .high
            (.prime 3 113 127
              .high
              (.expo 2 1
                .low
                .high)))))
      tree33)
    .high)
private def tree35 : Tree :=
  (.expo 0 1
    (.prime 4 151 157
      (.prime 3 151 157
        (.expo 1 1
          .low
          (.prime 4 139 149
            (.prime 3 139 149
              (.prime 4 131 137
                (.disord 3 4)
                (.prime 3 131 137
                  (.expo 2 1
                    (.prime 4 137 139
                      (.expo 1 2
                        .low
                        .high)
                      .low)
                    .high)
                  (.expo 2 1
                    .low
                    (.prime 4 137 139
                      (.disord 3 4)
                      (.prime 3 137 139
                        .high
                        (.disord 3 4))))))
              (.disord 3 4))
            .low))
        (.disord 3 4))
      .low)
    (.prime 4 151 157
      .high
      (.prime 3 151 157
        .high
        (.expo 1 1
          (.prime 4 173 179
            (.prime 3 173 179
              .high
              (.disord 3 4))
            (.prime 3 173 179
              (.prime 3 163 167
                (.expo 2 1
                  (.prime 4 181 191
                    .high
                    (.prime 3 157 163
                      .high
                      (.expo 0 2
                        .low
                        .high)))
                  .high)
                (.expo 2 1
                  (.prime 4 181 191
                    (.prime 3 167 173
                      .high
                      (.expo 0 2
                        .low
                        .high))
                    .low)
                  .high))
              (.expo 2 1
                .low
                (.prime 4 181 191
                  (.prime 3 181 191
                    .high
                    (.disord 3 4))
                  (.prime 3 181 191
                    (.expo 0 2
                      .low
                      .high)
                    .low)))))
          .high))))
private def tree36 : Tree :=
  (.prime 4 223 227
    (.prime 3 101 103
      (.prime 4 199 211
        (.expo 2 1
          (.prime 3 97 101
            .high
            (.prime 4 197 199
              .high
              (.expo 1 2
                .low
                .high)))
          .high)
        (.expo 2 1
          (.prime 3 97 101
            (.prime 4 211 223
              .high
              .low)
            .low)
          (.prime 3 97 101
            .high
            (.prime 4 211 223
              .high
              (.expo 1 2
                .low
                .high)))))
      (.prime 4 199 211
        (.prime 3 103 107
          (.expo 2 1
            .low
            .high)
          (.expo 2 1
            .low
            (.prime 3 107 109
              (.prime 4 197 199
                .high
                (.expo 1 2
                  .low
                  (.expo 2 2
                    (.expo 1 3
                      .low
                      (.expo 3 1
                        (.expo 4 1
                          .low
                          (.expo 1 4
                            .low
                            .high))
                        .high))
                    .high)))
              .low)))
        (.prime 3 103 107
          (.expo 2 1
            .low
            (.prime 4 211 223
              .high
              .low))
          .low)))
    (.prime 3 101 103
      (.prime 4 241 251
        (.expo 2 1
          .low
          (.prime 3 97 101
            .high
            .low))
        .low)
      .low))
private def tree37 : Tree :=
  (.prime 4 313 317
    (.prime 3 113 127
      .high
      (.prime 4 283 293
        (.expo 2 1
          (.prime 4 271 277
            .high
            (.expo 0 2
              (.prime 4 277 281
                .high
                .low)
              .high))
          .high)
        (.expo 2 1
          (.prime 4 293 307
            (.expo 0 2
              .low
              .high)
            .low)
          .high)))
    (.prime 3 113 127
      (.prime 4 349 353
        .high
        (.expo 2 1
          (.prime 4 367 373
            .high
            (.expo 0 2
              (.prime 4 379 383
                .high
                (.prime 4 383 389
                  .high
                  .low))
              .high))
          .high))
      (.prime 4 349 353
        (.expo 2 1
          .low
          (.prime 4 331 337
            (.expo 0 2
              (.prime 4 317 331
                .high
                .low)
              .high)
            (.expo 0 2
              .low
              .high)))
        (.expo 2 1
          .low
          (.prime 4 367 373
            (.expo 0 2
              .low
              (.prime 4 359 367
                (.prime 4 353 359
                  .high
                  .low)
                .low))
            .low)))))
private def tree38 : Tree :=
  (.prime 4 641 643
    (.prime 3 103 107
      (.expo 2 1
        (.prime 4 577 587
          (.expo 0 2
            (.prime 4 557 563
              .high
              (.prime 4 569 571
                .high
                (.prime 4 571 577
                  .high
                  .low)))
            .high)
          (.expo 0 2
            .low
            .high))
        .high)
      (.expo 2 1
        .low
        (.prime 4 577 587
          (.expo 0 2
            (.prime 3 107 109
              .high
              (.prime 4 557 563
                .high
                (.prime 4 569 571
                  .high
                  (.prime 4 571 577
                    .high
                    .low))))
            .high)
          (.expo 0 2
            (.prime 3 107 109
              (.prime 4 607 613
                .high
                (.prime 4 619 631
                  .high
                  (.prime 4 631 641
                    .high
                    .low)))
              .low)
            .high))))
    (.prime 3 103 107
      (.expo 2 1
        (.prime 4 701 709
          (.expo 0 2
            .low
            (.prime 4 661 673
              (.prime 4 647 653
                .high
                (.prime 4 653 659
                  .high
                  (.expo 0 3
                    (.prime 4 659 661
                      .high
                      .low)
                    .high)))
              .low))
          .low)
        .high)
      (.expo 2 1
        .low
        (.prime 4 701 709
          (.expo 0 2
            .low
            (.prime 3 107 109
              .high
              (.prime 4 661 673
                (.prime 4 647 653
                  .high
                  (.prime 4 653 659
                    .high
                    (.expo 0 3
                      (.prime 4 659 661
                        .high
                        (.expo 2 2
                          .low
                          .high))
                      .high)))
                .low)))
          (.expo 0 2
            .low
            (.prime 3 107 109
              (.prime 4 743 751
                .high
                (.prime 4 761 769
                  (.prime 4 751 757
                    (.expo 0 3
                      .low
                      (.expo 2 2
                        .low
                        .high))
                    .low)
                  .low))
              .low))))))
private def tree39 : Tree :=
  (.prime 4 523 541
    (.prime 3 101 103
      .high
      (.prime 4 449 457
        (.prime 3 103 107
          .high
          (.expo 2 1
            (.prime 4 421 431
              .high
              (.expo 0 2
                (.prime 3 107 109
                  .high
                  (.prime 4 439 443
                    .high
                    .low))
                .high))
            .high))
        (.prime 3 103 107
          .high
          (.expo 2 1
            (.prime 4 487 491
              (.expo 0 2
                (.prime 3 107 109
                  (.prime 4 467 479
                    .high
                    .low)
                  .low)
                (.prime 3 107 109
                  .high
                  (.prime 4 467 479
                    .high
                    (.prime 4 479 487
                      .high
                      (.expo 0 3
                        .low
                        .high)))))
              (.expo 0 2
                .low
                (.prime 3 107 109
                  .high
                  .low)))
            .high))))
    (.prime 3 101 103
      (.prime 4 641 643
        .high
        (.expo 2 1
          (.prime 3 97 101
            .high
            (.prime 4 701 709
              (.expo 0 2
                (.prime 4 661 673
                  (.prime 4 647 653
                    .high
                    .low)
                  .low)
                .high)
              (.expo 0 2
                .low
                (.prime 4 743 751
                  .high
                  (.prime 4 761 769
                    (.prime 4 751 757
                      .high
                      (.expo 0 3
                        .low
                        (.prime 4 757 761
                          .high
                          (.expo 3 1
                            .low
                            .high))))
                    .low)))))
          .high))
      tree38))
private def tree40 : Tree :=
  (.expo 1 1
    (.prime 4 523 541
      (.prime 3 113 127
        (.prime 4 449 457
          (.expo 2 1
            (.prime 4 421 431
              (.expo 0 2
                .low
                (.prime 4 401 409
                  .high
                  (.prime 4 409 419
                    .high
                    (.prime 4 419 421
                      .high
                      (.expo 0 3
                        .low
                        .high)))))
              .low)
            .high)
          (.expo 2 1
            .low
            (.prime 4 487 491
              (.expo 0 2
                (.prime 4 467 479
                  .high
                  (.prime 4 479 487
                    .high
                    .low))
                .high)
              (.expo 0 2
                .low
                .high))))
        .low)
      (.prime 3 113 127
        (.prime 4 641 643
          (.expo 2 1
            .low
            (.prime 4 577 587
              (.expo 0 2
                .low
                (.prime 4 557 563
                  (.prime 4 547 557
                    (.prime 4 541 547
                      .high
                      .low)
                    .low)
                  .low))
              .low))
          .low)
        .low))
    (.prime 4 523 541
      .high
      (.prime 3 113 127
        .high
        (.prime 4 641 643
          .high
          (.expo 2 1
            (.prime 4 701 709
              (.expo 0 2
                (.prime 4 661 673
                  (.prime 4 647 653
                    .high
                    (.expo 1 2
                      (.prime 4 653 659
                        .high
                        .low)
                      .high))
                  (.prime 4 683 691
                    (.expo 1 2
                      .low
                      (.prime 4 677 683
                        (.prime 4 673 677
                          .high
                          (.expo 1 3
                            .low
                            .high))
                        .low))
                    .low))
                .high)
              (.expo 0 2
                .low
                (.prime 4 743 751
                  .high
                  (.prime 4 761 769
                    .high
                    (.expo 1 2
                      (.prime 4 773 787
                        (.expo 0 3
                          (.prime 4 769 773
                            .high
                            .low)
                          .high)
                        .low)
                      .high)))))
            .high)))))
private def tree41 : Tree :=
  (.expo 2 1
    (.prime 3 97 101
      (.prime 4 1259 1277
        (.expo 0 2
          .low
          (.prime 4 1151 1153
            (.prime 4 1103 1109
              (.prime 4 1069 1087
                .high
                (.prime 4 1093 1097
                  .high
                  (.expo 0 3
                    (.prime 4 1097 1103
                      .high
                      .low)
                    .high)))
              (.prime 4 1129 1151
                (.prime 4 1117 1123
                  (.expo 0 3
                    .low
                    (.prime 4 1109 1117
                      (.expo 3 1
                        .low
                        (.expo 0 4
                          .low
                          .high))
                      .low))
                  .low)
                .low))
            .low))
        .low)
      .low)
    (.prime 3 97 101
      .high
      (.prime 4 1259 1277
        (.expo 0 2
          .low
          .high)
        (.expo 0 2
          .low
          (.prime 4 1409 1423
            (.prime 4 1327 1361
              (.prime 4 1301 1303
                (.prime 4 1283 1289
                  (.expo 0 3
                    (.prime 4 1279 1283
                      (.expo 2 2
                        .low
                        .high)
                      (.expo 2 2
                        .low
                        (.expo 3 1
                          .low
                          .high)))
                    .high)
                  (.expo 0 3
                    .low
                    (.prime 4 1291 1297
                      (.expo 2 2
                        (.prime 4 1289 1291
                          .high
                          (.expo 3 1
                            .low
                            (.expo 0 4
                              .low
                              .high)))
                        .high)
                      (.expo 2 2
                        .low
                        (.prime 4 1297 1301
                          .high
                          .low)))))
                .low)
              .low)
            .low)))))
private def tree42 : Tree :=
  (.prime 3 101 103
    (.prime 4 1051 1061
      (.expo 2 1
        (.prime 3 97 101
          (.prime 4 887 907
            (.expo 0 2
              (.prime 4 839 853
                .high
                (.prime 4 863 877
                  .high
                  (.prime 4 881 883
                    .high
                    .low)))
              .high)
            (.expo 0 2
              .low
              .high))
          .low)
        (.prime 3 97 101
          .high
          (.prime 4 887 907
            .high
            (.expo 0 2
              (.prime 4 971 977
                .high
                (.prime 4 1009 1013
                  (.prime 4 991 997
                    .high
                    (.prime 4 997 1009
                      (.expo 2 2
                        .low
                        .high)
                      .low))
                  .low))
              .high))))
      tree41)
    (.prime 4 1051 1061
      (.prime 3 103 107
        (.expo 2 1
          .low
          (.prime 4 887 907
            (.expo 0 2
              (.prime 4 839 853
                (.prime 4 811 821
                  .high
                  (.prime 4 829 839
                    .high
                    .low))
                .low)
              .high)
            (.expo 0 2
              .low
              (.prime 4 971 977
                .high
                (.prime 4 1009 1013
                  .high
                  (.prime 4 1031 1033
                    (.prime 4 1021 1031
                      .high
                      (.expo 0 3
                        .low
                        .high))
                    (.prime 4 1039 1049
                      (.expo 0 3
                        .low
                        (.prime 4 1033 1039
                          (.expo 2 2
                            .low
                            .high)
                          .low))
                      .low)))))))
        .low)
      .low))
private def tree43 : Tree :=
  (.prime 4 2689 2693
    (.prime 4 2621 2633
      .high
      (.expo 0 3
        (.prime 4 2659 2663
          .high
          (.prime 4 2671 2677
            .high
            (.expo 2 2
              (.prime 4 2677 2683
                .high
                (.prime 4 2683 2687
                  .high
                  (.expo 3 1
                    .low
                    .high)))
              .high)))
        .high))
    (.prime 4 2753 2767
      (.prime 4 2719 2729
        (.expo 0 3
          (.prime 4 2699 2707
            (.expo 2 2
              .low
              .high)
            (.expo 2 2
              .low
              .high))
          .high)
        (.expo 0 3
          .low
          (.expo 2 2
            (.prime 4 2731 2741
              .high
              (.prime 4 2741 2749
                .high
                (.expo 3 1
                  (.prime 4 2749 2753
                    .high
                    (.expo 0 4
                      .low
                      .high))
                  .high)))
            .high)))
      (.prime 4 2801 2803
        (.expo 0 3
          .low
          (.prime 4 2777 2789
            (.expo 2 2
              .low
              .high)
            (.expo 2 2
              .low
              (.prime 4 2791 2797
                (.expo 3 1
                  (.expo 0 4
                    .low
                    (.prime 4 2789 2791
                      .high
                      .low))
                  .high)
                .low))))
        .low)))
private def tree44 : Tree :=
  (.prime 4 6397 6421
    (.expo 0 2
      (.prime 3 107 109
        .high
        (.prime 4 4261 4271
          .high
          (.prime 4 5119 5147
            (.prime 4 4651 4657
              .high
              (.expo 1 2
                (.prime 4 4877 4889
                  (.prime 4 4759 4783
                    .high
                    .low)
                  .low)
                .high))
            (.prime 4 5701 5711
              (.expo 1 2
                .low
                .high)
              (.expo 1 2
                .low
                (.prime 4 6029 6037
                  (.prime 4 5861 5867
                    .high
                    (.prime 4 5939 5953
                      .high
                      (.prime 4 5987 6007
                        (.prime 4 5953 5981
                          .high
                          (.expo 1 3
                            (.expo 3 1
                              .low
                              (.prime 4 5981 5987
                                .high
                                .low))
                            .high))
                        (.expo 1 3
                          .low
                          (.prime 4 6011 6029
                            (.expo 3 1
                              .low
                              .high)
                            .low)))))
                  .low))))))
      .high)
    (.expo 0 2
      (.prime 3 107 109
        (.prime 4 12841 12853
          .high
          (.prime 4 25703 25717
            .high
            (.prime 4 51431 51437
              (.expo 1 2
                (.prime 4 34283 34297
                  (.prime 4 29387 29389
                    (.prime 4 27427 27431
                      (.prime 4 26539 26557
                        .high
                        (.prime 4 26981 26987
                          .high
                          (.prime 4 27197 27211
                            (.expo 3 1
                              (.prime 4 27091 27103
                                .high
                                (.prime 4 27143 27179
                                  .high
                                  .low))
                              .high)
                            (.expo 3 1
                              .low
                              .high))))
                      (.prime 4 28351 28387
                        (.prime 4 27883 27893
                          (.prime 4 27653 27673
                            (.expo 3 1
                              .low
                              (.prime 4 27541 27551
                                .high
                                (.prime 4 27583 27611
                                  .high
                                  .low)))
                            .low)
                          .low)
                        .low))
                    .low)
                  .low)
                .high)
              (.expo 1 2
                .low
                .high))))
        .low)
      .high))
private def tree45 : Tree :=
  (.prime 4 1259 1277
    (.expo 0 2
      (.prime 4 1151 1153
        (.prime 4 1103 1109
          (.prime 4 1069 1087
            (.expo 1 2
              .low
              (.prime 4 1063 1069
                .high
                (.expo 2 2
                  .low
                  .high)))
            .low)
          .low)
        .low)
      .high)
    (.expo 0 2
      .low
      (.prime 4 1409 1423
        (.prime 4 1327 1361
          (.expo 1 2
            (.prime 4 1301 1303
              .high
              (.prime 4 1307 1319
                .high
                (.expo 0 3
                  (.prime 4 1321 1327
                    (.expo 2 2
                      .low
                      .high)
                    .low)
                  .high)))
            .high)
          (.expo 1 2
            .low
            (.prime 4 1381 1399
              .high
              (.expo 0 3
                (.prime 4 1399 1409
                  (.expo 2 2
                    .low
                    .high)
                  .low)
                .high))))
        (.prime 4 1493 1499
          (.expo 1 2
            .low
            (.prime 4 1453 1459
              (.prime 4 1433 1439
                (.expo 0 3
                  .low
                  (.prime 4 1427 1429
                    (.expo 2 2
                      .low
                      (.prime 4 1423 1427
                        (.expo 1 3
                          .low
                          (.expo 0 4
                            (.expo 3 1
                              (.expo 2 3
                                .low
                                .high)
                              .high)
                            .high))
                        .low))
                    .low))
                .low)
              .low))
          .low))))
private def tree46 : Tree :=
  (.prime 4 3643 3659
    (.prime 4 3407 3413
      (.expo 1 2
        (.prime 4 3301 3307
          (.prime 4 3251 3253
            (.expo 0 3
              .low
              .high)
            (.expo 0 3
              .low
              (.prime 4 3271 3299
                (.prime 4 3259 3271
                  .high
                  (.expo 3 1
                    .low
                    (.expo 0 4
                      .low
                      .high)))
                .low)))
          .low)
        .high)
      (.expo 1 2
        .low
        .high))
    (.prime 4 3931 3943
      (.expo 1 2
        .low
        (.prime 4 3779 3793
          (.prime 4 3709 3719
            (.expo 0 3
              (.prime 4 3677 3691
                (.prime 4 3659 3671
                  .high
                  (.expo 1 3
                    .low
                    (.prime 4 3673 3677
                      .high
                      (.expo 3 1
                        .low
                        .high))))
                .low)
              .high)
            (.expo 0 3
              .low
              .high))
          (.prime 4 3853 3863
            (.expo 0 3
              .low
              (.prime 4 3821 3823
                (.prime 4 3803 3821
                  (.expo 1 3
                    (.prime 4 3797 3803
                      (.expo 3 1
                        .low
                        (.expo 0 4
                          (.prime 4 3793 3797
                            .high
                            .low)
                          .high))
                      .low)
                    (.prime 4 3797 3803
                      .high
                      (.expo 3 1
                        (.expo 0 4
                          .low
                          .high)
                        .high)))
                  .low)
                .low))
            .low)))
      .low))
private def tree47 : Tree :=
  (.prime 4 3191 3203
    (.expo 2 1
      (.prime 4 2113 2129
        (.expo 0 2
          (.prime 4 1811 1823
            .high
            (.prime 4 1951 1973
              (.prime 4 1879 1889
                (.expo 1 2
                  (.prime 4 1847 1861
                    .high
                    (.prime 4 1867 1871
                      (.prime 4 1861 1867
                        (.expo 3 1
                          .low
                          .high)
                        .low)
                      .low))
                  .high)
                (.expo 1 2
                  .low
                  .high))
              (.expo 1 2
                .low
                (.prime 4 2039 2053
                  (.prime 4 2003 2011
                    .high
                    (.prime 4 2017 2027
                      .high
                      .low))
                  .low))))
          .high)
        (.expo 0 2
          .low
          (.prime 4 2551 2557
            .high
            (.prime 4 2837 2843
              .high
              (.prime 4 3001 3011
                .high
                (.expo 1 2
                  (.prime 4 3089 3109
                    .high
                    (.prime 4 3137 3163
                      .high
                      (.expo 0 3
                        (.prime 4 3169 3181
                          .high
                          .low)
                        .high)))
                  .high))))))
      .high)
    (.expo 2 1
      (.prime 4 6397 6421
        (.expo 0 2
          .low
          (.prime 4 4261 4271
            tree46
            .low))
        .low)
      .high))
private def tree48 : Tree :=
  (.prime 3 109 113
    (.expo 1 1
      (.prime 4 1583 1597
        tree42
        (.prime 3 101 103
          (.prime 4 3191 3203
            (.expo 2 1
              .low
              (.prime 3 97 101
                (.prime 4 2113 2129
                  (.expo 0 2
                    (.prime 4 1811 1823
                      (.prime 4 1697 1699
                        (.prime 4 1637 1657
                          .high
                          (.prime 4 1669 1693
                            .high
                            (.expo 2 2
                              .low
                              (.prime 4 1693 1697
                                .high
                                (.expo 3 1
                                  .low
                                  .high)))))
                        .low)
                      .low)
                    .high)
                  (.expo 0 2
                    .low
                    (.prime 4 2551 2557
                      .high
                      (.prime 4 2837 2843
                        tree43
                        .low))))
                .low))
            .low)
          .low))
      (.prime 4 1583 1597
        .high
        (.prime 3 101 103
          .high
          (.prime 4 3191 3203
            .high
            (.prime 3 103 107
              .high
              (.expo 2 1
                tree44
                .high))))))
    (.expo 1 1
      .low
      (.prime 4 1583 1597
        (.prime 3 113 127
          .high
          (.prime 4 1051 1061
            (.expo 2 1
              (.prime 4 887 907
                (.expo 0 2
                  .low
                  (.prime 4 839 853
                    (.prime 4 811 821
                      (.expo 1 2
                        .low
                        (.prime 4 797 809
                          (.expo 0 3
                            (.expo 1 3
                              .low
                              (.expo 3 1
                                .low
                                .high))
                            .high)
                          .low))
                      .low)
                    .low))
                .low)
              (.prime 4 887 907
                .high
                (.expo 0 2
                  (.prime 4 971 977
                    .high
                    (.prime 4 1009 1013
                      .high
                      (.prime 4 1031 1033
                        (.expo 1 2
                          (.prime 4 1021 1031
                            (.prime 4 1013 1019
                              .high
                              (.expo 2 2
                                (.prime 4 1019 1021
                                  .high
                                  .low)
                                .high))
                            .low)
                          .high)
                        (.expo 1 2
                          .low
                          .high))))
                  .high)))
            (.expo 2 1
              .low
              tree45)))
        (.prime 3 113 127
          tree47
          .low))))
private def tree49 : Tree :=
  (.prime 4 223 227
    (.prime 3 139 149
      .high
      (.prime 4 199 211
        .high
        (.expo 2 1
          (.prime 4 211 223
            (.expo 0 2
              .low
              .high)
            .low)
          .high)))
    (.prime 3 139 149
      (.prime 4 241 251
        (.prime 3 131 137
          .high
          (.expo 2 1
            (.prime 4 233 239
              .high
              (.expo 0 2
                (.prime 3 137 139
                  (.prime 4 239 241
                    .high
                    .low)
                  .low)
                .high))
            .high))
        (.prime 3 131 137
          .high
          (.expo 2 1
            (.expo 0 2
              .low
              (.prime 3 137 139
                (.prime 4 251 257
                  .high
                  .low)
                .low))
            .high)))
      (.prime 4 241 251
        (.expo 2 1
          .low
          (.prime 4 233 239
            (.expo 0 2
              (.prime 4 229 233
                .high
                (.prime 3 149 151
                  .high
                  .low))
              .high)
            (.expo 0 2
              .low
              .high)))
        (.expo 2 1
          .low
          (.expo 0 2
            .low
            (.prime 4 251 257
              (.prime 3 149 151
                (.expo 0 3
                  .low
                  .high)
                .low)
              .low))))))
private def tree50 : Tree :=
  (.prime 3 173 179
    (.prime 4 223 227
      (.prime 4 199 211
        (.prime 3 163 167
          (.expo 2 1
            (.prime 3 157 163
              (.expo 0 2
                .low
                .high)
              .low)
            .high)
          (.expo 2 1
            .low
            (.prime 3 167 173
              .high
              (.expo 0 2
                .low
                .high))))
        (.prime 3 163 167
          (.expo 2 1
            .low
            (.prime 4 211 223
              (.prime 3 157 163
                .high
                (.expo 0 2
                  .low
                  .high))
              (.prime 3 157 163
                (.expo 0 2
                  .low
                  .high)
                .low)))
          (.expo 2 1
            .low
            (.prime 4 211 223
              (.prime 3 167 173
                (.expo 0 2
                  .low
                  .high)
                .low)
              .low))))
      (.prime 3 163 167
        (.prime 4 241 251
          (.expo 2 1
            .low
            (.prime 4 233 239
              (.prime 3 157 163
                (.expo 0 2
                  .low
                  (.prime 4 229 233
                    .high
                    .low))
                .low)
              .low))
          .low)
        .low))
    .low)
private def tree51 : Tree :=
  (.prime 4 313 317
    (.prime 3 139 149
      (.prime 4 283 293
        (.prime 3 131 137
          (.expo 2 1
            (.prime 4 271 277
              (.expo 0 2
                .low
                .high)
              (.expo 0 2
                .low
                (.prime 4 277 281
                  .high
                  .low)))
            .high)
          (.expo 2 1
            .low
            (.prime 4 271 277
              (.expo 0 2
                (.prime 4 263 269
                  .high
                  (.prime 3 137 139
                    .high
                    .low))
                .high)
              (.expo 0 2
                .low
                .high))))
        (.prime 3 131 137
          (.expo 2 1
            .low
            (.prime 4 293 307
              .high
              (.expo 0 2
                .low
                .high)))
          (.expo 2 1
            .low
            (.prime 4 293 307
              (.expo 0 2
                .low
                (.prime 3 137 139
                  .high
                  .low))
              .low))))
      .low)
    (.prime 3 139 149
      (.prime 4 349 353
        (.prime 3 131 137
          (.expo 2 1
            .low
            (.prime 4 331 337
              (.expo 0 2
                .low
                (.prime 4 317 331
                  .high
                  .low))
              .low))
          .low)
        .low)
      .low))
private def tree52 : Tree :=
  (.prime 4 283 293
    (.expo 2 1
      (.prime 3 181 191
        (.prime 4 271 277
          (.expo 0 2
            (.prime 4 263 269
              (.prime 3 179 181
                (.expo 1 2
                  .low
                  .high)
                .low)
              .low)
            .high)
          (.expo 0 2
            .low
            (.prime 4 277 281
              (.prime 3 179 181
                .high
                (.expo 1 2
                  .low
                  (.expo 0 3
                    .low
                    .high)))
              (.prime 3 179 181
                (.expo 1 2
                  .low
                  (.prime 4 281 283
                    .high
                    .low))
                .low))))
        .low)
      (.prime 3 181 191
        .high
        (.prime 4 271 277
          .high
          (.expo 0 2
            (.prime 4 277 281
              (.prime 3 191 193
                (.expo 1 2
                  .low
                  .high)
                .low)
              .low)
            .high))))
    (.expo 2 1
      .low
      (.prime 3 181 191
        (.prime 4 293 307
          .high
          (.expo 0 2
            (.prime 4 307 311
              (.prime 3 179 181
                (.expo 1 2
                  .low
                  .high)
                .low)
              .low)
            .high))
        (.prime 4 293 307
          (.expo 0 2
            .low
            (.prime 3 191 193
              .high
              (.expo 1 2
                .low
                (.expo 0 3
                  .low
                  .high))))
          .low))))
private def tree53 : Tree :=
  (.prime 4 349 353
    (.expo 2 1
      (.prime 4 331 337
        (.prime 3 167 173
          (.expo 0 2
            .low
            (.prime 4 317 331
              (.expo 1 2
                .low
                .high)
              .low))
          .low)
        .low)
      (.prime 4 331 337
        (.prime 3 167 173
          .high
          (.expo 0 2
            (.prime 4 317 331
              .high
              .low)
            .high))
        (.prime 3 167 173
          (.expo 0 2
            (.prime 4 337 347
              .high
              (.expo 1 2
                (.prime 4 347 349
                  .high
                  .low)
                .high))
            .high)
          (.expo 0 2
            .low
            .high))))
    (.expo 2 1
      .low
      (.prime 4 367 373
        (.prime 3 167 173
          (.expo 0 2
            (.prime 4 359 367
              (.prime 4 353 359
                (.expo 1 2
                  .low
                  (.expo 2 2
                    .low
                    .high))
                .low)
              .low)
            .high)
          (.expo 0 2
            .low
            (.prime 4 359 367
              (.prime 4 353 359
                (.expo 1 2
                  .low
                  .high)
                .low)
              .low)))
        (.prime 3 167 173
          (.expo 0 2
            .low
            (.prime 4 379 383
              (.prime 4 373 379
                .high
                (.expo 1 2
                  .low
                  .high))
              (.prime 4 383 389
                (.expo 1 2
                  .low
                  (.expo 0 3
                    (.expo 2 2
                      .low
                      .high)
                    .high))
                .low)))
          .low))))
private def tree54 : Tree :=
  (.prime 3 163 167
    (.prime 4 349 353
      (.expo 2 1
        (.prime 4 331 337
          (.prime 3 157 163
            (.expo 0 2
              (.prime 4 317 331
                .high
                (.expo 1 2
                  .low
                  .high))
              .high)
            (.expo 0 2
              .low
              (.prime 4 317 331
                .high
                (.expo 1 2
                  .low
                  .high))))
          (.prime 3 157 163
            (.expo 0 2
              .low
              .high)
            .low))
        .high)
      (.expo 2 1
        (.prime 4 367 373
          (.prime 3 157 163
            (.expo 0 2
              .low
              (.prime 4 359 367
                (.prime 4 353 359
                  .high
                  (.expo 1 2
                    .low
                    .high))
                .low))
            .low)
          .low)
        (.prime 4 367 373
          (.prime 3 157 163
            .high
            (.expo 0 2
              (.prime 4 359 367
                .high
                (.expo 1 2
                  (.expo 2 2
                    .low
                    .high)
                  .high))
              .high))
          (.prime 3 157 163
            .high
            (.expo 0 2
              .low
              .high)))))
    tree53)
private def tree55 : Tree :=
  (.prime 4 313 317
    (.prime 3 173 179
      (.prime 4 283 293
        (.prime 3 163 167
          .high
          (.expo 2 1
            (.prime 4 271 277
              .high
              (.prime 3 167 173
                .high
                (.expo 0 2
                  (.prime 4 277 281
                    (.expo 1 2
                      .low
                      .high)
                    .low)
                  .high)))
            .high))
        (.prime 3 163 167
          (.expo 2 1
            (.prime 3 157 163
              .high
              (.prime 4 293 307
                .high
                (.expo 0 2
                  (.prime 4 307 311
                    (.expo 1 2
                      .low
                      .high)
                    .low)
                  .high)))
            .high)
          (.expo 2 1
            (.prime 4 293 307
              (.prime 3 167 173
                (.expo 0 2
                  (.expo 1 2
                    .low
                    .high)
                  .high)
                (.expo 0 2
                  .low
                  .high))
              (.prime 3 167 173
                (.expo 0 2
                  .low
                  .high)
                .low))
            .high)))
      tree52)
    (.prime 3 173 179
      tree54
      (.prime 4 349 353
        (.expo 2 1
          .low
          (.prime 3 181 191
            (.prime 4 331 337
              (.expo 0 2
                .low
                (.prime 4 317 331
                  .high
                  (.prime 3 179 181
                    (.expo 1 2
                      .low
                      .high)
                    .low)))
              .low)
            .low))
        .low)))
private def tree56 : Tree :=
  (.prime 4 257 263
    (.prime 3 151 157
      (.expo 1 1
        tree49
        .high)
      (.expo 1 1
        tree50
        (.prime 3 173 179
          .high
          (.prime 4 223 227
            .high
            (.prime 4 241 251
              (.expo 2 1
                (.prime 3 181 191
                  .high
                  (.prime 4 233 239
                    .high
                    (.expo 0 2
                      (.prime 3 191 193
                        (.prime 4 239 241
                          .high
                          (.expo 1 2
                            .low
                            .high))
                        (.prime 4 239 241
                          (.expo 1 2
                            .low
                            .high)
                          .low))
                      .high)))
                .high)
              (.expo 2 1
                (.prime 3 181 191
                  .high
                  (.expo 0 2
                    .low
                    (.prime 4 251 257
                      (.prime 3 191 193
                        .high
                        (.expo 1 2
                          .low
                          .high))
                      .low)))
                .high))))))
    (.prime 3 151 157
      (.expo 1 1
        tree51
        (.prime 4 313 317
          .high
          (.prime 3 139 149
            .high
            (.prime 4 349 353
              .high
              (.expo 2 1
                (.prime 4 367 373
                  (.expo 0 2
                    (.prime 4 359 367
                      .high
                      (.prime 3 149 151
                        .high
                        .low))
                    .high)
                  (.expo 0 2
                    (.prime 4 379 383
                      (.prime 3 149 151
                        (.prime 4 373 379
                          (.expo 1 2
                            .low
                            .high)
                          .low)
                        .low)
                      .low)
                    .high))
                .high)))))
      (.expo 1 1
        .low
        tree55)))
private def tree57 : Tree :=
  (.prime 4 487 491
    (.expo 0 2
      (.prime 4 467 479
        (.prime 3 149 151
          (.prime 4 461 463
            .high
            (.expo 1 2
              (.prime 4 463 467
                .high
                .low)
              .high))
          .low)
        .low)
      .high)
    (.expo 0 2
      .low
      (.prime 4 503 509
        (.prime 3 149 151
          .high
          (.prime 4 491 499
            .high
            (.expo 1 2
              (.prime 4 499 503
                (.expo 0 3
                  .low
                  (.expo 2 2
                    .low
                    (.expo 0 4
                      .low
                      (.expo 3 1
                        .low
                        .high))))
                .low)
              .high)))
        (.prime 3 149 151
          (.prime 4 509 521
            .high
            (.expo 1 2
              (.expo 0 3
                .low
                (.prime 4 521 523
                  (.expo 2 2
                    (.expo 0 4
                      .low
                      .high)
                    .high)
                  .low))
              .high))
          (.prime 4 509 521
            (.expo 1 2
              .low
              (.expo 0 3
                .low
                (.expo 2 2
                  .low
                  .high)))
            .low)))))
private def tree58 : Tree :=
  (.prime 3 139 149
    (.prime 4 449 457
      .high
      (.prime 3 131 137
        .high
        (.expo 2 1
          (.prime 4 487 491
            (.expo 0 2
              (.prime 4 467 479
                (.prime 3 137 139
                  .high
                  (.prime 4 461 463
                    (.expo 1 2
                      .low
                      .high)
                    .low))
                (.prime 3 137 139
                  (.expo 1 2
                    .low
                    (.prime 4 479 487
                      .high
                      .low))
                  .low))
              .high)
            (.expo 0 2
              .low
              (.prime 4 503 509
                .high
                (.prime 3 137 139
                  .high
                  (.prime 4 509 521
                    (.expo 1 2
                      .low
                      .high)
                    .low)))))
          .high)))
    (.prime 4 449 457
      (.expo 2 1
        (.prime 4 421 431
          (.expo 0 2
            .low
            (.prime 4 401 409
              (.prime 3 149 151
                .high
                (.expo 1 2
                  .low
                  (.prime 4 397 401
                    .high
                    .low)))
              (.prime 3 149 151
                (.prime 4 409 419
                  (.expo 1 2
                    .low
                    .high)
                  .low)
                .low)))
          .low)
        (.prime 4 421 431
          .high
          (.expo 0 2
            (.prime 4 439 443
              .high
              (.prime 3 149 151
                .high
                (.expo 1 2
                  (.prime 4 443 449
                    .high
                    .low)
                  .high)))
            .high)))
      (.expo 2 1
        .low
        tree57)))
private def tree59 : Tree :=
  (.prime 3 131 137
    (.expo 2 1
      (.prime 4 577 587
        (.expo 0 2
          (.prime 4 557 563
            .high
            (.prime 4 569 571
              (.expo 1 2
                (.prime 4 563 569
                  .high
                  .low)
                .high)
              (.expo 1 2
                .low
                .high)))
          .high)
        (.expo 0 2
          .low
          .high))
      .high)
    (.expo 2 1
      (.prime 4 577 587
        (.expo 0 2
          .low
          (.prime 4 557 563
            (.prime 3 137 139
              (.prime 4 547 557
                (.expo 1 2
                  .low
                  (.prime 4 541 547
                    .high
                    (.expo 0 3
                      .low
                      .high)))
                .low)
              .low)
            .low))
        .low)
      (.prime 4 577 587
        .high
        (.expo 0 2
          (.prime 4 607 613
            (.prime 3 137 139
              .high
              (.prime 4 593 599
                .high
                (.expo 1 2
                  (.prime 4 601 607
                    (.prime 4 599 601
                      .high
                      (.expo 2 2
                        .low
                        .high))
                    .low)
                  .high)))
            (.prime 3 137 139
              .high
              (.prime 4 619 631
                (.expo 1 2
                  .low
                  (.prime 4 613 617
                    .high
                    (.prime 4 617 619
                      (.expo 2 2
                        .low
                        .high)
                      .low)))
                .low)))
          .high))))
private def tree60 : Tree :=
  (.prime 4 701 709
    (.expo 0 2
      (.prime 4 661 673
        (.prime 3 137 139
          (.prime 4 647 653
            (.expo 1 2
              (.prime 4 643 647
                (.expo 2 2
                  .low
                  .high)
                .low)
              .high)
            (.expo 1 2
              .low
              (.prime 4 653 659
                .high
                (.prime 4 659 661
                  (.expo 2 2
                    (.expo 1 3
                      (.expo 3 1
                        .low
                        .high)
                      .high)
                    .high)
                  (.expo 2 2
                    .low
                    (.expo 1 3
                      (.expo 3 1
                        .low
                        .high)
                      .high))))))
          .low)
        .low)
      (.prime 4 661 673
        .high
        (.prime 3 137 139
          .high
          (.prime 4 683 691
            .high
            (.expo 1 2
              (.prime 4 691 701
                .high
                .low)
              .high)))))
    (.expo 0 2
      .low
      (.prime 4 743 751
        (.prime 3 137 139
          .high
          (.prime 4 719 727
            (.expo 1 2
              .low
              (.prime 4 709 719
                .high
                (.expo 0 3
                  .low
                  (.expo 2 2
                    (.expo 1 3
                      .low
                      (.expo 0 4
                        .low
                        (.expo 3 1
                          .low
                          .high)))
                    .high))))
            .low))
        (.prime 3 137 139
          (.prime 4 761 769
            (.expo 1 2
              (.prime 4 751 757
                (.expo 0 3
                  .low
                  .high)
                .low)
              .high)
            (.expo 1 2
              .low
              (.prime 4 773 787
                (.expo 0 3
                  (.prime 4 769 773
                    .high
                    (.expo 2 2
                      .low
                      .high))
                  .high)
                .low)))
          .low))))
private def tree61 : Tree :=
  (.expo 1 1
    .low
    (.prime 4 523 541
      (.prime 3 173 179
        (.prime 4 449 457
          (.prime 3 163 167
            (.expo 2 1
              .low
              (.prime 4 421 431
                (.prime 3 157 163
                  (.expo 0 2
                    (.prime 4 401 409
                      (.expo 1 2
                        (.prime 4 397 401
                          .high
                          (.expo 2 2
                            (.expo 3 1
                              .low
                              .high)
                            .high))
                        .high)
                      .low)
                    .high)
                  (.expo 0 2
                    .low
                    (.prime 4 401 409
                      (.expo 1 2
                        (.prime 4 397 401
                          .high
                          (.expo 0 3
                            .low
                            (.expo 2 2
                              .low
                              (.expo 0 4
                                .low
                                .high))))
                        .high)
                      .low)))
                (.prime 3 157 163
                  (.expo 0 2
                    .low
                    (.prime 4 439 443
                      .high
                      (.expo 1 2
                        .low
                        (.prime 4 443 449
                          .high
                          (.expo 0 3
                            (.expo 2 2
                              .low
                              .high)
                            .high)))))
                  .low)))
            .low)
          .low)
        .low)
      .low))
private def tree62 : Tree :=
  (.prime 3 139 149
    (.prime 4 1051 1061
      (.prime 3 131 137
        (.expo 2 1
          .low
          (.prime 4 887 907
            (.expo 0 2
              (.prime 4 839 853
                (.prime 4 811 821
                  .high
                  (.expo 1 2
                    .low
                    .high))
                .low)
              .high)
            (.expo 0 2
              .low
              (.prime 4 971 977
                .high
                (.prime 4 1009 1013
                  (.expo 1 2
                    (.prime 4 991 997
                      .high
                      (.prime 4 997 1009
                        .high
                        (.expo 0 3
                          .low
                          (.expo 2 2
                            .low
                            .high))))
                    .high)
                  (.prime 4 1031 1033
                    (.expo 1 2
                      (.prime 4 1021 1031
                        (.expo 0 3
                          .low
                          (.prime 4 1013 1019
                            (.expo 2 2
                              .low
                              (.expo 0 4
                                .low
                                (.expo 3 1
                                  .low
                                  .high)))
                            .low))
                        .low)
                      .high)
                    (.expo 1 2
                      .low
                      (.prime 4 1039 1049
                        .high
                        (.expo 0 3
                          .low
                          .high)))))))))
        .low)
      .low)
    .low)
private def tree63 : Tree :=
  (.prime 3 127 131
    (.prime 4 389 397
      (.expo 0 1
        (.prime 4 257 263
          (.prime 3 109 113
            (.expo 1 1
              .low
              tree36)
            .low)
          .low)
        (.prime 4 257 263
          .high
          (.prime 3 109 113
            .high
            (.expo 1 1
              tree37
              .high))))
      (.expo 0 1
        .low
        (.prime 4 787 797
          (.prime 3 109 113
            (.expo 1 1
              tree39
              .high)
            tree40)
          tree48)))
    (.prime 4 389 397
      (.expo 0 1
        .low
        tree56)
      (.expo 0 1
        .low
        (.prime 4 787 797
          (.prime 3 151 157
            (.expo 1 1
              .low
              (.prime 4 523 541
                tree58
                (.prime 3 139 149
                  (.prime 4 641 643
                    tree59
                    (.prime 3 131 137
                      (.expo 2 1
                        (.prime 4 701 709
                          (.expo 0 2
                            .low
                            (.prime 4 661 673
                              (.prime 4 647 653
                                .high
                                (.expo 1 2
                                  (.prime 4 653 659
                                    (.expo 0 3
                                      .low
                                      .high)
                                    .low)
                                  .high))
                              .low))
                          .low)
                        .high)
                      (.expo 2 1
                        .low
                        tree60)))
                  .low)))
            tree61)
          (.prime 3 151 157
            (.expo 1 1
              .low
              (.prime 4 1583 1597
                tree62
                .low))
            .low)))))
private def tree64 : Tree :=
  (.prime 3 199 211
    (.prime 4 241 251
      (.expo 2 1
        (.prime 4 233 239
          (.expo 0 2
            (.prime 4 229 233
              (.prime 3 197 199
                .high
                (.prime 4 227 229
                  .high
                  (.expo 1 2
                    .low
                    .high)))
              (.prime 3 197 199
                (.expo 1 2
                  .low
                  .high)
                .low))
            .high)
          (.expo 0 2
            .low
            (.prime 3 197 199
              .high
              (.prime 4 239 241
                .high
                (.expo 1 2
                  (.expo 0 3
                    .low
                    .high)
                  .high)))))
        .high)
      (.expo 2 1
        .low
        .high))
    (.prime 4 241 251
      (.expo 2 1
        (.prime 4 233 239
          (.prime 3 211 223
            (.expo 0 2
              .low
              (.prime 4 229 233
                (.prime 4 227 229
                  (.expo 1 2
                    .low
                    .high)
                  .low)
                .low))
            .low)
          .low)
        (.prime 4 233 239
          (.prime 3 211 223
            .high
            (.expo 0 2
              (.prime 4 229 233
                (.prime 4 227 229
                  .high
                  (.expo 1 2
                    .low
                    .high))
                .low)
              .high))
          (.prime 3 211 223
            .high
            (.expo 0 2
              .low
              (.prime 4 239 241
                .high
                (.expo 1 2
                  (.expo 0 3
                    .low
                    (.expo 2 2
                      .low
                      .high))
                  .high))))))
      (.expo 2 1
        .low
        (.prime 3 211 223
          (.expo 0 2
            .low
            (.prime 4 251 257
              .high
              (.expo 1 2
                .low
                .high)))
          .low))))
private def tree65 : Tree :=
  (.prime 4 223 227
    (.prime 3 223 227
      (.prime 4 199 211
        .high
        (.prime 3 199 211
          .high
          (.expo 2 1
            (.prime 4 211 223
              (.disord 3 4)
              (.prime 3 211 223
                (.expo 0 2
                  .low
                  .high)
                (.disord 3 4)))
            .high)))
      (.disord 3 4))
    (.prime 3 223 227
      tree64
      (.prime 4 241 251
        (.prime 3 241 251
          (.expo 2 1
            .low
            (.prime 4 233 239
              (.prime 3 233 239
                (.expo 0 2
                  .low
                  (.prime 4 229 233
                    .high
                    (.prime 3 229 233
                      .high
                      (.disord 3 4))))
                (.disord 3 4))
              (.prime 3 233 239
                (.expo 0 2
                  .low
                  (.prime 3 229 233
                    (.prime 3 227 229
                      (.prime 4 239 241
                        (.expo 1 2
                          .low
                          (.expo 0 3
                            .low
                            (.expo 2 2
                              .low
                              (.expo 1 3
                                .low
                                (.expo 0 4
                                  (.expo 3 1
                                    (.expo 4 1
                                      .low
                                      (.expo 2 3
                                        (.expo 1 4
                                          .low
                                          .high)
                                        .high))
                                    .high)
                                  .high)))))
                        .low)
                      .low)
                    .low))
                .low)))
          (.disord 3 4))
        .low)))
private def tree66 : Tree :=
  (.prime 3 389 397
    (.expo 0 1
      .low
      (.prime 4 257 263
        (.prime 3 257 263
          (.expo 1 1
            .low
            tree65)
          (.disord 3 4))
        (.prime 3 257 263
          (.expo 1 1
            .low
            (.prime 4 313 317
              (.prime 3 223 227
                (.prime 4 283 293
                  (.prime 3 199 211
                    (.expo 2 1
                      .low
                      (.prime 4 271 277
                        (.expo 0 2
                          (.prime 4 263 269
                            (.prime 3 197 199
                              .high
                              (.expo 1 2
                                .low
                                .high))
                            .low)
                          .high)
                        (.expo 0 2
                          .low
                          (.prime 4 277 281
                            (.prime 3 197 199
                              .high
                              (.expo 1 2
                                (.expo 0 3
                                  .low
                                  (.expo 2 2
                                    .low
                                    .high))
                                .high))
                            (.prime 3 197 199
                              (.expo 1 2
                                (.prime 4 281 283
                                  (.expo 0 3
                                    .low
                                    (.expo 2 2
                                      .low
                                      .high))
                                  .low)
                                .high)
                              .low)))))
                    .low)
                  .low)
                .low)
              .low))
          .low)))
    (.disord 3 4))
private def tree67 : Tree :=
  (.prime 3 89 97
    (.prime 2 11 13
      (.prime 4 193 197
        (.prime 3 61 67
          .high
          (.prime 4 127 131
            .high
            (.expo 0 1
              (.prime 3 73 79
                .high
                (.prime 4 151 157
                  .high
                  (.expo 1 1
                    (.prime 3 83 89
                      .high
                      (.prime 4 173 179
                        .high
                        (.expo 2 1
                          .low
                          (.prime 4 181 191
                            .high
                            (.prime 4 191 193
                              .high
                              .low)))))
                    .high)))
              .high)))
        (.prime 3 61 67
          (.prime 4 389 397
            .high
            (.expo 0 1
              (.prime 3 53 59
                .high
                (.prime 4 787 797
                  .high
                  (.expo 1 1
                    (.prime 4 1583 1597
                      .high
                      tree19)
                    .high)))
              .high))
          tree27))
      tree32)
    (.prime 2 11 13
      (.prime 4 193 197
        (.prime 3 193 197
          (.prime 4 127 131
            (.prime 3 127 131
              (.expo 0 1
                (.prime 4 109 113
                  .high
                  (.prime 3 109 113
                    .high
                    (.expo 1 1
                      (.prime 4 113 127
                        (.disord 3 4)
                        (.prime 3 113 127
                          (.expo 2 1
                            .low
                            .high)
                          (.disord 3 4)))
                      .high)))
                .high)
              (.disord 3 4))
            (.prime 3 127 131
              tree34
              tree35))
          (.disord 3 4))
        (.prime 3 193 197
          tree63
          (.prime 4 389 397
            tree66
            .low)))
      .low))
private def tree68 : Tree :=
  (.prime 0 5 7
    (.prime 4 43 47
      tree0
      (.prime 3 43 47
        (.prime 2 13 17
          (.prime 4 89 97
            .high
            (.prime 3 29 31
              .high
              tree9))
          tree15)
        (.prime 2 13 17
          (.prime 4 89 97
            (.prime 3 89 97
              (.prime 2 11 13
                .high
                (.prime 4 61 67
                  (.prime 3 61 67
                    .high
                    (.disord 3 4))
                  (.prime 3 61 67
                    (.expo 0 1
                      (.prime 3 53 59
                        (.prime 4 73 79
                          .high
                          (.prime 3 47 53
                            .high
                            (.expo 1 1
                              .low
                              .high)))
                        (.prime 4 73 79
                          (.expo 1 1
                            (.prime 4 67 71
                              (.prime 3 59 61
                                (.expo 2 1
                                  .low
                                  .high)
                                .low)
                              .low)
                            .high)
                          (.expo 1 1
                            .low
                            (.prime 4 83 89
                              (.prime 4 79 83
                                (.prime 3 59 61
                                  (.expo 2 1
                                    .low
                                    .high)
                                  .low)
                                .low)
                              .low))))
                      .high)
                    tree16)))
              (.disord 3 4))
            tree67)
          .low)))
    (.disord 0 1))
private def tree69 : Tree :=
  (.prime 2 43 47
    (.prime 4 29 31
      (.prime 3 29 31
        (.prime 2 29 31
          (.prime 4 23 29
            (.disord 2 4)
            (.prime 3 23 29
              (.disord 2 3)
              (.disord 3 4)))
          (.disord 2 3))
        (.disord 3 4))
      (.prime 3 29 31
        (.prime 2 29 31
          (.prime 4 31 37
            (.prime 3 23 29
              (.disord 2 3)
              (.prime 2 23 29
                .high
                (.disord 2 3)))
            (.prime 3 23 29
              (.disord 2 3)
              (.prime 2 23 29
                (.expo 0 1
                  .low
                  (.prime 4 37 41
                    .high
                    (.expo 1 1
                      .low
                      (.prime 4 41 43
                        (.expo 0 2
                          (.expo 2 1
                            (.expo 1 2
                              .low
                              (.expo 3 1
                                .low
                                .high))
                            .high)
                          .high)
                        .low))))
                (.disord 2 3))))
          (.disord 2 3))
        (.prime 2 29 31
          (.prime 4 31 37
            (.disord 3 4)
            (.prime 3 31 37
              (.prime 2 23 29
                (.expo 0 1
                  .low
                  (.prime 4 37 41
                    (.expo 1 1
                      .low
                      .high)
                    .low))
                .low)
              .low))
          .low)))
    (.disord 2 3))
private def tree70 : Tree :=
  (.prime 4 19 23
    (.prime 3 19 23
      (.prime 2 19 23
        (.prime 1 5 7
          (.disord 0 1)
          (.prime 0 5 7
            .high
            (.disord 0 1)))
        (.disord 2 3))
      (.disord 3 4))
    (.prime 3 19 23
      (.prime 2 19 23
        (.prime 1 5 7
          (.disord 0 1)
          (.prime 0 5 7
            (.prime 4 43 47
              .high
              (.prime 3 13 17
                .high
                (.prime 2 13 17
                  .high
                  (.prime 4 89 97
                    .high
                    (.prime 4 193 197
                      .high
                      (.prime 3 17 19
                        (.disord 2 3)
                        (.prime 2 17 19
                          .high
                          (.disord 2 3))))))))
            (.disord 0 1)))
        (.disord 2 3))
      (.prime 2 19 23
        (.prime 1 5 7
          (.disord 0 1)
          tree68)
        (.prime 1 5 7
          (.disord 0 1)
          (.prime 0 5 7
            (.prime 4 43 47
              (.prime 3 43 47
                tree69
                (.disord 3 4))
              (.prime 3 43 47
                (.prime 2 43 47
                  (.prime 4 89 97
                    (.prime 3 29 31
                      (.prime 2 29 31
                        (.prime 4 61 67
                          (.prime 3 23 29
                            (.disord 2 3)
                            .low)
                          (.prime 3 23 29
                            (.disord 2 3)
                            .low))
                        (.disord 2 3))
                      .low)
                    .low)
                  (.disord 2 3))
                .low))
            (.disord 0 1))))))
private def tree71 : Tree :=
  (.prime 3 13 17
    (.prime 2 13 17
      (.prime 1 13 17
        (.prime 4 29 31
          .high
          (.prime 3 11 13
            (.disord 1 3)
            (.prime 2 11 13
              (.disord 1 2)
              (.disord 2 3))))
        (.disord 1 2))
      (.disord 2 3))
    (.prime 2 13 17
      (.prime 1 13 17
        (.prime 4 29 31
          (.prime 2 11 13
            (.disord 1 2)
            (.prime 1 11 13
              (.prime 4 23 29
                .high
                (.prime 3 17 19
                  .high
                  (.expo 0 1
                    (.expo 1 1
                      (.expo 2 1
                        .low
                        (.expo 3 1
                          .low
                          .high))
                      .high)
                    .high)))
              (.disord 1 2)))
          (.prime 2 11 13
            (.disord 1 2)
            (.prime 1 11 13
              (.prime 4 31 37
                (.prime 3 17 19
                  .high
                  (.expo 0 1
                    .low
                    .high))
                (.prime 3 17 19
                  (.expo 0 1
                    .low
                    .high)
                  .low))
              (.disord 1 2))))
        (.disord 1 2))
      (.prime 1 13 17
        (.prime 4 29 31
          (.prime 1 11 13
            (.prime 4 23 29
              (.prime 3 17 19
                (.disord 2 3)
                .low)
              .low)
            .low)
          .low)
        .low)))
private def tree72 : Tree :=
  (.prime 3 19 23
    (.prime 2 19 23
      (.prime 1 19 23
        (.prime 0 5 7
          (.prime 4 43 47
            tree71
            (.prime 3 13 17
              (.prime 2 13 17
                (.prime 1 13 17
                  (.prime 4 89 97
                    (.prime 3 11 13
                      (.disord 1 3)
                      (.prime 2 11 13
                        (.disord 1 2)
                        (.disord 2 3)))
                    (.prime 3 11 13
                      (.disord 1 3)
                      (.prime 2 11 13
                        (.disord 1 2)
                        (.disord 2 3))))
                  (.disord 1 2))
                (.disord 2 3))
              (.prime 2 13 17
                (.prime 1 13 17
                  (.prime 4 89 97
                    (.prime 2 11 13
                      (.disord 1 2)
                      .low)
                    (.prime 2 11 13
                      (.disord 1 2)
                      .low))
                  (.disord 1 2))
                .low)))
          (.prime 4 43 47
            (.prime 3 13 17
              (.prime 2 13 17
                (.prime 1 13 17
                  (.prime 4 29 31
                    (.prime 3 11 13
                      (.disord 1 3)
                      .low)
                    .low)
                  (.disord 1 2))
                (.disord 2 3))
              .low)
            .low))
        (.disord 1 2))
      (.disord 2 3))
    (.prime 2 19 23
      (.prime 1 19 23
        (.prime 0 5 7
          (.prime 4 43 47
            (.prime 3 43 47
              (.prime 2 13 17
                (.prime 1 13 17
                  (.prime 4 29 31
                    (.prime 3 29 31
                      (.prime 2 11 13
                        (.disord 1 2)
                        (.prime 1 11 13
                          (.prime 4 23 29
                            (.disord 3 4)
                            .low)
                          (.disord 1 2)))
                      (.disord 3 4))
                    (.prime 3 29 31
                      (.prime 2 11 13
                        (.disord 1 2)
                        .low)
                      .low))
                  (.disord 1 2))
                .low)
              (.disord 3 4))
            .low)
          .low)
        (.disord 1 2))
      .low))
private def tree73 : Tree :=
  (.prime 0 7 11
    (.prime 4 19 23
      (.prime 3 19 23
        (.prime 2 19 23
          (.prime 1 19 23
            (.prime 0 5 7
              (.prime 4 13 17
                (.prime 3 13 17
                  .high
                  (.disord 3 4))
                (.prime 3 13 17
                  (.prime 2 13 17
                    .high
                    (.disord 2 3))
                  (.prime 2 13 17
                    (.prime 1 13 17
                      .high
                      (.disord 1 2))
                    (.prime 1 13 17
                      (.prime 1 11 13
                        (.prime 4 17 19
                          (.disord 2 4)
                          (.prime 3 17 19
                            (.disord 2 3)
                            (.disord 3 4)))
                        (.prime 4 17 19
                          (.disord 2 4)
                          .low))
                      .low))))
              (.prime 4 13 17
                (.prime 3 13 17
                  (.prime 2 13 17
                    (.prime 1 13 17
                      (.prime 4 11 13
                        (.disord 1 4)
                        (.prime 3 11 13
                          (.disord 1 3)
                          (.disord 3 4)))
                      (.disord 1 2))
                    (.disord 2 3))
                  (.disord 3 4))
                (.prime 3 13 17
                  (.prime 2 13 17
                    (.prime 1 13 17
                      (.prime 3 11 13
                        (.disord 1 3)
                        (.prime 2 11 13
                          (.disord 1 2)
                          (.disord 2 3)))
                      (.disord 1 2))
                    (.disord 2 3))
                  .low)))
            (.disord 1 2))
          (.disord 2 3))
        (.disord 3 4))
      tree72)
    .low)
private def whole : Tree :=
  (.prime 4 7 11
    (.prime 3 7 11
      (.prime 2 7 11
        (.prime 1 7 11
          .high
          (.disord 1 2))
        (.disord 2 3))
      (.disord 3 4))
    (.prime 3 7 11
      (.prime 2 7 11
        (.prime 1 7 11
          (.prime 0 7 11
            .high
            (.disord 0 1))
          (.disord 1 2))
        (.disord 2 3))
      (.prime 2 7 11
        (.prime 1 7 11
          (.prime 0 7 11
            (.prime 4 19 23
              .high
              (.prime 3 19 23
                .high
                (.prime 2 5 7
                  (.disord 0 2)
                  (.prime 1 5 7
                    (.disord 0 1)
                    (.disord 1 2)))))
            (.disord 0 1))
          (.disord 1 2))
        (.prime 1 7 11
          (.prime 0 7 11
            tree70
            (.disord 0 1))
          tree73))))
def initial : State := fun _ => ⟨5, 0, 1, 0⟩
set_option maxHeartbeats 4000000 in
lemma certified : verify whole initial = true := by decide +kernel
end FiveFactors

open FiveFactors in
theorem OMA.solution : OMA.R_oeis_a228947_R1_H3_R1_H2_R2.H1 := by
  intro m hodd hcard hthree _ heq
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hcard
  let p := m.primeFactors.orderEmbOfFin hcard
  let e (i : Fin 5) := m.factorization (p i)
  have mem (i : Fin 5) := m.primeFactors.orderEmbOfFin_mem hcard i
  have hp (i : Fin 5) : (p i).Prime := Nat.prime_of_mem_primeFactors (mem i)
  have prod_id (f : ℕ → ℚ) : mul5 (f ∘ p) = ∏ q ∈ m.primeFactors, f q := by
    rw [← m.primeFactors.map_orderEmbOfFin_univ hcard, Finset.prod_map, Fin.prod_univ_five]
    rfl
  have he := normalized hm heq
  rw [← prod_id (fun q => S q (m.factorization q)), ← prod_id F] at he
  apply sound p e hp p.strictMono he _ _ certified
  intro i
  have hd : p i ∣ m := Nat.dvd_of_mem_primeFactors (mem i)
  have hepos : 1 ≤ e i := (hp i).factorization_pos_of_dvd hm hd
  refine ⟨(by decide : 2 ≤ 5), ?_, Or.inl rfl, hepos, Or.inl rfl⟩
  change 5 ≤ p i
  have h2 : p i ≠ 2 := by
    intro h
    rw [h] at hd
    obtain ⟨k, hk⟩ := hodd
    omega
  have h3 : p i ≠ 3 := fun h => hthree (h ▸ hd)
  have hp' := hp i
  by_contra! h4
  have hge := hp'.two_le
  have hne : p i ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp')
  omega
