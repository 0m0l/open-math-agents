import OMAStatements.S_oeis_a224400
import Mathlib

/-!
# A finite disproof of the asymptotic for OEIS A224400

Credit: @FahadSirafy (AI-assisted proof with ChatGPT)
Original question: https://oeis.org/A224400
Project: https://lefttosolve.com/p/oeis-a224400

The nine digit thresholds give an additive walk on a finite group. Its limiting
law is uniform. The five initial tests are counted exactly, as are the marginal frequencies
for two tests of prime periods five and seven. Additional primes
are grouped by a prime factor of their order. Two bounds for the conditional
second moment, one by extension to the field and one by summing over slopes,
control the newly exposed subgroup. The two-term inclusion-exclusion bound
accounts for correlations. The final integers encode choices of sieve rows.
Each stage checks its own primality, order, period and rounding inequalities
using kernel reduction. No assumptions on the distribution of primes with a
given order are needed.

The digit identity and finite sieve are discussed in project note #575999 by
intellicoins1. Notes #609927 by nijv and #2510363 by perturbedmuffin discuss
second moments and the difficulty of correlations between tests.
-/

namespace DigitSieve

open OMA.S_oeis_a224400

private lemma sum_threshold (a : ℕ) (ha : a < 10) :
    (∑ j : Fin 9, if j.val < a then (1 : ℕ) else 0) = a := by
  interval_cases a <;> decide

/-- In a descending little-endian list, digits above each threshold form a prefix.
Adding the next digit increases exactly those prefix lengths below it. -/
private lemma descending_digits_identity (l : List ℕ)
    (hs : l.Pairwise (fun a b => b ≤ a)) (hb : ∀ a ∈ l, a < 10) :
    9 * Nat.ofDigits 10 l + 9 =
      ∑ j : Fin 9, 10 ^ (l.filter fun d => j.val < d).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hle, hs⟩ := List.pairwise_cons.mp hs
    have ha := hb a (by simp)
    specialize ih hs (fun d hd => hb d (by simp [hd]))
    have step (j : Fin 9) :
        10 ^ ((a :: l).filter fun d => j.val < d).length + 9 =
        10 * 10 ^ (l.filter fun d => j.val < d).length +
          9 * (if j.val < a then (1 : ℕ) else 0) := by
      by_cases h : j.val < a
      · simp [h, pow_succ, Nat.mul_comm]
      · have hz : (l.filter fun d => j.val < d) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro d hd
          have := hle d hd
          simp only [decide_eq_true_eq]
          omega
        simp [h, hz]
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => step j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_threshold a ha, ← ih] at he
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      show (9 : ℕ) • (9 : ℕ) = 81 by decide] at he
    rw [Nat.ofDigits_cons]
    omega

theorem sortDigits_identity (k : ℕ) :
    9 * sortDigits k + 9 =
      ∑ j : Fin 9, 10 ^ ((Nat.digits 10 k).filter fun d => j.val < d).length := by
  have hp := List.perm_insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits 10 k)
  unfold sortDigits
  rw [descending_digits_identity _ (List.pairwise_insertionSort _ _)
    (fun _ hd => Nat.digits_lt_base (by decide) (hp.mem_iff.mp hd))]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun n : ℕ => (10 : ℕ) ^ n) (hp.filter (fun d => j.val < d)).length_eq

private lemma nonzero_le_ofDigits (l : List ℕ) :
    (l.filter fun d => 0 < d).length ≤ Nat.ofDigits 10 l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Nat.ofDigits_cons]
    by_cases h : 0 < a <;> simp [h] <;> omega

theorem nonzero_le_sortDigits (k : ℕ) :
    ((Nat.digits 10 k).filter fun d => 0 < d).length ≤ sortDigits k := by
  have hp := List.perm_insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits 10 k)
  rw [← (hp.filter (fun d => 0 < d)).length_eq]
  exact nonzero_le_ofDigits _

/-- A modular hit certifies compositeness when enough digits are nonzero. -/
theorem hit_not_P {k p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk : p < ((Nat.digits 10 k).filter fun d => 0 < d).length)
    (hh : (∑ j : Fin 9, (10 : ZMod p) ^
      ((Nat.digits 10 k).filter fun d => j.val < d).length) = 9) : ¬ P k := by
  have he := congrArg (fun n : ℕ => (n : ZMod p)) (sortDigits_identity k)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow,
    Nat.cast_ofNat, hh, add_eq_right] at he
  have hdiv : p ∣ 9 * sortDigits k := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using he
  have h3 : ¬ p ∣ 3 := fun hd => (not_le.mpr hp3) (Nat.le_of_dvd (by decide) hd)
  have h9 : ¬ p ∣ 9 := hp.not_dvd_mul h3 h3
  have hd := (hp.dvd_mul.mp hdiv).resolve_left h9
  exact fun h => Nat.not_prime_of_dvd_of_lt hd hp.two_le
    (hk.trans_le (nonzero_le_sortDigits k)) h.2.2

/-- It suffices to know the nine digit counts modulo any common exponent. -/
theorem residue_hit_not_P {k p L : ℕ} [NeZero L] (hp : p.Prime) (hp3 : 3 < p)
    (hk : p < ((Nat.digits 10 k).filter fun d => 0 < d).length)
    (hL : (10 : ZMod p) ^ L = 1) (t : Fin 9 → ZMod L)
    (ht : ∀ j, t j = ↑((Nat.digits 10 k).filter fun d => j.val < d).length)
    (hh : (∑ j, (10 : ZMod p) ^ (t j).val) = 9) : ¬ P k := by
  apply hit_not_P hp hp3 hk
  refine Eq.trans (Finset.sum_congr rfl ?_) hh
  intro j _
  rw [ht, ZMod.val_natCast]
  exact pow_eq_pow_mod _ hL

end DigitSieve

namespace DigitSieve

/-- Joining two blocks of decimal digits adds their threshold counts.
The zero padding in the lower block is below every threshold. -/
theorem threshold_count_add (m i : ℕ) (hi : i < 10 ^ m) (j t : ℕ) :
    ((Nat.digits 10 (i + 10 ^ m * j)).filter fun d => t < d).length =
      ((Nat.digits 10 i).filter fun d => t < d).length +
      ((Nat.digits 10 j).filter fun d => t < d).length := by
  by_cases hj : j = 0
  · simp [hj]
  have hlen : (Nat.digits 10 i).length ≤ m :=
    (Nat.digits_length_le_iff (by decide) i).mpr hi
  have he := Nat.digits_append_zeroes_append_digits (b := 10) (n := i)
    (k := m - (Nat.digits 10 i).length) (by decide) (Nat.pos_of_ne_zero hj)
  rw [Nat.add_sub_of_le hlen] at he
  rw [← he]
  simp [List.filter_append]

theorem digit_add (L : ℕ) [NeZero L] (i : ℕ) (hi : i < 10 ^ (9 * L)) (j : ℕ) :
    (fun t : Fin 9 =>
      (↑((Nat.digits 10 (i + 10 ^ (9 * L) * j)).filter fun d => t.val < d).length : ZMod L)) =
    (fun t : Fin 9 => (↑((Nat.digits 10 i).filter fun d => t.val < d).length : ZMod L)) +
    (fun t : Fin 9 => (↑((Nat.digits 10 j).filter fun d => t.val < d).length : ZMod L)) := by
  funext t
  simp only [Pi.add_apply, threshold_count_add _ _ hi, Nat.cast_add]

end DigitSieve

namespace DigitSieve

/-- Build the desired counts from the highest threshold downwards.
At each step fewer than L copies of one nonzero digit suffice. -/
private lemma threshold_word {L : ℕ} [NeZero L] (t : Fin 9 → ZMod L) (n : ℕ) (hn : n ≤ 9) :
    ∃ l : List ℕ, l.length ≤ n * L ∧ (∀ d ∈ l, 0 < d ∧ d < 10) ∧
      ∀ j : Fin 9, 9 - n ≤ j.val → ((l.filter fun d => j.val < d).length : ZMod L) = t j := by
  induction n with
  | zero =>
      refine ⟨[], by simp, by simp, ?_⟩
      intro j hj
      omega
  | succ n ih =>
      obtain ⟨l, hl, hd, ht⟩ := ih (by omega)
      let i : Fin 9 := ⟨8 - n, by omega⟩
      let r : ZMod L := t i - ((l.filter fun d => i.val < d).length : ZMod L)
      refine ⟨List.replicate r.val (i.val + 1) ++ l, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_replicate, Nat.succ_mul]
        have := r.val_lt
        omega
      · intro d h
        rcases List.mem_append.mp h with h | h
        · rw [List.eq_of_mem_replicate h]
          omega
        · exact hd d h
      · intro j hj
        have hle : i.val ≤ j.val := by dsimp [i]; omega
        rcases Nat.eq_or_lt_of_le hle with he | hlt
        · obtain rfl : i = j := Fin.ext he
          rw [List.filter_append, List.filter_replicate]
          simp [r]
        · have hnlt : ¬ j.val < i.val + 1 := by omega
          have hj' : 9 - n ≤ j.val := by dsimp [i] at hlt; omega
          rw [List.filter_append, List.filter_replicate]
          simpa [hnlt] using ht j hj'

theorem digit_surjective (L : ℕ) [NeZero L] :
    Function.Surjective (fun i : Fin (10 ^ (9 * L)) => fun j : Fin 9 =>
      (↑((Nat.digits 10 i.val).filter fun d => j.val < d).length : ZMod L)) := by
  intro t
  obtain ⟨l, hl, hd, ht⟩ := threshold_word t 9 le_rfl
  have hb : ∀ d ∈ l, d < 10 := fun d h => (hd d h).2
  have hlt : Nat.ofDigits 10 l < 10 ^ (9 * L) :=
    (Nat.ofDigits_lt_base_pow_length (by decide) hb).trans_le
      (Nat.pow_le_pow_right (by decide) hl)
  have he : Nat.digits 10 (Nat.ofDigits 10 l) = l :=
    Nat.digits_ofDigits 10 (by decide) l hb
      (fun h => (hd _ (List.getLast_mem h)).1.ne')
  refine ⟨⟨Nat.ofDigits 10 l, hlt⟩, ?_⟩
  funext j
  simp only [he]
  exact ht j (Nat.zero_le _)

end DigitSieve

namespace DigitSieve

open OMA.S_oeis_a224400
open scoped Classical

/-- The proposed asymptotic would force at least a tenth of all integers below
each sufficiently large cutoff to satisfy the digit condition. -/
lemma count_lower (h : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => (7.75 : ℝ) * n)) :
    ∀ᶠ x : ℕ in Filter.atTop, (x : ℝ) / 10 ≤ (Nat.count P x : ℝ) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (h.isLittleO.bound (show (0 : ℝ) < 1 / 31 by norm_num))
  filter_upwards [Filter.eventually_ge_atTop (9 * N + 90)] with x hx
  let n := x / 9 + 1
  have hn : N ≤ n := by dsimp [n]; omega
  have hp : 0 < n := by dsimp [n]; omega
  have he := hN n hn
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg
    (show (0 : ℝ) ≤ 7.75 * n by positivity), abs_le] at he
  have hpos : 0 < a n := by
    have : (0 : ℝ) < a n := by linarith [show (0 : ℝ) < n by exact_mod_cast hp]
    exact_mod_cast this
  have hle : a n ≤ 8 * n := by
    have : (a n : ℝ) ≤ 8 * n := by linarith
    exact_mod_cast this
  have hax : a n ≤ x := by dsimp [n] at *; omega
  have heq : Nat.count P (a n) = n - 1 :=
    Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero (show Nat.nth P (n - 1) ≠ 0 from hpos.ne'))
  have hc := Nat.count_monotone P hax
  rw [heq] at hc
  have : x ≤ 10 * Nat.count P x := by dsimp [n] at hc; omega
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10), mul_comm]
  exact_mod_cast this

end DigitSieve

namespace DigitSieve

open scoped Classical
open Finset

variable {G : Type} [Fintype G]

/-- Choose one block representing each possible increment. On these blocks every
target is hit uniformly. On the remaining blocks we retain the previous error. -/
private lemma one_block {B : ℕ} (w : Fin B → G) (hs : Function.Surjective w)
    (A : G → ℝ) (c : ℝ) (hA : ∀ g, A g ≤ c) :
    (∑ i, A (w i)) ≤ (∑ g, A g) + ((B : ℝ) - Fintype.card G) * c := by
  let r : G → Fin B := Function.surjInv hs
  have hr : Function.RightInverse r w := Function.rightInverse_surjInv hs
  let s := Finset.univ.image r
  have hsCard : s.card = Fintype.card G := Finset.card_image_of_injective _ hr.injective
  have hle : Fintype.card G ≤ B := by simpa using Fintype.card_le_of_surjective w hs
  rw [← Finset.sum_add_sum_compl s]
  apply add_le_add
  · exact le_of_eq (by
      unfold s
      rw [Finset.sum_image hr.injective.injOn]
      exact Finset.sum_congr rfl (fun g _ => congrArg A (hr g)))
  · calc
      _ ≤ ∑ _i ∈ sᶜ, c := Finset.sum_le_sum (fun i _ => hA (w i))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
        Fintype.card_fin, hsCard, Nat.cast_sub hle]

variable [AddCommGroup G]

private lemma walk_bound {B : ℕ} (f : ℕ → G)
    (hs : Function.Surjective (fun i : Fin B => f i.val))
    (ha : ∀ i < B, ∀ j : ℕ, f (i + B * j) = f i + f j)
    (A : G → ℝ) (h₀ : ∀ g, 0 ≤ A g) (h₁ : ∀ g, A g ≤ 1) (n : ℕ) (a : G) :
    (∑ j : Fin (B^n), A (f j.val + a)) ≤
      (B : ℝ)^n * ((∑ g, A g) / Fintype.card G) + ((B : ℝ) - Fintype.card G)^n := by
  induction n generalizing a with
  | zero =>
    have hp : 0 ≤ ∑ g, A g := Finset.sum_nonneg (fun i _ => h₀ i)
    change (∑ j : Fin 1, A (f j.val + a)) ≤ _
    rw [Fin.sum_univ_one, pow_zero, pow_zero, one_mul]
    refine (h₁ _).trans (le_add_of_nonneg_left ?_)
    exact div_nonneg hp (by positivity)
  | succ n ih =>
    let D := (B : ℝ)^n * ((∑ g, A g) / Fintype.card G) + ((B : ℝ) - Fintype.card G)^n
    let F : G → ℝ := fun g => ∑ j : Fin (B^n), A (f j.val + (g + a))
    have hF : ∀ g, F g ≤ D := fun g => ih (g + a)
    have hsum : (∑ g, F g) = (B : ℝ)^n * (∑ g, A g) := by
      unfold F
      rw [Finset.sum_comm]
      calc
        _ = ∑ _ : Fin (B^n), ∑ g, A g := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact (Equiv.sum_comp (Equiv.addRight a) (fun x => A (f j.val + x))).trans
            (Equiv.sum_comp (Equiv.addLeft (f j.val)) A)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow]
    rw [pow_succ B, ← Equiv.sum_comp (finProdFinEquiv (m := B^n) (n := B)),
      Fintype.sum_prod_type, Finset.sum_comm]
    calc
      _ = ∑ i : Fin B, F (f i.val) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change A (f (i.val + B * j.val) + a) = A (f j.val + (f i.val + a))
        rw [ha i.val i.isLt j.val, add_comm (f i.val), add_assoc]
      _ ≤ _ := one_block _ hs F D hF
      _ = _ := by
        rw [hsum]
        unfold D
        have hG : (Fintype.card G : ℝ) ≠ 0 := by positivity
        rw [pow_succ (B : ℝ), pow_succ ((B : ℝ) - Fintype.card G)]
        field_simp
        ring

/-- Block concatenation with a surjective increment map gives asymptotic
uniformity. The error after n blocks is at most (1 - |G|/B)^n. -/
theorem digit_mixing (f : ℕ → G) {B : ℕ} (hB : 0 < B)
    (hs : Function.Surjective (fun i : Fin B => f i.val))
    (ha : ∀ i < B, ∀ j : ℕ, f (i + B * j) = f i + f j) (P : G → Prop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.count (fun i => P (f i)) (B^n) : ℝ) / ↑(B^n : ℕ) ≤
        (Nat.card {g // P g} : ℝ) / Fintype.card G + ε := by
  let A : G → ℝ := fun g => if P g then 1 else 0
  have h₀ : ∀ g, 0 ≤ A g := by intro g; unfold A; split <;> simp
  have h₁ : ∀ g, A g ≤ 1 := by intro g; unfold A; split <;> simp
  have hsum : (∑ g, A g) = (Nat.card {g // P g} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [A]
  have hle : Fintype.card G ≤ B := by simpa using Fintype.card_le_of_surjective _ hs
  have hB' : (0 : ℝ) < B := by positivity
  have hq : 0 ≤ ((B : ℝ) - Fintype.card G) / B :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)) hB'.le
  have hq' : ((B : ℝ) - Fintype.card G) / B < 1 := by
    rw [div_lt_one hB']
    exact sub_lt_self _ (by positivity)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').eventually
    (gt_mem_nhds hε)] with n hn
  have hcount : (∑ j : Fin (B^n), A (f j.val + 0)) =
      (Nat.count (fun i => P (f i)) (B^n) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => A (f i + 0)), Nat.count_eq_card_filter_range]
    simp [A]
  have h := walk_bound f hs ha A h₀ h₁ n 0
  rw [hcount, hsum] at h
  rw [Nat.cast_pow]
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (B : ℝ)^n)).trans ?_
  rw [add_div, mul_div_cancel_left₀ _ (by positivity : (B : ℝ)^n ≠ 0), ← div_pow]
  exact add_le_add le_rfl (le_of_lt hn)

/-- A finite collection of allowed states of relative size below one tenth
excludes a lower density of one tenth for every predicate it covers. -/
theorem eventual_not_dense (f : ℕ → G) {B : ℕ} (hB : 1 < B)
    (hs : Function.Surjective (fun i : Fin B => f i.val))
    (ha : ∀ i < B, ∀ j : ℕ, f (i + B * j) = f i + f j)
    (P : ℕ → Prop) (Q : G → Prop) (hPQ : ∀ i, P i → Q (f i))
    (hQ : (Nat.card {g // Q g} : ℝ) / Fintype.card G < 1/10) :
    ¬ ∀ᶠ x : ℕ in Filter.atTop, (x : ℝ) / 10 ≤ (Nat.count P x : ℝ) := by
  intro hd
  let μ := (Nat.card {g // Q g} : ℝ) / Fintype.card G
  have hε : 0 < (1/10 - μ) / 2 := half_pos (sub_pos.mpr hQ)
  have hpos : 0 < B := by omega
  have h := digit_mixing f hpos hs ha Q hε
  obtain ⟨n, hn, hn'⟩ := (h.and ((tendsto_pow_atTop_atTop_of_one_lt hB).eventually hd)).exists
  have hc : Nat.count P (B^n) ≤ Nat.count (fun i => Q (f i)) (B^n) :=
    Nat.count_mono_left (fun i _ => hPQ i)
  have h1 : (1 : ℝ) / 10 ≤ μ + (1/10 - μ) / 2 := by
    refine le_trans ?_ hn
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ↑(B^n : ℕ)), div_mul_eq_mul_div, one_mul]
    exact hn'.trans (by exact_mod_cast hc)
  change μ < 1/10 at hQ
  linarith

end DigitSieve

namespace DigitSieve

def hit (L p : ℕ) (u : Fin 9 → ZMod L) : Prop :=
  (∑ j : Fin 9, (10 : ZMod p) ^ (u j).val) = 9

noncomputable def freq {Ω : Type} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  (Nat.card {w : Ω // P w} : ℝ) / Fintype.card Ω

end DigitSieve

namespace DigitSieve

open OMA.S_oeis_a224400
open scoped Classical

/-- The proposed asymptotic gives an eventual density at least 129/1000,
strictly below its predicted limit 4/31. -/
private lemma count_lower_sharp (h : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (7.75 : ℝ) * n)) :
    ∀ᶠ x : ℕ in Filter.atTop, (129 / 1000 : ℝ) * x ≤ (Nat.count P x : ℝ) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (h.isLittleO.bound (show (0 : ℝ) < 1 / 7750 by norm_num))
  filter_upwards [Filter.eventually_ge_atTop (10 * N + 200000)] with x hx
  let n := 129 * x / 1000 + 2
  have hn : N ≤ n := by dsimp [n]; omega
  have hp : 0 < n := by dsimp [n]; omega
  have he := hN n hn
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg
    (show (0 : ℝ) ≤ 7.75 * n by positivity), abs_le] at he
  have hpos : 0 < a n := by
    have : (0 : ℝ) < a n := by linarith [show (0 : ℝ) < n by exact_mod_cast hp]
    exact_mod_cast this
  have hle : 1000 * a n ≤ 7751 * n := by
    have : (1000 : ℝ) * a n ≤ 7751 * n := by linarith
    exact_mod_cast this
  have hax : a n ≤ x := by dsimp [n] at *; omega
  have heq : Nat.count P (a n) = n - 1 :=
    Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero (show Nat.nth P (n - 1) ≠ 0 from hpos.ne'))
  have hc := Nat.count_monotone P hax
  rw [heq] at hc
  have : 129 * x ≤ Nat.count P x * 1000 := by dsimp [n] at hc; omega
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)]
  exact_mod_cast this

/-- Compare an eventual lower bound with the distribution on a finite group. -/
private lemma incompatible_density {G : Type} [Fintype G] [AddCommGroup G]
    (f : ℕ → G) {B : ℕ} (hB : 1 < B)
    (hs : Function.Surjective (fun i : Fin B => f i.val))
    (ha : ∀ i < B, ∀ j : ℕ, f (i + B * j) = f i + f j)
    (Q : G → Prop) (hPQ : ∀ i, P i → Q (f i)) (hQ : freq Q < 129/1000) :
    ¬ ∀ᶠ x : ℕ in Filter.atTop, (129 / 1000 : ℝ) * x ≤ (Nat.count P x : ℝ) := by
  intro hd
  have hε : 0 < (129/1000 - freq Q) / 2 := half_pos (sub_pos.mpr hQ)
  have hpos : 0 < B := by omega
  have h := digit_mixing f hpos hs ha Q hε
  obtain ⟨n, hn, hn'⟩ := (h.and ((tendsto_pow_atTop_atTop_of_one_lt hB).eventually hd)).exists
  have hc : Nat.count P (B^n) ≤ Nat.count (fun i => Q (f i)) (B^n) :=
    Nat.count_mono_left (fun i _ => hPQ i)
  have h1 : (129 : ℝ) / 1000 ≤ freq Q + (129/1000 - freq Q) / 2 := by
    refine le_trans ?_ hn
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ↑(B^n : ℕ))]
    exact hn'.trans (by exact_mod_cast hc)
  linarith

/-- Each digit contributes exactly its value to the total of the nine counts. -/
private lemma sum_of_counts (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    (∑ j : Fin 9, (l.filter fun d => j.val < d).length) = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hstep (j : Fin 9) :
        ((a :: l).filter fun d => j.val < d).length =
          (if j.val < a then 1 else 0) + (l.filter fun d => j.val < d).length := by
      by_cases h : j.val < a <;> simp [h, Nat.add_comm]
    have hvalue : (∑ j : Fin 9, if j.val < a then (1 : ℕ) else 0) = a := by
      interval_cases a <;> decide
    rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_add_distrib, hvalue,
      ih (fun d hd => hl d (by simp [hd])), List.sum_cons]

/-- Since 10 is 1 modulo 3, sorting preserves the digit sum modulo 3.
The same congruence holds for the sum of the count residues. -/
theorem sortDigits_mod_three (k L : ℕ) [NeZero L] (hL : 3 ∣ L) :
    sortDigits k % 3 = (∑ j : Fin 9, (↑((Nat.digits 10 k).filter
        fun d => j.val < d).length : ZMod L).val) % 3 := by
  have hp := List.perm_insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits 10 k)
  unfold sortDigits
  rw [Nat.ofDigits_mod, show 10 % 3 = 1 by decide, Nat.ofDigits_one, hp.sum_eq,
    ← sum_of_counts _ (fun _ hd => Nat.digits_lt_base (by decide) hd)]
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun j : Fin 9 =>
    (↑((Nat.digits 10 k).filter fun d => j.val < d).length : ZMod L).val)]
  simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hL]

private lemma ten_pow_period {p L : ℕ} (hp : p.Prime) (h5 : 5 < p) (hL : p - 1 ∣ L) :
    (10 : ZMod p) ^ L = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : ¬ p ∣ 2 := fun hd => (not_le.mpr (show 2 < p by omega)) (Nat.le_of_dvd (by decide) hd)
  have h5' : ¬ p ∣ 5 := fun hd => (not_le.mpr h5) (Nat.le_of_dvd (by decide) hd)
  have hn : (10 : ZMod p) ≠ 0 := by
    intro hh
    apply hp.not_dvd_mul h2 h5'
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa using hh
  let x := Units.mk0 (10 : ZMod p) hn
  have h : x ^ Fintype.card (ZMod p)ˣ = 1 := pow_card_eq_one
  rw [Fintype.card_units, ZMod.card] at h
  obtain ⟨m, rfl⟩ := hL
  rw [pow_mul, show (10 : ZMod p) ^ (p - 1) = 1 by
        simpa [x] using congrArg Units.val h, one_pow]

/-- Only the residue of the first count matters for this exception.
Encode that residue by an element of Fin (M+1), retaining the other eight. -/
private lemma few_small_counts_sharp (L M D : ℕ) [NeZero D] [NeZero L] (hL : (M+1) * D ≤ L) :
    (Nat.card {u : Fin 9 → ZMod L // (u 0).val ≤ M} : ℝ) /
      Fintype.card (Fin 9 → ZMod L) ≤ 1 / (D : ℝ) := by
  let enc : {u : Fin 9 → ZMod L // (u 0).val ≤ M} → Fin (M+1) × (Fin 8 → ZMod L) :=
    fun u => (⟨(u.val 0).val, Nat.lt_succ_of_le u.property⟩, fun j => u.val j.succ)
  have he : Function.Injective enc := by
    intro u v huv
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero =>
      apply ZMod.val_injective L
      exact congrArg (fun z => z.1.val) huv
    | succ j => exact congrArg (fun z => z.2 j) huv
  have hc := Nat.card_le_card_of_injective enc he
  rw [Nat.card_eq_fintype_card (α := Fin (M+1) × (Fin 8 → ZMod L)),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card] at hc
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]
  norm_cast
  calc
    _ ≤ ((M + 1) * L ^ 8) * D := Nat.mul_le_mul_right _ hc
    _ = L ^ 8 * ((M + 1) * D) := by ring
    _ ≤ L ^ 8 * L := Nat.mul_le_mul_left _ hL
    _ = L ^ 9 := (pow_succ L 8).symm

private lemma small_union_sharp {G : Type} [Fintype G] [Nonempty G] (U V : G → Prop)
    (hu : (Nat.card {u // U u} : ℝ) / Fintype.card G ≤ 12899 / 100000)
    (hv : (Nat.card {u // V u} : ℝ) / Fintype.card G ≤ 1 / 200000) :
    (Nat.card {u // U u ∨ V u} : ℝ) / Fintype.card G < 129 / 1000 := by
  have hc : Nat.card {u // U u ∨ V u} ≤ Nat.card {u // U u} + Nat.card {u // V u} := by
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_or U V
  have hc' : (Nat.card {u // U u ∨ V u} : ℝ) ≤
      (Nat.card {u // U u} : ℝ) + (Nat.card {u // V u} : ℝ) := by exact_mod_cast hc
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hc' (by positivity)) ?_
  rw [add_div]
  linarith

/-- A finite sieve that leaves at most 12.899 percent of the residue classes
suffices to disprove the proposed linear asymptotic. -/
theorem disprove_of_small_avoid (s : Finset ℕ)
    (hs : ∀ p ∈ s, 5 < p ∧ p.Prime)
    (h : ∀ L : ℕ, [NeZero L] → 6 ∣ L → (∀ p ∈ s, p - 1 ∣ L) →
      freq (fun u : Fin 9 → ZMod L => (∑ j : Fin 9, (u j).val) % 3 ≠ 0 ∧
        ∀ p ∈ s, ¬ hit L p u) ≤ 12899 / 100000) :
    ¬ Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (7.75 : ℝ) * n) := by
  let M := s.sup id + 3
  let L := ((M + 1) * 200000) * (6 * M.factorial)
  have hfac := Nat.factorial_pos M
  have hL : (M + 1) * 200000 ≤ L := Nat.le_mul_of_pos_right _ (by positivity)
  have hL0 : 0 < L := by omega
  let : NeZero L := ⟨hL0.ne'⟩
  have h6 : 6 ∣ L := dvd_mul_of_dvd_right (dvd_mul_right 6 M.factorial) _
  have h3 : 3 ∣ L := dvd_trans (by decide : 3 ∣ 6) h6
  have hM : ∀ p ∈ s, p ≤ M := fun p hp =>
    (show p ≤ s.sup id from Finset.le_sup (f := id) hp).trans (Nat.le_add_right _ 3)
  have hdiv : ∀ p ∈ s, p - 1 ∣ L := by
    intro p hp
    have hd := Nat.dvd_factorial (Nat.sub_pos_of_lt (hs p hp).2.one_lt)
      ((Nat.sub_le p 1).trans (hM p hp))
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd 6) _
  let f := fun n : ℕ => fun j : Fin 9 =>
    (↑((Nat.digits 10 n).filter fun d => j.val < d).length : ZMod L)
  let U := fun u : Fin 9 → ZMod L =>
    (∑ j : Fin 9, (u j).val) % 3 ≠ 0 ∧ ∀ p ∈ s, ¬ hit L p u
  let V := fun u : Fin 9 → ZMod L => (u 0).val ≤ M
  have hPQ : ∀ n, P n → (U (f n) ∨ V (f n)) := by
    intro n hn
    by_cases hb : ((Nat.digits 10 n).filter fun d => 0 < d).length ≤ M
    · right
      dsimp [V, f]
      rw [ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans hb
    left
    constructor
    · intro hz
      have hd : 3 ∣ sortDigits n :=
        Nat.dvd_iff_mod_eq_zero.mpr ((sortDigits_mod_three n L h3).trans hz)
      have h3n : 3 < sortDigits n :=
        ((show 3 ≤ M by dsimp [M]; omega).trans_lt (lt_of_not_ge hb)).trans_le
          (nonzero_le_sortDigits n)
      exact Nat.not_prime_of_dvd_of_lt hd (by decide) h3n hn.2.2
    · intro p hp hh
      obtain ⟨hp5, hpr⟩ := hs p hp
      have he := ten_pow_period hpr hp5 (hdiv p hp)
      exact residue_hit_not_P hpr (by omega) ((hM p hp).trans_lt (lt_of_not_ge hb))
        he (f n) (fun _ => rfl) hh hn
  have hB : (1 : ℕ) < 10 ^ (9 * L) := one_lt_pow₀ (by decide) (by omega)
  exact incompatible_density f hB (digit_surjective L) (digit_add L)
    (fun u => U u ∨ V u) hPQ
    (small_union_sharp U V (h L h6 hdiv) (by simpa using few_small_counts_sharp L M 200000 hL)) ∘
    count_lower_sharp

end DigitSieve

namespace DigitSieve

noncomputable def av {Ω : Type} [Fintype Ω] (f : Ω → ℝ) :=
  (∑ w, f w) / Fintype.card Ω

lemma av_const {Ω : Type} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    av (fun _ : Ω => c) = c := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  rw [av, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ h]

lemma av_comm {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (f : Ω → Γ → ℝ) :
    av (fun x => av (fun y => f x y)) = av (fun y => av (fun x => f x y)) := by
  unfold av
  simp only [← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

lemma av_mul_right {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    av (fun x => f x * c) = av f * c := by
  rw [av, av, ← Finset.sum_mul, div_mul_eq_mul_div]

lemma av_mul_left {Ω : Type} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    av (fun x => c * f x) = c * av f := by
  rw [av, av, ← Finset.mul_sum, mul_div_assoc]

lemma av_sub {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :
    av (fun x => f x - g x) = av f - av g := by
  rw [av, av, av, Finset.sum_sub_distrib, sub_div]

lemma av_right {Ω : Type} [AddCommGroup Ω] [Fintype Ω] (f : Ω → ℝ) (a : Ω) :
    av (fun x => f (x + a)) = av f := by
  exact congrArg (fun t : ℝ => t / Fintype.card Ω) (Equiv.sum_comp (Equiv.addRight a) f)

/-- A surjective homomorphism sends the uniform distribution on the source
to the uniform distribution on the target. -/
lemma av_surj {Ω Γ : Type} [AddCommGroup Ω] [Fintype Ω] [Nonempty Ω]
    [CommGroup Γ] [Fintype Γ] [Nonempty Γ] (φ : Ω → Γ) (surj : Function.Surjective φ)
    (mul : ∀ u v, φ (u + v) = φ u * φ v) (f : Γ → ℝ) :
    av (fun x => f (φ x)) = av f := by
  have h (g : Γ) : av (fun x => f (φ x * g)) = av (fun x => f (φ x)) := by
    obtain ⟨a, rfl⟩ := surj g
    simp_rw [← mul]
    exact av_right (fun x => f (φ x)) a
  have k (x : Ω) : av (fun g => f (φ x * g)) = av f :=
    congrArg (fun t : ℝ => t / Fintype.card Γ) (Equiv.sum_comp (Equiv.mulLeft (φ x)) f)
  calc
    _ = av (fun g => av (fun x => f (φ x * g))) := by simp_rw [h, av_const]
    _ = av (fun x => av (fun g => f (φ x * g))) := av_comm _
    _ = _ := by simp_rw [k, av_const]

variable {Ω : Type} [AddCommGroup Ω] [Fintype Ω]

noncomputable def shiftAvg (m : ℕ) (f : Ω → ℝ) (u : Ω) :=
  av (fun v => f (u + m • v))

lemma av_shift (m : ℕ) (f : Ω → ℝ) : av (shiftAvg m f) = av f := by
  unfold shiftAvg
  rw [av_comm]
  simp_rw [av_right, av_const]

lemma shift_period (m : ℕ) (f : Ω → ℝ) (u v : Ω) :
    shiftAvg m f (u + m • v) = shiftAvg m f u := by
  unfold shiftAvg
  simp_rw [add_assoc, ← nsmul_add, add_comm v]
  exact av_right (fun w => f (u + m • w)) v

/-- Shifting one factor preserves the average of a product if the other
factor is invariant under these shifts. -/
private lemma shift_mul (m : ℕ) (f g : Ω → ℝ) (hg : ∀ u v, g (u + m • v) = g u) :
    av (fun u => shiftAvg m f u * g u) = av (fun u => f u * g u) := by
  have h (v : Ω) : av (fun u => f (u + m • v) * g u) = av (fun u => f u * g u) := by
    simpa only [hg] using av_right (fun u => f u * g u) (m • v)
  unfold shiftAvg
  simp_rw [← av_mul_right]
  rw [av_comm]
  simp_rw [h, av_const]

private lemma av_center (f g : Ω → ℝ) :
    av (fun u => (f u - av f) * (g u - av g)) =
      av (fun u => f u * g u) - av f * av g := by
  simp_rw [mul_sub, sub_mul, av_sub, av_mul_left, av_mul_right, av_const]
  ring

lemma shift_cov (n m : ℕ) (f g : Ω → ℝ)
    (hf : ∀ u v, f (u + n • v) = f u) (hg : ∀ u v, g (u + m • v) = g u) :
    av (fun u => f u * g u) - av f * av g =
      av (fun u => (shiftAvg m f u - av f) * (shiftAvg n g u - av g)) := by
  have h' (u v : Ω) : shiftAvg m f (u + n • v) = shiftAvg m f u := by
    unfold shiftAvg
    simp_rw [add_right_comm u (n • v), hf]
  have k := av_center (shiftAvg m f) (shiftAvg n g)
  rw [av_shift, av_shift] at k
  rw [k]
  congr 1
  calc
    _ = av (fun u => shiftAvg m f u * g u) := (shift_mul m f g hg).symm
    _ = av (fun u => g u * shiftAvg m f u) := by simp_rw [mul_comm (g _)]
    _ = av (fun u => shiftAvg n g u * shiftAvg m f u) := (shift_mul n g _ h').symm
    _ = _ := by simp_rw [mul_comm (shiftAvg n g _)]

lemma shift_var (m : ℕ) (f : Ω → ℝ) :
    av (fun u => (shiftAvg m f u - av f) ^ 2) =
      av (fun v => av (fun u => f u * f (u + m • v))) - (av f) ^ 2 := by
  have k := av_center (shiftAvg m f) (shiftAvg m f)
  rw [av_shift, shift_mul m f _ (shift_period m f)] at k
  simp only [sq]
  rw [k]
  unfold shiftAvg
  rw [av_comm (fun v u => f u * f (u + m • v))]
  simp_rw [av_mul_left]

end DigitSieve

namespace DigitSieve

/-- Over the whole field the first coordinate is determined by the other eight. -/
theorem field_single (F : Type) [Field F] [Fintype F] [DecidableEq F] (b : F) :
    Nat.card {x : Fin 9 → F // (∑ r, x r) = b} = (Fintype.card F)^8 := by
  let e : {x : Fin 9 → F // (∑ r, x r) = b} ≃ (Fin 8 → F) := {
    toFun := fun x i => x.val i.succ
    invFun := fun y => ⟨Fin.cons (b - ∑ i, y i) y, by simp [Fin.sum_univ_succ]⟩
    left_inv := by
      intro x
      apply Subtype.ext
      funext i
      cases i using Fin.cases with
      | zero =>
        have hx := x.property
        rw [Fin.sum_univ_succ] at hx
        simpa using (sub_eq_iff_eq_add.mpr hx.symm :
          b - ∑ i : Fin 8, x.val i.succ = x.val 0)
      | succ i => simp
    right_inv := by
      intro y
      funext i
      simp
  }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Distinct coefficients permit recovery of the two omitted coordinates
from the two sums. -/
private theorem field_two (F : Type) [Field F] [Fintype F] (z : Fin 9 → F) (b : F) (a c : Fin 9) (h : z a ≠ z c) :
    Nat.card {x : Fin 9 → F // (∑ i, (x i : F)) = b ∧ (∑ i, z i * (x i : F)) = b} ≤
      (Fintype.card F) ^ 7 := by
  classical
  have hca : c ≠ a := by
    intro e
    exact h (congrArg z e.symm)
  let s := (Finset.univ.erase a).erase c
  have hc : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hca, Finset.mem_univ _⟩
  have hs : s.card = 7 := by
    unfold s
    rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  have hsum (v : Fin 9 → F) :
      (∑ i, v i) = v a + (v c + ∑ i ∈ s, v i) := by
    unfold s
    rw [Finset.add_sum_erase _ _ hc, Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hcard : Nat.card (s → F) = (Fintype.card F) ^ 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, hs]
  rw [← hcard]
  apply Nat.card_le_card_of_injective (fun x i => x.val i.val)
  intro x y e
  have he (i : Fin 9) (hi : i ∈ s) : x.val i = y.val i := congrFun e ⟨i, hi⟩
  have h₁ := x.property.1.trans y.property.1.symm
  have h₂ := x.property.2.trans y.property.2.symm
  rw [hsum, hsum (fun i => (y.val i : F)), Finset.sum_congr rfl
    (fun i hi => he i hi), ← add_assoc, ← add_assoc,
    add_right_cancel_iff] at h₁
  rw [hsum, hsum (fun i => z i * (y.val i : F)), Finset.sum_congr rfl
    (fun i hi => congrArg (fun u : F => z i * (u : F)) (he i hi)), ← add_assoc,
    ← add_assoc, add_right_cancel_iff] at h₂
  have ha : (x.val a : F) = (y.val a : F) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination h₂ - z c * h₁
  rw [ha, add_left_cancel_iff] at h₁
  apply Subtype.ext
  funext i
  by_cases hia : i = a
  · subst i
    exact ha
  by_cases hic : i = c
  · subst i
    exact h₁
  exact he i (by simp [s, hia, hic])

/-- Count ordered pairs of hits whose coordinates differ by factors in K.
Each multiplier z is sampled independently. A constant nonidentity vector
cannot preserve a nonzero target. -/
theorem field_collision (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (K : Subgroup Fˣ) [Fintype K] (b : F) (hb : b ≠ 0) :
    (∑ z : Fin 9 → K, Nat.card {x : Fin 9 → F //
        (∑ t, x t) = b ∧ (∑ t, ((z t : Fˣ) : F) * x t) = b}) ≤
      (Fintype.card F)^8 + (Fintype.card K)^9 * (Fintype.card F)^7 := by
  classical
  let c := fun z : Fin 9 → K => Nat.card {x : Fin 9 → F //
        (∑ t, x t) = b ∧ (∑ t, ((z t : Fˣ) : F) * x t) = b}
  let n := Fintype.card F
  have h : ∀ z : Fin 9 → K, c z ≤ (if z = 1 then n^8 else 0) + n^7 := by
    intro z
    by_cases hz : z = 1
    · rw [if_pos hz]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans ?_ ((field_single F b).le)
      exact Nat.card_le_card_of_injective
        (fun x => ⟨x.val, x.property.left⟩)
        (fun x y hxy => by have hval := congrArg Subtype.val hxy; exact Subtype.ext hval)
    rw [if_neg hz, zero_add]
    by_cases hdiff : ∃ a c : Fin 9, z a ≠ z c
    · obtain ⟨a, u, hu⟩ := hdiff
      exact field_two F (fun i => ((z i : Fˣ) : F)) b a u
        (fun h => hu (Subtype.ext (Units.ext h)))
    push Not at hdiff
    have hn : IsEmpty {x : Fin 9 → F //
        (∑ t, x t) = b ∧ (∑ t, ((z t : Fˣ) : F) * x t) = b} := by
      refine ⟨fun x => hz ?_⟩
      funext i
      apply Subtype.ext
      apply Units.ext
      change ((z i : Fˣ) : F) = 1
      apply mul_right_cancel₀ hb
      rw [one_mul]
      calc
        _ = ∑ t, ((z i : Fˣ) : F) * x.val t := by
          rw [← Finset.mul_sum, x.property.left]
        _ = b := by
          convert x.property.right using 1
          exact Finset.sum_congr rfl (fun t _ => by rw [hdiff i t])
    simp [c, Nat.card_eq_fintype_card]
  change (∑ z, c z) ≤ _
  refine (Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)).trans ?_
  simp [Finset.sum_add_distrib, n]

end DigitSieve

namespace DigitSieve

private lemma orbit_av_sq {G X : Type} [Group G] [Fintype G] [Fintype X] [Nonempty X]
    (e : G → X ≃ X) (he : ∀ a b x, e a (e b x) = e (a * b) x) (f : X → ℝ) :
    av (fun x => (av (fun g => f (e g x)) - av f) ^ 2) =
      av (fun g => av (fun x => f x * f (e g x))) - (av f) ^ 2 := by
  let P : X → ℝ := fun x => av (fun g => f (e g x))
  have inv (g : G) (x : X) : P (e g x) = P x := by
    unfold P
    simp_rw [he]
    exact congrArg (fun a : ℝ => a / Fintype.card G)
      (Equiv.sum_comp (Equiv.mulRight g) (fun h => f (e h x)))
  have avg (u : X → ℝ) (g : G) : av (fun x => u (e g x)) = av u :=
    congrArg (fun a : ℝ => a / Fintype.card X) (Equiv.sum_comp (e g) u)
  have hP : av P = av f := by
    unfold P
    rw [av_comm]
    simp_rw [avg f, av_const]
  have h2 : av (fun x => P x * P x) = av (fun x => f x * P x) := by
    have h (g : G) : av (fun x => f (e g x) * P x) = av (fun x => f x * P x) := by
      simpa only [inv] using avg (fun x => f x * P x) g
    change av (fun x => av (fun g => f (e g x)) * P x) = _
    simp_rw [← av_mul_right]
    rw [av_comm]
    simp_rw [h, av_const]
  change av (fun x => (P x - av f) ^ 2) = _
  rw [av_comm (fun g x => f x * f (e g x))]
  simp_rw [av_mul_left]
  change _ = av (fun x => f x * P x) - _
  simp_rw [sq, mul_sub, sub_mul, av_sub, av_mul_left, av_mul_right, av_const]
  rw [h2, hP]
  ring

noncomputable def linavg {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (K : Subgroup Fˣ) [Fintype K] (b : F) (x : Fin 9 → F) : ℝ :=
  av (fun z : Fin 9 → K => if (∑ r, ((z r : Fˣ) : F) * x r) = b then (1 : ℝ) else 0)

private def linperm {F : Type} [Field F] {K : Subgroup Fˣ}
    (z : Fin 9 → K) : (Fin 9 → F) ≃ (Fin 9 → F) where
  toFun x i := ((z i : Fˣ) : F) * x i
  invFun x i := (((z i : Fˣ)⁻¹ : Fˣ) : F) * x i
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

private lemma linperm_mul {F : Type} [Field F] (K : Subgroup Fˣ) (a b : Fin 9 → K) (x : Fin 9 → F) :
    linperm a (linperm b x) = linperm (a * b) x := by
  funext i
  change ((a i : Fˣ) : F) * (((b i : Fˣ) : F) * x i) =
    (((a i : Fˣ) * (b i : Fˣ) : Fˣ) : F) * x i
  simp [mul_assoc]

private lemma av_if {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] :
    av (fun x => if P x then (1 : ℝ) else 0) =
      (Nat.card {x : X // P x} : ℝ) / Fintype.card X := by
  simp [av, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Average over all field vectors. Only the identity multiplier can
produce coincident nonzero level sets. -/
lemma full_var (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (K : Subgroup Fˣ) [Fintype K] (b : F) (hb : b ≠ 0) :
    av (fun x => (linavg K b x - 1 / (Fintype.card F : ℝ)) ^ 2) ≤
      1 / ((Fintype.card F : ℝ) * (Fintype.card K : ℝ) ^ 9) := by
  let f : (Fin 9 → F) → ℝ := fun x => if (∑ i, x i) = b then 1 else 0
  let Q : (Fin 9 → K) → (Fin 9 → F) → Prop := fun z x =>
    (∑ i, x i) = b ∧ (∑ i, ((z i : Fˣ) : F) * x i) = b
  have hF : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have hK : (Fintype.card K : ℝ) ≠ 0 := by positivity
  have hm : av f = 1 / (Fintype.card F : ℝ) := by
    unfold f
    rw [av_if, field_single F b, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
    field_simp
  have step := orbit_av_sq (linperm (K := K)) (linperm_mul K) f
  rw [hm] at step
  change av (fun x => (av (fun z : Fin 9 → K => f (linperm z x)) -
      1 / (Fintype.card F : ℝ)) ^ 2) ≤ _
  rw [step]
  have h (z : Fin 9 → K) : av (fun x => f x * f (linperm z x)) =
      (Nat.card {x : Fin 9 → F // Q z x} : ℝ) / (Fintype.card F : ℝ)^9 := by
    let : DecidablePred (Q z) := fun x => by unfold Q; infer_instance
    have hi := av_if (Q z)
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hi
    rw [← hi]
    apply congrArg av
    funext x
    change (if (∑ i, x i) = b then (1 : ℝ) else 0) *
      (if (∑ i, ((z i : Fˣ) : F) * x i) = b then (1 : ℝ) else 0) = _
    by_cases hx : (∑ i, x i) = b <;> simp [Q, hx]
  simp_rw [h]
  rw [av, ← Finset.sum_div, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hc :
      (∑ z : Fin 9 → K, (Nat.card {x : Fin 9 → F // Q z x} : ℝ)) ≤
      (Fintype.card F : ℝ)^8 + (Fintype.card K : ℝ)^9 * (Fintype.card F : ℝ)^7 := by
    exact_mod_cast field_collision F K b hb
  refine (sub_le_sub (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc (by positivity)) (by positivity)) le_rfl).trans ?_
  · field_simp
    ring_nf
    exact le_rfl

end DigitSieve

namespace DigitSieve

/-- Restricting nine coordinates to a multiplicative subgroup loses at
most the reciprocal of the fraction of vectors retained. -/
theorem av_restrict (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (H : Subgroup Fˣ) [Fintype H] (f : (Fin 9 → F) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    av (fun x : Fin 9 → H => f (fun r => ((x r : Fˣ) : F))) ≤
      ((Fintype.card F : ℝ) / Fintype.card H)^9 * av f := by
  classical
  let e (x : Fin 9 → H) (r : Fin 9) : F := ((x r : Fˣ) : F)
  have he : Function.Injective e := by
    intro x y h
    exact funext fun r => Subtype.ext (Units.ext (congrFun h r))
  have hs : (∑ x : Fin 9 → H, f (e x)) ≤ ∑ y : Fin 9 → F, f y := by
    rw [← Finset.sum_image he.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hf y)
  have hF : (Fintype.card F : ℝ)^9 ≠ 0 := by positivity
  simp only [av, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [div_pow, div_mul_div_comm, mul_comm ((Fintype.card F : ℝ)^9),
    mul_div_mul_right _ _ hF]
  exact div_le_div_of_nonneg_right hs (by positivity)

end DigitSieve

namespace DigitSieve

/-- One uniform period gives both uniform powers and uniform multiples of a
fixed step in the exponent. Surjectivity and the addition laws are retained
on vectors of nine coordinates. -/
theorem subgroup_maps (L p m h : ℕ) [NeZero L] [Fact p.Prime]
    (hp : (10 : ZMod p) ≠ 0) (ho : orderOf (10 : ZMod p) = h)
    (hL : h ∣ L) (hm : 0 < m) :
    ∃ (H K : Subgroup (ZMod p)ˣ) (x : (Fin 9 → ZMod L) → (Fin 9 → H))
      (z : (Fin 9 → ZMod L) → (Fin 9 → K)),
    K ≤ H ∧ Nat.card H = h ∧ Nat.card K = h / Nat.gcd h m ∧
    Function.Surjective x ∧ Function.Surjective z ∧
    (∀ u v, x (u + v) = x u * x v) ∧ (∀ u v, z (u + v) = z u * z v) ∧
    (∀ u r, ((x u r : (ZMod p)ˣ) : ZMod p) = 10 ^ (u r).val) ∧
    (∀ u r, ((z u r : (ZMod p)ˣ) : ZMod p) = 10 ^ (m * (u r).val)) := by
  classical
  let g := Units.mk0 (10 : ZMod p) hp
  have hg : orderOf g = h := by
    rw [← orderOf_units]
    exact ho
  have hgL : orderOf g ∣ L := by rwa [hg]
  have hgmL : orderOf (g ^ m) ∣ L := (orderOf_pow_dvd m).trans hgL
  have hreduce (a : (ZMod p)ˣ) (ha : orderOf a ∣ L) (n : ℕ) : a ^ (n % L) = a ^ n := by
    rw [← pow_mod_orderOf a (n % L), Nat.mod_mod_of_dvd n ha, pow_mod_orderOf]
  have hadd (a : (ZMod p)ˣ) (ha : orderOf a ∣ L) (s t : ZMod L) :
      a ^ (s + t).val = a ^ s.val * a ^ t.val := by
    rw [ZMod.val_add, hreduce a ha, pow_add]
  have hlift (a : (ZMod p)ˣ) (ha : orderOf a ∣ L) (y : (ZMod p)ˣ)
      (hy : y ∈ Subgroup.zpowers a) : ∃ t : ZMod L, a ^ t.val = y := by
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff y a).mp (mem_powers_iff_mem_zpowers.mpr hy)
    exact ⟨n, by rw [ZMod.val_natCast, hreduce a ha]⟩
  let H := Subgroup.zpowers g
  let K := Subgroup.zpowers (g ^ m)
  let x (u : Fin 9 → ZMod L) (r : Fin 9) : H :=
    ⟨g ^ (u r).val, Subgroup.npow_mem_zpowers _ _⟩
  let z (u : Fin 9 → ZMod L) (r : Fin 9) : K :=
    ⟨(g ^ m) ^ (u r).val, Subgroup.npow_mem_zpowers _ _⟩
  refine ⟨H, K, x, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers _ _)
  · unfold H
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hg]
  · unfold K
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, orderOf_pow' _ hm.ne', hg]
  · intro y
    choose t ht using (fun i => hlift g hgL (y i).val (y i).property)
    exact ⟨t, funext (fun i => Subtype.ext (ht i))⟩
  · intro y
    choose t ht using (fun i => hlift (g ^ m) hgmL (y i).val (y i).property)
    exact ⟨t, funext (fun i => Subtype.ext (ht i))⟩
  · exact fun u v => funext (fun r => Subtype.ext (hadd g hgL (u r) (v r)))
  · exact fun u v => funext (fun r => Subtype.ext (hadd (g ^ m) hgmL (u r) (v r)))
  · exact fun _ _ => rfl
  · intro u r
    rw [pow_mul]
    rfl

end DigitSieve

namespace DigitSieve.Sharp
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def point (y : F) : ℝ := if y = 0 then 1 else 0

def energy (f : F → ℝ) := ∑ y, (f y)^2

def centered (f : F → ℝ) (y : F) := f y - 1 / (Fintype.card F : ℝ)

def g (H : Subgroup Fˣ) := Real.sqrt ((Fintype.card F : ℝ) - Fintype.card H) / Fintype.card H

def shake (H K : Subgroup Fˣ) (t : F) (f : F → ℝ) (y : F) :=
  av fun z : K => av fun x : H => f (y - ((z.val : F) - t) * (x.val : F))

def law (H K : Subgroup Fˣ) (t : F) := shake H K t point

def run (H K : Subgroup Fˣ) (t : F) (n : ℕ) := (shake H K t)^[n] point

def a (H K : Subgroup Fˣ) := 1 / (Fintype.card K : ℝ) +
  (1 - 1 / (Fintype.card K : ℝ)) * g H

end
end DigitSieve.Sharp

namespace DigitSieve.Sharp
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma blend_sum_av {U V : Type} [Fintype U] [Fintype V] (f : U → V → ℝ) :
    ∑ u, av (fun v => f u v) = av (fun v => ∑ u, f u v) := by
  unfold av
  rw [← Finset.sum_div, Finset.sum_comm]

private lemma blend_av_mono {U : Type} [Fintype U] {f g : U → ℝ} (h : ∀ x, f x ≤ g x) :
    av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

omit [Field F] [DecidableEq F] in
private lemma blend_nonneg (f : F → ℝ) : 0 ≤ energy f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Field F] [DecidableEq F] in
/-- Minkowski's inequality for an average of real functions. -/
private lemma blend_norm {U : Type} [Fintype U] (w : U → F → ℝ)
    (r : U → ℝ) (hr : ∀ u, 0 ≤ r u) (E : ℝ) (hE : 0 ≤ E)
    (hw : ∀ u, energy (w u) ≤ r u ^ 2 * E) :
    energy (fun y => av fun u => w u y) ≤ (av r)^2 * E := by
  have hdot (u v : U) : ∑ y, w u y * w v y ≤ r u * r v * E := by
    have hu := hr u
    have hv := hr v
    apply le_trans (le_abs_self _)
    apply abs_le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ energy (w u) * energy (w v) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (r u ^ 2 * E) * (r v ^ 2 * E) :=
        mul_le_mul (hw u) (hw v) (blend_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ = av (fun u => av fun v => ∑ y, w u y * w v y) := by
      unfold energy
      simp_rw [← blend_sum_av, av_mul_left, av_mul_right, sq]
    _ ≤ av (fun u => av fun v => r u * r v * E) :=
      blend_av_mono fun u => blend_av_mono (hdot u)
    _ = _ := by simp_rw [av_mul_right, av_mul_left, av_mul_right, sq]

def slopes (K : Subgroup Fˣ) : Finset F :=
  Finset.univ.image fun z : K => (z.val : F)

omit [Fintype F] [DecidableEq F] in
lemma slope_inj (K : Subgroup Fˣ) : Function.Injective (fun z : K => (z.val : F)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

lemma one_in_slopes (K : Subgroup Fˣ) : (1 : F) ∈ slopes K :=
  Finset.mem_image.mpr ⟨(1 : K), Finset.mem_univ _, rfl⟩

lemma slopes_card (K : Subgroup Fˣ) : (slopes K).card = Fintype.card K := by
  rw [slopes, Finset.card_image_of_injective _ (slope_inj K), Finset.card_univ]

lemma g_nonneg (H : Subgroup Fˣ) : 0 ≤ g H := by
  unfold g
  positivity

lemma a_nonneg (H K : Subgroup Fˣ) : 0 ≤ a H K := by
  have h : 1 ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hi : (1 : ℝ) / Fintype.card K ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact h)
  exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hi) (g_nonneg _))

private lemma blend_rate (H K : Subgroup Fˣ) (t : F) :
    av (fun z : K => if (z.val : F) = t then (1 : ℝ) else g H) =
    if t ∈ slopes K then a H K else g H := by
  by_cases ht : t ∈ slopes K
  · rw [if_pos ht]
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
    have h (z : K) :
        (if (z.val : F) = (v.val : F) then (1 : ℝ) else g H) =
        (if z = v then (1 : ℝ) - g H else 0) + g H := by
      simp only [(slope_inj K).eq_iff]
      split <;> ring
    have hk : (Fintype.card K : ℝ) ≠ 0 := by positivity
    simp_rw [h, av, Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, a]
    field_simp
    ring
  · have h (z : K) : (z.val : F) ≠ t := fun e => ht (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, e⟩)
    simp_rw [if_neg ht, if_neg (h _), av_const]

lemma blend_bound (H K : Subgroup Fˣ) (t : F)
    (hpure : ∀ (u : F), u ≠ 0 → ∀ f : F → ℝ, ∑ x, f x = 0 →
      energy (fun y => av fun v : H => f (y - u * (v.val : F))) ≤ g H ^ 2 * energy f)
    (f : F → ℝ) (hf : ∑ y, f y = 0) :
    energy (shake H K t f) ≤ (if t ∈ slopes K then a H K else g H)^2 * energy f := by
  rw [← blend_rate]
  apply blend_norm (fun z : K => fun y => av fun x : H =>
    f (y - ((z.val : F) - t) * (x.val : F))) _ _ _ (blend_nonneg _)
  · intro z
    by_cases hz : (z.val : F) = t
    · simp [hz, av_const]
    · rw [if_neg hz]
      exact hpure _ (sub_ne_zero.mpr hz) _ hf
  · intro z
    split
    · exact zero_le_one
    · exact g_nonneg _

end
end DigitSieve.Sharp

namespace DigitSieve.Sharp
open scoped Classical

private lemma av_equiv_slope {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    av (fun x => f (e x)) = av f := by
  rw [av, av, Equiv.sum_comp e f, Fintype.card_congr e]

private lemma av_cons_slope {X : Type} [Fintype X] {n : ℕ} (f : (Fin (n+1) → X) → ℝ) :
    av f = av fun x : X => av fun y : Fin n → X => f (Fin.cons x y) := by
  rw [← av_equiv_slope (Fin.consEquiv (fun _ : Fin (n+1) => X)) f]
  simp only [av, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div, div_div]
  rw [mul_comm (Fintype.card X : ℝ)]
  rfl

private lemma av_sum_slope {X I : Type} [Fintype X]
    (s : Finset I) (f : X → I → ℝ) :
    av (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, av (fun x => f x i) := by
  simp only [av, ← Finset.sum_div]
  rw [Finset.sum_comm]

private lemma av_orbit_slope {X Z : Type} [CommGroup X] [Fintype X] [CommGroup Z] [Fintype Z]
    (i : Z → X) (hi : ∀ z w, i (z*w) = i z * i w) (f : X → ℝ) :
    av (fun x => (av fun z => f (i z * x))^2) =
      av (fun x => av fun z => f x * f (i z * x)) := by
  let A := fun x => av fun z => f (i z * x)
  have inv (z : Z) (x : X) : A (i z * x) = A x := by
    unfold A
    simp_rw [← mul_assoc, ← hi]
    exact av_equiv_slope (Equiv.mulRight z) (fun w => f (i w * x))
  have trans (z : Z) : av (fun x => f (i z * x) * A x) = av (fun x => f x * A x) := by
    simpa only [Equiv.coe_mulLeft, inv] using
      av_equiv_slope (Equiv.mulLeft (i z)) (fun x => f x * A x)
  simp_rw [sq, av_mul_left]
  change av (fun x => (av fun z => f (i z * x)) * A x) = _
  simp_rw [← av_mul_right]
  rw [av_comm]
  simp_rw [trans, av_const]
  rfl

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma run_eq_av (H K : Subgroup Fˣ) (t : F) (n : ℕ) (y : F) :
    run H K t n y = av fun x : Fin n → H => av fun z : Fin n → K =>
      point (y - ∑ j, (((z j).val : F) - t) * ((x j).val : F)) := by
  induction n generalizing y with
  | zero => simp [run, av_const]
  | succ n ih =>
    rw [run, Function.iterate_succ_apply']
    change shake H K t (run H K t n) y = _
    rw [shake, av_comm, av_cons_slope]
    simp_rw [ih, av_cons_slope (X := K), Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ← sub_sub]
    apply congrArg av
    funext x
    rw [av_comm]

private lemma point_slope (x y : F) :
    (Fintype.card F : ℝ) * (centered point x * centered point y) =
    ∑ t ∈ Finset.univ.erase (0 : F), centered point (y - t*x) := by
  have hF : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have hall : (∑ t : F, point (y-t*x)) =
      (Fintype.card F : ℝ) * point x * point y + (1 - point x) := by
    by_cases hx : x = 0
    · simp [hx, point, nsmul_eq_mul]
    · simp_rw [point, sub_eq_zero, ← div_eq_iff hx]
      simp [hx]
  have hz := Finset.add_sum_erase Finset.univ
    (fun t : F => centered point (y-t*x)) (Finset.mem_univ 0)
  simp only [centered, zero_mul, sub_zero] at hz ⊢
  rw [Finset.sum_sub_distrib (s := Finset.univ), hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one_div_cancel hF] at hz
  rw [eq_sub_iff_add_eq'.mpr hz]
  field_simp
  ring

/-- Each nonzero slope accounts for a one-dimensional linear equation.
Centering removes both coordinate axes from the resulting count. -/
lemma slope_variance (H K : Subgroup Fˣ) (h : K ≤ H) (b : F) :
    (Fintype.card F : ℝ) * av (fun x : Fin 9 → H =>
      ((av fun z : Fin 9 → K =>
        point (b - ∑ j, ((z j).val : F) * ((x j).val : F))) - 1 / Fintype.card F)^2) =
    ∑ t ∈ Finset.univ.erase (0 : F), centered (run H K t 9) ((1-t)*b) := by
  let i (z : Fin 9 → K) (j : Fin 9) : H := Subgroup.inclusion h (z j)
  have hi (z w : Fin 9 → K) : i (z*w) = i z * i w := by
    funext j
    exact map_mul (Subgroup.inclusion h) _ _
  let Y (x : Fin 9 → H) := b - ∑ j, ((x j).val : F)
  let f (x : Fin 9 → H) := centered point (Y x)
  have hA (x : Fin 9 → H) :
      (av fun z : Fin 9 → K => point (b - ∑ j, ((z j).val : F) * ((x j).val : F))) -
        1 / Fintype.card F = av (fun z => f (i z * x)) := by
    unfold f centered
    rw [av_sub, av_const]
    rfl
  have hY (x : Fin 9 → H) (z : Fin 9 → K) (t : F) :
      Y (i z * x) - t*Y x = (1-t)*b - ∑ j, (((z j).val : F) - t) * ((x j).val : F) := by
    change (b - ∑ j, ((z j).val : F) * ((x j).val : F)) - t * (b - ∑ j, ((x j).val : F)) = _
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  simp_rw [hA]
  rw [av_orbit_slope i hi f]
  unfold f
  simp_rw [← av_mul_left, point_slope, av_sum_slope, hY]
  simp_rw [centered, av_sub, av_const, run_eq_av]

end DigitSieve.Sharp

namespace DigitSieve.Sharp
open scoped Classical

variable {F : Type} [Field F] [Fintype F]

lemma total_center (f : F → ℝ) (hf : ∑ y, f y = 1) :
    energy (centered f) = energy f - 1 / (Fintype.card F : ℝ) := by
  have hp : (Fintype.card F : ℝ) ≠ 0 := by positivity
  unfold energy centered
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

variable [DecidableEq F]

private lemma point_pair (a b : F) :
    ∑ y, point (y - a) * point (y - b) = if a = b then 1 else 0 := by
  simp [point, sub_eq_zero, eq_comm]

/-- Distinct lines intersect at most once. The diagonal contributes
one whole copy of the field for each line. -/
private lemma total_lines {Ω : Type} [Fintype Ω] (f : F → Ω → F)
    (hu : ∀ u v, u ≠ v → ∃ c, ∀ t, f t u = f t v → t = c) :
    (∑ t : F, ∑ y, (∑ u, point (y - f t u))^2) ≤
      (Fintype.card Ω : ℝ) * ((Fintype.card Ω : ℝ) + (Fintype.card F : ℝ)) := by
  let T := fun w : F × F => fun s : Ω × Ω =>
    point (w.2 - f w.1 s.1) * point (w.2 - f w.1 s.2)
  have he : (∑ t : F, ∑ y, (∑ u, point (y - f t u))^2) =
      ∑ w, ∑ s, T w s := by
    simp only [T, Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  rw [he, Finset.sum_comm, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ u : Ω, ∑ v : Ω, ((1 : ℝ) + if u = v then (Fintype.card F : ℝ) else 0) := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [T, point_pair]
      by_cases huv : u = v
      · subst v
        simp
      rw [if_neg huv, add_zero]
      obtain ⟨c, hc⟩ := hu u v huv
      calc
        _ ≤ ∑ t : F, if t = c then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro t _
          by_cases h : f t u = f t v
          · rw [if_pos h, if_pos (hc t h)]
          · rw [if_neg h]
            split <;> norm_num
        _ = _ := by simp
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul, mul_add]

lemma total_energy (H K : Subgroup Fˣ) :
    ∑ t : F, energy (centered (law H K t)) ≤
      (Fintype.card F : ℝ) / (Fintype.card H * Fintype.card K) := by
  let f := fun t : F => fun u : K × H => ((u.1.val : F) - t) * (u.2.val : F)
  have hu : ∀ u v, u ≠ v → ∃ c, ∀ t, f t u = f t v → t = c := by
    intro u v huv
    refine ⟨((u.1.val : F) * (u.2.val : F) - (v.1.val : F) * (v.2.val : F)) /
      ((u.2.val : F) - (v.2.val : F)), ?_⟩
    intro t he
    unfold f at he
    have hne : (u.2.val : F) ≠ (v.2.val : F) := by
      intro hx
      rw [hx] at he
      have hz : (u.1.val : F) = (v.1.val : F) := by
        simpa only [sub_left_inj] using mul_right_cancel₀ (Units.ne_zero v.2.val) he
      exact huv (Prod.ext (Subtype.ext (Units.ext hz)) (Subtype.ext (Units.ext hx)))
    apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
    linear_combination -he
  have hlin := total_lines f hu
  let N := (Fintype.card (K × H) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hp : 0 < (Fintype.card F : ℝ) := by positivity
  have hlaw (t y : F) : law H K t y = (∑ u, point (y - f t u)) / N := by
    simp only [law, shake, av, f, N, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]
  have hmass (t : F) : ∑ y, law H K t y = 1 := by
    simp_rw [hlaw]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [point, sub_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hN.ne'
  have hNK : (Fintype.card H : ℝ) * Fintype.card K = N := by
    rw [mul_comm]; simp [N]
  simp_rw [fun t => total_center _ (hmass t)]
  rw [hNK, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one_div_cancel hp.ne']
  simp only [energy, hlaw, div_pow, ← Finset.sum_div]
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < N^2)]
  refine hlin.trans_eq ?_
  change N * (N + (Fintype.card F : ℝ)) = _
  field_simp
  ring

end DigitSieve.Sharp

namespace DigitSieve.Sharp

open scoped Classical
open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- Two distinct slopes yield independent uniform affine coordinates. -/
private lemma cross_cancel (b c : F) (hbc : b ≠ c) (f : F → ℝ) (hf : ∑ x, f x = 0) :
    (∑ a : F, ∑ y : F, f (y - a*b) * f (y - a*c)) = 0 := by
  let T : F × F → F × F := fun z => (z.2 - z.1*b, z.2 - z.1*c)
  have hi : Function.Injective T := by
    intro z w e
    have h₁ : z.2 - z.1*b = w.2 - w.1*b := congrArg Prod.fst e
    have h₂ : z.2 - z.1*c = w.2 - w.1*c := congrArg Prod.snd e
    have he : z.1 = w.1 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hbc)
      linear_combination h₂ - h₁
    rw [he] at h₁
    exact Prod.ext he (sub_left_inj.mp h₁)
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective T (Finite.injective_iff_bijective.mp hi) _
    (fun z => f z.1 * f z.2) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  simp [← Finset.mul_sum, hf]

private noncomputable def raw (H : Subgroup Fˣ) (f : F → ℝ) (a : F) : ℝ :=
  ∑ y : F, (∑ x : H, f (y - a * (x.val : F)))^2

private lemma raw_total (H : Subgroup Fˣ) (f : F → ℝ) (hf : ∑ x, f x = 0) :
    (∑ a, raw H f a) = Fintype.card H * ((Fintype.card F : ℝ) * energy f) := by
  let C := fun (a y : F) (x z : H) =>
    f (y - a * (x.val : F)) * f (y - a * (z.val : F))
  have hs (x z : H) : (∑ a, ∑ y, C a y x z) =
      if x = z then (Fintype.card F : ℝ) * energy f else 0 := by
    by_cases e : x = z
    · rw [if_pos e, e]
      have h (a : F) : (∑ y, C a y z z) = energy f := by
        unfold energy
        simp only [C, sq]
        exact Equiv.sum_comp (Equiv.subRight (a * (z.val : F))) (fun y => f y * f y)
      simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · rw [if_neg e]
      exact cross_cancel _ _ (fun he => e (Subtype.ext (Units.ext he))) f hf
  have he (a : F) : raw H f a = ∑ x, ∑ z, ∑ y, C a y x z := by
    simp only [raw, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : H, (Fintype.card F : ℝ) * energy f := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      simp_rw [hs]
      exact Fintype.sum_ite_eq x (fun _ => (Fintype.card F : ℝ) * energy f)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Sum the squared norm over all dilations. The zero dilation accounts
for the identity term and the whole coset uH gives equal contributions. -/
lemma pure_contraction (H : Subgroup Fˣ) (u : F) (hu : u ≠ 0)
    (f : F → ℝ) (hf : ∑ x, f x = 0) :
    energy (fun y => av fun x : H => f (y - u * (x.val : F))) ≤ g H ^ 2 * energy f := by
  let w : H → F := fun x => u * (x.val : F)
  have hi : Function.Injective w := fun _ _ e => Subtype.ext (Units.ext (mul_left_cancel₀ hu e))
  have hn : 0 ∉ univ.image w := by
    rintro h
    obtain ⟨x, _, he⟩ := mem_image.mp h
    exact mul_ne_zero hu x.val.ne_zero he
  have hsame (x : H) : raw H f (w x) = raw H f u := by
    refine Finset.sum_congr rfl fun y _ => congrArg (fun s : ℝ => s ^ 2) ?_
    simpa only [Equiv.coe_mulLeft, Subgroup.coe_mul, Units.val_mul, mul_assoc, w]
      using Equiv.sum_comp (Equiv.mulLeft x) (fun z : H => f (y - u * (z.val : F)))
  have hz : raw H f 0 = (Fintype.card H : ℝ)^2 * energy f := by
    simp only [raw, energy, zero_mul, sub_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_pow, ← Finset.mul_sum]
  have hs : (∑ a ∈ insert 0 (univ.image w), raw H f a) ≤ ∑ a, raw H f a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [raw_total H f hf, Finset.sum_insert hn, hz, Finset.sum_image hi.injOn] at hs
  simp_rw [hsame, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hb : raw H f u ≤ ((Fintype.card F : ℝ) - Fintype.card H) * energy f := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < Fintype.card H)).mp
    linarith only [hs]
  have hcard : (Fintype.card H : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Fintype.card_le_of_injective w hi
  have hnorm : energy (fun y => av fun x : H => f (y - u * (x.val : F))) =
      raw H f u / (Fintype.card H : ℝ)^2 := by
    simp only [energy, av, raw, div_pow, ← Finset.sum_div]
  rw [hnorm, g, div_pow, Real.sq_sqrt (sub_nonneg.mpr hcard), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hb (sq_nonneg _)

end DigitSieve.Sharp

namespace DigitSieve.Sharp
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private lemma nine_step (H K : Subgroup Fˣ) (t : F) (n : ℕ) :
    run H K t (n + 1) = shake H K t (run H K t n) :=
  Function.iterate_succ_apply' _ _ _

private lemma nine_zero (H K : Subgroup Fˣ) (t : F)
    (hsum : ∀ f, ∑ y, shake H K t f y = ∑ y, f y)
    (hcenter : ∀ f, centered (shake H K t f) = shake H K t (centered f)) (n : ℕ) :
    ∑ y, centered (run H K t n) y = 0 := by
  induction n with
  | zero =>
    have hc : (Fintype.card F : ℝ) ≠ 0 := by positivity
    change ∑ y, centered (point (F := F)) y = 0
    simp [centered, point, Finset.sum_sub_distrib, hc]
  | succ n ih => rw [nine_step, hcenter, hsum, ih]

private lemma nine_loss (H K : Subgroup Fˣ) (t : F) (r : ℝ)
    (hsharp : ∀ f : F → ℝ, ∑ y, f y = 0 → energy (shake H K t f) ≤ r^2 * energy f)
    (hsum : ∀ f, ∑ y, shake H K t f y = ∑ y, f y)
    (hcenter : ∀ f, centered (shake H K t f) = shake H K t (centered f)) (n : ℕ) :
    energy (centered (run H K t (n + 1))) ≤ (r^2)^n * energy (centered (law H K t)) := by
  induction n with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ n ih =>
    rw [nine_step H K t (n+1), hcenter, pow_succ', mul_assoc]
    exact (hsharp _ (nine_zero H K t hsum hcenter _)).trans
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

private lemma nine_pure (H : Subgroup Fˣ) (x : F)
    (hpure : ∀ (u : F), u ≠ 0 → ∀ f : F → ℝ, ∑ x, f x = 0 →
      energy (fun y => av fun v : H => f (y - u * (v.val : F))) ≤ g H ^ 2 * energy f)
    (f : F → ℝ) (hf : ∑ y, f y = 0) :
    energy (fun j => av fun v : H => f ((v.val : F) * x - j)) ≤
      (if x = 0 then 1 else g H)^2 * energy f := by
  have refl (u : F → ℝ) : energy (fun j => u (-j)) = energy u :=
    Equiv.sum_comp (Equiv.neg F) (fun j => (u j)^2)
  by_cases hx : x = 0
  · simp only [hx, mul_zero, zero_sub, av_const, if_true, one_pow, one_mul, refl, le_refl]
  rw [if_neg hx]
  refine le_trans (le_of_eq ?_) (hpure (-x) (neg_ne_zero.mpr hx) f hf)
  rw [← refl (fun y => av fun v : H => f (y - -x * (v.val : F)))]
  have tid (j a : F) : a*x - j = -j - -x * a := by ring
  simp_rw [tid]

/-- Seven applications of the contraction bound control the centered eighth
power. The ninth convolution is bounded by Cauchy-Schwarz after averaging
the target over its multiplicative orbit. -/
lemma scalar_nine (H K : Subgroup Fˣ) (t x : F) (r : ℝ) (hr : 0 ≤ r)
    (hsharp : ∀ f : F → ℝ, ∑ y, f y = 0 → energy (shake H K t f) ≤ r^2 * energy f)
    (hpure : ∀ (u : F), u ≠ 0 → ∀ f : F → ℝ, ∑ x, f x = 0 →
      energy (fun y => av fun v : H => f (y - u * (v.val : F))) ≤ g H ^ 2 * energy f)
    (hsum : ∀ f, ∑ y, shake H K t f y = ∑ y, f y)
    (hcenter : ∀ f, centered (shake H K t f) = shake H K t (centered f))
    (hconv : ∀ f : F → ℝ, ∑ y, f y = 0 → ∀ y, shake H K t f y =
      ∑ j, centered (law H K t) j * f (y - j))
    (hinv : ∀ (u : H) (y : F), run H K t 9 ((u.val:F) * y) = run H K t 9 y) :
    |centered (run H K t 9) x| ≤
      (if x = 0 then 1 else g H) * r^7 * energy (centered (law H K t)) := by
  let A := centered (law H K t)
  let B := centered (run H K t 8)
  let C := fun j : F => av fun v : H => B ((v.val : F) * x - j)
  let R := if x = 0 then 1 else g H
  have hb : ∑ y, B y = 0 := nine_zero H K t hsum hcenter 8
  have h1 : energy B ≤ (r^2)^7 * energy A := nine_loss H K t r hsharp hsum hcenter 7
  have h2 : energy C ≤ R^2 * energy B := nine_pure H x hpure B hb
  have hw (v : H) : centered (run H K t 9) x =
      ∑ j, A j * B ((v.val : F) * x - j) := by
    have he : centered (run H K t 9) x =
        centered (run H K t 9) ((v.val : F) * x) := by
      unfold centered
      rw [hinv]
    rw [he, nine_step H K t 8, hcenter]
    exact hconv B hb _
  have hav : centered (run H K t 9) x = ∑ j, A j * C j := by
    rw [← av_const (Ω := H) (centered (run H K t 9) x)]
    refine Eq.trans (congrArg av (funext hw)) ?_
    unfold C
    simp_rw [← av_mul_left]
    unfold av
    rw [Finset.sum_comm, Finset.sum_div]
  have hn : 0 ≤ energy A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr' : 0 ≤ R := by unfold R g; split <;> positivity
  change |centered (run H K t 9) x| ≤ R * r^7 * energy A
  rw [hav]
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ energy A * energy C := Finset.sum_mul_sq_le_sq_mul_sq _ A C
    _ ≤ energy A * (R^2 * ((r^2)^7 * energy A)) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))) hn
    _ = _ := by ring

end
end DigitSieve.Sharp

namespace DigitSieve.Sharp
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma blend_sum (H K : Subgroup Fˣ) (t : F) (f : F → ℝ) :
    ∑ y, shake H K t f y = ∑ y, f y := by
  have h (a : F) : ∑ y, f (y - a) = ∑ y, f y := Equiv.sum_comp (Equiv.subRight a) f
  unfold shake
  simp_rw [blend_sum_av, h, av_const]

lemma blend_center (H K : Subgroup Fˣ) (t : F) (f : F → ℝ) :
    centered (shake H K t f) = shake H K t (centered f) := by
  funext y
  simp only [shake, centered, av_sub, av_const]

lemma blend_conv (H K : Subgroup Fˣ) (t : F) (f : F → ℝ) (hf : ∑ y, f y = 0) (y : F) :
    shake H K t f y = ∑ j, centered (law H K t) j * f (y - j) := by
  have hz : ∑ j, f (y - j) = 0 := (Equiv.sum_comp (Equiv.subLeft y) f).trans hf
  have h (a : F) : ∑ j, point (j - a) * f (y - j) = f (y - a) := by
    simp [point, sub_eq_zero]
  simp only [centered, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero]
  unfold law shake
  simp_rw [← av_mul_right, blend_sum_av, h]

private lemma blend_inv_aux (H K : Subgroup Fˣ) (t : F) (u : H) (n : ℕ) (y : F) :
    run H K t n ((u.val : F) * y) = run H K t n y := by
  induction n generalizing y with
  | zero =>
    change point ((u.val : F) * y) = point y
    simp [point, Units.ne_zero u.val]
  | succ n ih =>
    have step : run H K t (n + 1) = shake H K t (run H K t n) := Function.iterate_succ_apply' _ _ _
    rw [step]
    unfold shake
    congr 1
    funext z
    have hr (w : H → ℝ) : av w = av (fun x => w (u*x)) :=
      congrArg (fun a : ℝ => a / Fintype.card H) (Equiv.sum_comp (Equiv.mulLeft u) w).symm
    rw [hr]
    congr 1
    funext x
    rw [Subgroup.coe_mul, Units.val_mul, mul_left_comm _ (u.val : F), ← mul_sub, ih]

lemma blend_inv (H K : Subgroup Fˣ) (t : F) (u : H) (y : F) :
    run H K t 9 ((u.val : F) * y) = run H K t 9 y := blend_inv_aux H K t u 9 y

end
end DigitSieve.Sharp

namespace DigitSieve.Sharp
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private lemma sharp_exception (H K : Subgroup Fˣ) (t : F) (ht : t ∈ slopes K) :
    energy (centered (law H K t)) ≤ a H K ^ 2 := by
  have hp : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have h0 : (∑ y : F, point y) = 1 := by simp [point]
  have he : energy (point (F := F)) = 1 := by
    have h (y : F) : (point y)^2 = point y := by
      unfold point
      split <;> simp
    simp_rw [energy, h, h0]
  have hf : ∑ y : F, centered point y = 0 := by
    simp only [centered, Finset.sum_sub_distrib, h0, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hp, sub_self]
  have h := blend_bound H K t (pure_contraction H) (centered point) hf
  rw [if_pos ht, total_center _ h0, he] at h
  rw [law, blend_center]
  exact h.trans (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (by positivity)))

private lemma sharp_term (H K : Subgroup Fˣ) (b : F) (hb : b ≠ 0) (t : F) :
    centered (run H K t 9) ((1 - t) * b) ≤
      g H ^ 8 * energy (centered (law H K t)) +
      (if t ∈ slopes K then (if t = 1 then (1 : ℝ) else g H) * a H K ^ 9 else 0) := by
  have hg := g_nonneg H
  have ha := a_nonneg H K
  have ht : 0 ≤ (if t ∈ slopes K then a H K else g H) := by split <;> assumption
  have h := scalar_nine H K t ((1 - t) * b) _ ht (blend_bound H K t (pure_contraction H))
    (pure_contraction H) (blend_sum H K t) (blend_center H K t) (blend_conv H K t)
    (blend_inv H K t)
  have he : (1 - t) * b = 0 ↔ t = 1 := by
    rw [mul_eq_zero, or_iff_left hb, sub_eq_zero, eq_comm]
  simp only [he] at h
  apply (le_abs_self _).trans
  apply h.trans
  by_cases hs : t ∈ slopes K
  · simp only [if_pos hs]
    refine le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
    have hn : 0 ≤ (if t = 1 then (1 : ℝ) else g H) := by split <;> positivity
    apply le_trans (mul_le_mul_of_nonneg_left (sharp_exception H K t hs) (by positivity))
    exact le_of_eq (by ring)
  · have h1 : t ≠ 1 := fun e => hs (e.symm ▸ one_in_slopes K)
    simp only [if_neg hs, if_neg h1]
    exact le_of_eq (by ring)

private lemma sharp_extra (H K : Subgroup Fˣ) :
    (∑ t : F, if t ∈ slopes K then (if t = 1 then (1 : ℝ) else g H) * a H K ^ 9 else 0) =
      (1 + ((Fintype.card K : ℝ) - 1) * g H) * a H K ^ 9 := by
  have h (t : F) : (if t = 1 then (1 : ℝ) else g H) =
      (if t = 1 then (1 : ℝ) - g H else 0) + g H := by split <;> ring
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (one_in_slopes K),
    Finset.sum_const, slopes_card, nsmul_eq_mul]
  ring

/-- A bound on the variance of the nine-digit congruence after averaging
over a smaller multiplicative subgroup. -/
lemma sharp_bound (H K : Subgroup Fˣ) (h : K ≤ H) (b : F) (hb : b ≠ 0) :
    av (fun x : Fin 9 → H => ((av fun z : Fin 9 → K =>
      point (b - ∑ j, ((z j).val : F) * ((x j).val : F))) - 1 / Fintype.card F)^2) ≤
      g H ^ 8 / ((Fintype.card H : ℝ) * Fintype.card K) +
      (1 + ((Fintype.card K : ℝ) - 1) * g H) / (Fintype.card F : ℝ) * a H K ^ 9 := by
  have hp : 0 < (Fintype.card F : ℝ) := by positivity
  have hg := g_nonneg H
  have ha := a_nonneg H K
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [slope_variance H K h b]
  refine (Finset.sum_le_sum (fun t _ => sharp_term H K b hb t)).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun t _ _ => add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (by split <;> [split <;> positivity; exact le_rfl]))).trans ?_
  rw [Finset.sum_add_distrib, sharp_extra, ← Finset.mul_sum]
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (total_energy H K) (by positivity)) _).trans
  exact le_of_eq (by field_simp)

end DigitSieve.Sharp

namespace DigitSieve

open scoped Classical

noncomputable def indic {Ω : Type} (P : Ω → Prop) (w : Ω) : ℝ :=
  if P w then 1 else 0

lemma av_indic {Ω : Type} [Fintype Ω] (P : Ω → Prop) : av (indic P) = freq P := by
  simp [av, indic, freq, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma av_indic_mul {Ω : Type} [Fintype Ω] (P Q : Ω → Prop) :
    av (fun x => indic P x * indic Q x) = freq (fun x => P x ∧ Q x) := by
  rw [← av_indic]
  apply congrArg av
  funext x
  by_cases h : P x <;> simp [indic, h]

private lemma av_cauchy {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hf : av (fun x => (f x)^2) ≤ s^2) (hg : av (fun x => (g x)^2) ≤ t^2) :
    |av (fun x => f x * g x)| ≤ s * t := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg hs ht)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul hf hg ?_ (sq_nonneg _))
  · unfold av
    rw [div_pow, div_mul_div_comm, sq (Fintype.card Ω : ℝ)]
    exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
  · unfold av
    exact div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) (by positivity)

private lemma av_mono_real {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private lemma av_recenter {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (a : ℝ) :
    av (fun x => (f x - av f)^2) ≤ av (fun x => (f x - a)^2) := by
  simp_rw [sq, mul_sub, sub_mul, av_sub, av_mul_left, av_mul_right, av_const]
  nlinarith only [sq_nonneg (av f - a)]

variable {Ω : Type} [AddCommGroup Ω] [Fintype Ω]

lemma freq_upper (P : Ω → Prop) (m : ℕ) (a t : ℝ) (ht : 0 ≤ t)
    (hv : av (fun u => (shiftAvg m (indic P) u - a)^2) ≤ t^2) :
    freq P ≤ a + t := by
  have h := (abs_le.mp (av_cauchy (fun _ : Ω => 1) (fun u => shiftAvg m (indic P) u - a)
    (by norm_num : (0 : ℝ) ≤ 1) ht (by simp [av_const]) hv)).2
  simp only [one_mul, av_sub, av_const, av_shift, av_indic] at h
  linarith

/-- Conditioning on the earlier events preserves their indicator. -/
lemma prior_lower (A E : Ω → Prop) (m : ℕ) (a t : ℝ) (ht : 0 ≤ t)
    (hA : ∀ u v, indic A (u + m • v) = indic A u)
    (hv : av (fun u => (shiftAvg m (indic E) u - a)^2) ≤ t^2) :
    freq A * a - Real.sqrt (freq A) * t ≤ freq (fun u => A u ∧ E u) := by
  have hA₀ : 0 ≤ freq A := by unfold freq; positivity
  have hA₂ : av (fun u => (indic A u)^2) ≤ (Real.sqrt (freq A))^2 := by
    rw [Real.sq_sqrt hA₀, ← av_indic]
    apply av_mono_real
    intro u
    by_cases h : A u <;> simp [indic, h]
  have hmul : av (fun u => indic A u * shiftAvg m (indic E) u) =
      freq (fun u => A u ∧ E u) := by
    have h (v : Ω) : av (fun u => indic A u * indic E (u + m • v)) =
        freq (fun u => A u ∧ E u) := by
      simpa only [hA, av_indic_mul] using av_right (fun u => indic A u * indic E u) (m • v)
    unfold shiftAvg
    simp_rw [← av_mul_left]
    rw [av_comm]
    simp_rw [h, av_const]
  have h := (abs_le.mp (av_cauchy (indic A) (fun u => shiftAvg m (indic E) u - a)
    (Real.sqrt_nonneg _) ht hA₂ hv)).1
  simp only [mul_sub, av_sub, hmul, av_mul_right, av_indic] at h
  linarith

private lemma var_min (P : Ω → Prop) (m : ℕ) (u a t : ℝ)
    (hp : freq P ≤ u) (h : av (fun x => (shiftAvg m (indic P) x - a)^2) ≤ t^2) :
    av (fun x => (shiftAvg m (indic P) x - av (indic P))^2) ≤ (min t (Real.sqrt u))^2 := by
  rw [min_def]
  split
  · have hc := av_recenter (shiftAvg m (indic P)) a
    rw [av_shift] at hc
    exact hc.trans h
  have hu : 0 ≤ u := le_trans (by unfold freq; positivity) hp
  rw [Real.sq_sqrt hu, shift_var]
  refine (sub_le_self _ (sq_nonneg _)).trans (le_trans ?_ hp)
  rw [← av_indic, ← av_const (Ω := Ω) (av (indic P))]
  apply av_mono_real
  intro v
  apply av_mono_real
  intro x
  by_cases hx : P x <;> by_cases hy : P (x + m • v) <;> simp [indic, hx, hy]

lemma pair_upper (P Q : Ω → Prop) (n m : ℕ) (u v a b t w : ℝ)
    (htu : 0 ≤ t) (hw : 0 ≤ w) (hp : freq P ≤ u) (hq : freq Q ≤ v)
    (hn : ∀ x y, indic P (x + n • y) = indic P x)
    (hm : ∀ x y, indic Q (x + m • y) = indic Q x)
    (h1 : av (fun x => (shiftAvg m (indic P) x - a)^2) ≤ t^2)
    (h2 : av (fun x => (shiftAvg n (indic Q) x - b)^2) ≤ w^2) :
    freq (fun x => P x ∧ Q x) ≤ u*v + min t (Real.sqrt u) * min w (Real.sqrt v) := by
  have h := (abs_le.mp (av_cauchy
    (fun x => shiftAvg m (indic P) x - av (indic P))
    (fun x => shiftAvg n (indic Q) x - av (indic Q))
    (le_min htu (Real.sqrt_nonneg u)) (le_min hw (Real.sqrt_nonneg v))
    (var_min P m u a t hp h1) (var_min Q n v b w hq h2))).2
  rw [← shift_cov n m _ _ hn hm, av_indic_mul, av_indic, av_indic] at h
  have hu : 0 ≤ u := le_trans (by unfold freq; positivity) hp
  have hprod := mul_le_mul hp hq (by unfold freq; positivity) hu
  linarith only [h, hprod]

end DigitSieve

namespace DigitSieve

open scoped Classical

private noncomputable def flag (P : Prop) : ℝ := if P then 1 else 0

private lemma flag_nonneg (P : Prop) : 0 ≤ flag P := by
  unfold flag
  split <;> norm_num

/-- Every hit after the first contributes at least one pair. -/
private lemma bonf_point (A : Prop) (E : ℕ → Prop) (s : Finset ℕ) :
    flag (A ∧ ∀ p ∈ s, ¬ E p) ≤ flag A - (∑ p ∈ s, flag (A ∧ E p)) +
      ∑ p ∈ s, ∑ q ∈ s with q < p, flag (E p ∧ E q) := by
  have nonneg : 0 ≤ ∑ p ∈ s, ∑ q ∈ s with q < p, flag (E p ∧ E q) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => flag_nonneg _
  by_cases ha : A
  · by_cases h : (s.filter E).Nonempty
    · let k := (s.filter E).min' h
      have hk : k ∈ s.filter E := Finset.min'_mem _ _
      obtain ⟨ks, ke⟩ := Finset.mem_filter.mp hk
      have hn : ¬ ∀ p ∈ s, ¬ E p := fun h' => h' k ks ke
      have hp (p : ℕ) (ps : p ∈ s) :
          flag (A ∧ E p) ≤ (if p = k then (1 : ℝ) else 0) +
            ∑ q ∈ s with q < p, flag (E p ∧ E q) := by
        have hp0 : 0 ≤ ∑ q ∈ s with q < p, flag (E p ∧ E q) :=
          Finset.sum_nonneg fun _ _ => flag_nonneg _
        by_cases he : E p
        · by_cases hpk : p = k
          · have hf : flag (A ∧ E p) = 1 := by simp [flag, ha, he]
            rw [if_pos hpk, hf]
            exact le_add_of_nonneg_right hp0
          · have hlt : k < p := lt_of_le_of_ne
              (Finset.min'_le _ p (Finset.mem_filter.mpr ⟨ps, he⟩)) (Ne.symm hpk)
            have hlo := Finset.single_le_sum
              (f := fun q => flag (E p ∧ E q)) (fun _ _ => flag_nonneg _)
              (Finset.mem_filter.mpr ⟨ks, hlt⟩ : k ∈ s.filter (fun q => q < p))
            rw [if_neg hpk, zero_add]
            exact le_trans (by simp [flag, ha, he, ke]) hlo
        · have hzero : flag (A ∧ E p) = 0 := by simp [flag, he]
          rw [hzero]
          exact add_nonneg (by split <;> norm_num) hp0
      have hsum := Finset.sum_le_sum hp
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos ks] at hsum
      have hzero : flag (A ∧ ∀ p ∈ s, ¬ E p) = 0 := by simp [flag, hn]
      have hone : flag A = 1 := by simp [flag, ha]
      rw [hzero, hone]
      linarith only [hsum]
    · have hn : ∀ p ∈ s, ¬ E p := fun p hp he => h ⟨p, Finset.mem_filter.mpr ⟨hp, he⟩⟩
      have hzero : ∑ p ∈ s, flag (A ∧ E p) = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [flag, hn p hp]
      rw [hzero, sub_zero]
      have heq : flag (A ∧ ∀ p ∈ s, ¬ E p) = flag A := congrArg flag (propext
        ⟨fun h => h.1, fun h => ⟨h, hn⟩⟩)
      rw [heq]
      exact le_add_of_nonneg_right nonneg
  · simpa [flag, ha] using nonneg

private lemma freq_flag {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    freq P = (∑ w, flag (P w)) / Fintype.card Ω := by
  rw [freq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [flag]

lemma bonf {Ω : Type} [Fintype Ω] (A : Ω → Prop) (E : ℕ → Ω → Prop) (s : Finset ℕ) :
    freq (fun w => A w ∧ ∀ p ∈ s, ¬ E p w) ≤ freq A -
      (∑ p ∈ s, freq (fun w => A w ∧ E p w)) +
      ∑ p ∈ s, ∑ q ∈ s with q < p, freq (fun w => E p w ∧ E q w) := by
  simp only [freq_flag, ← Finset.sum_div, ← sub_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun w _ => bonf_point (A w) (fun p => E p w) s)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_comm (f := fun w p => flag (A w ∧ E p w)),
    Finset.sum_comm (f := fun w p => ∑ q ∈ s with q < p, flag (E p w ∧ E q w))] at h
  refine h.trans_eq (congrArg₂ (· + ·) rfl ?_)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma newbound {D H U J S P : ℝ}
    (h : D ≤ S - (S * H - Real.sqrt S * J) + U) (hs : 0 ≤ S)
    (hp : S ≤ P) (hj : 0 ≤ J) (hh : H ≤ 1) :
    D ≤ P * (1 - H) + Real.sqrt P * J + U := by
  have he : S - (S * H - Real.sqrt S * J) = S * (1 - H) + Real.sqrt S * J := by ring
  rw [he] at h
  have hsq := (Real.sqrt_le_sqrt_iff (hs.trans hp)).mpr hp
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hh))
    (mul_le_mul_of_nonneg_right hsq hj)) le_rfl)

end DigitSieve

namespace DigitSieve

noncomputable def period (p : ℕ) := orderOf (10 : ZMod p)

noncomputable def scatter (p h k : ℕ) : ℝ :=
  let g := Real.sqrt ((p:ℝ) - h) / h
  let a := 1 / (k:ℝ) + (1 - 1 / (k:ℝ)) * g
  g ^ 8 / ((h:ℝ) * k) + (1 + ((k:ℝ) - 1) * g) / (p:ℝ) * a ^ 9

noncomputable def varianceCap (p h k : ℕ) : ℝ :=
  min (((p : ℝ) / h)^9 * (1 / ((p : ℝ) * (k : ℝ)^9))) (scatter p h k)

noncomputable def noise (p h k : ℕ) : ℝ :=
  Real.sqrt (if p = 41 ∧ h = 5 ∧ k = 5 then (47275 / (1953125:ℝ) - 1 / 41)^2
    else if p = 239 ∧ h = 7 ∧ k = 7 then (187405 / (40353607:ℝ) - 1 / 239)^2
    else varianceCap p h k)

noncomputable def upperHit (p : ℕ) : ℝ := 1 / (p : ℝ) + noise p (period p) (period p)

noncomputable def overlap (p d : ℕ) : ℝ :=
  min (noise p (period p) (period p / d)) (Real.sqrt (upperHit p))

noncomputable def charge (p q : ℕ) : ℝ :=
  let d := Nat.gcd (period p) (period q)
  upperHit p * upperHit q + overlap p d * overlap q d

noncomputable def moved (S : Finset ℕ) (P : ℝ) (k : ℕ → ℕ) : ℝ :=
  P * (1 - ∑ p ∈ S, 1 / (p : ℝ)) +
  Real.sqrt P * (∑ p ∈ S, noise p (period p) (k p)) +
  ∑ p ∈ S, ∑ q ∈ S with q < p, charge p q

end DigitSieve

namespace DigitSieve
open scoped Classical

/-- Transfer the full-field variance estimate to the exponent vectors.
An exponent shift by a multiple of m produces an independent multiplier
in the subgroup generated by the m-th power of 10. -/
def Strengthened : Prop := ∀ (p : ℕ) [_hp : Fact p.Prime] (H K : Subgroup (ZMod p)ˣ),
    K ≤ H → ∀ (b : ZMod p), b ≠ 0 →
    av (fun x : Fin 9 → H =>
      ((av fun z : Fin 9 → K => Sharp.point (b - ∑ j, ((z j).val : ZMod p) * ((x j).val : ZMod p)))
        - 1 / (Fintype.card (ZMod p):ℝ))^2) ≤
      Sharp.g H ^ 8 / ((Fintype.card H : ℝ) * Fintype.card K) +
      (1 + ((Fintype.card K : ℝ) - 1) * Sharp.g H) / (Fintype.card (ZMod p) : ℝ) *
      Sharp.a H K ^ 9

lemma base_estimate (sharp : Strengthened) (L p m h : ℕ) [NeZero L] (hp5 : 5 < p) (hpr : p.Prime)
    (ho : orderOf (10 : ZMod p) = h) (hL : h ∣ L) (hm : 0 < m) :
    let f := fun u => if hit L p u then (1:ℝ) else 0
    (∀ u v, f (u + h • v) = f u) ∧
    av (fun u => (shiftAvg m f u - 1/(p:ℝ))^2) ≤
      varianceCap p h (h / Nat.gcd h m) := by
  let : Fact p.Prime := ⟨hpr⟩
  have hsmall (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn hlt
  have hp : (10 : ZMod p) ≠ 0 := by
    rw [show (10 : ZMod p) = 2 * 5 by norm_num]
    exact mul_ne_zero (by simpa using hsmall 2 (by decide) (by omega))
      (by simpa using hsmall 5 (by decide) hp5)
  have hb : (9 : ZMod p) ≠ 0 := by
    have ht : (3 : ZMod p) ≠ 0 := by simpa using hsmall 3 (by decide) (by omega)
    rw [show (9 : ZMod p) = 3 * 3 by norm_num]
    exact mul_ne_zero ht ht
  obtain ⟨H,K,x,z,hKH,hH,hK,hx,hz,hxm,hzm,hxv,hzv⟩ := subgroup_maps L p m h hp ho hL hm
  rw [Nat.card_eq_fintype_card] at hH hK
  let f := fun u => if hit L p u then (1:ℝ) else 0
  let lift := fun y : Fin 9 → H => fun r => ((y r : (ZMod p)ˣ) : ZMod p)
  let g := fun y : Fin 9 → ZMod p => if (∑ r, y r) = 9 then (1:ℝ) else 0
  have hfx (u) : f u = g (lift (x u)) := by
    by_cases he : (∑ j : Fin 9, (10 : ZMod p) ^ (u j).val) = 9 <;>
      simp only [f, g, lift, hit, hxv, he, if_true, if_false]
  have hmul (u v : Fin 9 → ZMod L) (k : ℕ) (r) :
      lift (x (u + k • v)) r = 10^(k * (v r).val) * lift (x u) r := by
    have he : x (k • v) = (x v)^k := by
      induction k with
      | zero =>
        simp only [zero_smul, pow_zero]
        exact mul_left_cancel (show x 0 * x 0 = x 0 * 1 by rw [← hxm, zero_add, mul_one])
      | succ k ih => rw [succ_nsmul, hxm, ih, pow_succ]
    unfold lift
    rw [hxm, he, Pi.mul_apply, Pi.pow_apply, Subgroup.coe_mul, Subgroup.coe_pow,
      Units.val_mul, Units.val_pow_eq_pow_val, hxv v r, ← pow_mul,
      Nat.mul_comm (v r).val k, mul_comm]
  constructor
  · intro u v
    change f (u + h • v) = f u
    rw [hfx, hfx]
    have he : (10 : ZMod p)^h = 1 := by rw [← ho, pow_orderOf_eq_one]
    simp only [g, hmul, pow_mul, he, one_pow, one_mul]
  · have hav (u : Fin 9 → ZMod L) :
        shiftAvg m f u = linavg K 9 (lift (x u)) := by
      let A := fun w : Fin 9 → K =>
        g (fun r => ((w r : (ZMod p)ˣ) : ZMod p) * lift (x u) r)
      have he (v) : f (u + m • v) = A (z v) := by
        rw [hfx]
        simp only [A, g, hmul, hzv]
      unfold shiftAvg
      simp_rw [he]
      exact av_surj z hz hzm A
    let D := fun y : Fin 9 → ZMod p => (linavg K 9 y - 1 / (p:ℝ))^2
    change av (fun u => (shiftAvg m f u - 1/(p:ℝ))^2) ≤ _
    simp_rw [hav]
    rw [av_surj x hx hxm (fun y => D (lift y))]
    have hr := av_restrict (ZMod p) H D (fun _ => sq_nonneg _)
    have hv := full_var (ZMod p) K 9 hb
    rw [ZMod.card, hK] at hv
    rw [ZMod.card, hH] at hr
    refine le_min (hr.trans (mul_le_mul_of_nonneg_left hv (by positivity))) ?_
    have hbnd := sharp p H K hKH 9 hb
    unfold Sharp.a Sharp.g at hbnd
    rw [ZMod.card, hK, hH] at hbnd
    unfold D linavg lift
    simpa only [Sharp.point, sub_eq_zero, eq_comm (a := (9 : ZMod p)), scatter] using hbnd

end DigitSieve

namespace DigitSieve

open scoped Classical

private def seedScore (s : ℕ) : ℕ :=
  if s % 27 ≠ 9 ∧ s % 7 ≠ 2 ∧ s % 11 ≠ 9 ∧ s % 13 ≠ 9 ∧ s % 37 ≠ 9
  then 1 else 0

private def seedSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => seedSum f n + f n

private lemma seedSum_eq (f : ℕ → ℕ) (n : ℕ) :
    seedSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [seedSum]
  | succ n ih => rw [seedSum, ih, Finset.sum_range_succ]

/-- Split off the number k of entries in the last residue class.
The binomial factor chooses their positions. -/
private def seedCount (score : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, a => score (a + n)
  | m+1, n, a => seedSum
      (fun k => n.choose k * seedCount score m (n-k) (a + k * 10^(m+1))) (n+1)

set_option maxHeartbeats 8000000 in
private lemma seed_exact : seedCount seedScore 5 9 0 = 4861899 := by decide +kernel

private def seedStep (m : ℕ) : Module.End ℕ (ℕ → ℕ) where
  toFun f a := ∑ i : Fin (m+1), f (a + 10^i.val)
  map_add' f g := by ext a; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' n f := by ext a; simp [Finset.mul_sum]

private def seedShift (b : ℕ) : Module.End ℕ (ℕ → ℕ) where
  toFun f a := f (a + b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma seedShift_pow (b k : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    (seedShift b ^ k) f a = f (a + k*b) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (seedShift b ^ k) f (a+b) = _
    rw [ih, Nat.succ_mul]
    congr 1
    omega

private lemma seedStep_count (score : ℕ → ℕ) (m n a : ℕ) :
    (seedStep m ^ n) score a = seedCount score m n a := by
  induction m generalizing n a with
  | zero =>
    have h : seedStep 0 = seedShift 1 := by
      ext f a
      change (∑ i : Fin 1, f (a + 10^i.val)) = f (a+1)
      simp
    rw [h, seedShift_pow, mul_one, seedCount]
  | succ m ih =>
    have h : seedStep (m+1) = seedShift (10^(m+1)) + seedStep m := by
      ext f a
      change (∑ i : Fin (m+1+1), f (a + 10^i.val)) =
        f (a + 10^(m+1)) + (∑ i : Fin (m+1), f (a + 10^i.val))
      rw [Fin.sum_univ_castSucc, add_comm]
      rfl
    have hc : Commute (seedShift (10^(m+1))) (seedStep m) := by
      unfold Commute SemiconjBy
      ext f a
      change (∑ i : Fin (m+1), f (a + 10^(m+1) + 10^i.val)) =
        ∑ i : Fin (m+1), f (a + 10^i.val + 10^(m+1))
      exact Finset.sum_congr rfl fun _ _ => congrArg f (add_right_comm _ _ _)
    rw [h, hc.add_pow' n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => n.choose i • (seedShift (10^(m+1)) ^ i * seedStep m ^ j)),
      LinearMap.sum_apply, Finset.sum_apply, seedCount, seedSum_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, Pi.smul_apply, Nat.nsmul_eq_mul, Module.End.mul_apply,
      seedShift_pow, ih]

private lemma seedStep_sum (score : ℕ → ℕ) (m n a : ℕ) :
    (seedStep m ^ n) score a =
      ∑ u : Fin n → Fin (m+1), score (a + ∑ j, 10^(u j).val) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin (m+1))),
      Fintype.sum_prod_type]
    change (∑ i : Fin (m+1), (seedStep m ^ n) score (a + 10^i.val)) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih]
    refine Finset.sum_congr rfl fun u _ => ?_
    change score _ = score (a + ∑ j, 10 ^ (Fin.cons (α := fun _ : Fin (n+1) => Fin (m+1)) i u j).val)
    rw [Fin.sum_univ_succ]
    simp [add_assoc]

private def seedReduce (m L : ℕ) (u : Fin 9 → ZMod L) (j : Fin 9) : ZMod (m+1) :=
  (u j).val

private lemma seedProjection (m L : ℕ) [NeZero L] (h6 : m+1 ∣ L)
    (f : (Fin 9 → ZMod (m+1)) → ℝ) : av (fun u => f (seedReduce m L u)) = av f := by
  have hsurj : Function.Surjective (seedReduce m L) := by
    intro v
    have hL : m+1 ≤ L := Nat.le_of_dvd (NeZero.pos L) h6
    refine ⟨fun j => (v j).val, ?_⟩
    funext j
    dsimp [seedReduce]
    rw [ZMod.val_natCast_of_lt ((v j).val_lt.trans_le hL), ZMod.natCast_zmod_val]
  have hadd (u v : Fin 9 → ZMod L) :
      seedReduce m L (u + v) = seedReduce m L u + seedReduce m L v := by
    funext j
    simp only [seedReduce, Pi.add_apply, ZMod.val_add, ← Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff _ _ (m+1)).mpr (Nat.mod_mod_of_dvd _ h6)
  have h (w : Fin 9 → ZMod (m+1)) :
      av (fun u => f (seedReduce m L u + w)) = av (fun u => f (seedReduce m L u)) := by
    obtain ⟨v, rfl⟩ := hsurj w
    simp_rw [← hadd]
    exact av_right (fun u => f (seedReduce m L u)) v
  have k (u : Fin 9 → ZMod L) : av (fun w => f (seedReduce m L u + w)) = av f :=
    congrArg (fun t : ℝ => t / Fintype.card (Fin 9 → ZMod (m+1)))
      (Equiv.sum_comp (Equiv.addLeft (seedReduce m L u)) f)
  calc
    _ = av (fun w => av (fun u => f (seedReduce m L u + w))) := by simp_rw [h, av_const]
    _ = av (fun u => av (fun w => f (seedReduce m L u + w))) := av_comm _
    _ = _ := by simp_rw [k, av_const]

private def seedVal {m : ℕ} (v : Fin 9 → ZMod (m+1)) : ℕ :=
  ∑ j : Fin 9, 10^(v j).val

private lemma seed_mod (m : ℕ) {p : ℕ} (hp : (10 : ZMod p)^(m+1) = 1)
    (L : ℕ) (u : Fin 9 → ZMod L) :
    seedVal (seedReduce m L u) % p = 9 % p ↔ hit L p u := by
  change seedVal (seedReduce m L u) ≡ 9 [MOD p] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [seedVal, seedReduce, ZMod.val_natCast, Nat.cast_sum, Nat.cast_pow,
    Nat.cast_ofNat, ← pow_eq_pow_mod _ hp, hit]

private lemma seed_mod3 (L : ℕ) (u : Fin 9 → ZMod L) :
    seedVal (seedReduce 5 L u) % 27 = 9 ↔ (∑ j : Fin 9, (u j).val) % 3 = 0 := by
  have h (a : ℕ) : (10 : ZMod 27)^(a % 6) = 1 + 9*(a : ZMod 27) := by
    rw [← pow_eq_pow_mod _ (show (10 : ZMod 27)^6 = 1 by decide)]
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, mul_right_comm,
        show (9 : ZMod 27)*10 = 9 by decide]
      ring
  have he : seedVal (seedReduce 5 L u) ≡ 9 + 9 * (∑ j : Fin 9, (u j).val) [MOD 27] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [seedVal, seedReduce, ZMod.val_natCast, Nat.cast_sum,
      Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one]
  unfold Nat.ModEq at he
  omega

private lemma seed_avoid (L : ℕ) (u : Fin 9 → ZMod L) :
    seedScore (seedVal (seedReduce 5 L u)) =
      if (∑ j : Fin 9, (u j).val) % 3 ≠ 0 ∧
          ∀ p ∈ ({7,11,13,37} : Finset ℕ), ¬ hit L p u then 1 else 0 := by
  have h7 := seed_mod 5 (p := 7) (by decide) L u
  have h11 := seed_mod 5 (p := 11) (by decide) L u
  have h13 := seed_mod 5 (p := 13) (by decide) L u
  have h37 := seed_mod 5 (p := 37) (by decide) L u
  change seedVal _ % 7 = 2 ↔ _ at h7
  change seedVal _ % 11 = 9 ↔ _ at h11
  change seedVal _ % 13 = 9 ↔ _ at h13
  change seedVal _ % 37 = 9 ↔ _ at h37
  simp only [seedScore, ne_eq, seed_mod3, h7, h11, h13, h37, Finset.forall_mem_insert,
    Finset.mem_singleton, forall_eq]

private lemma seedSix :
    (∑ v : Fin 9 → ZMod 6, seedScore (seedVal v)) = 4861899 := by
  have h := (seedStep_sum seedScore 5 9 0).symm.trans ((seedStep_count seedScore 5 9 0).trans seed_exact)
  simp only [zero_add] at h
  exact h

/-- Of the 6^9 threshold vectors, exactly 4,861,899 survive the tests for
3, 7, 11, 13 and 37. Reduction modulo six preserves their frequency. -/
lemma seed_frequency (L : ℕ) [NeZero L] (h6 : 6 ∣ L) :
    freq (fun u : Fin 9 → ZMod L => (∑ j : Fin 9, (u j).val) % 3 ≠ 0 ∧
      ∀ p ∈ ({7,11,13,37} : Finset ℕ), ¬ hit L p u) = 4861899 / 10077696 := by
  let A := fun u : Fin 9 → ZMod L => (∑ j : Fin 9, (u j).val) % 3 ≠ 0 ∧
    ∀ p ∈ ({7,11,13,37} : Finset ℕ), ¬ hit L p u
  have he : freq A = av (fun u => (seedScore (seedVal (seedReduce 5 L u)) : ℝ)) := by
    unfold freq av
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Nat.cast_sum]
    congr 2
    simp only [seed_avoid]
    refine Eq.trans (show _ = (∑ u, if A u then (1 : ℕ) else 0) from ?_) ?_
    · simpa only [Nat.cast_id] using (Finset.sum_boole A Finset.univ (R := ℕ)).symm
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : A u
      · rw [if_pos hu, if_pos hu]
      · rw [if_neg hu, if_neg hu]
  change freq A = _
  rw [he, seedProjection 5 L h6 (fun v => (seedScore (seedVal v) : ℝ)), av,
    ← Nat.cast_sum, seedSix, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num

lemma seed_bound (L : ℕ) [NeZero L] (h6 : 6 ∣ L) :
    freq (fun u : Fin 9 → ZMod L => (∑ j : Fin 9, (u j).val) % 3 ≠ 0 ∧
      ∀ p ∈ ({7,11,13,37} : Finset ℕ), ¬ hit L p u) ≤ 482442 / 1000000 := by
  rw [seed_frequency L h6]
  norm_num

/-- When the period is coprime to m, averaging the m-shifts recovers
the unconditional frequency. -/
private lemma full_shift {Ω : Type} [AddCommGroup Ω] [Fintype Ω]
    (h m : ℕ) (hh : 1 < h) (hc : m.Coprime h)
    (f : Ω → ℝ) (hf : ∀ u v, f (u + h • v) = f u) (u : Ω) :
    shiftAvg m f u = av f := by
  have : NeZero h := ⟨by omega⟩
  let t := ((m : ZMod h)⁻¹).val
  have he : m * t % h = 1 % h := by
    apply (ZMod.natCast_eq_natCast_iff _ _ h).mp
    rw [Nat.cast_mul, Nat.cast_one, show (t : ZMod h) = (m : ZMod h)⁻¹ from
      ZMod.natCast_zmod_val _, ZMod.coe_mul_inv_eq_one m hc]
  rw [Nat.mod_eq_of_lt hh] at he
  have hmul : m*t = 1 + h * (m*t/h) := by rw [← he]; exact (Nat.mod_add_div _ _).symm
  have heq (x : Ω) : shiftAvg m f x = shiftAvg m f 0 := by
    have e := shift_period m f 0 (t • x)
    rw [zero_add, ← mul_smul, hmul, add_smul, one_smul, mul_smul] at e
    unfold shiftAvg at e ⊢
    simpa only [add_right_comm x (h • _), hf] using e
  rw [← av_shift m f, heq]
  rw [show shiftAvg m f = fun _ => shiftAvg m f 0 from funext heq, av_const]

private def singleScore (p s : ℕ) : ℕ := if s % p = 9 % p then 1 else 0

private lemma single_shift (p m n L : ℕ) [NeZero L] (hL : m+1 ∣ L)
    (hp : (10 : ZMod p)^(m+1) = 1) (hm : 1 < m+1) (hc : n.Coprime (m+1))
    (hf : ∀ u v, indic (hit L p) (u + (m+1) • v) = indic (hit L p) u) (u) :
    shiftAvg n (indic (hit L p)) u = seedCount (singleScore p) m 9 0 / ((m+1:ℕ):ℝ)^9 := by
  rw [full_shift _ _ hm hc _ hf]
  have he (w : Fin 9 → ZMod L) :
      indic (hit L p) w = (singleScore p (seedVal (seedReduce m L w)) : ℝ) := by
    simp only [indic, singleScore, seed_mod m hp L w, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hs := (seedStep_sum (singleScore p) m 9 0).symm.trans
    (seedStep_count (singleScore p) m 9 0)
  simp only [zero_add] at hs
  rw [funext he]
  rw [seedProjection m L hL (fun v => (singleScore p (seedVal v) : ℝ)), av, ← Nat.cast_sum,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  exact congrArg (fun n : ℕ => (n:ℝ) / ((m+1:ℕ):ℝ)^9) hs

set_option maxHeartbeats 8000000 in
lemma shift_41 (L n : ℕ) [NeZero L] (hL : 5 ∣ L) (hc : n.Coprime 5)
    (hf : ∀ u v, indic (hit L 41) (u + (5:ℕ) • v) = indic (hit L 41) u) (u) :
    shiftAvg n (indic (hit L 41)) u = 47275 / 1953125 := by
  rw [single_shift 41 4 n L hL (by decide) (by decide) hc hf,
      show seedCount (singleScore 41) 4 9 0 = 47275 by decide +kernel]
  norm_num

set_option maxHeartbeats 16000000 in
lemma shift_239 (L n : ℕ) [NeZero L] (hL : 7 ∣ L) (hc : n.Coprime 7)
    (hf : ∀ u v, indic (hit L 239) (u + (7:ℕ) • v) = indic (hit L 239) u) (u) :
    shiftAvg n (indic (hit L 239)) u = 187405 / 40353607 := by
  rw [single_shift 239 6 n L hL (by decide) (by decide) hc hf,
      show seedCount (singleScore 239) 6 9 0 = 187405 by decide +kernel]
  norm_num

end DigitSieve

namespace DigitSieve

lemma period_good (p : ℕ) (hp : 5 < p ∧ p.Prime) :
    0 < period p ∧ period p ∣ p-1 := by
  let : Fact p.Prime := ⟨hp.2⟩
  have h5 := hp.1
  have hn (a : ℕ) (ha : 0 < a) (hlt : a < p) : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha hlt
  have hu : (10 : ZMod p) ≠ 0 := by
    rw [show (10 : ZMod p) = 2*5 by norm_num]
    apply mul_ne_zero
    · simpa using hn 2 (by decide) (by omega)
    · simpa using hn 5 (by decide) h5
  have hd : period p ∣ p-1 := orderOf_dvd_iff_pow_eq_one.mpr
    (ZMod.pow_card_sub_one_eq_one hu)
  exact ⟨Nat.pos_of_dvd_of_pos hd (by omega), hd⟩

variable {L : ℕ} [NeZero L]

lemma noise_bound (sharp : Strengthened) (p m k : ℕ) (hp : 5 < p ∧ p.Prime) (hL : period p ∣ L)
    (hm : 0 < m) (he : k = period p / Nat.gcd (period p) m) :
    av (fun u => (shiftAvg m (indic (hit L p)) u - 1/(p:ℝ))^2) ≤
      noise p (period p) k ^ 2 := by
  have hf : ∀ u v, indic (hit L p) (u + period p • v) = indic (hit L p) u :=
    (base_estimate sharp L p m (period p) hp.1 hp.2 rfl hL hm).1
  unfold noise
  split
  · next h =>
      obtain ⟨rfl,hp5,rfl⟩ := h
      rw [hp5] at he hf hL
      have hc : m.Coprime 5 := Nat.Coprime.symm
        (Nat.coprime_iff_gcd_eq_one.mpr ((Nat.div_eq_self.mp he.symm).resolve_left (by decide)))
      simp_rw [shift_41 L m hL hc hf, av_const, Real.sq_sqrt (sq_nonneg _), Nat.cast_ofNat, le_refl]
  split
  · next h =>
      obtain ⟨rfl,hp7,rfl⟩ := h
      rw [hp7] at he hf hL
      have hc : m.Coprime 7 := Nat.Coprime.symm
        (Nat.coprime_iff_gcd_eq_one.mpr ((Nat.div_eq_self.mp he.symm).resolve_left (by decide)))
      simp_rw [shift_239 L m hL hc hf, av_const, Real.sq_sqrt (sq_nonneg _), Nat.cast_ofNat, le_refl]
  have h := (base_estimate sharp L p m (period p) hp.1 hp.2 rfl hL hm).2
  have hnn : 0 ≤ varianceCap p (period p) (period p / Nat.gcd (period p) m) := by
    refine le_trans ?_ h
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  rw [he, Real.sq_sqrt hnn]
  exact h

lemma marginal_bound (sharp : Strengthened) (p : ℕ) (hp : 5 < p ∧ p.Prime) (hL : period p ∣ L) :
    freq (hit L p) ≤ upperHit p := by
  exact freq_upper (hit L p) 1 _ _ (Real.sqrt_nonneg _)
    (noise_bound sharp p 1 (period p) hp hL (by decide) (by simp))

lemma joint_bound (sharp : Strengthened) (p q : ℕ) (hp : 5 < p ∧ p.Prime) (hq : 5 < q ∧ q.Prime)
    (hlp : period p ∣ L) (hlq : period q ∣ L) :
    freq (fun u => hit L p u ∧ hit L q u) ≤ charge p q := by
  have hn := (period_good p hp).1
  have hm := (period_good q hq).1
  have he := (base_estimate sharp L p 1 (period p) hp.1 hp.2 rfl hlp (by decide)).1
  have hf := (base_estimate sharp L q 1 (period q) hq.1 hq.2 rfl hlq (by decide)).1
  have hv := noise_bound sharp q (period p) _ hq hlq hn rfl
  rw [Nat.gcd_comm (period q) (period p)] at hv
  exact pair_upper (hit L p) (hit L q) (period p) (period q) _ _ _ _ _ _
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (marginal_bound sharp p hp hlp)
    (marginal_bound sharp q hq hlq) he hf
    (noise_bound sharp p (period q) _ hp hlp hm rfl) hv

/-- One pass of the sieve, with all primes sharing the newly exposed factor
handled simultaneously. Only an upper bound P for the previous survival
probability is needed. -/
theorem move_bound (sharp : Strengthened) (S : Finset ℕ) (A : (Fin 9 → ZMod L) → Prop) (m : ℕ)
    (P : ℝ) (k : ℕ → ℕ) (hP : freq A ≤ P) (hm : 0 < m)
    (hA : ∀ u v, indic A (u + m • v) = indic A u)
    (hs : ∀ p ∈ S, 5 < p ∧ p.Prime) (hL : ∀ p ∈ S, period p ∣ L)
    (hk : ∀ p ∈ S, 0 < k p ∧ k p ∣ period p / Nat.gcd (period p) m)
    (hh : ∑ p ∈ S, 1 / (p : ℝ) ≤ 1) :
    freq (fun u => A u ∧ ∀ p ∈ S, ¬ hit L p u) ≤ moved S P k := by
  have h1 : freq A * (∑ p ∈ S, 1 / (p:ℝ)) -
      Real.sqrt (freq A) * (∑ p ∈ S, noise p (period p) (k p)) ≤
      ∑ p ∈ S, freq (fun u => A u ∧ hit L p u) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    let n := period p / Nat.gcd (period p) m
    let t := n / k p
    have hn : 0 < n := Nat.div_pos
      (Nat.le_of_dvd (period_good p (hs p hp)).1 (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_right _ hm)
    obtain ⟨hkp, hd⟩ := hk p hp
    have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hn hd) hkp
    have mt := Nat.mul_pos hm ht
    have he : k p = period p / Nat.gcd (period p) (m*t) := by
      unfold period
      rw [← orderOf_pow' _ mt.ne', pow_mul, orderOf_pow' _ ht.ne', orderOf_pow' _ hm.ne']
      change k p = n / n.gcd t
      rw [Nat.gcd_eq_right (show t ∣ n from Nat.div_dvd_of_dvd hd)]
      exact (Nat.div_div_self hd hn.ne').symm
    apply prior_lower A (hit L p) (m*t) _ _ (Real.sqrt_nonneg _)
    · intro u v
      rw [mul_smul, hA]
    exact noise_bound sharp p _ _ (hs p hp) (hL p hp) mt he
  apply newbound _ (by unfold freq; positivity) hP
    (Finset.sum_nonneg (fun p _ => Real.sqrt_nonneg _)) hh
  apply (bonf A (hit L) S).trans
  apply add_le_add (sub_le_sub_left h1 _)
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
  have hq' := (Finset.mem_filter.mp hq).1
  exact joint_bound sharp p q (hs p hp) (hs q hq') (hL p hp) (hL q hq')

end DigitSieve

namespace DigitSieve

def avoided (L : ℕ) (s : Finset ℕ) (u : Fin 9 → ZMod L) : Prop :=
  (∑ j : Fin 9, (u j).val) % 3 ≠ 0 ∧ ∀ p ∈ s, ¬ hit L p u

/-- Shifting by a common multiple of the old periods preserves every
old test, including the digit sum test modulo three. -/
lemma avoided_invariant (sharp : Strengthened) (L m : ℕ) [NeZero L] (s : Finset ℕ)
    (h6 : 6 ∣ L) (hm6 : 6 ∣ m) (hs : ∀ p ∈ s, 5 < p ∧ p.Prime)
    (hL : ∀ p ∈ s, period p ∣ L) (hm : ∀ p ∈ s, period p ∣ m) :
    ∀ u v, indic (avoided L s) (u + m • v) = indic (avoided L s) u := by
  classical
  intro u v
  have h3 : 3 ∣ L := dvd_trans (by decide : 3 ∣ 6) h6
  have hm3 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 6) hm6
  have hval (j : Fin 9) : ((u + m • v) j).val % 3 = (u j).val % 3 := by
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ZMod.val_add, Nat.mod_mod_of_dvd _ h3,
      ZMod.val_mul, ZMod.val_natCast, Nat.add_mod, Nat.mod_mod_of_dvd _ h3,
      Nat.mul_mod, Nat.mod_mod_of_dvd _ h3, Nat.mod_eq_zero_of_dvd hm3]
    simp
  have hsum : (∑ j : Fin 9, ((u + m • v) j).val) % 3 = (∑ j : Fin 9, (u j).val) % 3 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod _ 3 (fun j => (u j).val)]
    simp_rw [hval]
  have hp (p : ℕ) (hps : p ∈ s) : hit L p (u + m • v) ↔ hit L p u := by
    obtain ⟨k, hk⟩ := hm p hps
    have h := (base_estimate sharp L p 1 (period p) (hs p hps).1 (hs p hps).2 rfl
      (hL p hps) (by decide)).1 u (k • v)
    rw [hk, mul_nsmul']
    by_cases h₂ : hit L p u <;> simpa [h₂] using h
  have he : avoided L s (u + m • v) ↔ avoided L s u := by
    unfold avoided
    rw [hsum]
    exact and_congr_right fun _ => forall_congr' fun p =>
      forall_congr' fun hps => not_congr (hp p hps)
  simp only [indic, he]

end DigitSieve

namespace DigitSieve

/-- Replacing the initial period 6 by a multiple m can remove only
factors of m / 6 from the remaining period. -/
private lemma remaining_period_dvd (h m : ℕ) (hh : 0 < h) (hm6 : 6 ∣ m) :
    h / Nat.gcd h 6 ∣ (m / 6) * (h / Nat.gcd h m) := by
  have hd : Nat.gcd h m ∣ Nat.gcd h 6 * (m / 6) := by
    rw [← Nat.gcd_mul_right, Nat.mul_div_cancel' hm6]
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left h m) (Nat.dvd_mul_right _ _))
      (Nat.gcd_dvd_right h m)
  apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left h 6) (Nat.gcd_pos_of_pos_left 6 hh)).mpr
  rw [← Nat.mul_assoc]
  have he := Nat.mul_dvd_mul_right hd (h / Nat.gcd h m)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left h m)] at he

/-- An unexposed prime power survives division by the common period. -/
lemma fresh_divisor_dvd (r h k m : ℕ) (hr : r.Prime) (hh : 0 < h)
    (hm6 : 6 ∣ m) (hn : ¬ r ∣ m / 6) (hk : k ∣ h / Nat.gcd h 6)
    (hkpow : ∃ a : ℕ, k = r^a) : k ∣ h / Nat.gcd h m := by
  obtain ⟨a, rfl⟩ := hkpow
  exact ((hr.coprime_iff_not_dvd.mpr hn).pow_left a).dvd_of_dvd_mul_left
    (Nat.dvd_trans hk (remaining_period_dvd h m hh hm6))

lemma fresh_divisor (r h k m : ℕ) (hr : r.Prime) (hh : 0 < h) (hm : 0 < m)
    (hm6 : 6 ∣ m) (hn : ¬ r ∣ m / 6) (hk : k ∣ h / Nat.gcd h 6)
    (hkpow : ∃ a : ℕ, k = r^a) : k ≤ h / Nat.gcd h m := by
  have hp : 0 < h / Nat.gcd h m := Nat.div_pos
    (Nat.le_of_dvd hh (Nat.gcd_dvd_left h m)) (Nat.gcd_pos_of_pos_right h hm)
  exact Nat.le_of_dvd hp (fresh_divisor_dvd r h k m hr hh hm6 hn hk hkpow)

end DigitSieve

namespace DigitSieve

/-- Full powers of small primes are absorbed by a sufficiently high power
of the factorial immediately below the next prime. -/
private lemma smooth_divides (r N h : ℕ) (hh : 0 < h) (he : h ≤ N)
    (hs : ∀ q, Nat.Prime q → q ∣ h → q < r) :
    h ∣ (r - 1).factorial ^ N := by
  induction N generalizing h with
  | zero => omega
  | succ N ih =>
    by_cases h1 : h = 1
    · rw [h1]; exact Nat.one_dvd _
    have hp := Nat.minFac_prime h1
    have hd := Nat.minFac_dvd h
    have hle := hs _ hp hd
    have hlt := Nat.div_lt_self hh hp.one_lt
    have he' := Nat.div_pos (Nat.le_of_dvd hh hd) hp.pos
    have hi := ih (h / h.minFac) he' (by omega)
      (fun q hq hqd => hs q hq (Nat.dvd_trans hqd (Nat.div_dvd_of_dvd hd)))
    have hmul := Nat.mul_dvd_mul hi (Nat.dvd_factorial hp.pos
      (show h.minFac ≤ r - 1 by omega))
    rwa [Nat.div_mul_cancel hd, ← Nat.pow_succ] at hmul

lemma smooth_period (r N h : ℕ) (hh : 0 < h) (he : h ≤ N)
    (hs : ∀ q, Nat.Prime q → q ∣ h / Nat.gcd h 6 → q < r) :
    h ∣ 6 * (r - 1).factorial ^ N := by
  have hd := Nat.gcd_dvd_left h 6
  have hg := Nat.div_pos (Nat.le_of_dvd hh hd) (Nat.gcd_pos_of_pos_left 6 hh)
  have hmul := Nat.mul_dvd_mul (Nat.gcd_dvd_right h 6)
    (smooth_divides r N _ hg ((Nat.div_le_self h _).trans he) hs)
  rwa [Nat.mul_div_cancel' hd] at hmul

lemma smooth_fresh (r N : ℕ) (hr : r.Prime) :
    ¬ r ∣ (6 * (r - 1).factorial ^ N) / 6 := by
  rw [Nat.mul_div_cancel_left _ (by decide)]
  intro hd
  have he := hr.dvd_factorial.mp (hr.dvd_of_dvd_pow hd)
  have := hr.pos
  omega

end DigitSieve

namespace DigitSieve

/-- A large certified order proves primality as well. The unit checks
make the order persist on reduction modulo the smallest prime divisor. -/
lemma prime_order {p h : ℕ} (hp : 5 < p) (hp2 : p ≤ h^2)
    (hone : (10 : ZMod p)^h = 1)
    (hunit : ∀ q ∈ h.primeFactors, IsUnit ((10 : ZMod p)^(h/q)-1)) :
    p.Prime ∧ period p = h := by
  have hh : 0 < h := by
    by_contra! hn
    rw [show h = 0 by omega] at hp2
    norm_num at hp2
    omega
  have hd (d : ℕ) (hdp : d ∣ p) (hd1 : 1 < d) :
      orderOf (10 : ZMod d) = h := by
    let : Fact (1 < d) := ⟨hd1⟩
    let φ := ZMod.castHom hdp (ZMod d)
    have hφ : φ 10 = 10 := map_ofNat _ _
    apply orderOf_eq_of_pow_and_pow_div_prime hh
    · simpa only [map_pow, hφ, map_one] using congrArg φ hone
    · intro q hq hqd he
      have hu := (hunit q (hq.mem_primeFactors hqd hh.ne')).map φ
      rw [map_sub, map_pow, hφ, map_one, he, sub_self] at hu
      exact hu.ne_zero rfl
  refine ⟨?_, hd p dvd_rfl (by omega)⟩
  by_contra hn
  have hdprime := Nat.minFac_prime (show p ≠ 1 by omega)
  let : Fact p.minFac.Prime := ⟨hdprime⟩
  have he := hd p.minFac p.minFac_dvd hdprime.one_lt
  have hu : IsUnit (10 : ZMod p.minFac) :=
    IsUnit.of_pow_eq_one (by rw [← he, pow_orderOf_eq_one]) hh.ne'
  obtain ⟨u, hu⟩ := hu
  have hl : orderOf u ≤ Fintype.card (ZMod p.minFac)ˣ := orderOf_le_card_univ
  rw [← orderOf_units, hu, he, Fintype.card_units, ZMod.card] at hl
  have hlt : h < p.minFac := by have := hdprime.one_lt; omega
  exact (not_lt_of_ge ((Nat.minFac_sq_le_self (by omega) hn).trans hp2))
    (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0))

/-- Binary modular exponentiation. Only the given number of low bits of
the exponent are used. -/
def tenPowMod (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | b + 1, n =>
    if n = 0 then 1 else
      let x := tenPowMod p b (n / 2)
      (x * x * (if n % 2 = 0 then 1 else 10)) % p

lemma tenPowMod_eq (p b n : ℕ) (hn : n < 2^b) :
    (tenPowMod p b n : ZMod p) = (10 : ZMod p)^n := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [show n = 0 by omega, tenPowMod, Nat.cast_one, pow_zero]
  | succ b ih =>
    rw [pow_succ] at hn
    have hhalf : n / 2 < 2^b := by omega
    rw [tenPowMod]
    by_cases hz : n = 0
    · simp [hz]
    rw [if_neg hz, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ hhalf, ← pow_add]
    by_cases he : n % 2 = 0
    · rw [if_pos he, Nat.cast_one, mul_one, show n/2+n/2 = n by omega]
    · rw [if_neg he, show ((10:ℕ) : ZMod p) = 10 by norm_num, ← pow_succ,
        show n/2+n/2+1 = n by omega]

/-- A certificate may supply any list containing all prime factors of h. -/
def orderWitness (p h bits : ℕ) (qs : List ℕ) : Bool :=
  decide (5 < p) && decide (p ≤ h^2) && decide (h < 2^bits) &&
    (tenPowMod p bits h == 1) &&
    qs.all (fun q => Nat.gcd (tenPowMod p bits (h/q) + p - 1) p == 1)

theorem orderWitness_sound {p h bits : ℕ} {qs : List ℕ}
    (hqs : ∀ q ∈ h.primeFactors, q ∈ qs)
    (hw : orderWitness p h bits qs = true) : p.Prime ∧ period p = h := by
  simp only [orderWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨hp,hp2⟩,hb⟩,hone⟩,hgcd⟩ := hw
  apply prime_order hp hp2
  · rw [← tenPowMod_eq p bits h hb, hone, Nat.cast_one]
  · intro q hq
    have hu := (ZMod.isUnit_iff_coprime (tenPowMod p bits (h/q) + p - 1) p).mpr
      (hgcd q (hqs q hq))
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one,
      tenPowMod_eq p bits (h/q) ((Nat.div_le_self h q).trans_lt hb)] at hu
    exact hu

/-- When no factorization is supplied, use the list computed by Mathlib. -/
def orderCheck (p h bits : ℕ) : Bool :=
  orderWitness p h bits h.primeFactorsList.dedup

theorem orderCheck_sound {p h bits : ℕ} (hw : orderCheck p h bits = true) :
    p.Prime ∧ period p = h :=
  orderWitness_sound (qs := h.primeFactorsList.dedup)
    (fun _ hq => List.mem_dedup.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq)) hw

end DigitSieve

namespace DigitSieve

structure Row where
  p : ℕ
  h : ℕ
  k : ℕ
  deriving Inhabited, Repr

/-- Validate an order witness and its block data. Remove the known prime
r before trial division, then share the factor list between both tests. -/
def rowOK (r : ℕ) (x : Row) : Bool :=
  let h' := x.h / Nat.gcd x.h 6
  let qs := (r :: (x.h / r).primeFactorsList).dedup
  decide (5 < x.p) && decide (0 < x.h) && decide (r ∣ x.h) &&
    decide (0 < x.k) && decide (x.k ∣ h') && (decide (x.k = r) || decide (x.k ∣ r^27)) &&
    qs.all (fun q => decide (q ∣ h' → q ≤ r)) &&
    orderWitness x.p x.h 27 qs

theorem rowOK_sound (r : ℕ) (x : Row) (hr : r.Prime) (hw : rowOK r x = true) :
    (5 < x.p ∧ x.p.Prime) ∧ period x.p = x.h ∧ 0 < x.h ∧ r ∣ x.h ∧
    0 < x.k ∧ x.k ∣ x.h / Nat.gcd x.h 6 ∧ (∃ a : ℕ, x.k = r^a) ∧
    (∀ q : ℕ, q.Prime → q ∣ x.h / Nat.gcd x.h 6 → q ≤ r) := by
  simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, hh⟩, hd⟩, hk⟩, hkd⟩, hpow⟩, hmax⟩, ho⟩ := hw
  have hqs (q : ℕ) (hq : q ∈ x.h.primeFactors) :
      q ∈ (r :: (x.h / r).primeFactorsList).dedup := by
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    apply List.mem_dedup.mpr
    apply List.mem_cons.mpr
    have hm : q ∣ r * (x.h / r) := by rwa [Nat.mul_div_cancel' hd]
    rcases hqp.dvd_mul.mp hm with hqr | hqc
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp hr).mp hqr)
    · have hp := Nat.div_pos (Nat.le_of_dvd hh hd) hr.pos
      exact Or.inr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp
        (hqp.mem_primeFactors hqc hp.ne'))
  obtain ⟨hprime, horder⟩ := orderWitness_sound hqs ho
  have hkpow : ∃ a : ℕ, x.k = r^a := by
    rcases hpow with he | he
    · exact ⟨1, by rw [pow_one, he]⟩
    · obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hr).mp he
      exact ⟨a, ha⟩
  refine ⟨⟨hp, hprime⟩, horder, hh, hd, hk, hkd, hkpow, ?_⟩
  intro q hq hq'
  have hdq := hq'.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x.h 6))
  exact hmax q (hqs q (hq.mem_primeFactors hdq hh.ne')) hq'

end DigitSieve

namespace DigitSieve

/-- A composite n admits a prime divisor at most its square root. -/
lemma prime_via_gcd {n t : ℕ} (hn : 2 ≤ n) (ht : n ≤ t^2)
    (hg : Nat.gcd n t.factorial = 1) : n.Prime := by
  by_contra hc
  have hm := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.minFac_sq_le_self (by omega : 0 < n) hc).trans ht)
  have hd := Nat.dvd_gcd n.minFac_dvd (Nat.dvd_factorial (Nat.minFac_pos _) hm)
  rw [hg] at hd
  exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one hd

/-- Limiting intermediate operands to at most a few thousand bits takes
just two reductions after the leading base-128 digit group. -/
def fastPow10 (p h : ℕ) : ℕ :=
  let u := Nat.mod (Nat.pow 10 (Nat.div h 32768)) p
  let v := Nat.mod (Nat.mul (Nat.pow u 128) (Nat.pow 10 (Nat.mod (Nat.div h 256) 128))) p
  Nat.mod (Nat.mul (Nat.pow v 256) (Nat.pow 10 (Nat.mod h 256))) p

lemma fastPow10_eq (p h : ℕ) : (fastPow10 p h : ZMod p) = (10 : ZMod p)^h := by
  change (((((10^(h / 32768) % p)^128 * 10^(h / 256 % 128)) % p)^256 *
    10^(h % 256) % p : ℕ) : ZMod p) = _
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add]
  congr 1
  omega

def unitCheck (p h q : ℕ) : Bool :=
  Nat.beq (Nat.gcd (Nat.sub (Nat.add (fastPow10 p (Nat.div h q)) p) 1) p) 1

def tinyPrime (q : ℕ) : Bool :=
  bif Nat.ble q 9 then Nat.beq q 2 || Nat.beq q 3 || Nat.beq q 5 || Nat.beq q 7
  else bif Nat.ble q 100 then Nat.beq (Nat.gcd q 3628800) 1
  else Nat.ble q 10000 && Nat.beq (Nat.gcd q (Nat.factorial 100)) 1

def productOK (r p h t cs n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i z =>
    let q := Nat.mod (Nat.shiftRight cs (Nat.mul i 13)) 8192
    bif tinyPrime q && (Nat.ble q r || !(Nat.beq (Nat.mod t q) 0)) && unitCheck p h q
    then Nat.mul q z else 0) n

def flatOK (r p h k c : ℕ) : Bool :=
  let t := Nat.div h (Nat.gcd h 6)
  let z := productOK r p h t (Nat.div c 8) (Nat.mod c 8)
  Nat.ble 6 p && Nat.ble p (Nat.pow h 2) && Nat.beq (Nat.mod h r) 0 &&
    Nat.ble 1 k && Nat.beq (Nat.mod t k) 0 && Nat.beq (Nat.mod (Nat.pow r 27) k) 0 &&
    Nat.ble 1 z && Nat.beq (Nat.mod (Nat.pow (Nat.mul r z) 27) h) 0 &&
    Nat.beq (fastPow10 p h) 1 && unitCheck p h r

lemma tinyPrime_sound (q : ℕ) (hq : tinyPrime q = true) : q.Prime := by
  unfold tinyPrime at hq
  cases hs : Nat.ble q 9 with
  | true =>
    simp only [hs, cond_true, Bool.or_eq_true, Nat.beq_eq] at hq
    rcases hq with ((rfl|rfl)|rfl)|rfl <;> decide
  | false =>
    have hp : 9 < q := by
      by_contra! he
      have : Nat.ble q 9 = true := by rwa [Nat.ble_eq]
      simp [this] at hs
    rw [hs, cond_false] at hq
    cases hm : Nat.ble q 100 with
    | true =>
      rw [hm, cond_true, Nat.beq_eq] at hq
      rw [Nat.ble_eq] at hm
      apply prime_via_gcd (by omega) (show q ≤ 10^2 by omega)
      rw [show Nat.factorial 10 = 3628800 by decide]
      exact hq
    | false =>
      rw [hm, cond_false, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hq
      exact prime_via_gcd (by omega) (show q ≤ 100^2 by omega) hq.2

lemma productOK_sound (r p h t cs n : ℕ) (hz : 1 ≤ productOK r p h t cs n) :
    ∀ q : ℕ, q.Prime → q ∣ productOK r p h t cs n →
      (q ∣ t → q ≤ r) ∧ unitCheck p h q = true := by
  induction n with
  | zero =>
    intro q hq hd
    exact (hq.not_dvd_one hd).elim
  | succ n ih =>
    let a := Nat.mod (Nat.shiftRight cs (Nat.mul n 13)) 8192
    have he : productOK r p h t cs (n+1) =
      (bif tinyPrime a && (Nat.ble a r || !(Nat.beq (Nat.mod t a) 0)) && unitCheck p h a
       then a * productOK r p h t cs n else 0) := rfl
    rw [he] at hz ⊢
    cases hc : (tinyPrime a && (Nat.ble a r || !(Nat.beq (Nat.mod t a) 0)) &&
        unitCheck p h a) with
    | false =>
      rw [hc] at hz
      exact (Nat.not_succ_le_zero 0 hz).elim
    | true =>
      rw [hc] at hz
      have hn : 0 < productOK r p h t cs n := Nat.pos_of_mul_pos_left hz
      intro q hq hd
      rcases hq.dvd_mul.mp hd with hqa|hqd
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          Nat.ble_eq] at hc
        have hpa := tinyPrime_sound _ hc.1.1
        have hqa := (Nat.prime_dvd_prime_iff_eq hq hpa).mp hqa
        rw [hqa]
        refine ⟨?_, hc.2⟩
        intro hdiv
        have ht : Nat.beq (Nat.mod t a) 0 = true := by
          rw [Nat.beq_eq]
          exact Nat.dvd_iff_mod_eq_zero.mp hdiv
        exact hc.1.2.resolve_right (by simp [ht])
      · exact ih hn q hq hqd

lemma flatOK_sound (r p h k c : ℕ) (hr : r.Prime) (hw : flatOK r p h k c = true) :
    (5 < p ∧ p.Prime) ∧ period p = h ∧ 0 < h ∧ r ∣ h ∧
    0 < k ∧ k ∣ h / Nat.gcd h 6 ∧ (∃ a : ℕ, k = r^a) ∧
    (∀ q : ℕ, q.Prime → q ∣ h / Nat.gcd h 6 → q ≤ r) := by
  simp only [flatOK, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,hp2⟩,hrd⟩,hk⟩,hkd⟩,hkpow⟩,hz⟩,hzd⟩,hone⟩,hu⟩ := hw
  have hp2 : p ≤ h^2 := hp2
  have hh : 0 < h := by
    by_contra! hn
    rw [show h = 0 by omega] at hp2
    norm_num at hp2
    omega
  have hf (q : ℕ) (hq : q.Prime) (hd : q ∣ h) :
      (q ∣ h / Nat.gcd h 6 → q ≤ r) ∧ unitCheck p h q = true := by
    have hv := hq.dvd_of_dvd_pow (hd.trans (Nat.dvd_iff_mod_eq_zero.mpr hzd))
    rcases hq.dvd_mul.mp hv with hm|hm
    · rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp hm]
      exact ⟨fun _ => le_rfl, hu⟩
    exact productOK_sound _ _ _ _ _ _ hz q hq hm
  have pr : p.Prime ∧ period p = h := by
    apply prime_order (by omega) hp2
    · rw [← fastPow10_eq p h, hone, Nat.cast_one]
    · intro q hq
      obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hq
      have hq' := (hf q hp' hd').2
      simp only [unitCheck, Nat.beq_eq] at hq'
      have hu' := (ZMod.isUnit_iff_coprime (fastPow10 p (h/q) + p - 1) p).mpr hq'
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
        Nat.cast_one, fastPow10_eq] at hu'
      exact hu'
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hr).mp (Nat.dvd_iff_mod_eq_zero.mpr hkpow)
  refine ⟨⟨hp,pr.1⟩, pr.2, hh, Nat.dvd_iff_mod_eq_zero.mpr hrd, hk,
    Nat.dvd_iff_mod_eq_zero.mpr hkd, ⟨a,ha⟩, ?_⟩
  intro q hq hd
  exact (hf q hq (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left h 6)))).1 hd

def chooseFac (m : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod m 2) 0 then 2
  else bif Nat.beq (Nat.mod m 3) 0 then 3
  else bif Nat.beq (Nat.mod m 5) 0 then 5
  else bif Nat.beq (Nat.gcd m 1179172233123916494687858902931724807068585688262999247414329) 1 then m
  else bif Nat.beq (Nat.gcd m 18598027670889965365580513) 1
    then bif Nat.beq (Nat.gcd m 4599728105598973) 1
      then bif Nat.beq (Nat.gcd m 204917929) 1
        then bif Nat.beq (Nat.gcd m 19043) 1
          then bif Nat.beq (Nat.gcd m 149) 1
            then bif Nat.beq (Nat.gcd m 151) 1
              then 157
              else 151
            else 149
          else bif Nat.beq (Nat.gcd m 137) 1
            then 139
            else 137
        else bif Nat.beq (Nat.gcd m 12317) 1
          then bif Nat.beq (Nat.gcd m 127) 1
            then 131
            else 127
          else bif Nat.beq (Nat.gcd m 109) 1
            then 113
            else 109
      else bif Nat.beq (Nat.gcd m 42600829) 1
        then bif Nat.beq (Nat.gcd m 9797) 1
          then bif Nat.beq (Nat.gcd m 103) 1
            then 107
            else 103
          else bif Nat.beq (Nat.gcd m 97) 1
            then 101
            else 97
        else bif Nat.beq (Nat.gcd m 5767) 1
          then bif Nat.beq (Nat.gcd m 83) 1
            then 89
            else 83
          else bif Nat.beq (Nat.gcd m 73) 1
            then 79
            else 73
    else bif Nat.beq (Nat.gcd m 6685349671) 1
      then bif Nat.beq (Nat.gcd m 3065857) 1
        then bif Nat.beq (Nat.gcd m 3127) 1
          then bif Nat.beq (Nat.gcd m 61) 1
            then bif Nat.beq (Nat.gcd m 67) 1
              then 71
              else 67
            else 61
          else bif Nat.beq (Nat.gcd m 53) 1
            then 59
            else 53
        else bif Nat.beq (Nat.gcd m 1517) 1
          then bif Nat.beq (Nat.gcd m 43) 1
            then 47
            else 43
          else bif Nat.beq (Nat.gcd m 37) 1
            then 41
            else 37
      else bif Nat.beq (Nat.gcd m 17017) 1
        then bif Nat.beq (Nat.gcd m 437) 1
          then bif Nat.beq (Nat.gcd m 29) 1
            then 31
            else 29
          else bif Nat.beq (Nat.gcd m 19) 1
            then 23
            else 19
        else bif Nat.beq (Nat.gcd m 77) 1
          then bif Nat.beq (Nat.gcd m 13) 1
            then 17
            else 13
          else bif Nat.beq (Nat.gcd m 7) 1
            then 11
            else 7

private def factorCode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m =>
    bif Nat.ble m 1 then 0 else
    let q := chooseFac m
    let w := factorCode n (Nat.div m (Nat.gcd m (Nat.pow q 22)))
    Nat.add (Nat.mul (Nat.div w 8) 65536)
      (Nat.add (Nat.mul q 8) (Nat.add (Nat.mod w 8) 1))

def deriveCode (m : ℕ) : ℕ := factorCode 7 m

def turboOK (r : ℕ) (x : Row) : Bool :=
  (Nat.beq x.p 41 && Nat.beq r 5 && Nat.beq x.h 5 && Nat.beq x.k 5) ||
  (Nat.beq x.p 239 && Nat.beq r 7 && Nat.beq x.h 7 && Nat.beq x.k 7) ||
  flatOK r x.p x.h x.k (deriveCode (Nat.div x.h r))

set_option maxRecDepth 8192 in
lemma turboOK_sound (r : ℕ) (x : Row) (hr : r.Prime) (hw : turboOK r x = true) :
    (5 < x.p ∧ x.p.Prime) ∧ period x.p = x.h ∧ 0 < x.h ∧ r ∣ x.h ∧
    0 < x.k ∧ x.k ∣ x.h / Nat.gcd x.h 6 ∧ (∃ a : ℕ, x.k = r^a) ∧
    (∀ q : ℕ, q.Prime → q ∣ x.h / Nat.gcd x.h 6 → q ≤ r) :=
by
  obtain ⟨p,h,k⟩ := x
  simp only [turboOK, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hw
  rcases hw with (⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩|⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩)|hw
  · let : Fact (Nat.Prime 5) := ⟨hr⟩
    refine ⟨by decide +kernel, orderOf_eq_prime (by decide) (by decide), by decide, by decide,
      by decide, by decide, ⟨1, by decide⟩, ?_⟩
    exact fun q _ hq => Nat.le_of_dvd (by decide : 0 < 5) hq
  · let : Fact (Nat.Prime 7) := ⟨hr⟩
    refine ⟨by decide +kernel, orderOf_eq_prime (by decide) (by decide), by decide, by decide,
      by decide, by decide, ⟨1, by decide⟩, ?_⟩
    exact fun q _ hq => Nat.le_of_dvd (by decide : 0 < 7) hq
  exact flatOK_sound r p h k (deriveCode (Nat.div h r)) hr hw

def factorial2000 : ℕ := 0x1fb792495d7d27c55cad76f8bbb39983874f2b4eafc67912c7ed6e04a68d463b99f48052de468eb1a9347a53674de1d5d65ecb22bad7037bca0d315a4852d80ad55ffac3955318b96238e9a8e148474cd1700c403dec4aad2045eb9995fb4655f95570515f7b693410bd1d593ff6700fb4ac6aa0ba9c0ad07244ae228dd72cf7fca7865da0f0a55260515d39da1032ffb8c94ddf30f5663c7fa9e73c52d077419316055c251663b0e0650020b95ce1c141a35e5ed0bc0b64af31a0a05a2755e1aa227211154c53bf44408375074af60175f907a0f662e438092775793583546db2fa9e4ff1e280119f707120cfaa8a40e61129171d936b43a46d88c76e57c76650d9d11924a5c4d16aa58a1f17c29e4e048192a6fe3f63df5f4304d0de93b099d736712506347b5256198ac60462babf3789aca1d3cbef1ea12ac576796b34a800c2e62350f6e73fafadeadc76fe6280a0be0d42062b4ea4816d567c1023b5cea5fc85da89e7ed22ae161a50e2056187e8b44838f71c293da7b02cad16553852a4a21c1bd0ea74267060aa0b2f8e427a12f3367244250143f3765a422ef6351a069c1a4b83274f592f93c6d3d592d6f54f363ac63f79e97a8f84c5792267ab03f129ad13858434ef42a8a9bcf041ca3b8479568ff2504d405a77e74cb9bdc12da36a08fac2c8526dc69c1d6494bd464c52d4be19f5fb719ce6be3dcfe08985d5b52da5ec3a8bd1f8008db33c02c7bb9b662cb26e133e3fe1e6463a4662c70b582c3bc421c876b61ec5446ede4ba29f65bc1c54e4783a9343033eb85b1bd59db8d3147b76eca81fe3dc3c9fa706f786ff50940b04ec6b41f04821cc55b0c499966d0c023aa196a80092a67d2883c8517908260a987c4ae44793a9d5d15517cdd5898122552cda6f23a2c403e2bcf82f93780b0e588acc033e54c5b61b911f5ea8c60edcc651224d03987444f6b7a6e70764eb8be13e2adb79ebe18a694c258658dfdd04b234cf63ea98d64fa44f7d8156bfe36b1813d6730275e9359a4966867d9f2b554c07d7aaed13a57cbe6710526b54af3e7c9d17c908595600fe69000d60c34f6f950abbf74ffb53a63e8507bcd58c656614ab5189450f8ecbc22da68a18f36880515b62ecac40760206d2676508ba3d688d315102cd383729e5267a889f9a39e5b806f30253340fb7d226983ce78c3c9a8f2b5965f8f77359affdb8476d6a8ce1ba8fe1229aed7034b11832d6d13ac9106fa24a803d5d020626882949330bda4dbeab4642f2fbb5b1a4373a1e58e06fa997da5a88b80aa8223ff2cafce63e157edc1d1b894dd130736c36a2947d568bd1c7b9e9ef79fcb8875121e8cd6d870a6570d9baed2ccc0ef45b5157deb0d21af10ff4d4446576df8e8d307ef5ebbcd16a948eeb3f816d544504ce05beb590db2759042187d957c42852931c709d19671e2c3b974d708376881a983d41eedcc9c70be3cb3e058b098bae5bbf26eff502aa686df684256801684d20fc7f47a388a55ea3f1427f53c8a8ef795d6f9c5cb6534f02156caa90c072ba9325944f47116ff7a90aa7eb8ba2f5430fb9acfd8186758729589defb9ce90b4370e87947f140d6902371a98a9db8f0b5f13ddb328e314d8f6b2713fd43d8bc1daf4b2c1b1d31f8d7afb7ac8c17136bede40933d34dd0d62a405d790c9e6b1da2c79d634efa261d0f84c7bd2678a4384c432d702bd029c4e47da12d0d0fc3d70f6018c1e1fdc343b1ac77cb58a76c4d41534d12a0f3bfdaa0560b15f071e9ba1beab29b488f2912fcbdb199a72818f4f7d7b14a0f28022a9d0f4f909ebcf2dbb7697726c82ffcf6e23b8f500dd2ab5d720c5123b94e80d47628ffcb867b96692b3231880789a346b2a7eab0d13b0b2e1640f0aed33d227616c84594c228fc4c7665cc8501b096e077a44cebe1d845df713c7b0e6e8b1a01427b41d9ef907ad2df7dc1fbf2ef7307066abe4f5f23641404a4bd06dd15132b55a875451e43036d16a6265c10018c399a1e24338f2ddbcca31323037e89de2fe0789073a900b0d2de035a99f01eb9a698484a1ee41ecc38be06503ccbd06434af34946285b3ea25336ee596f7ad9d609e3a56330d95d49a9828e81e3c359da67ac1ecc908f5996ac82dc6fb6a6547c3cf060f2cfec3311536418ec7b276efb74996a89f2a2ebb736bbf195486a57d0590a74855b88b39b9e2287a6a8ec3fc4c314b7257aeb8d0093838ad6b7395203c9d85ba80ef4ec6a9e356829cc227073499461b44b06bb066cbda88b171e7f34ba08f32f16cb6b3c68a7b8f8a10a3d50fa89200068e793f883d456a4a47cf451b113c25ba6d439b16f2481df99db0dd91aa4354465ec4e5ded5f80c6eab2cb630054a362445ad82c72e1c48754ca0b1b93066a2f67a34cb950d43c1d1867d3322b3dadfc6a2f4238bbcbdf04b2300cd2bde39026ed0e49b3526028546b471548613e5ab05620308db0b98a887c0a95ba3f255e8eddc0005ce17e6ed230898a5d4666518682e0de92ccef3f87eef3b17d507fa61eaf085ebb4b07aa7f5d16ce1f9ae52d6e3398969e86ad5ead8ee89d496a675303c87b18b36359175b8fb341e864d572ba8e6252cea935f313c6a4bf20183ced80b461fff8bd45ffef2945644977bbcf85d10dbee0532cbaf6e41b0d43de28078fc50d7f03bdcce0227b6d2f48fa0dc285e6d4ad37cdc1bdbc96264e6252ae6d5131978cf100458f6e8e3170040ea401e790fa6ec58438599fb65b78459e14e4516bdc9504e41fd169ff6a958522e02e03ded0f6b815828c7c39a8876ec0451ea342d251164aac93311559acc2c8ed3e326075483d73471d694464741859c896af55f043454499bbf9185a3d0e04b48703060feaa5d61b28b0ea3079c0d777057f75747ce998ba512587c6d928b1a489ff99c0e5614fe0f5e4092fa79701d9c3fc24c0bc05b790da88d89bdaec6c9708d369a6a06edd00aca8db2fc6840ddd760f4c75d8227ccafb97180bbcb288e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 10000 in
private lemma factorial2000_eq : factorial2000 = Nat.factorial 2000 := by decide +kernel

def fastPrime (r : ℕ) : Bool :=
  bif Nat.ble r 10000 then tinyPrime r
  else Nat.ble r 4000000 && Nat.beq (Nat.gcd r factorial2000) 1

lemma fastPrime_sound {r : ℕ} (hr : fastPrime r = true) : r.Prime := by
  unfold fastPrime at hr
  cases he : Nat.ble r 10000 with
  | true =>
    rw [he, cond_true] at hr
    exact tinyPrime_sound r hr
  | false =>
    have hpos : 2 ≤ r := by
      by_contra! hn
      have hh : Nat.ble r 10000 = true := by rw [Nat.ble_eq]; omega
      simp [hh] at he
    rw [he, cond_false, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, factorial2000_eq] at hr
    exact prime_via_gcd hpos (show r ≤ 2000^2 by omega) hr.2

/-- This filter only skips candidates. The final verifier checks all
accepted rows independently of the filter and the factor search. -/
def smoothU (r u : ℕ) : Bool :=
  bif Nat.ble u r then true
  else bif Nat.ble r 127 then
    let t := Nat.mod (Nat.shiftRight 0x2bf2f5f313b1784cac2b5cf9532aa6cfa27dfc0f200000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000058971a1a5c1b26e726a401f6937c462b9c3460e00000000000c8b33456e751e6dc181b3405d60e36c1f2dee00000000000c8b33456e751e6dc181b3405d60e36c1f2dee00000000000c8b33456e751e6dc181b3405d60e36c1f2dee00000000000c8b33456e751e6dc181b3405d60e36c1f2dee0000000000001d75e6cd57f93bb8f7cba04c033ccd527ce60000000000001d75e6cd57f93bb8f7cba04c033ccd527ce600000000000000467c2cfc0981c1216b2c9043055a71383200000000000000467c2cfc0981c1216b2c9043055a71383200000000000000467c2cfc0981c1216b2c9043055a71383200000000000000467c2cfc0981c1216b2c9043055a7138320000000000000000af2fa8f8a2d02a93ae69c9f8987d5efe0000000000000000af2fa8f8a2d02a93ae69c9f8987d5efe000000000000000001bc0946e5bb173bc25c4b8131ab1026000000000000000001bc0946e5bb173bc25c4b8131ab1026000000000000000001bc0946e5bb173bc25c4b8131ab1026000000000000000001bc0946e5bb173bc25c4b8131ab10260000000000000000000493e3b3316f15babef8dc622959e60000000000000000000493e3b3316f15babef8dc622959e60000000000000000000493e3b3316f15babef8dc622959e60000000000000000000493e3b3316f15babef8dc622959e60000000000000000000493e3b3316f15babef8dc622959e60000000000000000000493e3b3316f15babef8dc622959e60000000000000000000493e3b3316f15babef8dc622959e60000000000000000000493e3b3316f15babef8dc622959e6000000000000000000000d2ad3fdadd5191c088c8b2b9c56000000000000000000000d2ad3fdadd5191c088c8b2b9c56000000000000000000000d2ad3fdadd5191c088c8b2b9c56000000000000000000000d2ad3fdadd5191c088c8b2b9c56000000000000000000000d2ad3fdadd5191c088c8b2b9c56000000000000000000000d2ad3fdadd5191c088c8b2b9c560000000000000000000000289cc55e9fde5ff3c401ad3f920000000000000000000000289cc55e9fde5ff3c401ad3f920000000000000000000000289cc55e9fde5ff3c401ad3f920000000000000000000000289cc55e9fde5ff3c401ad3f92000000000000000000000000839acd59846f644d034300ce000000000000000000000000839acd59846f644d034300ce000000000000000000000000839acd59846f644d034300ce000000000000000000000000839acd59846f644d034300ce000000000000000000000000839acd59846f644d034300ce000000000000000000000000839acd59846f644d034300ce00000000000000000000000001cd849101d06e161897b65e00000000000000000000000001cd849101d06e161897b65e000000000000000000000000000680107702ef85b83bd3b2000000000000000000000000000680107702ef85b83bd3b2000000000000000000000000000680107702ef85b83bd3b2000000000000000000000000000680107702ef85b83bd3b2000000000000000000000000000018d63744d1e73fe25366000000000000000000000000000018d63744d1e73fe25366000000000000000000000000000018d63744d1e73fe25366000000000000000000000000000018d63744d1e73fe25366000000000000000000000000000018d63744d1e73fe25366000000000000000000000000000018d63744d1e73fe25366000000000000000000000000000000683ba8ff3e8b8a015e000000000000000000000000000000683ba8ff3e8b8a015e00000000000000000000000000000001c443f2f861d29c3a00000000000000000000000000000001c443f2f861d29c3a00000000000000000000000000000001c443f2f861d29c3a00000000000000000000000000000001c443f2f861d29c3a00000000000000000000000000000001c443f2f861d29c3a00000000000000000000000000000001c443f2f861d29c3a00000000000000000000000000000000088886ffdb34469200000000000000000000000000000000088886ffdb34469200000000000000000000000000000000088886ffdb34469200000000000000000000000000000000088886ffdb34469200000000000000000000000000000000088886ffdb34469200000000000000000000000000000000088886ffdb34469200000000000000000000000000000000002e7ab3bddafc0e00000000000000000000000000000000002e7ab3bddafc0e00000000000000000000000000000000002e7ab3bddafc0e00000000000000000000000000000000002e7ab3bddafc0e00000000000000000000000000000000000114b6c8e15f2a00000000000000000000000000000000000114b6c8e15f2a00000000000000000000000000000000000006bfc675e31a00000000000000000000000000000000000006bfc675e31a00000000000000000000000000000000000006bfc675e31a00000000000000000000000000000000000006bfc675e31a000000000000000000000000000000000000002eb2563692000000000000000000000000000000000000002eb2563692000000000000000000000000000000000000002eb2563692000000000000000000000000000000000000002eb2563692000000000000000000000000000000000000002eb2563692000000000000000000000000000000000000002eb25636920000000000000000000000000000000000000001819faf2e0000000000000000000000000000000000000001819faf2e00000000000000000000000000000000000000000d4c208600000000000000000000000000000000000000000d4c208600000000000000000000000000000000000000000d4c208600000000000000000000000000000000000000000d4c208600000000000000000000000000000000000000000d4c208600000000000000000000000000000000000000000d4c208600000000000000000000000000000000000000000094016a00000000000000000000000000000000000000000094016a00000000000000000000000000000000000000000094016a00000000000000000000000000000000000000000094016a00000000000000000000000000000000000000000007ca2e00000000000000000000000000000000000000000007ca2e00000000000000000000000000000000000000000000754e00000000000000000000000000000000000000000000754e00000000000000000000000000000000000000000000754e00000000000000000000000000000000000000000000754e0000000000000000000000000000000000000000000009060000000000000000000000000000000000000000000009060000000000000000000000000000000000000000000000d20000000000000000000000000000000000000000000000d20000000000000000000000000000000000000000000000d20000000000000000000000000000000000000000000000d200000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001 (Nat.mul r 192)) (Nat.pow 2 192)
    Nat.beq (Nat.mod (Nat.pow t 21) u) 0
  else Nat.ble (Nat.div u (Nat.gcd u (Nat.pow 4014476939333036189094441199026045136645885247730 21))) r

end DigitSieve

namespace DigitSieve

/-- Enumerate divisors by scanning only through the integer square root,
including the complementary divisor exactly when it exceeds that root. -/
def divList (n : ℕ) : List ℕ :=
  let ds := (List.range' 1 n.sqrt).filter fun d => n % d == 0
  ds ++ (ds.filter (fun d => n.sqrt < n / d)).map (fun d => n / d)

private lemma mem_low {n d : ℕ} :
    d ∈ ((List.range' 1 n.sqrt).filter fun z => n % z == 0) ↔
      0 < d ∧ d ≤ n.sqrt ∧ d ∣ n := by
  simp only [List.mem_filter, List.mem_range', one_mul, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    exact ⟨by omega, by omega, h⟩
  · rintro ⟨hp, hs, h⟩
    exact ⟨⟨d-1, by omega, by omega⟩, h⟩

lemma divList_eq (n : ℕ) : (divList n).toFinset = n.divisors := by
  ext d
  rw [List.mem_toFinset, Nat.mem_divisors]
  simp only [divList, List.mem_append, List.mem_map, mem_low]
  constructor
  · rintro (⟨hp, hs, hd⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨hd, (Nat.sqrt_pos.mp (hp.trans_le hs)).ne'⟩
    · obtain ⟨hp, hs, hd⟩ := mem_low.mp (List.mem_filter.mp ha).1
      exact ⟨Nat.div_dvd_of_dvd hd, (Nat.sqrt_pos.mp (hp.trans_le hs)).ne'⟩
  · rintro ⟨hd, hn⟩
    have hp := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
    by_cases hs : d ≤ n.sqrt
    · exact Or.inl ⟨hp, hs, hd⟩
    have he : n / (n / d) = d := Nat.div_div_self hd hn
    have hpos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) (Nat.pos_of_ne_zero hn)
    have hle : n / d ≤ n.sqrt := by
      apply Nat.le_sqrt.mpr
      have hlt := (Nat.div_lt_iff_lt_mul hp).mpr (Nat.sqrt_lt.mp (Nat.lt_of_not_ge hs))
      exact (Nat.mul_le_mul_left _ hlt.le).trans_eq (Nat.div_mul_cancel hd)
    right
    exact ⟨n/d, List.mem_filter.mpr
      ⟨mem_low.mpr ⟨hpos, hle, Nat.div_dvd_of_dvd hd⟩, decide_eq_true (by omega)⟩, he⟩

lemma divList_nodup (n : ℕ) : (divList n).Nodup := by
  let ds := (List.range' 1 n.sqrt).filter fun d => n % d == 0
  have hd : ds.Nodup := List.Nodup.filter _ (List.nodup_range' 1)
  apply List.nodup_append.mpr
  refine ⟨hd, List.Nodup.map_on ?_ (hd.filter _), ?_⟩
  · intro a ha b hb e
    obtain ⟨hpos, hle, had⟩ := mem_low.mp (List.mem_filter.mp ha).1
    have hbd := (mem_low.mp (List.mem_filter.mp hb).1).2.2
    have hn := (Nat.sqrt_pos.mp (hpos.trans_le hle)).ne'
    exact (Nat.div_div_self had hn).symm.trans
      ((congrArg (fun q => n / q) e).trans (Nat.div_div_self hbd hn))
  · intro a ha b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
    exact Nat.ne_of_lt ((mem_low.mp ha).2.1.trans_lt (of_decide_eq_true (List.mem_filter.mp hd).2))

end DigitSieve

namespace DigitSieve

/-- The divisors of q*m partition into divisors of m prime to q, and
q times arbitrary divisors of m. This remains true if q divides m. -/
private def extendDivs (q : ℕ) (ds : List ℕ) : List ℕ :=
  (ds.filter (fun d => !(Nat.beq (Nat.mod d q) 0))) ++ ds.map (Nat.mul q)

/-- A failed factor search only changes the enumeration method. -/
private def weaveDivs (q : ℕ) (ds : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun d _ z =>
    let rest := Nat.mul q d :: z
    bif Nat.beq (Nat.mod d q) 0 then rest else d :: rest) ds

private def fastDivAux (b n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) divList (fun _ f n =>
    bif Nat.beq n 1 then [1] else
    let q := chooseFac n
    bif tinyPrime q && Nat.beq (Nat.mod n q) 0
    then weaveDivs q (f (Nat.div n q))
    else divList n) b n

private lemma fastDivAux_succ (b n : ℕ) :
    fastDivAux (b+1) n =
      (bif Nat.beq n 1 then [1] else
       let q := chooseFac n
       bif tinyPrime q && Nat.beq (Nat.mod n q) 0
       then weaveDivs q (fastDivAux b (Nat.div n q))
       else divList n) := rfl

private lemma weaveDivs_perm (q : ℕ) (ds : List ℕ) :
    (weaveDivs q ds).Perm (extendDivs q ds) := by
  unfold extendDivs
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    change (bif Nat.beq (Nat.mod d q) 0 then q*d :: weaveDivs q ds
      else d :: q*d :: weaveDivs q ds).Perm _
    rw [List.filter_cons, List.map_cons]
    cases he : Nat.beq (Nat.mod d q) 0 with
    | true =>
      simp only [cond_true, Bool.not_true, Bool.false_eq_true, if_false]
      exact (ih.cons _).trans List.perm_middle.symm
    | false =>
      simp only [cond_false, Bool.not_false, if_true, List.cons_append]
      exact ((ih.cons _).trans List.perm_middle.symm).cons _

def fastDivList (n : ℕ) : List ℕ := fastDivAux 22 n

private lemma not_factor (q d : ℕ) :
    (!(Nat.beq (Nat.mod d q) 0)) = true ↔ ¬ q ∣ d := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, Nat.dvd_iff_mod_eq_zero]
  rfl

private lemma extendDivs_ok {q m : ℕ} {ds : List ℕ} (hq : q.Prime)
    (he : ds.toFinset = m.divisors) (hnd : ds.Nodup) :
    (extendDivs q ds).toFinset = (q*m).divisors ∧ (extendDivs q ds).Nodup := by
  have hm (d : ℕ) : d ∈ ds ↔ d ∣ m ∧ m ≠ 0 := by
    rw [← List.mem_toFinset, he, Nat.mem_divisors]
  constructor
  · ext d
    rw [List.mem_toFinset, extendDivs, List.mem_append, List.mem_filter, List.mem_map,
      not_factor, Nat.mem_divisors]
    constructor
    · rintro (⟨hd, _⟩|⟨a,ha,rfl⟩)
      · obtain ⟨h,h'⟩ := (hm d).mp hd
        exact ⟨h.trans (Nat.dvd_mul_left _ _), Nat.mul_ne_zero hq.ne_zero h'⟩
      · obtain ⟨h,h'⟩ := (hm a).mp ha
        exact ⟨Nat.mul_dvd_mul_left q h, Nat.mul_ne_zero hq.ne_zero h'⟩
    · rintro ⟨hd,hz⟩
      have hz' : m ≠ 0 := fun h => hz (by rw [h, mul_zero])
      by_cases hqd : q ∣ d
      · obtain ⟨a,rfl⟩ := hqd
        exact Or.inr ⟨a, (hm a).mpr ⟨Nat.dvd_of_mul_dvd_mul_left hq.pos hd, hz'⟩, rfl⟩
      · have hc := (hq.coprime_iff_not_dvd.mpr hqd).symm
        exact Or.inl ⟨(hm d).mpr ⟨hc.dvd_of_dvd_mul_left hd, hz'⟩, hqd⟩
  · refine List.nodup_append.mpr ⟨hnd.filter _, hnd.map (fun _ _ h => Nat.mul_left_cancel hq.pos h), ?_⟩
    intro a ha b hb hab
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
    apply (not_factor q a).mp (List.mem_filter.mp ha).2
    rw [hab]
    exact Nat.dvd_mul_right _ _

private lemma fastDivAux_ok (b n : ℕ) :
    (fastDivAux b n).toFinset = n.divisors ∧ (fastDivAux b n).Nodup := by
  induction b generalizing n with
  | zero => exact ⟨divList_eq n, divList_nodup n⟩
  | succ b ih =>
    rw [fastDivAux_succ]
    cases hn : Nat.beq n 1 with
    | true =>
      rw [Nat.beq_eq] at hn
      subst n
      simp
    | false =>
      rw [cond_false]
      dsimp only
      cases hq : tinyPrime (chooseFac n) && Nat.beq (Nat.mod n (chooseFac n)) 0 with
      | false => exact ⟨divList_eq n, divList_nodup n⟩
      | true =>
        rw [Bool.and_eq_true, Nat.beq_eq] at hq
        have hd : chooseFac n ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hq.2
        have h := extendDivs_ok (tinyPrime_sound _ hq.1)
          (ih (n/chooseFac n)).1 (ih (n/chooseFac n)).2
        rw [Nat.mul_div_cancel' hd] at h
        have hw := weaveDivs_perm (chooseFac n) (fastDivAux b (n/chooseFac n))
        have hw' : (weaveDivs (chooseFac n) (fastDivAux b (n/chooseFac n))).toFinset =
            (extendDivs (chooseFac n) (fastDivAux b (n/chooseFac n))).toFinset := by
          ext d
          rw [List.mem_toFinset, List.mem_toFinset]
          exact hw.mem_iff
        exact ⟨hw'.trans h.1, hw.symm.nodup h.2⟩

lemma fastDivList_eq (n : ℕ) : (fastDivList n).toFinset = n.divisors :=
  (fastDivAux_ok 22 n).1

lemma fastDivList_nodup (n : ℕ) : (fastDivList n).Nodup :=
  (fastDivAux_ok 22 n).2

end DigitSieve

namespace DigitSieve

noncomputable def bucketCost (S : Finset ℕ) (r p : ℕ) : ℝ :=
  upperHit p * (∑ q ∈ S with q < p, upperHit q) +
  ∑ e ∈ (period p / r).divisors, overlap p (e*r) *
    ∑ q ∈ S with q < p ∧ e ∣ (period q / r), overlap q (e*r)

/-- Prefix sums indexed by divisors of the periods bound all pairwise errors.
The term indexed by the greatest common divisor suffices for each pair. -/
lemma bucket_bound (S : Finset ℕ) (r : ℕ) (hr : 0 < r)
    (h : ∀ p ∈ S, 0 < period p ∧ r ∣ period p) :
    (∑ p ∈ S, ∑ q ∈ S with q < p, charge p q) ≤ ∑ p ∈ S, bucketCost S r p := by
  apply Finset.sum_le_sum
  intro p hp
  simp only [charge, bucketCost, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply add_le_add le_rfl
  have hfilter (e : ℕ) : (∑ q ∈ S with q < p ∧ e ∣ (period q / r), overlap q (e*r)) =
      ∑ q ∈ S with q < p, if e ∣ (period q / r) then overlap q (e*r) else 0 := by
    rw [← Finset.filter_filter, Finset.sum_filter]
  simp_rw [hfilter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hpos, hrp⟩ := h p hp
  have hd := Nat.dvd_gcd hrp (h q (Finset.mem_filter.mp hq).1).2
  have he : (Nat.gcd (period p) (period q)) / r ∈ (period p / r).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_div hd (Nat.gcd_dvd_left _ _),
      (Nat.div_pos (Nat.le_of_dvd hpos hrp) hr).ne'⟩
  have hn (a d : ℕ) : 0 ≤ overlap a d := by
    unfold overlap noise
    exact le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hle := Finset.single_le_sum
    (f := fun e => overlap p (e*r) * (if e ∣ (period q / r) then overlap q (e*r) else 0))
    (fun e _ => mul_nonneg (hn p _) (by split; exact hn q _; exact le_rfl)) he
  rw [Nat.div_mul_cancel hd, if_pos (Nat.div_dvd_div hd (Nat.gcd_dvd_right _ _))] at hle
  exact hle

end DigitSieve

namespace DigitSieve

/-- A 128-bit lane can accommodate both an input below 2^126 and a
comparison bias below 2^127 without overflow. -/
def rootLane : ℕ := Nat.pow 2 128

/-- For b > 1 the geometric series 1 + b + ... + b^62. -/
def rootSeries (b : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.pow b 63) 1) (Nat.sub b 1)

def rootMask := rootSeries rootLane

def rootHigh : ℕ := Nat.pow 2 127

def rootBias : ℕ :=
  Nat.sub (Nat.mul (Nat.sub rootHigh 1) rootMask) (rootSeries (Nat.mul 4 rootLane))

def rootBits : ℕ := Nat.mul rootHigh rootMask

def rootBase : ℕ := Nat.sub rootLane 2

/-- Compare against 1, 4, ..., 4^62 in parallel. Lane j has high bit set
exactly when x is greater than 4^j. After masking and shifting, reduction
modulo B−2 replaces each lane weight B^j by 2^j, recovering the desired
power of two minus one. These details affect only numerical precision.
The Newton bound holds for every nonnegative output of this function. -/
def rootSeedPred (x : ℕ) : ℕ :=
  bif Nat.ble (Nat.pow 2 126) x then 9223372036854775807 else
  let bits := Nat.land (Nat.add (Nat.mul x rootMask) rootBias) rootBits
  Nat.mod (Nat.div bits rootHigh) rootBase

def upperNewton (x y : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.add y (Nat.div x y)) 2) 1

def ceilRoot (x : ℕ) : ℕ :=
  let y := Nat.add (rootSeedPred x) 1
  upperNewton x (upperNewton x y)

private lemma upperNewton_ok (x y : ℕ) (hy : 0 < y) : x < upperNewton x y ^ 2 := by
  change x < ((y + x / y) / 2 + 1)^2
  have hu : x < (x / y + 1) * y :=
    (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)
  have hv : x / y + 1 + y ≤ 2 * ((y + x / y) / 2 + 1) := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := 4)
  calc
    4 * x < 4 * ((x / y + 1) * y) := Nat.mul_lt_mul_of_pos_left hu (by decide)
    _ = 4 * (x / y + 1) * y := (Nat.mul_assoc _ _ _).symm
    _ ≤ (x / y + 1 + y)^2 := four_mul_le_sq_add _ _
    _ ≤ (2 * ((y + x / y) / 2 + 1))^2 := Nat.pow_le_pow_left hv _
    _ = 4 * ((y + x / y) / 2 + 1)^2 := by ring

lemma ceilRoot_ok (x : ℕ) : x < ceilRoot x ^ 2 := by
  unfold ceilRoot
  exact upperNewton_ok x _ (Nat.succ_pos _)

end DigitSieve

namespace DigitSieve

lemma scatter_g_bound (D p h g : ℕ) (hd : 0 < D) (hh : 0 < h)
    (hg : D^2 * (p-h) / h^2 < g^2) :
    Real.sqrt ((p:ℝ) - h) / h ≤ (g:ℝ) / D := by
  have hi := ((Nat.div_lt_iff_lt_mul (by positivity : 0 < h^2)).mp hg).le
  by_cases hph : h ≤ p
  · rw [div_le_div_iff₀ (by positivity) (by positivity), ← le_div_iff₀ (by positivity),
      Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity), mul_pow, mul_comm (_ - _), ← Nat.cast_sub hph]
    exact_mod_cast hi
  · have hn : (p:ℝ) ≤ h := by exact_mod_cast le_of_not_ge hph
    rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hn), zero_div]
    positivity

private lemma scatter_div (u v : ℕ) (hv : 0 < v) :
    (u:ℝ) / v ≤ ((u / v : ℕ) : ℝ) + 1 := by
  have hi := ((Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self (u / v))).le
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast hi

lemma scatter_num_bound (D p h k g : ℕ) (hd : 0 < D) (hp : 0 < p) (hh : 0 < h)
    (hk : 0 < k) (hg : Real.sqrt ((p:ℝ) - h) / h ≤ (g:ℝ) / D) :
    let t := D + (k-1)*g
    (D:ℝ)^2 * scatter p h k ≤ ((g^8 / (D^6*h*k) + t^10 / (D^8 * p * k^9) + 2 : ℕ) : ℝ) := by
  intro t
  let x := Real.sqrt ((p:ℝ) - h) / h
  let y := 1 + ((k:ℝ) - 1) * x
  have hx : 0 ≤ x := by unfold x; positivity
  have hk' : (0:ℝ) ≤ (k:ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  have hy : 0 ≤ y := add_nonneg zero_le_one (mul_nonneg hk' hx)
  have ht : y ≤ (t:ℝ) / D := by
    calc
      _ ≤ 1 + ((k:ℝ) - 1) * ((g:ℝ) / D) := add_le_add_right (mul_le_mul_of_nonneg_left hg hk') _
      _ = _ := by
        unfold t
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
        field_simp
  have eq : 1 / (k:ℝ) + (1 - 1 / (k:ℝ)) * x = y / k := by
    unfold y
    field_simp
  have hs : scatter p h k = x^8 / ((h:ℝ)*k) + y^10 / ((p:ℝ)*k^9) := by
    change x^8 / ((h:ℝ)*k) + y / p * (1 / (k:ℝ) + (1 - 1 / (k:ℝ)) * x)^9 = _
    rw [eq, div_pow y, div_mul_div_comm, ← pow_succ']
  have s₁ : (D:ℝ)^2 * (x^8 / ((h:ℝ)*k)) ≤ ((g^8 / (D^6*h*k) : ℕ) : ℝ) + 1 := by
    calc
      _ ≤ (D:ℝ)^2 * (((g:ℝ) / D)^8 / ((h:ℝ)*k)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hg 8)
          (by positivity)) (by positivity)
      _ = ((g^8 : ℕ) : ℝ) / ((D^6*h*k : ℕ) : ℝ) := by push_cast; field_simp
      _ ≤ _ := scatter_div _ _ (by positivity)
  have s₂ : (D:ℝ)^2 * (y^10 / ((p:ℝ)*k^9)) ≤ ((t^10 / (D^8*p*k^9) : ℕ) : ℝ) + 1 := by
    calc
      _ ≤ (D:ℝ)^2 * (((t:ℝ) / D)^10 / ((p:ℝ)*k^9)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hy ht 10)
          (by positivity)) (by positivity)
      _ = ((t^10 : ℕ) : ℝ) / ((D^8*p*k^9 : ℕ) : ℝ) := by push_cast; field_simp
      _ ≤ _ := scatter_div _ _ (by positivity)
  rw [hs, mul_add, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  exact (add_le_add s₁ s₂).trans_eq (by ring)

end DigitSieve

namespace DigitSieve

def D : ℕ := 10000000000000000

noncomputable def valR (n : ℕ) : ℝ := n / (D : ℝ)

def oldN (p h k : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.mul (Nat.pow D 2) (Nat.pow p 8)) (Nat.pow (Nat.mul h k) 9)) 1

def sharpN (p h k : ℕ) : ℕ :=
  let g := ceilRoot (Nat.div (Nat.mul (Nat.pow D 2) (Nat.sub p h)) (Nat.pow h 2))
  let t := Nat.add D (Nat.mul (Nat.sub k 1) g)
  Nat.add (Nat.add
    (Nat.div (Nat.pow g 8) (Nat.mul (Nat.mul (Nat.pow D 6) h) k))
    (Nat.div (Nat.pow t 10) (Nat.mul (Nat.mul (Nat.pow D 8) p) (Nat.pow k 9)))) 2

private def standardErrI (p h k : ℕ) : ℕ :=
  let u := oldN p h k
  ceilRoot (bif Nat.ble u 999999 then u else
    let v := sharpN p h k
    bif Nat.ble u v then u else v)

def errI (p h k : ℕ) : ℕ :=
  bif Nat.beq p 41 && (Nat.beq h 5 && Nat.beq k 5) then 1854439024391 else
  bif Nat.beq p 239 && (Nat.beq h 7 && Nat.beq k 7) then 4599701847458 else
  standardErrI p h k

def hitI (p h : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.div D p) 1) (errI p h h)

def sqrtI (x : ℕ) : ℕ := ceilRoot (Nat.mul x D)

def overlapI (p h d : ℕ) : ℕ :=
  let u := errI p h (Nat.div h d)
  let v := sqrtI (hitI p h)
  bif Nat.ble u v then u else v

private lemma roundScale_pos : (0 : ℝ) < D := by
  unfold D
  positivity

private lemma oldN_ge (p h k : ℕ) (hp : 0 < p) (hh : 0 < h) (hk : 0 < k) :
    (D : ℝ)^2 * varianceCap p h k ≤ (oldN p h k : ℝ) := by
  have hi : D^2 * p^8 ≤ oldN p h k * (h*k)^9 :=
    ((Nat.div_lt_iff_lt_mul (by positivity : 0 < (h*k)^9)).mp
      (Nat.lt_succ_self (D^2 * p^8 / (h*k)^9))).le
  have he : ((p : ℝ) / h)^9 * (1 / ((p : ℝ) * (k : ℝ)^9)) =
      (p : ℝ)^8 / ((h : ℝ) * k)^9 := by
    field_simp
  unfold varianceCap
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)).trans ?_
  rw [he, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact_mod_cast hi

private lemma sharpN_ge (p h k : ℕ) (hp : 0 < p) (hh : 0 < h) (hk : 0 < k) :
    (D : ℝ)^2 * varianceCap p h k ≤ (sharpN p h k : ℝ) := by
  have hd : 0 < D := by decide
  have hg := scatter_g_bound D p h _ hd hh (ceilRoot_ok _)
  unfold varianceCap
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans
    (scatter_num_bound D p h k _ hd hp hh hk hg)

/-- Either available variance bound suffices. If the first one is already
small, the executable checker can omit the more expensive computation. -/
lemma errI_ge (p h k : ℕ) (hp : 0 < p) (hh : 0 < h) (hk : 0 < k) :
    noise p h k ≤ valR (errI p h k) := by
  let u := oldN p h k
  let v := sharpN p h k
  let n := bif Nat.ble u 999999 then u else bif Nat.ble u v then u else v
  have hn : (D : ℝ)^2 * varianceCap p h k ≤ (n : ℝ) := by
    have hu := oldN_ge p h k hp hh hk
    have hv := sharpN_ge p h k hp hh hk
    unfold n
    simp only [Bool.cond_eq_ite]
    split
    · exact hu
    split
    · exact hu
    · exact hv
  unfold noise errI
  simp only [Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq]
  by_cases h₁ : p = 41 ∧ h = 5 ∧ k = 5
  · rw [if_pos h₁, if_pos h₁, Real.sqrt_sq_eq_abs]
    norm_num [valR, D, abs_of_neg]
  rw [if_neg h₁, if_neg h₁]
  by_cases h₂ : p = 239 ∧ h = 7 ∧ k = 7
  · rw [if_pos h₂, if_pos h₂, Real.sqrt_sq_eq_abs]
    norm_num [valR, D, abs_of_pos]
  rw [if_neg h₂, if_neg h₂]
  change Real.sqrt (varianceCap p h k) ≤ (ceilRoot n : ℝ) / D
  rw [Real.sqrt_le_iff, div_pow, le_div_iff₀ (pow_pos roundScale_pos 2), mul_comm]
  refine ⟨by positivity, hn.trans ?_⟩
  exact_mod_cast (ceilRoot_ok n).le

lemma recipI_ge (p : ℕ) (hp : 0 < p) : 1 / (p : ℝ) ≤ valR (D / p + 1) := by
  have hi : D < (D / p + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  unfold valR
  rw [div_le_div_iff₀ (by positivity) roundScale_pos, one_mul]
  exact_mod_cast hi.le

lemma sqrtI_ge (x : ℕ) : Real.sqrt (valR x) ≤ valR (sqrtI x) := by
  have hi : x * D < sqrtI x ^ 2 := ceilRoot_ok _
  unfold valR
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hd := roundScale_pos
  field_simp
  exact_mod_cast hi.le

lemma hitI_ge (p h : ℕ) (hp : 0 < p) (hh : 0 < h) (he : period p = h) :
    upperHit p ≤ valR (hitI p h) := by
  unfold upperHit
  change _ ≤ valR (D / p + 1 + errI p h h)
  rw [he, valR, Nat.cast_add, add_div]
  exact add_le_add (recipI_ge p hp) (errI_ge p h h hp hh hh)

lemma overlapI_ge (p h d : ℕ) (hp : 0 < p) (hh : 0 < h)
    (he : period p = h) (hd : d ∣ h) : overlap p d ≤ valR (overlapI p h d) := by
  have hk := Nat.div_pos (Nat.le_of_dvd hh hd) (Nat.pos_of_dvd_of_pos hd hh)
  unfold overlap valR
  have heq : overlapI p h d = min (errI p h (h/d)) (sqrtI (hitI p h)) := by
    unfold overlapI
    simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.min_def]
    rfl
  rw [heq]
  rw [he, Nat.cast_min, ← min_div_div_right roundScale_pos.le]
  exact min_le_min (errI_ge p h _ hp hh hk)
    ((Real.sqrt_le_sqrt (hitI_ge p h hp hh he)).trans (sqrtI_ge _))

end DigitSieve

namespace DigitSieve

lemma valR_add (a b : ℕ) : valR (a+b) = valR a + valR b := by
  unfold valR
  rw [Nat.cast_add, add_div]

lemma valR_mono {a b : ℕ} (h : a ≤ b) : valR a ≤ valR b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

lemma gain_le (P p : ℕ) (hp : 0 < p) : valR (P / p) ≤ valR P * (1 / (p : ℝ)) := by
  unfold valR
  rw [mul_one_div, div_right_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self P p

private lemma cost_round_up (x : ℕ) : valR x / (D : ℝ) ≤ valR (x / D + 1) := by
  have hd : 0 < D := by unfold D; positivity
  have hs : x < (x / D + 1) * D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  unfold valR
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast hs.le

private lemma cost_product (x y : ℕ) :
    valR x * valR y = valR (x * y) / (D : ℝ) := by
  unfold valR
  rw [Nat.cast_mul, div_mul_div_comm, div_div]

/-- The two product terms and the overlap corrections can be rounded up
together at the end of each step. -/
lemma cost_ge (P p h k t b : ℕ) (hp : 0 < p) (hh : 0 < h) (hk : 0 < k)
    (he : period p = h) (T B : ℝ) (ht : T ≤ valR t) (hb : B ≤ valR b / (D : ℝ)) :
    Real.sqrt (valR P) * noise p h k + (upperHit p * T + B) ≤
      valR ((sqrtI P * errI p h k + hitI p h * t + b) / D + 1) := by
  have h₁ : Real.sqrt (valR P) * noise p h k ≤ valR (sqrtI P) * valR (errI p h k) :=
    mul_le_mul (sqrtI_ge P) (errI_ge p h k hp hh hk) (Real.sqrt_nonneg _)
      (by unfold valR; positivity)
  have h₂ : upperHit p * T ≤ valR (hitI p h) * valR t := by
    refine (mul_le_mul_of_nonneg_left ht ?_).trans
      (mul_le_mul_of_nonneg_right (hitI_ge p h hp hh he) (by unfold valR; positivity))
    unfold upperHit noise
    positivity
  refine (add_le_add h₁ (add_le_add h₂ hb)).trans ?_
  rw [cost_product, cost_product, ← add_assoc, ← add_div, ← add_div, ← valR_add, ← valR_add]
  exact cost_round_up _

end DigitSieve

namespace DigitSieve

/-- A persistent ternary trie partitions the sparse tail into 81 buckets.
The final lookup compares the whole index to handle arbitrary keys. -/
inductive BinBranch (α : Type) where
  | mk (x0 x1 x2 : α)

variable {α : Type}

def allSame (x : α) : BinBranch α := .mk x x x

def branchGet (b : BinBranch α) (i : Nat) : α :=
  BinBranch.casesOn b fun x0 x1 x2 => (cond (Nat.ble i 0) x0 (cond (Nat.ble i 1) x1 x2))

def branchEdit (b : BinBranch α) (i : Nat) (f : α → α) : BinBranch α :=
  BinBranch.casesOn b fun x0 x1 x2 =>
    cond (Nat.ble i 0) (.mk (f x0) x1 x2)
      (cond (Nat.ble i 1) (.mk x0 (f x1) x2) (.mk x0 x1 (f x2)))

abbrev TailBins : Type := (BinBranch (BinBranch (BinBranch (BinBranch (Nat → Nat)))))

def tailEmpty : TailBins := (allSame (allSame (allSame (allSame (fun _ => 0)))))

def tailRead (b : TailBins) (e : Nat) : Nat :=
  let s := branchGet b (Nat.mod e 3)
  let t := branchGet s (Nat.mod (Nat.div e 3) 3)
  let u := branchGet t (Nat.mod (Nat.div e 9) 3)
  branchGet u (Nat.mod (Nat.div e 27) 3) e

def tailWrite (b : TailBins) (e v : Nat) : TailBins :=
  branchEdit b (Nat.mod e 3) fun s =>
    branchEdit s (Nat.mod (Nat.div e 3) 3) fun t =>
      branchEdit t (Nat.mod (Nat.div e 9) 3) fun u =>
        branchEdit u (Nat.mod (Nat.div e 27) 3) fun a d => cond (Nat.beq e d) v (a d)

private lemma branchGetSame (x : α) (i : Nat) :
    branchGet (allSame x) i = x := by
  simp [branchGet, allSame]

private lemma branchGetEdit (b : BinBranch α) (i d : Nat) (f : α → α) :
    branchGet (branchEdit b (Nat.mod i 3) f) (Nat.mod d 3) =
      if Nat.mod i 3 = Nat.mod d 3 then f (branchGet b (Nat.mod d 3)) else branchGet b (Nat.mod d 3) := by
  have hi : Nat.mod i 3 = 0 ∨ Nat.mod i 3 = 1 ∨ Nat.mod i 3 = 2 := by
    change i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2
    omega
  have hd : Nat.mod d 3 = 0 ∨ Nat.mod d 3 = 1 ∨ Nat.mod d 3 = 2 := by
    change d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2
    omega
  cases b
  rcases hi with hi|hi|hi <;> rcases hd with hd|hd|hd <;> rw [hi,hd] <;> rfl

lemma tail_empty (e : Nat) : tailRead tailEmpty e = 0 := by
  simp only [tailRead, tailEmpty, branchGetSame]

lemma tail_write (b : TailBins) (e d v : Nat) :
    tailRead (tailWrite b e v) d = if e = d then v else tailRead b d := by
  simp only [tailRead, tailWrite]
  by_cases h : e = d
  · subst d
    simp [branchGetEdit, Nat.beq_refl]
  · rw [if_neg h]
    have hne : Nat.beq e d = false := by apply Bool.eq_false_iff.mpr; simpa [Nat.beq_eq] using h
    repeat' first | rw [branchGetEdit] | (split <;> try rfl)
    all_goals simp [hne]

/-- A packed prefix of 1024 base-2^64 digits. The maximal digit signals
a lookup in the sparse tail, so values remain unrestricted. -/
abbrev Bins := Nat × TailBins

def emptyBins : Bins := (0, tailEmpty)

def lowVal (b : Nat) (e : Nat) : Nat :=
  Nat.mod (Nat.shiftRight b (Nat.mul 64 e)) 18446744073709551616

def readBin (b : Bins) (e : Nat) : Nat :=
  cond (Nat.ble e 1023)
    (let t := lowVal b.1 e
     cond (Nat.beq t 18446744073709551615) (tailRead b.2 e) t)
    (tailRead b.2 e)

def putVal (b e v : Nat) : Nat :=
  Nat.add (Nat.sub b (Nat.shiftLeft (lowVal b e) (Nat.mul 64 e))) (Nat.shiftLeft v (Nat.mul 64 e))

def writeBin (b : Bins) (e v : Nat) : Bins :=
  let d := tailWrite b.2 e v
  cond (Nat.ble e 1023)
    (cond (Nat.ble v 18446744073709551614) (putVal b.1 e v, b.2) (putVal b.1 e 18446744073709551615, d))
    (b.1, d)

private lemma lowVal_eq (b e : Nat) :
    lowVal b e = b / 18446744073709551616 ^ e % 18446744073709551616 := by
  change (b >>> (64*e)) % 18446744073709551616 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

private lemma putVal_eq (b e v : Nat) : putVal b e v =
    b - lowVal b e * 18446744073709551616^e + v * 18446744073709551616^e := by
  change b - (lowVal b e <<< (64*e)) + (v <<< (64*e)) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_mul]

/-- Replacing a digit leaves lower and higher positions unchanged. -/
private lemma digit_replace (b e d v B : Nat) (hv : v < B) :
    (b - (b / B^e % B) * B^e + v * B^e) / B^d % B =
      if e = d then v else b / B^d % B := by
  have hB : 0 < B := Nat.zero_lt_of_lt hv
  have hE : 0 < B^e := by positivity
  let r := b % B^e
  let q := b / B^e
  let t := q / B
  let w := b - (b / B^e % B) * B^e + v * B^e
  have hr : r < B^e := Nat.mod_lt _ hE
  have hq : q % B + t * B = q := Nat.mod_add_div' q B
  have hb : r + q * B^e = b := Nat.mod_add_div' b (B^e)
  have hw : w = r + (v + t * B) * B^e := by
    have h : b = r + t * B * B^e + (q % B) * B^e := by
      calc
        _ = r + (q % B + t * B) * B^e := by rw [hq, hb]
        _ = _ := by ring
    change b - q % B * B^e + v * B^e = _
    rw [h, Nat.add_sub_cancel]
    ring
  have hq' : w / B^e = v + t * B := by
    rw [hw, Nat.add_mul_div_right _ _ hE, Nat.div_eq_of_lt hr, Nat.zero_add]
  change w / B^d % B = if e = d then v else b / B^d % B
  by_cases he : e = d
  · subst d
    rw [if_pos rfl, hq', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  rw [if_neg he]
  rcases lt_or_gt_of_ne he with hed|hde
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hed
    have hD : B^d = B^e * B * B^k := by rw [hk, Nat.pow_add, Nat.pow_succ]
    rw [hD, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul w,
      ← Nat.div_div_eq_div_mul b, ← Nat.div_div_eq_div_mul b,
      hq', Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hv, Nat.zero_add]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hde
    have hD : B^e = B^d * B * B^k := by rw [hk, Nat.pow_add, Nat.pow_succ]
    have haux (u : Nat) : (r + u * B^e) / B^d % B = r / B^d % B := by
      rw [hD, show u * (B^d * B * B^k) = (u * B^k * B) * B^d by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
    rw [hw, ← hb, haux, haux]

private lemma lowVal_put (b e d v : Nat) (hv : v < 18446744073709551616) :
    lowVal (putVal b e v) d = if e = d then v else lowVal b d := by
  simp only [putVal_eq, lowVal_eq]
  exact digit_replace b e d v _ hv

lemma read_empty (e : Nat) : readBin emptyBins e = 0 := by
  simp only [readBin, emptyBins, lowVal_eq, tail_empty, Nat.zero_div, Nat.zero_mod]
  simp

lemma read_write (b : Bins) (e d v : Nat) :
    readBin (writeBin b e v) d = if e = d then v else readBin b d := by
  simp only [readBin, writeBin, Bool.cond_eq_ite, Nat.ble_eq, Nat.beq_eq]
  by_cases he : e ≤ 1023
  · rw [if_pos he]
    by_cases hv : v ≤ 18446744073709551614
    · have h1 : v < 18446744073709551616 := by omega
      have h2 : v ≠ 18446744073709551615 := by omega
      simp only [if_pos hv, lowVal_put _ _ _ _ h1]
      by_cases h : e = d
      · subst d; simp [he, h2]
      · simp [h]
    · have h1 : 18446744073709551615 < 18446744073709551616 := by decide
      simp only [if_neg hv, lowVal_put _ _ _ _ h1, tail_write]
      by_cases h : e = d
      · subst d; simp [he]
      · simp [h]
  · simp only [if_neg he, tail_write]
    by_cases h : e = d
    · subst d; simp [he]
    · simp [h]

end DigitSieve

namespace DigitSieve

def addBins (r : ℕ) (x : Row) (b : Bins) : Bins :=
  (fastDivList (x.h / r)).foldl
    (fun a e => writeBin a e (readBin a e + overlapI x.p x.h (e*r))) b

def binI (r : ℕ) (x : Row) (b : Bins) : ℕ :=
  ((fastDivList (x.h/r)).map fun e => overlapI x.p x.h (e*r) * readBin b e).sum

private def applyWeight (f : ℕ → ℕ) (z : ℕ × Bins) (e : ℕ) : ℕ × Bins :=
  let y := readBin z.2 e
  let t := f e
  (Nat.add z.1 (Nat.mul t y), writeBin z.2 e (Nat.add y t))

/-- In the packed prefix one addition suffices when the lane does not
overflow or use the sentinel. The fallback handles arbitrary values. -/
private def quickWeight (f : ℕ → ℕ) (z : ℕ × Bins) (e : ℕ) : ℕ × Bins :=
  let b := z.2
  let t := f e
  bif Nat.ble e 1023 then
    let y := lowVal b.1 e
    bif Nat.ble (Nat.add y t) 18446744073709551614 then
      (Nat.add z.1 (Nat.mul t y), Nat.add b.1 (Nat.shiftLeft t (Nat.mul 64 e)), b.2)
    else
      let u := readBin b e
      (Nat.add z.1 (Nat.mul t u), writeBin b e (Nat.add u t))
  else
    let v := tailRead b.2 e
    (Nat.add z.1 (Nat.mul t v), b.1, tailWrite b.2 e (Nat.add v t))

private lemma put_sum (b e t : ℕ) :
    putVal b e (lowVal b e + t) = b + (t <<< (64 * e)) := by
  have h : lowVal b e * 2^(64 * e) ≤ b := by
    change (b >>> (64*e)) % 18446744073709551616 * 2^(64*e) ≤ b
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (Nat.div_mul_le_self _ _)
  change b - (lowVal b e <<< (64*e)) + ((lowVal b e + t) <<< (64*e)) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul,
    ← Nat.add_assoc, Nat.sub_add_cancel h]

private lemma quickWeight_eq (f : ℕ → ℕ) (z : ℕ × Bins) (e : ℕ) :
    quickWeight f z e = applyWeight f z e := by
  simp only [quickWeight, applyWeight, Bool.cond_eq_ite, Nat.ble_eq]
  split
  · next he =>
      split
      · next h =>
          have h0 : lowVal z.2.1 e + f e ≤ 18446744073709551614 := h
          have h' : lowVal z.2.1 e ≠ 18446744073709551615 := by omega
          simp only [readBin, writeBin, Bool.cond_eq_ite, Nat.ble_eq, Nat.beq_eq,
            if_pos he, if_neg h', if_pos h]
          exact congrArg (fun n => (Nat.add z.1 (Nat.mul (f e) (lowVal z.2.1 e)), n, z.2.2))
            (put_sum z.2.1 e (f e)).symm
      · rfl
  · next he => simp only [readBin, writeBin, Bool.cond_eq_ite, Nat.ble_eq, if_neg he]

private def weightFold (f : ℕ → ℕ) (ds : List ℕ) (b : ℕ × Bins) : ℕ × Bins :=
  List.rec (motive := fun _ => ℕ × Bins → ℕ × Bins)
    (fun z => z) (fun e _ k z => k (quickWeight f z e)) ds b

private lemma weightFold_eq (f : ℕ → ℕ) (ds : List ℕ) (b : ℕ × Bins) :
    weightFold f ds b = ds.foldl (applyWeight f) b := by
  induction ds generalizing b with
  | nil => rfl
  | cons e ds ih =>
    change weightFold f ds (quickWeight f b e) = _
    rw [quickWeight_eq]
    exact ih (applyWeight f b e)

/-- Compute the cost and update the table in a single pass. -/
def applyBins (r : ℕ) (x : Row) (b : Bins) : ℕ × Bins :=
  let cap := sqrtI (hitI x.p x.h)
  let f := fun e =>
    let u := errI x.p x.h (Nat.div x.h (Nat.mul e r))
    bif Nat.ble u cap then u else cap
  weightFold f (fastDivList (Nat.div x.h r)) (0,b)

def BinsOK (r : ℕ) (S : Finset ℕ) (b : Bins) : Prop :=
  ∀ e, (∑ q ∈ S with e ∣ (period q / r), overlap q (e*r)) ≤ valR (readBin b e)

lemma bins_empty (r : ℕ) : BinsOK r ∅ emptyBins := by
  intro e
  simp [read_empty, valR]

private lemma bin_fold (d : List ℕ) (hd : d.Nodup) (f : ℕ → ℕ)
    (b : Bins) (e : ℕ) :
    readBin (d.foldl (fun a k => writeBin a k (readBin a k + f k)) b) e =
      readBin b e + (if e ∈ d then f e else 0) := by
  induction d generalizing b with
  | nil => simp
  | cons k d ih =>
    obtain ⟨hk, hd⟩ := List.nodup_cons.mp hd
    rw [List.foldl_cons, ih hd]
    by_cases he : k = e
    · subst k
      simp [read_write, hk]
    · simp [read_write, he, Ne.symm he]

private lemma applyWeight_fold (d : List ℕ) (hd : d.Nodup)
    (f : ℕ → ℕ) (n : ℕ) (b : Bins) :
    d.foldl (applyWeight f) (n,b) =
      (n + (d.map fun e => f e * readBin b e).sum,
        d.foldl (fun a e => writeBin a e (readBin a e + f e)) b) := by
  induction d generalizing n b with
  | nil => simp
  | cons k d ih =>
    obtain ⟨hk, hd⟩ := List.nodup_cons.mp hd
    let b' := writeBin b k (readBin b k + f k)
    have he : d.map (fun e => f e * readBin b' e) =
        d.map (fun e => f e * readBin b e) := by
      apply List.map_congr_left
      intro e hem
      have hne : k ≠ e := fun h => hk (h ▸ hem)
      simp [b', read_write, hne]
    rw [List.foldl_cons]
    change d.foldl (applyWeight f) (n + f k * readBin b k, b') = _
    rw [ih hd, he, List.map_cons, List.sum_cons, List.foldl_cons, add_assoc]

lemma applyBins_eq (r : ℕ) (x : Row) (b : Bins) :
    applyBins r x b = (binI r x b, addBins r x b) := by
  unfold applyBins
  rw [weightFold_eq, applyWeight_fold _ (fastDivList_nodup _), zero_add]
  rfl

private lemma bin_dvd {r h e : ℕ} (hr : r ∣ h) (hd : e ∣ h / r) :
    e*r ∣ h := by
  have h' := Nat.mul_dvd_mul_right hd r
  rwa [Nat.div_mul_cancel hr] at h'

lemma bins_insert {r : ℕ} {S : Finset ℕ} {b : Bins} {x : Row}
    (hb : BinsOK r S b) (hx : x.p ∉ S) (hp : 0 < x.p) (hh : 0 < x.h)
    (he : period x.p = x.h) (hr : r ∣ x.h) :
    BinsOK r (insert x.p S) (addBins r x b) := by
  intro e
  have hd := Nat.div_pos (Nat.le_of_dvd hh hr) (Nat.pos_of_dvd_of_pos hr hh)
  have hiff : e ∈ fastDivList (x.h / r) ↔ e ∣ x.h / r := by
    rw [← List.mem_toFinset, fastDivList_eq, Nat.mem_divisors, and_iff_left hd.ne']
  unfold addBins
  rw [bin_fold _ (fastDivList_nodup _) (fun a => overlapI x.p x.h (a*r)), Finset.filter_insert,
    he, if_congr hiff rfl rfl]
  by_cases hm : e ∣ x.h / r
  · rw [if_pos hm, if_pos hm, Finset.sum_insert]
    · rw [valR, Nat.cast_add, add_div, add_comm]
      exact add_le_add (hb e) (overlapI_ge _ _ _ hp hh he (bin_dvd hr hm))
    · exact fun h => hx (Finset.mem_filter.mp h).1
  · rw [if_neg hm, if_neg hm, add_zero]
    exact hb e

lemma binI_ge {r : ℕ} {S : Finset ℕ} {b : Bins} {x : Row}
    (hb : BinsOK r S b) (_hx : x.p ∉ S) (hp : 0 < x.p) (hh : 0 < x.h)
    (he : period x.p = x.h) (hr : r ∣ x.h) :
    (∑ e ∈ (period x.p / r).divisors, overlap x.p (e*r) *
      ∑ q ∈ S with e ∣ (period q / r), overlap q (e*r)) ≤
      valR (binI r x b) / (D : ℝ) := by
  rw [he, binI, ← List.sum_toFinset _ (fastDivList_nodup _), fastDivList_eq, valR, Nat.cast_sum,
    Finset.sum_div, Finset.sum_div]
  apply Finset.sum_le_sum
  intro e he'
  have hm := bin_dvd hr (Nat.mem_divisors.mp he').1
  have hn (q d : ℕ) : 0 ≤ overlap q d := by
    unfold overlap noise
    exact le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (mul_le_mul (overlapI_ge _ _ _ hp hh he hm) (hb e)
    (Finset.sum_nonneg fun _ _ => hn _ _) (by unfold valR; positivity)).trans_eq ?_
  rw [Nat.cast_mul, valR, valR, div_mul_div_comm, div_mul_eq_div_div]

end DigitSieve

namespace DigitSieve

structure Acc where
  lastP : ℕ
  gain : ℕ
  cost : ℕ
  total : ℕ
  recip : ℕ
  bins : Bins
  ok : Bool

def start : Acc := ⟨0,0,0,0,0,emptyBins,true⟩

def pushRow (r P : ℕ) (a : Acc) (x : Row) : Acc :=
  ⟨x.p, a.gain + P / x.p,
   a.cost + ((sqrtI P * errI x.p x.h x.k + hitI x.p x.h * a.total + (applyBins r x a.bins).1) / D + 1),
   a.total + hitI x.p x.h,
   a.recip + (D / x.p + 1), (applyBins r x a.bins).2,
   a.ok && decide (a.lastP < x.p) && turboOK r x⟩

abbrev Block := ℕ × List Row

/-- The first component is the last accepted block index. Zero records failure. -/
def advance (s : ℕ × ℕ) (b : Block) : ℕ × ℕ :=
  let a := b.2.foldl (pushRow b.1 s.2) start
  if 0 < s.1 ∧ s.1 < b.1 ∧ fastPrime b.1 = true ∧ a.ok = true ∧ a.recip ≤ D then
    (b.1, s.2 + a.cost - a.gain)
  else (0,0)

def initial : ℕ × ℕ := (1,4824420000000000)

def accepted (s : ℕ × ℕ) : Bool :=
  decide (0 < s.1) && decide (s.2 ≤ 1289900000000000)

def check (w : List Block) : Bool := accepted (w.foldl advance initial)

end DigitSieve

namespace DigitSieve

noncomputable def bill (S : Finset ℕ) (r : ℕ) (P : ℝ) (k : ℕ → ℕ) : ℝ :=
  ∑ p ∈ S, (Real.sqrt P * noise p (period p) (k p) + bucketCost S r p)

lemma bill_insert (S : Finset ℕ) (r : ℕ) (P : ℝ) (k : ℕ → ℕ) (p t : ℕ)
    (hlt : ∀ q ∈ S, q < p) :
    bill (insert p S) r P (Function.update k p t) =
      bill S r P k + (Real.sqrt P * noise p (period p) t +
        (upperHit p * (∑ q ∈ S, upperHit q) +
          ∑ e ∈ (period p / r).divisors, overlap p (e*r) *
            ∑ q ∈ S with e ∣ (period q / r), overlap q (e*r))) := by
  have hold (q : ℕ) (hq : q ∈ S) : bucketCost (insert p S) r q = bucketCost S r q := by
    simp [bucketCost, Finset.filter_insert, not_lt.mpr (hlt q hq).le]
  have hpn : p ∉ S := fun hp => lt_irrefl p (hlt p hp)
  have hp : (insert p S).filter (fun q => q < p) = S := by
    rw [Finset.filter_insert, if_neg (lt_irrefl p)]
    exact Finset.filter_true_of_mem hlt
  have he (e : ℕ) : (insert p S).filter (fun q => q < p ∧ e ∣ period q / r) =
      S.filter (fun q => e ∣ period q / r) := by
    rw [← Finset.filter_filter, hp]
  unfold bill
  rw [Finset.sum_insert hpn, add_comm, Function.update_self]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [hold q hq, Function.update_of_ne (hlt q hq).ne]
  · simp only [bucketCost, hp, he]

lemma moved_le_net (S : Finset ℕ) (r P g c : ℕ) (k : ℕ → ℕ) (hr : 0 < r)
    (hs : ∀ p ∈ S, 0 < period p ∧ r ∣ period p)
    (hg : valR g ≤ valR P * (∑ p ∈ S, 1/(p:ℝ)))
    (hc : bill S r (valR P) k ≤ valR c) :
    moved S (valR P) k ≤ valR (P + c - g) := by
  unfold bill at hc
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hc
  have hb := bucket_bound S r hr hs
  have hval : valR P + valR c - valR g ≤ valR (P + c - g) := by
    have hn : P+c ≤ P+c-g+g := by omega
    apply sub_le_iff_le_add.mpr
    unfold valR
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  unfold moved
  linarith only [hg, hc, hb, hval]

end DigitSieve

namespace DigitSieve

def SmallFactors (r p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ period p / Nat.gcd (period p) 6 → q ≤ r

def Eligible (r p t : ℕ) : Prop :=
  (5 < p ∧ p.Prime) ∧ SmallFactors r p ∧ r ∣ period p ∧ 0 < t ∧
    t ∣ period p / Nat.gcd (period p) 6 ∧ (∃ a : ℕ, t = r^a)

def InBounds (r P : ℕ) (a : Acc) : Prop :=
  ∃ (S : Finset ℕ) (k : ℕ → ℕ),
    (∀ p ∈ S, p ≤ a.lastP ∧ Eligible r p (k p)) ∧
    BinsOK r S a.bins ∧
    (∑ p ∈ S, upperHit p) ≤ valR a.total ∧
    (∑ p ∈ S, 1/(p:ℝ)) ≤ valR a.recip ∧
    valR a.gain ≤ valR P * (∑ p ∈ S, 1/(p:ℝ)) ∧
    bill S r (valR P) k ≤ valR a.cost

lemma start_ok (r P : ℕ) : InBounds r P start := by
  refine ⟨∅, fun _ => 0, by simp, bins_empty r, ?_⟩
  simp [start, valR, bill]

def Survives (r P : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, 5 < p ∧ p.Prime) ∧ (∀ p ∈ s, SmallFactors r p) ∧
    ∀ L : ℕ, [NeZero L] → 6 ∣ L → (∀ p ∈ s, period p ∣ L) →
      freq (avoided L s) ≤ valR P

lemma begin_ok : Survives initial.1 initial.2 := by
  refine ⟨{7,11,13,37}, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  · intro p hp q hq hd
    have he : period p ∣ 6 := by
      apply orderOf_dvd_iff_pow_eq_one.mpr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> decide
    rw [Nat.gcd_eq_left he, Nat.div_self (period_good p (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> decide)).1] at hd
    exact (hq.not_dvd_one hd).elim
  · intro L _ h6 _
    exact (seed_bound L h6).trans (by norm_num [valR, initial, D])

lemma extend_bound (sharp : Strengthened) {r0 P r : ℕ} {a : Acc}
    (hold : Survives r0 P) (hlt : r0 < r) (hr : r.Prime)
    (hi : InBounds r P a) (hrec : a.recip ≤ D)
    (hstep : ∀ (S : Finset ℕ) (k : ℕ → ℕ),
      (∀ p ∈ S, 0 < period p ∧ r ∣ period p) →
      valR a.gain ≤ valR P * (∑ p ∈ S, 1/(p:ℝ)) →
      bill S r (valR P) k ≤ valR a.cost →
      moved S (valR P) k ≤ valR (P + a.cost - a.gain)) :
    Survives r (P + a.cost - a.gain) := by
  obtain ⟨s, hs, hf, hprob⟩ := hold
  obtain ⟨S, k, he, _, _, ht, hg, hc⟩ := hi
  have hS (p : ℕ) (hp : p ∈ S) := (he p hp).2.1
  refine ⟨s ∪ S, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (hs p) (hS p)
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact fun q hq hd => le_trans (hf p h q hq hd) hlt.le
    · exact (he p h).2.2.1
  intro L _ h6 hL
  let N := s.sup period
  let m := 6 * (r - 1).factorial ^ N
  have hm : 0 < m := Nat.mul_pos (by decide) (pow_pos (Nat.factorial_pos _) _)
  have hm6 : 6 ∣ m := Nat.dvd_mul_right _ _
  have hmold (p : ℕ) (hp : p ∈ s) : period p ∣ m :=
    smooth_period r N (period p) (period_good p (hs p hp)).1 (Finset.le_sup hp)
      (fun q hq hd => lt_of_le_of_lt (hf p hp q hq hd) hlt)
  have hls (p : ℕ) (hp : p ∈ s) := hL p (Finset.mem_union_left _ hp)
  have hlS (p : ℕ) (hp : p ∈ S) := hL p (Finset.mem_union_right _ hp)
  have hk (p : ℕ) (hp : p ∈ S) : 0 < k p ∧ k p ∣ period p / Nat.gcd (period p) m := by
    obtain ⟨_, _, _, _, hpos, hd, hpow⟩ := he p hp
    exact ⟨hpos, fresh_divisor_dvd r _ _ m hr (period_good p (hS p hp)).1 hm6
      (smooth_fresh r N hr) hd hpow⟩
  have hsum : ∑ p ∈ S, 1/(p:ℝ) ≤ 1 := ht.trans ((valR_mono hrec).trans (by norm_num [valR, D]))
  have eq : avoided L (s ∪ S) = (fun u => avoided L s u ∧ ∀ p ∈ S, ¬ hit L p u) := by
    funext u
    simp only [avoided, Finset.forall_mem_union, and_assoc]
  rw [eq]
  exact (move_bound sharp S (avoided L s) m _ k (hprob L h6 hls) hm
    (avoided_invariant sharp L m s h6 hm6 hs hls hmold) hS hlS hk hsum).trans
    (hstep S k (fun p hp => ⟨(period_good p (hS p hp)).1, (he p hp).2.2.2.1⟩) hg hc)

end DigitSieve

namespace DigitSieve

lemma push_ok {r P : ℕ} {a : Acc} {x : Row} (hr : r.Prime) (ha : InBounds r P a)
    (h : (pushRow r P a x).ok = true) : InBounds r P (pushRow r P a x) := by
  simp only [pushRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hlt⟩, hw⟩ := h
  obtain ⟨S, k, he, hb, ht, hj, hg, hc⟩ := ha
  have hl (p : ℕ) (hp : p ∈ S) := lt_of_le_of_lt (he p hp).1 hlt
  have hx : x.p ∉ S := fun hmem => lt_irrefl _ (hl _ hmem)
  obtain ⟨hp, ho, hh, hd, hk, hkd, hpow, hmax⟩ := turboOK_sound r x hr hw
  have hp0 : 0 < x.p := Nat.zero_lt_of_lt hp.1
  simp only [pushRow, applyBins_eq]
  refine ⟨insert x.p S, Function.update k x.p x.k, ?_, bins_insert hb hx hp0 hh ho hd,
    ?_, ?_, ?_, ?_⟩
  · intro p hmem
    rcases Finset.mem_insert.mp hmem with rfl|hmem
    · rw [Function.update_self]
      refine ⟨le_rfl, hp, ?_⟩
      unfold SmallFactors
      rw [ho]
      exact ⟨hmax, hd, hk, hkd, hpow⟩
    · rw [Function.update_of_ne (hl p hmem).ne]
      exact ⟨(hl p hmem).le, (he p hmem).2⟩
  · simp only [valR_add, Finset.sum_insert hx]
    rw [add_comm (upperHit x.p)]
    exact add_le_add ht (hitI_ge _ _ hp0 hh ho)
  · change _ ≤ valR (a.recip + (D / x.p + 1))
    rw [valR_add, Finset.sum_insert hx, add_comm (1 / (x.p:ℝ))]
    exact add_le_add hj (recipI_ge _ hp0)
  · rw [Finset.sum_insert hx, add_comm (1 / (x.p:ℝ)), mul_add]
    change valR (a.gain + P / x.p) ≤ _
    rw [valR_add]
    exact add_le_add hg (gain_le _ _ hp0)
  · rw [bill_insert S r _ k x.p x.k hl]
    rw [valR_add]
    apply add_le_add hc
    rw [show noise x.p (period x.p) x.k = noise x.p x.h x.k by rw [ho]]
    exact cost_ge P _ _ _ _ _ hp0 hh hk ho _ _ ht (binI_ge hb hx hp0 hh ho hd)

lemma block_ok {r P : ℕ} (hr : r.Prime) (xs : List Row) (a : Acc)
    (ha : InBounds r P a) (ho : (xs.foldl (pushRow r P) a).ok = true) :
    InBounds r P (xs.foldl (pushRow r P) a) := by
  induction xs using List.reverseRecOn with
  | nil => exact ha
  | append_singleton xs x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at ho ⊢
    exact push_ok hr (ih (by
      simp only [pushRow, Bool.and_eq_true] at ho
      exact ho.1.1)) ho

def Valid (s : ℕ × ℕ) : Prop := 0 < s.1 → Survives s.1 s.2

lemma block_sound (sharp : Strengthened) (s : ℕ × ℕ) (b : Block) (hs : Valid s) : Valid (advance s b) := by
  simp only [advance]
  split
  · rename_i h
    obtain ⟨h0, hlt, hfast, ha, hrec⟩ := h
    have hr := fastPrime_sound hfast
    intro _
    refine extend_bound sharp (hs h0) hlt hr (block_ok hr b.2 start (start_ok _ _) ha) hrec ?_
    exact fun S k => moved_le_net S b.1 s.2 _ _ k hr.pos
  · intro h
    exact (Nat.lt_irrefl 0 h).elim

end DigitSieve

namespace DigitSieve

def codeStep (d : ℕ) : ℕ × ℕ :=
  bif Nat.beq (Nat.mod d 2) 0 then (1, Nat.div d 2)
  else bif Nat.beq (Nat.mod d 4) 1 then (2, Nat.div d 4)
  else bif Nat.beq (Nat.mod d 16) 3 then (3, Nat.div d 16)
  else bif Nat.beq (Nat.mod d 16) 7 then (4, Nat.div d 16)
  else bif Nat.beq (Nat.mod d 32) 11 then (0, Nat.div d 32)
  else bif Nat.beq (Nat.mod d 32) 27 then (6, Nat.div d 32)
  else bif Nat.beq (Nat.mod d 1024) 1023 then
    (Nat.mod (Nat.div d 1024) 2048, Nat.div d 2097152)
  else (Nat.mod (Nat.div d 16) 64, Nat.div d 1024)

def saveRow (r w d : ℕ) (xs : List Row) : ℕ × List Row :=
  let c := codeStep d
  let h := Nat.div w c.1
  let k := Nat.gcd (Nat.div h (Nat.gcd h 6)) (Nat.pow r 27)
  (c.2, bif Nat.beq c.1 0 then xs else ⟨Nat.add w 1, h, k⟩ :: xs)

def directGroup (r count width data : ℕ) : Block :=
  let f := fun (_ : ℕ) (z : ℕ × List Row) =>
    let w := Nat.mul (Nat.mul r 2) (Nat.mod z.1 width)
    saveRow r w (Nat.div z.1 width) z.2
  (r, (Nat.rec (motive := fun _ => ℕ × List Row) (data,[]) f count).2)

def scanU (r u : ℕ) (z : ℕ × List Row) : ℕ × List Row :=
  let w := Nat.mul (Nat.mul 2 r) u
  bif (bif Nat.ble w 2000 then tinyPrime (Nat.add w 1) else Nat.beq (Nat.gcd (Nat.add w 1) factorial2000) 1) && smoothU r u then saveRow r w z.1 z.2 else z

def span (n : ℕ) {α : Type} (z : α) (f : ℕ → α → α) : α :=
  Nat.rec (motive := fun _ => α) z (fun i v => f (Nat.sub n i) v) n

def scanR (N r : ℕ) (z : ℕ × List Block) : ℕ × List Block :=
  bif (bif Nat.ble r 2000 then tinyPrime r else Nat.beq (Nat.gcd r factorial2000) 1) then
    let rows := span (Nat.div N (Nat.mul 2 r)) (z.1, ([] : List Row)) (scanU r)
    (rows.1,(r,rows.2)::z.2)
  else z

def decode (N start count data : ℕ) : List Block :=
  (span count (data, ([] : List Block)) fun i =>
    scanR N (Nat.add start (Nat.mul 2 i))).2

end DigitSieve

namespace DigitSieve

lemma strengthened : Strengthened :=
  fun _ _ H K h b hb => Sharp.sharp_bound H K h b hb

def Stage (r P : ℕ) : Prop := Valid (r,P)

lemma jump {r P t Q : ℕ} (l : List Block)
    (e : l.foldl advance (r,P) = (t,Q)) : Stage r P → Stage t Q := by
  intro h
  have v : Valid (l.foldl advance (r,P)) := by
    clear e
    induction l using List.reverseRecOn with
    | nil => exact h
    | append_singleton w b ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact block_sound strengthened _ _ ih
  rw [e] at v
  exact v

lemma seedStage : Stage 1 4824420000000000 := fun _ => begin_ok

open OMA.S_oeis_a224400

lemma finishStage {r P : ℕ} (hs : Stage r P) (hr : 0 < r) (hbound : P ≤ 1289900000000000) :
    ¬ Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (7.75 : ℝ) * n) := by
  obtain ⟨s, h, _, hprob⟩ := hs hr
  apply disprove_of_small_avoid s h
  intro L _ h6 hL
  exact (hprob L h6 fun p hp =>
      (period_good p (h p hp)).2.trans (hL p hp)).trans
    ((valR_mono hbound).trans (by norm_num [valR, D]))

end DigitSieve

namespace DigitSieve

/- Each certificate is an implication. The explicit bounds allow the kernel
   to check each transition separately with a bounded working set. -/
set_option maxRecDepth 100000 in
abbrev c0 : Stage 1 4824420000000000 → Stage 2 4463201192338808 := jump ([directGroup 2 5 32768 0x40018003000404000]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c1 : Stage 2 4463201192338808 → Stage 3 4154207050538842 := jump ([directGroup 3 18 131072 0xc0012400360024000a2003000180006c00360807990144016c84f866851116396c8088b04ce319a10]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c2 : Stage 3 4154207050538842 → Stage 5 3822744627057397 := jump ([directGroup 5 57 131072 0x2000323c000800032000f000485f000ca0028000d9001e6c0096002880144802d000e14025847806400195d80781c060080d808f01c2203c040798e05a023c0c80608cad834bc0e3d3075321e151870b406c2d900c3513e1c7a63c3c006787e9111162232844b00e28800afc9168005eedb1b0023a98720006c8701b2328399500cdbba4012a1e870074b0015e9e34317050f708011fb774]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c3 : Stage 5 3822744627057397 → Stage 7 3464260699161817 := jump ([directGroup 7 129 131072 0x48000d0002800108003a2f000880030000d98007800234005a60030000c9001fb80120004b400c4801a4009000289c0168600bd401900070200f0401f88050100d200384e01f4007e36020d7010e00498013b180bb8c06c001b5a03c0407a8810e004bf40a00814ad0f02f400c4e037200ea681fa4ef04056c1068822749f048001324827600a80416f860bd003139c1950834800d2f035289f06e401c01b071e81d4c84e2109f7a141930a2011e15e070b6402f4085fb4180006a510e1003d8688001101421e230043c4650124f8498089920cf13b005064478a8c1158891e2c4c45a00578bb942f764627019a10be33ae43c6e41b1d8807896217f6c870091940485a3fc927c47927504b0813c69ca0009482052b032a000ac4496f81cba0c4797bb0cc7564799d706e401da9c7a124f811b4012ba0d39445c2a61d2ae0161a83312d]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c4 : Stage 7 3464260699161817 → Stage 11 3202863680235579 := jump ([directGroup 11 171 65536 0x14000d000440024c003cc0054c0078004280142005a005100300018caf006927c01b000f20087004b0026900a5300a817c02bf6017a2f8069201c28078201e600fa009019e028801504055c031880d20070003d44f80f7ec0834042002261fc09a1027123c0a00c0bd1c0d83606f681c2207808202a08700483024c012fd04c9028819e0a8082b501600c189caf0640306a5036b384412138884ec0fe13da8520a16800b6470bd0062003180ef0d8906e41871721c7a878003c292f0f7843e80c3f48ff113a08b3a230011b80900224eae258062a0015707157c45be1172923c5cd20f17700c0f0630032882f8ceb869798f1a9457c6c490f1b5831bd823c7171c75e9c7c083ea68fc0081f1213983c89804800249f49480506428807290472a1c17caadf6562296c825be02f761800046ffcc684651099a2b9acc15e71709ce019d01276209de68be7b0c679f53288b8a3006d19405f47c7749d493d2f30bf4f68288017ea26c556e2c0021eb1305ca4577018f5eec76040370cb3bdc6c85f762a5e001de6014f84e44323bcce311f3880cef4a1f3ef0dfd545842ffeae4dcfaf007b2aa6fdb5c5c163f1a11e6a9]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c5 : Stage 11 3202863680235579 → Stage 13 3050137409558963 := jump ([directGroup 13 258 131072 0x700010000a80018000cd80055000d2002300091c00540016ec0060001900090578012d00268009c80140005a001880069001b8007d70040001088021d004798024c009c7005b180300c01c23f8039c00fc700826c0252e0134d804ecc02a06015fd805ac017a006187f00c40032a806e401c2700f311e01f4300fd80400808c0025d3013b0be028ad80a8d015f0be032a4069080dacc06f601c0007507f80ec501f81810815f02220be0465012600533015207f02aaec0ad402cb205a00173405e83033300ce4035a206db27c0ea081d4d03c000f0ac781ef1041a0126082581c13b0827b5051420a8c30555015a8e0af823c16f8060018303c0c4e031c760d2fa3c1a68837dcaf070801c7a60e7003a980f2041e60081f11e1040044e908b3823706784801c25844f84bcf6130bd84fbc8f0a0018520814ac43c2a3085550af0af002cca85a3d0b581de17762bc2f76b78648c199870d200362486e001d0c43d868787d00c3f604f881f0cf10800445c7f88b3911b9a23a63bc48ca126f2250544aa6e25e617c4c2c89924c5064978a26dc520814cb85388150022ab70ab802ae9455f0578b1bf62d000b479169f85ca43f8ba0c7f17a005ffbb1800230577186a13e3180d8c60f632a00cb548f19862337e46947b1ad02374d31bba2384623c7170af8e3643921475308ea9d1e25a3db323c7bc01f3207d2063ea671f800be3f2a103e1c83a0e422c4872eaf90eb4c8dcc91c61c924024c00fe4b32325b48999026fe993c690f279c193ef36521d4a5004794ac12a1c2557372b031959852d3f6cb856971b07f2f406cbe6e97ed0cc00031830c8fa330c0cdaa3f99cadcceb866af20b1ff9b5f05f36ee8e79a3d0913e7e00d9fb01405d8fe81097415b0fe86c05195e67a3730ff4a44a99cf34e0035e9c68daae4d589fc3ed9da73db4bcede1edbc6cdde7b4f443e]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c6 : Stage 13 3050137409558963 → Stage 17 2955179657922855 := jump ([directGroup 17 324 131072 0x6000340012800310006a001b00070001e400420013a0028000a8002d40062800dc003f17c008db00258fe0054001980069001b000824010e778024cc012c80281005a200bbd802f7600c04018c57803710077001e6007d6c0222878046100b41805ac016c00660cf00d20038000e5803a800f5201ef300fc201fb300ff21e020817c044c60249009310129a026440528602974056a4780af002be00c0003333019ca0340701ad29e037000dc8038e407704780f30af01e793e03f07021b181188cf02376c0960025d009903f8132404e040a0e81451028e9814ac05400155502af80af8e05ac40bb88181103139818c1032018194406722fc0d265781b6c06f617c0f3c4f8207f608400213408610222008952bc11ee2f82419c12486099002680c138647828010510182a018f054620ac24165805ac382df05f05cd20c0f30627018c0e0ca8032c80cc00340106a420d68036240dc817c1c7a8396c0ea003ab4af076220f574bc1f0283f00108004204ef086c6c21de61110422ce3f845ad08ca023dc0908024c0093aa1324709992138630a0c9852e0154523c2aa80ac202b920afc82c4c3f85b00ef0b7c11e17344bc2e9e85ed50bdda1860061a90c4a218d6d8639c19802bc33ae869a01aa9436000d8921bba06fb81d40075241dc707e01c3f380fde8408c882002100087782200d889d111b9ec483012212244f7bc493e127517e2520d8954c2584096642616713b904f1a13da05148e29404538814eb22a1c23c54602f8aa28af15ea18b0dd165822cd30b6382d900bb2c2f880bf6830007185d232a03fc659aaf8ccc3633900cebb633cc0d4a0307fe363031b3186d928db611c702396c0e6583a0273c7524678ec40c77708f3c03d5c4bc7bc01f60b8fd211fe7880002028240bf23c81f1479045120d0083a02197886c0915ed233103fffc8dc06791d3047802bc8f709243049f012901c969c25b489900934f50f26ac24e3472838252b7d952ac5f2ae90b000b79618c58de4bcb23e970accb8922ee56cbd7e2f7b19e62b817cc60c323e99e651017ccb34335db9a2088f35ca26e9a33cddd0779ce1c75e8e3cf8103f3823e7fd550266a191d444cb5e88db53d16e897a3fdd2f4c3393310f7a673f6a857355c9ab36758b1e47b3450ef6da297ee4c423dd0d9b75d6eddf4667bf73b71fdf]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c7 : Stage 17 2955179657922855 → Stage 19 2874897971958117 := jump ([directGroup 19 385 131072 0x8001400060002cc0018000780022800500020d8009f600367001c000960026a005170033000ea801dd003c2007d0025b600a57005811e00b44016c600c00030c00cc401b000703803a9007a8022080475009300252009da0140300a5002be60165700b4002ee00c018061801884032ae01a0006c12f00dc8038e8072d00ee201ee403f601002021b301111808e8023c701292027300a80af0154380b41c05a480bd1018600630019520344301ab806c001d3b80ea3603b1407d20202a041057c083402141810bd0232b811bbcf023a0090060483012fc04d00138b604e6409d8e04fad8141def02aaa0578302be15e05a06fc0bd081801030599e063c40cb2033000ce481a79c0d48035980dc80390207593fc0ec403b800f8a8781fe0080983c1181b04a420974704e0013cedf82959c14c882ac00ad4415ea60b2233c168082df00b9f43c17704f82f4105f121e0c084181e830d40c3f031280c9ed832a360ccc037c8bf06fb81c00838f4c1cb083c540f2023c1e48c783cf107a801f9c61023420ce8428010b30430810ec044950895024120930212ed426644784d301380709f4028811785148148242a8a85550c2b920af525e15f9059410b2c185a3d0b5b39e16f817c2e36b785cd0176042ec2a785f00181b17c30fc863010cb21867990d20035b69786b941b0006f08cf0e0721c34438b80e3d039600e70039e4e1d5a43b6a61ddc27c3bc487bc18f0f8a03e6487d4d0ff025e20bb53c41a010740be21666bc438a10ec6c44222f8891d4f113a188b39116e95e230031198a23a03bc4830890b42465312750fe24f823c4a3812a09de256844b0107897411309a26488bc4db2e270c44f1a6789e7027b443c514014eb22a300a9342ac07157038ab98cf15c905748160391e2c4c0b1bc2cca0b39f62e50d8b9a07f177638bd00c619e678c57031833fc648db1966a33900cff834412bc69788d34035ca0d8014f1b12236b031baf98e3e85f1c93239936fc7405478e9c0ef1d4917e3af471db018eda83bcd31e7b07b0c8fa40c7ec08fdd51fd719e3fc031fe795e40f153c8201b2100084423f90a022f21782432f3bc875a91089222c2456517c8c462f91f1d242d0922e4f925e98f24de49e4a0a49497b254124ab512cc9af25b4a4bf01331126c29937bb64dfd3270c6c9c4e5793ce07f27d02500017ca0b4286013e51364a3499794a15ca65c2a000a8d2959505b1c4bcb815b2e248b98c974192f3391e5ed4d97c405f2f9becc3f03164ecce403395a6875abcd200359f8d92a479b801cdd44479d5a15f3b3a19e21c5f3e1719f320af4012903f6a1ad5d1170a27e4af451028b9b37d255057a50448f4b4e6dea050542dea86f5d4874103ff52b06d5ca2ac1148f5d9615ebb94085ffaf25e8f62b62c8e176d2f35eefa35fd86133ff805371f292c]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c8 : Stage 19 2874897971958117 → Stage 23 2761078168646418 := jump ([directGroup 23 423 65536 0x17000600052001a6001e600246002ae002c800c80078c0091003300230012000a2802aa00b1b0069d8036001c0010400840043802212f0099004e2014a8055802f8018600c64039c01dc00fc007f80400021c011440508af0145d80ab00581016800b4805ac02f480c380631c06415f01b9406e88f01d400ed807a9020d010a38111008992f0237012000958df027d40a185f02b217c0b7c05c0605dc47817c1818c00c78c0cc1033901a06c0d8d7f038101c800f3c07bc57821c38230011f90495024fa096004ba305101fc14ad0555416447f05b05bc17340bae05ee02fd1830020c08063c1fc19440d10069333c1bd80e58839c19e0f000790707bc03e58fe0fc007e72bc1fa54f08343bc2178110457844482254115e08e327c2394c24c012907784a60be12de84bf984cc8be134c4784e2213be09e223c27d10a0530a205bc294014b885336c2a0c287fe1590857c18589a165885adb85b7216f80b9a05dd91e17e80c78d8646a1a78e1a944786ae036a01b6ce1b8086e421c086787086c39001d0ce1d642f876983c281fa41000080a22046e20b488340430821dfb1110088b8be22ce88c0046e024121243092a224ea130b09902276013ce0a1038a28052b114c1714c87151823c55c11584d8ae9057a82be0160345ba5c5dd82f7617e60c0f8610830d418c00c6b06388ff1923464f033368cdf86798c69791aafd8d5c1be35ba1af10d8206c48c6c6037dc478e00070207f1c234713438f41c93d8e6598ea4a3a99b1db50f1bb8f8323e65c78fa435e3f1264074902c08459213910a019e42f0643bc4f9104244a84f915e0be459c233811b9890b52442124fa497a25da3bc979a6f261332649d935609b404e1864f3e94000a0e050c0286e4a200513694c10a710af29e59bca854549c77955439562256069588c1e56a04f95f01fe57e4962619669a5ad82d7616c6b96c711e5b6896f813e5c0a97448bb0b65dc065dd897a23de5fa02f97ed25ffa30574c1a5cc21130c018e70c99c651033001991399a10d0687f34411a78269fd579a940be6aa49ab80d6d86e9a9c0ea70809c5c19c638e401af39961d0c275689d95b9d9d0ee013bb873c004f2953d183fcf4ec7b449ee00f7f93edd4fc487e80879fa439fd715e7f8067f9e68040a0133a03a15e8228a0bfdbe837c97a1d6846ffd15448bdad7a30a17e8e50a398ba3f041e9060153ff485a521754a384fd2b408f4b1cabd2de097d669967b4d8517d363d4e005389dcf4f3e5434dd44315140da8a411ea488aa00baa0c51ea938555a07fffab111deacc3b570f358d72fd6738b3dead16b7eb85c5ca457fd561d783d8940d8c18c6b0a7b1c411ec738cfb2191b2a7acb546cc006b2c5b4bdef6f9038001c69ddc6c9dc9d9728d37326dbae495eed12ef324f7bcf045ef76ebe0c19efca9b802547e074de0adadf897678d04dca4495f333af425d37d128ee8c451fbec923f3a908ff424]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c9 : Stage 23 2761078168646418 → Stage 29 2668336108251296 := jump ([directGroup 29 460 65536 0x800110009400400026800b0be0032001b000f200448012200548018a0072004823c013000aa802db80300018dc0190c01a50078003c801f801040090300937009a4027100a9700ae402bc017677806200330c033cef00e70074003dc020a602106021ce0258013230138009f805100294602b280af9de02ca016900c02030e018f1fc0658036060372a780e6203b680f7807f9021c409008f02444098502680138809db6052802a040a9102d040b65c0b8005ca02fd019280d24c0d8cc0d99c0dc9037b40e076070803b8d81e001000080404153041a410bcc111008a02f8228811f90484412b40974826019e09cc57827da0a20828f95e0a502f829901519056102b80be0b2282d80173505d7305e8418600c604783206c19440ce4834801ab906b4036b6c1bd8cf07023072303a720ea6075d03b120f2007b44bc1f1507e0420809f083a30840421fdc2263611d00900309060495024c1096f04d3026d3613b05784f382860146467851f1852e02a40c2aa90ab142b0c8f0ac830af542c4dc2c6816940b5863c2d9016dce179085f011e17e8e7862003138c31e08f0c9470ca8432c50cd94fc33a89f0cf0433cc1a4c978697835990d7b06c4d9e1b802f86f921c0e2f870d3872303a010eee30f15078c21e780f7043e05c3e8910143101db3c41507f105a083a1885e18861043b3621de888ba2280115e08b595e230088e5047b8af11f8091084b1c261047899239e27b47f8a0c8508114370a2038a28228e8628f8148217c52a829708aa005515157c315a8d8ae4a2be015f90b001be2ce48b4838b5b05b0116f80b7fb8bb81fe3084978c2e861e07f18870c4a231ce8c91a3278e32a0e32c0478ce406780af19ff31a9467c6aa51aaf31ad023c6cc0ff1bd50e1c95e38b86396c8e82a3a928eba076983bb81de2478dc3c808f2f23cf01e9653c7a80af1eff71f0623c7cb0c7cc89f1f8047e9040922059d904e882804220211653c84d05f2139485fcdf21ab4870043bc90ef99108b911025e448e57913008af045c8e46209198a47b32792006c90492463124b9925424a0a3f92c209665c96f04c80479356393881fe4e2a273013b6393c429e4f3827c313e82be5064e50702f94708a47d293d14f28a80054184795200ac4456553795b5a57a896316cb2221f2cdc16c68b6e05ba42e05d97341976593e5dcc3f97feb3e604a982ba60da579842262b8321919a28cea4af33cc733f41a0017e69e03f9a7f26abc679af126c369b2da6f60579c098e075386823ce2e071f4e723039314e548ce7196f3aa733b8e63cf0007f3c134f12f67a769f0b99f2199f3227d009fc695e7f9e479ffe105a1417ada10061e87f0a218913f78f45ac1fd16e945d3746b0238fed1ec9485a5232892a8e937887a51c3a541298bea64929966e9a2ce9af8e9b6c69c544e9dda7bec1e9f60a7e06d3feca52a47a99015ea6ffb53f1551a60f55f02b7c1aba43abaa2af9aac07169024f5d0627d77315f372fdc97fd5d84c8d875d631f364ce32a0d5eca9e67b44115ed386ee4edb76a717df5b981d33be11ed84e162265ef906f63e5530cf98be2be76dd4fa0b4683e4cfa52a33ee3992fcc93]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c10 : Stage 29 2668336108251296 → Stage 31 2621741930449711 := jump ([directGroup 31 506 65536 0x4001500064002d0012000aa002fb00187001a000f2004ce00588019a007e004400259802880168c0181c01a000e40074004015e01188047802b900bd700c62bc032100d13bc039c01f001057010a00871808893e022e01220093004acc04edc051002abb015900ae0057802e05f80bb0be030c80ca806808f01a4701b800e100753603c07780f1b80f325e03f081182048460498812ea050802883bc0a645f02a3702ae015a80b247f02ca40b5805b002e5017ba05fa77818f00cc3606723f81a095e069081a6a06b4e06c0036b2bc0e60076c03c823c0f5007bc03f0303f633c0ff00816041a3041d410f408b9b046b3046e304957049a412e409c0978276013e905557056a02b9c9e0af82f82cb20b4a82d4816f80bb1b05dc02f2018000c0660c4e063c033913e0cf083486c1a4d06a417c1acc0d8006c6706cc036a11e0dc06f838119e0e4060e705f83a1a0e8860ef483c920fa083f4983f620ff0e10142f840b020a01054085b1fc21b10876043fec2220ef089d4bc22bc9f08dc423f0c256812dee12e98f84c9184e0384ec027b4bf0a0e2bc28a01452852082a010a83055802b0815cc0b3933c2d00169085aa02d91c2e390bbb42f95c301b6186057861a830e0c30fc191a864c11e1950e19d4478688034d41af486c4a1b5886daa5e1c0e0e0c07171873821cf2875019e1d88a7876c21de287801878aa1e840f4b23c3da01f00b787c183e59cf0fce07ec1880a3881f2208010670866843bc21fc4f888204544af118508dc0472911d37122033c492112604bc4a1f2f12c044b149f132009b419e270c4789e204f4c8f13ec0a18050dd146917c525b629702f8a75bbe2a248a978558a0f15903bc5780c57a9c58d1c59107f168f0b5217e2d768b6398bd005e882f94e2fd08bf6ade2ff4478c0018c06060b1187831887d8c57063311f18e771928a3c6590c65b919bf0d14235ca1b1246df9c6e0037208dea98dec06f6837f28e1011e38688e3818e5b23996e3a001d33d8ec88be3b561dc0477703c1e1e30479ecbf1eae2bc7b8763de0678f9923f001f8947e543f40478fdc13e3ffc5f9012081996f209d105d88400c8694af21c5721d832211489d0452e22aa3bc8b5922dd2bc8c004620232111ac08dcc47350791d06c9060c90b45f246373c91e8490c925424b00258e32664726be49c00c9c308f273c17c9e0d279c49f784fc064fec280123ca28128e54a551298137ca9d12af832b5015b58ae01ef2b9872c1632c2e63cb133658f296440b580cb6352d9016e915e5bc22e1717280bb2ccf2f7017bda5ffa303c4c210ff30cfbbcc43863305798d08c6b0cc73931f519110c980ccf03668ac348e1a51ecd2b46b749b0d93e6cfc9b648dce1cdd00ff375f1bba26f2a6702638274e0c070e438c74e485393b1cd227414679d1019d4919d53a76c1b3b794ef358f3c541fcf324cf3d0823cf5013d461ed00f9393ee4500ec80b2a078ba09d28280a0a299e843c422050884af422c50a4c277fe86ac686c443672200112a089fa47a28015e8acaa2e428bfce8cc4a3988fe90a6147ff48c62497124f8af496123d275094964b0833d2d0b696d2a6719be9a7aa6a129b0a4fa6d91fe9bdce9db0a7be8fea10ed7a84bba92c14cc153f1551a5556adab6515f2cb08e47ac623ad0c1ae158beb98d97b0e0ac46fb629d7bd91f48f6644db37e2cf12f7b3e295edc00edf2cb7e193ee1c619bff728d17dcbecdd7257661777225dd99782677dba33e0491ef8b29634774f92a83be50466f98abdd2f9ee9e2fafc125]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c11 : Stage 31 2621741930449711 → Stage 37 2565837241911766 := jump ([directGroup 37 509 65536 0x20001800200022800a00061001b000f15e004600270016000b40064003940115c012800a8005a40174c0198c01b000ee0080402100120804d9805298054002d80172e018c8067a01a22f807319e01d48078003c801f0808813e0240809300510ff014a7015230156405a002d6f780bba03109f80c7a032e9780cf19e034880d920366e037001cb00e8204008100a040c6041a021b408a36046e023a0124809750264014200a676056a02e801771817b9fe05fa6061e818f206580333019ca06826781ad00d9806e4037840e11039033c0e5903a701d880f236079203ff4101504100214011010444304564119d04b027c1368c138104ec8bc13ed053602a320a90055423c1590af05733059402d1a0b5282d6016ddc17005f05cd77c179105f04182ccf0612032897e0cb9b067547c1a4cc1b0106e041c200e1a838e01ce00e860770d83bd383c915e0f464783de383e715e0fbe83fc02000bf0809420b5088b044e822809f08af04782125a8498212e4097e42600132484d5827330f09d804fb0fe14580a550534214e28550215640ab842b5015cc859098591216480b48d85be41e172085cf8be175c617c40bf330c21431e36191a0c93065821a08678690035301aa486ae6c35a10dac436d50dbb6bc37761f0dec070221c200e4043c39605f0e79075d21d7a0ef133c3c007f0f1843c8cc3cb41ed00f8043f001fcc106723c41a08f10c44438110ef443ec21fc6f88882fe222488b3a3e23106235888e50473424125789243892a0498024de6250e12b0095884b1425bc2f8976ec4bf1133109afb89c022788627de8a218516028d2147c0a4b053310f15184549c2a7e2f8ac3056a02b808aea857a82c15b161763c59114f16584bc59942cdc167645b70c5ba42ec08bb81be2f3a17a245ed4af17c00be205f64ef181e0c16061e1c6200310e18b4462dcc6330df19167196271964719c84690034902f8d5486af5c6b33636608d9fec6ee837801bd50dfdf1e38e01ca90ea4b8ead23adbb1d910ee38be3bc41deb0f046c783c3c60e3d5c1eb90f7018f70a3e0463ea63f8fc023f128fc5c1e3f608fdc07fe1c80584048203a102319042884e443610790e00fe438bb21c917c8779c89294f228848ac1af233117c8da5c90488f24541232ade49bc64a0a92a98969c4b72262513143932024c90123ff26ac49bdc4f6827e04a219289b728e823ca410530294cb99e53885794e3a54007f9527254f695906caced2b6572b9233cae9058002c4b23cb1312c6f4b39ccb4612d2072d48d96c38be5bc2779741a5e5d3cd7975c0bb50cf2ee00a9ff97b50be5f658797e8260305798101981b13e60789834d1e61084798486cc3f1cc438cc781cc848cc864ef32d5732ea3334217ccd156f336f333f37341a4d28ccd2b46aea9ae7a6bc44f9b0011e6c4837401bac0e2a10f38b83396f57ce6adce8293f3a1d73af46bcee44cf3bd64f12caf3d2c1eb684effcf6cd3dd3d9f008f8313ea64fadc7e703f7a4ff3c7fa2402c50164816467a09d2828a47a0b228387b41e843d09a08621d7a1b3a9e870077a1e8110008862a22aade8a884fa2bc28af697a3c599e8f64a429d1e91784fa46c12489492e5250c93404a005fd31789928b7a659a998937a713ba7c311e9f78b7a806aa092a9bfaa8d2aa5e1fea9ec77ab8b8beaee2ac02ab1673fad182b6e257ae51a5ebb2db7af406d7e15d8289d836b6c1b6e7b1f523ec9be4fb28095eca26b2cebb42d11ed5e8b59fedb9cecf6e9adb826ae5a3d7b97dedcf8cef759b7801e23e14d24f9efa]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c12 : Stage 37 2565837241911766 → Stage 41 2508632195514187 := jump ([directGroup 41 541 65536 0x1000130009000520027b0015000e0007d002100111801218016800c4007e802100114008db004b002a8018000de600e48039a00f2803e25e010e6780450be012c804ca014000a9005f2018600c463c03305f00cd006c18070a01e000f3700f6403f4023a6024c014a00ae180b8805c9018000c30061d018f40640032a0198406ccc070803a880f0980f1a03dbb01ef43c0820af021c40888cf022e0126a04ac812c0fe04c202684bc09b502707028670294014bbde054697815a80ae00594816580b64af02df0170205ca02fdd818f00cb9034940d5d2f036001b321e06e003783037b01d100e8c076281e02078203dc01ef207ce03f023c0ff08f04004102d04364fc10ed0450022e208c00465411d1c11e0090804a5025c813036098404e0304e602880fe0a3a82a4a0aa082b2382c915e0b36e0b4082d2016a760bb8e0bdc8301bde0c30830f20c4a83169831e20cb0067230681034981a6906a503601836301b580de0838aa9e0e605f839c01d1f60eb2075d03b101dddc1e10c1ec00fc007e703f62de0fe6610c28441211102f844e82298119c8471823e108fb57c24189f091b424a9094cd84b7825f812feb784d002730ef09d804eda13f22f851921497b0a5073c295814d2853882a0d0a8c42a401550df856102b910ae970af042c141650859d985a1b85a302d2816dae16dc0ba030bbb05e882f690c030612218600c66063b218fc0c8b065c31e19803f867e83409c3520cf0d7406c4836a05f0db6436fcc37201b9c86f621c202f8714839001c9e2f8735039c07f0e7733c3a398f0ea02fc3a9c1d7c0ef4078521e6e9787a16c3d2cc3e041f380fd070fdcd880404048203ae207ca7882a3882d388402213e6214e10d1087f04459116b08c2988e38478112213122a44954c4b79c4ba0c4c802664135609b413e2772627de7f8a0c850711437451411464451df628f814913bc52782954978a5a98ac21de2b50160b4585dcf16420b4805b682e3817290bb0a9e2fd08bfd06079186dd8c3c06301c635b631e08c9199e3390778ce48679919ff27c6834ef1a2b0d36a35961b3a0dbb11e37588ddd06fb838101c2317c70e438ac1c7a71cc047348c74051f1d05474411d6dd8ec40771c8f1ddc0ef123d401eae33c7ae91ec30f70b8f8115e3e4fb1f32d8fa207d207f1f5d47e243f368ff01900b081f120ac720ce77c8368421e21167214e48611af21d24876043be9108889512266116e93e45c0e474023cb11f6248809248bde493e929009581c96104b32ff9312898a1262f726be49bdc4e18271513a1a4eb693c40a0b45f28321429a51362f946929e520829314a69054482a40d95240a9392a5ed953f0fe56064795860ad94cae4b657729605ecb0dd4f2c4c163443e5ac096c38b86c5c6c4797340bb019f2fda4bf8c5fe43051182c260d2984ca619bb30cf731024c4388f31243315c331684c6076630699283994f0cb3532f119d4eccfcd341a1a4e39a7f17e6a223f9ab3a6c449b2d99b7e0dc38cdce13751337801bca8df2e3f380e4e13cce179ce1a08f38f41cb7e5e73a03a004ea713aa71d7825e771db3c0f3bcf04dcf1513c6a4f3d9cf3da24f6cd3e6b2bcfbe0af411450cbcd0cd7687f044117445c5129c7f451917d14b88b04afa2e7b9e8cc4a36b9a39a290a2690bab7a50f84cffd2d08cf4b4e52ebc98010fa6281a62fed31dc207fe99c069a2c69ab6a6f291e9c6967a73049e9f0c10bff4fecda85784bffd46f4d48f952f6552ac8f5514556418f55a4756ca23d603158e3dad0c2b53e3fadfe3ae4939ec1443fb093b7ec53bb64ef59504cb36b7b3ab95ed386b7b5f2b9edbbcb7c8ae0066e09a57b8f1ae46257badbaf4d6efca547bf7a6e0c95e1cb98e95]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c13 : Stage 41 2508632195514187 → Stage 43 2461091271375365 := jump ([directGroup 43 579 65536 0x1c000900054002c0018000f00093800a0005d001a00100008c0053b002a400c0007060072e007c003f40105c0110c012c009c005127c016800be00620037200dee00f000844023360132009b3009c700a80055002c0018c00d240393601ce00f3700f6007e00408c0415c0429011f00941de02686027060276014300aaa02b280af980b2805ad01703017700bc80620031880d4980e46c0738c078c03de810080819020a702224089c0462023c011f80901ef024940980c09b7604e6027e01456c0a2c052002a040aa1c0ab85f02b22bc0b54ff02df017280c08061e031840c980654032c3033040ce4068a81a6b81ae181ae80d99c0dc903863038740f01c0f1807c1b03f0410080844778217810ecc1111045317c115808bdb0462d823a208f882441825f8134104df2bc13c4c14ad0533029a015180a91b054902b0b82b2015cd05787057e02c6816f905cd02ec017c4c17eb60c30831981929065c033315e0cd0833a81a348f06c0036420da917837c95e0e1a838729e0e384f839601d000ec883c11de0f0a079241ec00f7007cb41f400fbe47840002028c2059082b3bc20b410cce115808b84237011ee09084246c124284950251c12944784ba0fe13086135684d80270109cc04f6827d87f0a100510028c8147467851f2148377852aa1500615120a9d70aa030aaa42b205f0aeb42be12f0b3705a182d4816c06171c0b9f17c2eb9c31b90f0c80432350cc30666219de0cf006798be1a043f868238693034d41aa40d684bc36250f0d9806cda1b3bb0def06fba1c0e0e5b1fc39c10e93075315e1d880f20079255e1e8487a8187b021f060f9670fa270fce9bc3fd4c3ff14f10044402d101d23c408020a1b10599fc41d020f410a1310b6711222bc44c0c450111517115844578237011c6d88e38473423ec120944844245e125a093593e250e12ded8979b897e0fe261087899c389a617e26adb13683139823c4f1027f7b14289bc50c02a0062a484f8ab027e2b0c8aca8572515ccd8afc8585c2c3416310b33ec59b9ef1680716860ba06c5d8762eec8bc222f40e2f8017fa0c242310218ae0c58a316e18c046330ff19232bc654032c5978cb22339019d7319e60d00068a1c692034f01a7fd8d54ec6ae1af1ac346ba0c6bc51af471af646d7d2f1b630ddd237aa1c070e17a389b478e6a38e7721e3a3063a388e9d38ea023ada63b4d0f8ee3a3c6a1e5a0f3da3d181e962bc7ae43d801eff0f8a38f9907cf83f408fdfa3fc01ff110142406c20bd48304420490a7242a090b1a4330643442f90ef2be44404f9123b913a08a014f228817c8a5c45826458bb22dd11882465091b499e474c23d82bc8fc123f7490748f24203242da3c915124aa126d8be49d464b72e4c00931289901c99204c92e4cc8936cf3e4dee270c138d393b3193b6393ce393db0a00528854a298516028e81493a5296e52d494c80a680217fe53ca2f94f5254498795542555ae55cc957495e56224f95eb8be585db2c8847cb39059cfb2da5171c25d5e87975c4fe5dd865ed5b2f88d981b0c264628e315bd98b40c6986359b31dd4bcc86464c06799320ca58ccb10cccdb666fca799c80d104cd1a0cd36b669fc4f9a8215e6aea360e4d86d36c94dd613837738461c2a8fe724c392d4e600734839c8d9d44a762a9d9d1de76f3b3c0033d3b1eb299eff27c03279f9b27ea6143ff3f98a3cff510f40102080b1e82b0a0ada82fe5fa10028412a1101a14e10ae4d0b6085e46860a686ac97a1d6ed0ef08862445d1fd1331457babd173c8bfca31f1fe8daeb7a3cb28fd6a4221a4842de922eb7a4911250d496127d265549a033d27fb6956ae7a56f29628a599872ffd2d0b697c287a5fc17e9bcea6feb1e9c19b4e27dbd39e1d3a192f4f3eda806aa0925061a3d4191d438951335456553a533d52708f567c756ac757ea2c429acec99eb634add4d9eb814ae1b11eb8d897ae639bebf8db7b1e36d91f4ef651e0a5ffb3a6bb3bb2d2ba5fb64aedb3b5db4e90f8408]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c14 : Stage 43 2461091271375365 → Stage 47 2424219401916300 := jump ([directGroup 47 600 32768 0x10006000e0014800c000d7002480130016400c800d800e200a1005a600c1006867803c401f99e0138015c0160c02d2017900d28070007c40420042ec0450048004a2029402a402bc02ec034101b260390cf01d5b01f801fe978117408c0090204a5c09600a100ae205ac05b0c0b880b900bb80c020605c0cf381a233c0d800dd00de00eda078c079007a89f0414042004220440822e0234023741220129b8258413213e09d904faf782850288414b815520ae5057e5782c102cb3fc177382f2d82f74184a0c790669b067206a4e0dc1070207382f83a241d7ec1dea0f300f6d07ec83fc421b02208229ec232823421200c2418252825a384c23099084c98bc275184fb2bc28a028b214ac14d41500af0aaae157361584ff0b05b0b164f85a91fc2df185ca42f7a180cc30639e184818950c800cb086600675d86814346835d0360a1b190d984f86e406e770e0097873507392fc3a703afec3bd0be1e3c1e788f0f500f604787b4d87b607cb07d2440204082207d10807f88432bc42684280444222266f115e88b83119411b888fb090053c4882245424b424b9127ae2568cf12c03f896f097e098a44cc91e2670ef1387b13b089db2fc4f11be279d13d413dc578a007bc50a050f051f229205f14968a5077c53619e2a302a542b0cef15a862b80c5730574857c0589a2d0d16da9f8b9445d822ed4af177017c4e305831d91927b1932678ca831962632dc33648f19e08cfd1fc693869e33e35e836308f1b20978dbf4fc70d18e2b31cb68e74473bb8e862fc75938ec40ec80ed30f0417c785078c079807a30fe3d249f1eba878f7847d007df11e3f011fe01ff3b2058206620ac64201210290a77216c2178218490d1d91161117112517c8b3a45c5c8c011e46512340e47e048f4cf24846498124de927512c712de497689a3a4e348f275093b049d989f80a2c251dc520052a92958652e053048f29a894ee2bca7aeca95395404aa28ab81959f87cad431e5730580d2c162c2e2c4ce5940ef2cae96a516d84b748b886cbb08bc595e5e745ed45f29ef2fb23000e607862d0af316a662dd324c32603264af994417cccda66d366720ccf319a0d1a204d340d3855e69fc6a5135529acb4d700d7126c1c6ce86cfcef36b0479b6c737bc9be41be81c003381c385e9c542bce3a93e72e48f39809cd21ce3d9d0173a70674e87503675250f3b103f9d8f4ee38ef16cef599e780078708f3c783c96e79793d089ea047cf686cf76b1e7cb07cd9cf3f389fb093cfdb15e7ef4cffc21e80208040d080108b284e5d0b510bc90bf90cd287d887dc88b145baa2e4517fed1b828e3147347fa3af747b8a40974830484469120917893005f49ac49b6a541255352b792ba51e960096114b72e96f0972c984cd30b131429e99c09b354db24dfc4e0c87a710da730273c74ee4e9e214f3e4f70a7d054000bea1b9d443146911ea4b36a4f4a53ca559534647a9c429c53538e53fc6a854a938d53da9eaaa0aad4d55b95622ac4556acc7ab5c2b6523d5d26d5d52af036af818f582057ac29561b961d6d6441aca035a319fad6c6bd6ed96fb9ae442e7235d125d80aef953d7de3b00a58129b051360ae2fb10b23d8922c4d4af659a65c077b345337e59e36d9f9ad000257fed0b76d158d2728f6978b4e976a406a7c6aaa6d6809f6c0087b658365b27db3f1b4b9b502daf8db956e1c87b7205ba09bca95ede95ff7159b725a3fb99617dd0d95ee8836e88cea70ead1dd9111eee50de4b2f28d794a67bd2c77ae86f804cf7cc86fd808f7ee0bfbd2fe097a0d56e12730c172f8661e7c3442be1d6b0efcef886471131129eaf8aa257c60063839c70d78f60908c4fc851dc85dbbe4ca93f2990227ff2a09e54a255c91f2ca12f062f9a32f7cdfd678f11f3db1a076d0c568a604cffe8e525f4fad3fa7e2d40154676b4a9df64056fb21097da2d23ede63ddba6eecadf78edbcbbbc216785353fc2c047e1a8d3f239394a779d352fcf12fba19efee7a67fbf6]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c15 : Stage 47 2424219401916300 → Stage 53 2381106619971977 := jump ([directGroup 53 564 32768 0x8001000717c00500083801623c00e0be0078bf0042802570050e00b8c019a00e5c01e200fdc0212012c013900a400aa60174018001a7601e002080229011a0126012c014a015680ba301806033d01b280dc00e800ee40799be03dc03e803f3603fc9f021c60475025a604e102762f814a302a002b202c002f00306819340d3a06e40708070c0720af039881ced81e617c0f500f600f699e08280850af0456045db0462608dc090009240940095904da04e6827d3050a82863054082a3305643f82b58bc15c95e0af1057c2f82c102e2417320c000c787f064a069e8364036641b801bda0e05070a071c83a01fc1dc19e0f195f07b683dc03f441ff820ab84244215021b6c21d822c822e211a012497f092a849f426311e136013a909f60a3ef7852870a5c5f854942a82154dc2ac02ae215850ad4858017c2c8a1649bf0b2e859b42d02168c16a816b016f90c186f8625064c5bc32898660066606728bc3416c346a1a450d4c0d520dce8717072323c3a221d1c1d381d74c3af83b121db01ddc1e310f1e0f744f87ce43f383f49880a0813d8834710bdb10e010fa2f8889088b089171130117211a088e593c4891891b091c09343129012b1b12ba12fe899c2bc4d584e06c4ed84ef93e27a827e514968a6c4547b8aa81fc55522b210f15e0578b132bc5a022d187f16a4171ce2ee362eec2f085f17ca8c0327c60c21e30c0310118aa8c5ad8c60d8c6c0c760c7c27c646a32503264330cc6666c675234f035991ae28d9837c6db237191b908e040e1a31c381c7a478e74473b874023a7763b111dc063ba1af1e2a1e481e8c1e92578f4b0f570f600f9947d007ec23fc4402c40cd20ac20e8a790904853887f19e44888f2298915e23c8c408d008e391e47b1c8fc09150916892d1be49f04a392532258e261026a226ac64e012707bf938d7273c93ab6bc9ed99419c3ca142de514dca400be52445279ca716ca758a770a7a8a920a956cacfd9e56f92b924f95f94b058b21259b85a312d4a96f323cb7c6cb910fe5cf85d3f65dcc5e75cbd00bdc0bde0bec8bf3260106018606c61086120616061b53138314698d817cc712639d0f3201b32229930193223cca239956332fa666636666d334299b41a161a284d1a2690134829a7fa3cd5226ad5cd5c0d800d8226cfccdb18dbb11e6e7137e6e708070e5393c3f9cb61ccb339c0107ff39e43a02479d4c4ebe0ec7a767476993b8e3ba09e004f07a7870ef3c6e3f9e5a1ec01ee14f7699f0e1f3e73e903f123f2a67f5c7fc90f40204026e81194106410aa0df1fd0aaa86105f43bc43e85fa22934494a254513028a0d2f456646644670a36551d7c5e8f2c8f3768f708fde4f48b4a463524229244925c93789401d2986d2a98fe95a14b72a628532f93401345b5e9a609b354dfc2fa73d6bd3ad93bca9e7c9ea09f009f418f5028505a2fa86e4bd44d9a8b028e15bd4ab2a5a0cf52e0b7a982299729c557d5002a89154f6eaa68ab6cabd9560056065654ab453580eacd3567d96862b4a36b61d5b1c5b825bee8fae382e7235d0677ae9f35e745f3cebef16042604ab12a3198363bb3fb21f327d09bffb288365886cc009f66cdb6798682497b48f5a6593ed555dac311ed750d824d8896d8cd7b74d381d5c176dc2a9c41ae2912f718eee3e87f73aa73b9b73e7b7446747ebfba66375f0bca33d095ea42f5952f7e6c57bf70091ffbffc67e02120d3ee12bb1075e22e0bf1225e2c511f17d38f8d19b8e0e9074f21192f90b4724f8e4a0b2894e53c9ca944c7539a09b9bca737f59c0ed7cec3cbe80a2df44288fa3094fd2f6dd5296be691f6031ec9d6f085b950422fff96748fcba8f99188fd6e8f009]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c16 : Stage 53 2381106619971977 → Stage 59 2356436383010152 := jump ([directGroup 59 626 32768 0x19000e001200148780104009800c25e006c007d004e8028003117c01b98042402638052402b802db805ed8060700c8e019900d200de00e000ea00f8601f80241014a015880ae30162017080bb00bd00c300d21fc073a03dc03e85f01fe02108109408a008f38126702580264604ed027ee0509028a815637c0b600b880b92060c0618af032a0350035c60709039681ce01d801e601ec01ef01f8d8204021102264117811a0be08e9c11f209248f04d0578271027d41400145a0a6dc15213e0ab0ff0565b057082bc7057c60b59c173182e8417a6c17ba0bf5ef061860c6c0ca9065c478330419981a720d7506e08385307440746e0eb07f0770e0ee8c1e4983d8d83e703f417c1fb82000be102d082a08542f843330889b08ca847b047e3090084897093884b042606c26b827c028f829913e14d20f0aa0778555055930af8858b42c882c902d2216db617110b940bc00bd085ef4bc2f882fd2180f61848af0c300c38864030ca2e19501a201a350d200d382f86ae06c170d8c61b541b590de086f61fc38069e1c081c310e46872c70e6061d401d4dc3b603bba1e1c5f0f1e0f307f879e43de03ff1881044089881631056620e910761080884d08620876087f0888444595e2275117811894788e8312361242ef892d092ed895133c4ad1895d47c4bfb89be44e004e7a277cc4f80be2878288114488a290a2c0a4817c525852b052d052e229982a0c2a2515188ab0c3c564057018b100b5845c89be2e5362e5c2ec1179bb17ca4f8bfd318068c0f462b863c231f0c66019e3330335919c819d48cf9467e869221e352035a035ed1b32578dc523c6ea237b438511c468e2971c70678e460e521fc72da39e43a008f1d101d4c1d4fb1d641d78c78ec4d8edf33c777077da3c543c603cdc3d185f1e968f570fc047edb9e3f70c7f387ffec80a0818083a15e42044219c848085e243304360439043a443b12208222e22444f913a2bc8b888d0191a37239423fc6480cc904d5e4831244292361243324c0979275128e129012bd725c8e4bf04c00df2616930c3bc987898a21e4ce126a2935c4bc9af99e4e784ea05f279c6793ec142e5fca1ba510f65280ca5f0a6a6ca8c0a93a54c5ca9d254fc8f2ac8957c72b2095bdd95f0d961d164816502bcb3625a005a3c5b00af2dd22e042e7c65d012ed5b2f16979d32f6a7f97ca33000983933079879848185b186a1878187eabcc43998b44c648c698c710be639c6468652c65d532efb330c7f999b4bccd08cf02678c6919348e9a684d35269b4cd4a11e6a906abf66b946bc5360e367fb36d9b370e37409bc133cdf20df426fe5381c9c201c541ca41cb61ce373a14e74e875e8ef3b3a3ba03bb83bd3079e1033c909e5e17cf6195e7c747ce0cfa20faea7da4cfc00fce27f31402db410a41eae84312f424ea163342cce85a942d82fa1a221c92bd1149133115128aa94560a2ff3461447a32851a0a8d94d1b9ed1cd1a3a651d991f011fa122d29245497a49fea51b52983a53252cced2d3a97314bcce992899309a854db2e9bf94e2a3fa72117d39713ad9a76653bca1e9e20af4f1a47a79c1fd3ef140d2a0b48f50c051a251a4c7a90443d4a035ea5f4ef532e2fa9c75503951e13eaa28abb4ac0d5676ab56c3d5cc160a2b0a55868ac79564eab3b15b4aaddb75c0117ae052e72574aabb2cbb755df287af082f2035e68af5935fbeafeb2bd812bb058760e06c33dd86b1b21f7644457b2b95966d5ecbc4d99b3b3403358db36f59e31a811abd6daf121ed7a0d9605f6cb6b68d5b4e93ee04e4f705cb883e3dc461c942e4c4dca42e614cf732c2fb9f35d44c9eea497656bbe6dbc275ebe9fef6cd7bce6fbe0e17df0baf8d57cd7b809a67c0986080b05e982fec1a717e16b30b7d8822f1088e218a28c85effe29badf15ed17f5ef8c2927c63e93e3f761f26019307b937ef282b728948f958877cad71fe5e9b9f36da4f9c8477ce9d79e3dba26647d1dcabe90e9d3a923e9ea354a4cfacec5fd6d76bfeb618cefb15bbb166103ffb240da557bed52eedfa854ffef6a37fd50fc351bc883c7e52c93f2bb3e646]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c17 : Stage 59 2356436383010152 → Stage 61 2329517890043145 := jump ([directGroup 61 593 32768 0x199e00180020003b6003c0075004280234013a00a400c05f00640070803c003f4021002218045004ad804b4028a1e01a001b001b801d100ee67807e0081d808dd80900096404d8be02e402f002f4032c8f019801a480e000e700ea00ec407b19e04090208021c978117012201264095b814040a6a05600578c0b100b995e05dc061806305f032a2f819a40ce80d0181a72bc0dc2071cc0e40be074407500771c10301090109b821c411881290130382840285028a028bd82a34bc15601588be0ac8c15c41e0b000b040b60ef05bf4782e4417297e0c080c3c0d340d4106afb06b4836b037541be81c06c1cb11e0e60c1d427e0ed80f2760f6107b4080af7840b420e8210021e82209de116508bc08ca611ad092a099c09cc0a2085120524052b70a5c0a6c0a8ce15501580ef0af00af60b040b23af859705a305a94fc2dba16e10b8661710c2e802f0a17c01802bf0c180c1e0c4117862d70c64863b063c17c32ccde19d41a4d0d487786a537c35a19e1b301b8c5f0df2a7871c0738074043a1a1d4c1dd01ddc1de81e150f4287a907b670f780f8a87cb43eb21f750fd01000102db103e10788843442db888271110112862280cf11585788c008f0447b8fe23fd121c893e312a212b467896044b922631136889c309d47bc4f393e28148f1428142fb1452bf8a83454938aa631560157215be8ae027c57318af50b2131650978b400b43716a462d9362df02e05173fb177062f9517e61804578c080c2433c61838c4a0c4e4635b8c72718fc8c8d31932194419622f8cda3bc685a1e34412f1a5e678d38fbc6b886c006c638daa46d606db6c6ea0fe377437c91bee1c301c5c1c8c8e5b57c7386c74e87606c7728778878415e3c8cc796879823d403dd0af1f0e1f2c578f9b0fbcd8fdb0ff96bc7ff881199026102810fe3222622549130114c3230a2310233891a332394a791d011d312114916a49ac4a1f64a5925322544e4b004b9364c2d264a933113411356137f49c1993982bc9d809df09ea24fedca021fe5028507052ac52f929992f94d014d2d94eb1fca8719512152f4aa68aa80ab1256436567c5700cf2ba447965c4b32b96804b47c5e5a505b1365b445c012e2077971b172e4bb0197a017ca17d91805181e182c4c198c376cc3c26204ef310e3124989518aa4c868c990cb70fe67406800ef342d579a2b1a36334e034f035869acc4d6db1e6bd06bdc6cb1367e66e7366f01cde10dead5e6fe47148af38b89c704e3e8e4a19e7263672e4ce65a738c742b674c53a663a9e3b8067788cef4277ac78152f3c0c9e4b1e7b1ebd1ed173dc0e7c0b67cb07d90af3f17279fb620132016202450159a0492060206f34260429aa1983434443906877943c2a21177d10ca8a5c8aaa3f45ba45c45fa2fa5190ba33c235823d82400241d2423243593d22d11e91b369295d255293bc8f4a384a5857a553da58052d391e96f14b96a5e374c3c4c60a64953669de9bdd4e284eac2fa78dabd3da29efd4fae5fa7f65400aa100d498aa53ca770a7c36f556e55aaeabd955f07fab1137d59baaea95773b57ea47ac002c075625ab39cb5655b0ead8c2db053d6da2b8154f5c806ba545f5da31faee5daee643d7e86d810ed8873b128314658adac60cd90fac93d64e647b27867d94b35ecb54cc8d66cc6ce6567b7b67e7b68ac68c268ee6910691c47b4bc356a35785ae7ad8256c1c6c520ffff6cc71fb68d76d44b8305c2aae3b48f73f0ee8285f74c2ee9892f764467bb8e5df695ef03f6f30d7a26bd7d33df0e6df18afadcfd4f6fd697ec447c0881fe0a2b062d8368c1c32fe0f51c293429b615c95f0d9ce1dfb0fa05f87fac5ab4be35093f1c358e7ef1d992f8f16f1e58e3f595f214d930b27ca6487e541330648f9b092fcde74be7acb40ddafa092d08a0d9ffd1a27a3f0e7d3125beb7695f5c5f762b5b5d3bb7ea5fdd5f8ff00ebe302]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c18 : Stage 61 2329517890043145 → Stage 67 2304761565052393 := jump ([directGroup 67 616 32768 0x447800c40071800f400b98018401000108011a009c00b000c800d50072803b401fa1e0121009c00a8e01712f00c600cc8069006e007a40433808a40478049804b21e02605f0136014880a54058ec05a11e03200330033cc072203a803c901e67780f5407e007fa0410c088808f8090381264bc094a04e005240535c0a900ae00c1b8188019717c0cd00cea06a4c0d6981bc40e580e7207445f03ac03d0e07b007e007ec0805041a041e0420821b53c118182340237411e012d2096caf04bb278264027002760284d82972bc1540be0ac87f056a058805a59782d502d8305b260b7dc171017720bc00c0360c251f061c8318031b419013e0ca80d040d5d06b406c006d606e883813072660e7107545783b103b641dd6c1de91e0f500f74c1ef20f810810840d2bc20821089087ae113011401164124812801290df0972a784c404ce23c268184da04df4273184f504fb1fc287a144814590a688536054087c2a482be02c16c2c582ca02cb21680c2d4a16b16f0b6e0b944f860c062057c313a18f90ca2e19510f0cd0866b066f30ce40d00e1a290d26e1b30c36d8372037393e1bd81c947f0e702f873a43a183b821e010f2e0f460fb40fd05787e930fd8880a082a082dd8840086044411889131140c788ac08ca08cf4472a23a111ec578938d895144aea25951300898644d0989ab33c4d7227a427c0c4fb22838af1433878a204514051622905149e629a3629dc29f07f15008a8f454d22a74af157215768ac80ad727c573057585868be2cd82d202d6c8f16c016d88b8145c717e2e691776178e2f8bea0c030c1e0c24461a98c4e462b99e319918d618dc8c800c8dd8cab2bc6568be32dc341d1a161a28e34691a46e36611b361b6a1bac1bd9b1c201cd28e790e7e0ea63bc754075d07698772a3c01c78723c443db03e051f722010901d10201086485aec85b11e431121c02f90ef10fb43c8800888088939128114c1151d91581184d91a01fc8e36c8e6991fa1200d9209122f3246c2471b2485b24de779275d9287494b09586c95e8961392e612fe72610e4cc9269826ac935f136849c024e184e784f384f684f71ef27d87793fd140dd941914303288628a42998e53c053e48f2a30952a72ac4957b158015864aca8be567c56a12b7b9795e023caf60afc257e4cafe0b1499e59109f2cb82cce4f966e2bcb56a5aec5b105b1765b8c5c00cb886cba00bc71979a4bd78be20c028c16260c060cd0f30703084985d4c30261b861f92f31384798ec43cc7c1fe64c8cca2068ffccb2265c12f32fa332a33a033c033f49a09d9a4c4d2726a406a513564a79ab87bcd7a26c2d365436be36f63714e6e330f37509bde1c074e1a0e1c0be71488f38e03f9c8c1c8ed9ca4d9ce01d004e8525e752475393ab4479d6023cec417e7643676d53b8f079dd01e351e6c1ea773d5c3dc1b3e043e4a3e89b3f2a67eb50f3f709ff174000a02120242046502490262821541402fa10274219b421e427c3fa163da1ab21b021d817d0ef3a1f65104110cba21c222c5160a9e8cf08d5146d277a37023be51ec95e8fc33f495049ce49f0a51f34ae84b42a5b9260026132672268b26cdda6eb539093e9d389d41d3b913d21de9f5cd40414052a1909f50dc51cb67a8e8549893ea53dd4bb05dffd5126d534aa9c76a9f955aa5632ab372bd5ae2ae745f5794abd727d5f916003acae5657bacd82bd67896966d69f96ac96f32b8c50f5c70ae95daecb5772baf2e2f5a57bc17c397da93ebfad60be614f67b0fc37d8942c4d62f628c2fb15b2bd8e22c80f6c86564723fb29659753b32a27d99c999dd9ed159691d07b4d05a878fed580d5e0dae26db182dacd6dbaedc38dbc02df656fdeb8015c1fcbee2a36e4848f72d8b99343dce41cebc5ee82a0f74e0bac55d8abbb2247dee9a1ef8a05f7dbe6fe71af807a47c0d060eb3c1ea61a4a5f11cc8f8cc867c68627e38f95f1db58f92c7f9dc85d4be509ee593f1f2d7372fb59856cde747e77ab43cde89334ccf754442d7ff5aa4afae6ad9d5]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c19 : Stage 67 2304761565052393 → Stage 71 2282023305411263 := jump ([directGroup 71 616 32768 0x80047000c8009000d3001e00200026003c6009100628033401d001e8be0118012c01440160016900b660181c0356c03c003ca01ed00f80104e0228c046804a004c804e20281014a602a002b85f015ee02d3602f402f8c061806800726c073b80ee407a008020408040d021002226045d0f0231b023a02408121012d0136014a014d0150702a9b02b26057102be02c602d2e05b805c85f030c8196019e703444781a840d5206b407009f038403a881e040f26c0fc00ff208376084dc11001130117811c011f20911048e8249024c412681292096c09a104e004f9b050ae0a192f0534056a05880597b05a082d602e0705d005d805dc05e482fd17c183a0c3d064a065460cc00cf00d74c1bc0be0e380e81075883b1707640774078283d84fc1ee20fad07da3f83f0d83ff70828083461081085ee10d908d647847417c241824aa127dbf094884b6425c82600261826ba13601380c273213b013f014050a3ec7852817c2993856205730588058b42c90fe1650166d0b526785b205d0d85d305f12bc2fa82ff38604d860f062530c6c0c9057866d06753bc341034583488352835a1de1b041b6d0dc80dd086eb30de047870c071570e400e58a7873070e6c2f873f074e2bc3ae83ba6c3bba1e612f0f8a7f87da07ec43ff0401040b040d2be207f620d3620f4210d109a10fee2209111011228788984450845c846e0be23dc24b912c0899309a609be09cc09fc3141c8a170a1e0a240a5f453418a8071520e2a491572e2b202b902b9915ea62ca02ced168ce2e38bf17348bbb45e08be2f082f2362f4117a28be50c03d8c060c162bc610b8c30461a063e0649b8c940ca24658a3340c66f233a0c679a33f43450cf1a4c1a781a82635411aea635e9c6cb2366d1b8c1b901bc21be4578e100e1a1fc711a38a4391c3a24c75323ac03b943bac3be83c551e5ae3cb83d183d2cc7b018f6c47c087c431e3ed03f403fc43ffcc80a2406d2046904510504bc82ca41c52120213090a710ae10c010c548706c89108a0245c446204678c8d188e508ef88f0247f8481c488448b5247a649085f24a424def79275128e12a512b412ba12ca12d0d93143264747932472670936013ab49d809d8a4ee44f384f5127de64fedca282514c521852a853ac53e05448ca93b952a153a158415d915f02bcafc8be580d8f2c88967217cb478b5225b145b812eb8977332f2e2f5a7797b517bb17ca72ff43008303e30664f98394c2b8c2d8c91a650932ac2f995a4cb10be65b866036672c5f33cc5f9a2b1a5e734d1b34fe35409ab82bcd7299b182bcd9811e6db1378266f786fcc70007021382e4f9c56338fa3924e735073913a20879d5033ada479d744ebd0ebe19d9dd9dbbd9dc773c0ce78f13c806792c5f3cb43d043dfe67c387cec7d207dc87de07e24cfcf27ed93f7a3fd5b3ff03f9ffe2017202c50226d024903428277682b0af4182e83387f422db429042d4a179217f74315b439268779af43be4422443a47a2243445907a250513328a88ef45664fa2c5745e44610a34137d1d9a8f2dd1f02910091c09f48ea493e4964692d0935b694388f4a604a8bb4a94a56f258a34b42697694c02a64d53316d33cba68253d356139729d454ef247a78827b8da7d82bd4002a11551a2531257a9e5755345546aadb2b003565eab65dab9b55db95f21abf55603ed60cab0ecb20cef594e57acf156bb16c42b7855c365fae892eb435d96aed1577cafebd64cf5ebcb7af702fe32fe530cd73d8876d90cac87c8f659065deecca9675267b3d233ee27da35eda3bad2c56a22b57923dae22d86cda74db956f6dd46dbfcaf6f4aee119dc7d2e6776e7558f73c9b73ceba627753cbac527de6491ef3717a12bd235ea5bbd7a2bdec0bbda25f0fb02948f83e8c3b123e1de3c4265be239bc4aa389fa7fc506462477e3a0b1face4e725f284d0f9510cab93be667bce3a2be7e484effe84bb432d2fa1a6f4429a443ba7e2d443dd50b]) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c20 : Stage 71 2282023305411263 → Stage 73 2253430708876103 := jump (decode 3100000 71 1 0x546ae2b1688f2a662f922a32fc4b21fb317d50e4facc478b1fd6b5db1ac689f3bd25db87fd86d05f3516b2d4ed54599957acd59327d6b988f7bcd64fac532d2f35644b35a1e6789ac8af34b59daf287aba57a2faa47ed68be57bb5b6967696bda355952bc878d6acef1715db525db137b589f54f5c6fa8516d5656b733c359938febd8ed6478b17dc3f8d3b4a67c2a9662cad0bf2d45fd6a7df6d078df59b6bc9d9ba63b71ad58f457a6bbb33cd5647aeec5ac839ab6cb5fc5f3acc307fe8fba667983595e57aa97acff9b8eb7a2fbb5a15b52d8f5423d251ac478b7a57ab5a5accf2d565fab3bc67ad5b2f65d658be966799593e13e58b5ad17cda5ad6c7baac7f23d6acb34ba57cb56bacad66e4b535ad2c2c7fedad6647ad6b5a3d6587f1fd2d6ad6ead65ad693eb5fd6ebdad6eb25eafa6b5ac5f35ad5acefdad6b565af6ab5a99df5ad6b56b756b5c3e6b5ad7b5ad6b095ffad0f5ad56b5ad6ad6b5acd6b5beaf5ad71fd6b5ad6b5aad6b19e47ad66b5ac8f2d6eb599eefacb5ab7ad5af6b5b6b5848ffd66fad6b5ad5ad596b5acbf35ad6b56b5bde2f91eb5ad6b5a4fad66b5ad6b5ab5bffb5ad2f5e7eb5ad6b5ad6ad6b5eccf5ad6b5ad3bd6b5ad667ab5acaf5ad6b5ad6b63d6bdad6b53d697ad61cbff5ad6b59ad6b5ad6bbbd6bdad6b5ad5add6b5ad6b5ad6b5ad6b4bd6b5ad6b5ad6b5accf5ad6b5ad6b5ad6b2bd6b5ad6b56b5ed6b5ad687ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c21 : Stage 73 2253430708876103 → Stage 79 2234138221546719 := jump (decode 3100000 77 1 0x75b8b312f59de2cd597e7d8be46ad5b52dc578b61fd5165ab6565d644795b97ee57a5ec98dbdac758af423db13eb98654de56b27d0bfb34c9662f95e47d1658feb75bb0371e625e39cc4e296deef38f8fb9fbadb748f1a5a17c64cc2d56643d60b1855fbdc8f32d1c59995e664f1c23f629a57bb461697e6878cd17ac23dd62f95ad69acad664bf63cb756593a97562f1ec5f21336f65a5b94f77b2adeef9de2fec2115595ead6423dd9994f0bee47f11f2d13e7b5ab226a51e4cc990b2ddcd6f7a57aeb5a4f95ee17c8fdac579de578fe5959629bb59623c7f17e0f4cf5d67597ebaf6e6ead6bba62bc67adc7791e66b45f30f55d64d6b2cb347fd7f6ab73bcb6c88f56b16b5ad6b72d1ac8f2b5aa91eacbd9965adcb356b5b5ab4bebd5b9eefacb5ecddad6b565ad648f5ad6b2d68db59ecd66ac8f57b5acdd56eb5ab2bd7b45f4d66eb5ad6ab5ad6b5ab5ad5ad6b76b59d6b7556b35acd7599e2fad4b5ad6b59ad6af9d65a9ad6b56b5ad6b5ad65bad5ad6b5ad5ad6b5bd6b5a2fbab56b5ad56b27def59ad6b48f7595eb5a4facb756bdacd6b5ad6b56b5a57abad6b5ad5ad6b5ad6b2bd6b5ad777ad6b87d6b33d6b5acaf5ad6b5ad6b5ad6b5ab5ab5ad647ad6b5ad6b7595eb5aeaf591eb23def5ad7f7ad6b5ad7b5add6b5ad6b5ad6b5ad6ad6b5ad6b5ad6b75ad5ad6b5ad6b5ad5ad6b5ad6b58beb5ad6b56b5ad6bdad6b1fd6b5ad6b5ad5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c22 : Stage 79 2234138221546719 → Stage 83 2204755740231882 := jump (decode 3100000 81 1 0x16992f5a9316254d77635774578d626513bcb11e1d6ad1fc9d8e35b9d6d6af73fd6b2ff643badaf58658fe5693bc85f5acc7396b5beb15e8bfb2bd588f1dad637d1dee5df5ba219e517cfb37c5ecceb4c2bc9db0c579bad3fd23dd5a3fed36c5f25e47ab1de8e113e47bb53acdfa22f591e93fd6ad6b6c77b65876ef4e97362f94491e8bf5ad664df59beace56b5d1aa734b52f4690f3acb99e75668b497e8ad5d717bad21eaec5f2b32cb1cf3895622f9ad48f777e9ac2f96b3c4795ae6f5b2bc93ca8d37a61ad659aa6f667095e26784fdb5560df21e758fe8b32b5a337c4fbb32c97aaa67a4af591ebf3cebda9791eb5fd65fba47ad314e5acf6eb4efabd962f9d62d6ad6e7a1ab5acef2ccf35ab5ab5ad6e57ad667add5a5695fb5ad6eb0d6b3bcb396b5ad323dce5591e77ab56b5abc3dd6bd9de5a7f27d7b53d699eaacf6b57d6b2cd6ad6eb5ab56b56b5a7fad633d6ad5add599ead6b4fd5bcb5ed6cde6ad5ac8f5ad6ad6b2d6b5ab5ad6b5ab17ad66b7bd6b75ab5ad6b56b5ad6b5ad6f55ad6eb5ad6b5ad6b5ae4f5ed6b5acbf5ad6b5ad6b5ad6b5ad6bdad6b5ad6b5ad33d6b5bad6b5ac5f5acb5ad6eab5ad56b599eb5ad6b5ad6b5ad6b5ac28ffeb5ad6b5ad6ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b17d6b5d9eb5add6b5ad6b5ad6b5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c23 : Stage 83 2204755740231882 → Stage 89 2179831279230603 := jump (decode 3100000 87 1 0x134caa65a0d6b11fc8697a335bec58cb163d68eb917d1fcc9791e539e2bc2cc35ed657a47bb335d2e656b218785ac7a6f23d6da84b1ab376b7bf65bb11a1fb3b47f12758beaaf427eeb7b6311e2fc02fabac7b2b317cad76a657af677967d95cb5a8a0fe2ec9c47af6723dc8bf532d17d6d6a5e923c518cf52697aea9e569bee43cef2c8f3a48af317cd4630e57a9e6a3c652f0917c478c79a31ff60be3f89b2bcdd59bacc7f0ef3adb1ef6ded6ac791337d2b33bd60a9ff9cecac4b2473857b647aad9c4cf32d8bd6590f22fb958d5ac6b571ad6fd795791e2d07f4b2bd6b32bdaf592dd6bd98b1956b35aad45aaa23dd66b5ab756b2cdd6b35e56b56ec5af6b56f7a1eb5995eb83d6bcbdd6e323cb75ed65acacd65ab5ad6b5ad6b5ae6f2b56b2c247feb5ad33d6ad5acb775ed5ad6b375ad6b5adf3ddb8af47f27d6593e1a3ff5ad6babd65ad6b7bd6b5ab5ad6b5ab5ab5ad5add6eb58be9a7eb5acdc8f5ac7f5753595e657acebdadaf5ad6b5ad6b5ad6b83d7b2d7b5ad6b7ad6b591eb59ad6b5ad67fad6b5ad6b564facdf097ffb5eb5acb5accf5ab5ad6b4b5ab5ad6b5ad6b5ad6b5aad6b5add6b5ad6af6b5ab5ad6eb5ad6b5ad6b56eb5ad6b5ad610bff5ac337feb5ad6b4be8f5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad687ad6b5ad6b597eb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c24 : Stage 89 2179831279230603 → Stage 97 2161195524371987 := jump (decode 3100000 95 1 0x364b15e6c2cdadc17c9f0ee25e92162f8bacfb1badccb11ea8be5adfb72c678fea3cd4d76587f4decac9fa5bf267ec427cb52c9a65bdeeee3b74cf0bf67ab08a2fbab5a2faa6a3e8be6bac968cf3ed361df5fd8b58ae7796113ff16b32b5e95696e532225859ab37cef2bcd6b423cc5f7d98b2c4597b2fd17dda5695e8af5a8f844ee9b5af667ac479ed49f23d6b813735860ffd11e0be572de8f63d7343fbec6dd83f96b2dba6b291fd5a59dee0bf33c5793eb22ccf5867b9aed313e5798be43c13bff46e5acaf23d09ab3614bff592f33cb52f63f9d9eb32bc35ad35df52d65fb96b517ccaf56b2c5aeeb58be99e6599ab5647aebb48f4b72dcf5accf23cb58d1f5a17c96b36d6ad635d5ad5e1edabdacaf596ad666b5a5add6b5ac7ad6b7ad5b9f693eb2e1f5ad6eb58be77ad66b5ad6b103ffad755ac97b3eb35a679ad67fad6ad2f5add5f775ab5ad6b2d7b2fd5ad6b595eb5ad6b5aad5e3eb733d6eb5ed7b5ad6b17d6b5d6bad6bbbcb5ac6b4bd6b5ad6ad6b5acd6b5acd6b5ab57b56b75ad5ad5af6b56b595eb5aad6b75ad6b5ad6b5ad6b5adf6b5ad6b5ad6bda5eb5add6b5ad6b33d6b56b75ab5a4fe1eb5ad6b5ab5ad6b5ad6b5ad6b56b5ad6b8bd6b23d6bdc9eb5ad6ad6b5ad6b5af6b5ad6b5acaf5ad6b5ad6accf6d6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c25 : Stage 97 2161195524371987 → Stage 101 2148786304106372 := jump (decode 3100000 99 1 0x35add585d6e327dd54d42db65cdc3427c5ec53fdcb55ae14edb5ad62fae348cc6a4fec35647a5995c9fb75ad17c74ef4bced34d647d711a8942f927d51d3db8be58bea995ad6a4787f38af55f2ccb5e4afb6ab5bb62c4a2c5bc0a747f75bbd9db1ceb5bac75727cbf3047ad13e591e5995ab5967bc54f4a9dfb63c8f33d22c78c2f66dac96b58af17d01e3f2dd6b33c5b595e6e59d6376578af5dd2a815fb2d670c6363134e327ccb52d9a43caf2caf4b5ac927d19e46b596a87ede25accf33c2fac5ad3d7b59a95e67ac3582f9b92bd2d59af6b5edacacd6ad6a8d6b43da7799eb06fb367b99eb4af56e65ab45f93c96b93c7f35acd0f1dee6b63d6eeaf84fecd6b5af2f4cf2d6ad6e5ad68b4bcaf5c9eb5a2bd62f96e23d6b0fe3f9adcb4b59d9ab589f5565a47baad6e18fff582c7fe5ad5ab5ac5f5ab76b5ad6b555accf59deb2d6b46acb5acaf56b4fd6b5acb5ed6b5ad5ad7b5ac267feb5baebf5af6b5ad6b23d6b0e1ff96b56b5ab56ad6677ad6a6b5acaf2ceb565ed6b56b23d5ad6b5c1eb5ad6b5ed6b5ad6b5abdaacd66b5ad6b5ad6b5ab5ad6b5ad687ad6b5ad6b58feb75ad6b56b2bd68fad6b5ad6599eb5ad6b2d6b5ad6b5ad5ad6b75ad6ad6b5ad6b5ad7b7ad6b5af6b5ad6b5ad6b5ab5acaf5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c26 : Stage 101 2148786304106372 → Stage 103 2133161842661723 := jump (decode 3100000 101 1 0x57ed08feb03ba6647958ce4faca6ab74ff358dc5a529e298ed057acf6397b3bd2f0a2fa6f4b3bf2f526ec5f2dc4657ab528b15efb23deaf2e7995e6b591e59637f6b29363605d6ed1eaf2ac54cb5af60f1fd2cd6ec27d562fade17d5bb57ab75927d58b23f8cf16b738d63c5f4b715e778b23cb71abd58564f891ef7ac0ae2fb8bebf90f3bdb3a3d65abe8ef48be91e70f6c6fad43c63cd6478267ffd7ab027059ad3059daa120eb9c7f2fcdb5649ee2918c10bff5bfde5d2f2b33cbf09f533cdec97932ccf17d5edcbf76bb6e6b4af23cc2e7fe4cf7a97adf6b590f7d9595ac5acec7f4b1cb0ad7b4adda48f5a9e5795eb16a58af2f655ad5ed6eeab332d6cde33d6734bcd6b2d65a77e5eeab596a5ab63c67ad5addf4f1ad5ad6579acbd99eb5677acb596b5acef5ab5ed6b56eb59647ad6b2ad7b5ad6b2b56b75d1eb2cacdd6b2d6b61f5ad6acb5ad657ab5af6b93d5acb5ad687ecb33d69ad696b5ac217fea57ad6ad6b5ab56ad6b2bd65e9eb5a5eb5ad5a5fae4f5a1fbfbad6b535ad6b5ab5accf5ad4f5ad6ad0f56b5b27ad6b5d1eb5ad6b5ad6b5ad66b5aceb5acaf1fd6b5ad6b5ac97ad6b5ad6b5ad6b5ad6ad6b5846ffd6b5ad6bdad5ad6ad6b35ad6b5ad6b56b5ad6b5bad2f5851ffd6b5ad6ad6b5ed6b5ad6b5ad6b5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c27 : Stage 103 2133161842661723 → Stage 107 2118816015203994 := jump (decode 3100000 105 1 0x1b0fe74b54536b5d4bd62fab13eb7aeaeae4e8b5ad6afb8c395ed9cd24d2343d0ccd7b17c94fcb9aeb1a17cac2f99e2bcb5daf5a9b23d64fc9e2b588f1d6f1dd38bc59a23c1be77ac654f5a50bed796f9f8478762b354ca92bc8f760d367f6555dde25edbee883f9d45f3ac5f6c8b2be8f129ef7ec9fda84f799e8312662bac391ea778227fe27c39addbcb538ed6edcf43f6e2f8d8c33c5a6b6aac7f593ea671accf5a11eeb265ab37cef3b6c2bc8f55f87d6b589958fe727bb191ead2ae67a5eb5a35576e1e95e4d8647acbf1fccf2f0f36ad2f31fd6fa5a91ebd97eadd58be97f9bce47c88fea67917c5fd9be5a3eb5d43ccf59ad6b53cb4fc8f4afd91eb33c64ebdc1eaeb447ad5ab4addb707f5a5ab45f92cb5acc683bd323cb591e3fad691e2d59a57ad65fad5ad6b5eacdad6eb5a95ad575b5eb5ed13e67ac4faceb2dc5f2fd65785b8beb5ad6c7acb16b5ad6b5ed6b5bad56b5ad7b58eb5ac5f2d6b5ad6b55ab5ed6b5ad6b5efe58d5597eb55ad6b2bd6b5ab2b596b7759ab59cd62faf717addf6b56dfbacaf75ad6b5ad6b5add6b5acb5ad6b5ab5ad7b75acd697ad6b5acd6b0edffab5ad6b5ad5ad6b5ad6b5ad2d6b5b1eb23d6b5ad6b5add6b595fb5ad6b5ad6bdad6bcbd6ed6ebdad6b5ad6ad6b5ad6ad6b5ed6b5ad6b5ad6b5ad6b5ad6b5ad5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c28 : Stage 107 2118816015203994 → Stage 109 2107766485885538 := jump (decode 3100000 107 1 0x24489a62b0b7669c57199d23d6896679564348beb6e93ed7ece47b9de8fe7397e91e317d67b27cb0d6b5923cb6779b836db265782d58df695e2cc9f599617cb3553eaf16a79ac8f42b58b4b1dcf247b5eac85fda937c7f711972d4267bbb6a317f6f17d5638d2d2f74f2696b19fbfa9e6aee3599ea54f22fa4f99fe6d8f323f6a0c23cab1cb5668765bd5853f2d49ed63da49daf7478a5e3ab59562bd192d59eceead159d5c0ed0fbed25e87b9ac47ed5f56021e5ac56969317c8f2d6bae595696e3e8f4e0f1270b32d5e5a55ad6375f3d5c9f078ffd6b0ddc8beb1fd5bb6b5667acef63d6996996b2c75ec9acaf5ad677ad6ab37d3fccf5b6b6b4ef775a8b58ef57b6dd617d32c6b5ad6b5bad0b5ad6b56b7ad6b5a3eb597b5acaacd6b5acb5acd6b5ab2d63fab16ad23d65ab5ad6b596b59d99e5ad8f5af6b5aca103ff5aad6b5ab5ab5bdebae1f4b4ef5ad6b5ad6b7ff6b56b5a5ad655bad6b5c9e53d6b596b5ad5ad6b5ac4799e2fad65ad6b5ad6b5abdaf6bdadd6b75ad6b5acaf5ad6b5ad7b67d6ead4b5ad6b5acb5c9eb5ad6b5acd6ad6b5a75af6ad647bad6b23dd677ad6b5c5eb5ad6b5ad5acaf43c277feb5ad6b7ad6b5ab5ad6b58ffb5ad7b5ad6b5ad6b5ad6b58beb5ad6b5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c29 : Stage 109 2107766485885538 → Stage 113 2088230320521406 := jump (decode 3100000 111 1 0x84b22f923d336b45f19ea2ac62f847b95242fc7663ca595ea5615eb93ab539582b85f5ded6b59ab72d4b23d51b3e3db427bd1fcaf319e2bc266d0f3bd68f112457b8e6ece5b8be96ca305f2867d1e91fc277b96493c533d69ed6f327d58fe5acacb0e7ba8ab7a2103ff766329317d355c99ba67c1e6a76e634ada4d31e58c4cf5ad5dc8f23e55a8b2b2b4ef14ad8ac46d945af558b23d659ac9a2fa98d739c608dffbbf9d695e48ef59ac5bac23d2f2cd2fe4fbba97b1fc2bd5ad67efad6693e16f796578d69b658be5aeaf2def79af4f2bcb6d667aaaccff72d6311f37ab56b5a4fabda58be5796acd6b33c5f23d6b5ac9f2ad6647ac5fabe47ad6b1fd5add64d6ab4d6b5ac5ad5ab4cf163b9691e59ad6b2bd66b5ad727add6ad6b35ab596bdbad617df6ad56b5ab5ed6ead6b5acead6b5695af6b4b595996add6b5bcdf56b5ad2ca1eb5ad65fab5ad6b59ab5ad4f32dec7ad5ab57d65ad5ad6b58beb5ad6afad6ad5ad6b2bd6b5add6b5af797bad5ad5ad66b5ad65ad6b2dd65ad6b5acef5ab58b43d6b5ad6b5bad5ad6b5ddebdad6b591eb1fd717ed6bdad6b5ad6b591eb5ad6b33d6b5ad6b5ab56b5ad6b5ad6b5ad6bdad6b23d6b5ad6b597eb5ad6b5bad6eb56b5ad6b33d6b56b5ab56b5acd6b5ad6b5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c30 : Stage 113 2088230320521406 → Stage 127 2077014026740202 := jump (decode 3100000 125 1 0xd677bab42e566ac9ec17cae72da3fa4b292684bf6b1bac5f75ed5eddbd95e97ee7fbb1f8cf513ee63d99e647855ab40fe603edd21e8ef5d6eb559c2fad2350b4e2dda9cc5f6d45b5682ab739e5a9d63bcbb7747f1be2f99c6265d5ab46b29e4c6c886fbad564dd4f47f725bb472b23dc2d04fffdcb46ebb3595353484259694af5852b2d6945949f18beb4317c97f56ab2b562fa64af2bce723cbf33d36af939fe5b0c4cf3488f35425eb23c15eb73a9ab58baadb2eb58be5ed4af5a679ad50f1c2fad0fdad658bead1b6d8ded6478b16aa5ed3592bd5ad5965688f725685effcb56acd6b2d595ad2b756ba47a9cd19eacd6b5ab33596b595ebdbadb4b75acb5ad675ac34b5667aeb2d6b5ad6becb56b5ad6b5ad6c7ad6b2bdd6b35ed2d65ad6eb3fd7b2e4f596b7bd633d659ad61d3ff5ad6e5adf62c9f5ab75ab5ad6b5ad6b23dd6b5a9ad2fdd1eb5ad6b5ade57ab353d5f56b5ad6b5baccf5ed6b27f6a4fad6eb5ad6b5acae0f5accf5ed7b5ad6bfad56b5ad6b5ab5bad6eb5ad6b5ad7b5ad6b5ad6b56b5ad6b5ad5ab5ad6b5ed6b5bd6ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c31 : Stage 127 2077014026740202 → Stage 131 2058377391582954 := jump (decode 3100000 129 1 0x28652cb17ccf12fc2e50fe6834b50fe5a47ba46beccb30ff2b2e345f323d5bad233dcf0a756b59c58e6923cdfdad52be715f2dcbf291fd257bafa595dd85f99bacf643d3fcb4bdc6df671adee25789391e4c17c6fbb8be2cee2d73c0af4cef6376e8b4ef47c23c5bb37759ba23d23fad1562f91fdab572bdac1b56a2323d6bd84356f1d50fe5d61bb3aadf6562b6f17d589f0d12bdaf738ddc58d17d59d5ec7f252f17d0f2bc47d6678d76d585c5f245f4e2f9ac19b4d6f56a3c2f91e33caa9ad69617cac333ce57ed2d08b586b5ecac6596a6af6c7ab5acaf15e564af2d2c5ad2ad6d8f65ad6371e67ab33cd6bde917cafdaceb56354f566b16ab0ff5a97b96779ad4d96b56b59abd75ed6b1fc6b568beb72ad6b3bcf6b57d5ab5ad6b75c7eb5ad2f73c9ad6591eb5ac7f5acb5ed6ab5ad7b5ad56b74d6b5ad2d5ad7b59687ab55ad5d6b1d5ecb5ad6ed6e2fad6b5ad6b55ad7b5ad6b5acaf64f5ad6b27d717ad6b5ac2b7feb59ad6b56b5ad56b5bacb5ad5ed59ab5ad8f5ac8f3fd6b23d6ad6b5ad6b56b5ad6adbf5ad6b33ddbd6b5ad6b5ad6b5ad6b5ad6b5ad33d6b5ad6b5ad6ad5bad6b5ad6ad6b5ad6ad5ad6babd6b5ad6b56b5ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c32 : Stage 131 2058377391582954 → Stage 137 2045945300427993 := jump (decode 3100000 135 1 0x12f28cb42e202bea67ac33d654accf3362f966fd8b1a77a4cf2d4daf647a39b7bc3fb9b8bee4ef72b76dac2bc0b3b1ad631e13bcb27c8edd305f0beb9a2fec7f54b7ec2a3c75ec5f175acb673c22793d34b1e9d1ff62faadb55b32d6d96ad2d9ca7ee19e764795bc3ab0be42fb9a56f5a9ba97e345f4adcb56733cd95c5786e50ece7fb0a5ffa8f48f13e40bb42fb1e8d97d9e4483f8cf361bf343c6f79895ab37c37317df7b5c0531188f73acd3b563c74a5e7795ac95e485f517ddddd0febd4b6d68ad58e7ecdac63ddad6ea79fe8beab27d476578feafedacad2fd96b2cd0f599eaf65589f3ab2cdbb165b8d65f95965a5965ad6b51f566b5aad6b6d0f5af6bdacaf2dd6b5a5647b5ef7addab5ad6eb35ed6ac579dab5ad647aad62d6bad65ad6b72b5abc3d6113ff5cb5ab2d6b38795acb5a5eb5a6a5eb75fdeebabd6b5ed727ad6b5ad6bdad66eb5ad6b593e47ad6b5f3eb5ad6b5ab5ad6b5ac8f5ad595eb327d6b5ad747ad6591eb5ad6eb775ed6b5ad6ad6b5aad6ad6b5ad6b56ad6b5ad667ad6b5ad647acaf5ad6b5ad7b5ed6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c33 : Stage 137 2045945300427993 → Stage 139 2035902569169569 := jump (decode 3100000 137 1 0x4d68abb2d307bc99ddec93331b247ad6b2db423c410c6a0e82fa727c169c0fe63c5992d07f51e363d2f23dc4b5cd69feb2c850d47c9f4b5ee7ac5b95e84d934e531e7569f99e6cb29b4165792bd355abc9ea1eb1fcaf564b0cb5bb33d548f48846ffc8f36b23d6890f291e2b5cc8f219e47bbd9a13e72d677b850f2cb5d043ffd3bdb76d19695e752d40a2fa4fa2598be46ab19a28272acc57a27d5bb8b37d19e153ff63c5f43cb5acdfdaa7917f1e5b8be5232578febac67c9efb5604fa963ad6e3bc5f2d2f595ad6ed9f0c1ffb9635ed7f33d65a5adb64fd991e409f47599ebad5ab52d55acd0f5ab58b5ab32cb35ace5af6cbd656ecdf65a8fad59958cf568b2cd6ad699e87ab2d6e57ad62b56b2d6b5ab5ad656b2cd5ed6b5ad5acb5ad75997eb4b5ad7b7556b5acb59beb2d7b356b966b6d647c1fb17d6fb0a1ffd9e97ad32d667ad6b23d6af65ad6b591eb5afcf59d6b5ad6b5ed6b5eccf56b5ad6b5ad6b5ad6b5ed6b5ad6e9ad6b56b5ad6b5a5eb59deb5ad6b5ad35b5eb59ab5ad6b5ad6b5ad6b5abeb5ab5ad6b5af6b7599eb5ad6ad6b5add6bdad6b2b5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c34 : Stage 139 2035902569169569 → Stage 149 2026370521863702 := jump (decode 3100000 147 1 0x1ff635d6ac5691e56627cb58bb97eb6b662d5b1da5fa67bb29cf1dc2bc57dcce35e8b7ad663f8ac98bea59ddf6b32d1fd5cb365a5b9d2b287f17c90e7211e2fa50f77639927d0ac84fab12cb5fb4bab42b56cbc90767bd38b96325ab2bc56aded1e2bf6af68be57ac64e8f1fcd8be57a6fcb0ad63da21359e65675dabc0bb3aa62fa6a23c0feadcaddb4d4bc17cc287feac62db8bf5668ef2bd95e958be1fc6480b5b5ee7359ab560caf734f799bebacaf39e166729ac77a85f4d5758b562c90f19b25acd655bd5ba5f9572bcdb7bdd6a6b2cb5ed2f2d4b02fac7595ad63bd3f5aac7fa9685ec5f2cef17b1fd6b2d5fd6b86add6b733d72b2ad675ad667ad5accf5bcf35ab5bad6b6bd6b5ad25ad599ead69acb2c317feb599ec1ead6b33d6b5b647b96ab5ad6b5acb2f691eadd0f58d6b3563fad6b5ad6b75ad6b5acb5ad6b5ad6b5ad6b5ad6af7ad6b5ad6b5ad6b355acb5ad6b5ad6b5a3eb23d7b27d6add6ab5ad6b5ad6b5add6b5a57ad6b5ad5ad6b5accf1fd6b5ad6e77ed6b5ad6b56f5ad6b5ad6ad6ad6b5ab595eb5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c35 : Stage 149 2026370521863702 → Stage 151 2015763035900980 := jump (decode 3100000 149 1 0x6d29652d6cf88f2dd336b5a4e568fad4d8f71bab518b4bd66a738aee61296e2cb1d2fc2f69887bb6af55b9bf7d9ab5aab9e47989f2a0be21495ee8fe5b8e9712f2c6a2cbf5020ffe1ac213e6f5fad2fc99e9c616e2ea0b45f0bf223c69728bee479153d727d2d27e6224b70c3db594d6695f6f9bebdcbed8b15459456f17ccb28a1caf730285922eb5897adcbdacb45aacab63d6b4bdc156b49f5f63deb38cb7e563bd2f7664796847a6b2bc657baac21ffe6595a99b5e8b2d68ad16b5abda95ad5ae6b5baaeaecc5addd6a47aad56b0bbffacaf4c3f9cd62fc5eb58beb54bd4b11eb2d6b2c2f8feeacbdad56a93e3f9ac5f59deb5ac59af6b5ad59de37d5ba4785ad6f596abda2cacb5ad6eae1f5ab5ed6b56b3ad2d4f566ab591ead6b5acbf23d0f5adddab5ac8f5adc7f33d683a7fe5ad707ad6b5a5eb5add65ad6b5ad6b5ad59667ad6b5add6b75ad6b72fd6b5ab5ad6b5ad6ad6b5ec2b7feb56b5acd6b3bd6ad6b599eaf6b5ad6b59ad6b5acd6b5ad6b5ad6b5ad6b5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c36 : Stage 151 2015763035900980 → Stage 157 2008782152044012 := jump (decode 3100000 155 1 0x4ef4ca16ae3fd596d95e23d055c47a8c4bc2ad73d9675b56675036b8d316daca3bcb21ed91ea2cb5917dcb72fcab3409ed64af27c5df33c6608f464bd5adb5a5354d6b8a9856abb29c89fbab1fcc6faa4f8be867959fe54227fed99e27d64fabe950ab2bd2df639d6856eb869365a4b58ac5f77519e9c19647ab163d94bb175af6edab467edd2d6b51ad625ebd8be2b649ad63bd665263f91e778af6cb7334cf17d6a999e9581bacb23352ddef54a69adab5ed5b68c7ac9791e9722f8fb33c8f5ad06ab1fcb2bd2bc9feb248f5a64ab57b3ab558be8be756b2d655ad5687ab5add6b395ead6b5d6ad691eb596b7647ad6b56b5675ad667a1eac7f597eb5ad6b5ac57ad6b3564f92f2cb5675b9e5ad697bad5a55ab16b5999eb56af6bdeb53bc99eb56b5ad6bad697aae2f5acb556b56b5ad6b5ad6b5ad2d65ac307feac57acb2cd6b356b5ab56b5acc8f08f5995ad6b5add6b5ad69f92f5af6babd5ad6ad6b5ad6b4b5ad6af6ad5accf5ad6b4b23d6b5acb5ad697ad6acd5ad7b56b5ad6eb5adcf5ad737ad6b2d6b5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c37 : Stage 157 2008782152044012 → Stage 163 1999766514489726 := jump (decode 3100000 161 1 0x511ed82f97078be3f8af70af6a55ac7b56b4e857adbb91a8be6fd15e717c1fd59de64d1febd8be08af35b6f36a2cad4bdd2c5f54c3293eac59fe3fd96975c862a57ec2de0ccf08f523535e579656b56d85aca959de58be2c66b6eb1b2bc67a8a311efb27c5f0b1e13bff39e2b12cbf2c97adea7a58c789f7db1eb5ca4c15e2bdc69fe3337d1ee76b9bd52e82feca8cb3d91e6cceb2ce33cfde54ad5990f217c5f3acada6b7bd69668979ac6ac93915e2f9f62bd68af66fb5ac5f4dd374af0b23d2fd606d6b5af52d65b95e6b32bd5b7b5b5e2f9ab5ac9be2cd62facbf7596eb56b5ad62d59dcdf5ab58af58d695a5ad64bdf6b56ac8f35bf79de6a47aceb23d688f566eacb5ad5ad6593eb73b5abeb5ac8f568cf35d62d4ef5ad23d5ed7b2d5f9e62fab59ab56b4ab27d6b2f6b5ad6b5a4f5ac8f5ad6b5ad5ad65fad6b5ed55acd6b5ad6b59de6b62f5abdad6b596b5ad6add7b2cb5ad6bdad6ac9f5ad6b5ad6b5ad6b5ad6b596b5ae8f5e5ead6b596b5ad6b5ab56b5ad6ad2f5ad6b5ad69fad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c38 : Stage 163 1999766514489726 → Stage 167 1994172532927632 := jump (decode 3100000 165 1 0x610bee4cf4674aa2ab2e1fc14bd6e9beb05227f62ff6b0fed90d3746fec287ef616b0b42fab296b4bdce2d60fea197e7b5ed4bad726b97e2f95ebd97b075a0eeb8af3701be46ce33c3278dd864aca4afded5f54778257966ad8c1e647a6578a3da57991eace423d2ab5a43fa584db735bf6ebdbb43d454f22cd0b0be5945f5a3bbb7dab0e3b3c5a47aefa70bf2b579d40b53b6b25ecadd663b595eeb862e727a4fab556a2f92c47ba1b1fd69ed05eddf5967227d5b8c7ad689616b33c36d2b35a1c7ff2d6679976c7d645f5a9a6b2b5927cac5f75ab7196b5badc7f33d69cf5acbf5ad7b5bc8f16ad6b48f5ac5a5eeb2d6efb596b76b5af6b2c6e791eb58ef5ac9ed6b75ab5ad693eb523d6b56b5bad613fff56b5bacb356dad7599eb5ad6b75ad6b5ad6bdad635ad6b5ad6b79ad5ed5ab5c1ed7ad697aacb23d65ab5adef5b27bdeb596b5ad65af66fd6b5ad5ad5ad35ad7b5ad6b5ad6b23d6b5ad6bdaf6b5ad6b5ad6b5ad6eb565ad6b5ad6b5ad6eb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c39 : Stage 167 1994172532927632 → Stage 173 1981000678778105 := jump (decode 3100000 171 1 0x1419656aab62f95d8f511eb2db5dc59ab203b752643d1aa26785f2edf6590582bfb7b32eec4c74caf4ce6ecbb156516ae56e16678732bd617c31eed566c8ef56b6cff423eba578d0b0beaee49f2d9e57ab25ea5a09af696b4635734b4cf081ffec48f0be44c22f9f6a2c5883d37d6f5d1e59ef73a6a67a23f6b5a2d97477870afffa985d337749b9a6317d4b053de72d549fbdad667a93843f8bd96a8888f0b5715eb1cb596e77b85ab5acd2d63f59ceb2bf615eb5af6daaf657a97a385f5ab5969ad65ad6ebebd2f5a3f899e4af5add69f95eb596b77cb2d6b2d6b56d90beb5ab4337fe133ff4c65cb4af75acad6b5a7fad62d6b35acf6ad5acbf5bb5cdd2b3fcb45ad6b5ab5ab33d6b5ad45eb5ad6b527d6b5abeeb599fb5ad3bd6b5acef5ad5ac337feb5acd5ab5ad2b565ad7b5ae8f56ad5ab5ad67d6f5ad6b5ad6ad6b591eb5add6ab5ad6b5ab2f6b5a1eb35ad6b5ad6b5ac8f5d3eb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c40 : Stage 173 1981000678778105 → Stage 179 1969314710546515 := jump (decode 3100000 177 1 0x22d575657adce9aecea79de596924d6f31fc371a59a3750ef07f5596295fb466296ad917da19dabd85a6786b9d911e2bdb2bad05f35bf5ab2c5ab211e5b8fe133824bd5374bd2ed642fbb3a66191e4e86b15eb4ccaf2be7451e3bda3c348fa679b52ceaf93c6e95e2b4af299eb531eb47bdad5a3fa5e17f656349f711cdc89f4b9b973bd69debac47f54e57a2a6b17c9ccf476e5ab23cf6e70af5ba5854d9eccf3717d23dda4d6e94d145661f582f96b28ceb332b2d656b5ae5e23ce8bbaaf6b2b9ac591e7796b29e5a94bd0d2bc6b16b4bc6d67f96ac8f356c7967fad3bd6b2cbdac7f27d72d6bd9acaf72bd6b5a8d6b4cfdac74dc2fa56b16b5d5a56add6adcb72bcd6b75a5ab5d65ad6ed7b5ad65966b35ad56ab16b55ad6b5ad6b5f687acd6b17cb16b5add65ad65ad6bdad56b5ad0f5ab5ad6b19eb5bad6ad6b56b5bad76fbbc3d5ad6b47f5ad696b5ad6b5ad6b2d6b5ad5ab5ab5ad6b5ad6b35aad6b5ad6b5acef5ad5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c41 : Stage 179 1969314710546515 → Stage 181 1960606024159232 := jump (decode 3100000 179 1 0xed68b39bd1932541ab2ab2d745dc76ab755944d429ad0d814b316243c23e5f07f2ce5ad25eabe1660ef34d6eb756f7ba744cf75b31a308fe2f9a5c3db46d904f9c965aad83cd377745eb2823cd4f62bd69842fed4cfae6ddd2f8bc17b17d515e49e91196599fb7565695a6e5cff2cd13e1569ab5596e848f49f5ac6d69cd17c357fe479d3056fefb960bda8b723a53a6bb990f75b99e996ac5f387f5a75ed687ba37c8f17d6b22d6bda91ebd962c8b2d60b2de5acb5e218b17d9f55656a9dd5b9bac15e4b566b1fd6bdad6b211bff5ac77ad659d6dacd6b5b6b5ab5ad59bac96bdadd2bd5ad5acd5ad6b2d5add479a5e75ad6b56b5ad6b2d6ad62faddbd6b5ad6b5ad6b5ad6b5adad6b1fd6ad6ed6b5ad6b5add6b5ad6b5bad6ad5ad6b5ad6b5ad6bd6b56b5ab586cffd6eb59de77ad6b33d6b5ad6b59feb59deb5ad6b74b5ad6b5ad6b75ad7b5ad6b5ad707ad5ad667ad6b5ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c42 : Stage 181 1960606024159232 → Stage 191 1950153562998536 := jump (decode 3100000 189 1 0x82bd5d4eb389aa5dd6eb72bd12d17c8ff5adc753cc3a6356b49f55d89162d17c251fe67ed552f0d6a1fd12bc833d10ce9767356bdab4ceabe778fe60a1ff969da6795ebb71c64fa647d61ed675d8be91fd2f2694969c5f58fb23caf0b58777ad33caccc7ef23d493e33ab143c3facb4af96e291ef72bbde978b157b50cb297cde3f82e4f9b1bed588f4599ed65db58be847a3fa3fac75ede6f99a8acb192fc6fb22ccf74bc44bb5973da159657ad6bbb9a11e98b9dee617d17d659adacb5aca5d2a647aecb596b06ef6b74ecb35a9fd2fdba0d6b4bd7b582fad6b5ad5ab7aab2d5d5fb5ad6b5ba7ac96b6c9febd65ad75eccaf75ac5fdac5f356b5ab5ac3fadeff5a5fed6b7ab35ad6e62d6ad66bdad6b5ad6b56b5ad2d6e6b5ab5ad6e58d6ab5ac7ab5ec8f5ab76b79ad65ad6b56b5ad73fab56b5b8be3beaf2bd6ad5ad6b5ab59fead6b5bad757b5ac22ffeb5ad6ad6b5ab5ad6b56ead6b2bd6bfbd5ad6b5ad6b756b5ad2f) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c43 : Stage 191 1950153562998536 → Stage 193 1942243940139338 := jump (decode 3100000 191 1 0x38beed2cc17c5c457a4b317434bf68f45a59b5730ddaf68568cf23cda3d16366966e787494bd2664ad6c5f5ae95e678be63c5f257ac7bd0f2bd192dd9d1d6abbb4f623d6f1693ba5758dc0fe80f07b6e6625eb5bed233cbf512e0f599af64df4dd68d0cf16e665fbecb68f6b0bf17d6538c8f0d49f8caf27cc32588f2b567784af65b9a1e4b9ab2546b717d62d62f9c891e62b2bc552c3fa16bff23d58fe47ed76bd6fc23c9f2c4b596b5cfe2fab0a1ff964bcd6356b7bd717d6b5b3eac9de637657ad647ac678be2b4aaf78feb5b95e465afe31eaa3f2b5ad6e35b64b2d5b96b5ad697ab4a4377fee799dad358d6ad6bdad2df6965acaf26b5ac8f5ad6b4cb5bacd6acb23fad2d2cd5ad6abd84affd647a6bd635ad6b5ad6b56ad5ad6b591eaccf5ad787ed614bff5b5eb33d65ad6b5ad6b5647ab5a75ad62fad5bb59d6e57ad5ad6eeb56b2d6b5ab4bd6ad6ad65ad6b24faf6b5ad6591eb5ad65ad6b5add5ad6b5ad6b5ab59deb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c44 : Stage 193 1942243940139338 → Stage 197 1936970445792129 := jump (decode 3100000 195 1 0x170968f16eac27d0a1601a2bc57b26fb9907b6ef6e65ba36579a3251f58dd0d9a6b48be0cd37ddc4bd86a604795ec5222fccfdd5e17ca693e23dd36d66b2c2da2cea6b582f9d12f34838f85f44a2fad5adef0af63c479d191eed68d4d8f419e62b4da29b5eb23ad1867a723c23d359ad0fd95a3627c5ed1fc635ac734ef17cb27f69772bc0ab6e95648b595788f254d09133dc0be711eb6b6d691ac47ad66dad6b5b2bd8fdade55972f9ef33bcb5a5d6ade56a57b9d35aab2cff4af735add33b1e5dd596b596eb17d65569da3fad6ad69cf6eb5add6ad5b4795eb4b562fab5d6b599e596b5abdbad596accf5ad2bd656b5ad6b759ab5ad6b56b543d63bc5ad6ad657ab5ad6b4ef5ad6ad6ead6ad6b17d6ab5ad6b56b5ab5aed6ebdad6bdad6b35ecdf5ad6bdad6b56babf69ad6b56b75ad68beb5ad6b5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c45 : Stage 197 1936970445792129 → Stage 199 1929952701072738 := jump (decode 3100000 197 1 0x71a3b74b17c9fa10beb11cfb442f9c9e68ce97ecacd946791eea8f2d949395eb4964ff1ac8fe58a8f8c6787f23d1befb5a99a2fab5732d516462fa86798d6115e16aff723db2a5789ed6b5991e8fe4cb0be8632c308a5f933e3fa5e5c57bb7f3daf17d66ad65786ef637074ba3d5f42f99b6b2bc68fd6a78d152bc3f8d4d67012bff2d5a30fe8799e54175aca7796a6143ff133a15e4fa67aaa57ad32b2bc9f2cacb33c7f224ddb559ab35ad6ad2d7b4878b76ba3d2f2d5adb48cf1fc596e97b3a7f96b5b656b2d44795db58feb560cf4dd7b63c5acad6b5a1eeb17c5ed6eb0cb47c5f2b5ad2c965acbf5ab5ac7f56678bead595e5bac5f759ad656595bb5ad4dcd68feb716b5bb595eb5acb5ad6b5ad5b9de76b43e5ad6b5addad6b5afb5d6dab5ab5ad6ad687ab5bed657ad6b59acb5ab56b5ab5ad6b5ad7b5ad6b56b5ad6b5ad6b5a5ad5ad6acbdab56b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c46 : Stage 199 1929952701072738 → Stage 211 1925126798795569 := jump (decode 3100000 209 1 0x29d1fcd8e9ced74dae82d2dea38b56b76ab7bbad493e2f8fedacb2467b93eb585edc2d9902c491e894cf2a63cd6155714764d45f347f2fdc7645f0cf5d368e723c5f15acb916a9f25a0fd944af5cacec5f97bc902d7f523cb547aa3e4fa71f9b1deeb12dc5f4310f0eb5d16b56afb5587a8fa6858bd96ea1eba7ad7382f8b2bd69f545f762d62dcbf45f11e2628c8f2caf1fd1fdd0e6b749f2b5ad2dc7ac17cb1deb34d56b3ad13327db363d5a5a96e65ac9a59ac56b5a2bd6ad65cdeb5696b75ad63fad56b59feb5a65acb58237ff67b8af5ab566bdea2ff3eb5ad7b1edd86cffc287fead6b33cb2cad0f5ad6fd6b1be2b5acbf56b5af6ad6ad6af6b5ad6ad6b2fd6b5b1eb3595ab756b75ad56acacd6b72d7b23f6b5ad5ad6b5ad6eb56b5ad6b5d597b56b56b5af6b8bd6b5ad70facb56b33d6ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c47 : Stage 211 1925126798795569 → Stage 223 1920614655473329 := jump (decode 3100000 221 1 0x33c3b13eda3999e95a75aab7b122f999eb53d863db59867bdeac7f74ebb564796b17c7f45f9258f2d4c5d45ed1a3bc5f572bd0fe57917f0f6cb1133dcd87fdeca2d23dab8764ed7a5eba67eca8be22f858c733a5754785f1455965712bd1a2bd627dce15958cb5697e517d45ab07f33def27c51c05edcaf07f3bd93623d655f666a68948f5aad7b5656579bf20ac8f596eb56caf12f2d0678bedab23e535accf53488a16b190be4cf2d6b408fad6e677ac87ad6955ee7f5bad7b333d6e579596153ff52f5ad5acad4af4b2bd64f96f56b5d9e91e4b1aceb37d67b5ad6a47bad6b756dad15962ac56b775ab5b6b5ad5ad6b595eb5ad6b5ad62faf65ad6b5acad659deb2c5f55ad6aad6ad2caf5ed6b33d6b5ac67ad657ad6b5633d517d6b5ad6b5ad0bdffacaf5ad6b2d7b5ad6b56b56b5ad6b5ad5ad6127ff) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c48 : Stage 223 1920614655473329 → Stage 227 1916597776096629 := jump (decode 3100000 225 1 0x4a34d288f41cfc87a37d619e5783f8b168f56847f696b49dec126a089f6d61fd1f87f68fe4cc62f9ac8e09f558af257acc7ec33cd752e2be23c5f11e1637d2dc33c26f698afd835ae867965fa4ff249b56a47bfe58be8785f05f5f0f5d88f268a5799f2dd4f5fe62b4e3aec287feacce217c44b35767d5673f667596e962c9f53ac5f33e4f6244fabe57b6e5696ae8c8bea27ca0b76b3199de9bd15675ab5adc5f44f9d2bda7b5aa3ff6183ff15aac47aeb13eead5ba884ffd6587b15ab5a10bff56b4caf2c8f5ad6a78b5ecb59deab5ad6b53d6b165add3bd2c9ab53d5ad6b57b5a6b2d6ad5add6e6b55ad6ad6ad6b4bd75667ad5ad6b5ad6b5ad6b56b5ab5ad647ad6b5a2d656b5ad6b5accf5ad6b5ad6b2d599eb5ab5ad6b564fad6b5ad6b5bad7b596b5ad6b5ac1fbff17d6b5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c49 : Stage 227 1916597776096629 → Stage 229 1911464007596988 := jump (decode 3100000 227 1 0x6b479838fbdaa45f5891e14c9a3a522fab1f65781d8e87b5ed731ca63b6cef2cd33d40b710fed8c58e4578bdbb93e62148f4bc7323d17c9f2b2d5cdb616e2d4f1541fc8f7594b74ef5a68623d47b63c6bcaf5b8be9ef341b2bd6ca47d43c136d6a56911e43c778548bdb966592bc2e21a742f97eead58beab5931feda921fce33bc359948f384fffd73995bbb653ccd5647a479b9b7279a2c9f99e96595a2ad6ac96ad5a3f888f759558acd5ab2d6582d6b5a6b2fdb5a47abd3dd5f5a47917d5a3fbab5ac56d9657969d6dad64fb5eb5ad5ad6b56b33d6b2d6579c1e6b56b2d6ab4af59ad6b58beb58bead32bd6acb5ae8f56eaddd0f5ad6b5add6c7ace57ad35ab5accf56b53fd6b596b3fd56b5ad6ab5ad593eb5acaf5ad56b5bad6b75ae8f597b5ad7b6bd6eb5ab59de6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c50 : Stage 229 1911464007596988 → Stage 233 1902318307399713 := jump (decode 3100000 231 1 0x1568b9c96e130fead5616ad3f15fb560be3f898fe15e0d5b31e9635cd6ef63b6d6fa5a77d6959d85f4135024bd5d3bc47a99e6c47aad5917d47a11ab6479285f4d8fd96b7752d1ed5b9a560cf133c56d62fa47955ab17cb519e29eb6bc978d750c8be585f5bc18bdee1d658237fe5f9de5af5928eed6b0be587f515eb5b87590f2a7643a5a93e67657ad66979675a169775acd0f56b49f35ad5cc8775933d11ebda5fb2f65fab5964aaf75aad2caf2d51758d6eaf6b5b96a5965ab4f796bab4b723d6e84effcb59dc2ad66b5acb4bcd5bacb67c2b30d1ffad6eb5ed6b5bc5f5aeb5ecb356e5ab2bf6b316137ff23f63baf66b56dad6e6b5ecddf55acaf2d6b566eb7dad6b5ad6b5add6b5ab5b95ab58bebd8d6b596b78bd6b5ad48f56b5ac8f5bad6b5acff5ad6b5ad6b5ad6ad6b2bcb5bad6b5ad6bdfc6b56ad6b5ad0f) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c51 : Stage 233 1902318307399713 → Stage 239 1893741127465838 := jump (decode 3100000 237 1 0x92d4bab21fc2d916aac255bed629c5a996d7b02dee3532f657acd64d2bce2ed263ff6a63cd6711e779b9811e002fcde4ead23ddad591fb5ec479b2d179de58be2b97e47bed077b552f4a17cadd0d2f508f3b01ab4bdef0d4a6785acd6ed21fcbf7d6bb313e516a3f9a6ec097ff9690ef7dbb8b6578d6f34ef4e6b56127eff2cdf35d1d191e9a9d6b5bd6bac5b57a6b59b1e317d5caf722fa428788f5ac8f2d55d5e96b4cd5b9a15a5bf2dd6ac6eb56bd959acaf58b4cf5ad599e67930b5d0b5899af68bead6e65af65add5ad65aaccf2d675ac5f33b5ad6b5ad596bb3d6b7ad6b2d6b5ed6b5bad6b5ad677ac8f43d64fad65796b596b23d6f879656b596b5ad6b55ed6b5ad5ad33d6ad5add23d6b5ab5acb5ad6ad2f5bde47ed6b56fb2d5acaf5bb5ad6b5ad6b5ac8f5ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c52 : Stage 239 1893741127465838 → Stage 241 1888046785011566 := jump (decode 3100000 239 1 0x19ebf9a77a2e6aa3505a57925ec442b991eb30ebb5bafb57547c63d63fbb1e2fad4c162fa87bda6ac0b9e46a74cf5b111e522fbad792bd8c5d0df17d5a14dd67bf6d974d7a12b5c658ef27ccd74bd47cbf2c5f2feb1fd73cb3bcd6e4bd62facb6d6b189f6d63fed2edccab590f2ff65944217fe57b488f71fd17d5bab2478cad51fb4aa3cd2eeaf65adeb11eaa8b8f5cb1ab5ac5f2bd5a95e3565652b5d6b2b56ac527d4ac97c5e1d72a23d6dad2ab33d6b581c9f1fd6b1aac48f56b0be97e57a8eacaf1cef5667acb5ad6b11e5ec8f74bc4bd7b5b8b5ad5acad687ad6b5a75a2cab5ac5f5ba62fab5bdeb5d6b5bd5fb5af6b2d2d7b5a4fad6b5ad6b375ad62fad6ad6b595eead6b5697aad6b5ab1fd6b56b5bc2a7feb5ad5ad68793e77ad6eb5ad6ad6b35ad6dab5ad6b5ad6b53d6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c53 : Stage 241 1888046785011566 → Stage 251 1880708356337980 := jump (decode 3100000 249 1 0x1b12c9eccace718b06db5647a5af57ae9d1169b4e79ad419a72b18cb4ff26a5643c99e1fc4f9ba98fed8e8b0571cb27b56547d91fddc76e5ad13e5b3d69512e8fe95e93e26d91cd696f5d17dc323cac57a33d5c1e832e77b9ae399e0635bbd6562478317d693bf6778be31d4ab2c1fc2bda3d16822ffeecaf5a75ac668ef43ad685f8beb50f4b2e368be6717cb49f63f0b7966e9afef566af63a37eb30c5ff942d627d6ad447ed17cb43d5ad6b74447fee5e56eb7bc9f54d1ab2cb5a66b31563bc9df3dd65988b45ad588f4ad6578d6b5ed6b5acaaf6b2bd56b565ad6b3ad2d6ab596b17d6b5ad6b5ad5ad6b5add6eb58feb566b5ad6ad6b2d6b5ed6bd96a2fbac57ad6b5ab5bacb5ad697ab5ad6b5ad6b5ab5add6b5bef6b5ed6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c54 : Stage 251 1880708356337980 → Stage 257 1876906727775755 := jump (decode 3100000 255 1 0x15188ff3d585f9680bfb3467343c3fd9e6b58bc5bba2bc97ac7f3a705f5b8b3673538c2679b513f3791e55c7f0e67a4f386699e599e51947fd882b07692f2d15e6446d6548f5ac12bd733cef71ab77d4b72acdbf77759447ae782caf060ffd4736c546bdb3bcaf6c91b2c56ed91497ab4b315e628beee875561a4163f42d34ead4cad6a5ebeb45f5976fd55ad6e11eac8f565707aeb4b2bd62acac17d596697acc4fed669ef5ad096579b1eb4f6eb7746eb5ab592f2b5a956a35aacd6bdac7f5c5eb44b52d6b5a978be6ad6b727c5f5ad2d6ba5fad6b5ac9f5bd5e57d6b45f5aaf6b23cbf5b9aad58beb5ad6e7ac217feb5d621bff5a47acbfdad6ad6b59ad6b5ad6b5ad6ad65ad7b5ad6b5ad6b5ad6b75ad6b5ad6b5ab5adceb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c55 : Stage 257 1876906727775755 → Stage 263 1872486007490679 := jump (decode 3100000 261 1 0x5f15fb6ca617c95e9dc1deb1499ee1825ad9b6d1ff1aca5e2bc269c93e0733d57677a4af50be58beba679a2f9d123d63e4ad164797e51aa27f4536e71d4bf351b2cb726b06eeccb18e5fac6b7e235687ba463a09795e9643d160fee5657870b964bdcb546a5691e13bff593f56da9fb15ab17d6e921d11e75691e334b4af11eb73cde978d6eb4b315a58bab56356f29b1b609f1823cef5c3efb68f74a57ac8f417d68c4fac579a425acd3599ab5abb469ad6bdadceb5a19d33d2f5975ad233d3f5ad6846ebdacb59ad6b6bceeb756b49f76b76b5aad5b5eb5997fb591ead6af6ad6b59ac7f5ad6bdbd5add2f5af697b5accf27d6ead6ad5ad6b56b5eddad58af35ad23d6ad6b5ad6b5ad5667ad667ab56b5ad6b5ab5add5ad691fb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c56 : Stage 263 1872486007490679 → Stage 269 1867851901538821 := jump (decode 3100000 267 1 0x18b02f965abd9928bd853fd6149d5d95eda3f949d4f1305f5623c19722bd6c5a57ad2d06bb0342fe5e4945b9deaf32bd267893e5f8aec79a5e28b11eaccf563bdd27a5d2f9d17d6717c92f0b4ad5259b48f591ed855cf3d8be2d676878ac2376cb45f75ed27d0be6b3be79647a5b676ec8782f926ac47319a5ef6359af63a7dcd7b58d516becb5a1eb4d2f55addae2fa71fd64bd8b5cb3fd418bff589ab2bcf6addadeb19758eb52bc6dbaf5ab43d6b58ef58ef5ab350f93c2c7f2db23cb4cf5ade2d6ad694fdac6b5ad6b5acb2d5aebdb6b68f5ab5ac95ad56b55acaf5ed6dfad6b5ba5e5ac7f5badd5acb5ad647ad6b5ad6b23d5ad5ad65baccf5aad6b523cd657ab56accf7bd65ab2bf6bdadd6b5ad59ab5bacd6b5ad6b5ab5bac7f5af6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c57 : Stage 269 1867851901538821 → Stage 271 1863030507100016 := jump (decode 3100000 269 1 0x6dd87f6cd66694eb40feb90f46ec595e53cd744bc4ba77a478be37c8f4e8ad2b46ab18be62365f9b39581b50be6b17cc7f54192d6dc47ac8f56f1ec5f73bc2b596ac79d0cfd8af3999eb347bd5cb1702bc371c9f1fd76b33dd323c349c85f53b18ce842ca1ef69fa57ab773cb78fee1a1fc2c6b0feb1826ffe9dd56da23d6b33d15a52d988f27c5f571d6599eb5ae7aedb840ffd2b73d6b5baa99e16c7e8b9b2eef5ab23d17d657ab18f195acb5a9b85acab56aeb59d656acb5ad7bd966bd96ad6b15e33d63555ab5ad645f25ad63feddd797ab5ad6b5ad6b17f6b5ab2f6ea5add6eb5ad6bad65ad6b5bad6ad6b5ad0c5ffad659feb5ab5ad6b56b5ac9be47ab56b5ad6b5ad5aad6b5ab5ad5ad6bdad6b5acb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c58 : Stage 271 1863030507100016 → Stage 277 1856951019824431 := jump (decode 3100000 275 1 0xba8fac56778b8ad72be413e7785f2bcd89fe6515b96ec61615ad766e688f2d66ed6f63fa96a1702e47b6859554c2fed591e3d9623caf2c95552d68c89686d623d05b893aaad45f2d647a11e5b7e6d6b237589f2c67b674ff1a2678caa5ad756b5aadf3cec6672ce194b8feb969645aae8678fe57b5ac85f5b59a5bd3309685fd95aaaf693763facb58b45f588f237358f75d6b56b51e92d6b42d657ad0be2bf6ad6a65a579de62cad6b5ad6e6ac5f2d62fadb5ecb2bd3f59d696b5ad5ac5fda6e5796b59d687aca578e57ad64fad6acff55dad5ad6eb75ad657ad5ab75ab595ab5ad6b56eb5acdbf5add5ad6ad6ab5aeb5d7eadd5acb5ad6b55ad6b5ad6eb5ad6bdad6756b5ad6b5ad6b0ebffad4f5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c59 : Stage 277 1856951019824431 → Stage 281 1850208821771638 := jump (decode 3100000 279 1 0x1728be2c7f35688f6ca1956323d4562bcdb158442c2c585f367a17ceab56d96b4f742bdce568919db1e606023dc5bda385f365e26aaf8625791e67a5ad2e1589fcbf0bab21e6834427d58d61d654417e8d2f7448f6c72cd76cb2d4f8f5266e17c7f3ad623c23562f99eb1d8f2fe4f216364d235d9feb6b0fe96ba5e2fecaeb45cf164d6b758e87155b6b2d6b58fe56d7a6776ac6b2d68ef5ec87ab4b70f3d98f5acacb32d5a5ac5ed6ad7b2b335ab4bcaf55ad6b491eb5ad696b2d6ab5aceb5bad6b5ad66756eb2d5ad667aeaf5ad6b591eb5accf5ad6b56b79add6aad6b33d65aeaf56b75ac20ffeba7add6eb5add677af6b2cb5ad6ad5ab56b773d6b5bb5858ffd6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c60 : Stage 281 1850208821771638 → Stage 283 1846260612136335 := jump (decode 3100000 281 1 0x30af2dbbb5ae707bfde538ea717f6933d2ff6b2c7c1ea16324ebd8b42b52bd69f9adbabbd1e9a351c8f49de89c7667a75d7b2ccd58cf4c57b49f72bd3692d16c7bd63bd2bc54949b8b15eb74d5f3248f2b6b289deab36a5791e362fed3740ef4ed66d33cee435b1e47ae3b4d633c684d107bcb3ac1ee0be9bfeb49862d0d63a0d667b8be5723cd5963d8f108dffad48be8ab2ac88f48f56b1a5655ba3ac4fa6799f17d6b9eb5adf6b5335c5e99b92f5ad23ead6478e99e6785f4c90f585cffd5ab556b5ad75ab5ad091ffb47ac5f495ed610bff5ab0f9ffbab3bd667acb58b5addad5ad5ab5962fad6b55aeb5baccf96dadd6b5abd96f7ad75ad5acad6a5ad6b5995ad6b5add6ad6b5ed5ad6b5ad6b5add6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c61 : Stage 283 1846260612136335 → Stage 293 1839296888990340 := jump (decode 3100000 291 1 0x15638b6a5e9a17cdf3524af2d2b4dd8dba5c8d49d0f5db717d24c1693fb166506631edc27caf2f796ff87f5047a2f9c23db4578caef27a24479a445dacced184e5a621e90f5c946b3bb133a6d329e2eea9ea2d697e733cedc5f1333bc5f7436b88f5959c0a7ae6783545f4bda74a3fc4bc6796b13e62f97356f59b6b56d6b23d2b7fddd6e2cab12d696ad69ae89f4eb556316b4997b263d5656595eb6d7b595acaf2d55ad5ab5aae4f9d1e988f5a469feb2d6ae8f5ad5ad45b66b56aab3fd6b5ac7f5ab56bdad6b56b59ad6b5ab4ad6b5ad6b27f6b67d658beb5abdad6b5ad6b2cd6bdad6b5ad6b5ab5ad6b56b5ad7b27d6b5ad6bdad6b58feb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c62 : Stage 293 1839296888990340 → Stage 307 1834676379386249 := jump (decode 3100000 305 1 0x3ba0beb60a10ac9a98a52ce0e57a86919e99b62a85f349fbcbd6874b0cd817d14bdec5f5ed5ad1a99ea1d323ed4998af569de2faf6a7f598af63d1be772bc47a668b45a56d23a3c61a32dcef18b10be4bdc6319e4f942fa9907a5e2fa6b2d48f59d8be3c646bcd8f46b27c4784b2f66b1b5a7760f1656596d69b5a249f59ac7513eab735b9b5939ae96b7596143ff1fcd6991eec57bad6ad65af62dc597b19eaddef6ab56b2c30ffeb359ab5333d6ebd956b1fd6b54b56a5ad6bdad6596b5add56b5ad6b75ad5bad62fedff5ab5b98f56b5a7b2cb5ad6b743c2c7feadb56ed6b5ad6bdbad6ad6b595eb56b7d96b5bad693eb57b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c63 : Stage 307 1834676379386249 → Stage 311 1830899112555264 := jump (decode 3100000 309 1 0x2b1c47a108f0d51ebb5a57a3db617d62b23c5f0dd1561fcc247ed37345e58becce742f8caf62f59ccaf4ce9622f5ade6bb86eb64a2bc8fd9b6d58fe4b7a6daae5794bda137483fc834cf334ac59357ad6932bb517d29daa735adef28ff6d243d2b5415636d785f42bd16b1e595eb56a12ad643d4323d591e8c3a2f8beda5ecb5e4faf64b26a5dbeb42bc5f16b33cd2e2d6515a2fad6b3bd65854ffcd5ad35bbad6b5657ac7f5ab5ad35ad6b55ad5ead3bd6adc4fbad59fead6b4cf56eacd6b564798feb27d13f5ac3f96bb17d6b5ad0f373d57b5ad6b5af687aeeb5ad5ab723d6ad6b33d7b17d6b2d6b56085ffacdf2d6b5ad6e3faf656b5ad6b56b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c64 : Stage 311 1830899112555264 → Stage 313 1827379943761491 := jump (decode 3100000 311 1 0x3647a779a4cf0cf48f4a6d2f057ae11ce5d57f6c57a6fac8527c9ec05b23cc9d11ee92798be94d88f73c97e622fa5feccaf0bbe7669cdf3afd930b07f755a16d349f42ea64f8cf76b60889651ed1aaee525eb5236da6af4ccaf4bd2d3717667929e935ee10ff447ad2c6956f113e6791e55b8b1815ac779a110bf6d7b35f3e58f4a355ad657b47591e88f2d68be583f9665bad72b58b4abb5ad62db27ee57acb3bad6b72cb2c8fe56ab4d4c11e4b747596b582f9be5fa5ad5ad6e57ab5ab591eb53d6647b0fbad6b74ff5ad6b2d6b5ab1ad6ad5bb5657acef5ab63d6b5acb5accb584effdd6b5747ad5ad6b23d5ad797ad5aacef) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c65 : Stage 313 1827379943761491 → Stage 317 1825146454162956 := jump (decode 3100000 315 1 0x7672d68fc2af95364b52a2fed5f6ae36732580d674123c7784f98fe5b4416e479a999eedcd4ab8982bc67ac12cb73a3f4f599ebb22fad6b57b75d10f9de68c72eb789ded82f8c8f402accf1b47ec4d5a1e9acd9375b1ebb913b74d85f4b0be82fc6f65ac8f2fd18755e6fad6edcb2a47edb5a9e4fa562b467ac916aac68f3b595e6d6566b74de06b5ec64cdb1fc8f2d6b5d693eb5ecc2fece6d45aad6b575ad6ee9658bfb5caf3d8b54bd6b15accf29e5ab0b2d6678d33d65795e2faccad6965ad6b23dd35a6bc7d696ad5ed56ad376d6b13eb35ad667ad5ad675abdad6b56bad5aad6b5ad6b5ad6b5ad6ad6ad7591eb5accf56b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c66 : Stage 317 1825146454162956 → Stage 331 1821312873549468 := jump (decode 3100000 329 1 0x364479731be7223c885a65657aae27db74c5245223d2c616e2f88f763bdd670b425aae98cd650f40be509ac2fba7ec8e905a99934cb59ccaf3291e6c45b1de2cd0af533d3bb99e5a367c6b57317c2fa372bc9cef72a788f63fad19509fe478fe47ed4f3bf66e96eb6da6fb564fa5bac445742d4b0b5aeb5532f6acd66b756dacb1fe75a74b4ff5a7bfac7784effd75b659a17d5f2f675b667ad5f6b376ad358ef1d6b2b075ffc4f6b5ad591fb5ad3ad6bdadd27d62d6ad6b71f5ad6a77ad1fd6ab591eabc57ad5ad6b5add6b5ab565fed6b58beb59ac3f9ad6ad65ad5ad5ad6ead9f75ad66b5adeb6c3c7feb5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c67 : Stage 331 1821312873549468 → Stage 337 1817918309864014 := jump (decode 3100000 335 1 0x1daa962e9b35d655232ca8c6709f83f68b2caa2f85aa3f898f7564daeddc8a17d62d6b1e399d65317d49628b76a64072fcd1ea8b940cc2ec9baa456ab5ab595b8d050ffd4cf6c8f2fcf19ee87fda62fac6fa24bb33d0be485647ad15edc73acef4acbda4adc7f17d7498af2d6bb0af2bc5f59658be2c62998d11e2b16b4ff5ab34b2caf2dcdda5ac277fe47965975aaf6b8fd6ad67178fe8b5ad58fead65aeb5ad6b5ac8f5ad658beb774b3264f17d6b5ab1fd6ab56b2cef5ab5b6b4ef5acb58be6b5ad56b7eb5abb7d6b63d6bdab56b758b5acdd6b5bab5ecef5ad6b5ad6ead6b5bcb56b5ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c68 : Stage 337 1817918309864014 → Stage 347 1814050802787897 := jump (decode 3100000 345 1 0x8b4bf24277fe97a4786e2bd6acec6794b69fc9eaa8bad0b57d13ee8be32578923d0061ec75a34af3ab48f38bb96cf93896a4f30f32ab5ec66799e96decafd8d91e617c578ade96594ef0f8133155adef103fbec13bcaf36af2f292fc6647945a834c5ac57add7cf88f35a4fcbb58732bd43ddd5ac46ad3daf61ad47f5d673ad5a5a4795f4c959bb652bd6b511e58beb5ad6b3bcc95c2fed5d17b5a27d6b5591e1fd6a57ad569de27ce2d68d5ad56ff96b5acb4d6b0fdffad6b5ad2bdd6b567756eb5f6b48feeb5ad5ad5ab5ab5ad6b2ad667acd6b5ad2d5ed66ab7ad66b56b5accf5ab5ad6b5a5ad623d6b2cb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c69 : Stage 347 1814050802787897 → Stage 349 1811603983710311 := jump (decode 3100000 347 1 0x2f958bf93c8f28c2faca5e3fec648add4bd6a8be7196584ee9799e55ac36c9c2bc7fd8eef596b52d4ac67ab54385f17d59ab2dee3bd5b2c319e17c82fb9c1e69835ca8ba3d86785f10d3fd5ad4cd73689f749f6c18f08bf8f93e50f596b26966ae99cd6dadad597eb61667559165a3fad75647967559fe9f8bfb55a59dead6579699bd45f12f3209dff8add61beb5a18f159a1758b5a6ed6ead4b5ad17d6ead5ab4cab56b2d6b59658bf78f2cd5ac4795eb5ab57b5abded6eb3fd7b5ad7bd6b2d62fbbcbdaf33d6ad5acb5acaf5bad6f5ac9f5ad6b58be48f2bd6b2b5ad6b56b5af6ad647ad75ad6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c70 : Stage 349 1811603983710311 → Stage 353 1809500166102857 := jump (decode 3100000 351 1 0x1b211b2de65245f469633ccf49691fc5f45ab81d522dd71b17e65b6b5c8f328c3b6c91617db11e6a4fa2cd2264bdd9ca99fcfa5bfdbb51a8cf44af582f89869ac7b51f2c95ee093eb6d1c9a04b44faa58a614df199eb27db258b1deb4cad5617d45a47ac4793bf68fe57b1672c3f85a0d5a9a5ed856bd96dcbf357c5f324b267ad595647aad6ad6b7ad329d66ecb2b45ad6b23d6a5fb598ef2d6561fcb5bc96e87ab33cad6eb585f2d6b3deb5ad56add6ad6b591eb55a2f93dcf593eb5ab5eacb5ad6e6b5ad2b5ad6ab43d6b96ad6b5af6b2b5ad727ad6b56ad6e) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c71 : Stage 353 1809500166102857 → Stage 359 1804762551514063 := jump (decode 3100000 357 1 0x22fbbeceb03293ead6ce3f99bf74a211eec8cf1a9e92d4ac6edcabd832ec7f1130f45a4b98f58bea60ecb029ce9da97ac9da026343bc7f2ed0d683756ab46785c9fdac0b1ffab5cf30abd92d75acb7392b6b3a7daf60ecd5edd13e479613e34247fe67ad6e4eb0ddcd6aaab44fa45b3375ba2d56efaa5aafac96a3acab7adbacb323d64bacb3bf5a99e59596b57b2cd5935acb23d5d99ad6b5ac5acb5b91e49f5ad699eb5ab593eb5af8f6bd6b753caf7647ad6b9bd677ab0c9ffaa5eacb75596b23d6b2d6b5bad65aac8f59add6b55aceb5ab59dadd66ed5ad6b5acb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c72 : Stage 359 1804762551514063 → Stage 367 1801326319708157 := jump (decode 3100000 365 1 0x4af351f6618f58d55f3835dcd8ac23d5966ccf23dcd05489cc5133d525b4a5eb3fddfb9717d1f21e121feef727b98c74bd69cef2de33d443d51e9dac8642fad4d5aa9223d42dcb3687a2d630af3a823ada6678eccf4eb75acdae88e7f8b1eab3d8be2af8ba19e8bed933c8f5ab1d9dee98beac4a64b4d6b47f27c8f0ad56a7aaadd6b593e5623cb59666ef596b5dad62dda143ff5ae7ab5acbf5acb58ea4b5ad49eb4ccf23d6b19ab5616bff5bacdf5ad6dacb33d6b9bd5ab5ab5ad6b7588f596ad5ad0f7595e5a96b596b5ad5ad6b5ad6b56b5ad6b1fd8f5ad6b5ad6b2bd6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c73 : Stage 367 1801326319708157 → Stage 373 1797350296380614 := jump (decode 3100000 371 1 0x1d5094c6f8df5588965cd2caf79816eb9d8e78d5d8563f9bdeabfb05baa67ac3985ad54eb6e392d04fa256529bb19bd6ee6f62fab27d2e3a5aaa1506c8f205f5a3129ca64fd33cac8f5b939ed513e2faecf61fd3550fe7216b92f27c54cd0beeea56acce74a7aeb0b76e5bad32bf6b57b5a8b5cde5ab56e9132bd65ad2cc9f585ecd375929d697adcb16699eb585a2d2d65ada3d6aac237fe58eb35edd658be5c9e6b5ed68564fad8fdadd3d17cd56b5bed5ad6b5ae5ed6bdbaeb5a75ad6b5ad6b5ad6b15eb33d5ad6b356b53d6b5ad5bad6b5ab5bad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c74 : Stage 373 1797350296380614 → Stage 379 1794865404796038 := jump (decode 3100000 377 1 0x63bdd119e647b88a9754b7330548fb3cef122582bcabf683a2ed652b45ed135a17fb32113ee49088f75ac67a579ac5f99e2f99e9662f99eada1e3f96b63f8579b8ad6ac2dca6515e3bc733317c8f72d6a6595b4ad3215bc875a23c9f705f58397d79ac850ffd34b736bd0857ad64683fac969d9758b5ab72fd65ad3f562d6df9a95993d67fed48f6d596ad352b2ad595af7b35ac5f75af7b73d6a7bab558ffb15eb17d9f50f75b6ad6eb23d56b7ad47f5ac47bacb2bd5babdab5ad6b5991eb2bd6b5ad2f6b5ad6b5ad6b2d6b2bcb5ab3) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c75 : Stage 379 1794865404796038 → Stage 383 1792620780775863 := jump (decode 3100000 381 1 0x4ff1a9ef035775ece6b44cef32bd4a7f534dd8a63bc076b46ecbb71e9dee3d8ddaf75bc65fecd4678623f6714c5c838be776356c5e96758f17ccf32d9615ee185f359667a0af74dc95e47a5e96735ed58467ba7b56b15eacd3516e5922f974b22ef6b17caf3522c9d43cb59c5e0dbabc9659cff0df5995e57b8b23dd6b2d1963f923d66565ad6ad6b564b3baad6b4478b75ad1ade6d7accf33d59acaf5a5e63ad56b567b57b4b2d67b5ad6ad5ac2d6ad6b5ad2d5af27b279d996b56b2d6b7ad6b56b2d6b5ad6b2d74b56b5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c76 : Stage 383 1792620780775863 → Stage 389 1790735500794606 := jump (decode 3100000 387 1 0x31d0fd99fb025faf6256fb56ecc04cf1de4af552a47945fa86d92ea58bfb354336938eab195589464785f48b5a1fe92169d45608dffa47964790af4a91fb58be23cbdb8e2f96a2f17cdf077ad08f37db5eb4af2bd1feee67a158fe18ab585d487f99e8ad6add18ad246ecb1334992785f584795ee34ac5ab27f85a6d7b796ad6ad6695fb5a7e5a2cf6564fa27cb5ac15eac7f4bd6badef5ad6b76b2d6eb323dd5ab5acad6b5657acc579add6acad6b2ad657ab5a5e97ad62fad6b59666bda6b5ad6b5ab3ad6b5ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c77 : Stage 389 1790735500794606 → Stage 397 1787712550623136 := jump (decode 3100000 395 1 0x1c67aaa27d689f6d5c95e8b29699feb88ad50b15a9e1fdd54bcc87b617d3a0996568b7fa594b863a1e56d344f97417699324bc2267b93e878574c717dc5ad4af27d6d8adfad4cb91eb16728ce432cf584bca2ea758be7383cbfa4657b6b5eb0fe2fbb2bcdb5bac47ecb5add2b2d6bde93d5aad6b73edf2c96e3d95e87b5666fad6f4b22d66b41fd7b2cab2d6e595e479757f5ee79494d6b5ac59de57ad56ad69aad2f17db596b316b75bf6b5ac8f54f37c97eccf2d6b5ad65647ab562fac8f75abdadd655ad6b5aad6b75a6aacaf) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c78 : Stage 397 1787712550623136 → Stage 401 1785021526488502 := jump (decode 3100000 399 1 0x3b2babf60ace64ad17d272fcd4b14e355ef33cef4b9969d7a2b724cf5430895eec7f0867847b6ec69c98efdeccaba5e4faf59c2c559ad576345f5a67abe2c5fd8479ef54a640c9ec69608f5d152bd24fd49f1995eeb5e2a749a1e2fad23dd9d2eac6795ac899fb33cb2b56b44bf6591e93e8dbd66d15ab1b2d66b2c3f8bfb5acaf56dad5d58fe88f562f9ab59bb2d6b58f5ac4fac297feb56b5a5ecb4b7d96b4af44cc8f5bad6b5b6b5ad6b56b37d657ed6b595ebad73c596b11ebdab2bcb5ad564b5ad6aad6b07fffab56b56eb5bad5babdacb5a4fab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c79 : Stage 401 1785021526488502 → Stage 409 1781316785419524 := jump (decode 3100000 407 1 0x38d2d622eb4b32ca47a2d11c1664f996a8aca35c67b17a6b847f33cb9b72b591fd78a57832f69365c61b33c6505ba2bc9f597b4626af6a26f7ab01d22fbb30feacc9f224ef40be5adb51fc778be2b9bd3282fed343f917d6699e566e9ad16eb2cd5eb17d11e62fb93b5ad7b73c5f35ed7b58dcd6a7977d9acc5eb759ed6a47a7b5ad6e5a60cb7a991ee3aa2c99e8af59c5adb596b5617b591e2fab4c6b1fd691eb5d6b34d5acb56b58ad659fe5ad58bb5ddd5ed6b2d62d6b5991e6b2d6ed65ad6b5bbad5ab596b5ad7b3bd6b5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c80 : Stage 409 1781316785419524 → Stage 419 1777296587948438 := jump (decode 3100000 417 1 0x5567db80dc98f5a6fa4abb888f1423c9f4f691e369dec652b1db95e627293d93e5d523d2c5f132bd67778aae67b95d023c17c479834bc049e15da782ec63508beb907f2b745bd4ad0e5792cb0ab37217d2c5f45023c559647ad38af26323d133ccb4bd759d655828bf568967fa33d42df6f5b1edad656b5ed6b599fb5acb17d723d6566eed2cb5accc6ac5f58bead6c7a58f6b5ad5ab2b34b5ad32d6b59d5ad6b727dd5d5ead6b57b73afef5ad6b55ab5ad6ed67fad2dd6b5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c81 : Stage 419 1777296587948438 → Stage 421 1775003148446334 := jump (decode 3100000 419 1 0xa304effc8f0cb5af60317ce11e6ec4917cd2f29195b6915a7595ad32b33ae82b91eb6eb956b0e66c67890be315eeab750f595933048f4d68aa1e6d498cf1c2e3fbb17ccbf33c6791eb4e6caf4bd250bdbba333f6f4b89f0be4faf667bf6b5663c6bccef5ad591fd627d6953fc52cb05a7f887bb2d60bebd65fad6a56dacd6b2ff675aa3fad2d559697727d6b52f6f5af7ad258b5ac16ad2f23d8f59ed76f85f2eb5ad6b2b5d9be21eb5ab5ad5ad56b5596b4eb5ed56b2d6b17d7b5abded5ad697ad6b5ac8f8bd5d1eb5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c82 : Stage 421 1775003148446334 → Stage 431 1770919074390886 := jump (decode 3100000 429 1 0x8f4989de919e1da305794d542b5ce41fccf1685f754a4e42bd683cb6b16e3a2c2d17f6e0fbe3f76becd3147f2af6f3fc879deace0d348fe49f3abbabbde5ac8bdd86896af6e5a0699945f2cbf3beaf1aad19eb585ec2c74333c2bc92e64bd616698f5acb74bcaf553546b6bcc7f57479deb317c4b156badd7b17d4bf688e137e2ab5acd5ad5759656addd58feb5ad6b59d677acb5bac8f3fcb5a4b73568ad3bd656ab599eb5afaf5acaf5ad2cd65657ad6ad6b5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c83 : Stage 431 1770919074390886 → Stage 433 1767992064989253 := jump (decode 3100000 431 1 0x4cf55632e6d5acadeb07f715d026b9027ca5ee65e59b5c35b6ea7f932fd0f1fc9645f499be3548ef297455b8d23faad27c6b36b707457983fed6630e67ecd3373b0b717eb632bd969de47a652d7b253c846dc41deac549f5ad1fa95ee45f5cb20feb33c8f2dd2d594bcef568be72535d637ce87a55aeef5d6ab4f6b45f2ab5965a9317b5ad117d23d6b2d658b4f0794d22fc5f73d6a5ac5ad63facb7597afd8f5ad6b5ac47ad58e978acacb2fd5accf5aad56b5ad6ecad5a1eb5ad6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c84 : Stage 433 1767992064989253 → Stage 439 1766147437198294 := jump (decode 3100000 437 1 0x268ab23cb8ea5bc595e3f9c67eef565e7534e33d5b7b126815bc879a95b7a6652e46d735627d3716676acb1c17dc27c7dbbdb47b667a54ddb3b9ab5657a89a2f961fc93595e5aad2ca90ef27c8cf70c0fe9793bd3ff6ecbf5ccf4af1b649ee672bc1fffeb437e65ac56e3045adcd0f4b59ad667a2d2f37bd6647ab5ab19e57baad6b463de655ad5b962d65acd4f5a5ad6ab11e6ad6b5ad6ad656b5adf6b74b5a5ab56fb2d647a9ad6adcd6b5ad65ab59ad6b735ad6b5a596479deb4b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c85 : Stage 439 1766147437198294 → Stage 443 1762125719709220 := jump (decode 3100000 441 1 0x2cef211e08fee4aa16e7ad2aa7ed0ea56f0d78c57ae0fe41267a34d83d435dade6e867834b74a86bb9d96757d9696b98c6eed312a5cdcc87f56edd8d804cffcaccf56b517d6257bac2bdcef02f9aceab2323d62bd594bc33d424799e82c7f45927db2d0a92f93d62c8c45bad6b25e48f165a59ac6b25acbacedb164b2bd7b70fe6b33dcd6aad6b5a891e91eb2abc5f5ac6b562eb5ad69ad6f5acb23d5ad6ad56b5acb35ab5ab5ab5a1eb323d7b5acaf48f5ad723d656a5eb56b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c86 : Stage 443 1762125719709220 → Stage 457 1758483639320979 := jump (decode 3100000 447 5 0x10785a83ad194af2c2e6dcae962579be58c974f6f06e76bd8c23d5ab9a3a245fd96addecc9fa7795fb0e0af17ccc623dd33d6ac0dccf51293c27d2cad685accf598be265a10fff58879ec67a655516b6c4c25b8478d6a33c4796b4af48e3dacb33d5d95e8cf5993f7b2345f597eab0e2f95e88f5bebab2d68b52eb496b38be2d4a2d7b58af591e87addbcb5ad558d56b5d594ad6b5ec7f596b5ab73765bad6b2bd6b599eb4d6b35ad6b56b56b4bd6b2caf5ad6d7ad6b5af6b5ad66b59deec4d99e753c58c38f6ba59337ec8a679c5d5aa42917c57942fab1647984effd5183a605f4247fff796db1ded526bba4bd30be8ee8feba6ccf55a4adca11bff493727b37d68d59de40b6c5a1fd04b23c47ac86f6559dd1eb73bccf34765791fb3916f56d858f3ad4d9f1601ab4257fead2dd2d6ba72d62e595e96b5ecb591e8ac965af7b56ec7d75b6048f596ad647acef5658feb72ad7b7595ad6ad6b595eb5ab5a8fad65ad6b5ad6b0cdffad6ad5ad6696b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c87 : Stage 457 1758483639320979 → Stage 461 1756052416113120 := jump (decode 3100000 459 1 0x765d17d635558595eaa563774a6ca9e60f3b96f5db53099ed799e05fdb6b9549267912d558fe3452968e471b9558bea6c442235f6dbaec8e87fed63b45943dcafdac77addded362f306b437c47a9ec8e1622fb6aa969596a65852ffcd6b58acef3333c4797e2c5a4789f63cb785356b35acb595ebab35ad5fc8f3dababd9accf2d345ad56ad6ad6ac5ab59c8f5ad65ad5677a75acb562d5ab5acb4bc5f5ab595eeb5ad6b5acb5d1eadeb5ad596b35ab5ed6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c88 : Stage 461 1756052416113120 → Stage 463 1754045906599931 := jump (decode 3100000 461 1 0x1b34e45f38ac2c77a9d6ad51ef5d19ac513e499e07237d23d6943fb88f32bd3d8eb27262faa5316cd8bea58caf327ade6cdb1fd17cd23d3723f92a2bc56f424f85fed696fb745848f727cef149dadc1fd677a3b5d5b947f004ae6e67797b6c757356f87ab56acb522dd2e933d58b53cbdac62acb3b5a5efb2f61fd65ab1adc958ffb56acf619eb330396a4facb58b23c57ad33d62d59adc82fad6b2c67ab56b5aadcb5ad65ad593eead6ad5d5ad6b596d99ee5bad5acb35af6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c89 : Stage 463 1754045906599931 → Stage 467 1751539606820809 := jump (decode 3100000 465 1 0x4231fd23fad185f54a31e953a1993bd2dc6791d4056acb6f7b58f09d8f47817d656c5993e516e3ab233cce96b55b1048beb4f791e0417f6296f4ff57cf4457a35964598f3fccf565d71359a3faac5f532cf69b1ae8bea5a7b17d1ab76f5cb255a9ead63f8af248f7414bcbf1b4af1ab2cef735166b1fd5d6b656b3bd777b5eb51e978bdaddad77b5ac4fb9ead617bff16ab590af2f6b5acb5ad697eb595e47bad6b56b5ad6eb5ad6b4b4bcb5accaf5acb5add6596b5ad6b5ef5ad6b5b9eb1fd6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c90 : Stage 467 1751539606820809 → Stage 479 1749069081161478 := jump (decode 3100000 477 1 0x25db6af14567447a64f98d1d9cc7ad6935a7d9a17caeec4b419e654eb23ce39391f5ddb8d5991e9ec96cf2cb2d30277feea5132e57833d8beac2f8d6e67817d6f5f6827d23d4f74c9d33d2f73329968af5167ab763664d5817e6647e2faab559ab15e596ac88f2c7416b33d6e3fab5a2f992cacb5ab56ad6a2d5b8a5b95e2d16b17d323d64796596723c8f52bd5ab4b75d6257ad6af58ad6bb59ab27d17d5ad7b17d66b5cac277feb5acb33bd6ad62fecaf4cb5ad6b5ad6ad6b59ad6ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c91 : Stage 479 1749069081161478 → Stage 491 1742871941541960 := jump (decode 3100000 485 3 0x131e29a3d51fcd1f6cab65a355cd0d02395e91e4e8688f467843a95eaddacbdc9bec87fd9bb685bb2b2c7792087bfbeaf5c5f7539ad15d66e678be6ba3715e48df6ac917d61df16e4bd3a99e46792de53bc5f10e1ffa62bc63d6fb52f9746db59d5975a43bd2abe596dbad62cef17c523c5f28be7161ad5ab7d88f5a9eb75eb3eeb5ad617d6599e7758beb5a2fb9aad6adb93d2bcd5ac2fab3716b2c7ed7b56b4ef5ad62d61e3ff5ad6b2b2bd6b5ed6b11e8af12733d599ea2ea1b4bc5f15a10bff21047a99e09da7b14dca8e7ccfb42c8fb5edb52dd7518822f945bec9f48fd8be19a7b4513e158fe979594af6bd394bb5a4b635253bc9becb23ccf2af3999e2db3b1568a65797b4b5b0f98f3bc3dab5d93eab17d1fcaf5ad68fe2cbd96ac3fed65963fb9d6b3b54af2c9fdac5f33d6b2bcbdaca5ad4d6b4c8f5bad6b5a5996a2b17d35695ad6b447ad6b16b5ad5ad6b4cf2d6b5a4fadd647ad64faad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c92 : Stage 491 1742871941541960 → Stage 503 1738321235962033 := jump (decode 3100000 497 3 0x4d5ea5b5e5ac133d5c5f11e24a91e17d45ce6b28cf51c0be9c9a29ec0963897a4fabad9a244af58ffc3d5bb939c9ea8c7f3927cc5fa3d067a8af626bd8b5687f14d5a592333d7653d5ecb4f62bd62d236017d64f6fead633d49e59b5c6b562823c2fab83cd333d687934b2c5f594b4d6b6bb31ea65960f59d6eaaba3dcaf3fd13e183ff49f15e223d6b5ad6ad695eb5adb4b7042ffccf5b6ab5ad6b35ad0f59ab3ad7b5ad6b9bd6b5694b48f5ad6eb2cef1672d643d37ca8e67a11e5fba5a5a5e63c3536c9392b551dbb1ad9a744cf5a1ccf276ec8f702f93e7bd0fee565b14caf761ddddbbaa88d52b6cd6c43960d697b1e63d70f9217416e1cd4f2c8623d08f258af4d2199edd9e9796a5eab617d6e7785d95b647f5a23db5d2f25add959ad56b565a1fbff356b5a1eb76a6967764af737e97b5acbf5659ad6b3ab585f776b598beb5699e4cf5baf66b5add96b5ad6ad65ab5963d6b56b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c93 : Stage 503 1738321235962033 → Stage 521 1733456483661034 := jump (decode 3100000 507 7 0x1647f738da047b85f17d5aa2ab51acdb4ef595e427c8637333bcab53f5b22769be566a932dd98eeaceb99a7c7edd35c2b347c2fae0d133c741ccf1fcee95e3bc5b93964ec9ad556b375b9b23c76e5ddfb2de63275162fbad697acd697ae9691ee0afdaad2c5f7553db17d6ab53bd47c4b42c22ffeeeb40bead6667ad1ad15eb5a4fa578beb5b647a97e667ad699eb2cb2ccb8f2ad691e96b16b52cef56b5ab599ad6b355d2b5ad6b58e47ba6ad595ad6ab5a1eb599ed953eef06255cad1cea9b3973da46e23d6a478aacb3b1fb12f42064528cf231ae679136933d2b11fb5ed62a79b99eec9f23c7717d48f14bdb3e266ed299e29791e297eeb42fb5e111e59c86dfab7656cb73f723d085ff8eac22d23c5a8f372d6b1d2c91ae2d6a596b45f58ff47a96679a2f995eeb5b93a566ad6b2cb5ad5ac5f5ecaf267ad62f96b59aad62d6b5ad64fbad62fad56b75af6b5ad667a47ad5ad6133ff5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c94 : Stage 521 1733456483661034 → Stage 541 1729621672230226 := jump (decode 3100000 521 10 0x2e8b7dace7690b5af66b0ab293517d63a274ef483857a673b1b96bd99eba132760eb13e33c52dd95f6ab0d3a4584f99e6a067a62f960d693eb27ddb23d47897ac5ad6dcdb1adc4b2bcb17cd68be4b58c97b633c869ffcd7a959eced673b5ac96cde59659ad611eabbb4eb3716ac755d64fa67965b6b0e2f96b1f6c7ad6b5acaf75ac5f2d6b5da4796b5ba57ab93f6ab5ab5656b45ade4367fe4795a5aad6b5acaf33d5ad8bd6b5b5eaeb5ac5f5ad61da4e4795d559292f6db51a2b5ece2f9091eaf6b1b06da22f89f277963ab35bcee1ee77a963b6d771867976e78be0ba2f96714ec29916aaaf9d6b768fea47ac9af1c7f46ac95ea9fe96f25ed49795acd6599e11e8bee4eaf657ace67bab2fdb45ad598eb485d45f5a55a98be9359633ca8b2bd69a743caeb764b2f6c7ad63f9acef2dc91e8bcd339565acb597b56b2eacb5ac2fbad6ac65791e91ed7ad6b5aad5ad5ad65aacff358feb5ed5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c95 : Stage 541 1729621672230226 → Stage 557 1726051783431920 := jump (decode 3100000 545 6 0x15e15eb625ae9ce57aacaf33c3b1173191fce627c9f30b4bdc2f93298bedad6d2274cb726b23dd7b2b5c71de0a9efb13e4b9233f6545f595e9b88417d4939563fac457946617d4bc47add91e8ed0f49dfb34bf19e2cb53b5af6c257b8508789bb2c5f72c4789791e4ff358cac7f4b6b58d6a6a58b8fd62d6bad6b5697ad63c9a59add6b5aad33315eb5bb96eb5ac965acd6b2d2d6b5ab5ab5ad6b4bd58017cacb09fffb92bd2c9c3fed1fcca1eea4da65cdcb1b97fdabdaa331a579f1ec1fb185bbebd2c8a5e578a7623ce92d6e596e7faa6c33d19e8bebb3c9f1a4796b6c61fcd55ecdcdcaf6d6d91467a13e73079da659b25782d6af62d3f7653fadda3dac92b46ad66a1c588be99e97a47ad7585ad35aad17cb774ac5ac2f6b5656b56b05f5ab756b3dacd62fa5ac7f35ad6b5bb597b596b5ad6b5acaf566b5ad6b5ad5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c96 : Stage 557 1726051783431920 → Stage 569 1722833096471528 := jump (decode 3100000 561 4 0x117cd595ebb2bddd89dc9f7048ffd18696b5bbb4a9ac691950fdba0c8af15a5090ab0feaac65a102d8c8f11e30e98d4987f2bd0f3fcef467b8f5717caf4bdecc71a4a618be5b95ed795ed4b0eb0beb6b715e50ef0877ddec7ad65acab23c7f457a87b4bd6b56b1aaccf0b5ffad6b75bb57ecaf45f5acf16b5acaf43ce3fab599e9665766789dab1ab5aacd5bacb23d6b2595ad6b56e5ad65aeab595adef5927d6ead68799625e4cb9cef7660be459291569e5786708f764a2fa589de732b343c9f496eaa50cac7f52e8eda2ce21e8b376ec5659b8c96352cc6ae6b5a46f93e2f9072679684c57ad615916ec8be666bd8d43d595fe788f8bf27ad56699e478b13eba5623d2b59a86b395fb16b2af6b735ab2cacc7f3ad6b5ad5662e65bab57d6b168be58fead6b5aeb5ad5ad65ad6b5a57acb54f5a5eb5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c97 : Stage 569 1722833096471528 → Stage 577 1718758720479198 := jump (decode 3100000 569 4 0x579517c5a552af705aa768f92c98799eb35cd60d723d28c83fb647f72b631fd266cc25e8d7471532d563d17c5f2bced69b85f68f4341333133cff77342fe7f2959692bd733b55094cf559b9692fc0956f16a64b0a9ffa8fabd95eba570d2ead35ec479cf045f5ad0f2c5ae58b2cff5a5abdadcccd4b2b588f2d6b591eb5ab2b30ad6b56b4ad74c5fdad650f562bd6b5a96b5737ad6b59ad6b35ac71d2b5c0ada634daae6368bea655ac9d6f18bed996ee779696a996c568d4dbab518c72d6bdfd6d5ac6799973bd6fd4aa4badf9b39b58be596ef645d6ad52ec57b9a7711e4fa3565fdd3fd19eb1fd54099de8be081ff8dd86d6acb58b16b15b91e55a3fc5a24af5b5623d7b765ab3aad6b19eb5ad58bdb1eacb5ad64f947f5a5eac4b5ae591eb2d6591ee57ad35b6eb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c98 : Stage 577 1718758720479198 → Stage 593 1714573796504041 := jump (decode 3100000 585 4 0x158be759c6e893db65dec342bd17c8f4288f14d918352ccf702f7ffb748f4b3525e27f8ef3a4a97e9aea9bd647aec3599450d5064b4cf42faf68caf4b45a4b213eab48e8fcaf2ccaf2c799e7dac7fdecb523c82f0f5ae1f764d0f7316b292b15e6b5b965abefcb6bf6b23d6556ad5adac5fd8be595ad5f9e2dd78792d65932bc59dab09fffad6b5ad6b2bcb356aeaf5ed5411e4796b33c8d647f761a3bd6963faecca71ae8bda9ea07f75accd9c2d51c8958fee9485c2fa648c2ab2e4ac2f98ce6b5c6323f971223d6dac9b15e251c23d6f7175bcaf2ead2d6779277ae3599eaad66a7c9a2f9b9a57d6b593bcd6b62facb35ab74dcb5a56b2b4bd6b5ad45f0efd96b0d1ffa8be56b5b9e64af17d6b568beb5ae8f5aca5eb2b5ad6b593eacb599e9fadd6b33d6b5ad6ebcbd597e3) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c99 : Stage 593 1714573796504041 → Stage 601 1710684534916114 := jump (decode 3100000 597 2 0x1de388569b6af113e8569c5796ac023d5c0aeb2bc7297b492d745f725ca7e997672dd5c09ae27c5f54afab9ba2fa905f4991e4caf598d7b6b959deb588fd5caf71aa5e419ed87f2ab5acb1ee5950b759303facd5ace5ecaf5bab22c9fdad5915eb63cbf357c8f56e5ad5b9e32bf6b47f5ad38be56bd9ab595eee2d1fead3b5acac9fd96b59ab35aad6ad56113ff5ad6b50f5c9eb33d6b476c9a11bff56f16a58a11ebedca48e91e967c5f5b07a7bccf7158ecb2c7f2e9a8d15ee60f0dacdd352c288f028d16b595e51f4af4478cd8af734387f25e6b1ba48f347289f56acb1867a1fb63d55a2676a1e2d47a208f6d62faccb6ad4cf54b5aacb4babd65ed3bc5f5a97b6516e6778bead6c7bad5ad35af7b5ad6acdb93e47ad39ee656b17cc9eb2bb658fe75ab0cf23f6add5acef593fd6ad6b5ad6b3) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c100 : Stage 601 1710684534916114 → Stage 613 1707615401839550 := jump (decode 3100000 605 4 0x92bcd0f8fee6979653109f17db43d742ed001ac923c9f1deb795070ffcdc5e06d267632ddd058ffc2b3a8647b7331fa579031d1de478d9f7213bff49acb61d5ed392c53bd0bb564e8ff4feaf316a999e9a5c59deb74a30af56acc55e4b26b16433d5547f162f96b11ab5a62dbeac57ac6b17f6b59cb2d5ad1fc6ad33d5ad5ab5a56b727cb727d6b56f67ad6b5ad62f8287feb1b32c59de5eca7a699e4792f591fb765f8ae92bd707ba1e9b6b1fcda50fe362b94762f8be4df23b6db32917cb4e23cc33693ee643fad18b46c0aed56875991feecb728d0df5d2f23d59964596f66d75a59a93bad5aad28c5c96b2d54992b5aca1e256b59b27e2f56b135ad6b356b5a4ba3c6b75b91e95ad6b3bd6b17cb4bd6b56b2dd) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c101 : Stage 613 1707615401839550 → Stage 619 1704563082732336 := jump (decode 3100000 615 2 0x9f85f4632d962cae3b4564f995c1ad98f4617317d3a302d4af2c46b27d45f596b47dc6b99e0d126198ab191e99ee2f84bffd53939bac77ae17c7f34f64133c96bb665ee355af64b496596acae6f45a5b6b5828e6b2e59059144cf7756a5af7595eb4d65f88f45aad5ec2faddb98feb7596eb5aaaba5ad6b717d6eb2caf5ad59de6eac8f32d6dd6b5ae0f72fd5b3deeba3ac717e0b23cd23d599e59b832964153ff56a17f6a3148cf5733ff6d7a8be67ba5788cf29b65b52528b19e6e4a3bc47ad2a662bc5f5a4b77f63bd727ccb6cfeb399e212ac09f277ed66b1627caf167fecd33d95adeb156e6acdfdab5b8a748f5adf6baad6b2d29ad6b467ad50f5ad6e5962bc5f3196badd35ad6ac87ad58feb2d69ad64deb56b2b3562fad517d37591eb5ac337fe) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c102 : Stage 619 1704563082732336 → Stage 641 1699970586771954 := jump (decode 3100000 629 6 0x267a7518b53d245f774d9ac88be4aa2f9be267ad72b08f4291eba762cea2566aa6b5a3e233cb0277ffb417c4cf1c92cef2ea33d27dc5611e6656b27d471fc162f899e717db2b17d36c2bd35707f3905a5235a4f91eb72b2f6947d62bcab5a748f443e2f27ce11eb5629a58da1d6b58b56b43d65ad6bdad5d23d6b356bdadd66b562d65ab5ac72bd6b5ad6b5add7b5ad143f9ffb358ea8ace741e3bd5ae5b754cf06fb58af91e695eb3929be57ec4c6e9ba1a2d2ec0af4b38ea562d417d6b23cef8bc8a51fddcebd8dace2eb09f7bd45f556adac588ae5956aed27c6b5aecb2b317f6e3fab5acaf54965ac95a754d2e2f6ad6dac5f2d5ec6cb1feb0feed5aceab5850ffcb4b5ad6ad6b2b5ad6bd93fd6eb59acb33d56b56eb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c103 : Stage 641 1699970586771954 → Stage 647 1697438703921789 := jump (decode 3100000 641 3 0x3a0ef526441e4cd8beb4ba54152ce4856b5857c468be776e5651acc24af245f4b87f7359ad5ade2fecad57ce4bcd2f5a32a5e6550c8f76ad33b352c4a6c5ebd7b29623ebda2faf62d643c5f49f43deaf1adb355b45acb5955a67aaf37ac2b2b595eeb491eb5b63265ab5ab5ab56b5a591e363d6addd66b2d647ad5ad66b4bd6b59ac8f75ab58721f56acb33c5aeb647ab53d33d6593acc2fcb114bab4733556e41fc8feb32a51d6b73a42c7fe58a678e4f095e557af664af765a15035991e3223c68ea2aaa779cd9dadd8f5264a59d4f5ab349d8be9673519e5d6967686e763fad6b5d8aec307feb52bd6678be96b595e5f96b2fc6b75ed6b5baab5addd16b0bf5ab5596ad56ad6afad7b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c104 : Stage 647 1697438703921789 → Stage 659 1692334277775688 := jump (decode 3100000 651 4 0x2b0984faa605085dcef2164afd937f62f9bb736d08f0968be6a54b1e05c6c17145c357fe65029bca17c259ab33ce42fac2eb558df2aafb7775283fad6778bea3f982cc585f56a965bac5a9de08578d72b1596b745bccf717c96ba592d589f5ad6c5f5ed66ad595ad55ad45fd3cb5ab558b59dbad62faceb23d6b566b5ad6b5a4b4c9ba97a4cf07f5857b18fe77ed356994f12fd4674bda2995fb2c35a8968be2352deee7a84cd65311e847a1fe85f23f6417ceba99e2c87ba6fb0d73517b1bbae35bb5b86eaa5e5b3447a60d3397745aeadb6c4b2cac57d560b1ffa5a5abdac9f5ad5ed659574f6e8f79eb2d56b5a87f0d6b2d56b23cb5abd8b5ad50fead65ad6ad6b2c8f7596b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c105 : Stage 659 1692334277775688 → Stage 673 1689442662658439 := jump (decode 3100000 659 7 0xb2a91ead2c759306db99a778be68caa3bd39de9def4276b7b0ffb73c57b954d2c95a47ac17537c5f8fe15951ece4dc2b6c715ee5636b2554ddec7f2bdb71b8db87091ff9a30fe998af23d562f99cb5357b11e5a96eb5e45883c7fe6796ab5ad635f958b72acb59d6b5ac6b55ad59c9acce7bd6b59cb356b58cf56b17cac7f5ab5ad688f27d5137c8f505f56b6b44abb2d178ca33c36907f1a0cbfd82fa4bd4931dbacdf5edb15e4298c2f9627732bce5c59addc8bedbecba848f5a436a6b4b3526f4b447dd90be58b11e46b2d58d5c5ad296b2bcb17dd69b5ab23f92bd6bda1d62fd6b56b5ab76ad5ab5ad6b59647ab597e5ad6b56b68796acc9f5bdeb58bfc796b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c106 : Stage 673 1689442662658439 → Stage 683 1685578337592522 := jump (decode 3100000 675 4 0x99fb1b7a534e4417d62bcddbb5ec2c7fe0b4d613eb5922dcd035b55eca6cc1de15d48f410bffd999e73cdb6b4eb4cf137d89f04795ea5f3dd8b593bcda7e5afb5318af36119eb76687966227d6d65b8d69dea96b59def2d6df65ec47fad59b58e6b5a8d62fedc5bb995ead66eb568c5ad6b4ca6c7ad62d6b5ab2cd66b5a9356bad6b5f9e5ad6ba0ce988a99e20d27a5d52ef2ce9fc73c90edd05f1cf5a059bcd65788f74ae713eb65517c4c8af467ac8ce6796b191eba394cf5bcb0c19fb133b5ab09d91e67952c5050ffc2117d659caf23cb96a563c5933caf5a92565a9dad6683c8fd898d6f776b5ad65456b5b1e64799eb2e3f56a3ead196b5964cb76eb772d64fad6b6bcb5ad45f596b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c107 : Stage 683 1685578337592522 → Stage 701 1682957996321252 := jump (decode 3100000 689 6 0x5c2fa4eb2688f732b662f9d433d53058acd2f574c726ba2b517cc2d15e705f2b4a6979a46f795e56eab2f3f115e456742f8b934a4fbac5f7119c95eef664b76b3fd66d291ea23d17c22727c5ab16917d6b57b5a47ad5a4ecad2d5647a5ad2d6b4d5987d5ad6af6b73595ad6852ffcccb5ad68cf2d6f7ad6b5ad6ad6b4bd6acd3a6d1b7eb47f35846717caf48f6db1257b4c5f75b2b43b323cc4fa4cf42fa55aa0d664af315e8be50fe7bd7b2b265a9d58bf878d4765c47946b2d652cdd742e6799a42c6daad58e33bdd655b8af6ac58fd96ec4fad5aadb25ba5555ad6b2e6b5acb5ad6fb1fcad6b55ad693e5acb352bd6af6b73d6eb5ab4b5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c108 : Stage 701 1682957996321252 → Stage 719 1679020153963666 := jump (decode 3100000 707 6 0x3ad4658f7bab305f15a2f99e3fa17d121e4a1e45f28223c747248799b2a8c2195a54b5911ec45617d2bc5f42c33c81be4d5bb104fa478af42eb961fca8fe5db70579556578eeab2d6a479bdad5b0cb15ad6b4fac2f9a56bad6b596ab5d0927defa3cb2d6ad6b2bd5adacef55ac5f5ed6b75f5eb87cb569a34e9a372bf64e578d0f4cd487ec0eab645f2a45787532e4d0be87876a6548f5edd298f0e9593b5e0be2885743caf2cd677aef645657b69877eddae8429ed58ec7f33cd25785d82f9535b45a562d58f75ad6a23c1af6a4f24ff723f6b5aabbade57ad2cd7b16ad4bcb5acb1aac8f35ab3b5add4bd7b3ad657ad6ae8f56b5595eb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c109 : Stage 719 1679020153963666 → Stage 733 1676044563316102 := jump (decode 3100000 725 4 0x4eeb1fd643bcd76da73fd0be11eb8e9733b31de574ff315d222a217cad2bc5f547f16d948f5d08fee6a7096639ea87dab4af4c6afe2d78b2f654c8f56b79dcb2bc678aac8f17a2d2d76b347d9e581999eb2cb5a5e4db5acb3bd9de45ed2b0beb5a579d6ad6974daf65bad6258b563fad64bd62fad5b0fb6b599eb5aed6b5ad758be7bd4dd1ea50ec44b35a67999edae9933d2d35455cb414578be0beaa50f29762b68af2550beaafaeb2d5df4970576316b1133deaf5639b519e676d5d66d11ee2d8accef356b3a4bacb58b165d655bad19eb379ab5aceb5abe2fac5f1c5eeb1ed7b76b1cb4bd35b8adc7f56b77d5b6ef6b5acd6b5acb58caf5bb2f6b5a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c110 : Stage 733 1676044563316102 → Stage 743 1672564080807152 := jump (decode 3100000 737 3 0x273cd7b0a7b1612f48f715b39e223f6979da4ff351de436919eb9a2dd66e84d6d975d287a35e46aedd6a1cd0f2f6a17cc1dad082fa913d9de47a2c2fa8ecda5eaa5ad999e87af6ac9fda5a99996b2657bb22fac7bac34b56db6dad75a2fabd85f5a67ac5f775ad696bd95e5ac5f76eb734acb5af6eab2f69596b5ad687ac964ab11ee962f9d4b06678c9e23c87f3591676ba1ae7a99e5619e45f75ed4d9ef13efb21eac69089a18eac26c076711e5bc66a748f71d711eb42bd682f94ef7059633cce4f9df7ef759cd3756854ffd57cd2bf69ad2bd6c78dd6b16e9596eb4bd696ad6b24f8d57b5ed65acebaddacef5acb32bd6b596b75ad6a6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c111 : Stage 743 1672564080807152 → Stage 757 1670163153970049 := jump (decode 3100000 749 4 0x1b730e3b5bac9595ee7ab8b293cef3fcc2fac110cd9d5dcdd5b23d45f3316aa56e4a7aa8ff0fb0a9ff867b8dd62f8af4478951415963d62cee2faa23c2fa58be63fed534a9ad62fad1f30be5ec74b5b53bc3d856b1e6cdb5d13eb8a45ad672fcb5469ab1842ffd569de6aac5f5b66b2b2d66d65adc76d7b55eb3adaf5b9758beb5ab3bd6b5ad7b2bb7ab366124b1dd6317ce33bad2f730b23cb26f9dd5e133c6ca94ded2bc4766c2c5f723b2bd0b321eab9815ead685f538f10b5ffb8399e54ced7f1e91e0b540b4758fb7a66790cdffa95e2fa4eb2c15edcd19c26ffeafac8f23d5acb2d58d67b4367ffb11eb2d5acaf4cf592adaf5ac5f0d33cb5633d65ad6ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c112 : Stage 757 1670163153970049 → Stage 769 1666886863168542 := jump (decode 3100000 759 5 0x25ed6ab205375923dceef6323c28cf027d523c5b58ef2d188f2ceaf6075264ef0dd58217fe45f49104135aa962dfaa95b80be98f3b16aac595e12d6119bed7495e9ccafb28fbad634eb73b48fdac9f08dffbaf0f2cd6e56b4ef2d6ed6ad5bb5bad7b56b33596b55ed62d656ad6b5ab584cffd59addcb595e23f845b48a45f2c673baa324e457b3eac8f1cc9f15a67d5e258710f291e2fa1963d6f3a1e4cf497aae7b8a9857b95edb3b1fd62ff5e9a1385794e687f769badcef2fcc1772d599e2bd66d6eb5aca8ed956ad5acd6ad6b775a3dab5a5ac5f58b56adaf4b2d65796b5ad6b5ad6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c113 : Stage 769 1666886863168542 → Stage 787 1664392324313398 := jump (decode 3100000 771 8 0x28d2d4a165516e2f8cafdb8a47acae84ccf52b7047a536e258856386e89f5c37356e5f8af8bf6ec8f56746bbb09f0ef32a4297eb3db64f8be11eab5ac4b59c47eced723c517d6457b6fb0dd2b59374df4c96adcd655bdebfacd5ed5a6ac5f58beeb47f5ad617b5acd658b5ad6b59ad6b35ad56b5accf5accf2f17a58257966e98be2db4c7846ffc6d8be8af2715e333c2aa0dcdd7995e95b34a663987ca23caa84b425781bea265a49f15e4ace6592b27c696359a66b582d33d55b4fb9b69cb5f63a6b591eebc3cc7a47ac535ab2bd6acab2ccd6454d5ad699625e6b1d6b1eb56565ab5ab595ad6b5a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c114 : Stage 787 1664392324313398 → Stage 811 1659844684523692 := jump (decode 3100000 795 8 0xaf787f11e3aa2fed6d9716ebb79b70eccf4cf02a58ecb2aa9e93ccf27c1fdcca6bb55b99ebb583b65959be96323d5425b7245f24aad5ab45796a6787fa4fbadb4479aaca4bcac63b59ad48d5ab77b7755b8fed8ef564b59add668be5ad617caf5afdf2d6b6d695eb56b5ed4b2bd68beb4d6ab59617d775acb595eb12f2d617d3a58f234dca14c462f9159ae92caabc345766d6a89f15523c217c7172958feb83d962fecaf1b0b17b5693e49d5ae5bb6e63633f2f5abdaf6db9a9deb05a5a2d64b5bde62fa2ceb334b5ad0f6fdbcbd5ba896ad65edcb35ab5ab49f5acb35cafdad65ad64facb562bdca2f8ebd996addcbda6b53d74723217cd5168b7132ccf2934565c2fb9a588f28be62ade1f4c1eb25792c88fd8e6f68beec8e5d1fc2e9991bbe57948a9ee56b1d17d62fa5eb0be56b56b5acdf2d62fed6b2adca6acb50bf76b5ad6b56b72bd6b5d5f6b5ad25edad27c5f591e6b2bf6ad6eb2d7b596b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c115 : Stage 811 1659844684523692 → Stage 823 1657418799184051 := jump (decode 3100000 819 2 0x1c5760ce22d0d45f4b0fe1b5a5a4796945f272dd9b511e6795fb16479657b226d75633cb298bebb17c5f516ec7b19317dd1a47b9eab62393f62cd491e696ab4d13edae57ad65507586b5ad2c8f1deb3159a17d62e5968d5ad65ad6a5ac2f9a5eb5993eeb56f58af62fad15eb5ac7f565ad6bd9d965ad6b413ee484fad59bf03f91649a96874dce67717dcda49e57a3fad976908f2768bee92fc49c6df94b56d3aee7989f55daee7d8a53464855fff6478ef4ac57ac6a87095ff8fb2d3f39a4fd6b4b77d59ad59a56a968dac5985a5e96ffad65ad7456b11eb56b56acab75adb74a5e5ab2d6b5ad6ad6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c116 : Stage 823 1657418799184051 → Stage 839 1654371022760322 := jump (decode 3100000 825 7 0x9b95e223c3fa3b027b563a339637c76b8cb54d6ea239e696eb756ea3f99445519eb3194b246d0564ab4a19ebb9d32cef5b6b07b56a98cf2d496ead7fc6b274ff15e561b759d6ad33d633dc9f32ceb35ad62dcd0f5bad596bd8be5ad5ab15ab5ad6b19e56b5ac5359de16ab54cd8d74a36b413bd23dd47f48f74687784f614f1ad1b3eb1951c23c642bbf8762faa1d83d3a98917dd28b4979cacb4ed33c5af4e5905b1f18f48f099eb77235b6a96ab1e7faf7b5ad355bad6ed6adc8f24f5b9aad6b2bd5f6cb33c59dad6b5af6b05f752d2f119ddae5788c9b82b61254ef59be33c47ad91919e4eb7868fe59d48f1bbb76271644fa3fbbac6731aceb656b0beafbd99e35b72fc67aac789cacb53ab1b108ad669596b32ad5247bde5b95ebd91eb21a7ff2cdb9ab412cfb5a6acb2d6b55ad5ab7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c117 : Stage 839 1654371022760322 → Stage 859 1651348720169978 := jump (decode 3100000 851 4 0x76b5c2da6b45fdb479add0f1ec9ae48f5a9de2aa9da191eda17b52d26a62916732bc4922f97da92cbf2c5cadad08fffae6711ed887949d42c5acb1babcbd92caf4cbb5b88b595ad5d66959fe96b5bab5ac7f5a67acb756b5bd6b55ec8b56b59d667ad655a2b717d1ab4479c1e1dccf4d721e5799ed8dd3daac1956b1fc8e2f2a499d148f54afa60693eb7153f6ce3fd0f3a651568b8ac7f25722b4cba3fba962f99ae391c45f35ad6b5baf65ad68b2caf717d56ac9696b2d659697b35ad6b17d5add7b5ad6ac7f9cd852ffd4fd38ff24d4731556e5f8be862cb7693e95e6d54404b32bdee4fa22f94a7636a8b721cda66a11fb38f5d691eb4c3ec8f1f65f8cf4b58ad6a97656a671375962fad6b568b2c8f3997e652bd7b5ad6ad5965796b5675ec2f8be47b95e5b96b33caf2d7b5ab75ac5ad6b3) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c118 : Stage 859 1651348720169978 → Stage 881 1648518956992253 := jump (decode 3100000 861 10 0xb14ce4efac5d7f2cdb10511eb8c7f2bdcb75d2c5f319c758fe7551d3736ba4a760ad28b53985a8cf5c2333b447acd4c36ac47ae2bd8ef82bd5f4b56ac4b1fd5ca9ac37ffeb865ccf1696b776b5965996b7612bff156eaccf59962d6acf7bacb755ad696b596b33d1fc96943f9d6b4c2c247b9e81398be47af6a66af0bedaab4d168bea15476db90abffa926b8665f8af0c591e595eeb4d6578e5d11fbd885f2989bebbadb4d6bdae4ad45f8fddab423db5ab759927d1996b564b50b4af19e5aad666795bec62113ff3597eb5af66595ad63ff63f92bdd9b696f5c5d0a4f95673b83743cd6b8b4e2ce95c61968337dd7fa66f725bb0af70ae4f4d657b52e15ee8dd504af2b11e3b5acd15a34cf112dd58af463fab2bd2ad23d4a6b48beb4b5759699559667aacb2d565ac6b7be4f1fd685f7675ad585ab5ad65abded65a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c119 : Stage 881 1648518956992253 → Stage 907 1644979265896984 := jump (decode 3100000 881 13 0xaa616c93e4ac4ca91d17d655adac9d1b8e8beb685b9965596d9949f7bcd92f66f6ca333d38a697db8275ec6ec3fcd23d587210ace164cbf2ad5ad6ac5f353f23f657eceb6f6a99b38365bb6b5ab4b76b2c7f756ad6ad6b5b9ad56b48f4d689cb7f48f05f78bcd34ba1cc88f167a7dede265dd251a9ba19e71d1acbf1fceaad6762f8d385f1deb51676727d27d62f85f43c9ab33c9f1a95e478fb2bd91fccf2c7ed6ba3c9f7bd16ead0be123c94ac9f71634c7fd96edb5ec2dd6b75bad6ad5ac6b5ad595ee7a5ab33d6ad66bd9697af7b3b34c547f6cda447bab7a2bcba66865798bed6b34ce95a479b517d30167b247b52ba87f59ed818be35291e557cf5d0423cef2cb456b374b19555a4fb96eb290f35a9c5f5acb2d65e5e568799dad2d5ef6b566b5c9e56b5a57acbaccb56b75ad5ac5f4b3) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c120 : Stage 907 1644979265896984 → Stage 929 1641321215515935 := jump (decode 3100000 909 10 0xe2d720d1dd53fdb90ff3faa95ecb5d91eeb2671988affd232a8f9d7132a47acc5ef2ccf0fe3d91a4ba1e23d545ed492bd30a15ea92f35691ee578af57a65dacd47ad667b8b5acb0caf23c25ead66ad65999e6b3deb596b32bc6ad7dadef2b565ab5ef65fad6b5aad5a5a9d6e39d3aa2acaf48cdabdeb8af11e95b83f9848b2c955ab0af3677bcc3faeddcab65d1fc55991ead5f23ca8990eb4c745c5ab4b19e755ad96169597eb15fb4092bd63f9152dcf5a6b4cf2b5d6b2d589f97d2d6a2f8b2cff296ad62d6bd96b56b56b0b11e72bf6561de93ea02fa8b334b687b9de69c1de12040b20ba744bc27fadb2303fffd6679ded5cdda3a2cdcaf25c5f5aa33c3facd63d6c448c5f2b11e6b58bebb4acb43c9f5ac9615e972c2d759655564b58b5becb2ad6b56b5ab598feb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c121 : Stage 929 1641321215515935 → Stage 947 1637911816564356 := jump (decode 3100000 935 6 0x3bde2a45f56594c75a1e085ffb99e985f46adc4c7b8d58659d69607380a9ffb6bdc36b788f5358f7912b316a6a575843d3f5ccb311aa2c67457ac6db71b6aa103ff057938b5edeead6b5bd66d465acb5ecaf5acef5a95ee2f9db65796b0ef730fe2f97b59c95eeb56b5ab5a5b9ac8715e57ba84bbda3f81e3ff56b4b3860f718f03525ac2b95e463085f72ca2252aa6785f0d476325e91e221e96e2d2262d421ffe2f8d6ed633252c7f59d29e479627f6922fa679caf4ad66b75acb15eeb33d66b2b2d624bd6b5ad2d5aacb4d21fcc22fa89aa2a3fa4fba48f5ac3ef4d0f2615e15a6cbb2bf611e35364f0c65acb3e3ccf22fa4ed0355a5abeae782f8babd8a79bb70af2c75899dbec5f4d6b76b23d2f67531e5ad5ae6f5205f427d6add65ba95ad6eddad6ad58b577527d56b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c122 : Stage 947 1637911816564356 → Stage 971 1634813574480533 := jump (decode 3100000 951 10 0x17594ef1a76cff2d5c75a9bad5757dd17c817cbe7a6d391efb4af2ba3bd6491e76692678fe2cececcf5cb0afc9e48c27db375b9fb29614caf58ca4b3249ab081ffadbd9691e56b7343d651e77bacaf2d6b523d3599eadd6b5ad6bdad643d6b56b56ad677462bcef4c2d1d291e0be51fd6b5a2bcc95ea2d8f42b3bc71a3acdd658fe13fc21de511e517c5281fca5fb744bd55734af5a88c97e9bb2c8f5acad696aab4d7ad3795ea5e65ad5bcb6c16b5956ad6b596aad6b56596b23f6add6b5acaf4045ab2c9f63cbda457b57ce18579a339508f16297b17c107ff39bedcff5a085f1fcd3bcad619747782d5b69119545f2d4b725ae5569dbb08f50be4accb4c692c27ddba8cf2b45bb35aefb2bc59af48f1fd6b6c20ffeb598b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c123 : Stage 971 1634813574480533 → Stage 991 1632364789285555 := jump (decode 3100000 975 8 0x48899eb4bf4a5785f58a9ba69d5f610ee579a37d30b2d116eb45cd2be4bcb4dab2d6b759048ffcdb14e4817d5d9b296a4d133c653c6e82cb23d6adc56676b5968be26b2dd6ab37797b9d533cad56c792dc852ffcd73275aad4b5a2aa6f969b6ef6eea5e50f044f88f7bc85a97e9d55f4539dc2f8d58ad43976b2fccfd8aa733c92a72ca6155f563599fafab4b0a97b7433d2cef593228b25bafdac5a6bb22fa6b58e6f5bd6966ab75ad677ad2b523c2fd6756b5ad0f5ad62d5b50f05782f9ef1bb5d097ed2cd86932792d323f992f3db986ec86e3b11fb4fd66b9e2c23bc8f5664795e31eb13e984d5d2c82ac43c9fa95685a47b966d569b9daed6e6d5e239e2f8ff4cd8d64b5a5eb75a96b596ad62d66d6ad7b5ad6b56a47ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c124 : Stage 991 1632364789285555 → Stage 1013 1629065090814451 := jump (decode 3100000 995 9 0xee2dd256b07a2fb89922be883f932bdd27f66ddda17d4e6726d0c811e85f463def1e5c73b4c47a1ea58c5f588f575a508f1276eb25b953bcc6dad0be8b17dd6a47addacee11eb7257a9eb58be2b58be247ad2bd5ad5aac6b5ad5aad6b4b56b96348f338b56eb795a247ed6a15ece9b08f7712cb74d9caf045f1fe99ee5993fb576e58f55933f65511b5a91e539ec292c3b8be56b3b2d1a9356cd6367c8bf3bf65b9db596b35b965bb159695ab2d5bad6c7ad6b2af65ecc6bab96e591e3fa5edb2ea545f1752dc01fcd174adddfee5a6b0f79cb4aa76b0b790f0816bcbb5b92d7533cb0fe95edcb376a9ca5ad598e7b596d5a73597696e2fadaf75ad6b5ab2b5bad6ebdaab5076fff6ab7965acaf5ad6aeb56) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c125 : Stage 1013 1629065090814451 → Stage 1031 1625304355250082 := jump (decode 3100000 1017 7 0x2ea2f9ce89aacb63d223d342c92c4ae64d73dda2b2c80e4accf38bacaf1fdc4f8af1c10f22bcce5756adaf072bd2e3b48f196b12ab523cd956435bab63d2d7b5ad5bd93c59eab56b5ad7588fda916b5bad667acb4d3b6b23dc5c37b1d61de33ce5a8d6b17e91fc33d0f44d78af509f39774d62bc8f23c9863696ea281fc57bab2db52f1fd1f6d4acc5f23d662d199e325b94c9f5bad631599de4bf65d52d756b33c27d7b5add64796b5ad23dc8f27c31eacad6b55696450bea87b8fed944bdb17324a5b6e5cb28be2cdc62f947f2bd2c8f072bc54c999e6a2fa9deb5a1a363dce8b5c5f6d2cdef76e5dd43b8be9f9ab933c1322f8b5c9eed732cd7b4bc23d657baac6348fd8b58ab566794b4e479ad6b23d5accf5ad6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c126 : Stage 1031 1625304355250082 → Stage 1049 1621506952721681 := jump (decode 3100000 1031 9 0x745f4b38be0f62f9c95dee8f4d2f76b4ff456cd4af31c56e45f5037e6876b571633d33ced58ab7585f29facafd93567d6f58eae62cc8b2d327dd656b2a0be5692f2cd17d75ec8b56b596ab5add587f592d5bad6b4bd33d7b3545728cf294af06ce725f9c602fef65923d223419ea77ad51693e0eea3b4e72b0e74dab2bc23d317f7b4b3217d0983cb956b3bc595eb83d6af6eb3bd6b560b77b5adead6b593d677acb5b6e9ac47b8eb2d699fb56b75ac5a2dd9be5adb585619ccf56d860c8f3fd06aa99a897a8715669757456e540dda893bd97f32aab2d4bb17cb48f7307f51fcd6ea97916b3759dac4fa56b1df27ad8f2f6b5675659dab35bad591ead35a72b48f396b56bdad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c127 : Stage 1049 1621506952721681 → Stage 1063 1618772466280276 := jump (decode 3100000 1049 7 0xa0e55a148b1a47844fa6845194ba85199eb1fd09d9745f25f5e086ebce12bff58b259d9d50c55b9423fe9e534fcb2bc97a5b8b4ef27f39acaf31e3bd498ae6e5add7b435bf732b58bfb23d6b5af6ad5617df7b14691ea9329598e9b19b90735ab1847909a31e54bd14df65accf12f17d62901a73093ffa95649323d6b8e2ccf5464e2f89f12c559695e96b5a5acef2d591e77ab72e1f759b75add6b5536599eab56b5adcd5813e74a8eb0b753df62d432bfab1928804effcc562ea727c5bed26e11e7256892e4b4bf37d51fc9d5933aa4ce9d95fb2f63fa96eab2eb0ac5a0f1ffb96b756f11e562fa3bf65562d74cf5ab56b56b5bab5ac966b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c128 : Stage 1063 1618772466280276 → Stage 1091 1616007555412285 := jump (decode 3100000 1067 12 0x30b4928867884effd389f2165e9e695e584d882fc54749d94bc4c978dc8f18af36152bce51f54b1d27d29a08be317d08f382b594eb5317cd6ab3b97b60f0956ab2d6c9e23d43cb0be67ee1f5c9e2e79ad635ab5ad5ab5657adc8f5ac3bac742b89da362c723fa5d1b2bf699eb5e875a996c8d9ad517d6c9d64bd4da3c6b54cf08f3375acdf33d6b2aea79acda6a6eac5f5c8cf4d4b52bdad6581ab4af58b356aced5e8be63c4fab58be85a6b5597bd842bd17cec75c232d091ff8cf2bd1ae93eb5c8c491b35377c7a877aa2f99eaaec633d626eac963fad1db23c4655a46a2152b10be5ba1e8b4935bb48395e6b4bcb9a5ad6b589f2cfb11e5ae696167ff596b56acd6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c129 : Stage 1091 1616007555412285 → Stage 1103 1612975397621778 := jump (decode 3100000 1091 6 0x1c8f719a6a2c94cec94fc10f4468abe88f0af5d64c79adeeb5317eb6ca985f5aa8ba4ec6792f40a983ba47f474b2bc86a47a4b2d48ad5a6d756b0bee2ba5ad6535ad6addab48f5ad7b56b48f2dd6ecda2dd64791c4a2fb6688f73bd6f12cb5a2fa91eaf6a5e678d2f1a9459bea27b27c33b213e748f6595ee26b1497d99e2f8af5a9b472d17f6eb4dd8d2ef9515eacb596930beb4b2f6b15a5ad62b597eb91e0d5ffad358ad0b4562bac23d0a2b1ab074fcaddb83515e17cd486d45f2b05f1241a9499562b32b4227fe33d17d9f56b6c35aeb4ad44ddb6727d5596c96b315eeadf4f0feb2d6b0a2f5835ab5bacef1ad6b2d66af6b595d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c130 : Stage 1103 1612975397621778 → Stage 1123 1610397945561827 := jump (decode 3100000 1107 8 0x36c2966c9f22bdaf21e5adcb10bea57b6267a40adcd8bd655aa467a0ca97972d4ce8b56974a477ac9746359ab43d674d6accf5aca46791fb3bc45ea923c7f2b5a59f0f596adc8f5a17d66a57dd76b5acdbac5a548f4c5f17d03b5a6cce67dd8a85f0bda52f158591e4efd8b38b6b4af7321c88f459b5ae68574c3d84aacaf594b5b3dbf518f56b8d5bec8cb535d0f5aab19696edd667adf6b5596b1ad5adcb5ba13e544fa986678af447b9a2b56eadd2f4aba3e3515ea7d919ee9a7647a5054ffd2bdc2fb98237feb24daa57a669d6403a5b15e697b9a9fb6fb6aa23717d643958df83d56e2dd58be0b5623d65ad6ad6bdad6b5ac9f6ceb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c131 : Stage 1123 1610397945561827 → Stage 1153 1607913505682661 := jump (decode 3100000 1127 13 0xed5617d71258594eb4cf45f54d38a47dc267a9612f33c8f769d6fb34af075815a4bc2bd2f2d14569b2548f2cd10be296cd23d67f92d2d5c5e5b6b564bacc2f9698fe5d846ffd2d6b2c6b2d6aaf2e96bdbec3ad3280bb20a467b84d23c98ec42caf74b27b2bc4f9deae948f5a67768c4b5a463ca713b647a47a97e6b5ab17dc56e83faccf2cac872bc5f41fe77b3765bcb585f58c5f3b77578791ebde1eaad2ddbab56596b58d445cd1fd2d64f1908be2bdd58cf3dab52395151087f56d23d12d55319e55fd5b1d5cccf284b4c8927b195e96e7eab2a6dcf2c32ddd667ad6b422f95eb55addadd35ad5ad6b63d4bd) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c132 : Stage 1153 1607913505682661 → Stage 1187 1605454766531183 := jump (decode 3100000 1161 13 0x527c07f594850ffc92bd2e2f330797766c76e3c2e7ba82fa6f9ef44327c8f16ab0af2479c6dce2d653212d5edcf93d2b32c47a0f64ba478b33fc8fee565ec5a7b3fd68eb5aed2d2f5add5ad6ead6bda5a1e2e11eabd94f73d810fff5ace579956b1e915fb32b2e8b25272e98cf167f81de47b2b1b88fd8dc6cd7b6b32d564fadc2fd4dcd5756ac1ab495e5ab496ad56b5ab57dad65a6faf7b5abe67acb76bd42c5bab0fe312f6994b1e1351a55ed2f1fc63093fb256d905f5b6c94b7b1e51e6ed1fc1361cd2b56e67ad52c37585f4eb10f5a5bacd6a9796b0af715ed97267a58d591eb5a99eb2d6143da7a7789349f705793b26d1ba9f617e988d64d68d8a24782fa5edd9c7bc47ec1ed77b0dd1d868617c5f0beeed6b26ac72e9657bad6b1d2b2d66b1b4b575d5eacff753d6b2d16ed6ad6b4dd7dad6b347f5ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c133 : Stage 1187 1605454766531183 → Stage 1217 1602743732776443 := jump (decode 3100000 1191 13 0x433eb5c933d6657948f10fa32fb1496efb57bcea6ea3ab2a1eec26f685f5621ee94af5c123dd58464f97da5272517d6ad56247a3e7b1ad662a47acb5568be4fad17d66ad5a56b57bd956ad5ad17d6ac173247d6b53bda9a86cbd95d5a7ba3d331dadee634b27d40b442eaa99e17b6dd6b512f593176ded3425a33bf6257bab195b179e7eb2d2caf56acb588f5a7be8f5ed5d6b566796b7ad2f57c7965addd920f6a888c54db0b213d85f18eb525b96d2dea27e26ad6e8be4af487cffdcb7568be18fff4b1e4f9714cfc5ab5a4eab569fa68e595e47acaf387b65ab58596b56b597eb2cf596b5acb596fb5af368cecd67727dc2fad76678e34dd5966d0be93ee17eec7fa2c7a164fa88acb15e76a2963721cb44f88b2478a5f8c8f2bc8f5671ab43fcdd8fe9d6ec3f378bead2b4bd6ab2cb27c8f27d5af6eb35ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c134 : Stage 1217 1602743732776443 → Stage 1237 1599056286051308 := jump (decode 3100000 1221 8 0x158be5595e6ab1d0f1dedba55a555a723d2c7547bd6f717d608be24a3c49af5417d6831b5dbbb1de1e1869893545aaf64f95591e0beb53591e3bd1ef556a2d6b5bad5fcb748ad56bdacb335b91b59647a466a2e24dd4217d2f33ca6edcaf13ea33c8f21e227d9052ffd5bfd887bc17cd0f7a99a196b56104ab7291ea8ddad33cb45ab133f65ac5d6ad6b27d6b165ab4dcbfbd6b5ad5ac9ad5964f96b595e678978e8bee6fc53ba2fad87f550ab4ccf4a8af4af665785f3a3fbba4bf0a9ff90f736a33d6ab74365a97fd958db36cec3e44e8b5aacab4e62faeaaa6adf6acb5ad6acd6acab33295ae2e95eadd6b59d1a4bc76edd0317f6479d4aeaed6233cdaaa5222af8b72bcea2f90e90672c27dc96ab09fdb2a63bc8dbac8f57b4b4ad6ee996ceb59621eeb595ead768f4562d648f4d5aed65ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c135 : Stage 1237 1599056286051308 → Stage 1279 1596622378232568 := jump (decode 3100000 1247 16 0x36a17cd2fd56f2b4bc9306dc97bb724ae2fb82d2e1968dd727d3696aa0e4ef105f564e57923c8f16eafa2fba5e2656879d52bb762bdce2d298d3cb5b8aca175bac5dab55a87aa5e182ad6435da67ae7590beab3aab5e54b5011e3a42d2fd0dfffacc3ba8fe252c353570af0b53bc17f7b508f2a47ed2c756ed3568cf35575847ad6bda589ad582fad2dac6b5633d1a4d8be90a1e3de2d72bd4ac9f17d0626bc3f7fe678df2c23df60ad6a548f74ec2d373da594ac2f85f195d6ad6e3b5666bb4b4b75bb596ad5aab17d2c9f3bd5bb2fd2512d59ad6b58feb5ad0f4125e91e4505912662e48af1fc17ca4af11d0fe85f33cad61288f4d4cf13e47a2d952bcc80d945dad96e917cd88f769acaf72bd6ed8e2ab564b72bcb591ea74ac) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c136 : Stage 1279 1596622378232568 → Stage 1297 1593252265691075 := jump (decode 3100000 1281 8 0x11aacedba0fead6a8bfb2c8e8e1fc4c963d09f60352f2e9d4af4ddd16b2cb1498a0a64acef58af9bee57ade6ba58f5689f76eda75b9d2d6daf6b056b56eb57a7b96ac67ab42d6bad5ad562d5a254a3b285cb5c03c9eec537feb290df1d745f4bf4cbfb49f75cd795e5bb5a5323df63ad22de96eb5c8d5a87db5cc5656adb16f165ad6b35e2d595e2ad59bfb12f2b5bb2b599eac55d19ef32d08a5e23d09a19e433d50beeea08f73461fe605799fb596bb7356fcb66b87f5b2bcc08f596f7acb523fa39d63d6ae57a58562fa57ad5b47ad4dfadd4f42d627595ad6b5acdf0aa64fad2d11e9de85f4f57ed05fabcb6cd725519bb4e697eaed69a3e2f88f6d1b14988c194945a96a65a5eaad6ea7566721ec5e5a17d2bda6596b5d5956b5ad6566b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c137 : Stage 1297 1593252265691075 → Stage 1319 1591309855141349 := jump (decode 3100000 1299 10 0x5f6bc4e5682e5bb4b4dcd0f0baa31e8715e9a56d9aac5f5d8dcc2f8289d65acead84cffc57a17f6d91e1fd5ab17cb25c2cbf596af597f29eae8b72d69ab952f564796b59d58b5a13fff53b33d54c5f066ffd415ee5bda72db569a6d5a869ffc5f2a6af6533b405f23846b07dae6742a5ab95aeeb5c97aecf462fed5ad5651ab0ec6b5ab395eb5b93eb5ad6135923dccf45f189de22f82fa6adfcf101ff999beea742f8972db33d2af562eaa70d62d41762bd500eeb6dbaac57aa11f1789775ed4dd5bde75685f6569b5eb4cb5ab26b5ad695fd4ef1d4819e2faa3f96e2a2f96c7a2cec5f50f56a0ee4bba7d945619e93eb9f6b15b82d82dda839ad30afb6c9bad17dd4ac62d6fb2d6d656b2bd6dacb5) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c138 : Stage 1319 1591309855141349 → Stage 1367 1588355359871328 := jump (decode 3100000 1319 24 0x7bd68a371fc2694ca9fb1fe8ae92578ba1b2bc693e8b28be845f8be168d616693e4e3a58b587f1061ffc774d673bd556b33c9be163ff560beb3add6acd2b75ad6ad691eb5f9ee5b931ea17cdc25727b0348c795fb55628a9a17c23f97e7dec0d4f58b532b373d89bae6d5dc2d56823cff7dedb0d2f35a8b25796b23c5f5677957f42f96b52b596b56bdba1adca8798d754923d3614bc95e5aee3b18cba89c47aeec5f095a395aa43c28b957b56730b23ed6baac53d565edcb51aad5a274af2dd6ad6af696acdf5a147ff02fcd0beeed2bcba5c5e7b76e64fb8fe72ead8d62aece579746b57b35ec9311ee5785c5f46e47f20ab5b8be2cff87f5b472647ae85a5f47ab7465a976cc5f48f58cf0af5bb5ad16b4d6b2d6b7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c139 : Stage 1367 1588355359871328 → Stage 1409 1585766688257666 := jump (decode 3100000 1371 19 0x728bf50f566578cedb86958711c5f727396fc89c231ad63c8af6c5f5993dd9762daeb4b16ba44e2f93712f72dcb2bd67f9af62d62faad6ab23d6f17bde8d6b5ab597b5adcb0a17c47848b6e65fee8c2b42bdc5f523d6ab1c9f32b285b7feac5f47066dc05f0df4dd7b03abd11f657a15a4db7aad3aad6bed562c5959ac8fd8ad61b645f257985477b966ef1b547f59a26894ffc90a653cc6d35baadb5d703ac5ece93a5ac967f9615e089ff852569daaf4cf56e599eb470fa595ac51d62d16478597d8b547f33eca3fa1ed9c91fb66f4cef4969d69db9e2fd5a8a67933c38beacbf2723c97ec2b2bd2cf64b91e923cdbaf602bc96595ad6a6e588f2d6e2f96ee969597b5ad2c96a1e595e) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c140 : Stage 1409 1585766688257666 → Stage 1433 1582951070385725 := jump (decode 3100000 1421 6 0x1cd6a37067a9e822accf423ca55a6a879d3aa2f8b2a1697a2fd23faf7a87b6e96b2b589561dbff75435cb14cb62fbbe9565b3b4c7ace5acb56b55acd156b5ad5aad6591e9ba17c879ec71add66995f66cd1cdd8917761dea60cced452f511e1ab6dc566aab8b2c66dd4b4ba15ab5acc5f2dd6b16e5b961add63dd59972d5ad6b2c8f5ad4ad6e7346d75dbab05a56a68dc8f05fdb82de4f9fe5dc287fe32bdc91e8c7f091ff85aca4ab4cf4d94a68b43bdc89f275a5a5ad11ff6af999eed4ace99ad6596af66acd47bad6b57b05a726a45a345f2153ff505c05f18be65c3975a5b195d88effcf7b82a7fe5b33c70b587f2c8f2c57b8b59595eae2b74af65b9acd3599ebd8cb45ad5bab1fc356b5b5ad5ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c141 : Stage 1433 1582951070385725 → Stage 1453 1579645585565100 := jump (decode 3100000 1437 8 0xac770778cf599a91e779cad5cddecb516a2779b49f4fb48e5893ec36a2faa112fcaf05f42d4dc96ead8beb49aaccf48d5dd72d631af6b56e2feca6099e98bebd834a5794f1ff687126c22d7b6c787fea282f9fbc49f582fba27cbdec95b8ab505ad6ab1ad52b5b9a3eb75935ef56b1a7796ad5599caddab2ca59a8e6ee3a9d6a10feab1bab13eaded90b2be20f1ffec6bb19de19d12ad6a0c56adb517dc2f8956b37c5b588f16b4d582f9a5ad6b2d291eaab59bb0be6b5a6b25cdeb5aad56dac4793e123ad6f277ecb6dc26183ff4bd569d97b4d69c4462fc54e7838f6e158f541e8b9ae77ec50de79ab565359ace5d5a5996ecdf5ad616d887a566795acb2dc) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c142 : Stage 1453 1579645585565100 → Stage 1483 1576978966491025 := jump (decode 3100000 1457 13 0x1327ce4c956b49f6d64788dad1e1a5a99bda87babde8fe8749457a6e57983daa2afbad4af7585f596d9656373a2fadd2d596565addce25a8beb55ad5a4fad65b45c3b5aba29561fc223cb0beb0efffd5ab2ca565a8b5b5a67ba8fe2bf67535aca2987d2767dac6b17d6a56e535535aeda479aeb592cd6b5a8b4ff58b4b5bbad672ad822f95e3fa62ddda0df4e2f956d95ee4adb111e2dc9d96cd4cf76aa5131ad661fd68fe9ed76b2fc45b8ad66bb596b3ab2bd9611eeb5a9eb7358beb759b96b5acaf19b08f17c657870ab71bfb25e4005f55cc5683f88f312d255ac9f5b1fcb9d6b18bd69bab2c96a4564596770ef6e57a5959baeb56a9ac96b57b5add66b5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c143 : Stage 1483 1576978966491025 → Stage 1511 1573445412265791 := jump (decode 3100000 1485 13 0xd8375ed7b5a1e68dc91fdcad10965cdd8a1ea36bb77d6e2f80d7ef7679a1e533359d2efb5a1af6479f64bc5f251abdad4597eb719eb413bff17d13b0b5ad6b116e4dd0f7775ad668f0b1e2d35c8b3a0cf235a6c754635f61ac133ff6d684787daec954e6d066b94747eacacec5accfdaab56e745f5ad590f35adda8fad6b56b1fc779333cd2812f2d7270ff28e3bd691e76e89d58154a5e2bca54cf3dea67945fa594964793e57a2111ffab5af65add65ad33d646eb506ad611bff5bde98eadac6b475ab2cd0f49f3b3d7b4a5a614b17b11d18252793e549baba1a2e52c43d2f385f57b560ad58c2faad3f2d6ed560be4d76b27facb47f5ab289aa67ec99f673085f37c7457a933f9d0be4799794b61fc8ec035a4fb1fac2d56512b5d8aaddc2d6da1fd52b13e1fd6ab556596b595a59356eb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c144 : Stage 1511 1573445412265791 → Stage 1553 1570792387285205 := jump (decode 3100000 1521 16 0x435199e66bada86479969b5bd3cacb256af544d7ec8f1fd19d92f5ad93b8beb049f35322b1258ab834c96b16ad515588f35ad6555adc578cf5acda7cad6b945ec11f74cb5b6bb5eed90cf3bd558455566c1c2cdbd111fc9f4dcb2d4b2359532c778beed973dabfb5293588f2cadf6b2accd2d4b593e599c8f5aacd8be5d1b63fb6ec74e77b3fb32b0eb90c439f6a51c3868be5ac8f2bc4eeabd9deb5ac2f8e11bff1ca59675ba9eb5959a7bcd5accead6eb7695ead66bb5658aa698ae2acb28c5f2c84b5bd15c224b543c582a7fea1fc325ad5fe7c2a9e19ef1fab7ec2589b5ab4b5b6ad635acae691e596b6d6d79ad56a44796d05c8a5baac1d16ec743c82f80a50b35d16a2b2bb2bd1cef772d5a3745f11759ab56b4ef535e3ad6b595ab7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c145 : Stage 1553 1570792387285205 → Stage 1583 1566976649490945 := jump (decode 3100000 1557 13 0x42ad48f5ac5ab5ae80aceb16417ccff58c8af5f6017f8f5b556ec5817d48f2a10be057a059767bc9bb596ad5657ae2fad65b9acb56b54b593eb2bdd5ad6b5aadac822cc6523c5f5a08be60fea8af44cf122fa95eb52f41d6568e0ad17dca2f96b4af1d52c2c6a9b8afda6ee91fb2c7f427d2d2bcb5d2d5ab33d406d6c67d2942b25d6b077a685a18ab2532c778ec5f2bd13eadc6578dd62fb8beb71ef7aacb49f2dbad6cb2b2b9dead2d9462847992654732bd2bde48919d909cc24e4aca95e6b7685f133548f4f625ea95eb3acac4f9ad7b2bd6bab5aad5ad6b3bd63fecb4d590cdd529b1e9f6626a96f0d644e696f5757bde8758667897e2e7898e8ecf1ca74c655a6932ba2caeb4b5ad62d6aad72ceb56b56558ef356b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c146 : Stage 1583 1566976649490945 → Stage 1613 1563784689421941 := jump (decode 3100000 1595 9 0xaea84dcd56b23d5d6a9b491aea76a5ccc38ccf2bcaaab743cad4d65564bcedd9575965862f92dd59b63bd69debae3f21eb39ab5ab16bda6fad65aaa9b3accf4d5c5f0d35960af752ad0a5695a3fb9ab17f645f33acd937719eb1659f53d91e7fb8dc0d756e54bb5ab59f62f97b23ce78ad69acd17cff59ab527c5f5c66b28550bfb247a057810f45a0d72da2fab056833958beec9f1fd58c9d61ce95acb2b43f63b59afc5e94d6b593e3fab6d59c3a6848ffd7fbed25933f6adf6b66d4d15f8788597899e95e25cb15e5bcff4db35666c8fda4b0e05d6e31fdb59ed62bc5f5dad55ad6566acb72b2d6b2d38d5ad6c17ca99ecbce63fa2d0ff348f5a8d1954ef12d3563b542f97252bc88f68f6d9f257ad65791496992536bef4e52b1b2eb3fc5797b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c147 : Stage 1613 1563784689421941 → Stage 1657 1561910332537797 := jump (decode 3100000 1617 20 0xd25869a748fd87f70a2b0e65377b1095e6c88f4466943b45891655b99e23caf325dcb70b16f379de5a5786986effd6b5aab708bffad23d5ab56b0fe308c79ccf5b8ef45191e19e7490caf457f5c5f345a1eb0a3a91f0dd34923c95ebacd0cf11fb516479618afa3c6b16a8b3a5b1e5ab7477ad38a7930a23d1364793562f99ad2f33c14c47b663f96c9d0be478be97462fbbe5792dd6ecbc4bd5acb1fd3f1fc8f19eb5aead317db54d69ac96acb6acb5d657973791e5a0d1ccf5bd62478ff54a2d6cb15ea5a736c68c7f168b9ffd6ad6a85a21bff5bc5fb5ec5f34ae15db105f73bf6a2c6b2e2f4966b75a5add5a5ad6b5717b1adb4a62c4e6433c4dc4bda712d6174fc8f17d6b4698be96f7947b51e4ef321ed2dd4dc6aad652f4b05ba6ab9eac6107ff55a167ff4cf5ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c148 : Stage 1657 1561910332537797 → Stage 1697 1559391051405961 := jump (decode 3100000 1661 18 0xa8704aca3187f5623d3746a798ae33a76537247ad3442faa107f777f1fc63f96a479ad6b5b6375a46c564bf7b5edd66b2b5ab4b5ad5a31e67a656674d656f702bc5ec9f89d4dd12e4b4c5d915e57d9309f3acbf09dead2d59d8cf3a2b5a6b48f2d69d6b59aab56b58c4faad6347f0e256b6b2a3723d17ca2bb74d330cfdb89f54cb8b2cc7068286add59d996eb2c25c67a97956ab2d3596b596b3ad35a5669c2c4efda23c963271d6a2dd63857517091dc8f598be960bee7bd2d737c59371f6257d0a1ffa6bf9560ef564fad6f71afb5cd658b64af75bb2ebcfe4aeacaa259652d2f0af95615762dcb2d6ed5995ab48f2c0fe5ade71656eb5ab559ab5acb4bd66ed) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c149 : Stage 1697 1559391051405961 → Stage 1733 1557046798501780 := jump (decode 3100000 1697 18 0xc6ec17d511b533773bf656b7025e3f9acd5a5fba1d23f8b485567583b5491e4acb999eac6b2c5f23f69e0f277ac4faab2ad5ad5ab5ad258beb5acd988f321cbff23c69693e9009b82bc5a7fb35a99eb0af5c5eb996a8b87447b6468f558976487f5686b595eac65673d0f596564b5ad647a3a27052e6849f312257aed55f45f1d75a70beb6ed618a6ffdf66d65792eb07f0add951673bc59ab216b2cd7562ace5ab5ad4251fd332b96611fb3a33d2180cf488cf565622566717c46415e4782ca23cb5addab76bc723cef4eb4b733ac2fab96daad56b4d6e5ab34e7f9ad2e37cd6aa83fad742c67a6d8657bb6e12b3ed6ad7588f18c5f719e12bff4cc7f75ec5aeb587f16448d5ad6b4cdc6099ffadc578bdaeacb5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c150 : Stage 1733 1557046798501780 → Stage 1783 1554453062576105 := jump (decode 3100000 1739 22 0xb62f89f33ccb2bd14b846ffe0f7548f28b158984b4e69b3955a5d95e8beb70cf564f9b5c5abd8a47a6a8fad95eb5ab5acd99ead63ad6b5a5589d499eb5146ac2b8a8db11ab6688f0bf594fb9ad14af6b7566c76eb2fb2d696b2a7ad65accf45ab5ad5a5eb33d2d66796e566e8c7da6579962f997510f0fb867a2f8a1e54ecd5a10aad23d325a52c7b90beeb5123c22bd58d637b43d15eb487ad5dad6dad5baac42b859a9b27cff2ea0cbf1af58beb131fb72042f999b7b45d005f288f4cf42d467958b595addb6d75a3ab58d65c5eb58beb5ed0b55a8b4d99b1c8a7fee54ac52ce9ad974ab749826f897b8cef164b1119e6dd5878ffcab4af4cc2d5ad6b5a9f96eb5ab35ae2f33d313e3fb95b926b15e8d8be8a5eb2591e64bcd18f576b17cb54d3d94896257d4f6879930592f4567fe5ab3deb2b77552f7da6b45f5ab5) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c151 : Stage 1783 1554453062576105 → Stage 1831 1551412787627438 := jump (decode 3100000 1785 23 0x24bd323dd04b0be478eacce2dca968852f2bd1d6dfac11e975a82566cdd45f556aa955dadc1ad6e97acaf3bc6d69aad5adcad65ab5962bdb5bc77a4a433c479558e509ac45f3b1fd0767f0c5a36ab3eb0e0e2f85f31eaacd6b11eb156ac5f5ad6996b5ae0f4b5aaccf02c5f38e95e4cfda0f7145f0831629ad7a7ed2b8aecd2c9885756404affd0f56b0475c9f5a6790f57b3356ac8afd95ab5adb411ea4cf349debd923d424e4bcc4ab04ee9c3a5a14fdad775d47d757ad3b48f584fffceeaa97ec59aac56ad6b316bb595edd2b2615ebb4afd9b1a459cda744fed65a2349f5f6345cd5b9ab8975ae2f9bbd8c686670dd6089ff95b92d7b71595a5ad66a5d688f499e90feb5bdaeb7257a971569be56a91ba2e8f35323d2bb1c49c57ac2cffeb25eeeeaf6d729daccd6ab5ad8beda6b75aad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c152 : Stage 1831 1551412787627438 → Stage 1877 1548974274385428 := jump (decode 3100000 1845 16 0x6c0e87a0cb12e827dd52c9c9a27c8c62a5bd1aa465534b556e1fc8d65c5f5a5650f056558b2aca8fd9dac8f88bfb26d59d99fd43f85637667857bb915e55a0aadb56bda4f98feb6ea5adeb72cac8f23c2ad5ac5adcac0c1ffed76b502d3ed75995e5c478cba91ee62f92bd5aad95ed5f5e17d6f60beeceb79362454cc4fad56ac99caad6b32a5e6a362fa5aad1966b27cb0b0f1ffacd668e5d0be6b356a99e478aea10b4e2061d6a457a91e4ac247f20be3aa2ccb23d4cf16ac4b117caddd65ad68be38af58d4e59f6fb7a5685d9997325333d65cbfc7aa619374e6bd9beec5f47dd68edd9656e338b96526791fd566a2d2def089ffbb5ad489b84bdd64f95a6bba9e94db91e4ef6c6f96b855e8b4448f0bea9a96533d14d6b2b4cf45f4bf5a6c962c5f7562b5ab5ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c153 : Stage 1877 1548974274385428 → Stage 1931 1545476289267132 := jump (decode 3100000 1877 27 0x277656ab49f54e3af6779b45fad6b85f71b74e5067ab39fe47eca57acd6662b0be99e33d42c62d6b4b2a33e8f127d5ab71664796b05d5aab915761ef659bba5e1df7a4517d1fcb536d682fa4cbaab43c7f2bfb5aeb592dd6a2164d333d696b56ab5ab35576892b7153dbf2296dac91a2fa5e8c74a1eb165619a3fc5ea22cb2d16ab34a77848ffc57d4b56eb5ab5d89f4c9e5fa9c091e3bd6027d763a95059570923bd62de7fa52f099e94eb2294b5bd1fc46eaeb19ee596b72d33d6ead61d3ff59de1b0664b4479aa366b2bce2c82255c865a0b71bb6360e2f1647a2f9658b2caf153ff96b5d5acb596ead6565b5089f3bc5f4a3d98be92bed493bcc6558b42af97723f624a911e1d457a47ae1657aeb25a96eb5ad0f2d2f5ad6b5a96) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c154 : Stage 1931 1545476289267132 → Stage 1987 1542937621789953 := jump (decode 3100000 1931 28 0x33d5d632c7962b5cd6b593845d565daf6f2533cdb7793caa9bd0feba55b6e5edcaf5aac77ecb56b55adad343eeac759aeb5acc3fad4d23c91e591e32cc5dcafb91e96caf07297317cec6b3717d6431adccf3b59329b566ae8b485acbd96bdab5bf6e47ac92cb5acd6b755a93c8f23147b6b2c90f7dab258beaeade704ef56a48f34ca0a32d0ee693e754d99eb356b61e9fabaeaf56acbadd2d62a2f9a65a257853258b54a3197b451d8f15e235ae8133c6565d23caf410e9ffaf6b2d2f458be1fd727a2d6b11e12f7074c577fe827705f52f2b4bc1753f671abea7a426aedb356ac25b6c56593e5afef5bb2d5a5d646a62fa476a15a100be5b914c59d55ba9b2cb3a9799a26d16846ffd18f75656daddd5943c6dad75ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c155 : Stage 1987 1542937621789953 → Stage 2017 1540625348452673 := jump (decode 3100000 1991 13 0x56b4af59ce8af5665dc143ec833ccf658f78bd3dadd6ef65713ed96a399e99b62b396a9e5ab1d6ab13eb2bd6acac588e26790faaa316bb4adbba2b17ed5aa7f65923cbf1fdc6cb2ea2eb3596917d5ac8a2ffcad6b5875ad6fb16e66b32b32bcb4319e99e105f5477ba04bffc946862a31ea2fba11ea05a968bf6b15ad367b344fab5aad6993cbad6b6c6634d4419c12bd714c9f458c15fb5af399e1bb6c47a5fb0ce7563592b0be56b4b5afb58be74992d2b758d6b1699e66a4d9f5a9ccdc8f4dae6756ae91e6e5a2eac2bd6679d326a1d8c7a62f891d663c58bd8ef477ac6ef6ac2f6ad2d56575acc207fe42578fe9a37cb95a8be10f4bd14ecaf4ef7640cb76e65647ac96f6fb5677a59de7791ee37d72b3596bad65a8ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c156 : Stage 2017 1540625348452673 → Stage 2081 1537101690395736 := jump (decode 3100000 2025 28 0x4eb582fa516bed2ec2f8c38fd51508b733d178ffdbd17f67b42f9948f4bc23d5627d6e6968fd5accef51696a57ab33d56abae5ae2c7b27cd6ecc7f89af4d6f15e92b3ba6c794ae638ef5bd556b17d6aacbdb6956b4b5f6b59af5ab5ac9ab2bd6370ee3fb83720d2db08f5768ba4715f6e57ba47ae16e87f25964facb872bdd8c9f56ecb2d5a6a93ea8a2f9dcd75385f16698d958aecf24c57b4e4cf20fdffacaf3562e67723ed65ce923c779623c5f55ab4c4e67aa4edf61822c7d8b2bcd443fbaa063bdd693699659917c3a7fe2b2caf3db8eb457958e7bb4d6b36d89582f9a02ad83bdcade565698be5033f66eab7d99e8be32d5bac5a1fdcd756596962b5ac313e44b3923d7267a8be2e1fcb1fe6d96a2f915e589f3bc59d6b7ac795e3e733dd58af2e6b1cc2f8b2999eb2c5cb2ab5ab565ad6b5ad0f) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c157 : Stage 2081 1537101690395736 → Stage 2113 1535171333161964 := jump (decode 3100000 2081 16 0x741efd8d568d4d08f460815ee5b49658ab0cf5ab6d6b33d4d88cb562bc10bff5a1f579c5616b595ae8f27d17ceaafaac11a595e63c67a8bea17dcaf545a5f96b1e32c5eccc57ac397fe9114af0496f2d6569796b62d6eb5ad53c019bff75db4af5a4fec3fa33ed88ce566dd2d85f763d6995ee352c114333c3add647876356accb15996aad6b5af6acd5ad6677865cb7b08b9a48fdac5d9ab89ad107f34ba2517c3feb766e0beab35602d5585a7b5696ad6e8b5675ac56b47b34e57edc6789a68be0b69ca84f61fd65918b71344792c8fda95d08f5dab595aa2f96b56b22f856b533df6ad1a6795d9a1fec796cb7a5b6c5b43cca2b51591ea3f97eeb4cf732e645f50f1ad1657b99eab3bcd9675a596b96ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c158 : Stage 2113 1535171333161964 → Stage 2153 1532530904200815 := jump (decode 3100000 2127 13 0x857b64d0f57b13e0679c5715a7fad189f2fc5f35261a9a963cb45f4b5564b524993ead65ac5f5ad3bc95ab5aa7776f664a685f49d168c2f9e79a9a4795e7518f265f82f6a45cd7d98f5689ae3add6b6d7b18acacd6acb255899ad9fe157ece7335875a275af4a684542fa37a3cc08bffaaf62fa99717ac898b2d68fe58bd6b8beeddec864f692aae5915eb558578478bfbda2c79b8cf17c66ee6bb52bccc47ac6656ad61b16b9ad562fab59ad5ad61deb277a67a2211e9c1690b085ffa5ad6d62fa94e813a5f92f595eaa2f9ca5ad2d29a5ad7b4560be5ad2f67b1b866d94e699ee78573491e8c9f71ac7a858be5ac9ad591e43cb499efb4b0d46d56ad65793e2faeac6a47ad62fa95bad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c159 : Stage 2153 1532530904200815 → Stage 2237 1530133828709194 := jump (decode 3100000 2159 39 0x19c7469a239fb41769b5a719599e6f6da2f8b68d0c2cb1ccb4b8b5a5969327d6b56acb56b74c59bec5f31985f4af12fcb24cf74d07b58a4acac4a7fe0cf4dfba77b19e8b4762fa7b585ef595e5a4bd6597b56b35af62d59ae6c602c9f1fe33bcda99c59262f9a61611ab127db5cff712cd04effd6eb23c6799899e94f75ad657b9de00d4d499eea213ff184a245fad155574e75077af63902fec562d75ab59633d36bdd9d65ad64fae117dbf5955327c4796b7ada6ab5704cf296647acb56d8e5a645aa5e4356176dcd6a4b33d657af659599646891e62fb90f5ba9845d03b6acc4fac9cb7a8beb58f0e57582e3dbc6b782fed6b1e5a4ef59bed6adcb7566b1b5a0633cc3a6b37d41abe419feadf63fd6b4db6cb5231de96992972bd6b55196b5975975ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c160 : Stage 2237 1530133828709194 → Stage 2281 1527805867171879 := jump (decode 3100000 2237 22 0x5215e9ab2be2a4ea16e8be67ab42cd40aba320f64f11eaa49c17d741927c6cc2fffe5aacb15bdeb75af627c979a5cb221b1ff9be71aac5bdc2abc27c50dd699fb2d589f25af6b54f703125ffecbd8b5ab2b56b2bd6cfd67569434fb16ec25ffeee9a155a712f5349568d9773b68af2dc22f832b2b05fab562f6ec34ffee2d2c9156bedcebaa687ba679463f657cc1ff6ab591a56ebd8ca4aac8af19e67ac41dbff596adbf5b91e35aeb56b56b5ad6951984fb30277fe36bce48f3534b76b464b13affcb447ab327c8f05f5d64b54b585f5afb595f5acb3daa27c5f5ab5ad6aad323d76c7ed1bab5a1e02bc8af053caccabea93c578023dd6ef6d9c8ad2f45f1bba50a7ffa6996b58df165fb9663fed2f5988cef3a8f865d15a55d164b4b247a641dac748f5b3ea60bee297b6ab56348f59ab27c0cdff9cd658af36b35ac) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c161 : Stage 2281 1527805867171879 → Stage 2339 1525252317780293 := jump (decode 3100000 2285 27 0x2a627bcac8f676b342bcb4a1e172e8ecb447b68fe18feb1eb3d14c5f51652b356b33168beac5f75aa9c67aca47b668a6abc766ae6b6addb00dd53d74bc8f5aaee5b8d52d66d5b89de6b5edebb22e15f05fd9677aa2652f299e2fa5e2e81988f564599eb4c897a1e6ead7169b8ad657932b2dd6b5ac2f96b17cef33d03fb17a6795196b704cffd6bc691e4e66bdb2f793e9aca2ccd10f169217cc552f7bacb4acbd97b6ccf416b5a5eca1b6535ddef355dd384af11e69be2d6a514c23c2eebd952cb4dd2d2dc0beb4b5a9fb49f11eb57bdb96a4795a4c59667b80207fed81ab37b686e9529aadd23d4cff76e2b532d6eb06b776a299e510b596fdd46b09fe92fdabed0a6515eb22fa647b9fe55965add582590fe5ab5ad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c162 : Stage 2339 1525252317780293 → Stage 2381 1523168381865831 := jump (decode 3100000 2339 21 0x6caa64f972cdb69a8be12c8958fe815eed31136b756464f5ecaf561ae77ad5045f348f5ac6b6d6477aad6d6b5321e52bb0beb4a5676a9de4563d5668ca6b5b517cc95eb3494bda42fa4d56966fad98a2f1c8f7596ac8f2bd5d61a578be2cdf35c4de56b4dd43f62b26905fd95a77ab2bd6b32ce6f5a5fb2d56e3bf68774db13e93ba4a77bb1b95e113ff2678fea257b88f3b5625bff4df123ccf395ae99ee5ae4792caf569699691eae9a528876579ba0c5522bd7b73cb4b2bdd1ad629734c4f8af5ba5bad2c169abdbb596ac47a482e84af37d5c6d807f1de4af2570d01924f58217fe5ab96b0c3ff9d5d32b45ad68a6696aef1a62b36a457a0c8f732098feae8778dda692117d55ad6a1ef7baa3d2af96ab5add596b5ad5ad6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c163 : Stage 2381 1523168381865831 → Stage 2437 1519976913371963 := jump (decode 3100000 2381 28 0xea121fd666dd68beed116bd6aa54a37309dff98f5a4b52d0be755ac287fe7b5d62b1de2fa5acb535595d2cc77ae288f07b2a95a1e2dbff5317f6355a2fa915e33d109f52d3599e5d6ac772d499edaccb5902590bea35ed5c17216647ab533fce17e8d598d9acedaf5b6eb2d4647ad56b5d2ccf5a6b59728a353de3674585f2c58dcaf0898be95e582f8163ff2cb4b82d6bdac8a7ad35c5ab5d38feba82bcb8452eb1fc92ec98ef3aac7b5ceb723c2fe9ed9acb5ad2ad75ed6b17d66e5d17c96adccf596b1c2dc56f0e9ff91ea4247b57acdaf4adb54bda3ad4479cf7191e9917ddac66b32b33ee97ac55ac7f74a21e3bad8cef53bad623cd17d691e17cc3b2c8b2dddbb6c58b26ead4b596a5ead75acb56b58416dab495723d7332bc1a77b33f6b0a45a6988eab4c9fd9847a9ac5afffbdabad647ad5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c164 : Stage 2437 1519976913371963 → Stage 2521 1517792142647957 := jump (decode 3100000 2439 41 0x2fb17c59550bec3cb286652d90be5db1e559acc56b70b92bc3fa143ff185a6b3bf66ddd657bb5b62d22ac36cac2bde10df533ab4744ec1accb559ad43d75ad52dd667acab5aceb5a598e55ac35b696e2f93e88cf4a60478a1d169aea452ee7b6b2ab56b5aab199eb5dc958af46633f6d938a6b2bcc0d6696b98f4ee2cead6b723d6b56b4b296da59bad6b5aeadf8bfb1b733ca6123f699044a28d4a579c5968d36eead258f68be7556b599eb343cfffb27f6aecf61697a22bff52579b9e88f4af71deaeacc62b127cef13e6add8358be37cbad158ef59d68beb2b5ab1de2d6b451f06e8be5792ce2fd16578d4aa8af56e922f9322fab2bcd3ed69276cb5a6b56d1a47a5acacd24fb930af5da3fa656369db88f4d467a554d2e5c57ace56ac9fda56359fe854ffc591eb5ad6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c165 : Stage 2521 1517792142647957 → Stage 2591 1515080189412740 := jump (decode 3100000 2529 31 0x123c21aa4fa6799e457959cd68d048ffc33c9bb53285caf4b4b0dd416b6923cb582c9f2bd5ecaf1cd7a33d4ebd999eaf66ed899ea62db498598fd966b4e5d27c5a4a2b756a33bd5ed6b1d756b4077631b89a52b58a156f58be27cd5a8285ecad6b3b56b59bad0b15887aa76ee51b94dddd1e3a6467fa99e323ff2d23cb75547f35591a877ab2d6b7376b58c5795ed5bceb3a2d284f6ab2bad31ef4cf4a623d315e3a3fa456593da5ebb6eb592bcd656ad565565ed696f5cb05b09bffab5c33a4ac5693c316c823ffe2fbb2fc9ae2e596756b0b55d58ee57acab5658ef257ada6694b45f11fb4c6da97ae1fd64f9a61b533d3866d6af61b5accad6ab56bd819b9dbab199e2533cc495e6b44d6aa33d12b2cb442c6442d7fe7584fa8beb5ba96bacb2deb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c166 : Stage 2591 1515080189412740 → Stage 2659 1513109495652646 := jump (decode 3100000 2591 34 0x1b17c6a68be0d2d8f15173db901c43f95e62f8b5909f4e2b5554e9d52f6b25807f5623cb95d906815e463ffe3bb5263fa59a85ad4547fe5acfb2b5a1e5cfeb33d5ad6ad6b5ce91e6d40b26aba02bd5ccb33dcb8b3965cd4d7156d8cf2b5ab56a792c5f2d95902a3ff2fdb3732b33cd276edf6a78d559128ac68a27dd68b5b86b58d7765a4fae6e6ed4f462ee8fedaca58596dd52e1cd54a92c4b17ccd9d3f5adcf79589623f8aab3bd694b43cc54a0b5923f6574e586e96e966b2fc2d57c73bcad68577bc827d27ca678ca9e5ae6bbaed6f78b68536f62f906ffd24795bd2af6467a2f8af51f3594bd0f52cf6744af031e834af257aca753c9f23d6dd1f5a642579ad6b3516acb0f1ff85f5accf) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c167 : Stage 2659 1513109495652646 → Stage 2699 1510482098379695 := jump (decode 3100000 2661 19 0x4d2bfb2fb16988f48d3908ce88f044a1e85f584f9ab76969696ecad6b33d6b73fd657956b964b586e4369343c778da6d35ab56eb5a95ad0aeac57445968d2c5f428ef7ad0df4c7ac9a68b28be0b4b9caf56ad5adb7537d0cf2b75adf6b5acb56aacb257bacb5dc1616a3c5788a85f8b566dc4fb8fe92eecf5cbda5b629145b9695a0fea8b41e56b390be957a5d73bd776578acc8f56a0b1ffa99eb824fa85d915e656966dad691e6b19e12bc61975bc42f85f5013bff2ea87992209f0766959cd6ab4cf59deb33fd55ad17cc84c3fec95ea32cb713eaaebb75ae578b58149fdb6b2cc04c8f5ad78ef534ed58d63576ad295e0c253bc427d5a7b4af027ee392b41ad5af65796b33ba56b48f33cb569baf6879d66b567) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c168 : Stage 2699 1510482098379695 → Stage 2749 1508303762719534 := jump (decode 3100000 2705 22 0xdba22bc92fe98e9b1f5ff96b715e7314accea498ad5a15ab31fd1fd65ad5697b5bad5a3127f7f40af4ce62f96349d706356af467358c35dad07a8ad6b4ef74d6556b7565dab3634b8c47acb3a318eb17588f05f56a2d145f7745e11235b737ea678accca4795e3fa6a1b545b9b2cdf745358ba27d617c5f5ed0745f0a5a5a6db8fd56b75aad25ad6469fab5dad6f1a2bd3744925b5adac2c167697ac5aeb2b0d23d46b5dadd6b79fe67a1168a3b296e17e979fea62d2e596c87f55cbbe62bc72ad2eb35ac103ff4adc5f291ea75ed65aa6eeab52fd91e2f8e9195ee94da6e69256ac3baecd35692dcb5a92f5ab765785b53bc47b8beacc7626b17ce748f227d56596a87bbab2eb33bc67ad5acaf5aab7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c169 : Stage 2749 1508303762719534 → Stage 2819 1505397815626891 := jump (decode 3100000 2751 34 0x56b0be864f99e99e3036e39a2b2d8b2ea08f28799ea8d14ef4b69b758beb57627fad6a779a4523d6b3574cd89f2539948f4cccb5649b9b5a49f443caf39de6f7acad595aaadd6ab73de4d682f83b888bd330ef23d413bff34bb65aa5a64799eb646ea1ad6165bad65595ab30c2fb925d5a2fecebb153397affdc6e77bb6ac8f3a4f791f237ca9596291e8cb5ac57ad2bda94ae8a9ddbaddae93e4eaadbb6882ffd0f5923caf25ac46ed61aadb4d6b5ae55c5264ab559419eb11ccb223d7b4d257ad682d5a9d6ad59bb5ad6ac367fe5cb2d657b80d2b5b19dac7f86fddab11e350a870facacef23dceb39bb0287fe5d6e933962dc91e3f9ded75d352b25b262f8416dda17c6bdb895593e596b4ae19527cfb71616ec45fc3c47b9ad0fa21e67aaa99eac467817cdad6aad6b3) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c170 : Stage 2819 1505397815626891 → Stage 2897 1503284541443581 := jump (decode 3100000 2831 33 0x17145cf333cbaaa65f85acef5984794b8be8be98bb5d5ed6ad35ac0f1ff92d411bff2cad6ad6b70ef32323d4fc5f529ead6cb6fb56d193acc4f8fea9b72caccf59635565acb4abaa1fce9da57927405f76ac1caf77163d968376b37dd19eb2b19eeb0d2b4aca8d6679acc8fe529757133d67a74bd72b6b99565499e0be295accfd95ee47ad6b23f6b25ea47ed4bbb15eeb9d6a47983f9c63f931deecedd697873c85ed6eb562fab2ab2d5963b111e9562c3a5e69be2479b2ab52c86555608f158ab56ab2caf585f4d7802aa2bed06ab4b5696678534845f317f7b59da95aad620b24a62ed332591e96e2fd2a47087f7bccf5acc447eddcc584d877a956e317c5db63d49ed465592b2b916a62f9ab7956a57b56b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c171 : Stage 2897 1503284541443581 → Stage 2969 1500362624248593 := jump (decode 3100000 2901 34 0x2dd92f41fd0f66671319bbd87f2ce656953bc128b2adf656b4b089ffaaf9f5ac1fd6b5bb559e739edb95e1762b282ce92cea74033dc3c1b9bd9c7fab597d6b2b595ebaae57b1cd23cc8a17c479da16c548fd95e18cd356adeb16b5adb0cf5654397fe978beb45617d2c9055a68b559c6b296e31e295854ffc72c9f5ab2d6e857ad33538fe6a955b47f1a347f312596fb45a91e305cffd11eab5ec7f31695a33d5cc5db9d6b822f924ef2ec61fd29952ab37cb86b6568af5ba585affd5a2f91ec9e231fcd6e57ada16b562b2bceb5bd688f2a9cf0cb65b8d466fbac96dad5bad6decb18af4b2bf62ccf2b99e58a94496921e5d4bc8e3f9d5af6335629c207feb18f5ac6d1d3bcec7f35a2b25e6e4b5b959175b84bf12ca11e5ad3) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c172 : Stage 2969 1500362624248593 → Stage 3049 1498046449598468 := jump (decode 3100000 2969 40 0x15b96984bca11ee2fb92ad54c7ba6e8cbd9384599e95a5c277fead6ff65ac53b44b3571d6ab7bc0baeb23755624fabb68b37565c359695eb29707a3f9db75519d89e9e4faceeaa8a15ef57a894b5ab6d2d23d6b2d7296f23d5ac4529e77964cb632e54b5a5f6e2ab8fe966e9d4d6b13ea6e2d5bb1a723fd42830af4cf4dd5ed697aa8ab2916c8f2d6b157b211ffed5921e72d6b28eec99a64517f64791fe3faaea34cd5bb812b495bb5aab3bd675a36d6880693eb121ed8d543be6f5a4b65a93f22568891e8ac9658bdaebd995ee57af791e0bd9d4abb694d57edc59a67a42c85f2caf1759ad33d6b3911eecfba42ad8ff47ed3417dda3aba11e20a6d6b1fccbb88ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c173 : Stage 3049 1498046449598468 → Stage 3163 1495910289686909 := jump (decode 3100000 3059 52 0x18ef1463db723f6a059b1a5bb56b4c2479182c7f734c3fbeddb6d8f517d6adb26811aa59b538b27aceccf5acd6ca5fb8b12aaddc8f5aad33dd4cc5f73c625509b6c1e187ff945f4317fe519eb24796b4fe96ea6b2d65bb8f5d95e07fff8ddb66fd4a773b14c91eb2f6b96533d495816e7ad6b3b17f6e5d223c75a8ff5cae7fe2bc5f591e8df56ae432b3b1c879569add5ad16f1fccb3a9dfb7159ed6e890622a08f54ccf2c556b33d65edd68b0be797d46a574c5f5c9350e9bcef4165358bf2d6ba8b22fed156369e42f88dbecc51a46cac8b69b9fe46a5cadd6693fb2d6913eb5b648f568312bc3744e17c9a7fe878ed2c35bad0be27caf596e4f88b591eb96a72d1fd647f47f5a9ba04af73c257feb29cb23caaf85f32ddb956eb356b75ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c174 : Stage 3163 1495910289686909 → Stage 3229 1494121774584333 := jump (decode 3100000 3165 32 0x4a467ed17c487cde989dedd636d1548f2dd6f2ca4b4b555b9ad6b57d65711d65a3ada8eed3c5f3349e9579d358a11bff04d355ad62bc5f13e4f96611e9d9bb73530a5ea1b99e461b2c8a5ad7daa5a62bd3fad35aead66b563aab4af0afdae8be56a5a85d25e47847b9b936d04e7fe5a247ae164e97f7ac4af064fa07f9de576c26374e16bff4b255353d2fd4a5c5af2bdb8675ad65ad6b310b6efb81c17c57edca5e46aeb17c47ab4b219ea4cb75a165ab58b16bab495e47f252b67416b9d9cc16acd517acb75aadeb56e0b9972765bacbaa7fb9ad05affdb2214dffacef70555ad5ab533cb44fad6ad6bb3fd16a91e8617d7492c8af75b9ad55b98fe9d827caac5f2d6568beb59748c14228f325d45f0ee5956e56b565a99ad605d6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c175 : Stage 3229 1494121774584333 → Stage 3319 1491916708672443 := jump (decode 3100000 3249 35 0x271fca5f862670bfb3ac593ac4795e4b7162dcc7a6b4af45f59696b246ceb0efd84bd6887f34bf0b67fe2fa33508f06dc657aaeb5a30bed91eb15e65ac94197573aeadd29e15eb2c2f8e4f4c89f5b5db5fb052ffe47ad6eb6d5ab57b55ad5ad22145f245933dc932b6ceea7a467b94595ad696d5ad656ae2b554a23cd59b12cb5700cf1ad099ff9c5b58b332d658be3f95ad2d2ca329b0aeed2f4675d28b5db7162fa756ec237feab0eb70c508f2dfaf7a442caf457a4794bdc9356ab133bd45f584cf56962db23dd9b6b763fb5e17d437d97561b8ecaf2c7fb8be3f8ad11eab557564b4d7a6155ad43010667a57a85d4cdf87773ec207fe3b2d2d75647ab4b596289f18beb273ded577ad2d998bc5f91937b55b9a6531cd6b4af5d68b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c176 : Stage 3319 1491916708672443 → Stage 3391 1489514043344598 := jump (decode 3100000 3321 35 0x1575517c1fd69b49f5ae3f994bdcda1ba02565aad6dacad56a5eb2b5af62e26799e585ad5a9e908be554bc6aae43c6e5ad27d68ee6d23d6b55917d691e2fae742d456e23d0be6c96e743f60ae6a25ab73cccb6ccf1ab34cff33253fca1d622fb61cb2d1ec9f17df625b77a57a65af6b75ac434cb5cc5a482f99e9b65b0d2a1f3ff923d6756b1325666eb5294cf37c0dccaf0216cecfa6bb4cb195a9d60b5a2fad5a2cd6eb053d9ac4e535b4bef95ecbf3522ed7696556b02a99eea88d0552d2d1ab748fd9a576199eb2417c67ad66dee2c336bdcaf4cf2ced669081987b9de97a888f36ad317ca643ab5685a8af7776b585f763d267896b093e33ca5e4bdba896a2599e50b2b3bdb96aa6bc5f48af5ed54c5594c599ab5edb487ab5a19eab4d62aad6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c177 : Stage 3391 1489514043344598 → Stage 3499 1486616212491926 := jump (decode 3100000 3405 47 0x1b1fcee45bed588f585858b4cfdad2cdf29f64c91e08f5ab5a33b56b545f169235cab1d8b2b35121eac9dfb5917c6b2fd0f15e968bf595f17ad195e2f933cd3190cd324aeae9326ccb16b49f2d4b3631ae509908f1adead0e5ab96c8df0ae55a723d33d6b17d07156d8cdf115b554b491e3b125634598af72f6ad72b5cb75ad6845f4a3ded81a4f2398f3b6c8f7591e5b6d71c6791e568af4b2b2d25d9503f85f42f57a991fa7bd43ad15e591eecc911e67dade27d6ac09f423f8bac9f2d0bea297a57f746b71ccb5525ab5ab5511e85f5cd18ab41e0eaae929c8f36ad6b2fcd915eb1392f35a163ff2dd69de93e56095877ed6fb49791f706405f282f6ef8d6816a9c39cd6a79b6b673817c8f54387f753b4b11ea9d5ad6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c178 : Stage 3499 1486616212491926 → Stage 3571 1484499514993219 := jump (decode 3100000 3509 31 0x1b54d56e226848876f5647990f52856a2f98cadd5acaf2adb23ce62e47a97aa0a7a17cce8b37b76b794aeb574784790f5ad6b5f623cdf4a3fa4ccf2bcd66a772151a8f9a6796eae88f3bf65ec1aad6eb586a27b2b1d962d4b5b666e6dbb5cd56b10f39559acb5ab35acb6c5fd85c5f169ab89bb58be2bec5ad62fa0a123ff1667a2fa96acb52d6ab2e943c8be52313843515ea9591e8f8335cc58b569feed62b5ac3faeb772cd2b08152c362bdbaae33dc2ab47f2cd657bad6ad6bdb996e0cf58a677aed6857925854cf45ab2d69d6cef5b619e67923d4d76168bf4a897a3586bd32c55c77ad6af6b35bd6b6d8f16532d1897b688f23cdc2578ea362fb69598c5f51fd35b847b9d63c955a1d65b93aca8be2357566ab025a2fadfb388f323d4afbab3dad56e4b5bd) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c179 : Stage 3571 1484499514993219 → Stage 3659 1482164965565197 := jump (decode 3100000 3579 40 0xe40feec8dd2bdb43067b6e743c6796fd96b2ca2facb523d6b25966afb7517bbacf7a557f23cdd17b8a02cc8f5823d6917ce33c5accf5599eb5aa2f94479da745ad664edd27caa76795ad55a5e1cc8f7564a6b596ba1ead584f9c23cb7459c565495e67925511e16bda59e796b197d58be919de6eb2d152ce2d2411e93e1657995a997b56b5969b1e478be3da587bc21ea3673ddbded8a6759a17542fb950feaeb2d2d3458da4b3ea75a08cf5962a47a3420bff57d75ad4f6b95ad6edda58fe978e2e5b86c4dd523d252fd45f1acaad5accf150a1ec1e9699e8a64c4e478feb4b2c1ffb43a66b23cff565968a3d2b523cfb3b76ca928d5456a998ace04cffd591eb767f245f5bcee5a1ae103ff1817c9c4e33435ab11e6fd5edd64faab7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c180 : Stage 3659 1482164965565197 → Stage 3761 1480043828254006 := jump (decode 3100000 3669 46 0xece4afda97a6cec65b1e5c7f32bc3f811ad8fd8fb22f99e6b3bcadf623d5988f6ce82aa6b3b11eb4af47f0596f52cab565951193f64fbac672b42cafed617cd3bb1cb70be87ab2d2f2ab5bc1d6477baab13669649ea98459554c6d6b3ac4fb6afeeae67529ed26a86cff56b1fe1c97ad6543fec63d54b78a76b42e44782eacb2d612d5bac57ad17ebdad6e5a9ef54af4bf6b76ecc5ad693e94a678be99a536e8ccaf0b9ffecbd93e95e93b5ab598b1de25adbd954a26ad68b52b74b22d5c9eeb26a39a75ff38be31de26a28fb842ffc309ffaafd0fe25752bd647959599eb5ad7b5453bdc8a93ab57b505d6e562f57f0a5935b9596ab595cf23d399e57a45f0fb5d4f4bcd232ad6dddcd5b6b4b3fcad56e96b4af389d23a71dfb440c7faba77eceb5167b743c5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c181 : Stage 3761 1480043828254006 → Stage 3853 1477424136655057 := jump (decode 3100000 3765 44 0x7251fd6e8be5a9d5505f5905f4b72dd639627d164fa57a66b5ada8268595edcc517c33c5f584dbcdf56e9df0796eaebdad4c56f606266794d23c47b695ee64deb77b158beb5a516b5ad558ab0fee8c446bc0bf5cb4c5b96fb2c5d4adcdbda16678be3fa15404799ccf2c5ae0dd63f6ade256b4b1de2fa2c966b5c12d9cdf2fd4aaea2f8d5057a35bb62faab76b44c1eb52d81c5caef5ad87b3556f46591e27ddec323cd562d644af47f96d0643bd52f720e37b42bd6dac2b56eb312f17dcd596b17eb9da458f547d1457ec5f1ed0f47f2455ffac2bd6869ab711e3ad0a4789a099ff9de72bd30be35923caf751d6b561fd4dd656375bae2fac47acc9f558533523c937d37d98f551657aacb056ecc5f72d5ab5c23f62f94564d91e8d6a2eb33447955700be5a5d68cf) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c182 : Stage 3853 1477424136655057 → Stage 3947 1475170819031216 := jump (decode 3100000 3861 43 0x4515e64cb2c579758d3b19eaaadf6b273d6fb592acd1e68628e78dc3cacbf731325e5173fcec5a5ac113ff5edc496085ff88f2c5f5ca17d7565927dd6ec634ca1ea2b35ab565bb12f34d42ea7560a85f53923cd74af0978f6ad655e2b1a9ac87fa3f9cccf569c8a7fe62ad434860ffcbd855964b569672457b8cf2382ec2d24a6e879af2eb23d1688cf2bc08f75619395a5e59565f58a8af0dbbb5911264578b52fd11e4af07982938b585bacce4d6e591a755b86e97698e1fc635a15b6595ad4bc8f5a725e4ced658b99e099ff8df0b734ef2b24bd45a44d6b5ac2c1fdd88f5247a1911e52f4948b599d3b54d656b55ba5edaa08b17b2cde56b10fd9aad6594ab0ad83d2d685f311fddac2bcdd2bd72a8fee1e3ff2cc965415accf42f65abdebdaccb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c183 : Stage 3947 1475170819031216 → Stage 4073 1472814978266616 := jump (decode 3100000 3965 54 0x82948f74156dd0b269b6a3596395ee2ceeb58a8bdd8569733b9ea9b23cd3bc8f0df3a2f298cb51e669aca778b27c91457860b27d245aaae47add5ab266eb507b499c867ae5cc9593baea1e16ad6ad0750a9d2d0bea665ab0b145a12f35d08958bdee5d211ada67863b79e923d66a28f35ad6ad4a4c795b2c8d5cafd8cff5cd81fffeb5697b46b79634d62fc6791eb4ea2731c42c783b5ac2d2bd1582d7feeeb525face77622ba6d2ad63fb1bad6ccb34cb19e958e2359c4e4799e8207fed91f56af7d92b56a2f9ab565ac9fe811de92eae617d31617cd33d13e9d69bcb346a3eb2d56b85f30b45cb397e7b5ad6e622bd6b7ad43d2d54cb5442fac9f56698fcc3990f76f26c78be8ad354b32cef4335657ad6b4b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c184 : Stage 4073 1472814978266616 → Stage 4177 1470973245219806 := jump (decode 3100000 4077 50 0x28227fe9f952e91cd15a42eaca5935469a395e0dbe42372b427d2cbdab0b25a639eeefb2b7d318f46a5c6b1e2fad87f25ab70b5bac707f9447b9baf2d1c9ca3155565ac57954fe5ab59af653467656cd772d7143993196e42d64ad37266b025e406ec8f33c9ab5d25e42d69d6ab173c8f1accf1743e910c5a8cf42bd48f291e72bcb6b8997b5b17a887a2f91c8fe6515e04fa0b5a3e1959f623d2d2f5af6ac6894bd17cb2c5e85ab9687f1a681ab0d65ad52b54bf45f4b1eacdd63934c3e2f91ea02df6b3ac8be163ff48cf33bf62fab271fd247a4bccb0afd912db21e99e5532d657ae1f08a743c7f85bd2d5886ffc8f3b5d2f2dd2cb76ad6d96b5cc5f7bcae62da573699eb4af3decaf592f3bab2b5ac5f6af4c6b56b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c185 : Stage 4177 1470973245219806 → Stage 4273 1469081842946481 := jump (decode 3100000 4199 37 0x9f2bdd6e9158af763d56ecaf5d55d6a970cf4af5c5f5998cf17f647ba5e6b5819e5533d0d5155a760517dd45acef76bcb2e95a47adb708ef5ad760b356a24b61ae57933cb566e5b217d14af33aa5a7458fe8feb9656b52ab36d6a6b4a6e53f6323c17d32583376ed45593e8a33d5a596a33d48f56311d43fabecaf7fa6fa5a4e28b2d376cb504b48f2c23c4e13165a0d3985ab358c88d095ff9068cf23ab5973115d62f964798bfb5c5f3355ab04578eb45f57d8b5a6ce7f99e258e4d6ac882f93eb91e57b66f97384a2cbae8f96355ad667ac5f723d750acd30d2d55a3acb745f0afdadd5acb596eb559cc2a391e4bf6da67351fd620f48f44fb58a5ab23f656b76eeb257b82cef17732bc920af17db496b059cb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c186 : Stage 4273 1469081842946481 → Stage 4409 1466770738275687 := jump (decode 3100000 4281 64 0x1b976275af56e4a858a3257ae93d053ad063eaf56b7edcc59d2a1ea2fa915fd52d0f593b79591eeb2d6bab367305eddd4c8a1e4ba158fe6ecb3a2d6c96b4b95e3081ffac2b4bc162acdb6434acbf17def4fd495b8d4fd7611bead85fda758f277b8471a97b71e9eb56b4adb2d6579b9a82fa4015d1d59453455cd6b74aad68feb24fb8cad61ec2b33c8472d677b08f58ef4af5b94bba56b74bdd1f5cbf27cd17587f19edbbc797e98cab52b2bd6b12615d6a8fe17c262646789519de85f2c45793e75af65ab188111e7b1ab90be6ad56a17cc9f119e1ab75ad59d5b5a2c35760479054b29bd8b5a72b1d65aac7ec18d691499eb223dcaf4af43375b2d691e82fa32017d2811eece7960b1ff95acaccf5939) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c187 : Stage 4409 1466770738275687 → Stage 4519 1464644104381628 := jump (decode 3100000 4419 50 0x2bdec20103ff253dc1709f17c5a225eb19ad169dca798c704e99b166b455acda4ef5ac2dcc5eddbac17d11e211500277fe59619e2d596b556d942f943b4d3856b354d6ad258d645fb1eeb56436b4bb4b4b96919d64a1097fe6eb56a2aa679cc57a77b0d07792ac8d8dd8f6eb56ad6963bc4aa27c5f55a7b2bc8f5ad3deeb5a51322c8fb0ad6aaaac6baa6ecbd8ad5f775dd7b492bd6dac78b566ed609dff96b533b5a75467a85fdad74b4ff212cbdace45655b6da89de143ffd9628fe132769f95e205bacb25a68e9425ffe942fb6d7acaf2b793e5f5e25fbdab56598aab562fbdeecc45adc8d7098c3ee2dcaf4b7dbad996343d0da9966eb7ac478d5284bdaa3cb35ad5696b5ba136b14f5936da227bcce1545f6caddabd9) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c188 : Stage 4519 1464644104381628 → Stage 4649 1462794317822110 := jump (decode 3100000 4521 64 0x986a33d17c48e2d23f6296ba154fb516693d109dff91e723c857ab5a5fb185ad7f598fee9795a1de66b5694aad23c979dfb4a679cf205f056eb7571658fb79f6b95e479817dad7637d63a99a5baca5f9b08f4af5312bcaeb0b2d6e89f56eb1b423ccd102fa8e87f0b4a050f5585fda7333f6d8e2abff52bd2f0a71fe8d596ad5a4bacc5f9bcb55eab4215aa9b15b147d677adc550f074af4b9b26b5189f4d2f2bdcb5b702bd76b0b4bd746e0be69a163d0c4acead5723d6c247fe259d046fff68bf9f617c5fa3bc54d6685f53299e23d6e2fed6b596284fba9316aabd90a47ad5721fd5b1eb5ad68d4572fddb04366d0d9ff9666cc5ab97192d6b5ad47f9c8114ef24d64c7fbacd8be6d6eadd6234a95e820b417cc5f63cd42d82f89f43cd77) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c189 : Stage 4649 1462794317822110 → Stage 4787 1460818949217176 := jump (decode 3100000 4649 69 0x77b53bbc457ad10aeb350a0917d6b36caf58d1a272bac68af1617c6615b7758ff5758cb55a85bd53ba5656eab4bf311e26bb522aaace249942dec5d04b5acb0ac57aad606ef6e8508bffabba585f27c6523ca07fe8e655c8f16ac9bcb59447814db763fad1ad5e563fa72add17d36ad62ce77a4ef709f54558898d4cf2a9e62fae8f1698be67a43c3a44791a9c2b5b52b4678a67ad66c3ec5f399e76b45f96dd692ab766c7ab7ad72499e2a76a6c63d49d3e8ab759de5d1ad249c57ba37cad727bd76de717c4da59658bf77863d32b7e8092b48e595ad4ac5f7feeb2d2bceb1299a96d6a0b730ec7f25ad23e9deefad69667a6c5fda9c4fa5a93945d6d969961ed66750beb06ea0cf432c7d81fffe59acbdad1deb2bce6d8b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c190 : Stage 4787 1460818949217176 → Stage 4931 1458580749470352 := jump (decode 3100000 4787 72 0xea8d658959976dd56a3daa6b2bdf6e17d59adcb5ba9467ad6daac02e93d752ddab5fcb5b59c7782bc64b2c5e367fa72bc36b4bcb5ed6e969ec8f08c6a569783fc9558fead756d585ac8d52cb6da444b372d71d21e91ee8be54fc6b9de1bbff31ed8ee2a6677658477ae85ad6b595eeca2f9a692b897b373715666b3ad04b7fe2e17ceedb4592f537cd4cadb149636cac4b16978c7f4d0efd9046ffc0be4f8feb15ef6ace2f9ed3efced6a0be72e6e9ea3f2a033caf533d34b5af66c627d4ed6da5caad60af659687a5ade3fad42594af191ea2a654d517c5aae97351fe89055345f436b5559d3576aad319c8fdadc81a0c953ece7156b0b5ad60ad00a45f19e5a4941d6764c6a6b58b5a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c191 : Stage 4931 1458580749470352 → Stage 5023 1456257258798731 := jump (decode 3100000 4931 46 0x972e92a33ac8e1657a4fa0c8f506f9de967f8c96b3699e93e346b46a7681cf5a48d4c65646acccf2e2b4687adba2d42fa7f9968f68d4acaad62ab23d323d66c7aaa5af6333e2fab45aa5d9914b36d91e17d5b6226695e2c9d6ba117599e659675becb35ab5974ebc7f92535756acb05b7b2d27d26b5ab588ef17dccf72f3900cc50f5add5a1563d12d6a4cb5117d310bea08b56a5936b5aadb2985a8d52f2aab93652dceeb5ab2bd6b4af0befb20beab2e47657b958c4796ad5713fdb889f2d133d565a2d6ec23c637b43ad755ad599e1656ad619e8a647a6cf7a678c8ffd6518ceb1169095aa679517ce54b99e09d66997b3094bd6acb2dc8be49a8f27f68be3fdd345f8a70b5966b5545f21e9a8922bd74eb46e655025bff55ad6ad6b4) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c192 : Stage 5023 1456257258798731 → Stage 5179 1454034929291893 := jump (decode 3100000 5037 71 0x46da75917d10fe56a40946785967b5ad6b5ad23b4b523c6782dc6b0be46fb40a5ff85f5933cb76ea5aacac5ed14cf1aca57aac57adac97ba33d57d315e3fec974e58c13bffd8d55a56ad3691e2c9d17c23909964795ae3bd5b1e8032d867512d625c2f8d56acb55aa102b2bd21eaced24b2d69675ecf57a45f1aa7ae8bc95e17bff51a15aad665bad2f4bda762bcbbd98ed8a54c93a31fcaf593a6d685f51f28be47810917c58d64cf76b573333d66dc87fd95bb65b697e9062fa5bac4fbaaac515e8746dd8614affc9a1af67d891e679573dedb792d641b933cc7d4b5ecae534abd4c5f52eadd937cb3bcb4bdbb5dd6e676b56592057acec5296a4cfdac23c9bb7b565708ac7405a5736b76edb533fd2cc5aad6eb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c193 : Stage 5179 1454034929291893 → Stage 5347 1451846985158349 := jump (decode 3100000 5187 80 0x8742b56aa6ae2a7162f9667a324cb2cb11fd1edb273b5aa5ab5ad62faa56a4fab12bcc7d09de47faad6296d25ea67a6156b17cb7b7a1ad5b9615ac93e4af7d8579b6b70fe125e34ab11fbd835aac6a2fd3841ffdcaf06c99b9652cb3356267842ffdca2c7f92ab5aeb591eb83bd62fa6d6aca48d50cd6968c5553d695634b3c67e42e98a37f6b4d2017d76ceb594d2bd2b0c17f695c33a73c5ab5b7379712ddac889799a4aacdb75bb23d435bd322ae02ea67ba8f8bead5ac5d9ad6b1717d32d355a779619de4ed745f76b058ffd1d9ac35a073227d69a965c923d72a1fd6b4754af3a172403ff4ba4bd59aac47965ac59d717d66a857325a05aa5ace529797e11e5ad5a77ba3115e54f1d08f568f478393a87a5ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c194 : Stage 5347 1451846985158349 → Stage 5479 1449820155762776 := jump (decode 3100000 5349 65 0x4bc4eb257a5e05958bee4cb1e156b0595e95e919d992bceb0297bf8d4ab3597b494aa591e563a5f560e5a85f0d7b58c778dc87911eae28fe8fe57a02fad6ed5ae47a8af165ad123f917c8f5a05f50f93eea2d4579568d564eee82ceb502c727fe578d74c7a8cd16e2f332b1cd2bc8add9355eebbb898b5ad6f433fcaedd028d9e65d8be2d65195637559878ffc8db6323cc2d1a9781fd6a67acd7123f958f2b0ca444ba5a47b562fb654af071fd595126fad2ad433d6b5a72e0c3fab742bc312b5add52d43147f2354468ef0da2447ad6d669b7e61d692afa5e4dafb458b7b5ed8fe5a3ea39f663d3af7b2617d5a91ee8ab117ccf4acb73766e599e31e13ea2ead2599e566051a9abd9d7a91756e7a7f2b4dd2d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c195 : Stage 5479 1449820155762776 → Stage 5647 1447800140019704 := jump (decode 3100000 5481 83 0x24fbab0497bd6585ac57a1e0a6cab590f5443747f2ce69d3166ef788f117cd65a9deb0ea64ea815eb43dd6a308f27595e6796479f67fa21617db0be925633ed40ea32dcef532394f314b32db7238456b597b58b5e51923cd4d14d5209adcb5adc8c10af657ab1ba34b5ad5bb5d66b125ff9695e6b35ba67a587b317d595d4b716698ad61611728133ccf38ad6c1e5ad6aea9fdae5862bd37fad5a9ac62feca499ee5b8d48998fe26dd6ab2f6b3748f12dd667ada56b76af646b5b97a62d2cacff74b5acef756656b6c71559acd5c978992b5d64f9ac56b9109f575c8db5ad42d7fe4ba3959691e6ceb2fb17cb99ba6f964d422bd24fad7b4b70a9d45da37d71f8ab2514609a4fce2f2bd19cffc99d9af2e5964d3f5b8bdd933d13e24bb2d6b7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c196 : Stage 5647 1447800140019704 → Stage 5791 1445826568433204 := jump (decode 3100000 5649 71 0xd8af8758ec5fa5a34cf63eab42d7feb373d61c50ed13bdbad49b5ab75999edbd4a5e16c5b697959acb0a62c5f2cddbf2d4b119b95b97589f26ed228b235add757bcbce2fae47ac8edd33c5459d8ab7ac7f29e764fb8f5ad52f11e96562fa5b8dc54f191e6e74c5f296ac8738578b4ddacd4cf92c58cf6dc2d47bce4343927c8f0945f30eaea523d72d565ace591654e2b5a2d92a4abbad667a6539fe5d7612d42c70db1fcb56695b8be8ac4cf2a533c95e95e1a195aafed5adc5047f45f5d317ddad1a5a62f85f13f2d972c9f6a4e04cdd7bd56556b3a5e57993fd44679a4347dc96d35ad95eb59ba267ad19e5b92ed02f88a15607fffbad40a8788f599eb93eb758356ba7919e57b59529665298af4bcdda5ab66f) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c197 : Stage 5791 1445826568433204 → Stage 5927 1443970929179996 := jump (decode 3100000 5799 64 0x354baaf630d2f1ad4e74d1ff65ad717a619bff57b09f2a55a9de15e2d717d6b56ed68ab75ad65acb6c53d70eb5cc82bcab59636d5d548fd897a29ccf16678e9693e3deb2abece986a2fba5965ecaf5aa7501dfb732a99969a8bc8f32cc67acbecec8beaba41d6ab92f0ff586c67b66e6a7f92d39329e135ba769eed5aa8be4b7a33c717dd225d617d6a567b595ab5ba47ae4dae5a27cb71daca0f1ffb6b52d60a3859acd17d32595acdc335d51a684bd56423fa395cb9eacd25ad6b2de594b6e97ad209dff865d1ad2c5f758ef5423cb27d559467a56af66ecac257fea57b9518a45aeac928af7daec97672aa091e38687c9ad1658d23c593667aaaf61f3ff32bb17cb517c24798d95ac949e596e96eb152e034a7e8b33d618cb59) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c198 : Stage 5927 1443970929179996 → Stage 6121 1442035750563603 := jump (decode 3100000 5937 92 0x3bd8ec7abf9d94c692c5a97ad6b2add2d83fadf647ab5db5d2e6b3ad65ec5f5adfb5a76945362bc4cba2c55ad26b42ec6795ad2b7a17d766ad7768e3b909abb5ad0f31caf9f6b4ea69b335aefb7469deabdba4783f955ac57a15b1fcc4f8be2fa22a9477a456b5d25e2fa66fb257c52e5b7ae3f9a56c523d322e12bff491e7db96e559696e856baf065da8d673d723d345691ea2b59b1667a95847ba6b9da356b1da17dda3f847ac13bff321efb59acd6966d0f9ffdc98498af5d954bf0d7ec976b568562ab76d33d7413b3ad6b5965acacab8af308ea8798f26fd8bbffc8f412fff2b5adde09de99dd90dcf532d4eb1e21ea68a473717d1ac7256059a962d83d6b7a8ac7aa447b9acb5956db708bff9accf35a7756ab79c5abad17c4a6fb856ab75b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c199 : Stage 6121 1442035750563603 → Stage 6277 1439883994774205 := jump (decode 3100000 6129 74 0x5612c127daf2c9f5bec26c5f19e35bad4e991e9b615e64ce4b0b55acb6b5c2f9a869af563c80968b1fcb5a5b95e2faea82eacb0beeece6915ee46ec5888ffd3b7635d2db55723dd608f4adc658cf738c5695a4788f12f3b5898be70fe5c8bfb45530d698b2c8be2d64af20b4ac6e957356396e5795add56eb34cd44ce94e0a9ff8d559eccf2b6d6b5a48fe8be323cce9c264091ffb92bccfd80bee7b695e62fd2d66f8d731850f558ad52d6b66f52bd76678677bb0feb2aacb2d6b2558d9b4cb45f1fcad595eb577717ca47815e37525e723c2628e5535d2d6b25418b5c2bd68d96769a643c8ad2ab599ed14692f5917d6b5ab2b562f69d5a478beb39af2435a94f2cd66bae555f5385affc3fa8fbae09396f712de6b359447af795eec09674e63526a6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c200 : Stage 6277 1439883994774205 → Stage 6449 1437982025722238 := jump (decode 3100000 6285 82 0x47b2f3a5762e799ee2ab091ff88cd8ef4ea6ae6f9c88fdbb7433d6575a97bbea17c3151d1b5aab26bbd92479b4ac495eeb158d5ffcab538376f43c7fe492d6898beb75ab6e325e1de07fd9cf5686d588d9ab5ababd616b599e2e7247ad839dc8f33cbd95ae6964b2779a5fa4f84868323d139ff8e47a27d17ca79a4787518beea2b3acb5bb1fe68ada67865dccac3fec11eeb5a5a3a708df6c37d0be6b76b7bcb56e0e5b2bd07f4f2fa17d75955962ac4c9e4497bb7333d5d50e496a728d50cf2a652df695658be50f9647a9cf1c150af22fa97a2f8d658aaccf58be5d30a9ff9b095e37396578c247febad433f64d50dbaca456ed53df8d6b7370ecab78457ed2ed5648ead657a2f8544c976b72cb58b5a7eb1fdef590b13ee923c9f323d3594b7a16ad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c201 : Stage 6449 1437982025722238 → Stage 6659 1436066850200158 := jump (decode 3100000 6449 105 0x1b1d52cb2122b5a9ef52bd37fb93efb5ab16565965ed65d6949be77950b7ff98af02f99911e7bcb23d6b4fbda5b8c19ea9902f6b598af6276e6788ca8103ff556cb4b52b82fef69b23565add42d5f31eb11eb57668794c57891e60f2bd2942556891e0af2cd4bd1c479819f2f8fe598ff2bd6b752fd6eb8c8be8f8b280a97665ad5ad62837647903a847ac599e05f43ccdb58906acce6d6b4262bdcaedad58be77e9e1d8cf416b66b5ec97bbb2b824796aa26e1a4f2deef55ab936b328a52bdd64fef5acaf6d3bc2bd52274d59be478b19683c7fead6b893d27dcf39b4a72947c596b22fab5d3476ba31eedd083ffd4f5de27d5aacae97e8123ffd8bf1aa7894cf077a5ae57ac5f066565bdd8ad1fd16f372e1d6657b8be54cec17f31a333ff254b39eb2b5ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c202 : Stage 6659 1436066850200158 → Stage 6829 1434321632061719 := jump (decode 3100000 6659 85 0xb683423dc2cffea111e977f3ed8bacd6eac95e2f963fa930c7a67edc11e2d0f4bac0b1cd0d847969c23cef4d372b17d7b271367bc91eec2ab702d20c8f51f9d972da795a7f89659956b56ed85f25974a6143ff5b6c564b4b4d23a48e0d7b57595e64a62fa4b72f791e412bff386b1986b758eb5998c9ba23ddccf53c6b5d5b5bab32c99aea9a917d6e0d3b511ea12cd6b2aa1aaedac5f5aec9c66a48b7a9d8acd727abdb92d8f0bfb299e08bc7f5aafa09596f56ead667ac9d369d02fa2d556f4b5ac9b53d15e6e9416ab487996a52f15ab5ac747aab167bdd48be333f65367db259762fadd765dd0fdbd342e5785891eb56acdca6c1d8d4e5ade0fdac47a6d95ab6d3819e9dfb5565ec6089ffabacb589d15a58ccf47daa8e3bb3432d1f5ab9a9596596b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c203 : Stage 6829 1434321632061719 → Stage 7001 1432456274880655 := jump (decode 3100000 6831 85 0x30ef4ddbb04b7fe274799eaacbaa97e5ad6e2479a94b9e9accb765fba596559ae656ab675a5602bdd22c9b7ad16d859aaf4ac7b59fe591fd3db627c8655a0be59a929916b889b7278d68cb7ad5c142bdd5ae6b95688f6d75dab5ad6527b52c72a7b84f97b734b5acb502b2e595635aac73d867a58bee81dcac95f37ad16acb63dbd55ae2d4f2a2fa5ad776b5961fc2eaceb312c5dd8733ae90d23c414af1d648f58d12d150cf05515a2ada6e9572233d4474ab5ad6aceaeef2dbfeafeae993fb287a569b56b5addc857a45f214ac5f4a6375cdd8ce99751fd508dda266bc8f5ed6b30e47acc75d68bb315e6ad69497ad30b523c292dfb0b70cf5a7b4d408e4ffcb76b2bc58ea6479d97b496534ed6b3ac8ad6b58f17cb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c204 : Stage 7001 1432456274880655 → Stage 7219 1430186851698362 := jump (decode 3100000 7011 104 0x5318af9bd6596a563d92d2cb26248f48f7bc9263aecb783fad6aac85f8bdd014ad5b9dd05ab4cf56b2603fa687a44bcd7190be679c8f5acd6d27323e2f49f1d5a595e05bb36bab585cfdab326b7567d8ad2fb72921d3553a88dfded62b558ed65595e8959db1aec5a8e5ad6b5671963f9adc8d244b62b5621e09b6516ebb6ac965aa9a085f7dab04b58dcc863c45f52db33e85d06eadb09f4e24b447a9367343c38af23516967b5d72cdf1b63bd0f5d0a98ef293ebacb0ad61add595e5b2a72cec8f51c2b7feaa71a109f50f54b2cd422f9466787f58e1ab8ccd635edca5e8a5e3a8cf3a33d6852ffd5ab5bb33b56e2d6419d753db2ed2bac3723d61919eb7ae3463c979d6d5ab75ed6ab067ab8c4edd51e2d4b596) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c205 : Stage 7219 1430186851698362 → Stage 7477 1428396865335385 := jump (decode 3100000 7227 125 0x3f8e293c65662c5f2cd23c23c2e85f46aacaedcaf2b4b095bd693edae47b6f85f7bd0af5b34bf6f7bd0f5db9a31feb17d161aec4fd58e715eb19e53fdd0b0bfbda46ed696b45f457ba23b7b0ef5a2d6a33ce2ba2b762c8b05ad58cf1d63f80e8b2775d0d62566b42cba75412e57ab7f1d66b4b5c82ef7bb6b5e25a2b0d8ff76978ccd55ccf589a115717cb5ae442d4a633d0f3dea16b3b1b1eac4f9d5b65fa667d6a58e85f1f6a778b09d6b33c9647937bdd1cf7653b712147956ad72baa43a6f71fc2d163cb5a4796b247828ff5ae93d6b9d7d25b9b3599e4fa678fe578966aad66b67287f52cec97e6aee2f9c6ae9b590d7564d733d62cefda90d245623ca9e562dcb852bdcd07bb2d685172c8f5dc35563a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c206 : Stage 7477 1428396865335385 → Stage 7649 1426592326999252 := jump (decode 3100000 7479 85 0x6a493ee62678b8c65730bd926edefb2dd1d1fd8ef096b8b158bd38895175565c271847933d7bd0c448e3fa2d4055caf19e56a2669547a5b756b55b1f2799de9ac457a59388f73caf370beb76cb73afb0e38ba5e2efeb266eb92b11ea67bad72cc87ad6cb2d4c7f33c27d732bd04dffc17ce1da44f7fe7658fe8597056a579a2c2f8d56b5838ccf479cb156b791e17d27d662f8d4af556727c2bd61a1e262d9be8cb56e96aad6599e88f50ccc5c47a292de113ff133c8b754262a5bd54d52fcbb53698bfb48fea108affd6fa036678b1fd45bd27c9d55647ac8f1fd2d2c8f768211eb05aefbab3350b34de65b2242d6d8d5eb9c47a1aac8c5ae2fac4fa6b08f44a3ab585f2d707aeb593457b81fcb9dded68caf5a64795981d8ad32bd6aefdad6ad37a57966b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c207 : Stage 7649 1426592326999252 → Stage 7879 1424683933838267 := jump (decode 3100000 7667 106 0x15bceb4ef0be91fb33344bd124b9a37c9f2ec8beb15a552d733caf52b6d02d62f9ed648f288f29382fad7456b596e485ae8ed0f5c2c3fed52bca171fd7b2d544fbbd9d58ef0f6478e4acb58d5edf63f848ffd58e956857a80abafad332d1ff95a31fca1c88f597fb5ab1be65c471dadd5cae4cd6cc2cbb21aae69d33bc1bea6bf9333cb26bcc5f6acbb5257b1fb58c9a2f8b47facc8f35697d9fe40e289f594ad442f99e47a5fafb5499e5d15c1eb763f8be1de1aa21d6fd8be4b2d6acb445f48f2e2fa71ae579b6ac8b5aa7565a389f763bc53c9d5d62d6b02a1a56a96dbb3d8b6d4d8be5accef23d2d0d2b4a0a4d2d5693088c2fb9a8eb55f5ed687a678eb31e9de533145f59b3bccf599e2d7a1fdc488caf197b4b3bf6f3550d9b54f25ed0cb5659) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c208 : Stage 7879 1424683933838267 → Stage 8123 1422648964006921 := jump (decode 3100000 7881 121 0x7761563a46ab68f2d4a8fe72b4695cb43bdc7fd8a91e88dcaf145f43c4dd765ac376cf6411e82fad628b578bd343ce743a816cb9de82f8cf2e9996a996ad2cdd844eb9664796b247ab3bcd1e333bdd2b1b4bb5a35c3b20adff9d6a84b1396a47a58ab373c5f59ef45d7feeb33fcaf5b6e5a19fee644d62a52f3bdd876679fe4159fe16a2e1a7658be7672b5ac9f2259846ffc58b5d164b35c5f30bb56348bace96372a72a3fa8bf29ad12362f885b6aefb6ca3e30963cd1b633bd642cb564dacd22f896e33c5fd9626597b58ef5ad055f48f1d56b556eeead457ac2d3359ad106ffd5a2dd8b91eaa94a972cb570bee3de29561395932d25b47ba45749ea242d3ba5692c7f52bd654969c2d80926ffd642d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c209 : Stage 8123 1422648964006921 → Stage 8377 1420866399339909 := jump (decode 3100000 8145 116 0x6cccc335b6d6ec10bff2d684e97f2a123c3effee2fd5b6a97ab9275376e58ac7fa67adda96311eab12fddbd0cb17cb2b80227fe454662cef54c36b3344f91f5e3c73dacb19ea4c9f17dd9c723d6ab4e48f4cef2bb6e191e8be07fa3d25aad158cdfb47f08f1fc9727688670ef4cfda96ac5ab23ca3ada516da5cb16b4ef33d0e2bca6762f8bf0d58c8f7162b643ed23d4b23c45ba2561145eb34ef4e5fac8d343fa9ee993e2cbb1989d8457b61ad58019e579627c3bcb717f8f5959b5b16b1debb59647a7794df34755a479ed32123d531e595e762bd0fec45f5c113ff56b24ca795676f1db9c7f5d2b217d1a5ff9d88f58beebf849a1608f5593359d731bb017bd16b4c4ead5623d0b5dab5deb715658be9a439ffe0ef5aa7ac361de80cb8bd63facd9f7379399216b572b3) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c210 : Stage 8377 1420866399339909 → Stage 8647 1419248230894576 := jump (decode 3100000 8385 131 0x17ccf23f9aa4af0af3550b234a4a817d4932b61564f70ad7165ab5a2d523afb1beda8ef030a1ffa076c3fa2acf595ebdba13b294cba6e2d551ba6bda4feb45f42d36d92b0cd5bcb707f27c5f591eb2c67ae94cf5a5937a36b5d35accd4bd352bd6ba592b9d6593e5bb151ff98d0be99e5a85affd0bb9910cf2d15ad6a58ef1a2f866c287fe8d36ad6ad66368e6f7ba47a5966e2fa8be63771fd5b87f23376d96b77594164df08f5165ed5acecff4678aece245ffef62c479cac67ae2f4cbf2023d5acb5a56a999e95ef519b318b16505b53d6ea4af11ab59417c618bff56c0fe127657b62b5245ec3f819e47a0f1f6b8b2cacab1fe47bb3d9d4d5b7f6b5a10c7b61c429ad544a9adb2e8405fdab0687ba533d2f18beb30b72d0beae96d6a92d2ad6333d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c211 : Stage 8647 1419248230894576 → Stage 8863 1417533977483035 := jump (decode 3100000 8661 101 0x22b763ec46ac5625fd20b3bd7745f59d5328d282ceba72c91c6a1e57b5617c47adeadabad54a7296da8b6dadd48f93dd6cb8b456356345bb687792c9417bd98b444117ff34793ef7acf6fac5f33c8f4527dc533d1717a62d7778e22562523b2dd8be7dfab15e5ce9f5ece67a42dd6b55ab59f606db99e9a57ad2f4d56569de327d2a4ac47929eb9673232bc76b502fa531e4bc21fffb4b7352d587085ff968267ab5b83faa62fd0ecad5ecaddd44fb8bac81a6f7b17ce4fc8b7067a4b0c788d0ea3f82cfb3896357588f2bc15ed717f0f22b3bceb17d5491e0a8b0beb6dcd7b329ea77a68b5bec5a42bd48f53b23d67b0b5ffad632d463cbf847ffdd5992bd5acab093aa67adbdad27c5b7fe418f399676715e8be115e6a2cb4ff133ddec54d6b715) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c212 : Stage 8863 1417533977483035 → Stage 9151 1415832056616440 := jump (decode 3100000 8865 143 0x35f62c19c19ea6a744c2bd43bd2ab5b8217fe8fbb28ca5e0123ffd99e5465ac9f4cf532a323c33f686b8bcade747f37cb13e38be35475adbd89c1e5af7856f6cb37d6ad057baa9c9f5c85a6b596425f95e45354393c65195b2c9ae9255ef61c2b6bdd6bbd6c3e75ac46cb33dd02d0be978522bf6af659a85f5b9ebdbcdf6cf785f342d8615ab502bde97a3e955bd64789b2d4d717eb49cc99a13e6ccf44d62969deb25eb299fb1cad32622d3dba9905fdec5ad487f3fd715abab3484eac5a478b15e891eea69a35bb5849084fed710e13ac891a59d65aa89ec9ef5ba9b91f0af4ee26ceb7717902fed0cc52fc3443e0309de4794d8beadb722fb7b7723cd595ed2bd2d91a6904687d439f6b1eafb2dc2f84795943d6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c213 : Stage 9151 1415832056616440 → Stage 9413 1414163098077057 := jump (decode 3100000 9155 129 0x4ca146a8143ff096a3fa62bd38a8ffc39cf0beac3611fb0af1af65d993561744f975a2ce795bac6a2a718f78e4ffd5bccb15fb78a4ffbce27d33db2dd39953ad61deb582f8b586cfa9a1e6ec1635e96e59a5ac566ae96745ab068e95d0f5699de66a7758b44f96b2bded7ade91e18db8d99edb96115e4fa17e723cd96b28dcc9968e354657aca2c673ab4ee5213eb48b565f93fb574d665a89f48f2b77599675ad6a195e66b723d582fab57594cb28feb5907b69ed663d35eb6d433cddbed17cd5b9c5f25e134cc31cb9891ea52895e5234cdf545f5c5e64fbff71509a57862bccb2adc5f4d1d38fe8af63d696abac86464e4dda97c17e3da1eb8565785f2c58bead3c35b5d5ecd373bca0d6b19e0cf5973b17d1b49f5985f23d8b23f8d6ffd4cf4366c9999eb23d722c356b2c5ab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c214 : Stage 9413 1414163098077057 → Stage 9679 1412345396850461 := jump (decode 3100000 9417 131 0x46ed233b7da5965a6b213e8f9d5ec2c3a47ec7256ed3a964b06b5add88f2bc23d182addad2d8267a7634d1470aadd17eb5a33d4b4cd32bcd62541acc5f22c966477b1495e2f9aacdf49aec27cfb2d65aa76bd99e3727d4cf5ccaf75a892bd5933d6bded2b414d0f17c6797722d4af5ac207fe90847b225ab41da7269fb47f565137ff976811ee21fd139ffa96f2a94f0ef538d15fb71aacd5a7da6791e98fcafa55d2579d68320f5adcab3bd8a3f96928ef17ea595e87f738a29ca75d2d9ab2566ad6ebb1d9cdf248f1d5561c978b15e8c797b2bc8fdec523756f23c9592c34387f72c1b88fdb659deec9fea88cf5a28998aa395923c5f2b2995b3bc27c8f55b7b6d0c2adc86d258fe2facaf7f3cece4b564af1fdd66a9a1e9cb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c215 : Stage 9679 1412345396850461 → Stage 9941 1410781037907735 := jump (decode 3100000 9687 127 0x5945cb4cf410f2b59a3ba9fe942d11fcb23cd4afb4bf4ad1d585dcff58cf2b9dfb25ec4f7febba23fbef647f92f25ab3593e5478c7a4c1cb5a5d6b17d3ab78e9782bc577feaa30f9585fd90b133d95ad282f966a71411eb5a5e2bd12d5b83c162cea5e4d93d95b6558562bf65ad19e487a23c6ac08f51ef5c5f07796ab2c668a2f235ac17e9a57abda3447f65b560e16c97e50d04ab75a257bbb64cf6d11eac537e953c5562c4854ffc4e57a0feed65d6b45f45447a16b76cb077a48f00591ebac2bcef73cdaa560bba591e2bdd48be0a657b2123ff27d6aafbece9d3ecd2d5ae999bcd6a9e56978c6ea2d58aac9f3472a2e71a38b48f2deeb0457bab59193e51fb03687ad656b11e2995834dacd2f2f6667adb44f6aad1f486676b1cad) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c216 : Stage 9941 1410781037907735 → Stage 10259 1409023924809535 := jump (decode 3100000 9947 156 0x15d799cd95d2d2d160a12eb3dbde5ab2691e5d4ab2cb20feadccb2d28fe319ee8ef02d5675b23c72dd6897abda10f6d0beb974778be4bf7731ecb4667ad6a95e83fc733acad73b5997aa52b06b2cb4ad4c71a66496b45f4e3311e6ba77ac9f35d5923da6b68f356a4fad45a2fed527c6b0bac83f98f0d5ac717ca81fdd93e2ac88dc9667ed73bc8f17cbf2b5abddee88f3decd665d5a12fff14d4cb3dee879552e2f9db6b4a37b5245f057adcaf15a6ba9a4fceeda4ad66515956b0bf4bd4d358e693bf60beead65583a515a5c3c9f45099ff8cf36c7f5389caf56e6b4b616cb8d0ddb47ad83f9291ee6e68cd75b2b37f941af2f5a84fa3dec0add21caf83ccaf2cb6b3b12bd41541ead59fea4b970dd68b162d6285785f5decaf447bb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c217 : Stage 10259 1409023924809535 → Stage 10601 1407164243751249 := jump (decode 3100000 10265 168 0xa6928e78ef36baca0a853ad62fcd6f6b4adb6d58cc5f5dedb5acedbb6a24b43d2dd9ab5999499e8af1475aec89dcd2d11eb6c5f17396a6d948f2bc33d6933d04d3964fd1e57a8a58c7ed58ab267a15abfb04f9a70d4e6d68cd17ab9d311fb1127f6e691fb34678b37283d8ad2678445b33d1695ee23f64e91e731fd5f0103ff57d8e351d487ec9795e2d66a858999ecd156b3bb19c97ae5addd2f7b17f6929375213e88b2bbe7b17c323d2667aeef68becb2d6919ea6cf8cfdaad658f68d74da946b2f695e9aa57ed646917cb5d4cf08f5d69db35ad22bcbec57ae5cf1d6b8168796b5a8aad33d14a58b539fe5fa33bb47a88b1ab11e8b32934e9952f59cc8ad08dcad2ecb418f2c17d2885f5a3e88f71b6698bedb863bd1f) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c218 : Stage 10601 1407164243751249 → Stage 10909 1405356241463621 := jump (decode 3100000 10605 152 0x6e15465acebd921b4535b1e5ac31a63cce17ce97994a5a478a1ee22ab99eed2bcb6d966d952dd6ed43b2bdb14aa7ec5c562fa5eacaf0e47a0be353ad6aadcc8fbfc6b7e352bcaecf64aad11ea9a8133ff0694b563d4f36ad45794acb2cd23d62f9de445d85f93d5696b35d28568162fa49f3934b358cdd61d6096aad519d33cef33c2f952c52a4cf568beb5f617723d3adccc0fe3bc5d17e8f407f74b5ed35e57add2aeb594dd23c11e49a7f85f216e8da5ea1e594dcab1d1aa3deab5333dfb15eab7dbd74d3737b581fe9ce8aec2f9feaccf9eb2c97387dcb19758af5891e95fb0a9feb2d76e6128c9891ea755332bd47fa6ca5ac91ad7b4af1359c9acf6011fb47b0b27d272d47a0c56ab5736dbb750ad30cf25d6b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c219 : Stage 10909 1405356241463621 → Stage 11261 1403940610205166 := jump (decode 3100000 10935 163 0x16db1514ce76842a7fe7d9d65f5eb132d65b4af93a0daebc17d328d2d21a95e3895eb9b14bd83569fe59963fb9d23c4784ee2495e983565ab4a7fabeb46faa4ea37cff4c7f76e8968b4277aa76d8f55ab4a8667bb85fab56a3465d2b5a2fac6fec8f1aec53abeee6e6cb8c1d318b5c1e33cc95d16195d895bac8b7fe958caf76fb6d1f2a9653488c6996b3a4b225bff10f5a5fb40bf267b169663117c9a3fa37586924cf0e6b0f5ad4991ea33ed11eb962f89ca68f7af6533bd62f882cb4ef2b4a7588af52153ff22f677961687a1b474ba7ab71db491ebb532cb4aadcb28d93e2c0ddff9117d39165fb8db8bb14b69c8f399fb142bd4b1aabbd4bcc7f23995ecb5736b01abff152345928d901ae17d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c220 : Stage 11261 1403940610205166 → Stage 11633 1402019154905988 := jump (decode 3100000 11271 181 0x10c6b259d426b4e922bfe155aed96ad6ba9c8487fee2fac67b829691e4f8be1c55a974d1576bf6b5600e8dbf135d8ba5d695bccf5c9962287a2b7da5e776317d13ea7d8277fe4af2d595ef5ab493e99afe1ac6b593723d5ddeb72b39733913e82b1641db65f6f78a25e5798eadcb466453ce523cef56b6c5f1d71d42f96b50bf87ac5f5b87f34956dadb2842ffc5f45f35a32c67bb18e88f159d77562bc6e8e42c4e5050d56d634a0a1ffa9dc8dcd2992daf635596dad6ec3fbb68c8d625970b9dbda5ac17c3117c16ab48ad968ce5964fa9de25868e16e3247917e2b5395ea8f4ff32c5f0abd926b74bd6527faace4fad67da34a658bee7b2c22fc3eec4af466cef33d6d98f4cf23e48f48f2b2baddc5ae584bc5f0b34b4920be6bab) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c221 : Stage 11633 1402019154905988 → Stage 11981 1400149785722956 := jump (decode 3100000 11655 163 0x85f18c8f256ad74b0857ec69817d5d0217d6356e492b0aca9ca8943fab316426add6dd65209f2fb3ad374c8ebac5a4bf73a48d7a6cdcaf240b490806de592db9ad5374c923d168faffd62d2ad6165bb2c9678be6bab1c762b1d85f2d33c57ad591e5a755153d58be18e942fa65647f5ad597268b586ad60372598ef561e2598a2b26aceb769ab2879927f8cf508ef5a9938e626e645f4cf6d5adcef2b63dd279bd1415e77e5e4bc4b4ed61687aed674ac591fcb9425ed8fee194b58be5d6ab5c8f0467a17d647ada14db23966ebac33cc994f24b955a76578b4bb1ee1fc07558492879aa593edabda328be7585af5a3c2f8beab21ae96578856ba77438e7b6c1e3ff586ca3a89b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c222 : Stage 11981 1400149785722956 → Stage 12343 1398426688468913 := jump (decode 3100000 11985 179 0x13fb59d027b3220e59699ead324cda8447a33d112f7999e52bc9f551ccb9443595e13e47ad7533c9f2b5dcb044add657c8f36e25e5addab6d10f7a77844ffd591e985f6d4bf6ebb335ace99e764bafb3648f2591e647ec6335534cacd135595a6f1d97b12a44c8fea4dd674bc627534c6aadce23c556362a73593ee723ab25e103ff37d6a695ed6233c5f06725fadd666aa65469b69ca5ea08f32d16aac5aba63870ab791e67816b25786417cc7f52b43b3b1a48a90f599e1e5ffb7b57535ab9eab25a18d49f2ce97ea8d70a5596cb2f61d45f58637b1622d917d6d7921e63c9466ccf4d6b0be9b716b65595ad9bd8ab2ce2f91ed7adc546cd9cf5c7f1610cf49c3a6e55613e955995e3160be58caf) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c223 : Stage 12343 1398426688468913 → Stage 12671 1396991343808716 := jump (decode 3100000 12345 163 0x60868d3f3c5f4af7687546133caf76e4c8d4578cfb37b49f5656b520b1568acffc74c62f80ee995992bd34247fe654a1eab11e678e5d5b166b3ab7da37fb4334ccf23c1676fb159584effd0089ff9b657aba58b75a3a458be283fd70d6adcd6885fc3c2bc5f5abed138be6b55867a77a47865a11e95e32cbec2c0beaf6a23d4c23c3b11f57b27f8feab56633ecbd8a6e57af628be2c762bd39ac39aa4f847a2cf6bbaaa3734bc2d19e769c3d616d5a60bf3b67d15e93eb6399e35da6db675017d75ac7f4723dc29d6ac2355661652bd745ab5add13e59dc5f15eb56758cf1687f163cad619e97e562f23d2f424baa613bd6d85f5968d6d6c5f1d48924c20f1ff9b6dab19e887ac9a67a86a94d651a1eadc47fd8dd087a723c676cacb188f59163bd) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c224 : Stage 12671 1396991343808716 → Stage 13049 1395250156153526 := jump (decode 3100000 12687 181 0xfeb4a4785de47cb4a5c26a35ce97ec43cb05cb0c91fb51e0dda5fa9de3ab20f55add585f457a726919ea22c7f27d37db7b0d545656578b4b5986bd98f4c7f5a5a479a474d6ba7ad3bcb596a517c8f4bd1aadc3a4bd2ae2bc91fd2f38aa4b74d43db5e6b7299e2d698af3133c2c6919bcd22c1fd76717d2b48af31ee6faac49795e5d79fe74dd0c7ec7f11cc5a90a9da9688f4af56b2de5b99b6f4ef72ca5d868b4ec8223d5c2fa3f8ef598bfb17cd77b4d79995e6bfa32bff447a589417c5ed64af56a95ee0fe3b13e14df50751de578b0a38471aac3ccb73cb5bae18fe47a555a5face99e3b5999eaeb22ab25a9fe23cd1beb54da9dc52c17d4669b9926911e5639d3aed75d36824943d2f535ad64b122b1b91ea82d68d6b4ac67f9d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c225 : Stage 13049 1395250156153526 → Stage 13499 1393638518131709 := jump (decode 3100000 13061 219 0xea6bab554b02a6256d6b06dc4caf4e7533c32657588a76a633ca91347f15eab186fac1fc1fdb72d95ead6b8be678e8165125fa3f995e55c23c31b759649f6db693ad4a47da2e9ad61cf4ad62f8b4a9ad7b390df6ed0a40b7a2f91e1b729a5ace6fae4af5bb4648462fa6e677b32d6fb25988f133cb3595e9beb5748f18581b56ad7418afda56b091eac62aad455c2d7f36b4da15e859ace8af5ba63309de667acb4bda3bd667ccd47ab51b896c1e57a228a7b633d687f328af302c2bf6b5ad255ab7ed656b5a96692d458bf385796d7a4562ad62ab8ac47f28cf5835db565ac1125ae994b39667877a575ad276a96479a2a518b5d1bf5545918345dbb611d16656b1ec1fccd4) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c226 : Stage 13499 1393638518131709 → Stage 13903 1392028383046895 := jump (decode 3100000 13511 196 0x9b6ea5b923dc9b0eec8f4d8f35666ddb54ad36623c7f5acbac4ae674595e11e48f4abda957354597b47f95e60b25798e23cbf6db4b3d6e562f834995dabda67bb0abb2c5f6d36af46705f5aca9966d6b9a6d72cb7a3f9afb774b096b47ac044d969a8b1eb75827d657ad4af373282f95a3e95a2d76accef2ea2b16665ce4f63d3999a18e2b2caf5a49ba31769aceb19e424f9ba796ad3a3a9d33dcc9d6dba9dcfdbacc7fef6a4a515ab52fcc3ae293eaf8d096aca235ab7bad2b72bd6f68cf776f0b1a9936ecc0be9956898cb23d70af23d23fad4688348be5087f47f27d133d48f4b11edab05f2e558b2d22d819db99bbd20d4f56a1fe8d27d43cc86433d2f51ece067a668cf5888f33cefda11e56d8cf23c596b44f867866ffc5bab2c5f2b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c227 : Stage 13903 1392028383046895 → Stage 14389 1390279135164940 := jump (decode 3100000 13905 242 0x6d67dabb22d525c376ad58b376dd23dca62b58b5acacc9a609fff93e96957495eb9766d162fa64fa978beb3bd5a33dcb5947f3b54f29de22c36eb5a5792699c7b5406b5af685d0b5a5ba86f8a5d5ad69ae2c8e91ea5e54b5d48f53f462d5aec6c579ab768cc64a78fe68bd742fbad68af4cf2cc31fdd39ac17d3acac263bb5667a4d6fcc8f22537129ffad1ac6ca9ba2ebff599eb94af4d6684fad2b54ad92632e6aed196eeacb252667953d32bca3bc5f333bf0f4568fb5a55f0523d72f60beb26aa4791a9ac5f13ae4576b5d745f408dbb969d17e9b29ea8e92f55b64f9572c9f0afdaefb2b346a7acc384991e156b45f513e3396a479d8a7470749f52d5ad5af55342d6cb529da9d667795e0caf3b7359ecc7f95e4d4d66257bb1582b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c228 : Stage 14389 1390279135164940 → Stage 14797 1388648100482545 := jump (decode 3100000 14399 199 0x1b4f63fa1e3ff36f6a5799e6c6bc8f33ade57bb16169c891eafc9f6c8ea7be4d0f4cf257a7fab97696d9d355f4c9f2e57a9e355a62356534b525811e88bb6eab42531fd56a5aaba2fa5b93e954652415e17d8bcaf38c55b9cb868ad1e4f928c2f9a27f6aee26d89f354cacc7ab4acb6cb19e6a9aec0afd8be56b749f23935450be4fad5a88f2e658acbda5b8beaa961d074b52f23d7b162fa6acbb233b45eb2b460779a1e6518cccf51a0ae91e99027c6b2bcf61b3bdd5bb1663c8cf2caddd067a5ab4d5d17e56bdfb4891eab45f7662bbbdecce8be70cb64ef2bd65764fab5568e67d1eb442f8cf76699423c638c7b6b11e4dcd0b13a63f9a87aac735da935ba4e7ad33c4b522698a858a5c88f4e8982dbb7245f5ec6b3) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c229 : Stage 14797 1388648100482545 → Stage 15287 1387066619821091 := jump (decode 3100000 14811 238 0xaaa8be53685f5517c96a17d22d196b137d7111e579ad72baaab5a999c19eb290eac11e3fd572ad6ad6b97ad06795e24a9917b39eb5c1d9591ea9513edb9914675ac89de26b07ad68a56e82ad44d5bb91e40fe4cb01123d17d5035de7ed6b7593a3c569b8cb62d314dff95eb52f45cdaaceae23bd51483fa9dab76eaad56711ea5a0baf1fb1fb2c4a597eb2d695132d1537671fc9f76546ad3a87aa88992a1b3adeac7d95c63c0aaaa93e57897a6792bd61488f75c4b6bd75570a17d697a3f9c862fa578ef56992f75bb5d2e387f17d4ca3f6a89cd0ceec2bee5ac25256ac6b659abb15e90f591e9dc5c5a98dba19573d1acb669ecd601abd8be297a8bf38ffd8d6da847874d787b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c230 : Stage 15287 1387066619821091 → Stage 15761 1385622023445646 := jump (decode 3100000 15287 237 0x1c8f556931feae14d5a8e9a5bd4527ce969edb73a44ee16ae8be9ace4673dac2f91ee962ad693ec297fe5aceeab5345fd9cacb89820a42aad52b7592d6ab5aa27d66adecc14cf07fd442d9588f70c5da5887ab2d17cf61bd9fe35a9227732d51944f8c4e16a8db42f8499e47ac2ce8af55395a76e17e8f14ba9aca3354f12779516c47af6579ab08be6ac2f99e46725e9595eb242b3bcb59de6da64992bca1e688bac58f774174eef023c47abbdb725caf372b4048f185aa1effaeac987709f017cff32d6d5b8be8ccf3153cc28217dd6bada95aed6b17c5f099d1fd2b0942f99e518fea79612b267a2ce5bd64bc508bcd942f84b5fb116aed2bcc0da162d4fcaee2f2ba85af713e1fd667aecb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c231 : Stage 15761 1385622023445646 → Stage 16253 1384085211041329 := jump (decode 3100000 15765 244 0x4558fe717a3b69083cdfda5692995e2bd62b0af4cf0af142bc4558242c5c586844ffd5bd6a4dda5a4795eb4247995ecb4c8e10f4217c8f298b32f6568cf19e2ca8b18f38ba3db49b9e8da717c58af57f15e43dc6da1633d4cf655b552d27c6bd896e366595eaaccd25ab129abdd44bf43b585f3acb82f935ea77ae133d4a905af6a5d35f690bfb22fad191e4c1adda1b833d12eefcab49f6d26e16e2a5602f962ccb6a2599e22f9ac9f55a2dc922905fffcad6962bcece132e657b962f97bdcab5569c099ff90fe43fc5c8f20b2bced26ba98b638595ee8beb4aeaeec5309d5877bd56ea96a2ab267912d6314cb9667bb595c8d63a37e89f8db4c9f4b816d39adf6adaa59a70794ec) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c232 : Stage 16253 1384085211041329 → Stage 16811 1382550307042494 := jump (decode 3100000 16265 273 0x4c816bff33edb574e633d26b57677960fe33cbf0cec356ad6e8dda6647930adffadce438fe711e2fab43f8943c08f11305fd8a7988af00ce57a4a3768fea8af48f375951f550c97bb56d13dab2d237e4b711eb71d5ee12d742bcb55d45f4d666fadd063add8778481e3ff4a85f510765ecc8f58d56559beb1fc15b1e17cea34ac3497ed2f50f0afec6a6a492fc695e5a4d759acac6eb32c2d66d65ad51e6da95bba8b95961d373126f63aec22fbac3f81133c1aaf683b75a2f9cba4fab176853dc7beab11e6930ef70ec103ff50e99ea1531ff6b5ad0bf511f28be49e22fa8b24f8a6d23d5656d85badb8ebbbb0a97a315e1968ac3a9592b52bccd605a3f96924d6e0be8d55644cab42265fcde8fd458b14b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c233 : Stage 16811 1382550307042494 → Stage 17341 1381058383104944 := jump (decode 3100000 16821 260 0x779295acae6ebbded12a95eecd35a282fa6f917d6af8538c8f32fd479172c356591fb45f23fbdf6b26ad691ea2fed32ccf40bf58b522f930815e934eb0e4f5d96ea295add11a917c3f91eb1cb6d22e2fcb2d6ab7860af9bad4ae3f9585f13fb55b6deabcb9618be74b7a5c5f59c62f85a2f9fe520be4a1e119685f1d5cd5edc7f17c71ab4ef582cc5b4bac9f705d57dcaf0a567dbc1e9d6294ce5668ad355af0a1ff88ddda84b5cc90d75d2dc88b5ac8bd5a523d77a595ea9d15e45b5587235446b52b4478d9d1fdc752b1ea8e23d11e25f8e717d0be4c9e373171aca565634277345547f0678b58d110af3bd733c17244b46413bc5f0b69da6c3ad10655c77635cf548fb5cdfb45f49) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c234 : Stage 17341 1381058383104944 → Stage 17881 1379691265118661 := jump (decode 3100000 17349 266 0x56191eb21a719e99e71d64a678bb4026adb455a5e76717d2882eb2aa2bf6b11243c696e9dfb73a5ab52ce62d4b82bd68c12e5c15eac45f722bab5927d21dec8e6992275495c3fbaee9f929d908f312f97449cd6129ffecb7a833d65ab4af185cec4bd44752dc0a637dc90beb65cb5d96b48f00d7878af5ab40b51511e13e69ea5eb4ff65c55a4f9ec887f17dcdc5f17d4993b50a0ffce6ab056ffd6e3b4d9ed695e1de97aa43cb0e55554d616b796a1ea48f0beea0e9debb1fc48f4a96282570af45614d1b2d0a6a76b79319cd6707f4af4b12c41bda1e2496b9badec567fe456675b23d167d9a5c6b7a333bd23d64ce0bab59d571cfeb16a5aead6b552fc9dea0fea) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c235 : Stage 17881 1379691265118661 → Stage 18397 1378033766122840 := jump (decode 3100000 17889 254 0xa6f8925a2f91a77bb1a4329ede2d4b13e30b2551addae5923f877a2edc568ef5a30caf486ab3a1de0bfb2ee34a774c8f4a5ebacb56d250d79687a9943d721e67aafa066ffd5bb5ab4bab2d75b216b94e47a185f0582bc47f7564af39fc968d158c5d6b2d9de885f275b2cc3a6aa67addd9746d30ea5672ab0b588e134bd596a9deb2c17ca9de4792bdd5758ef5da87f75595fb20579bb748f2b498d88f453db49164dc64c733847b9da52c9665fd9c68f75985f23d3a478b0ffb2bd59a66866f56b8e1b9b1e979d23d60c2f99e2dd2c1ab2715e95611e154527fe1fc8b649bb189f2cc2fa9466799d3bf699fbda05f75ab0493bcdd2bf6aec87336b566782bd2a06c88f517fb2897e54cb64c25e84b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c236 : Stage 18397 1378033766122840 → Stage 19081 1376575864196280 := jump (decode 3100000 18399 341 0x12ae1fca557b0b33482a5a3495729a35ae2c5f453ae9672b06eba759133dded4fb59669ace2ed93eb15533d8cfd8be6344bd5627fae35970be1949f775774657b5a6cff48f54bd74ec5f5721e527d22f7899b93472c94cf46a30d04bf42f9bdb81b6457d4bd919c5a6791ed9507530f177b0511e2ca786eba99f47a98be417ce902caf35b52121eeae35d33d5329ddd9ad4c578eb4cd2d7633db5aacab821689a8ea291eb2c738beb75daf0d1716a0be6acaf2c62fa89d716e9305d6953f0eed4bf32da5f99ad17c5b3157bf3f34a87795b89fabc2f843d373b878c5d6f53a7bc9f75195fb23c66a3767866416579c2f9ba6b7d846a30a9ff9657ed45f056b25e51198dba5a7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c237 : Stage 19081 1376575864196280 → Stage 19687 1375034027731325 := jump (decode 3100000 19085 301 0x15e4783ec659d3cae2e6e3b7423d39cad255b7b60886690f762d15e02bc67ab46b16fdaadc363cc17cda953929e4a1ea858ac9dee823f67bc54d1d1db6acd2478958457feac4adcfc2d91e9492f1576d3273120cdffb2f4d556b38fe3bb6598bf5247a2f988f4b4b9941eb6dcad45a67ad59a4277feeb2bd61b3eb17b23dd60b2e9088be99b1eeb4a2fa87ec9791e9317cb25ae0a4d3356569ac5f454595d5f0be5a2776d747ac7f3447b90749623ceacaaa57a6f8cf6d6b1ff65568be77aadb088f562b2b4569c8be50f1d5949beb18daa8beab927dd3d2bd6a8d6a505f75f533d3b70d64b55423dd0cf72ad4e4d55d6ad21e537c85f4ed3295e45f31a96e58be530adc991d4a50d95bb51f666ccf57584effc8f48ae46d6f) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c238 : Stage 19687 1375034027731325 → Stage 20269 1373650311064202 := jump (decode 3100000 19695 287 0xb76b2b7533db29ccda895e6786af6491745ad29b595965fbac5e9744d62f8e9794ad9d9804f96fb7269de9b9f32c10cf3176e94b48f5d67b11eec9675a16b663fa91e9847acb2533cdf76978def3a84e7fe1eceb4dacf6925236465a2a8d3232b6779de8563de3b21d91ca103ff6cd1fd2893ea0679c2f8778a4c7a8cf0972d685180bb1ab0bfb48f40e95e4a879427c90c1ffef767ac8d2bc54c1952e0c879d71374e0d6ed6885f34ac2f630ace6b416b8d7b58b4f7ab31169781fc4af3a57caf23d12b582d24bde8c9f2c4af11fc67a1fe6a610ac5f291e2f888f34dc8db25a833842fa3bcd6b465827bc1ad6b9823d477ac7959432dd5eb5a309d6b1598bea4ac679dc76eaddef) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c239 : Stage 20269 1373650311064202 → Stage 21017 1371931686634555 := jump (decode 3100000 20285 366 0x1b1d63bcd68d6e123ff55a5e61a6e5fa13a96d8cf231eab76a317e5a0431addaa23215e85f617cccaf1ab65783cb2a742a1fc7f315eb19657958b8479358b5aa8be5b9aeb3ab35ecff15a453f6b46daab52debbb32b0ad2bbacd33c5acce595e57c6af427ca27dd3659c5f2fe3b1a1dea465bb56b776ac9edd17cb4569bedc5f9b6acbf30feb9911e95b2aceda9b333d3af61ae6fdb9a56b862fba8c6a26d5664af33918fea5e84caf17c578d3eddab773a176a1aad7dad5c62d54712b11eb05f2a505b64b0b5af76b17dc545b2115e9947d68cf2c123fa2ec3137732562deeafba1bfb3323ccf17d4ecb569589c5b525f6b8ed570cb7566343faeb96d83d6999e86b9bac6acab19e4b36ac5f5d72dd96adc083635) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c240 : Stage 21017 1371931686634555 → Stage 21673 1370490602230452 := jump (decode 3100000 21017 328 0x1162aa15e9d6892fff6ad9a641afe2f887bb48e9cf56d4266aec34bf7b2bd154c34257fe8a598af2dbe475a35aa4f5acdcab562a5b593e0beb3b56a8db5a2f8be695d5a85f2ba2a745f250d2f17d25caf6b0a7f97199e3f932b95e96ec8f5a2eaceb7da312d31ae80d2ad1695ae92acaf55a7bc391e39812fd8a99e522f9a6bb105691e25988ea4b16452cbd923cd497b2d2b94d577a6792bf63fac419bab564dcd3b0aaa2d332bcea5955c2b95aa5d68bfb29c8f0ed182facf54633d62e351317cd6ae90a2dd347f50aeb3a305a5a47ac3fc64c25f7b44995ac23d6a17d00dadd323cb9eaab62d59c516596eafb43bd9cc7a95a5267969f6d84f9ceda4b217) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c241 : Stage 21673 1370490602230452 → Stage 22307 1369128527692251 := jump (decode 3100000 21681 313 0x17cfef2ddb2a69ab5132b76b33d5359867c4b169477a3b4af65445aaa983aaca5b0d1aca79deb404bc93295ad4ca59e4f4c9991e057a0bb5940b0af2503c7fe3f80adffecadd817d2e51aa4bf2acaf4bb5b93e8c2f9c84e77b3553412d592a10b6b0feb6d89957dd62fa2a3fa836a25a51fe5ad47b4ebdae737d99560917d5562faca28a64a3f84d2b145267d843ffd014b42fa54964b560ebb15b4bad5b17cd1e67965ad699e495ee17172a5aaa3fac3c7feb76aaed254d931a9bddc8f22f8aafa1b59f358f5c9fe2d17ce269cb45f350f0b9ffacbdee9533d2cb529e49ebab99e5fa7e8cb1974ac5f33cb8e2f972ae59acaf315ea2fab56b49f4360df0c7a5e4cf0be25e4a2caf2bc2d7fe5b94) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c242 : Stage 22307 1369128527692251 → Stage 23063 1367694119382682 := jump (decode 3100000 22341 361 0x1ab040578adf66dc5722478dad7d964cfd897e4ef56ed7bdb0fe0a9d08ef42349478eb2c125fa6b0158cd48f4bf49169a3c1f636b55cd599eb74674207fe015411eeb4475492885f295dae778a2ae03351b95fb4b7336a1ee5d14cf45f1a36da33254df1d2beee478be812e2c3f9ed41fd667a62ed142ac104f98377feec63d65a9595ed7899745f32667a5d247449ad3f53ce91b8ad565f91e19e6793edb8d6d1e945f03a7feabdaf608f5da7278e216a48f52ccf550d527d3aad6ec65cab5346776e4447b2a3e395e57a1bb733c9c1eaa1e475d2cf2bc8f4f79db913e2e7664eedd44d28fe09dffba5ebad923f6b3789f735963585d5677b51856eed9b2c92d9dfb33354b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c243 : Stage 23063 1367694119382682 → Stage 23831 1366268727402626 := jump (decode 3100000 23069 381 0x272bcd23d42f93e0cf2a5fcdfb4730e97a2fb68add5bedaf18baa9e8ab59760dd568b55582ccf069ba825928af776b6f3849390e056f293eb4ba1fcd6d97b5a2e2d3d8d34bd2ccf54e52ede9953735ebad59d91e40bf0fa9d895a41b926c596523f6a0d008f55e9685f5acbb07faa8a67a4bca4cf596c7728b75b88f4762b53ccaf3259d599f62b5ddaccefdac2e9148f5625e68796d8a4d2b4abae9b96658bea133c972b28bc3bd7b708fd97e341ad195b2bd0f1ff954188b95e9b9a7791e0be17df68a9eadeaedd96b705963d7596463099ffa817d1325a47aa08f25a5fb97723f63555b91e64cb45f7580a432b2931ab2b5081ff9697b9b5ece1966a7447ec6ecd66784c47ad45f257a5e84905b3ea6fa2d2) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c244 : Stage 23831 1366268727402626 → Stage 24631 1364888312787486 := jump (decode 3100000 23831 400 0xfb593e042fec4c64d4aab1598f19059ccfa3d3091e542b5759a2f933c5f46c6a766a1caf0bea8e4478333cce7b71723d7b7676d6a69676f32b6b2d715e2b75a2f87f75751e236192c9fb86cf443f630d3f5a9ec41c0a9ffbac35eccaeb47b58bf34c67ec085ff965c3fa8ed65bf60ef27795c2b44df94fd9a579ab16c78feb6bb734ba0dbb2579aba979d66b16552d2c17c8cf217ea94c8f1303ab353a98af56aa7ccf1de67a4533c2ac3f944745f52d54b0be578b88f2bdd50cfabd6354c2d5e23d49e2f823d64fab6df664862ab536823f8655eb09785f2456368b58dcefd8b567cf4573c8c9de2b89f54cf76b913e3718beb5a746ca4bd2f2d7b115ac679d17d125bbdae995b04e578a7a6396bfe59cd658b199eb64dc7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c245 : Stage 24631 1364888312787486 → Stage 25463 1363607440619445 := jump (decode 3100000 24657 403 0x45f74ae591fb22e1a8beb58be9ac1d83db4709146452ef6ad2b0b5ca3320aee5d16eab18d6d8af15ef63fa35695333d50f15d33ce867845bac43bac74b5ada9e05f097aa1756b735e7db87785589d822d5a237cef45f1d6b53950aca6b2bce6e9b38c64bd17c57d80be7b5c6784750478c4cf0c47972eb4bf256edad454a54aa535ed51fdcdac7d956dc9e9de8b5a333d0143ff56bb5575247866b54d0be7b05f736b6a3a2d441dee79b23c72504c5f5a8d48a663fa8be91cb542a6856fda47b945f32d527f6427c32d6e957c59d9a7f985a5f99176bb2d0cf292b5d8356bb13399e2bd17c1fced6c1e58f48f5b7b27337c4479d5ecfb21aacead23cb64cf417c3588f) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c246 : Stage 25463 1363607440619445 → Stage 26293 1362286062623767 := jump (decode 3100000 25467 413 0xc6764f11fc8227c0aa111ead13e85a253bd21708dd8f33aeb9efd994aa7a2d64b6a8382bdcb2c5bb4c99a19d077932ac55a814f253dad71dbc67917d2b83fac67850954c6dc457ecb32bd667aa27d41685750d4adca682f80ef33bd5a6a25781694772751643ac7a3749243d5cd56286e88f64b2b6776a2b57b4ab52bd17dc9f995e2f8b55687939023d336eb3bb4b69dac697e82f62a217d42f8b08725e99b19e8758d72ab318cfded0d5414bff58c5bb12a8d1292c879467e73cc479de2f959ec6d35a22fa2fad3b654c7f58f434d53b2a3f8beec3b469239f4af5bba7c5533ccbb753702d667acaf75a478a4d21ccf588be59f6d8) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c247 : Stage 26293 1362286062623767 → Stage 27127 1361001074615230 := jump (decode 3100000 26295 416 0x2fa36d590f2ec89d081ffb897b5fb450570cf7432671c533d5ac17dd99eedc883fd55d6535448beae2fa26d972bc3a814e5d151f52f5cd30bea67aa3536d1fd1657ec6142fa1d917ca22f9bb0b7435d5b629d88fe4d4cd2d56867a56e639e962f665d49083fba5e64fa190f59b9584632b43cc96bb27cc8c459348be9599de6aaaa6c59da4bc15a89aca52bc5f9ab8aa6bb70d511ed3bd717d578bead88f1cb3bc56d5ae878578a1399e2ceb17d6e2f92aa45b941d642373542d6e646d25a8add9b6cfb31ae62b27335ac2f8923c88ce9169657afb552f0be63f966a3fa6591ff747a823d70b5ff9b70af302fae1b5dec9f0ed55ac7f3968bee55a13a8b939) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c248 : Stage 27127 1361001074615230 → Stage 28097 1359572642551239 := jump (decode 3100000 27141 478 0x3aad5143dcf2bb942a6b8c690f30065fa291e7337322a23f657ae81535a562b42ce911eae224b8d5672fceecad63a964bc267ab5ad3a17d595e5467a756cdaaac5f0e2e2d18f59ad53b18cf0ab17c91e9983997417f6b1290458fd95e5536545b7b5a81d6aeb4b2d09632bc99e6adb95e2f9ab59472123fa2c74af2bdab488fa74ac1da3dad5739298968956a57a116ad414b12d111e2fd742da48f748fe3375a6776b8a699af5a1dac10af22856b15e07635b02bd7447a5e717d57032d31c32b52795e1cae89cdd462da4b3a70d32d5f69fe1d5859b25535ab849ed6ece17d2dccf36aa9555315e5782f8b3bd17dc52c4ff) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c249 : Stage 28097 1359572642551239 → Stage 29023 1358303188726038 := jump (decode 3100000 28097 463 0xe517f6679c2fba2bd62473588a5d15a9bea3e0ba1e31467a21ad5ae5ef456cb5ccb42765ba769bac3723bcdda3fec8ad2413ad187f359b5bbb5b4cff5ac93ab15e0875915eece9a776775558feac3fbbb99aab047b95e8cb7175a74b1fc62911e84bded4d63bd7b2a8af03b60cf319a5511e9a4a1d4559d15ed1fd6ae515fd6cd98beb0c8fd9b55c237fee7b71b303fc59156978b93ede1d11e5dd645f15ea2bb4a8e39ac31fb11a619a45c62f870447f4d6d255b5618c45f6c865f8ecd11e2ac7f73b23c6ed35b95ed42d894f450af27736ca16bae82f823df6579fe347d2d4d17c3b522aa6791e475bac83a6fb92e681de0cdaeee5c8f28fe350ac2fbb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c250 : Stage 29023 1358303188726038 → Stage 30029 1357069054915045 := jump (decode 3100000 29025 502 0x4af41edc1d93a24f96a9acaf411e54ea9696e763c5b46847948a9ce4fbb1b959b4c97067a7fb9518d53c68f23fd61d5af9fec5f00f6673140509dbf0a2f3533edd6ba8c968fe95e47b6923577bc751fc74ddadd626d219b723c58d23f66785795fb3aca133553bd2d33dd3217d925eab3aeab4523fbaee55a905a60b3204db54d858ef39fea9433d6c6ae2dda195eb76033853740b1ffa4d50237fe81c52b859d95078bac8578ca76b5b63008f70189563257af78fac5fb68b1d96b35d3b4c6ef6a9dbee519e22f933c8f5bad6aacd7b287f5223bcd6b4c5f4b6f69317c90b23fbb2645a95e1deb05f123c19530c48a8fe36e02d5a1eb98b15) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c251 : Stage 30029 1357069054915045 → Stage 31039 1355839094105831 := jump (decode 3100000 30045 497 0xd993595cd2d90eaf2ab791e00ee958f36944ec4b62f870427ddd55801c959954c8a9cafc2ae8f33d099c9ecaf8bc6c359f3baa7e2fa4bcab10bda926c217d64363d77b447a29b0ef0af2c8d5a979aa358be71ba596103ff085f2999e3fb6a6b33d0f38958a6c3774a8b3b9d796b0be57d10fdad70825ad4d0e4d732602f9deea2e62913e9ac9817c793c0fe62b87663fab32bcb5c7f487f13e51859da1d653a4a44b2ddd8ab4d13edc7e68df15e75a42958489490d34a86133d1a166959f2328be23d6d6a2f9715e99427d8be54e742fa617bc3cd885f5da0a0ec88f2b2295e47a2bd459a59dea396b58cf5ce83c188f2acd69cacaf463d33d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c252 : Stage 31039 1355839094105831 → Stage 32099 1354615310949659 := jump (decode 3100000 31049 525 0x57ec884d4c3b7725915ad2f0578cf27d4b3a647236daa3623343839091711eb17c644a3f2a273503fd4a756ba67ed5744f9ad685f5a13e38fe64d649cef5616b5ed4cad7389f6ba7e2f8efda6a6b5659ace9dead13eb2d6659729c956a78b0b712776776a9a579b45f7bcaf722bad02b2acb08f559a9b6b46b4044ed5ca6113ff2d0f376a8be2de6b5e60ad267ac1d23a8e523fcc679ed0f2d95a3f8bf4694c5f4b1aedaddcd6ed28fd95dc08f493475a7729b5ace5611356ba4cf23696a81a856f933c7fa95eac90f5159300bf45667a2a99935759d562fc3ea8abe2fa47aca562943356591ff64e549f15aca4ccaf5815e74933d0ef247ffdee6d19a7b0e760172) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c253 : Stage 32099 1354615310949659 → Stage 33091 1353286706284289 := jump (decode 3100000 32115 488 0x138d4a9611e4879c49756a85bcb1a095eea56e9ccb856bde29bde11c977af43f6297a48beedb53311e6948f5ec6ab2679759a465a15ad36aed74678be97e933d04b6c4d297ae1ee70af6b2dd9a0cf0fead6aa8d2d45677993b43c6cfe479ec54b56a18bf536533dd29de3fcc6623d1e8cf725d2fd2af6970be5ab8ec45f34eb5173535adcce7811eb30beb48143ff175645f1d172d6ddd30b6479735933d0bb4050ffca6497bd4f312fd6e305f4af30e687a30f65a4ff293e0a919fb7996ec3b8e50c93457b8efd92f4226eb74c0b846ee57a4fbb722faa96935a91e396b5b91e5d8d9bad1e29cdc18be1a5e89ff32addc67857ec25350788aca5adea578ae2fedcbb0beaf658e54eea5ea5) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c254 : Stage 33091 1353286706284289 → Stage 34213 1352107710545563 := jump (decode 3100000 33105 554 0x362d76199319d8c1e17c9d6ba11e66bf6b4515152ccf0af0746795e92c6d5c638527c62dd76e44d6593e5691e4fa31fc2d162b17c97a3f9ab42f909fd9c8ee767d3b8a2f8a2cb27aa62d44650e658d123dd56e4fa7420d665ad0ba88f7152716ad378f575ca43fab2ef3b8ff83cec15ea9b595a3ad6ec17c7f293e752f0e17d07aba5e60fed5e2e3b12cc6152fb7253a4792f4ef1127ce8a7f8d763214c0cf4bc2abe12b1a588f0bea4d2ad50b5edc8bebb72c7186b5991e3fa1fcd634abe623c6fa52bd5d4acbeae7236d89656478be73432149f497a91f5666796ab2bccf11eb295e7238b0fe3fbaf693718e95ee7458563a19e6a877b9e7389f58ff562a47eccf8cdb5a34d683f945817cd26) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c255 : Stage 34213 1352107710545563 → Stage 35419 1350839318099659 := jump (decode 3100000 34215 602 0x6d1bbd17d56962fa9feb96f677ad4e3f8ab86ac2bc2599d3a50f26b59423c2fa743dd9d6b2d3b3d1e6b11efb2f65a4bd350f52f58b99e6d3b5891ea5a18be61cf24ab1de94d6da1e769657a543c56ed179792bd8be96a19ad4cf38a3176ceb5133ab205f2b197696acd6ed816adba2b563d2bae8ceb89d5e18baadc53dd661b9fe761fce561a46d8be19a688f73bdd3099e95a43d6a3262f8fe523fa782fa56e4d36b11e9a4d58b395eac64a59d88027dcd64eb2adca7e484effd42cc48f7672ca53129a0e6ea36b6d5b8b2c77ba17d544fb8b094c9e64486d4c15e23ce5c979c933eaf0ae59499764659c72133ff58b51fd5f60dac19aad8f17ca9d700d37ad17b9b565a2f8aced21ac64f5da14eb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c256 : Stage 35419 1350839318099659 → Stage 36697 1349638762491608 := jump (decode 3100000 35421 638 0x3bd2d42f9cbd88b51bb97528beb4453529597dbac56af8d30be0b6dd9742b2a545791e749f513aa6824f23d6ec97369652be2f9aac61b148dd8968c5dd9d0a6bd594776eac933d652531e5ed69969a5c5f1c8f2c817d6d268fe6d537285a2f877a89f5711d9b5ce96b2b2dd257aaa174acef0e774d067edb48f4cdf692bc02f6b33ddef1946acdb764292bd4bac60be96ba7d9d42d3387b15e2eb729a999e1fd0735857ae6796d8587796b7a3bd51fdc6857864927dd9060bee7b23bd23d290aa47add655f4c7513eb35b585bd92a45f57bd45f4af5a353a3a53058e3fa5368aa4f9d9fe1931e6ac2d28beeb1835ce4171ba992c7a5823cab4bbed8f2b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c257 : Stage 36697 1349638762491608 → Stage 37963 1348461007342428 := jump (decode 3100000 36707 628 0x13370af61b2db1deb56317d6dca830be062fab7a68b39520be2b70e4725a1555d6a72956a23dc66b633d5ef511585f160847a4e6e3b627d59b72d4495e91dba47aee9415a46796b56b8acb065312511edecd91e578beb36d6d629a895599637226e526b9d66a947643cd2bce8f9bbb49a2ee8a889233c7fd90cbf3bcae9ede719095e766bd7616a3e46daa9a0b17645f5974b7a9535511ea056aefabbaf6e356d862b3eb232c5b9feb4e815e9ceed6b427c44687a725e408f48bf69575dc31d2bd336c57a645f2ce2f958beac529ecc457d78ae702e0c1aaeecb33ab59482fb7e35b717c69b4af711eb89657ed6ee5c25ab879864b2b5cd23c) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c258 : Stage 37963 1348461007342428 → Stage 39209 1347218462548333 := jump (decode 3100000 37965 622 0x1617d33dd336b346f91d99eb945f2b35968eec441e34e3fa41cc8f0cf366d93fd2bc1fc4d23d4b4d58cf7148be4d993bdb21e517d62c99ea2f9641b546590f71085ffa7b317df64fa69c4e08f2d83ba3f61a2fab3a579ba9637692cb6c699cbfd92bdc417dc4ad72ab4ab34fb4d21e635ed5ab9abda61a5e2f6b5133c34bb82b608beb848beaa795714c274ac8c3ab45f0aa2f8e8a54ed589a4a2f886967a2e23c8ed8af1fcacb17dc125386e9647ab0cb92ac8b63ad6acedd955a2f9692b0bfb0cf73b54d2bc8ad08e9a4164a2f9b445f76275756bda19b2c7493eac51ec4af5acd642f8459c56090cd5811ead24eea4bbac8be6d965ac09960fe45f43dc) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c259 : Stage 39209 1347218462548333 → Stage 40693 1346031678782363 := jump (decode 3100000 39215 739 0x1d3dab389615e4ef4223c9908cc6247ba54a9f9b689a96bd98df647fd4a0ce65566c88a6bdabbed86aa398be17c8ead8d655a93b23c5f6ddb1e9c21a3ec5a23cb6c6ba625e091ff85a92e93699e2facd37ccf1cbdad0f23ebd9babe5b1e8b127cb52caf014697a74591e82bd32fc59c8f5a25ebc49f1ae6ddb993d34cf2149a158c04fb9d4e356c8f1fd59851642c18cf055bc352dccf08b6caf0af33726ac5ae9c3da0cd56b28799220ca4ce3bd1ab6cba1c5aea6ac162f9a1b922f8fe5ef57600e98a19eaae2545f2f7ed1ff6538fe47f333dc88f232d203f8beb5ad07f0883721595e8092a68791fcab4ab19e916e56eb36b55c4aeae67d381b589a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c260 : Stage 40693 1346031678782363 → Stage 42019 1344870028648105 := jump (decode 3100000 40695 662 0x11cea10feb22fbb5ab12ccead067a356a9b97ee32f17dd572c5f1dea605583fb96993b3b36e4cec9f34e6e841647950beac6969623ca93726a0c4d666a47bb133d23dc58cb17c2ccaf75256e39a9e6c46a0576375a9f8aa756e56932581fccf762f8be6b3996eb34c2ccf45791a58921a5fa58ad58be47ac4c5ad502bdc6eed057ed648ef0692d47b4209668e2fccb5105fd9654253ad1a3f813fb19d5ba72282bd47fba17ccf76ac47a524af42f6bda635a5e1714cada4ee2ce7fab261dc08ed56218ea38594c6b7277ae633df6ad17ca965da04fa181a57b86aceb0db447623d665bde9857a529acda0cf62f48793e95ba9ecaf11e9be3a17f0f5dc21debdaacd447a2fa9d65) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c261 : Stage 42019 1344870028648105 → Stage 43487 1343749492399217 := jump (decode 3100000 42021 733 0xb337452f4eb067241a967d999e17ddac23d2d56333bc2a54e119e975d5a936a376a8bfb50beba47a29a891e3fa4b80beaec2f85f2ec9fdbbb7bd5dec532b2e715e1a17dd991eab353087434eb56d5bac91ed9cef4c9f32bd2aec3e92e869ea08be67b4c9eb31fd000b17d22d56f36abe1ccdab277855ac625e1a5b2647598e67b6691e863c2d96ac9d31e96bae8c9725a5ec5a597fb7169d23d5d5e32a1fcd5653a15eadabd95808f98e48f0ad0aed585ac36b4d46ac45fa99e2f854d612e56b89907faced63de5bb570ab5cd57de6cba50afb444f85a5790a2caf4edd3090d2e23717c05517e23c776cdc9edb2bb50bee1adb29cad289a33) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c262 : Stage 43487 1343749492399217 → Stage 45061 1342500056142436 := jump (decode 3100000 43497 782 0x3bcaa5e2fa57b98a75124e2f7a593ed8678d70aaad25795a57ec77993fceac019d56d1651d54e7291eb4d675a558891ee5ad7b493e58a7736d4b0baca24552b36b2d27dbcdea85550987a3c702facbb4402fcde5bdea9e4eb6a517c57a54834e17d5ec7668fe69a3e20d597da156a7fa5e743ad2aa1e06c520c33d14d717ce5a35cf2d4cb0aac98f512bdd3b7699666a8ec56c262cf6a30bee4797b56b00b4dc533d529053f22f8ef4a023cbb1ab8c3e3c517dcd92ecc93e620beb5656aec0b46395055e6756d6ce9ce5d4b979caaf8ee33c311ad2a748dc5f4c789cb31d662bc4c457576c5114d59b4077a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c263 : Stage 45061 1342500056142436 → Stage 46703 1341370229507752 := jump (decode 3100000 45075 814 0x6ab097b9a511ea1fb5165db5c47f20e6dbc8d649fea5a64b70beac5f5ecb8109beceae774067ae670b16559a2ea0824fbb15b84cf2bdc4add345f22f9a73dee3a7e67a65ef29fe83bc22ae492a684d752e9771fc9ec1512d949fd8951d9d21e6194688f55def5b27d5bf6b33a578e07f5ac4d0be4405f4d2172ed0ab6d6b1d186c42f81ac21eb18a9a3fab1dd62fb96684a28d642af7b54a985374e591aacd3a2bc15843f91eb711ee96ecad1a46e204e47a9ef42d56e2bd467866447a52bd452f298018f55ec5f37275bddda9fe77a9681887f59c164dc9e9983aced7b2c5658eab4af308b49f2909294930beb0cf4c0cf37) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c264 : Stage 46703 1341370229507752 → Stage 48449 1340301926385163 := jump (decode 3100000 46721 864 0x3748e7a5eb36ad191b33691fd517f6964f9532ba6d8d358d749e8b79659a47a62cd20d6b92b62879517d76a32b0b6d04c913ea8088ac253fc2a4a17c2ce58e3a47aa3bab17d29c1635a1e2125c759233d64f875ac5f584ab1a9a2fba326f956a93e76b21137532565cefb4917acf62f8b88698fee8a609f5c8f5ca53c3b352a72a9f88af247ac6c2faba67599e191ac953bd2d40a2fa5f9b82f6564b8af5a6ad63433b2bc2be8d1bac3deb5b5e9354bd1aa35aca2148f56d8b674117b56d696869bde90f156e052a99de2faac5f43bdce5963919eb56b02fa16b954d2b55ed06e7a87f4cf5a64af711ebb674678b33d313bb7616b256247bde53d4628df5a736) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c265 : Stage 48449 1340301926385163 → Stage 50153 1339211987397127 := jump (decode 3100000 48461 846 0x19e23dfb67d0be6a4faf6a2f8598efd971d2bd7b2e2f8c6b5d5823bc5f3247b94f4956b39843d0bb32dc9b02b96addda94b17c5a4e72bdca6844f85f02fae562fed25f0f2bd6b8fe11e2f9345aaae5abe4d2333c9566b0be95e3aeb56f74135bb0db9a994d59fb70a479b59274bce85fd8abb2c6262fa4598497a25ee470b4b878e5958c86b59b4a3fadcdd4b7258716298e359fea32a4af2bddbb0e76d1019e91f5975e85f1c3d294b572dba475571fccbd8e417d56e491d7b123ca3131febb93fc8f2bdc686f92b2dd25ee527c31de9dad3fc93ff66d4ccaeb584b5dd72db488f2b22b15040e5c8f4cdda59d3015e5a23d12bc4af17d4485fdab17cdd6159982bcad1597155f4cf0bf2e) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c266 : Stage 50153 1339211987397127 → Stage 51973 1338170003048243 := jump (decode 3100000 50157 908 0xed664afd968beb25eb25e26e385456f11a65cbda196a7b351fca629ceacaf14f4d4456284c9a988d4525d27caf6695a8253fc5f17c95e133d6b53fc07799eedd3308f1fd726255914957bbd88fd992bc5cdadd633d0aa124d27b730971533b29aa5ab3b4c47ed76ed6e9cea59de54bcc531ccdc61eb453a6aa4ff17d4b6635e7512731ee4a964e774f3dac92bf6eb2717db49817c4f99ea5a67badc5f2eb4ad62fb488fecf85f52667923d2fb757bc042f9a5eb33c56156365992a6b2d19c5f2bd0cf5ab52d5434d36dc57c9e945f23c36f5a2f6fd533c4223c917ceb591a3e6e9afda92f763bc2f9760bd87317ce847a923d0cb45a82f8aeb75da15e5079623d52cd50d356e4c9f54ac25f96b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c267 : Stage 51973 1338170003048243 → Stage 53887 1337055264227029 := jump (decode 3100000 51975 956 0x1b4bf33d695c5791c97970ac81fdcd9adb1c71ab23d340123dd6eed16ba77b8d651cfd8596d5c5f10abdae44a91e762f9a557699d5bc505f45f1fc85112fd9a523cef2595e423d5f1a76b52a45d2d11fd4eb56e15e96b16ea463d06f93e4c7a5423b2e913e5d1462591eaf86ecb0ef439e59e1d1238d760c8162fa8bade4f2752b78b626175c4f9625e8a8af1d0ca1d4cf0ef454b053ddba3aac1fd54bd37527db5ad4c91636c5ded45a0c95ed8323cd6b13e22982d35612bdbd394e88fa5e2f9d535d502e3fb6478960a948f1b0ad2496878af10aa4ad75117d3bad095694a1a66aed727dddaae45aab2091e2ea169) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c268 : Stage 53887 1337055264227029 → Stage 55871 1335952061302126 := jump (decode 3100000 53889 991 0xdf11e34bf6e537c72bdd003bcc82dcc8d2d5ec212b41fcf793e77b8e4c99e69c5c3b288f53765bb919789fd99e4ef50b361842e2d24a7965b5921754df73492a579a95ad33762fb06b1672bc525c08b7262bd04fd9e1647ae928be64bbaee815f2799e691dac58ee3422e11e9a27cca4796424a35915a58dc8afdade05b6679d44e2b92edd73235ed70cc8f5dda97a2b10fea791fb5521a9c30d647f11ee950c723c8f392a22d52c2c57ac7f57517caa56947f1aaed4c003fed68ad2678e993c15acc4af5c8f562bc6ee5b1c47ac3963bca0a771de22fad6c9b0778663d65a574af5fd59b45f2eadcb5db6bb6c96e5afdb9dd41b53d745f59558cdd) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c269 : Stage 55871 1335952061302126 → Stage 57793 1334900103441104 := jump (decode 3100000 55887 953 0x34150aeb049627c33c579706c45f4d945f34a5893cccf12d1ddaf067d943b64bcae58aa4f6cec5f76d85f2e2bc1fce4acff52bdd3d17c8978be134af447bb117ca5def119e1157cdabdac6ad7aaa72479d4c92b9b56758368f317cd72d3b15e9945f208d5485f40da7a74fdaecb6f6d13fb557153d2b0f62e7ac02dd23a5e615fb32e9088afd92cada96346b333b2929f93756f148b495555dc89f5313bbbec08f9bf68be46374988f40e12e754ad458ac447bb172692bcb5d5a05710951425ed650b2c55dacc63d08f45f73647aad4ebcbcd95c77a5355925a36b31dd5b1eea99fb3a88adce212a671feba8be484cf36b7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c270 : Stage 57793 1334900103441104 → Stage 59809 1333843183260133 := jump (decode 3100000 57801 1004 0x5b247a356b8e11776699a2a212387da497a8ef6d6b35759b96609760df54768796748f5daa23c7b2d1fd4cf12e217d448f419b84bcb55cc819e2fa2966c67b9123ce33e6f5cdd196c55decad0b622f887a2fd6ae528e1bb08667ad6edac57a4addd342857b92f172bca8e5515eed94d4cfdb8ef5a6a595e9fea02fabb370f788f2854c67ef697973499ad7123ca7e5de9b1a1e49ba44639d447f12d7396a2fa0a6e8c63bdd98be48fd8ab9dceab95e6cd54e496d690c7ad59a19586b05592b1b5cd56347f62a8feaa0aec76a7aea3ab108b5a769de93150dba5ad58334013e6a88feaf69169231c679a4288f3a6a23d2947f) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c271 : Stage 59809 1333843183260133 → Stage 62297 1332824212424952 := jump (decode 3100000 59831 1233 0x53d868d657a7553719e73eccafae2f897ea8f3bf62fac4bc5f42f9647a91e19e991badebded406678a0a1563739d27c6c7f5abb264795ee523bcb4afda857edc4b3accd4d918bdf670e2b2c2ad5e22a827d09fa0ed1b49ac905cdd640cac23d6867a6b65a6bd88692bcd684ff3718d497a9a9f57a33c87acc6c2bd4cf505f2c791ee61ec6ac52d30b5b1587fdab22fada23c2762f906cad6a8f277bd6175a0495eb73a64ef2bc0feb406b29af00b96ac1b731e6bb416eb4c83a95caf24c5e579627dcd68a1deb3399e47f7660e8ca56ade348e6cd28d6e33c33c6f644523c44b43c2f9c3facdd2479955b1e2fb972d6c9aa995bcaf55291a72c561043d2bd52db22f91ed9162ce96e35) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c272 : Stage 62297 1332824212424952 → Stage 64609 1331812926970489 := jump (decode 3100000 62297 1156 0x7448a429cd671c8790612535b17b50558bea82fa35167417c33c59adb5e5acc58f49acd5a64ef36acc2fb8bd1fb36aa86793e27b50fe7fa6b4533ed51fc4cf2664ec8578ef191fb6d69426ea2f85305abbabab49de65ba536914395d7b55ec8d6e5c2b6dd0abdab315aa6c9ecc6cdbaecb2b6847b96a609deeeab4d12ca48af34d5e87738d5644c50b74a5562fcd50f365bcdcd88c1d6f5d84bc8f1d55a66798e7da257b53b01a348f71554aa5e19e13965dd29b0bfb5ef15e97ac6e2f9bbdb8a7b575943cf6703fed670cab23f62a94b4cf49ab6911e51fcd6ba23cccf2bc567a5d963bb76b8cf2bcd0c843523eb2892f667a653306b8d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c273 : Stage 64609 1331812926970489 → Stage 66949 1330762786411033 := jump (decode 3100000 64611 1169 0x6c0bf5556a92eba30a62faed46e751b9e69399e9a995e46783aec54124cfd8d6a9697b22ad7a7e57ad692be4f19eaae59b776ee5791e4d6e1adeba2ed968cb348b46257a8926796653060c8f49b55875dd5d11e0adb4c17d442bd17d6aaa4a67a93e1c51256423c2f958be15fb45f64f3abd72bdc9c1314eb8c15149f5ba5ad63961c8769c5f595cb95eda33ccf435bd23f655614cef2ce9189f54daaa8d42c776ab59ec2f81ed708f725917d26ab311e7225e2ab0be4d76ce77b2b17c26599b2cc233b286a643f983b143d64790fea9b9ceb08fd9de15923f633dd252d5bdc8e9ab82f82ae15c348a436dcd8af759be3b1668be73d7b43faaee325781c) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c274 : Stage 66949 1330762786411033 → Stage 69481 1329715544613245 := jump (decode 3100000 66957 1262 0x95d4d55d611ad0641959db8b3492a707f495e2aa368d22fad476a5b4bc6a4684db48f5dd094c7b4948d48e6ec91edecef5276bc5bcafa24a8cf19223dc97717c473827f90f6b14cb149319e4a8c88f35bbd8bea522f9686b76eab291cc48f5572a6eed461123d73847ac752742bd6d3b685fd84aa2d719e5a12e44af4d6d5a2c1dd28cf23c8c31a2c9db47f4ef2d4949da052b811becad1a43ca31b7b4af157b3b5618cd18be950d33f6e8ef423233dc15c4b36e94cf1d1ac7f05f28a7a89ad054b76ac8bea2e889a88d0be535cc8bead8a7b8b991ed9dd5ce759ec2fb945798f2373) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c275 : Stage 69481 1329715544613245 → Stage 72167 1328738983333995 := jump (decode 3100000 69489 1339 0x54bce68751a6aac5f2dcabe4284333c8ef54887a2375c352fd95e27ddc8ff297a3e85f756f4df45f33ab6d65a315c7f7252ad2b4a6daeee0d0baacd527c029a12f256ec234bd6575ec775d1b91fb14d533bd18abed5a769db0a68bed9642dea655757ec0af591aa778d67d91e579a835ac578eba36b3a8be9a8289bb417d3556890b508cf0c7ac8f22ec93bd5d4a19ac5f4eaa708f5599edaa12da47ec8fe46d6648f4d9a7b39b62f9febb82fb9addaa67aa34d72424799c1d5a648cf038cef127dcc78a53b4bc3f88f4eb9ac779a7b5aa2bcab5dbd8cf4aec99e8cf314923bc9b92e42f8edcdf09f6f65ba250feeca84851b3bdd35e0a5492aeccb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c276 : Stage 72167 1328738983333995 → Stage 74843 1327802934291003 := jump (decode 3100000 72167 1338 0x286f97b399e74645f47b2ddac6e8df93d6dcf5b1da82eb08fea6c3f91eb5773b895845b5ba597e4b47a4cf4af2c84d6dae5d0be5d5d2223b4157aeba39d017c47df67285ca3cc5f099e6799ea7b61fc2f8977bca8be411ed7b9d3b586688f71ceb34e47923267cde22bd562faed5106bb39c67b8c476930a9152d4e992cc591e8d588af8be67c9eabd9cb960435c5d952bca8929dee19af608f1646b1a6aad76e5217d04ed2bd27d31925884918691b58958ad305dc29aa96b9eab2ee4784cf454936d560b5634af2d5d3599e824775ed5645f52ded87f48f3bdb19e5ba4427d49a3d2bcea2e82bbad23c8e7b85a75117d63958773d32b45f76d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c277 : Stage 74843 1327802934291003 → Stage 77731 1326795109085250 := jump (decode 3100000 74855 1438 0xe791e9713ad6a04d94f6c22c8bee10f1bb5d1223d562d50566752f43d17453bb0be0bfb2e33bc2ca4bd6fb21da5e3fba43c89245f16e5bcf69b5024f50fda5e67aa1621aa462d011fb214bbb715e91e3bcc8b40af5454a23517d11ee3a754062bdda402d0af0666eda457845f29327985b5b0c4c4ef395a8562fa8cbf1fcaf5cc96d31e97ec5ce2e11b985f45bd6e88f45785bb24d15f27815d58b74123223c743b3267a2251ade9523ea47dad0fe60cf705ad547f52e8da3facca67856b144b2863c5a2ed682a19ccb2c0b72eaa86c16988ff2adc273d61ac4bc7234af54ea697a9ef4af4ceca915719e85) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c278 : Stage 77731 1326795109085250 → Stage 80747 1325802001880774 := jump (decode 3100000 77741 1503 0x2aa9ae24292bcc55964f85f517877895eb8fe89b345da3f9ad5d749d43b5e0a5ce546ec13aaa38dad6e6492d4cd87648d11d411e77ba4efb45bcc3d863dd19ea717db5d6245f49d486a0b27f6d786579905f4ab74eb1f6b8e22081ccf17c4546343d6d17c57aaa05f509f17e4e96a5a58ef58549699eb2139c68657a85af6aad2bd4c354d9ceb2b56d45a4f8ba88c91d2bcacbec5f17cd677a5797e54fc15e73d1f17b27437b5a870b4858be6acc4b1feedc145f5d5dad1451ad0be6f9d17ccd56cee6d589f596b94d93a9a4f8d688a538e0b4b9bce9d85f23c57bb0cf73b587f33c257a3aac257accb58fee2ac40ad4bc53a18f185bb2c4af3) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c279 : Stage 80747 1325802001880774 → Stage 83921 1324841001378683 := jump (decode 3100000 80747 1587 0x2417d02feca8ec3aa305c3bcaf512ec699ca772987362d23d09bfb053edaf13e87698168af33375c9f0a88c8f6d25fb76455f7b34c48a1b42564af2dd93c1698fe395ee1588be775edd66ada13eda3b2d7590566c8da62c5fa85a678bb5a0e667873adcc70dcca5edb2e2dea17db267a553648be04ff33dc815ea13e3b75013eb49b6e6787696adb2b729d9c5a325c2f956abb45a47a693cb8af0bee9d5a35842aa6814682a87ad5317c54c542558ab18be1b252f50f306676c5116392f2259a307257d9abb6ab47cba442f8992c9550825eb8ed6e119ebba12ce495fb4505d4bd4acab57) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c280 : Stage 83921 1324841001378683 → Stage 87013 1323864146847799 := jump (decode 3100000 83931 1541 0x4cdf4a8631dfb47bcca1e19e9cc5799976d2e77944c8f373caf092c8b410a92572db96910f52d1dc23d0be02697aad9b08216cd43d65d2b45f19b5a9526d9da6e37d56254e9158ba9b8556add32ca7bd2390be2bd2962eb70fe19e67858ad420013eb942bc8223d29bd896c6ebb35485f344ee67edca91e715e1de5a32a5eabac447ab760479a20669792e70cf51d9b05ef2aaee2f9be684bd0be94e6ceded2c84af30999eecaaba659d2670b6e6677931ddbec911debb15e66ce544348ee4b9702b74d5cad8beaa18451598be92f23d17d07b561c236251ed676691a9cef23f61dfb4d1daa) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c281 : Stage 87013 1323864146847799 → Stage 90511 1323005295269080 := jump (decode 3100000 87035 1738 0x595e111637da1e0c7f4ac91e1d42faba91e4c2ed6ec8d595e569a85f0cf44123f62fa57515775ab56663d28cf16ea4c32caf28ec8be54456b10f34e04a2bc83f9940ff6d1a417cdc523ca40e956a8beb2a111e9c8db41c38be919ea468166782fed29a0feaad627c574bd28699e32bc6e7a69ec159aa64c9b1ae778415d9b372a4b6acaba36734c9f582b0a7fec86e4cf7a5ea779a2b78b5fb17d3096eb57672698ced669059619aa4bcec57b685f1d15e8cd8a7547f117cad34c5f562fa62d7296c72822fc3bf66799cc17d2c657ba0311eb17c8f134df4a479d685b0be3996ea5ba1a2a3fab691e3a4fb43522ae87632bdb82dd9) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c282 : Stage 90511 1323005295269080 → Stage 93911 1322047489502987 := jump (decode 3100000 90521 1695 0x396d8be7264d9694f664b50b564af2bacc17ddd6f34538524785f23d237db4060a3bc67bb543554e2ab00beed619e9a88ae51b50beb9a986ea9253b3bcadd3995c12cce2f8a4514306ed5bd9dc17d046786157658beaf6b9834d3fc2d65c899e5514c7ba6677735cf245166872e2fb84653b56d1d2bc57a8b5b658b4e621c67ecaf358bdb644d6d473ae6186b364467bb17c119eb4b8b54247a3fd0788a76d2dcb8c705f41847863936011eab2ca4825eb55d823d5c4db5ba349ccf510e4786589a2db59bd9817cd6b9a4601caa32b2bc4a8c4978be962e1b80be82fab52f08be11e6a82) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c283 : Stage 93911 1322047489502987 → Stage 97523 1321213855799744 := jump (decode 3100000 93935 1794 0x7554a42b27f9b6af6ba886a81d886c77823a42978150d72d4c84bed5d0f26f8cd962db755bd61ef76a9c5f48be5b94a252bdc8ccb1ee5770d1fd33f650be9c25c3556a8a33c3499e253db6a2a4ee76ab4c27f6ad63933a9082fa2f69ec76c5565251b45f523dd2a0ec7b2bdda75000b5ba2ea20ba00b552ab29a17dd5699e4e17d63d23d2d9992d3ad0f3417eb0a4efda28ba4a585867adb572bc2fed1baa2bc9deb9121513668478a3247ae5098d368df26191fd448bf5d124a5795eb14424da64785786c93d92ccf5888be676b4af5d7212fd829ef32722f95417e72) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c284 : Stage 97523 1321213855799744 → Stage 101293 1320322493985630 := jump (decode 3100000 97545 1874 0x217cd15e67599de7648c7367354ed3696ae6ac39748c8be5a702c8f44fa5bd87bd63cbb5058c629a702f9761d35a1d56b1e16652e2eb01ad52847a0af422aed550e53026cd4c856651fd73d76e5167bc432aea617d2614e0a1deb129c66ab14e2f9112acc94896b199ea5ad26da899ef7a74cd23d5290aa24793a97aa5d62f966b823c2c351be19e5d5730ec5545acc9f512f783faeb417c152d2317d404cb4af7133c72122fedd69b454cd57b288f4a6d72c9b8365a9293b05f3b27c97a2a5ab661c562b1fca68950bec7961fccf548b68be5edda92bd74ab35a0155d8b9550d17c2) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c285 : Stage 101293 1320322493985630 → Stage 105167 1319401094004543 := jump (decode 3100000 101321 1923 0xb7a171dee432dc4101fcfb76ccea6c63a596e6ec24eaa6c729b19e42fed41bb1655cdd0762f9d56e2aa3844e32c9b91ac6c2861b7b76625c979c6ca92ac81344bd42fadc6ddef0be2f8bacd4af29d985c750ec0344135976b56ba9964fa52f5d623c25e37195e065148f36ec130cf5b0ae8cd8aba579adb457a678d4ab6342fa9b13e56dece22b9b22de8fb3a92cb5a4dae492bc754d892fc944cf269717d099eade99eb08559d9051c38be30be9c1ba155cecb15e9728be96f6e1be575645f55691ebad168b463b145f63d3450635366e6a9611568b7d8ef254067822faa) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c286 : Stage 105167 1319401094004543 → Stage 109363 1318530247136898 := jump (decode 3100000 105171 2096 0x50af2a47b0395e779a9298be1d730750c21d316b16c9067a2bc999bed14555a9ccf385130ed0b83710cf4466fa319de09b9b66798be9b5b8d29ad443d60beb34b19ea5e33d09219ea1482da6d60ef23c47a47a5339272dd8ad5672878fe0ecae4c793e58979a94ab17d137b2bd8d6c8f332e76d6cc84561edc629ae2f99fb11edd27ca56643fb646a9cf55865b9baa3019ee6f93b708f5c9f05745f144af2dcdbaacac961328cf05525a842447a495c5fd80aa931e894dccf1aea276eb734ec2fb655b7476bdbb9d51165d727f64c779a412f3bc4919e30cee9ecdbaeb35a4b14e7bb014b1b746679b6dd) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c287 : Stage 109363 1318530247136898 → Stage 113761 1317654734166164 := jump (decode 3100000 109377 2192 0x12bcedbb56b6da02925cf55c54a32d1cd33473d48f0266d72852a182b4e595cd2123c36e7da0e858c16bd386787f533c359686e67b9aca2d4af14bdb69242fa67a1b339a70e5794c3ed0bfbd889f0e462d97d89124af5772d22f984f6d8e9b103480a2c5ecefd9749165c6f80ac1b63d2c26ba2a85f51de11fb39947f1250bf265625cd2a2b49f63ccf499e684ac0af702fa093214bbda316542fb1e4c647ec31ea2d3463add17c23a1eb6d6e17dddaf5327d592eeb91b35a688c67a33c86d4696c17cdaf1dd9c91761562632734a1386517d1417645d420556f4c) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c288 : Stage 113761 1317654734166164 → Stage 118463 1316801764680842 := jump (decode 3100000 113775 2344 0x1d8b563d1aa2fb91fb4a8c9f0419e8a52ce2eaaac8f22f85f58cef242d651de2f6817cc78a3913e02d5915547404af6d121636ba31b6320a17d3419eb9404f608f417c560533d24a624fa258cf04d56f15188aa05f42c564d4c46aaea244ea657da93209f376375add6bb47785f160e431db8ef09a513e5a717dd6e46ecc50aa837cd89256ea55ba5a686b223d6c4752700511e97ba95e305f0ad47f08b419e845d6999b6e0a08558966f9223bb431cd552cef74bc9d6ac491e68949ccf5cd48f22d3ae983a15942d8d0d2c8c5f256e5598491b6e364a47917d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c289 : Stage 118463 1316801764680842 → Stage 123499 1315931678627502 := jump (decode 3100000 118491 2504 0x10fe359a2077535327b1033bd7691e82f999a4d9dacb8d447835b25b754cf327c12a177b5db995a659ab1c58be52878533f663d2a08689840cf3982bd415b58e8d5d85d85f3b17d3120c96eac62bd3d90ceaab2893157b494b51b6c817c17cd611eb203bd42fa51d1a6940be570284bceab2c79a22f84f82bc5933d4b4467ab2995ea99e8ed2c1d40c7895e99e17d2525eedc5f76db3aafb110d2b0994d68e227c4f9c5a9917d548a5d28b38479a457517cc6e31e30479823c677a817d4bd767356d69d49f1724e99412760576522b011e99e8be117d02c25df62add15baa05bb5668b) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c290 : Stage 123499 1315931678627502 → Stage 128461 1315117658265823 := jump (decode 3100000 123501 2480 0x243faae5a4798dacd63bcd42c751241c5f268fe7582f9da9c1001b25e87355985d4763eddbb744cdaeb4af722fa3f95569dda94e5aac2fc590905885f2bc5ba2b19ced98fd9dc2bf69067026a8cad2b7a65319b4992bc67ab9815e481db25ed8b51a679691d143556922f8c7b88f52a4ee42b1dc18902ce4394aa7695ebd985f35c5f095e74cef5b33c62ccf22d660466a54cf13e8917d4ef322e2a21b54dae4f9652329a479ad27ccf7b136a67988f5a623d331de73edd890a429b6d92cc62adcd6382ba8c1ac64792f463cd52bca5e8d66a90593d8be958e2595819ea13e16b16549ab31b1fc9688f48) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c291 : Stage 128461 1315117658265823 → Stage 134053 1314290907587622 := jump (decode 3100000 128465 2794 0x5496930b57372b85f3ed3bc6115316e565d3aa047b6aa85f4425eb1bb667b0817ca55da69d2a9de172d8a26d52b65b533c67a2f83815769bb8a897a123d5db10ba56e095fb2a32ad8fe30519e202bd64a04444e7354af1a70d522fa2ee0e6c227688f56e65ba2f99ea2fad5485f33c535aae942b240ed17cd00903b94dd4a4f8b17d51223d16ab317d6028bead4eaa6c296c2a26cadb5d955c557339c12a8d884ab397146790d4a20867976ae6c33aae613ee5d23b546123dd571aba8be25dc280a6b6d8b5d8beb0be2bd5c86dad7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c292 : Stage 134053 1314290907587622 → Stage 139439 1313443695833103 := jump (decode 3100000 134057 2691 0x4fae47f3d85f2ab6a075506b7113bc12aba70cf0b247796811e4fa9c154d49417c47baa4fa8052c8abb58bee150d2a5408156923f65522eab54ac760a0922f815c021c9f215c3f851d5550ea52596e15c10af576451048fdb6a2748a50123d1fc6991e136c8d8ee2fa6933bc5f42fa2f88a3a17c98af42bcad15b167b217c522ce262a3f8ef355daac5f1c4caf51fd749167447ec594af54e0958beb9aa498beba8243708ad2bf694342b0764533c4bc884b095205f5985b50be3a2fa0cf22f950e5d2f2872b4ec28e5f951536eea) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c293 : Stage 139439 1313443695833103 → Stage 145459 1312655813469034 := jump (decode 3100000 139455 3002 0x1b175bc2423c486414d4d8cf45f88dad2e093758542d6d16ac808e8cf20615572979885fda2679bdec4d32bc17d34a867a33c695172b9999e8ac50ccddb0bed91e60c5f3826c2e558864af5468e4d3447ec19e92e533c6919d9edb0e0a8c617c877a330d48f745f552d625b0db1685c17598a615fb133d1da5abb32a8b02b74ed5cb8a778a2cb06eea6d8d913e8ef2acbd9446ca229cdec7d8d1a2f95d41538f61db745f5da4f98cf4ea3621e999e6d2ae74398febb5ab3bc3b50194bf68be211e88f4997542e66257a393ec0208f36d286d1840ac67a678a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c294 : Stage 145459 1312655813469034 → Stage 151379 1311884458001477 := jump (decode 3100000 145469 2955 0x2bc527cded50be0776429d6164e632b23c5f7396bd85643fbb595595a67a12f26adca751a25e2f8e95ee62db7d8c0d17d0be21c4bcc1267ed2b5158d33d726a2b2d3ab00be15b4a2bdc9d66c2bf6e49b962f845f134f604eda77b6d367b19e92bd0cad8af2c113eaea715e87b526ca393416a6da83bf6ee350ec5fdaeb2776b48f2123c54457619ee1f6ac5f3a41de17cad23d5a8ab1518ed17d223ec17c9788d6eb4e8647600eaaec81da0ab33cab0bbb6515d172006478bfb0ef07f4da49804e6822ba549d17c3a68be20b651c6eb48ccdf64da5fb1ecda2ccc99de0cf226517d70cf75b55) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c295 : Stage 151379 1311884458001477 → Stage 157933 1311131183795274 := jump (decode 3100000 151379 3277 0x2678678544abaa7123d0a22289f559ec4ab2c9171c6a2f84d5228ad12a22546d3a2745f7d91b88f696754c484fbacc9f4958471a1f6e845f0ab62b0dd53a26d112f0afda2f946b691e82f93e512f758b36d8e45ec36897ab10e65d99e49f43c985f6c60be34b685f549b3369667a56d1702f88dccf2bc6d924c33b9a4a2e81ff61a2bcc5d756d8dd94352a06956d4e73acc46f6ed4e91fb29ba1eab349f51ab2423d2959ce8af332e4f95ab4a8e166294646b7d98ae95ee54d25e8cf16935833d44ba4bd2b273937d850ab6c9a2f96b8a5e666578d235a257a999e9deab63bc592b7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c296 : Stage 157933 1311131183795274 → Stage 164839 1310361221570452 := jump (decode 3100000 157949 3445 0x152f23d3076d6c9395caac99ee14832a4af71b70aac2978b15dcc1817dd5d69c8f08356dbb5c1d4dba578ec2bc6d12f2bd75910cf25c8ca719c9f15d1de9dd9267a628a8cf56d4da6da214af5b9cd40fe4cf76a777647abd99923d6d73396e1bb4678f7bd82f90fd892b5da84ba9298ea8b6c1cc2936ed9154a92fdb8d66ec67ba267a0d23ddc9673bbb64e25e4573b4e7529d131fd1fd55ad43c522a87b73165a1a2caeb5623c5d06a9533d122faa1e14af50eac4cf72b37250588aa02b299e27dd3755daecb5b569b2db4ad4d90eca893119e0ef5ab233ccaad563246e9bb6966688f131) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c297 : Stage 164839 1310361221570452 → Stage 171757 1309603406168570 := jump (decode 3100000 164879 3439 0x2ed2085776991e533cb8be99fb49752b52bc85a85533d26ec567356a56562dab046d7736c50caf74978c0ab27705717db55558ecce91e933c8eccf308f47b763fa805723ed09dfb454a927c8934ac2f9cb42f976eb067a2d561491cb44af4aa467a1a823d2c95e45f2a7174e97a74e5a88f16376208b53b329454ee5553947da269b58ee1332f615e73889f1552355ab8ea087f2911ea1cda92c956b8bee44b9d9676bda70cd891e47f545f4f644bc8f3edd8d1de1a83a19e09f366e960d56c25d2bbb0523c52a87bb6cb4cd5b2ed90751b12d4156a23ca47bb419a6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c298 : Stage 171757 1309603406168570 → Stage 179581 1308842911591318 := jump (decode 3100000 171761 3910 0x14d5490e0664798be8993260ffb564c922cc9b54acaba94af255a744867a0a9457771d534dda6743f8d2215e942497b23165d64ecd2291e915ee0a3fed3a8fb30cf56b80324ae5b4a6b457edb29346ee635b4b9cae943f95eb6caf2b7467a072c40e77ec9d516e71453776717ca0bbb36d5aadc9b8b9c985da556e0cfd8fee4ceb299ee68a1c02aca4618ed9f6858693522fbad5a2dabb911fce844a3ba84d5da9892176dcb4c70fe569282f8c1710802bd5dbb9448f4af2678217caea578486aa7543f6928b40be105223c08f6e67910cf) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c299 : Stage 179581 1308842911591318 → Stage 187793 1308113806871868 := jump (decode 3100000 179591 4101 0x13baac768dd87368b85d0fe2732948aee2e48943bd33d73b1860578ef494e4d267a77d99ee14175cc960e2feca688847ecdd22d6c9528c6a45782a54a4656e9b0464ae0517523ab19e327690ca6953ba57aa69742297dac4c33c9b51fd7199eaa2faeab38729b77676282fa22fa554ed7456993d95488c8ac5f4579db9447bb0bb9d40b6203562bc7519e8a43f95e524ad2dd887f75c5f0aa19249db5d0beb8beb15bb53ed1fd33d733d80af52bc7f75774af39dae971cba9ceb4b1b70d4af33c68e3fae6233cdb553d92e8d50e667ba151b3673512) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c300 : Stage 187793 1308113806871868 → Stage 196307 1307369460117770 := jump (decode 3100000 187821 4243 0x5cd99284af572bceda45033d15a47f23d185f2b736c55a68b348d4b88febb1562a8fe2a47a8d333d17cbb2d82fa90fe15e223c5f327257735aab28678a941a8a685229af6a17c47470e9751fd546055949a05ec5f44ccf115e2f833cd33c2479aa5b27b49d6e5df683272a5ec915d0f4ba770328a9716c5d7b5494b4cf11eb9a503a1906f60815e322bc56d5a9b29d52e2fb71de564e8a576e566b230d9c6adb54341a90125b91e4857954cf5d914d75c1b253b6ba17d33cee88f16da254a8511e867795d6955afbd994b4c80eb6acc933c916d238b5) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c301 : Stage 196307 1307369460117770 → Stage 205559 1306647939894467 := jump (decode 3100000 196329 4615 0x15aca74b6ab9058db4c5729b1ca7b3838699e24dd299e2e77ec8da8ad4ccf0b2a8ae9917dc905f72ef68ef54cbb90cf132bdd77b56adca6eeac09d5332b6db4d969ac7f75b8b3da0126517c87208caaed5c933c1185aee508948ad5c8f11eb5d36467edca642ba1867a478d3bcb9d894e67a29d9b223d6897255c56934da88fd999eacb8f6ec8f4a91bb21dc8af2b3ed31deda67a88aa542ec8bab119e19e554cf56edb3b14579b19eb974ce07f0a6c8bad044d6a3b56d433cb75208f5ba508eccea85c6b2e9bb212eece1fd05bac5f4777b519fb731492cdaae9c57a375) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c302 : Stage 205559 1306647939894467 → Stage 214373 1305955464582538 := jump (decode 3100000 205587 4393 0x3695e9dea48cf127b11348679a3aded1d6a68165b9a2d1566e914cf5d492d95735b52dc2f932251745f74c5267ae65d6c33ce402b8667b9c4cf4545f5daddb6e7b2e6617cb7270ef35c19e54c99aa5d91e5dcbbb31deecc754e57b6abb55619fb548f59a6bb075c06792bd0a3368919a4691e8b852bce17d128a9dfb174a09a52e99e54d74b6d1dfb6c58ba75747317cad45f584cf119e23c51bae19e5aaa51a8c17d19e91ea6caaeb4084354ec683bcaeea9551465d87f5bded586678b0da995566e6783a765692bc02175aa492c2fa491b23d1b699e90ab73bcd33d4cf19548dba) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c303 : Stage 214373 1305955464582538 → Stage 224491 1305276544444290 := jump (decode 3100000 214379 5056 0x114cf4aea5d8aab719e3fabaca95ce0cf2a4708f0ef0beee50fe8cd02f91e6794909a04af576dd17d14299e4af2b2717c19e3fa7d8b117d4af6cd5711ccf0febaa67786ddbd94e52ed447aa5dd06a8a552d3bc63344679d4a633dd938aad733d7195945f1a8dc5f32d95ea5b29138af09d892970923881c5adb34d6f6ac51515300648e2e6934fb2eac764d276a9566a3bdce2b8be95e36319e6a5daa822dbda80add7b1ced33d05f5aa2bd62bd17ccf457a67a2bd244312bc88f3af6ab1354a568dc1ba96514bb748f71cbaceada2dccf4e17c37b6f6a998bea6eeabb4715eeab1a2042cc5f57) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c304 : Stage 224491 1305276544444290 → Stage 235199 1304580996242882 := jump (decode 3100000 224499 5350 0xadceb19eeca186795accf71a19e76453b211d68cf122bd8ea0d5b467b96b2941a97182a6e9c7b3292d748cc15ee6a267bb33c9717d56f609b0bfbda6ab5a4651ae691559405d53b4e3907d97b51d17cb93535339733c5d92bcab3addd82cb9d2bc95d8678be19dd50772da2aec5a55a32633548d447ab0be463ecce633d41576bec15a1ab9d2da9702bdb5b59d0cf517194b5ec2732a86a4ca570cf2bc33c17c5fdecaf5d62f96c7695772bb62543a85f55b667db650a67a2e47a5d9ca813186c55b6c9267a3733dd46b5d7b6f65ad33d5295c82f91f68cb7b766a543b1219) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c305 : Stage 235199 1304580996242882 → Stage 246017 1303934449216506 := jump (decode 3100000 235229 5394 0x15560c1dd291eb8af2ee2abb2647b82678e15dca980bee6d53b349599eec57ae6e9db6995eabbdac499eb8e52bdd6595c5d9cee42f996e6dca23c5c6792ac83776623cedcf6e11e2bd2bb6eea2579847a3126dac5b2bcace6e43d99ddacaf15ee698abd8be723d764cf32c8eb3b50c2ddbaa8eba4dadda91fb04e38dd5695e694a598c355b75c2f8af693292c14cf515c467ec91e55c93238d5368255c466dd6e86e48dc5f738714c220599ea7576a4a4e872bd5ccf2d86c8f29c5f1db5d722bc5c5f499e99ebb495eb4e6ed50a1b2f6bed17ddd53afb135ab0dddb2bd7650d734ddb991e2fab75c775376a95286d6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c306 : Stage 246017 1303934449216506 → Stage 257093 1303311550340271 := jump (decode 3100000 246117 5488 0x7da2bd34c544574047a6478eab4e846c4c52a54992a56ad2c6533c8f2e9a2fbb96ca2996e958367096d8dd2c716e512bc756b233ce34d2bc755154caba0aa295e5ddabd85312c64dcb72e1536e67ecd5d4eda324904a1d51cb4146d2033f685199e2f95d6bad51ba56b4a67a599e5b956678be633870e4c8ab86e1abac67ab9ab1b515dada9a91fb522e3897d8b2e0133d7032a49d53ba2596d8cf5d9756c45eddd1a9908ac0be28c2f9eddb58b919e673ba822e63644946d472ad1d8be4e52bc0159133d32bcc56fb4af74caca5c33d23d7045f759ba771) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c307 : Stage 257093 1303311550340271 → Stage 270539 1302639414205751 := jump (decode 3100000 257097 6721 0x2703a4ce95daf64059ab3ed5b138bb71ba91e35bda363b2eed55454d854b623d38ee585f2ef6247b0c3730b690e95caacd3ad29a22620213ace9d6b16d08f40ed541d894d4914eb4a9d888f571caf02bc8ddbb4afd8c617d212d2bd0bea71215250be2578afd9ced3a93246acaa2ed85d1da9405f141b28c2fa92bc69b4516cd82da7daaaa8945da71da4eb48f4536dca44c11ea17129544d335ca05f07086ca0d5743d923cebb59ec271c61d0af4c2a4e5d7da768cb738822f87617d091335c2) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c308 : Stage 270539 1302639414205751 → Stage 284231 1301984638853311 := jump (decode 3100000 270545 6843 0x6d45c8adb6daa3131449774d917d914a57a102522fa6972ec1aa38c4af5b2e94e15e02b9daea2592aed4892eb4c9555110cd815a9d909da6a15065362fa17f6b41b41b2bd24950887b2823c08546857176850beba5115e2f8a1546ac1142a96d24a44795c89219aacd9548f25522fa90c820065775d81d25549702a5449526a2e2d850ecd4990d595e2fa38690454c98af1d357daa0d8dc9c76a904abbbd99c9b228af715b6dcb2a6d629a09cad15fb) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c309 : Stage 284231 1301984638853311 → Stage 298349 1301367842823650 := jump (decode 3100000 284231 7059 0x4ac915e014d764dc16548b302d4a47a359c5fd8a4d512bd4693a7b2405f512c57a7132ad8529b7768a1474af4ecaee8bed976861990c242f976263ded635cceb2bd50da4eb42f90b72a55d382f85101ad232bd5d7522bca204ac3a24ec65305791e2bd17189a5b0551d6c0b08e29575a05f23c5f0be47696c57a1364578d2b8411c494af096316f6276488f08a276ea2fa4aa6f6764d296b67676cb986d5a6d05f29d8be9d9d126c48054af0c740d1a522b6ea5b9155cb9c18888be276ecaf2a92578ec5f4) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c310 : Stage 298349 1301367842823650 → Stage 312551 1300762976344227 := jump (decode 3100000 298425 7063 0x8449683a65d340be48e5216c6e2b83a2aa8be5917c2648af38a89714a0661da731751a9517ce5da57619288f4474932b4af36295ea554aeb0af1291eea704eaad5192dd122dab5544af0a210e10b4b619909847a93250beb8152a62f9681c6707370af4d2c77494722f87287b0bea70be42f993a5528add904944aa5862f95e944aea818eaa1a517f6ed1411e4e70dbb4ae927195d4addced343a355bdba1845edd5872a8adac96dabb76d0db8888d59b8aae5028a23cc2ae8d5abaec2) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c311 : Stage 312551 1300762976344227 → Stage 328579 1300166477495977 := jump (decode 3100000 312579 8000 0x33719190e4c95712dc44444c34252963b52511e6c55d83b24e8686ece2e1c8d0cda5d4adb1a395b622c0b94699c1d1cb5f69c692d4dae022db6a75009376479ec628d3111fb10a88c974e2a0691a47b6812eb9d7120c97dece91c9551b2ada663958e6738b8a5c684a45758d94a6cea997538a641991edaea4cb69d204955ba5d135b5a4e1c52a709ae8a4361d08d14a3b2a026c0d496dd910b6976ed3a36e48f7) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c312 : Stage 328579 1300166477495977 → Stage 344483 1299614153317658 := jump (decode 3100000 328587 7948 0x3572d8591eba1768c91c3a262b337b20942a92eae0768cdd11e5416eacd423d4f6e993529ca7261caaacd8a478ae23c691bb29c8f276ed5174a1d7232a89ec4794dec111fb76dec8f4047ece432dddbba27149b7696c8b99c90c4ae2613771a9b447b9a305c1b8ae330a4b91e0dcced1cd8a95aeb90bed68d224e8b7255b23b255574ba2550aa5074e8afb12874a614cdf7b4fb760e49afb115b53024dbd8cca3b76e70a333ed58e59744da913) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c313 : Stage 344483 1299614153317658 → Stage 360551 1299113471650911 := jump (decode 3100000 344597 7977 0x75d76bb1bb7b76ed99f692d9460d2258a521c9f6468e45071748738ba954ba11e84c0a63b6f619c8f1ca774055ccec26dc8f516e5da46db6295350db2b91e0c54a6669aa0169c9201ca2a27523c23c753b7088babba8bb3db984da864328428ad34bb3b741491e244ae459708f6d748ccf674b6e9cd56d2fb7669111c69c8d56a751aa36e31b6e9d1959c604fb4479cad9556db6e146c2541a7dbb6cb31b9ec8f0d3b24d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c314 : Stage 360551 1299113471650911 → Stage 376603 1298631002406216 := jump (decode 3100000 360609 7997 0xa29670a37452505554e561826465cdd2a201b36c6074b0c6a6a6caeedb4942ea8aaa989823c38042dcdb6b18a57b36d0e48a7525bdaae92d4891a5266d4f6a55291ebb0694224648bb7148e382891e5619cee47aa2a4bab136708f6d53aee91dae49348f294756c9c922ba8aaed5a3b2641cb9cba365aef68eaee4d447a2c63b84dd8e66f6dad2b42ec42c38d92bad8eb9a8d4368873422487) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c315 : Stage 376603 1298631002406216 → Stage 392593 1298181625764450 := jump (decode 3100000 376625 7984 0x125412aa168162db53db6673a211e408f3a38e69150c1993b9a6853602a4e54da090cdb23dc39192cae6c64cd502dd8533aa768697465d7602d723dd48f0437713b9badba7b185d2126d43604bb36a6dc0423f6893a90a749689d2b484a0323c361cd48507b46e97d957b06c37200ca544d952a8e6e4e7084ed59956caa54eda85b4555334abda2ae53536ab528e55d53dba9ec61) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c316 : Stage 392593 1298181625764450 → Stage 408607 1297815533770413 := jump (decode 3100000 392645 7981 0x8ae2dec0c095b4a5d3957771aeedcae7326a91bec2aca966ada34706d37d8a5ecae9522aa0dd45db08d5d47502ecf6a112da12172ad5d8eca9846752a18cada8cf676aea29d2ab6d8b334d2b6cea74a0ed4b625570438c45b53270126ca64662b9a6ceca664281726b6eabd98abb229a76d8a5bd9) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c317 : Stage 408607 1297815533770413 → Stage 424601 1297435861166039 := jump (decode 3100000 408657 7972 0x941576a089ec28722a6dabb54d52a6eaba6d11d452233756d2436aee4914bbd8a75865093d9a283226e55b4d3b50d8ed746a2b9edd982a937646ba389b49b48cd56d5926ddb40aaec97764e8506e5bd82b9ed494695f6208ba8ba98b9cd764d76427124c92ed0b6fb4dcd3a47533222eed28bae5d2) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c318 : Stage 424601 1297435861166039 → Stage 440579 1297069485152465 := jump (decode 3100000 424659 7960 0x5c6cda999898d103a928d4518e6bb2aeda9b56b9c009d739a6ca9f6a44d944b9d9723575c5f6eb690caa14e72e528c295f64098f60dd5b0a24337753b77d99bd856d715555cdb8dc5da170898a47472ecaa4428dcd42574fb2502a5777b565a956d77b56354e6d3adb7216ed4694618f6245531d13131d9a57696d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c319 : Stage 440579 1297069485152465 → Stage 456623 1296689071767975 := jump (decode 3100000 440675 7974 0x3514e4ebbb517343b7b724ca374a3bb274e753576719948b9496d2ed0575a53b65283ac3a621aa509aeac42b9d24a2855aeaaa4d9d51daa724f6466a5c72a6527b6d525daea36d74a91ae26ecd53259cce3685b4eac4629cadd9a1524ed369a6dd7d92e6137686a812ed4b86512367dbb24aa17522a55c20933895d319dd476e9ae8ef6) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c320 : Stage 456623 1296689071767975 → Stage 472741 1296350926223657 := jump (decode 3100000 456765 7988 0x5469a29a9a94d96d29a354bb0376baa85d261aa9344d0ba742def68371369376936c3a52a2a0b5b398e9420ad336156c9cebec0e65524693a8652aa94ba553b28db3b3decc02340d8d5aec4c6a8a5d8c10d735dcaba3b4bb0e6986aa74823a32c1bb12ad8aea24554ae1ed3b7b253da8ba113abef6ecea392) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c321 : Stage 472741 1296350926223657 → Stage 488743 1296038744152041 := jump (decode 3100000 472791 7976 0x2bd9c49a9a12bbda6737561a6773b75c357668c963405b0cd2a848c2ec9ba2eca14a95276a2aab74da27b05f63aa9c4e145dabb74b850ae655aed761714954bb2d8dd5493d93a9b6e55d5243b19b2342db8fb1daa98d14e51b6bb5371a95b443dbaee52d4d04d860ea2bb320e6a16e8ddbaab6525ded4cc) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c322 : Stage 488743 1296038744152041 → Stage 504821 1295732098195466 := jump (decode 3100000 488831 7995 0x3a8ed55244a53baaba7b5736cc6a885ceed214ae81ed4439515cb7b0489b49a899455da294893aee05dab326bb05b69d55d59bd95511c846a8acd430c1dd71da3d92abb9731aa4693b36dc1249abb764daaec6354a35751d5b267572311cead8972319253970b26ca8a4ecacbb3bec295aa52cd9) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c323 : Stage 504821 1295732098195466 → Stage 520717 1295456434073497 := jump (decode 3100000 504875 7921 0x285da744752da537692a5752aeab9157106264909dbed770daed1ba9544a38d275749a864494d93272d8d1a86dc60ba1dcbb5349b93554b75326d22ba97294094a5d72e6a7b72dba6a9c5955350e3da2b66957dada22d55505caaee2b8e17544ea3a97250ae) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c324 : Stage 520717 1295456434073497 → Stage 536857 1295257297597309 := jump (decode 3100000 520887 7985 0x239384aa4b8bba9d517524245175757494e397497775ca5213abbb9387424054a74aea0720925c2aa8eae94525d42e9c54aae) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c325 : Stage 536857 1295257297597309 → Stage 552809 1295041738618852 := jump (decode 3100000 536907 7951 0x714eaee3ab8a8e7020eaeea5239cab8574a1d3a82e41dc9d3a2a3aa8ee8e97392955c8aba93974a155702ee870eaabba5dca14039494ea9570) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c326 : Stage 552809 1295041738618852 → Stage 568963 1294845460552035 := jump (decode 3100000 552969 7997 0xa0915c145222515c4273b95d0a91739dd4554a3b921552a70a755444b91d150e9705253aa45ca2e71d53925ce48ba5053895) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c327 : Stage 568963 1294845460552035 → Stage 584917 1294672727154610 := jump (decode 3100000 568977 7970 0x5548a11caa8775c975c8a4e552ee10575d482a0a2a75cb87239422b97724ee22e514ae23973b849d13a2e90a4e4ba57510a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c328 : Stage 584917 1294672727154610 → Stage 601193 1294504005958404 := jump (decode 3100000 585197 7998 0x1c909dc2a4e54ea2eeba94a970eb82aa1538910a3ba77542a385d4bb88a42952aab8a955ce9755d3bba87297752e5d74a20a5) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c329 : Stage 601193 1294504005958404 → Stage 617189 1294318632057428 := jump (decode 3100000 601217 7986 0x52170ee10245722475521244aea2aeb9752074e42aee87473baaa8439ce2ba51c750a5294b9c944e9dd728555c8e9cba395072aee4) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c330 : Stage 617189 1294318632057428 → Stage 633161 1294138977821887 := jump (decode 3100000 617229 7966 0x9dc953970aa9739d2e77729238aeee852ae5521553aae0ee822888e542ee11d3abba755cbb912892baaa3b89d50baeaea2a0e7539ddd0aaa7755) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c331 : Stage 633161 1294138977821887 → Stage 649147 1293964931067620 := jump (decode 3100000 633261 7943 0x21575455c24e2aa152a12eea572e172ba423aa29dd4154a5494bae5cb875c575d4a0ab9c1d1dca91d7542e49c92aba80aa4b80b82) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c332 : Stage 649147 1293964931067620 → Stage 665111 1293805046420641 := jump (decode 3100000 649271 7920 0xee94e4422e522ee12945745ce089552e92251284aa825571c5d50a14839d1c4773aa2abaa21c525c38055c29c951c) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c333 : Stage 665111 1293805046420641 → Stage 681221 1293650835177872 := jump (decode 3100000 665277 7972 0x9c0a94a527114292aeaae39c93a43ba741749712e297153a49d73a0515c01d4aa1709122bbba3ab93bab94e43bba8ba5574e9) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c334 : Stage 681221 1293650835177872 → Stage 697523 1293496123722528 := jump (decode 3100000 681521 8001 0x3a974ebaa544505c9d38eba72aa494aaa495247744ea5574e9d04944aebb95545173840753a8770ee25dd28ab92a848ba705170a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c335 : Stage 697523 1293496123722528 → Stage 713563 1293346680327277 := jump (decode 3100000 697581 7991 0x2a772e54e80aaaebbae51d382baee2a829c04a8157172ea1d1748955503ae95caba41d5d5d7045d777572baa9545dc5d0492e8071d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c336 : Stage 713563 1293346680327277 → Stage 729791 1293201107933556 := jump (decode 3100000 713825 7983 0x54ba0eb8eea92e55152e249538e2e471d4baa25483a4284a97704e252b84a472b94a174aee522928a3aa4ae90a1275d4) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c337 : Stage 729791 1293201107933556 → Stage 745873 1293049055006450 := jump (decode 3100000 729875 7999 0x29054ba124e128a9caa0eeb94773a5474e970a914e109d2955d725cea7709c8ea491753bae9c29d150ba5254bba1d544ba8772551545) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c338 : Stage 745873 1293049055006450 → Stage 761833 1292896811407642 := jump (decode 3100000 745929 7952 0xa1c77724aea5c54ea8e54750e4baea255481125c9ce9c9439d3a8e709c93a3824b9722e1744ae570baaea9d4a10aaa9d38893ab92e71d) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c339 : Stage 761833 1292896811407642 → Stage 777863 1292767059313082 := jump (decode 3100000 761975 7944 0x145ce7703a521dcabba4eee4a3a15d72a81384e8baa2a8929d72e94ab92e12a52941d74e544ba91524e9494aa05540a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c340 : Stage 777863 1292767059313082 → Stage 794009 1292679043842988 := jump (decode 3100000 778161 7924 0x222552084aa8a45082a504a880a2114894a294a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c341 : Stage 794009 1292679043842988 → Stage 810581 1292592146091452 := jump (decode 3100000 794691 7945 0x8a4a4290412225504922aa55491524a84a4a52525) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c342 : Stage 810581 1292592146091452 → Stage 826673 1292495798266708 := jump (decode 3100000 810789 7942 0x2512289015540295292a91415091285554224948904a5) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c343 : Stage 826673 1292495798266708 → Stage 842771 1292415271805683 := jump (decode 3100000 826797 7987 0x1110a28a514a0884854454a8aa0842a4942144) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c344 : Stage 842771 1292415271805683 → Stage 858503 1292330995528810 := jump (decode 3100000 842811 7846 0x15295025528a90a9542415484124291202aa254a84) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c345 : Stage 858503 1292330995528810 → Stage 874889 1292263102575133 := jump (decode 3100000 859107 7891 0x555229255154250850552894a4a120a894) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c346 : Stage 874889 1292263102575133 → Stage 891101 1292184839024558 := jump (decode 3100000 875139 7981 0xa82245480aa281454501405422aa92a522a5501) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c347 : Stage 891101 1292184839024558 → Stage 907229 1292105063471377 := jump (decode 3100000 891249 7990 0xa2952828924a28a945428a80524954a0488a0914) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c348 : Stage 907229 1292105063471377 → Stage 923309 1292030910660763 := jump (decode 3100000 907587 7861 0x1482892a252025524912a4a14154a10a141214) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c349 : Stage 923309 1292030910660763 → Stage 939551 1291956683255003 := jump (decode 3100000 923709 7921 0x28a9495140550a42a082a529212945549508a254) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c350 : Stage 939551 1291956683255003 → Stage 955919 1291879692886873 := jump (decode 3100000 939921 7999 0x9214aa955452854094444282a954aaa0544a4954255) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c351 : Stage 955919 1291879692886873 → Stage 972701 1291803339717038 := jump (decode 3100000 956721 7990 0x550882954aa91552804a214454492552a545452a525) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c352 : Stage 972701 1291803339717038 → Stage 988859 1291740148361612 := jump (decode 3100000 972867 7996 0xa8524540844885509150a542550280aa05) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c353 : Stage 988859 1291740148361612 → Stage 1005041 1291668272546432 := jump (decode 3100000 989097 7972 0x4544928409105281092a2a485104245125452549) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c354 : Stage 1005041 1291668272546432 → Stage 1021199 1291602015758081 := jump (decode 3100000 1005237 7981 0x4a8281528aa50254129214a928a40a549108555) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c355 : Stage 1021199 1291602015758081 → Stage 1037273 1291537394059430 := jump (decode 3100000 1021299 7987 0xaa1554aa1548a44a4954841500a894152492905) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c356 : Stage 1037273 1291537394059430 → Stage 1053191 1291484235060362 := jump (decode 3100000 1037409 7891 0xa808515280824512a5424428409554) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c357 : Stage 1053191 1291484235060362 → Stage 1069199 1291417293743257 := jump (decode 3100000 1053489 7855 0x25282aaa52a291142a14a14251495255254a50405) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c358 : Stage 1069199 1291417293743257 → Stage 1085459 1291356140755246 := jump (decode 3100000 1069497 7981 0x28a8a929294a94aa0a82945214544a81485492a9) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c359 : Stage 1085459 1291356140755246 → Stage 1101473 1291291208348639 := jump (decode 3100000 1085811 7831 0x4a42a2549151240284a49428114224a91288a505) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c360 : Stage 1101473 1291291208348639 → Stage 1117799 1291233043568346 := jump (decode 3100000 1101837 7981 0xa54a4aaa9148550a54a44291554291291129425) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c361 : Stage 1117799 1291233043568346 → Stage 1133861 1291169975213782 := jump (decode 3100000 1117899 7981 0x2044a4aa12a0aa502a4a92542490aa825492925429) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c362 : Stage 1133861 1291169975213782 → Stage 1149881 1291105516420007 := jump (decode 3100000 1133901 7990 0x1251412910810250920254554905094a4a5495525) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c363 : Stage 1149881 1291105516420007 → Stage 1165949 1291046449911418 := jump (decode 3100000 1150029 7960 0x5115292a92a2a2aa2892555124542a284a5291250) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c364 : Stage 1165949 1291046449911418 → Stage 1182143 1290984886202000 := jump (decode 3100000 1166211 7966 0x150894a8248225242aaa5229154244482a449555528) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c365 : Stage 1182143 1290984886202000 → Stage 1197923 1290929558651653 := jump (decode 3100000 1182279 7822 0x128255242a044a8aaa212a4a54108528a44a52a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c366 : Stage 1197923 1290929558651653 → Stage 1214333 1290875505023907 := jump (decode 3100000 1198341 7996 0xa154a148824452a12854a51042428a45049) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c367 : Stage 1214333 1290875505023907 → Stage 1230371 1290824823624565 := jump (decode 3100000 1214391 7990 0xaa288a14a5252922495495514a02912492aa8) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c368 : Stage 1230371 1290824823624565 → Stage 1246373 1290772722258975 := jump (decode 3100000 1230399 7987 0x14528408a228a9252515224814288a89542aa5) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c369 : Stage 1246373 1290772722258975 → Stage 1262633 1290718214226657 := jump (decode 3100000 1246671 7981 0x150aaa214555282502455110a8a912aa25102051) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c370 : Stage 1262633 1290718214226657 → Stage 1278419 1290672512046612 := jump (decode 3100000 1262691 7864 0x28a492241095544504151012a50945115) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c371 : Stage 1278419 1290672512046612 → Stage 1294721 1290620869665879 := jump (decode 3100000 1278909 7906 0x290514212aa8254914850a100448484a8a09) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c372 : Stage 1294721 1290620869665879 → Stage 1310993 1290568863239339 := jump (decode 3100000 1295067 7963 0xaaa2052a91542a2054a855402a55525215148945) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c373 : Stage 1310993 1290568863239339 → Stage 1327013 1290514579926589 := jump (decode 3100000 1311141 7936 0x494a5509142a24a54a49284914a1429552920a4511) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c374 : Stage 1327013 1290514579926589 → Stage 1343333 1290459488190408 := jump (decode 3100000 1327377 7978 0x54aa8154a924a88552281551449450481250841029) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c375 : Stage 1343333 1290459488190408 → Stage 1358891 1290416513270465 := jump (decode 3100000 1343517 7687 0x1512aa82024a50a8552a055421252544a0) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c376 : Stage 1358891 1290416513270465 → Stage 1375481 1290366968594244 := jump (decode 3100000 1359519 7981 0x522a9454aa48aa4a2128a242a2a914aa1249214a9) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c377 : Stage 1375481 1290366968594244 → Stage 1391363 1290321744464855 := jump (decode 3100000 1375737 7813 0x45452295555284a512954a8aa912842442aaaaa) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c378 : Stage 1391363 1290321744464855 → Stage 1407869 1290275216798386 := jump (decode 3100000 1391967 7951 0x22a4208548a28a1524011054a4805544aa0) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c379 : Stage 1407869 1290275216798386 → Stage 1424399 1290232862632479 := jump (decode 3100000 1408407 7996 0x844a055250549494120a548a5508aa1451) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c380 : Stage 1424399 1290232862632479 → Stage 1440443 1290187387215737 := jump (decode 3100000 1424559 7942 0x1009142a2140aa90aa012aa5524949428a9292) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c381 : Stage 1440443 1290187387215737 → Stage 1456541 1290144180464311 := jump (decode 3100000 1440579 7981 0x254a4a929294a8542a8aa2254aa4254aa152a11) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c382 : Stage 1456541 1290144180464311 → Stage 1472573 1290100129291891 := jump (decode 3100000 1457049 7762 0x452a9154222881449544aa904548aa4289145) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c383 : Stage 1472573 1290100129291891 → Stage 1489109 1290049606454112 := jump (decode 3100000 1473147 7981 0x2a24a2a49150a152051454284a95422a44a522925528) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c384 : Stage 1489109 1290049606454112 → Stage 1505183 1290012980077151 := jump (decode 3100000 1489197 7993 0x42a84551142522a40a0010a84a844a) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c385 : Stage 1505183 1290012980077151 → Stage 1521029 1289968206782563 := jump (decode 3100000 1505259 7885 0x1145425120a8a8824929509294a90548a88a9294) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c386 : Stage 1521029 1289968206782563 → Stage 1537439 1289929417458962 := jump (decode 3100000 1521477 7981 0x84484a492a22a52a5121292144128a8551) (by decide +kernel)
set_option maxRecDepth 100000 in
abbrev c387 : Stage 1537439 1289929417458962 → Stage 1549529 1289898497296675 := jump (decode 3100000 1537557 5986 0xa5209495484aa852402aa5509550) (by decide +kernel)

end DigitSieve

open DigitSieve

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224400.main) := by
  have h0 := c15 (c14 (c13 (c12 (c11 (c10 (c9 (c8 (c7 (c6 (c5 (c4 (c3 (c2 (c1 (c0 (seedStage))))))))))))))))
  have h16 := c31 (c30 (c29 (c28 (c27 (c26 (c25 (c24 (c23 (c22 (c21 (c20 (c19 (c18 (c17 (c16 (h0))))))))))))))))
  have h32 := c47 (c46 (c45 (c44 (c43 (c42 (c41 (c40 (c39 (c38 (c37 (c36 (c35 (c34 (c33 (c32 (h16))))))))))))))))
  have h48 := c63 (c62 (c61 (c60 (c59 (c58 (c57 (c56 (c55 (c54 (c53 (c52 (c51 (c50 (c49 (c48 (h32))))))))))))))))
  have h64 := c79 (c78 (c77 (c76 (c75 (c74 (c73 (c72 (c71 (c70 (c69 (c68 (c67 (c66 (c65 (c64 (h48))))))))))))))))
  have h80 := c95 (c94 (c93 (c92 (c91 (c90 (c89 (c88 (c87 (c86 (c85 (c84 (c83 (c82 (c81 (c80 (h64))))))))))))))))
  have h96 := c111 (c110 (c109 (c108 (c107 (c106 (c105 (c104 (c103 (c102 (c101 (c100 (c99 (c98 (c97 (c96 (h80))))))))))))))))
  have h112 := c127 (c126 (c125 (c124 (c123 (c122 (c121 (c120 (c119 (c118 (c117 (c116 (c115 (c114 (c113 (c112 (h96))))))))))))))))
  have h128 := c143 (c142 (c141 (c140 (c139 (c138 (c137 (c136 (c135 (c134 (c133 (c132 (c131 (c130 (c129 (c128 (h112))))))))))))))))
  have h144 := c159 (c158 (c157 (c156 (c155 (c154 (c153 (c152 (c151 (c150 (c149 (c148 (c147 (c146 (c145 (c144 (h128))))))))))))))))
  have h160 := c175 (c174 (c173 (c172 (c171 (c170 (c169 (c168 (c167 (c166 (c165 (c164 (c163 (c162 (c161 (c160 (h144))))))))))))))))
  have h176 := c191 (c190 (c189 (c188 (c187 (c186 (c185 (c184 (c183 (c182 (c181 (c180 (c179 (c178 (c177 (c176 (h160))))))))))))))))
  have h192 := c207 (c206 (c205 (c204 (c203 (c202 (c201 (c200 (c199 (c198 (c197 (c196 (c195 (c194 (c193 (c192 (h176))))))))))))))))
  have h208 := c223 (c222 (c221 (c220 (c219 (c218 (c217 (c216 (c215 (c214 (c213 (c212 (c211 (c210 (c209 (c208 (h192))))))))))))))))
  have h224 := c239 (c238 (c237 (c236 (c235 (c234 (c233 (c232 (c231 (c230 (c229 (c228 (c227 (c226 (c225 (c224 (h208))))))))))))))))
  have h240 := c255 (c254 (c253 (c252 (c251 (c250 (c249 (c248 (c247 (c246 (c245 (c244 (c243 (c242 (c241 (c240 (h224))))))))))))))))
  have h256 := c271 (c270 (c269 (c268 (c267 (c266 (c265 (c264 (c263 (c262 (c261 (c260 (c259 (c258 (c257 (c256 (h240))))))))))))))))
  have h272 := c287 (c286 (c285 (c284 (c283 (c282 (c281 (c280 (c279 (c278 (c277 (c276 (c275 (c274 (c273 (c272 (h256))))))))))))))))
  have h288 := c303 (c302 (c301 (c300 (c299 (c298 (c297 (c296 (c295 (c294 (c293 (c292 (c291 (c290 (c289 (c288 (h272))))))))))))))))
  have h304 := c319 (c318 (c317 (c316 (c315 (c314 (c313 (c312 (c311 (c310 (c309 (c308 (c307 (c306 (c305 (c304 (h288))))))))))))))))
  have h320 := c335 (c334 (c333 (c332 (c331 (c330 (c329 (c328 (c327 (c326 (c325 (c324 (c323 (c322 (c321 (c320 (h304))))))))))))))))
  have h336 := c351 (c350 (c349 (c348 (c347 (c346 (c345 (c344 (c343 (c342 (c341 (c340 (c339 (c338 (c337 (c336 (h320))))))))))))))))
  have h352 := c367 (c366 (c365 (c364 (c363 (c362 (c361 (c360 (c359 (c358 (c357 (c356 (c355 (c354 (c353 (c352 (h336))))))))))))))))
  have h368 := c383 (c382 (c381 (c380 (c379 (c378 (c377 (c376 (c375 (c374 (c373 (c372 (c371 (c370 (c369 (c368 (h352))))))))))))))))
  have h384 := c387 (c386 (c385 (c384 (h368))))
  exact finishStage h384 (by decide) (by decide)
