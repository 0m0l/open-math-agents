import OMAStatements.S_mo_337808
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/- The use of a sieve to count nearly equal consecutive prime gaps follows
   P. Erdős, On the difference of consecutive primes, Bull. Amer. Math. Soc.
   54 (1948), 885–889, https://combinatorica.hu/~p_erdos/1948-07.pdf.
   Here we prove a weaker bound sufficient for divergence and construct the
   sieve directly from centered periodic weights. -/

open Finset Filter Real
open scoped Topology BigOperators

namespace OMA.StrongSeries

noncomputable section

def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

theorem primeInfinite : (Set.ofPred Nat.Prime).Infinite :=
  Nat.infinite_setOfPred_prime

theorem primeAt_strict : StrictMono primeAt :=
  Nat.nth_strictMono primeInfinite

theorem primeAt_prime (i : ℕ) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite primeInfinite i

def gap (i : ℕ) : ℕ := primeAt (i + 1) - primeAt i

theorem gap_pos (i : ℕ) : 0 < gap i := by
  exact Nat.sub_pos_of_lt (primeAt_strict (show i < i + 1 by omega))

theorem primeAt_add_gap (i : ℕ) : primeAt i + gap i = primeAt (i + 1) := by
  exact Nat.add_sub_of_le (primeAt_strict.monotone (show i ≤ i + 1 by omega))

theorem strong_iff_gap (i : ℕ) :
    OMA.S_mo_337808.StrongPrimeIndex i ↔ gap (i + 1) < gap i := by
  have h₀ := primeAt_add_gap i
  have h₁ : primeAt (i + 1) + gap (i + 1) = primeAt (i + 2) := primeAt_add_gap (i + 1)
  change primeAt i + primeAt (i + 2) < 2 * primeAt (i + 1) ↔ _
  omega

theorem sum_gaps (m n : ℕ) :
    ∑ i ∈ range n, gap (m + i) = primeAt (m + n) - primeAt m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    change primeAt (m + n) - primeAt m + gap (m + n) =
      primeAt (m + n + 1) - primeAt m
    have h := primeAt_add_gap (m + n)
    have h' := primeAt_strict.monotone (Nat.le_add_right m n)
    omega

/-- A bounded sequence can only rise by a fixed amount so many times between decreases. -/
theorem card_large_rises (f : ℕ → ℕ) (n H D : ℕ)
    (hf : ∀ i, f i ≤ D) :
    H * ((range n).filter (fun i ↦ f i + H ≤ f (i + 1))).card ≤
      D * (((range n).filter (fun i ↦ f (i + 1) < f i)).card + 1) := by
  classical
  have h (i : ℕ) :
      (if f i + H ≤ f (i + 1) then (H : ℤ) else 0) ≤
        (f (i + 1) : ℤ) - f i + (if f (i + 1) < f i then (D : ℤ) else 0) := by
    have := hf i
    split_ifs <;> omega
  have ht : ∑ i ∈ range n, ((f (i + 1) : ℤ) - f i) = f n - f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      ring
  have hh := sum_le_sum (s := range n) (fun i _ ↦ h i)
  rw [sum_add_distrib, ht, ← sum_filter, ← sum_filter] at hh
  simp only [sum_const, nsmul_eq_mul] at hh
  have hle : (f n : ℤ) - f 0 ≤ D := by have := hf n; omega
  have h' : ((H : ℤ) * ((range n).filter (fun i ↦ f i + H ≤ f (i + 1))).card) ≤
      (D : ℤ) * (((range n).filter (fun i ↦ f (i + 1) < f i)).card + 1) := by
    rw [mul_add, mul_one]
    linarith [hh]
  exact_mod_cast h'

/-- Sum a product of two periodic functions over their common period. -/
theorem sum_crt {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q)
    (f g : ℕ → ℝ) (hf : ∀ n, f (n % p) = f n) (hg : ∀ n, g (n % q) = g n) :
    ∑ n ∈ range (p * q), f n * g n =
      (∑ n ∈ range p, f n) * ∑ n ∈ range q, g n := by
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_nbij' (fun n : ℕ ↦ (n % p, n % q))
    (fun a : ℕ × ℕ ↦ (Nat.chineseRemainder h a.1 a.2).val) ?_ ?_ ?_ ?_ ?_
  · intro n _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt n hp), mem_range.mpr (Nat.mod_lt n hq)⟩
  · intro a _
    exact mem_range.mpr (Nat.chineseRemainder_lt_mul h a.1 a.2 hp.ne' hq.ne')
  · intro n hn
    let k := Nat.chineseRemainder h (n % p) (n % q)
    have h₁ : (k : ℕ) ≡ n [MOD p] :=
      (Subtype.property k).1.trans (by simp [Nat.ModEq])
    have h₂ : (k : ℕ) ≡ n [MOD q] :=
      (Subtype.property k).2.trans (by simp [Nat.ModEq])
    have h₃ := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h₁, h₂⟩
    change (k : ℕ) % (p * q) = n % (p * q) at h₃
    rw [Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul h _ _ hp.ne' hq.ne'),
      Nat.mod_eq_of_lt (mem_range.mp hn)] at h₃
    exact h₃
  · intro a ha
    have ha' := mem_product.mp ha
    let k := Nat.chineseRemainder h a.1 a.2
    refine Prod.ext ?_ ?_
    · exact (show (k : ℕ) % p = a.1 % p from k.property.1).trans
        (Nat.mod_eq_of_lt (mem_range.mp ha'.1))
    · exact (show (k : ℕ) % q = a.2 % q from k.property.2).trans
        (Nat.mod_eq_of_lt (mem_range.mp ha'.2))
  · intro n _
    rw [hf, hg]

def modulus (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem modulus_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : 0 < modulus s :=
  prod_pos (fun p hp ↦ (hs p hp).pos)

theorem prime_dvd_modulus {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {p : ℕ}
    (hp : p.Prime) : p ∣ modulus s ↔ p ∈ s := by
  rw [modulus, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hd⟩
    obtain rfl : p = q := ((Nat.dvd_prime (hs q hq)).mp hd).resolve_left hp.ne_one
    exact hq
  · exact fun h ↦ ⟨p, h, dvd_rfl⟩

theorem sum_crt_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ s, ∀ n, f p (n % p) = f p n) :
    ∑ n ∈ range (modulus s), ∏ p ∈ s, f p n =
      ∏ p ∈ s, ∑ n ∈ range p, f p n := by
  classical
  induction s using Finset.induction with
  | empty => simp [modulus]
  | insert p s hp ih =>
    have hpp := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (mem_insert_of_mem hq)
    have hcop := hpp.coprime_iff_not_dvd.mpr (mt (prime_dvd_modulus hs' hpp).mp hp)
    have hper (n : ℕ) : (∏ q ∈ s, f q (n % modulus s)) = ∏ q ∈ s, f q n := by
      refine prod_congr rfl (fun q hq ↦ ?_)
      have hq' : q ∣ modulus s := (prime_dvd_modulus hs' (hs' q hq)).mpr hq
      rw [← hf q (mem_insert_of_mem hq) (n % modulus s), Nat.mod_mod_of_dvd n hq',
        hf q (mem_insert_of_mem hq)]
    rw [show modulus (insert p s) = p * modulus s by simp [modulus, hp]]
    simp_rw [prod_insert hp]
    rw [sum_crt hpp.pos (modulus_pos hs') hcop _ _ (hf p (mem_insert_self _ _)) hper,
      ih hs' (fun q hq ↦ hf q (mem_insert_of_mem hq))]

/-- The incomplete final period costs at most its length when all summands are at most one. -/
theorem periodic_sum_le (f : ℕ → ℝ) (P N : ℕ) (hP : 0 < P) (c : ℝ) (hc : 0 ≤ c)
    (hper : ∀ n, f (n + P) = f n) (hle : ∀ n, f n ≤ 1)
    (hsum : ∑ n ∈ range P, f n = P * c) :
    ∑ n ∈ range N, f n ≤ N * c + P := by
  have hrep (k x : ℕ) : f (k * P + x) = f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) * P + x = (k * P + x) + P by ring, hper, ih]
  have hblock (k r : ℕ) :
      ∑ n ∈ range (k * P + r), f n =
        (k : ℝ) * (P * c) + ∑ n ∈ range r, f n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) * P + r = (k * P + r) + P by ring, sum_range_add, ih]
      have hfull : (∑ n ∈ range P, f (k * P + r + n)) = P * c := by
        simp_rw [add_assoc, hrep]
        have h₁ := sum_range_add f r P
        have h₂ := sum_range_add f P r
        simp_rw [add_comm P, hper] at h₂
        linarith
      rw [hfull]
      push_cast
      ring
  have hN : N / P * P + N % P = N := Nat.div_add_mod' N P
  have hMain : ((N / P : ℕ) : ℝ) * (P * c) ≤ N * c := by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N P) hc
  have hTail : ∑ n ∈ range (N % P), f n ≤ (P : ℝ) := calc
    _ ≤ ∑ _n ∈ range (N % P), (1 : ℝ) := sum_le_sum (fun n _ ↦ hle n)
    _ ≤ _ := by simpa using (show ((N % P : ℕ) : ℝ) ≤ P by exact_mod_cast (Nat.mod_lt N hP).le)
  rw [← hN, hblock, hN]
  exact add_le_add hMain hTail

def primeWeight (p : ℕ) : ℝ := 3 / ((p : ℝ) - 3)

theorem primeWeight_nonneg {p : ℕ} (hp : 7 ≤ p) : 0 ≤ primeWeight p := by
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  unfold primeWeight
  exact div_nonneg (by norm_num) (by linarith)

theorem primeWeight_le_one {p : ℕ} (hp : 7 ≤ p) : primeWeight p ≤ 1 := by
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  unfold primeWeight
  rw [div_le_iff₀ (by linarith)]
  linarith

def triple (a b n : ℕ) : ℕ := n * (n + a) * (n + (a + b))

/-- The weight has mean zero modulo a good prime and is constant on survivors. -/
def weight (a b p n : ℕ) : ℝ :=
  if p ∣ triple a b n then -1 else primeWeight p

theorem weight_mod (a b p n : ℕ) : weight a b p (n % p) = weight a b p n := by
  have h : (n % p) ≡ n [MOD p] := by simp [Nat.ModEq]
  have h' : triple a b (n % p) ≡ triple a b n [MOD p] :=
    (h.mul (h.add_right a)).mul (h.add_right (a + b))
  unfold weight
  simp only [← Nat.modEq_zero_iff_dvd]
  exact if_congr ⟨fun hh ↦ h'.symm.trans hh, fun hh ↦ h'.trans hh⟩ rfl rfl

theorem triple_root_count {a b p : ℕ} (hp : p.Prime) (hgood : ¬ p ∣ a * b * (a + b)) :
    ((range p).filter (fun n ↦ p ∣ triple a b n)).card = 3 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have ha : (a : ZMod p) ≠ 0 := by
    intro h
    exact hgood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((ZMod.natCast_eq_zero_iff a p).mp h) _) _)
  have hb : (b : ZMod p) ≠ 0 := by
    intro h
    exact hgood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      ((ZMod.natCast_eq_zero_iff b p).mp h) _) _)
  have hab : ((a + b : ℕ) : ZMod p) ≠ 0 := by
    intro h
    exact hgood (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff (a + b) p).mp h) _)
  let roots : Finset (ZMod p) := {0, -(a : ZMod p), -((a + b : ℕ) : ZMod p)}
  have hroot (n : ℕ) : p ∣ triple a b n ↔ (n : ZMod p) ∈ roots := by
    rw [← ZMod.natCast_eq_zero_iff, triple]
    simp only [Nat.cast_mul, Nat.cast_add, mul_eq_zero, add_eq_zero_iff_eq_neg,
      roots, mem_insert, mem_singleton]
    tauto
  have hImage : ((range p).filter (fun n ↦ p ∣ triple a b n)).image
      (fun n : ℕ ↦ (n : ZMod p)) = roots := by
    ext x
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨n, ⟨_, hn⟩, rfl⟩
      exact (hroot n).mp hn
    · intro hx
      refine ⟨x.val, ⟨ZMod.val_lt x, (hroot x.val).mpr ?_⟩, ZMod.natCast_zmod_val x⟩
      simpa only [ZMod.natCast_zmod_val] using hx
  have hinj : Set.InjOn (fun n : ℕ ↦ (n : ZMod p))
      ((range p).filter (fun n ↦ p ∣ triple a b n) : Set ℕ) := by
    intro x hx y hy hxy
    have h := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
    simpa only [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] using h
  have hdistinct : -(a : ZMod p) ≠ -((a + b : ℕ) : ZMod p) := by
    intro h
    have hh := neg_injective h
    push_cast at hh
    apply hb
    exact add_left_cancel (show (a : ZMod p) + b = (a : ZMod p) + 0 by simpa using hh.symm)
  rw [← card_image_of_injOn hinj, hImage]
  have hnot₁ : (0 : ZMod p) ∉ ({-(a : ZMod p), -((a + b : ℕ) : ZMod p)} : Finset _) := by
    rw [mem_insert, mem_singleton]
    exact not_or.mpr ⟨fun h ↦ ha (neg_eq_zero.mp h.symm),
      fun h ↦ hab (neg_eq_zero.mp h.symm)⟩
  have hnot₂ : -(a : ZMod p) ∉ ({-((a + b : ℕ) : ZMod p)} : Finset _) :=
    fun h ↦ hdistinct (mem_singleton.mp h)
  dsimp only [roots]
  rw [card_insert_of_notMem hnot₁, card_insert_of_notMem hnot₂, card_singleton]

theorem weight_moments {a b p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hgood : ¬ p ∣ a * b * (a + b)) :
    (∑ n ∈ range p, weight a b p n) = 0 ∧
      (∑ n ∈ range p, weight a b p n ^ 2) = p * primeWeight p := by
  have hroot := triple_root_count hp hgood
  have hfree := card_filter_add_card_filter_not (s := range p) (fun n ↦ p ∣ triple a b n)
  rw [hroot, card_range] at hfree
  have hfree' : ((range p).filter (fun n ↦ ¬ p ∣ triple a b n)).card = p - 3 := by omega
  have hreal : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  have hden : (p : ℝ) - 3 ≠ 0 := by linarith
  constructor
  · simp only [weight, sum_ite, sum_const, nsmul_eq_mul, hroot, hfree', Nat.cast_ofNat,
      Nat.cast_sub (show 3 ≤ p by omega), primeWeight]
    field_simp; ring
  · simp only [weight, apply_ite (fun x : ℝ ↦ x ^ 2), sum_ite, sum_const, nsmul_eq_mul,
      hroot, hfree', Nat.cast_ofNat, Nat.cast_sub (show 3 ≤ p by omega), primeWeight]
    field_simp; ring

theorem abs_weight_le_one {a b p n : ℕ} (hp : 7 ≤ p) : |weight a b p n| ≤ 1 := by
  unfold weight
  split_ifs
  · norm_num
  · rw [abs_of_nonneg (primeWeight_nonneg hp)]
    exact primeWeight_le_one hp

def weightProd (a b : ℕ) (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ s, weight a b p n

def mass (s : Finset ℕ) : ℝ := ∏ p ∈ s, primeWeight p

theorem weightProd_mod {a b : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {q n : ℕ} (h : modulus s ∣ q) : weightProd a b s (n % q) = weightProd a b s n := by
  unfold weightProd
  refine prod_congr rfl (fun p hp ↦ ?_)
  have hq : p ∣ q := ((prime_dvd_modulus hs (hs p hp)).mpr hp).trans h
  rw [← weight_mod a b p (n % q), Nat.mod_mod_of_dvd n hq, weight_mod]

theorem abs_weightProd_le_one {a b n : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, 7 ≤ p) : |weightProd a b s n| ≤ 1 := by
  rw [weightProd, Finset.abs_prod, ← prod_const_one (s := s)]
  exact prod_le_prod (fun _ _ ↦ abs_nonneg _) (fun p hp ↦ abs_weight_le_one (hs p hp))

theorem full_product_sum {a b : ℕ} (d e : Finset ℕ)
    (hs : ∀ p ∈ d ∪ e, p.Prime ∧ 7 ≤ p ∧ ¬ p ∣ a * b * (a + b)) :
    ∑ n ∈ range (modulus (d ∪ e)), weightProd a b d n * weightProd a b e n =
      modulus (d ∪ e) * (if d = e then mass d else 0) := by
  classical
  let g (p n : ℕ) : ℝ :=
    (if p ∈ d then weight a b p n else 1) * (if p ∈ e then weight a b p n else 1)
  have hg (n : ℕ) : weightProd a b d n * weightProd a b e n =
      ∏ p ∈ d ∪ e, g p n := by
    simp only [g, prod_mul_distrib, ← prod_filter, weightProd]
    rw [show (d ∪ e).filter (· ∈ d) = d by ext p; simp, 
      show (d ∪ e).filter (· ∈ e) = e by ext p; simp]
  simp_rw [hg]
  rw [sum_crt_prod _ (fun p hp ↦ (hs p hp).1) g]
  · by_cases h : d = e
    · subst e
      simp only [union_self, if_true]
      rw [modulus, Nat.cast_prod, mass, ← prod_mul_distrib]
      refine prod_congr rfl (fun p hp ↦ ?_)
      have hp' := hs p (mem_union_left _ hp)
      simpa only [g, if_pos hp, ← sq] using (weight_moments hp'.1 hp'.2.1 hp'.2.2).2
    · rw [if_neg h, mul_zero]
      have hdiff : ∃ p ∈ d ∪ e, (p ∈ d ∧ p ∉ e) ∨ (p ∈ e ∧ p ∉ d) := by
        by_contra! hn
        apply h
        ext p
        constructor
        · intro hp
          exact (hn p (mem_union_left _ hp)).1 hp
        · intro hp
          exact (hn p (mem_union_right _ hp)).2 hp
      obtain ⟨p, hp, hcases⟩ := hdiff
      have hp' := hs p hp
      apply prod_eq_zero hp
      rcases hcases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simpa only [g, if_pos h₁, if_neg h₂, mul_one] using
          (weight_moments hp'.1 hp'.2.1 hp'.2.2).1
      · simpa only [g, if_pos h₁, if_neg h₂, one_mul] using
          (weight_moments hp'.1 hp'.2.1 hp'.2.2).1
  · intro p _ n
    simp only [g, weight_mod]

theorem trunc_product_sum_le {a b : ℕ} (d e : Finset ℕ) (X R : ℕ)
    (hd : modulus d ≤ R) (he : modulus e ≤ R)
    (hs : ∀ p ∈ d ∪ e, p.Prime ∧ 7 ≤ p ∧ ¬ p ∣ a * b * (a + b)) :
    ∑ n ∈ range X, weightProd a b d n * weightProd a b e n ≤
      X * (if d = e then mass d else 0) + (R : ℝ) ^ 2 := by
  have hP : 0 < modulus (d ∪ e) := modulus_pos (fun p hp ↦ (hs p hp).1)
  have hdvd : modulus d ∣ modulus (d ∪ e) := prod_dvd_prod_of_subset _ _ _ subset_union_left
  have hedv : modulus e ∣ modulus (d ∪ e) := prod_dvd_prod_of_subset _ _ _ subset_union_right
  have hper (n : ℕ) : weightProd a b d (n + modulus (d ∪ e)) *
      weightProd a b e (n + modulus (d ∪ e)) = weightProd a b d n * weightProd a b e n := by
    rw [← weightProd_mod (fun p hp ↦ (hs p (mem_union_left _ hp)).1) hdvd
      (n := n + modulus (d ∪ e)),
      ← weightProd_mod (fun p hp ↦ (hs p (mem_union_right _ hp)).1) hedv
        (n := n + modulus (d ∪ e)), Nat.add_mod_right,
      weightProd_mod (fun p hp ↦ (hs p (mem_union_left _ hp)).1) hdvd,
      weightProd_mod (fun p hp ↦ (hs p (mem_union_right _ hp)).1) hedv]
  have hle (n : ℕ) : weightProd a b d n * weightProd a b e n ≤ 1 := calc
    _ ≤ |weightProd a b d n * weightProd a b e n| := le_abs_self _
    _ ≤ 1 := by
      rw [abs_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul (abs_weightProd_le_one (fun p hp ↦ (hs p (mem_union_left _ hp)).2.1))
        (abs_weightProd_le_one (fun p hp ↦ (hs p (mem_union_right _ hp)).2.1)) (abs_nonneg _) zero_le_one
  have hc : 0 ≤ if d = e then mass d else 0 := by
    split_ifs
    · exact prod_nonneg (fun p hp ↦ primeWeight_nonneg (hs p (mem_union_left _ hp)).2.1)
    · exact le_rfl
  have hM : modulus (d ∪ e) ≤ R ^ 2 := calc
    _ ≤ modulus (d ∪ e) * modulus (d ∩ e) :=
      Nat.le_mul_of_pos_right _ (modulus_pos (fun p hp ↦ (hs p (mem_union_left _ (mem_inter.mp hp).1)).1))
    _ = modulus d * modulus e := by simp only [modulus, prod_union_inter]
    _ ≤ R ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hd he
  exact (periodic_sum_le _ _ _ hP _ hc hper hle (full_product_sum d e hs)).trans
    (add_le_add_right (show (modulus (d ∪ e) : ℝ) ≤ (R : ℝ) ^ 2 by exact_mod_cast hM) _)

def shortSets (s : Finset ℕ) (R : ℕ) : Finset (Finset ℕ) :=
  s.powerset.filter (fun d ↦ modulus d ≤ R)

def sieveMass (s : Finset ℕ) (R : ℕ) : ℝ :=
  ∑ d ∈ shortSets s R, mass d

theorem shortSets_card_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (R : ℕ) :
    (shortSets s R).card ≤ R := by
  refine (card_le_card_of_injOn (t := Icc 1 R) modulus ?_ ?_).trans ?_
  · intro d hd
    obtain ⟨hd₁, hd₂⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨modulus_pos (fun p hp ↦ hs p (mem_powerset.mp hd₁ hp)), hd₂⟩
  · intro d hd e he hde
    have hd' := Nat.primeFactors_prod (fun p hp ↦ hs p (mem_powerset.mp (mem_filter.mp hd).1 hp))
    have he' := Nat.primeFactors_prod (fun p hp ↦ hs p (mem_powerset.mp (mem_filter.mp he).1 hp))
    change (modulus d).primeFactors = d at hd'
    change (modulus e).primeFactors = e at he'
    rw [← hd', hde, he']
  · simp

theorem sieveMass_one_le {s : Finset ℕ} (hs : ∀ p ∈ s, 7 ≤ p) {R : ℕ} (hR : 1 ≤ R) :
    1 ≤ sieveMass s R := by
  have hempty : ∅ ∈ shortSets s R := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [modulus] using hR⟩
  have hnon (d : Finset ℕ) (hd : d ∈ shortSets s R) : 0 ≤ mass d :=
    prod_nonneg (fun p hp ↦ primeWeight_nonneg (hs p (mem_powerset.mp (mem_filter.mp hd).1 hp)))
  simpa [mass, sieveMass] using (single_le_sum hnon hempty : mass ∅ ≤ ∑ d ∈ shortSets s R, mass d)

/-- Selberg's squared majorant, written using centered periodic scores. -/
theorem sieve_count_le {a b : ℕ} (s : Finset ℕ) (X R : ℕ) (hR : 1 ≤ R)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p ∧ ¬ p ∣ a * b * (a + b))
    (A : Finset ℕ) (hA : A ⊆ range X)
    (havoid : ∀ n ∈ A, ∀ p ∈ s, ¬ p ∣ triple a b n) :
    (A.card : ℝ) ≤ (X : ℝ) / sieveMass s R + (R : ℝ) ^ 4 := by
  classical
  let S := shortSets s R
  let G := sieveMass s R
  let w := weightProd a b
  have hG : 1 ≤ G := sieveMass_one_le (fun p hp ↦ (hs p hp).2.1) hR
  have hG' : 0 < G := lt_of_lt_of_le zero_lt_one hG
  have hsub {d : Finset ℕ} (hd : d ∈ S) : d ⊆ s :=
    mem_powerset.mp (mem_filter.mp hd).1
  have heval (n : ℕ) (hn : n ∈ A) : (∑ d ∈ S, w d n) = G := by
    apply sum_congr rfl
    intro d hd
    exact prod_congr rfl (fun p hp ↦ if_neg (havoid n hn p (hsub hd hp)))
  have hS : (S.card : ℝ) ≤ R := by exact_mod_cast shortSets_card_le (fun p hp ↦ (hs p hp).1) R
  have hmain :
      (A.card : ℝ) * G ^ 2 ≤ X * G + (R : ℝ) ^ 4 := calc
    _ = ∑ n ∈ A, (∑ d ∈ S, w d n) ^ 2 := by
      rw [show (∑ n ∈ A, (∑ d ∈ S, w d n) ^ 2) = ∑ _n ∈ A, G ^ 2 from
        sum_congr rfl (fun n hn ↦ by rw [heval n hn])]
      simp
    _ ≤ ∑ n ∈ range X, (∑ d ∈ S, w d n) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ ↦ sq_nonneg _)
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ n ∈ range X, w d n * w e n := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun d _ ↦ sum_comm)
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, ((X : ℝ) * (if d = e then mass d else 0) + (R : ℝ) ^ 2) := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      exact trunc_product_sum_le d e X R (mem_filter.mp hd).2 (mem_filter.mp he).2
        (fun p hp ↦ hs p (union_subset (hsub hd) (hsub he) hp))
    _ = X * G + (S.card : ℝ) ^ 2 * (R : ℝ) ^ 2 := by
      have hdiag (d : Finset ℕ) (hd : d ∈ S) :
          (∑ e ∈ S, if d = e then mass d else 0) = mass d := by
        rw [sum_eq_single_of_mem d hd (fun e _ hne ↦ if_neg (Ne.symm hne)), if_pos rfl]
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      rw [sum_congr rfl hdiag, ← mul_assoc, ← sq]
      rfl
    _ ≤ _ := by
      rw [show (R : ℝ) ^ 4 = (R : ℝ) ^ 2 * (R : ℝ) ^ 2 by ring]
      gcongr
  calc
    (A.card : ℝ) ≤ ((X : ℝ) * G + (R : ℝ) ^ 4) / G ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hG')).mpr hmain
    _ = (X : ℝ) / G + (R : ℝ) ^ 4 / G ^ 2 := by
      rw [add_div]
      congr 1
      field_simp
    _ ≤ _ := by
      have hG2 : 1 ≤ G ^ 2 := by nlinarith
      exact add_le_add_right (div_le_self (by positivity) hG2) _

def eulerFactor (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹

theorem inv_prime_lt_one {p : ℕ} (hp : p.Prime) : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem eulerFactor_pos {p : ℕ} (hp : p.Prime) : 0 < eulerFactor p :=
  inv_pos.mpr (sub_pos.mpr (inv_prime_lt_one hp))

theorem eulerFactor_one_le {p : ℕ} (hp : p.Prime) : 1 ≤ eulerFactor p := by
  unfold eulerFactor
  apply (one_le_inv₀ (sub_pos.mpr (inv_prime_lt_one hp))).mpr
  have h : 0 ≤ (p : ℝ)⁻¹ := by positivity
  linarith

theorem log_le_eulerProd (z : ℕ) :
    Real.log z ≤ ∏ p ∈ Nat.primesLE z, eulerFactor p := by
  classical
  let f : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹
  let s := Nat.primesLE z
  have hf1 : f 1 = 1 := by simp [f]
  have hfm {m n : ℕ} (_ : m.Coprime n) : f (m * n) = f m * f n := by simp [f, mul_comm]
  have hg {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ ↦ ‖f (p ^ k)‖) := by
    simpa [f, inv_pow, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (p : ℝ) by positivity)] using
      (summable_geometric_of_lt_one (show 0 ≤ (p : ℝ)⁻¹ by positivity) (inv_prime_lt_one hp))
  obtain ⟨habs, hsum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf1 (@hfm) (@hg) s
  have hsum' : Summable (fun n : Nat.factoredNumbers s ↦ f n) := habs.of_norm
  have hprod : (∑' n : Nat.factoredNumbers s, f n) = ∏ p ∈ s, eulerFactor p := by
    rw [hsum.tsum_eq, filter_true_of_mem (fun p hp ↦ Nat.prime_of_mem_primesLE hp)]
    refine prod_congr rfl (fun p hp ↦ ?_)
    simpa [f, eulerFactor, inv_pow] using
      (tsum_geometric_of_lt_one (show 0 ≤ (p : ℝ)⁻¹ by positivity)
        (inv_prime_lt_one (Nat.prime_of_mem_primesLE hp)))
  let lift : (Icc 1 z : Finset ℕ) → Nat.factoredNumbers s := fun n ↦
    ⟨n.val, Nat.mem_factoredNumbers.mpr
      ⟨by have := (mem_Icc.mp n.property).1; omega, fun p hp ↦
        Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd (by have := (mem_Icc.mp n.property).1; omega)
            (Nat.dvd_of_mem_primeFactorsList hp)).trans (mem_Icc.mp n.property).2,
            Nat.prime_of_mem_primeFactorsList hp⟩⟩⟩
  have hLift : Function.Injective lift := by
    intro x y h
    exact Subtype.ext (congrArg (fun n : Nat.factoredNumbers s ↦ n.val) h)
  calc
    Real.log z ≤ (harmonic z : ℝ) := by simpa using log_le_harmonic_floor (z : ℝ) (Nat.cast_nonneg z)
    _ = ∑ n ∈ Icc 1 z, f n := by simp [harmonic_eq_sum_Icc, f]
    _ = ∑ n ∈ (Icc 1 z).attach.image lift, f (n : ℕ) := by
      rw [sum_image hLift.injOn, sum_attach]
    _ ≤ ∑' n : Nat.factoredNumbers s, f n :=
      hsum'.sum_le_tsum _ (fun n _ ↦ by dsimp [f]; positivity)
    _ = _ := hprod

theorem euler_cube_le_one_add_weight {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    eulerFactor p ^ 3 ≤ 1 + primeWeight p := by
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  have hx₀ : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hx₁ : (p : ℝ)⁻¹ < 1 := inv_prime_lt_one hp
  have hy : 0 < 1 - 3 * (p : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  have h : 1 - 3 * (p : ℝ)⁻¹ ≤ (1 - (p : ℝ)⁻¹) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg ((p : ℝ)⁻¹)) (show 0 ≤ 3 - (p : ℝ)⁻¹ by linarith)]
  have heq : (1 - 3 * (p : ℝ)⁻¹)⁻¹ = 1 + primeWeight p := by
    rw [← div_eq_mul_inv, primeWeight]
    have hp₀ : (p : ℝ) ≠ 0 := by positivity
    have h₀ : (p : ℝ) - 3 ≠ 0 := by linarith
    field_simp; ring
  rw [← heq, eulerFactor, inv_pow]
  exact (inv_le_inv₀ (pow_pos (sub_pos.mpr hx₁) _) hy).mpr h

theorem large_prime_mod_six {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h₂ : ¬2 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h' | h' <;> omega
  have h₃ : ¬3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h' | h' <;> omega
  rw [Nat.dvd_iff_mod_eq_zero] at h₂ h₃
  omega

theorem card_large_primes_le {s : Finset ℕ} {m : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p ∧ p ≤ m) :
    s.card ≤ (m - 4) / 3 := by
  refine (card_le_card_of_injOn (t := range ((m - 4) / 3))
    (fun p : ℕ ↦ (p - 4) / 3 - 1) ?_ ?_).trans_eq (card_range _)
  · intro p hp
    obtain ⟨_, hp7, hpm⟩ := hs p hp
    apply mem_range.mpr
    change (p - 4) / 3 - 1 < (m - 4) / 3
    omega
  · intro p hp q hq h
    have hp' := large_prime_mod_six (hs p hp).1 (hs p hp).2.1
    have hq' := large_prime_mod_six (hs q hq).1 (hs q hq).2.1
    have := (hs p hp).2.1
    have := (hs q hq).2.1
    dsimp only at h
    omega

/-- The loss from discarding primes dividing a gap product is at most logarithmic. -/
theorem prod_euler_cube_le_card_add_one (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p) :
    ∏ p ∈ s, eulerFactor p ^ 3 ≤ (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have hp : p ∉ s := fun h ↦ (lt_irrefl _ (hmax p h))
    have hs' : ∀ q ∈ s, q.Prime ∧ 7 ≤ q := fun q hq ↦ hs q (mem_insert_of_mem hq)
    have hpp := hs p (mem_insert_self _ _)
    have hcard := card_large_primes_le (s := insert p s) (m := p) (fun q hq ↦
      ⟨(hs q hq).1, (hs q hq).2, (mem_insert.mp hq).elim (fun h ↦ h.le) (fun h ↦ (hmax q h).le)⟩)
    rw [card_insert_of_notMem hp] at hcard
    have hpn : 3 * (s.card + 2) ≤ p := by omega
    have hpr : 3 * ((s.card : ℝ) + 2) ≤ p := by exact_mod_cast hpn
    have hpReal : 0 < (p : ℝ) := by exact_mod_cast hpp.1.pos
    have hinv : 3 * (p : ℝ)⁻¹ ≤ 1 / ((s.card : ℝ) + 2) := by
      rw [← div_eq_mul_inv]
      exact (div_le_div_iff₀ hpReal (by positivity)).mpr (by simpa using hpr)
    have hdiv : ((s.card : ℝ) + 1) / ((s.card : ℝ) + 2) ≤ (1 - (p : ℝ)⁻¹) ^ 3 := by
      have h₁ : ((s.card : ℝ) + 1) / ((s.card : ℝ) + 2) = 1 - 1 / ((s.card : ℝ) + 2) := by
        field_simp; ring
      rw [h₁]
      have h₂ := inv_prime_lt_one hpp.1
      nlinarith [mul_nonneg (sq_nonneg ((p : ℝ)⁻¹)) (show 0 ≤ 3 - (p : ℝ)⁻¹ by linarith)]
    have hbound : eulerFactor p ^ 3 * ((s.card : ℝ) + 1) ≤ (s.card : ℝ) + 2 := by
      unfold eulerFactor
      rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (pow_pos (sub_pos.mpr (inv_prime_lt_one hpp.1)) _)]
      have h := (div_le_iff₀ (show 0 < (s.card : ℝ) + 2 by positivity)).mp hdiv
      rwa [mul_comm] at h
    rw [prod_insert hp, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    exact (mul_le_mul_of_nonneg_left (ih hs') (pow_nonneg (eulerFactor_pos hpp.1).le _)).trans
      (by simpa only [add_assoc, one_add_one_eq_two] using hbound)

theorem card_primeFactors_log {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
  have hpow : 2 ^ n.primeFactors.card ≤ n := calc
    _ = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod' (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hlog := Real.log_le_log (show 0 < ((2 ^ n.primeFactors.card : ℕ) : ℝ) by positivity)
    (show ((2 ^ n.primeFactors.card : ℕ) : ℝ) ≤ n by exact_mod_cast hpow)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hlog

def allMass (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 + primeWeight p)

theorem sum_mass_eq (s : Finset ℕ) : ∑ t ∈ s.powerset, mass t = allMass s := by
  induction s using Finset.induction with
  | empty => simp [mass, allMass]
  | insert p s hp ih =>
    rw [sum_powerset_insert hp,
      show allMass (insert p s) = (1 + primeWeight p) * allMass s from prod_insert hp]
    have hw : ∑ t ∈ s.powerset, mass (insert p t) =
        primeWeight p * ∑ t ∈ s.powerset, mass t := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      exact prod_insert (notMem_mono (mem_powerset.mp ht) hp)
    rw [hw, ih]
    ring

theorem mass_log_sum (s : Finset ℕ) (hs : ∀ p ∈ s, 7 ≤ p) :
    ∑ t ∈ s.powerset, mass t * Real.log (modulus t) =
      allMass s * ∑ p ∈ s, (3 / (p : ℝ)) * Real.log p := by
  induction s using Finset.induction with
  | empty => simp [mass, allMass, modulus]
  | insert p s hp ih =>
    have hs' : ∀ q ∈ s, 7 ≤ q := fun q hq ↦ hs q (mem_insert_of_mem hq)
    have hp7 := hs p (mem_insert_self _ _)
    have hp7' : (7 : ℝ) ≤ p := by exact_mod_cast hp7
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hpden : (p : ℝ) - 3 ≠ 0 := by linarith
    have hshift : ∑ t ∈ s.powerset, mass (insert p t) * Real.log (modulus (insert p t)) =
        primeWeight p * (Real.log p * allMass s +
          ∑ t ∈ s.powerset, mass t * Real.log (modulus t)) := by
      rw [mul_add, ← sum_mass_eq s]
      simp_rw [mul_sum]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro t ht
      have hpt := notMem_mono (mem_powerset.mp ht) hp
      have hmod : 0 < modulus t := prod_pos (fun q hq ↦ by
        have := hs' q (mem_powerset.mp ht hq)
        omega)
      have hmod' : (modulus t : ℝ) ≠ 0 := by exact_mod_cast hmod.ne'
      rw [show mass (insert p t) = primeWeight p * mass t from prod_insert hpt,
        show modulus (insert p t) = p * modulus t from prod_insert hpt,
        Nat.cast_mul, Real.log_mul hp0 hmod']
      ring
    rw [sum_powerset_insert hp, hshift, ih hs',
      show allMass (insert p s) = (1 + primeWeight p) * allMass s from prod_insert hp,
      sum_insert hp, primeWeight]
    field_simp; ring

theorem log_prime_sum_dyadic (j : ℕ) :
    ∑ p ∈ Nat.primesLE (2 ^ j), Real.log p / (p : ℝ) ≤
      (j : ℝ) * (2 * Real.log 4) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let s := Nat.primesLE (2 ^ j)
    let t := Nat.primesLE (2 ^ (j + 1))
    have hst : s ⊆ t := Nat.primesLE_mono (pow_right_mono₀ (by decide : 1 ≤ (2 : ℕ)) (Nat.le_succ _))
    have hpart : ∑ p ∈ t \ s, Real.log p / (p : ℝ) ≤ 2 * Real.log 4 := calc
      _ ≤ ∑ p ∈ t \ s, Real.log p / ((2 ^ j : ℕ) : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hprime := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
        have hgt : 2 ^ j < p := by
          by_contra! hh
          exact (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hh, hprime⟩)
        exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _)
          (by positivity) (by exact_mod_cast hgt.le)
      _ ≤ ∑ p ∈ t, Real.log p / ((2 ^ j : ℕ) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ ↦
          div_nonneg (Real.log_natCast_nonneg _) (by positivity))
      _ = Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, sum_div]
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity)).mpr
        calc
          _ ≤ Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) :=
            Chebyshev.theta_le_log4_mul_x (by positivity)
          _ = _ := by rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
    simp only [Nat.cast_succ]
    change (∑ p ∈ t, Real.log p / (p : ℝ)) ≤ ((j : ℝ) + 1) * (2 * Real.log 4)
    have hs := sum_sdiff hst (f := fun p : ℕ ↦ Real.log p / (p : ℝ))
    change (∑ p ∈ s, Real.log p / (p : ℝ)) ≤ (j : ℝ) * (2 * Real.log 4) at ih
    linarith

/-- The average log modulus bounds the mass removed by truncation. -/
theorem half_allMass_le {s : Finset ℕ} (j : ℕ) (hj : 0 < j)
    (hs : s ⊆ Nat.primesLE (2 ^ j)) (hs7 : ∀ p ∈ s, 7 ≤ p) :
    allMass s ≤ 2 * sieveMass s (2 ^ (24 * j)) := by
  let R : ℕ := 2 ^ (24 * j)
  let T := shortSets s R
  have hm (t : Finset ℕ) (ht : t ∈ s.powerset) : 0 ≤ mass t :=
    prod_nonneg (fun p hp ↦ primeWeight_nonneg (hs7 p (mem_powerset.mp ht hp)))
  have hA : 0 ≤ allMass s := by
    rw [← sum_mass_eq]
    exact sum_nonneg hm
  have hR : 0 < Real.log (R : ℝ) := by
    change 0 < Real.log (((2 ^ (24 * j) : ℕ) : ℝ))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_pos (by exact_mod_cast Nat.mul_pos (by decide : 0 < 24) hj) (Real.log_pos (by norm_num))
  have hlog : ∑ p ∈ s, (3 / (p : ℝ)) * Real.log p ≤ Real.log (R : ℝ) / 2 := by
    calc
      _ = 3 * ∑ p ∈ s, Real.log p / (p : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl (fun p _ ↦ ?_)
        ring
      _ ≤ 3 * ∑ p ∈ Nat.primesLE (2 ^ j), Real.log p / (p : ℝ) := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ ↦
          div_nonneg (Real.log_natCast_nonneg p) (by positivity))) (by norm_num)
      _ ≤ 3 * ((j : ℝ) * (2 * Real.log 4)) := by
        exact mul_le_mul_of_nonneg_left (log_prime_sum_dyadic j) (by norm_num)
      _ = _ := by
        change _ = Real.log (((2 ^ (24 * j) : ℕ) : ℝ)) / 2
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        ring
  have htrace : ∑ t ∈ s.powerset \ T, mass t * Real.log (R : ℝ) ≤
      allMass s * (Real.log (R : ℝ) / 2) := calc
    _ ≤ ∑ t ∈ s.powerset \ T, mass t * Real.log (modulus t) := by
      apply sum_le_sum
      intro t ht
      have ht' := mem_sdiff.mp ht
      have hlt : R < modulus t := by
        by_contra! h
        exact ht'.2 (mem_filter.mpr ⟨ht'.1, h⟩)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)) (hm t ht'.1)
    _ ≤ ∑ t ∈ s.powerset, mass t * Real.log (modulus t) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun t ht _ ↦
        mul_nonneg (hm t ht) (Real.log_natCast_nonneg _))
    _ ≤ _ := by rw [mass_log_sum s hs7]; exact mul_le_mul_of_nonneg_left hlog hA
  rw [← sum_mul, show allMass s * (Real.log (R : ℝ) / 2) =
    (allMass s / 2) * Real.log (R : ℝ) by ring] at htrace
  have htail := (mul_le_mul_iff_left₀ hR).mp htrace
  have hsum := sum_sdiff (show T ⊆ s.powerset from filter_subset _ _) (f := mass)
  rw [sum_mass_eq] at hsum
  change _ ≤ 2 * ∑ t ∈ T, mass t
  linarith

def goodPrimes (z a b : ℕ) : Finset ℕ :=
  ((Nat.primesLE z).filter (7 ≤ ·)).filter (fun p ↦ ¬ p ∣ a * b * (a + b))

theorem mem_goodPrimes {z a b p : ℕ} (hp : p ∈ goodPrimes z a b) :
    p ≤ z ∧ p.Prime ∧ 7 ≤ p ∧ ¬ p ∣ a * b * (a + b) := by
  rcases mem_filter.mp hp with ⟨h, hd⟩
  rcases mem_filter.mp h with ⟨h', h7⟩
  exact ⟨Nat.le_of_mem_primesLE h', Nat.prime_of_mem_primesLE h', h7, hd⟩

theorem good_mass_bound (z a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (z : ℝ) ^ 3 ≤
      (8 : ℝ) ^ 7 * (1 + Real.log (a * b * (a + b) : ℕ) / Real.log 2) *
        allMass (goodPrimes z a b) := by
  let s := Nat.primesLE z
  let D := a * b * (a + b)
  let sm := s.filter (fun p ↦ ¬7 ≤ p)
  let big := s.filter (7 ≤ ·)
  let bad := big.filter (fun p ↦ p ∣ D)
  let good := goodPrimes z a b
  have hD : 0 < D := by dsimp [D]; positivity
  let e := fun p ↦ eulerFactor p ^ 3
  have hsm : ∏ p ∈ sm, e p ≤ (8 : ℝ) ^ 7 := by
    have hsub : sm ⊆ range 7 := by
      intro p hp
      have hh := (mem_filter.mp hp).2
      exact mem_range.mpr (by omega)
    have hcard : sm.card ≤ 7 := by simpa using card_le_card hsub
    calc
      _ ≤ ∏ _p ∈ sm, (8 : ℝ) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact pow_nonneg (eulerFactor_pos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).le _
        · intro p hp
          have hpp := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
          have hpp' : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hInv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
            (inv_le_inv₀ (by positivity) (by positivity)).mpr hpp'
          have he : eulerFactor p ≤ 2 := by
            unfold eulerFactor
            calc
              _ ≤ ((2 : ℝ)⁻¹)⁻¹ := (inv_le_inv₀ (sub_pos.mpr (inv_prime_lt_one hpp))
                (by norm_num)).mpr (by norm_num at hInv ⊢; linarith)
              _ = _ := inv_inv _
          dsimp [e]
          calc
            _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (eulerFactor_pos hpp).le he 3
            _ = _ := by norm_num
      _ = (8 : ℝ) ^ sm.card := prod_const _
      _ ≤ _ := pow_right_mono₀ (by norm_num) hcard
  have hbadsub : bad ⊆ D.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hp).1).1,
      (mem_filter.mp hp).2, hD.ne'⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbad : ∏ p ∈ bad, e p ≤ 1 + Real.log (D : ℝ) / Real.log 2 := calc
    _ ≤ (bad.card : ℝ) + 1 := prod_euler_cube_le_card_add_one _ (fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors (hbadsub hp), (mem_filter.mp (mem_filter.mp hp).1).2⟩)
    _ ≤ _ := by
      have hcard : (bad.card : ℝ) ≤ D.primeFactors.card := by exact_mod_cast card_le_card hbadsub
      have hlog := (le_div_iff₀ hlog2).mpr (card_primeFactors_log hD)
      linarith
  have hgood : ∏ p ∈ good, e p ≤ allMass good := by
    apply Finset.prod_le_prod
    · intro p hp
      exact pow_nonneg (eulerFactor_pos (mem_goodPrimes hp).2.1).le _
    · intro p hp
      exact euler_cube_le_one_add_weight (mem_goodPrimes hp).2.1 (mem_goodPrimes hp).2.2.1
  have hsplit : (∏ p ∈ s, e p) = (∏ p ∈ sm, e p) * (∏ p ∈ bad, e p) * ∏ p ∈ good, e p := by
    have h₁ : (∏ p ∈ big, e p) * (∏ p ∈ sm, e p) = ∏ p ∈ s, e p :=
      prod_filter_mul_prod_filter_not s (7 ≤ ·) e
    have h₂ : (∏ p ∈ bad, e p) * (∏ p ∈ good, e p) = ∏ p ∈ big, e p :=
      prod_filter_mul_prod_filter_not big (fun p ↦ p ∣ D) e
    rw [← h₁, ← h₂]
    ring
  have hnon {p : ℕ} (hp : p.Prime) : 0 ≤ e p := pow_nonneg (eulerFactor_pos hp).le _
  calc
    _ ≤ (∏ p ∈ s, eulerFactor p) ^ 3 :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg _) (log_le_eulerProd z) _
    _ = ∏ p ∈ s, e p := by rw [prod_pow]
    _ = _ := hsplit
    _ ≤ _ := by
      exact mul_le_mul
        (mul_le_mul hsm hbad (prod_nonneg (fun p hp ↦ hnon (Nat.prime_of_mem_primeFactors (hbadsub hp))))
          (by positivity))
        hgood (prod_nonneg (fun p hp ↦ hnon (mem_goodPrimes hp).2.1))
        (mul_nonneg (by positivity) (add_nonneg zero_le_one
          (div_nonneg (Real.log_natCast_nonneg D) hlog2.le)))

/-- Consecutive endpoints are far enough apart to use both Chebyshev bounds. -/
def scale (j : ℕ) : ℕ := 2 ^ (128 * j)

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_succ (j : ℕ) : scale (j + 1) = scale j * 2 ^ 128 := by
  simp [scale, Nat.mul_add, pow_add]

theorem scale_strict : StrictMono scale := by
  intro i j hij
  unfold scale
  exact pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))
    (Nat.mul_lt_mul_of_pos_left hij (by decide))

theorem log_two_half_le : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
  norm_num at h ⊢
  linarith

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
  norm_num at h
  exact h

theorem log_scale (j : ℕ) : Real.log (scale j : ℝ) = 128 * (j : ℝ) * Real.log 2 := by
  simp [scale, Nat.cast_pow, Real.log_pow]

theorem succ_le_dyadic (j : ℕ) : j + 1 ≤ (2 : ℕ) ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

theorem scale_succ_large (j : ℕ) : (j + 1) * 2 ^ 128 ≤ scale (j + 1) := by
  rw [scale_succ]
  exact Nat.mul_le_mul_right _ ((succ_le_dyadic j).trans
    (pow_right_mono₀ (by decide : 1 ≤ (2 : ℕ)) (show j ≤ 128 * j by omega)))

def logBlock (j : ℕ) : ℝ := 1 + Real.log ((j : ℝ) + 1)

theorem logBlock_one_le (j : ℕ) : 1 ≤ logBlock j := by
  unfold logBlock
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]))

theorem logBlock_pos (j : ℕ) : 0 < logBlock j :=
  zero_lt_one.trans_le (logBlock_one_le j)

def gapCap (j : ℕ) : ℕ := 8192 * (j + 1)

def tripleStarts (j a b : ℕ) : Finset ℕ :=
  (Ico (scale j) (scale (j + 1))).filter
    (fun n ↦ n.Prime ∧ (n + a).Prime ∧ (n + (a + b)).Prime)

def tripleConstant : ℝ := 4 ^ 3 * 2 * 8 ^ 7 * 41 + 1

theorem tripleConstant_pos : 0 < tripleConstant := by unfold tripleConstant; positivity

/-- A uniform count in the short range of offsets needed for the gap comparison. -/
theorem tripleStarts_card_le {j a b : ℕ} (hj : 0 < j)
    (ha : 0 < a) (hb : 0 < b) (haD : a ≤ gapCap j) (hbD : b ≤ gapCap j) :
    ((tripleStarts j a b).card : ℝ) ≤
      tripleConstant * logBlock j * (scale (j + 1) : ℝ) / ((j : ℝ) + 1) ^ 3 := by
  let J := (j : ℝ) + 1
  let X := scale (j + 1)
  let z : ℕ := 2 ^ j
  let R : ℕ := 2 ^ (24 * j)
  let s := goodPrimes z a b
  let D := a * b * (a + b)
  let G := sieveMass s R
  let K : ℝ := 4 ^ 3 * 2 * 8 ^ 7 * 41
  have hJ : 0 < J := by dsimp [J]; positivity
  have hR : 1 ≤ R := one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
  have hs {p : ℕ} (hp : p ∈ s) := mem_goodPrimes hp
  have hG : 0 < G := zero_lt_one.trans_le (sieveMass_one_le (fun p hp ↦ (hs hp).2.2.1) hR)
  have hsieve : ((tripleStarts j a b).card : ℝ) ≤ (X : ℝ) / G + (R : ℝ) ^ 4 := by
    apply sieve_count_le s X R hR (fun p hp ↦ (hs hp).2) (tripleStarts j a b)
    · intro n hn
      exact mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
    · intro n hn p hp hd
      obtain ⟨h₁, h₂, h₃⟩ := (mem_filter.mp hn).2
      have hn' : z < n := calc
        _ < scale j := pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)) (by omega)
        _ ≤ _ := (mem_Ico.mp (mem_filter.mp hn).1).1
      have h := (hs hp).1
      have hne1 := (hs hp).2.1.ne_one
      have hnot {m : ℕ} (hm : m.Prime) (hm' : n ≤ m) : ¬ p ∣ m := by
        intro hd
        have hh : p = m := ((Nat.dvd_prime hm).mp hd).resolve_left hne1
        omega
      rcases (hs hp).2.1.dvd_mul.mp hd with h' | h'
      · rcases (hs hp).2.1.dvd_mul.mp h' with h' | h'
        · exact hnot h₁ le_rfl h'
        · exact hnot h₂ (by omega) h'
      · exact hnot h₃ (by omega) h'
  have hlogD : 1 + Real.log (D : ℝ) / Real.log 2 ≤ 41 * logBlock j := by
    have hD : 0 < D := by dsimp [D]; positivity
    have hDle : D ≤ 2 ^ 40 * (j + 1) ^ 3 := calc
      _ ≤ gapCap j * gapCap j * (gapCap j + gapCap j) := by
        dsimp [D]
        gcongr
      _ = _ := by unfold gapCap; ring
    have ht := Real.log_le_log (show (0 : ℝ) < D by exact_mod_cast hD)
      (show (D : ℝ) ≤ 2 ^ 40 * J ^ 3 by dsimp [J]; exact_mod_cast hDle)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at ht
    have hlogJ : 0 ≤ Real.log J := Real.log_nonneg (by dsimp [J]; linarith [Nat.cast_nonneg (α := ℝ) j])
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfrac : 3 * Real.log J ≤ (6 * Real.log J) * Real.log 2 := by
      nlinarith only [mul_nonneg hlogJ (sub_nonneg.mpr log_two_half_le)]
    have hquot : Real.log (D : ℝ) / Real.log 2 ≤ 40 + 6 * Real.log J := by
      apply (div_le_iff₀ hlog2).mpr
      push_cast at ht
      nlinarith only [ht, hfrac]
    change 1 + Real.log (D : ℝ) / Real.log 2 ≤ 41 * (1 + Real.log J)
    linarith
  have hlogz : J / 4 ≤ Real.log (z : ℝ) := by
    change J / 4 ≤ Real.log (((2 ^ j : ℕ) : ℝ))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h := mul_le_mul_of_nonneg_left log_two_half_le (Nat.cast_nonneg j)
    dsimp [J]
    linarith
  have hhalf : allMass s ≤ 2 * G :=
    half_allMass_le j hj (fun p hp ↦ Nat.mem_primesLE.mpr ⟨(hs hp).1, (hs hp).2.1⟩)
      (fun p hp ↦ (hs hp).2.2.1)
  have hA : 0 ≤ allMass s := prod_nonneg (fun p hp ↦ by
    have := primeWeight_nonneg (hs hp).2.2.1
    linarith)
  have hlower : J ^ 3 ≤ K * logBlock j * G := calc
    _ = (4 : ℝ) ^ 3 * (J / 4) ^ 3 := by ring
    _ ≤ (4 : ℝ) ^ 3 * Real.log (z : ℝ) ^ 3 := by gcongr
    _ ≤ (4 : ℝ) ^ 3 * ((8 : ℝ) ^ 7 * (1 + Real.log (D : ℝ) / Real.log 2) *
        allMass s) := by
      apply mul_le_mul_of_nonneg_left (good_mass_bound z a b ha hb) (by positivity)
    _ ≤ (4 : ℝ) ^ 3 * ((8 : ℝ) ^ 7 * (41 * logBlock j) * (2 * G)) := by
      have hL := logBlock_pos j
      have hDlog : 0 ≤ Real.log (D : ℝ) := Real.log_natCast_nonneg _
      gcongr
    _ = _ := by dsimp [K]; ring
  have hmain : (X : ℝ) / G ≤ K * logBlock j * X / J ^ 3 := by
    apply (div_le_div_iff₀ hG (pow_pos hJ _)).mpr
    calc
      (X : ℝ) * J ^ 3 ≤ (X : ℝ) * (K * logBlock j * G) :=
        mul_le_mul_of_nonneg_left hlower (Nat.cast_nonneg _)
      _ = _ := by ring
  have herror : (R : ℝ) ^ 4 ≤ (X : ℝ) / J ^ 3 := by
    apply (le_div_iff₀ (pow_pos hJ _)).mpr
    have hN : R ^ 4 * (j + 1) ^ 3 ≤ X := calc
      _ ≤ R ^ 4 * (2 ^ j) ^ 3 := by gcongr; exact succ_le_dyadic j
      _ = 2 ^ (99 * j) := by
        dsimp [R]
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        omega
      _ ≤ _ := pow_right_mono₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
    dsimp [J]
    exact_mod_cast hN
  have herror' : (R : ℝ) ^ 4 ≤ logBlock j * (X : ℝ) / J ^ 3 :=
    herror.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (logBlock_one_le j)) (pow_nonneg hJ.le _))
  calc
    _ ≤ (X : ℝ) / G + (R : ℝ) ^ 4 := hsieve
    _ ≤ K * logBlock j * X / J ^ 3 + logBlock j * X / J ^ 3 := add_le_add hmain herror'
    _ = _ := by dsimp [tripleConstant, K, J, X]; ring

def blockStart (j : ℕ) : ℕ := (scale j).primeCounting'

def blockSize (j : ℕ) : ℕ := blockStart (j + 1) - blockStart j - 2

def blockGap (j i : ℕ) : ℕ := gap (blockStart j + i)

theorem block_left (j i : ℕ) : scale j ≤ primeAt (blockStart j + i) :=
  (Nat.le_nth_count primeInfinite (scale j)).trans (primeAt_strict.monotone (Nat.le_add_right _ _))

theorem block_right {j i : ℕ} (hi : i < blockSize j) :
    primeAt (blockStart j + i + 2) < scale (j + 1) := by
  apply Nat.nth_lt_of_lt_count
  change blockStart j + i + 2 < blockStart (j + 1)
  unfold blockSize at hi
  omega

theorem block_middle {j i : ℕ} (hi : i < blockSize j) :
    scale j ≤ primeAt (blockStart j + i + 1) ∧
      primeAt (blockStart j + i + 1) < scale (j + 1) := by
  constructor
  · exact (block_left j i).trans (primeAt_strict.monotone (by omega))
  · exact (primeAt_strict.monotone (show blockStart j + i + 1 ≤ blockStart j + i + 2 by omega)).trans_lt
      (block_right hi)

theorem block_sum_gaps_le (j : ℕ) (k : ℕ) (hk : k ≤ 1) :
    ∑ i ∈ range (blockSize j), blockGap j (i + k) ≤ scale (j + 1) := by
  by_cases h : blockSize j = 0
  · simp [h]
  have heq (i : ℕ) : blockGap j (i + k) = gap (blockStart j + k + i) := by
    unfold blockGap
    congr 1
    omega
  simp_rw [heq]
  rw [sum_gaps]
  have hr := block_right (j := j) (i := blockSize j - 1) (by omega)
  exact (Nat.sub_le _ _).trans
    ((primeAt_strict.monotone (show blockStart j + k + blockSize j ≤
      blockStart j + (blockSize j - 1) + 2 by omega)).trans hr.le)

theorem scale_tendsto : Tendsto (fun j : ℕ ↦ (scale j : ℝ)) atTop atTop := by
  simp_rw [scale, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ) ^ 128)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem blockSize_lower : ∀ᶠ j in atTop,
    (scale (j + 1) : ℝ) / (1024 * ((j : ℝ) + 1)) ≤ (blockSize j : ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hUpper := scale_tendsto.eventually (Chebyshev.eventually_primeCounting_le hlog)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hUpper] with j hj hπ
  let J := (j : ℝ) + 1
  let X := scale (j + 1)
  let Y := scale j
  have hJ : 0 < J := by dsimp [J]; positivity
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hX : 0 < (X : ℝ) := by exact_mod_cast scale_pos (j + 1)
  have hY : 0 < (Y : ℝ) := by exact_mod_cast scale_pos j
  have hXp : (1 : ℝ) ≤ X := by exact_mod_cast (scale_pos (j + 1))
  have huge : J * ((2 : ℝ) ^ 128) ≤ (X : ℝ) := by
    dsimp [J, X]
    exact_mod_cast scale_succ_large j
  have hbig : 3072 * J ≤ X := calc
    _ ≤ ((2 : ℝ) ^ 128) * J :=
      mul_le_mul_of_nonneg_right (by norm_num : (3072 : ℝ) ≤ (2 : ℝ) ^ 128) hJ.le
    _ = J * ((2 : ℝ) ^ 128) := mul_comm _ _
    _ ≤ _ := huge
  have hlX : Real.log (X : ℝ) = (128 * J) * Real.log 2 := by
    dsimp [X, J]
    rw [log_scale, Nat.cast_add, Nat.cast_one]
  have hlY : Real.log (Y : ℝ) = (128 * (j : ℝ)) * Real.log 2 := log_scale _
  have hmainlog : Real.log ((X : ℝ) + 1) ≤ (X : ℝ) * Real.log 2 / 2 := calc
    _ ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (add_pos hX zero_lt_one) (by
      linarith only [hXp])
    _ = (1 + 128 * J) * Real.log 2 := by rw [Real.log_mul (by norm_num) hX.ne', hlX]; ring
    _ ≤ _ := by
      have hJ' : 1 ≤ J := by dsimp [J]; linarith only [Nat.cast_nonneg (α := ℝ) j]
      calc
        _ ≤ ((X : ℝ) / 2) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hJ', hbig]) hlog.le
        _ = _ := by ring
  have hUpper' : ((Y.primeCounting : ℕ) : ℝ) ≤ (X : ℝ) / (512 * J) := by
    have hπY : (Y.primeCounting : ℝ) ≤
        (Real.log 4 + Real.log 2) * (Y : ℝ) / Real.log (Y : ℝ) := by
      simpa only [Nat.floor_natCast] using hπ
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, hlY] at hπY
    simp only [Nat.cast_ofNat] at hπY
    have hEq : (2 * Real.log 2 + Real.log 2) * (Y : ℝ) / (128 * (j : ℝ) * Real.log 2) =
        3 * (Y : ℝ) / (128 * (j : ℝ)) := by
      have hj₀ : (j : ℝ) ≠ 0 := by linarith only [hj']
      field_simp [hj₀, hlog.ne']
      ring
    have hxy : (X : ℝ) = Y * (2 : ℝ) ^ 128 := by
      change (scale (j + 1) : ℝ) = (scale j : ℝ) * (2 : ℝ) ^ 128
      simp only [scale_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hEq] at hπY
    refine hπY.trans ?_
    have hjpos : 0 < (j : ℝ) := zero_lt_one.trans_le hj'
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hjpos) (mul_pos (by norm_num) hJ)).mpr
    have hcoef : 3 * (512 * J) ≤ (2 : ℝ) ^ 128 * (128 * (j : ℝ)) := calc
      _ ≤ 3072 * (j : ℝ) := by dsimp only [J]; linarith only [hj']
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    calc
      _ = (Y : ℝ) * (3 * (512 * J)) := by ring
      _ ≤ (Y : ℝ) * ((2 : ℝ) ^ 128 * (128 * (j : ℝ))) := mul_le_mul_of_nonneg_left hcoef hY.le
      _ = _ := by rw [hxy]; ring
  have hLower' : (X : ℝ) / (256 * J) ≤ (X.primeCounting : ℝ) := by
    refine le_trans ?_ (Chebyshev.pi_ge X)
    have hden : 0 < Real.log (X : ℝ) := by rw [hlX]; exact mul_pos (mul_pos (by norm_num) hJ) hlog
    have h256 : 0 < 256 * J := mul_pos (by norm_num) hJ
    apply (div_le_div_iff₀ h256 hden).mpr
    calc
      _ = ((X : ℝ) * Real.log 2 / 2) * (256 * J) := by rw [hlX]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hmainlog]) h256.le
  have hcount : (X.primeCounting : ℝ) ≤ (X.primeCounting' : ℝ) + 1 := by
    exact_mod_cast (show X.primeCounting ≤ X.primeCounting' + 1 by
      simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
      split_ifs <;> omega)
  have hcount' : (Y.primeCounting' : ℝ) ≤ Y.primeCounting := by
    exact_mod_cast (Nat.monotone_primeCounting' (Nat.le_succ Y) :
      Y.primeCounting' ≤ Y.primeCounting)
  have haux : (X.primeCounting' : ℝ) ≤ (blockSize j : ℝ) + (Y.primeCounting' : ℝ) + 2 := by
    exact_mod_cast (show X.primeCounting' ≤ blockSize j + Y.primeCounting' + 2 by
      change blockStart (j + 1) ≤ blockSize j + blockStart j + 2
      unfold blockSize
      omega)
  have hsmall : (3 : ℝ) ≤ (X : ℝ) / (1024 * J) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hJ)).mpr
    linarith only [hbig]
  have heq1 : (X : ℝ) / (256 * J) = 4 * ((X : ℝ) / (1024 * J)) := by field_simp [hJ.ne']; ring
  have heq2 : (X : ℝ) / (512 * J) = 2 * ((X : ℝ) / (1024 * J)) := by field_simp [hJ.ne']; ring
  rw [heq1] at hLower'
  rw [heq2] at hUpper'
  change (X : ℝ) / (1024 * J) ≤ (blockSize j : ℝ)
  linarith only [hcount, hcount', haux, hsmall, hLower', hUpper']

theorem card_large_terms (g : ℕ → ℕ) (N D : ℕ) :
    D * ((range N).filter (fun i ↦ D < g i)).card ≤ ∑ i ∈ range N, g i := by
  calc
    _ = ∑ _i ∈ (range N).filter (fun i ↦ D < g i), D := by simp [mul_comm]
    _ ≤ ∑ i ∈ (range N).filter (fun i ↦ D < g i), g i :=
      sum_le_sum (fun _ hi ↦ (mem_filter.mp hi).2.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)

set_option maxRecDepth 4000 in
theorem block_card_big (j k : ℕ) (hk : k ≤ 1) :
    (((range (blockSize j)).filter (fun i ↦ gapCap j < blockGap j (i + k))).card : ℝ) ≤
      (scale (j + 1) : ℝ) / (8192 * ((j : ℝ) + 1)) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have h := (card_large_terms (fun i ↦ blockGap j (i + k)) (blockSize j) (gapCap j)).trans
    (block_sum_gaps_le j k hk)
  have hreal : (gapCap j : ℝ) *
      (((range (blockSize j)).filter (fun i ↦ gapCap j < blockGap j (i + k))).card : ℝ) ≤
        (scale (j + 1) : ℝ) := by exact_mod_cast h
  have heq : (gapCap j : ℝ) = 8192 * ((j : ℝ) + 1) := by
    simp only [gapCap, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [← heq, mul_comm]
  exact hreal

theorem card_large_rises_real (f : ℕ → ℝ) (n : ℕ) (H D : ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ D) :
    H * (((range n).filter (fun i ↦ f i + H ≤ f (i + 1))).card : ℝ) ≤
      D * ((((range n).filter (fun i ↦ f (i + 1) < f i)).card : ℝ) + 1) := by
  classical
  have h (i : ℕ) :
      (if f i + H ≤ f (i + 1) then H else 0) ≤
        f (i + 1) - f i + (if f (i + 1) < f i then D else 0) := by
    have := (hf i).1
    have := (hf i).2
    have := (hf (i + 1)).1
    split_ifs <;> linarith
  have ht : ∑ i ∈ range n, (f (i + 1) - f i) = f n - f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have hh := sum_le_sum (s := range n) (fun i _ ↦ h i)
  rw [sum_add_distrib, ht, ← sum_filter, ← sum_filter] at hh
  simp only [sum_const, nsmul_eq_mul] at hh
  rw [mul_add, mul_one]
  linarith [(hf n).2, (hf 0).1]

def closeIndices (j : ℕ) (H : ℝ) : Finset ℕ :=
  (range (blockSize j)).filter (fun i ↦
    blockGap j i ≤ gapCap j ∧ blockGap j (i + 1) ≤ gapCap j ∧
    blockGap j i ≤ blockGap j (i + 1) ∧
    (blockGap j (i + 1) : ℝ) < (blockGap j i : ℝ) + H)

theorem mem_closeIndices {j i : ℕ} {H : ℝ} :
    i ∈ closeIndices j H ↔ i < blockSize j ∧
      blockGap j i ≤ gapCap j ∧ blockGap j (i + 1) ≤ gapCap j ∧
      blockGap j i ≤ blockGap j (i + 1) ∧
      (blockGap j (i + 1) : ℝ) < (blockGap j i : ℝ) + H := by
  simp only [closeIndices, mem_filter, mem_range]

/-- Count a finite set by injecting the fiber of each key into its own bound. -/
theorem card_le_sum_fiber_bound {α β γ : Type*} [DecidableEq β]
    (s : Finset α) (P : Finset β) (A : β → Finset γ) (f : α → β) (g : α → γ)
    (hm : ∀ i ∈ s, f i ∈ P ∧ g i ∈ A (f i)) (hg : Function.Injective g) :
    s.card ≤ ∑ a ∈ P, (A a).card := by
  have hP : Set.MapsTo f (s : Set α) (P : Set β) := fun i hi ↦ (hm i hi).1
  rw [card_eq_sum_card_fiberwise hP]
  apply sum_le_sum
  intro a _
  apply card_le_card_of_injOn g _ hg.injOn
  intro i hi
  have hx : i ∈ s ∧ f i = a := mem_filter.mp hi
  change g i ∈ A a
  simpa only [hx.2] using (hm i hx.1).2

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem closeIndices_card_le {j : ℕ} (hj : 0 < j) (H : ℝ) :
    ((closeIndices j H).card : ℝ) ≤
      (gapCap j : ℝ) * (Nat.ceil H : ℝ) *
        (tripleConstant * logBlock j * (scale (j + 1) : ℝ) / ((j : ℝ) + 1) ^ 3) := by
  let D := gapCap j
  let T := tripleConstant * logBlock j * (scale (j + 1) : ℝ) / ((j : ℝ) + 1) ^ 3
  let P := (Icc 1 D) ×ˢ (range (Nat.ceil H))
  let A (ak : ℕ × ℕ) : Finset ℕ :=
    if ak.1 + ak.2 ≤ D then tripleStarts j ak.1 (ak.1 + ak.2) else ∅
  let f (i : ℕ) : ℕ × ℕ := (blockGap j i, blockGap j (i + 1) - blockGap j i)
  let g (i : ℕ) : ℕ := primeAt (blockStart j + i)
  have hmaps : ∀ i ∈ closeIndices j H, f i ∈ P ∧ g i ∈ A (f i) := by
    intro i
    rw [mem_closeIndices (j := j) (i := i) (H := H)]
    intro hm
    have hi' : i < blockSize j := hm.1
    have haD : blockGap j i ≤ gapCap j := hm.2.1
    have hbD : blockGap j (i + 1) ≤ gapCap j := hm.2.2.1
    have hab : blockGap j i ≤ blockGap j (i + 1) := hm.2.2.2.1
    have hclose : (blockGap j (i + 1) : ℝ) < (blockGap j i : ℝ) + H := hm.2.2.2.2
    have ha : 0 < blockGap j i := gap_pos _
    have hdiff : blockGap j (i + 1) - blockGap j i < Nat.ceil H := by
      apply Nat.lt_ceil.mpr
      rw [Nat.cast_sub hab]
      linarith only [hclose]
    have heq : blockGap j i + (blockGap j (i + 1) - blockGap j i) = blockGap j (i + 1) :=
      Nat.add_sub_of_le hab
    constructor
    · simp only [f, P, mem_product, mem_Icc, mem_range]
      exact ⟨⟨ha, haD⟩, hdiff⟩
    · dsimp only [g, f, A]
      rw [heq, if_pos hbD]
      have h₁ : primeAt (blockStart j + i) + blockGap j i = primeAt (blockStart j + i + 1) :=
        primeAt_add_gap _
      have h₂ : primeAt (blockStart j + i + 1) + blockGap j (i + 1) =
          primeAt (blockStart j + i + 2) := by
        simpa only [blockGap, ← Nat.add_assoc] using primeAt_add_gap (blockStart j + (i + 1))
      have h₃ : primeAt (blockStart j + i) + (blockGap j i + blockGap j (i + 1)) =
          primeAt (blockStart j + i + 2) := by rw [← Nat.add_assoc, h₁, h₂]
      have hright : primeAt (blockStart j + i) < scale (j + 1) :=
        (primeAt_strict.monotone (Nat.le_add_right (blockStart j + i) 2)).trans_lt (block_right hi')
      simp only [tripleStarts, mem_filter, mem_Ico]
      refine ⟨⟨block_left j i, hright⟩, primeAt_prime _, ?_, ?_⟩
      · rw [h₁]; exact primeAt_prime _
      · rw [h₃]; exact primeAt_prime _
  have hInj : Function.Injective g := fun i k h ↦ Nat.add_left_cancel (primeAt_strict.injective h)
  have hbound : ∀ ak ∈ P, ((A ak).card : ℝ) ≤ T := by
    intro ak
    simp only [P, mem_product, mem_Icc, mem_range]
    intro hak
    have ha : 1 ≤ ak.1 ∧ ak.1 ≤ D := hak.1
    dsimp only [A]
    split_ifs with h
    · exact tripleStarts_card_le hj ha.1 (by omega) ha.2 h
    · simp only [card_empty, Nat.cast_zero]
      dsimp [T]
      exact div_nonneg (mul_nonneg (mul_nonneg tripleConstant_pos.le (logBlock_pos j).le)
        (Nat.cast_nonneg _)) (by positivity)
  have hcard := card_le_sum_fiber_bound (closeIndices j H) P A f g hmaps hInj
  calc
    _ ≤ ((∑ ak ∈ P, (A ak).card : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = ∑ ak ∈ P, ((A ak).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _ak ∈ P, T := sum_le_sum hbound
    _ = _ := by
      have hP : P.card = D * Nat.ceil H := by
        dsimp only [P]
        rw [card_product, Nat.card_Icc, card_range, Nat.add_sub_cancel]
      simp only [sum_const, nsmul_eq_mul, hP, Nat.cast_mul, D, T]

def strongBlock (j : ℕ) : Finset ℕ :=
  ((range (blockSize j)).filter (fun i ↦ blockGap j (i + 1) < blockGap j i)).image
    (fun i ↦ blockStart j + i)

theorem mem_strongBlock {j n : ℕ} (hn : n ∈ strongBlock j) :
    OMA.S_mo_337808.StrongPrimeIndex n ∧
      scale j ≤ primeAt (n + 1) ∧ primeAt (n + 1) < scale (j + 1) := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
  have h₁ := (mem_filter.mp hi).2
  have h₂ := mem_range.mp (mem_filter.mp hi).1
  refine ⟨(strong_iff_gap _).mpr ?_, block_middle h₂⟩
  simpa only [blockGap, ← Nat.add_assoc] using h₁

def gapConstant : ℝ := 134217728 * tripleConstant

theorem gapConstant_one_le : 1 ≤ gapConstant := by
  norm_num [gapConstant, tripleConstant]

theorem gapConstant_pos : 0 < gapConstant := zero_lt_one.trans_le gapConstant_one_le

def cutoff (j : ℕ) : ℝ := ((j : ℝ) + 1) / (gapConstant * logBlock j)

theorem cutoff_ge_one : ∀ᶠ j in atTop, 1 ≤ cutoff j := by
  have hj : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h₁ := Real.isLittleO_log_id_atTop.bound (show 0 < (1 : ℝ) / (2 * gapConstant) by
    exact div_pos one_pos (mul_pos (by norm_num) gapConstant_pos))
  have h₂ := (eventually_ge_atTop (2 * gapConstant))
  filter_upwards [hj.eventually h₁, hj.eventually h₂] with j hlog hbig
  let J := (j : ℝ) + 1
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJ' : (1 : ℝ) ≤ J := by dsimp [J]; linarith [Nat.cast_nonneg (α := ℝ) j]
  change ‖Real.log J‖ ≤ 1 / (2 * gapConstant) * ‖J‖ at hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg hJ'), Real.norm_of_nonneg hJ.le] at hlog
  have hlog' : (2 * gapConstant) * Real.log J ≤ J := by
    rw [one_div, inv_mul_eq_div] at hlog
    rw [mul_comm]
    exact (le_div_iff₀ (mul_pos (by norm_num) gapConstant_pos)).mp hlog
  unfold cutoff
  apply (le_div_iff₀ (mul_pos gapConstant_pos (logBlock_pos j))).mpr
  change 1 * (gapConstant * (1 + Real.log J)) ≤ J
  change 2 * gapConstant ≤ J at hbig
  nlinarith only [hlog', hbig]

theorem cutoff_nonneg (j : ℕ) : 0 ≤ cutoff j :=
  div_nonneg (by positivity) (mul_nonneg gapConstant_pos.le (logBlock_pos j).le)

theorem cutoff_le (j : ℕ) : cutoff j ≤ (j : ℝ) + 1 :=
  div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le gapConstant_one_le (logBlock_one_le j))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem closeIndices_cutoff_le {j : ℕ} (hj : 0 < j) (hH : 1 ≤ cutoff j) :
    ((closeIndices j (cutoff j)).card : ℝ) ≤
      (scale (j + 1) : ℝ) / (8192 * ((j : ℝ) + 1)) := by
  let J := (j : ℝ) + 1
  let H := cutoff j
  let X := scale (j + 1)
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hK := tripleConstant_pos
  have hL := logBlock_pos j
  have hceil : (Nat.ceil H : ℝ) ≤ 2 * H := by
    have h : (Nat.ceil H : ℝ) < H + 1 := Nat.ceil_lt_add_one (cutoff_nonneg j)
    have hH' : 1 ≤ H := hH
    linarith only [h, hH']
  have hcap : (gapCap j : ℝ) = 8192 * J := by
    simp only [gapCap, J, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  calc
    _ ≤ (gapCap j : ℝ) * (Nat.ceil H : ℝ) *
          (tripleConstant * logBlock j * (X : ℝ) / J ^ 3) := closeIndices_card_le hj H
    _ ≤ (8192 * J) * (2 * H) * (tripleConstant * logBlock j * (X : ℝ) / J ^ 3) := by
      rw [hcap]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hceil (mul_nonneg (by norm_num) hJ.le))
        (div_nonneg (mul_nonneg (mul_nonneg hK.le hL.le) (Nat.cast_nonneg _)) (pow_nonneg hJ.le _))
    _ = _ := by
      dsimp only [H, cutoff, gapConstant]
      change (8192 * J) * (2 * (J / (134217728 * tripleConstant * logBlock j))) *
          (tripleConstant * logBlock j * (X : ℝ) / J ^ 3) = (X : ℝ) / (8192 * J)
      field_simp [hJ.ne', hL.ne', hK.ne']
      ring

def divergenceConstant : ℝ := 2048 * 8193 * gapConstant

theorem divergenceConstant_pos : 0 < divergenceConstant :=
  mul_pos (by norm_num) gapConstant_pos

def logBlockWeight (j : ℕ) : ℝ := 1 / (((j : ℝ) + 1) * logBlock j)

theorem logBlockWeight_nonneg (j : ℕ) : 0 ≤ logBlockWeight j :=
  div_nonneg zero_le_one (mul_nonneg (by positivity) (logBlock_pos j).le)

set_option maxRecDepth 4000 in
theorem strongBlock_lower {j : ℕ} (hj : 0 < j) (hH : 1 ≤ cutoff j)
    (hsize : (scale (j + 1) : ℝ) / (1024 * ((j : ℝ) + 1)) ≤ (blockSize j : ℝ)) :
    logBlockWeight j / divergenceConstant ≤
      (((strongBlock j).card : ℝ) + 1) / (scale (j + 1) : ℝ) := by
  classical
  let J := (j : ℝ) + 1
  let X := scale (j + 1)
  let N := blockSize j
  let D := gapCap j
  let H := cutoff j
  let T := (X : ℝ) / (8192 * J)
  let g := blockGap j
  let f (i : ℕ) : ℝ := min (g i : ℝ) (D : ℝ)
  let B₁ := (range N).filter (fun i ↦ D < g i)
  let B₂ := (range N).filter (fun i ↦ D < g (i + 1))
  let S := (range N).filter (fun i ↦ g (i + 1) < g i)
  let F := (range N).filter (fun i ↦ f (i + 1) < f i)
  let U := (range N).filter (fun i ↦ f i + H ≤ f (i + 1))
  let C := closeIndices j H
  have hJ : 0 < J := by dsimp [J]; positivity
  have hX : 0 < (X : ℝ) := by exact_mod_cast scale_pos (j + 1)
  have hT : 0 ≤ T := div_nonneg hX.le (by positivity)
  have hL := logBlock_pos j
  have hK := gapConstant_pos
  have hD : (D : ℝ) = 8192 * J := by simp only [D, gapCap, J, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one]
  have hS : (strongBlock j).card = S.card :=
    card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h)
  have hB₁ : (B₁.card : ℝ) ≤ T := by simpa only [add_zero] using block_card_big j 0 (by decide)
  have hB₂ : (B₂.card : ℝ) ≤ T := block_card_big j 1 le_rfl
  have hC : (C.card : ℝ) ≤ T := closeIndices_cutoff_le hj hH
  have hsub : range N ⊆ B₁ ∪ B₂ ∪ S ∪ U ∪ C := by
    intro i hi
    have hi' : i ∈ range (blockSize j) := hi
    simp only [B₁, B₂, S, U, C, closeIndices, mem_union, mem_filter, hi, hi', true_and]
    change (((D < g i ∨ D < g (i + 1)) ∨ g (i + 1) < g i) ∨ f i + H ≤ f (i + 1)) ∨
      (g i ≤ D ∧ g (i + 1) ≤ D ∧ g i ≤ g (i + 1) ∧ (g (i + 1) : ℝ) < (g i : ℝ) + H)
    by_cases h₁ : D < g i
    · tauto
    by_cases h₂ : D < g (i + 1)
    · tauto
    by_cases h₃ : g (i + 1) < g i
    · tauto
    by_cases h₄ : f i + H ≤ f (i + 1)
    · tauto
    have h₁' := le_of_not_gt h₁
    have h₂' := le_of_not_gt h₂
    have hf₁ : f i = (g i : ℝ) := min_eq_left (by exact_mod_cast h₁')
    have hf₂ : f (i + 1) = (g (i + 1) : ℝ) := min_eq_left (by exact_mod_cast h₂')
    rw [hf₁, hf₂] at h₄
    exact Or.inr ⟨h₁', h₂', le_of_not_gt h₃, lt_of_not_ge h₄⟩
  have hcard : (N : ℝ) ≤ (B₁.card : ℝ) + B₂.card + S.card + U.card + C.card := by
    have hN : N ≤ (B₁ ∪ B₂ ∪ S ∪ U ∪ C).card := by simpa only [card_range] using card_le_card hsub
    have hAB := card_union_le B₁ B₂
    have hABS := card_union_le (B₁ ∪ B₂) S
    have hABSU := card_union_le (B₁ ∪ B₂ ∪ S) U
    have hABSUC := card_union_le (B₁ ∪ B₂ ∪ S ∪ U) C
    exact_mod_cast (show N ≤ B₁.card + B₂.card + S.card + U.card + C.card by omega)
  have hmass : 4 * T ≤ (S.card : ℝ) + U.card := by
    have heq : 8 * T = (X : ℝ) / (1024 * J) := by dsimp only [T]; field_simp; ring
    have hsize' : 8 * T ≤ (N : ℝ) := heq.trans_le hsize
    linarith only [hsize', hT, hB₁, hB₂, hC, hcard]
  have hF : F.card ≤ S.card := by
    apply card_le_card
    intro i hi
    obtain ⟨hi', hf'⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi', ?_⟩
    by_contra! hde
    exact (not_lt_of_ge
      (min_le_min (show (g i : ℝ) ≤ g (i + 1) by exact_mod_cast hde) (le_refl (D : ℝ)))) hf'
  have hvar : H * (U.card : ℝ) ≤ (D : ℝ) * ((S.card : ℝ) + 1) := calc
    _ ≤ (D : ℝ) * ((F.card : ℝ) + 1) := card_large_rises_real f N H D (fun i ↦
      ⟨le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _), min_le_right _ _⟩)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact add_le_add (by exact_mod_cast hF) le_rfl
  have hleft : (4 * T) * H = (X : ℝ) / (2048 * gapConstant * logBlock j) := by
    dsimp only [T, H, cutoff]
    change (4 * ((X : ℝ) / (8192 * J))) * (J / (gapConstant * logBlock j)) =
      (X : ℝ) / (2048 * gapConstant * logBlock j)
    field_simp
    ring
  have hbound : (X : ℝ) / (2048 * gapConstant * logBlock j) ≤
      (8193 * J) * ((S.card : ℝ) + 1) := calc
    _ = (4 * T) * H := hleft.symm
    _ ≤ ((S.card : ℝ) + U.card) * H :=
      mul_le_mul_of_nonneg_right hmass (cutoff_nonneg j)
    _ = H * (U.card : ℝ) + H * (S.card : ℝ) := by ring
    _ ≤ (D : ℝ) * ((S.card : ℝ) + 1) + J * ((S.card : ℝ) + 1) := by
      apply add_le_add hvar
      calc
        _ ≤ J * (S.card : ℝ) := mul_le_mul_of_nonneg_right (cutoff_le j) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only) hJ.le
    _ = _ := by rw [hD]; ring
  rw [hS]
  have hW : logBlockWeight j / divergenceConstant =
      1 / (divergenceConstant * (J * logBlock j)) := by
    change (1 / (J * logBlock j)) / divergenceConstant = _
    field_simp
  rw [hW]
  apply (div_le_div_iff₀ (mul_pos divergenceConstant_pos (mul_pos hJ hL)) hX).mpr
  rw [one_mul]
  calc
    _ ≤ (8193 * J) * ((S.card : ℝ) + 1) * (2048 * gapConstant * logBlock j) :=
      (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hK) hL)).mp hbound
    _ = _ := by unfold divergenceConstant; ring

theorem logBlock_mono : Monotone logBlock := by
  intro i j hij
  unfold logBlock
  apply add_le_add_right
  apply Real.log_le_log (by positivity)
  have hh : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith

theorem logBlockWeight_antitone : Antitone logBlockWeight := by
  intro i j hij
  unfold logBlockWeight
  apply div_le_div_of_nonneg_left zero_le_one
    (mul_pos (by positivity) (logBlock_pos i))
  apply mul_le_mul _ (logBlock_mono hij) (logBlock_pos i).le (by positivity)
  have hh : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith

set_option maxHeartbeats 1500000 in
theorem logBlockWeight_not_summable : ¬ Summable logBlockWeight := by
  intro h
  have hc := (summable_condensed_iff_of_nonneg logBlockWeight_nonneg
    (fun _ _ _ hle ↦ logBlockWeight_antitone hle)).mpr h
  have hle (k : ℕ) :
      (1 : ℝ) / (4 * ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ k * logBlockWeight (2 ^ k) := by
    let Q : ℝ := (2 : ℝ) ^ k
    let J := (k : ℝ) + 1
    have hQ : 1 ≤ Q := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hJ : 1 ≤ J := by dsimp [J]; linarith only [Nat.cast_nonneg (α := ℝ) k]
    have hlog : Real.log (Q + 1) ≤ J := calc
      _ ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
        Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
      _ = J * Real.log 2 := by rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left log_two_le_one (zero_le_one.trans hJ)
    have hlog₀ : 0 ≤ Real.log (Q + 1) :=
      Real.log_nonneg (by linarith)
    have hprod : (Q + 1) * (1 + Real.log (Q + 1)) ≤ 4 * J * Q := calc
      _ ≤ (2 * Q) * (2 * J) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
    unfold logBlockWeight logBlock
    rw [show (((2 ^ k : ℕ) : ℝ)) = Q by exact Nat.cast_pow 2 k, mul_one_div]
    have hd1 : 0 < (4 : ℝ) * J := mul_pos (by norm_num) (zero_lt_one.trans_le hJ)
    have hd2 : 0 < (Q + 1) * (1 + Real.log (Q + 1)) :=
      mul_pos (by linarith only [hQ]) (by linarith only [hlog₀])
    apply (div_le_div_iff₀ hd1 hd2).mpr
    simp only [one_mul]
    change (Q + 1) * (1 + Real.log (Q + 1)) ≤ Q * (4 * J)
    rwa [mul_comm Q]
  have hs := Summable.of_nonneg_of_le (g := fun k : ℕ ↦ (1 : ℝ) / (4 * ((k : ℝ) + 1)))
    (fun _ ↦ by positivity) hle hc
  have hh : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
    refine (hs.mul_left 4).congr (fun k ↦ ?_)
    field_simp
  exact not_summable_one_div_natCast ((summable_nat_add_iff
    (f := fun k : ℕ ↦ (1 : ℝ) / k) 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hh))

def primeRecip (n : ℕ) : ℝ := (primeAt (n + 1) : ℝ)⁻¹

def strongRecip : ℕ → ℝ :=
  Set.indicator {n | OMA.S_mo_337808.StrongPrimeIndex n} primeRecip

theorem primeRecip_nonneg (n : ℕ) : 0 ≤ primeRecip n := by
  unfold primeRecip
  positivity

theorem strongRecip_nonneg (n : ℕ) : 0 ≤ strongRecip n :=
  Set.indicator_nonneg (fun i _ ↦ primeRecip_nonneg i) n

theorem strongBlock_disjoint {i j : ℕ} (h : i ≠ j) :
    Disjoint (strongBlock i) (strongBlock j) := by
  refine disjoint_left.mpr (fun n hi hj ↦ ?_)
  have hi' := (mem_strongBlock hi).2
  have hj' := (mem_strongBlock hj).2
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (not_lt_of_ge ((scale_strict.monotone (show i + 1 ≤ j by omega)).trans hj'.1)) hi'.2
  · exact (not_lt_of_ge ((scale_strict.monotone (show j + 1 ≤ i by omega)).trans hi'.1)) hj'.2

set_option maxRecDepth 4000 in
theorem summable_block_of_summable_strong (h : Summable strongRecip) :
    Summable (fun j : ℕ ↦ ((strongBlock j).card : ℝ) / (scale (j + 1) : ℝ)) := by
  classical
  refine summable_of_sum_le (c := ∑' n, strongRecip n)
    (fun j ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun s ↦ ?_)
  have hblock (j : ℕ) :
      ((strongBlock j).card : ℝ) / (scale (j + 1) : ℝ) ≤ ∑ n ∈ strongBlock j, strongRecip n := calc
    _ = ∑ _n ∈ strongBlock j, ((scale (j + 1) : ℝ))⁻¹ := by
      simp only [sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      have hmem := mem_strongBlock hn
      have hg : n ∈ {n | OMA.S_mo_337808.StrongPrimeIndex n} := hmem.1
      rw [strongRecip, Set.indicator_of_mem hg, primeRecip]
      have hp : 0 < (primeAt (n + 1) : ℝ) := by exact_mod_cast (primeAt_prime (n + 1)).pos
      have hx : 0 < (scale (j + 1) : ℝ) := by exact_mod_cast scale_pos (j + 1)
      exact (inv_le_inv₀ hx hp).mpr (by exact_mod_cast hmem.2.2.le)
  have hdis : (s : Set ℕ).PairwiseDisjoint strongBlock := by
    intro i _ j _ hij
    exact strongBlock_disjoint hij
  calc
    _ ≤ ∑ j ∈ s, ∑ n ∈ strongBlock j, strongRecip n := sum_le_sum (fun j _ ↦ hblock j)
    _ = ∑ n ∈ s.biUnion strongBlock, strongRecip n := (sum_biUnion hdis).symm
    _ ≤ _ := h.sum_le_tsum _ (fun n _ ↦ strongRecip_nonneg n)

theorem summable_scale_recip :
    Summable (fun j : ℕ ↦ (1 : ℝ) / (scale (j + 1) : ℝ)) := by
  have hx : 1 < (2 : ℝ) ^ 128 := by norm_num
  have h := summable_geometric_of_lt_one (show 0 ≤ (((2 : ℝ) ^ 128)⁻¹) by positivity)
    (inv_lt_one_of_one_lt₀ hx)
  have h' : Summable (fun j : ℕ ↦ (1 : ℝ) / (scale j : ℝ)) := by
    simpa only [scale, Nat.cast_pow, Nat.cast_ofNat, pow_mul, inv_pow, one_div] using h
  exact (summable_nat_add_iff (f := fun j : ℕ ↦ (1 : ℝ) / (scale j : ℝ)) 1).mpr h'

set_option maxRecDepth 4000 in
theorem not_summable_strongRecip : ¬ Summable strongRecip := by
  intro h
  have hmain := (summable_block_of_summable_strong h).add summable_scale_recip
  have hs : Summable (fun j : ℕ ↦ (((strongBlock j).card : ℝ) + 1) / (scale (j + 1) : ℝ)) := by
    simpa only [add_div] using hmain
  have he : ∀ᶠ j in atTop, logBlockWeight j / divergenceConstant ≤
      (((strongBlock j).card : ℝ) + 1) / (scale (j + 1) : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), cutoff_ge_one, blockSize_lower] with j hj hc hsize
    exact strongBlock_lower hj hc hsize
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have ht := (summable_nat_add_iff (f := fun j : ℕ ↦
    (((strongBlock j).card : ℝ) + 1) / (scale (j + 1) : ℝ)) N).mpr hs
  have hu : Summable (fun j : ℕ ↦ logBlockWeight (j + N) / divergenceConstant) :=
    Summable.of_nonneg_of_le (fun j ↦ div_nonneg (logBlockWeight_nonneg _) divergenceConstant_pos.le)
      (fun j ↦ hN (j + N) (Nat.le_add_left N j)) ht
  have hv : Summable (fun j : ℕ ↦ logBlockWeight j / divergenceConstant) :=
    (summable_nat_add_iff (f := fun j : ℕ ↦ logBlockWeight j / divergenceConstant) N).mp hu
  apply logBlockWeight_not_summable
  exact (hv.mul_left divergenceConstant).congr (fun j ↦ by
    field_simp [divergenceConstant_pos.ne'])

end

end OMA.StrongSeries

-- Problem: mo-337808
-- Credit: @apullin

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337808.main) := by
  intro h
  apply OMA.StrongSeries.not_summable_strongRecip
  have hs : Summable (fun n : {n : ℕ // OMA.S_mo_337808.StrongPrimeIndex n} ↦
      OMA.StrongSeries.primeRecip n.val) :=
    h.of_nonneg_of_le (fun n ↦ OMA.StrongSeries.primeRecip_nonneg n.val) (fun n ↦ by
      change OMA.StrongSeries.primeRecip n.val ≤
        (1 : ℝ) / (OMA.StrongSeries.primeAt (n.val + 1) : ℝ) +
          1 / ((OMA.StrongSeries.primeAt (n.val + 1) : ℝ) + 2)
      rw [OMA.StrongSeries.primeRecip, one_div]
      exact le_add_of_nonneg_right (by positivity))
  exact summable_subtype_iff_indicator.mp hs
