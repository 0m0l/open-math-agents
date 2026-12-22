import OMAReductions.R_oeis_a087677_R2

-- Reduction oeis-a087677.R2.H2.R1 of step oeis-a087677.R2.H2
-- Credit: @NotAnonymous33

namespace OMA.R_oeis_a087677_R2_H2_R1

/-- A change of sign is forced exactly at the end of the 3-adic run.
A state divisible by nine cannot take the second branch. -/
lemma skip_run {n : ℤ} (hc : IsCoprime 3 n) (x : ℕ → ℤ)
    (hd : ∀ i, 3 ∣ x i)
    (hs : ∀ i, 3 * x (i+1) = n * x i ∨ 3 * x (i+1) = -(n * x i) - 3)
    (i k : ℕ) (u : ℤ) (hk : 0 < k) (hu : ¬ 3 ∣ u)
    (hi : x i = 3^k * u) :
    x (i+k) = -(n^k * u) - 1 := by
  induction k generalizing i u with
  | zero => omega
  | succ k ih =>
    have hu' : ¬ 3 ∣ n * u := fun h => hu (hc.dvd_of_dvd_mul_left h)
    have h := hs i
    rw [hi, pow_succ'] at h
    by_cases h0 : k = 0
    · subst k
      simp only [pow_zero] at h
      rw [pow_one]
      rcases h with h | h
      · exact (hu' (by rw [show n * u = x (i+1) by linarith]; exact hd _)).elim
      · linarith
    have next : x (i+1) = 3^k * (n*u) := by
      rcases h with h | h
      · linarith
      · have h3 : (3 : ℤ) ∣ 3^k * (n*u) :=
          dvd_mul_of_dvd_left (dvd_pow_self _ h0) _
        have hn := hd (i+1)
        have hh : x (i+1) = -(3^k * (n*u)) - 1 := by linarith
        omega
    have hrec := ih (i+1) (n*u) (by omega) hu' next
    rw [show i + (k+1) = i+1+k by omega, hrec, pow_succ, mul_assoc]

/-- An infinite signed orbit cannot revisit a state, even up to sign. -/
lemma signed_growth {n : ℤ} (hn : 7 ≤ n) (x : ℕ → ℤ) (hx : x 0 = n - 5)
    (hs : ∀ i, 3 * x (i+1) = n * x i ∨ 3 * x (i+1) = -(n * x i) - 3) :
    StrictMono (fun i => |x i|) ∧ ∀ i, x i ≠ 0 := by
  have gain (i : ℕ) (hi : x i ≠ 0) : |x i| < |x (i+1)| := by
    have lo := neg_le_abs (x (i+1))
    have up := le_abs_self (x (i+1))
    rcases lt_or_gt_of_ne hi with hl | hg
    · rw [abs_of_neg hl]
      have := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ -x i by omega)
      rcases hs i with h | h <;> linarith
    · rw [abs_of_pos hg]
      have := mul_nonneg (sub_nonneg.mpr hn) hg.le
      rcases hs i with h | h <;> linarith
  have ne (i : ℕ) : x i ≠ 0 := by
    induction i with
    | zero => omega
    | succ i ih => exact abs_pos.mp ((abs_nonneg _).trans_lt (gain i ih))
  exact ⟨strictMono_nat_of_lt_succ fun i => gain i (ne i), ne⟩

/-- Equal tails of run lengths would force two starting states to agree
modulo every power of 3. -/
lemma distinct_tails {n : ℤ} (hc : IsCoprime 3 n) (X : ℕ → ℤ)
    (hh : Function.Injective X) (k : ℕ → ℕ) (hp : ∀ i, 0 < k i)
    (hs : ∀ i, 3 ^ k i * (X (i+1) + 1) = -(n ^ k i * X i)) :
    ∀ a b : ℕ, a < b → ∃ j : ℕ, k (a+j) ≠ k (b+j) := by
  have back (r a b : ℕ) (he : ∀ j : ℕ, k (a+j) = k (b+j)) :
      (3 : ℤ)^r ∣ X a - X b := by
    induction r generalizing a b with
    | zero => simp
    | succ r ih =>
      obtain ⟨z, hz⟩ := ih (a+1) (b+1) (fun j => by
        rw [show a+1+j = a+(j+1) by omega, show b+1+j = b+(j+1) by omega]
        exact he _)
      have sb := hs b
      rw [← show k a = k b by simpa using he 0] at sb
      have eq : n ^ k a * (X a - X b) =
          -((3 : ℤ)^k a * (X (a+1) - X (b+1))) := by
        linarith only [hs a, sb]
      apply (hc.pow (m := r+1) (n := k a)).dvd_of_dvd_mul_left
      rw [eq, hz, ← mul_assoc, ← pow_add]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (by have := hp a; omega)) _)
  intro a b hab
  by_contra! he
  have hne := sub_ne_zero.mpr (hh.ne hab.ne)
  obtain ⟨r, hr⟩ := Int.finiteMultiplicity_iff.mpr
    (show (3 : ℤ).natAbs ≠ 1 ∧ X a - X b ≠ 0 from ⟨by decide, hne⟩)
  exact hr (back (r+1) a b he)

/-- Subsample the signed orbit at the first index of every run. -/
lemma accelerate {n : ℤ} (hn : 7 ≤ n) (hc : IsCoprime 3 n)
    (x : ℕ → ℤ) (hx : x 0 = n - 5) (hd : ∀ i, 3 ∣ x i)
    (hs : ∀ i, 3 * x (i+1) = n * x i ∨ 3 * x (i+1) = -(n * x i) - 3) :
    ∃ (X : ℕ → ℤ) (k : ℕ → ℕ), X 0 = n - 5 ∧ Function.Injective X ∧
      (∀ i, 0 < k i) ∧ (∀ i, (3 : ℤ) ^ k i ∣ X i) ∧
      ∀ i, 3 ^ k i * (X (i+1) + 1) = -(n ^ k i * X i) := by
  obtain ⟨hg, hnz⟩ := signed_growth hn x hx hs
  let len (i : ℕ) := multiplicity (3 : ℤ) (x i)
  have fin (i : ℕ) : FiniteMultiplicity 3 (x i) :=
    Int.finiteMultiplicity_iff.mpr ⟨by decide, hnz i⟩
  have pos (i : ℕ) : 0 < len i :=
    Nat.pos_of_ne_zero (multiplicity_ne_zero.mpr (hd i))
  let t : ℕ → ℕ := Nat.rec 0 fun _ a => a + len a
  have step (i : ℕ) : t (i+1) = t i + len (t i) := rfl
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact Nat.lt_add_of_pos_right (pos _)
  refine ⟨fun i => x (t i), fun i => len (t i), hx, ?_, fun i => pos _, ?_, ?_⟩
  · intro a b h
    exact ht.injective (hg.injective (congrArg abs h))
  · intro i
    obtain ⟨u, hu, _⟩ := (fin (t i)).exists_eq_pow_mul_and_not_dvd
    exact ⟨u, hu⟩
  · intro i
    obtain ⟨u, hu, hne⟩ := (fin (t i)).exists_eq_pow_mul_and_not_dvd
    change x (t i) = 3 ^ len (t i) * u at hu
    dsimp only
    rw [step, skip_run hc x hd hs (t i) (len (t i)) u (pos _) hne hu, hu]
    ring

open Finset

/-- The signed affine recurrence telescopes to a constraint on the
positions t j where a digit changes. -/
lemma prefix_sum (n : ℤ) (X : ℕ → ℤ) (k : ℕ → ℕ)
    (hs : ∀ i, 3 ^ k i * (X (i+1) + 1) = -(n ^ k i * X i)) (r : ℕ) :
    let t (j : ℕ) := ∑ i ∈ range j, k i
    (-1 : ℤ)^r * 3^t r * X r =
      n^t r * X 0 + ∑ j ∈ range r, (-1 : ℤ)^j * 3^t (j+1) * n^(t r - t (j+1)) := by
  intro t
  have st (j : ℕ) : t (j+1) = t j + k j := sum_range_succ k j
  have mt : Monotone t := monotone_nat_of_le_succ fun j => by rw [st]; omega
  induction r with
  | zero => simp [t]
  | succ r ih =>
    have split : (∑ j ∈ range r, (-1 : ℤ)^j * 3^t (j+1) * n^(t (r+1) - t (j+1))) =
        (∑ j ∈ range r, (-1 : ℤ)^j * 3^t (j+1) * n^(t r - t (j+1))) * n^k r := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have hle := mt (show j + 1 ≤ r from mem_range.mp hj)
      rw [show t (r+1) - t (j+1) = t r - t (j+1) + k r by rw [st]; omega,
        pow_add, ← mul_assoc]
    rw [sum_range_succ, split, Nat.sub_self, pow_zero, mul_one, st, pow_add n, pow_add (3 : ℤ),
      pow_succ (-1 : ℤ)]
    calc
      _ = (-1 : ℤ)^r * 3^t r * X r * n^k r + (-1 : ℤ)^r * (3^t r * 3^k r) := by
        have h := congrArg (fun z : ℤ => (-1 : ℤ)^r * 3^t r * z) (hs r)
        linarith only [h]
      _ = _ := by rw [ih]; ring

/-- Bounded runs. A bounded sequence of positive lengths with distinct
tails must eventually fail one of the prefix congruences. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n % 3 = 2 →
  ∀ k : ℕ → ℕ, (∀ i, 0 < k i) → (∃ B, ∀ i, k i ≤ B) →
    (∀ a b : ℕ, a < b → ∃ j : ℕ, k (a+j) ≠ k (b+j)) →
    let t (j : ℕ) := ∑ i ∈ range j, k i
    ∃ r : ℕ, ¬ (3 : ℤ)^(t r + 1) ∣
      (n : ℤ)^t r * ((n : ℤ) - 5) +
        ∑ j ∈ range r, (-1 : ℤ)^j * 3^t (j+1) * (n : ℤ)^(t r - t (j+1))

/-- Large runs. For each fixed multiplier, bound the 3-adic divisibility
of the endpoints of all finite chains, uniformly in their length. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n % 3 = 2 →
    ∃ B : ℕ, ∀ (r : ℕ) (X : ℕ → ℤ) (k : ℕ → ℕ), X 0 = (n : ℤ) - 5 →
      (∀ i < r, 0 < k i ∧ 3 ^ k i * (X (i+1) + 1) = -((n : ℤ) ^ k i * X i)) →
      ¬ (3 : ℤ)^B ∣ X r

lemma exclude_signed (h1 : H1) (h2 : H2) (n : ℕ) (hn : 7 ≤ n) (hr : n % 3 = 2)
    (x : ℕ → ℤ) (hx : x 0 = (n : ℤ) - 5) (hd : ∀ i, 3 ∣ x i)
    (hs : ∀ i, 3 * x (i+1) = n * x i ∨ 3 * x (i+1) = -(n * x i) - 3) :
    False := by
  have hc : IsCoprime 3 (n : ℤ) := by
    refine ⟨((n / 3 : ℕ) : ℤ) + 1, -1, ?_⟩
    omega
  obtain ⟨X, k, h0, hi, hp, hdiv, hstep⟩ :=
    accelerate (n := (n : ℤ)) (by omega) hc x hx hd hs
  obtain ⟨B, bound⟩ := h2 n hn hr
  have hb (i : ℕ) : k i ≤ B := by
    by_contra! h
    exact bound i X k h0 (fun j _ => ⟨hp j, hstep j⟩)
      (dvd_trans (pow_dvd_pow _ h.le) (hdiv i))
  obtain ⟨r, bad⟩ := h1 n hn hr k hp ⟨B, hb⟩ (distinct_tails hc X hi k hp hstep)
  have form := prefix_sum n X k hstep r
  rw [← h0, ← form] at bad
  have hr3 : 3 ∣ X r := dvd_trans (dvd_pow_self _ (hp r).ne') (hdiv r)
  obtain ⟨u, hu⟩ := hr3
  apply bad
  rw [pow_succ, hu]
  exact ⟨(-1 : ℤ)^r * u, by ring⟩

-- The passage from real bands to integer inequalities adapts escape_of_reach
-- from the sibling step. The signed orbit and run analysis follow below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a087677.R2.H1.R1.lean#L96-L182 (via LTS Wiki)
theorem main : H1 → H2 → OMA.R_oeis_a087677_R2.H2 := by
  intro h1 h2 n hn hr C hC1 hC2
  by_contra no_escape
  push Not at no_escape
  choose e he using no_escape
  let r : ℕ → ℝ := fun k =>
    ((n : ℝ) - 3) * ((e k : ℝ) - C * ((n : ℝ) / 3) ^ k)
  change ∀ k, 1 ≤ r k ∧ r k ≤ 2 at he
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 3 := by linarith
  have ha : 2 < (n : ℝ) / 3 := by linarith
  have he0band := he 0
  simp only [r, pow_zero, mul_one] at he0band
  have he0 : e 0 = 1 := by
    by_cases hz : e 0 = 0
    · exfalso
      simp [hz] at he0band
      nlinarith only [he0band.1, hC2, hnR]
    by_contra hne
    have h2 : 2 ≤ e 0 := by omega
    have h2R : (2 : ℝ) ≤ (e 0 : ℝ) := by exact_mod_cast h2
    have hm := mul_le_mul_of_nonneg_left h2R hd.le
    nlinarith only [he0band.1, he0band.2, hC1, hC2, hm, hnR]
  have step (k : ℕ) :
      3 * e (k + 1) + 1 ≤ n * e k ∧ n * e k ≤ 3 * e (k + 1) + 2 := by
    have hrec : r (k + 1) =
        ((n : ℝ) - 3) * ((e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ)) +
          ((n : ℝ) / 3) * r k := by
      dsimp only [r]
      rw [pow_succ]
      ring
    have hk := he k
    have hk1 := he (k + 1)
    rw [hrec] at hk1
    have hmul1 := mul_le_mul_of_nonneg_left hk.1 (le_of_lt (lt_trans (by norm_num) ha))
    have hmul2 := mul_le_mul_of_nonneg_left hk.2 (le_of_lt (lt_trans (by norm_num) ha))
    have hprod_high :
        ((n : ℝ) - 3) * ((e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ)) < 0 := by
      nlinarith only [hk1.2, hmul1, ha]
    have hδhigh : (e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ) < 0 := by
      by_contra hnot
      have hnonneg : 0 ≤ (e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ) :=
        le_of_not_gt hnot
      have := mul_nonneg hd.le hnonneg
      linarith
    have hprod_low : 0 <
        ((n : ℝ) - 3) *
          ((e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ) + 1) := by
      nlinarith only [hk1.1, hmul2, hnR]
    have hδlow : 0 < (e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ) + 1 := by
      by_contra hnot
      have hnonpos : (e (k + 1) : ℝ) - ((n : ℝ) / 3) * (e k : ℝ) + 1 ≤ 0 :=
        le_of_not_gt hnot
      have := mul_nonpos_of_nonneg_of_nonpos hd.le hnonpos
      linarith
    have hreal1 : 3 * (e (k + 1) : ℝ) < (n : ℝ) * (e k : ℝ) := by
      nlinarith only [hδhigh]
    have hreal2 : (n : ℝ) * (e k : ℝ) < 3 * ((e (k + 1) : ℝ) + 1) := by
      nlinarith only [hδlow]
    have hnat1 : 3 * e (k + 1) < n * e k := by exact_mod_cast hreal1
    have hnat2 : n * e k < 3 * (e (k + 1) + 1) := by exact_mod_cast hreal2
    omega
  -- Use the sign of the digit (1 gives minus, 2 gives plus) and the
  -- change of the integer in the band. Consecutive equal digits give the
  -- homogeneous step. Changing digits negates it and subtracts one.
  let E : ℕ → ℤ := fun i => e i
  let x (i : ℕ) : ℤ := if (n : ℤ) * E i = 3 * E (i+1) + 2
    then 3 * (E (i+1) - E i) else -3 * (E (i+1) - E i)
  have casesAt (i : ℕ) :
      ((n : ℤ) * E i = 3 * E (i+1) + 2 ∧ x i = 3 * (E (i+1) - E i)) ∨
      ((n : ℤ) * E i = 3 * E (i+1) + 1 ∧ x i = -3 * (E (i+1) - E i)) := by
    have hl : 3 * E (i+1) + 1 ≤ (n : ℤ) * E i := by
      unfold E
      exact_mod_cast (step i).1
    have hu : (n : ℤ) * E i ≤ 3 * E (i+1) + 2 := by
      unfold E
      exact_mod_cast (step i).2
    unfold x
    split <;> omega
  apply exclude_signed h1 h2 n hn hr x
  · have hE : E 0 = 1 := by simp [E, he0]
    rcases casesAt 0 with ⟨heq, hx⟩ | ⟨heq, hx⟩ <;>
      rw [hE, mul_one] at heq <;> omega
  · intro i
    rcases casesAt i with ⟨_, hx⟩ | ⟨_, hx⟩ <;> omega
  · intro i
    rcases casesAt i with ⟨hi, hxi⟩ | ⟨hi, hxi⟩ <;>
      rcases casesAt (i+1) with ⟨hj, hxj⟩ | ⟨hj, hxj⟩ <;>
      rw [hxi, hxj]
    · left; linarith only [hi, hj]
    · right; linarith only [hi, hj]
    · right; linarith only [hi, hj]
    · left; linarith only [hi, hj]

end OMA.R_oeis_a087677_R2_H2_R1

