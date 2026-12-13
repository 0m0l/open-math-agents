import FormalConjectures.Other.Rule30

/-!
The leftmost bit of a backward cone enters with coefficient one modulo two.
Along the ray from that bit, each occupied pair reverses the sign. This gives
an exact decomposition of a temporal correlation into a spatial correlation
and a signed correction supported on rays with an odd number of reversals.

We only test separations of the form 2^v - 2^u. The cutoff for v can depend
on u. A finite selection argument builds a family of mutually compatible
translates before the averaging length is chosen. No bound uniform in the
chosen family is needed.
-/

open Rule30 Filter Finset

namespace OMA.R_Rule30_centerColumn_frequency_half_R2

/-- One-sided spatial decorrelation between the center and a distant left column. -/
def H1 : Prop :=
  let s := fun (t : ℕ) (i : ℤ) => if state t i then (1 : ℤ) else -1
  ∀ q : ℕ, 0 < q → ∀ᶠ u : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
    let h : ℕ := 2^v - 2^u
    ∀ᶠ N : ℕ in atTop,
    (q : ℤ) * (∑ t ∈ range N, s t 0 * s t (-↑h)) ≤ N

/-- On rays with odd reversal parity the initial pair has no persistent
excess of disagreements. Rays of even parity have weight zero. -/
def H2 : Prop :=
  let s := fun (t : ℕ) (i : ℤ) => if state t i then (1 : ℤ) else -1
  ∀ q : ℕ, 0 < q → ∀ᶠ u : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
    let h : ℕ := 2^v - 2^u
    ∀ᶠ N : ℕ in atTop,
    (q : ℤ) * (∑ t ∈ range N, s t 0 * s t (-↑h) *
      ((∏ j ∈ range h, if state (t+j) (-↑h + ↑j + 1) ||
        state (t+j) (-↑h + ↑j + 2) then (-1 : ℤ) else 1) - 1)) ≤ N

section

private def bit (t : ℕ) (i : ℤ) := if state t i then (1 : ℤ) else -1

private def ray (t : ℕ) (i : ℤ) (h : ℕ) : ℤ :=
  ∏ j ∈ range h, if state (t+j) (i + ↑j + 1) ||
    state (t+j) (i + ↑j + 2) then (-1 : ℤ) else 1

private lemma transport (t : ℕ) (i : ℤ) (h : ℕ) :
    bit (t+h) (i + ↑h) = bit t i * ray t i h := by
  induction h with
  | zero => simp [ray]
  | succ h ih =>
    have stepEq : state (t + (h+1)) (i + ↑(h+1 : ℕ)) =
        xor (state (t+h) (i + ↑h))
          (state (t+h) (i + ↑h + 1) || state (t+h) (i + ↑h + 2)) := by
      rw [← Nat.add_assoc, state_succ, step, Int.natCast_add]
      simp [← add_assoc]
      rw [add_assoc (i + ↑h) 1 1]
      norm_num
    unfold ray at ih ⊢
    rw [prod_range_succ, ← mul_assoc, ← ih]
    unfold bit
    rw [stepEq]
    cases state (t+h) (i + ↑h) <;>
      cases (state (t+h) (i + ↑h + 1) || state (t+h) (i + ↑h + 2)) <;> decide

private def a (t : ℕ) := bit t 0

private lemma lag (hs : H1) (hr : H2) (q : ℕ) (hq : 0 < q) :
    ∀ᶠ u : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
    let h : ℕ := 2^v - 2^u
    ∀ᶠ N : ℕ in atTop,
      (2 * (q : ℤ)) * (∑ t ∈ range N, a t * a (t+h)) ≤ N := by
  filter_upwards [hs (4*q) (by omega), hr (4*q) (by omega)] with u hu hu'
  filter_upwards [hu, hu'] with v hv hv'
  let h : ℕ := 2^v - 2^u
  filter_upwards [hv, hv'] with N h₁ h₂
  let f := fun t => bit t 0 * bit t (-↑h)
  have eq : (∑ t ∈ range N, a t * a (t+h)) =
      (∑ t ∈ range N, f t) + ∑ t ∈ range N, f t * (ray t (-↑h) h - 1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    have e := transport t (-↑h) h
    rw [neg_add_cancel] at e
    unfold a
    rw [e]
    dsimp [f]
    ring
  change (↑(4*q : ℕ) : ℤ) * (∑ t ∈ range N, f t) ≤ ↑N at h₁
  change (↑(4*q : ℕ) : ℤ) * (∑ t ∈ range N, f t * (ray t (-↑h) h - 1)) ≤ ↑N at h₂
  push_cast at h₁ h₂
  rw [eq]
  linarith only [h₁, h₂]

private lemma endpoints (f : ℕ → ℤ) (hf : ∀ t, |f t| ≤ 1) (b N : ℕ) :
    |(∑ t ∈ range N, f (b+t)) - ∑ t ∈ range N, f t| ≤ 2 * (b : ℤ) := by
  have e := sum_range_add f b N
  rw [Nat.add_comm b N, sum_range_add] at e
  have bd (g : ℕ → ℤ) (hg : ∀ t, |g t| ≤ 1) : |∑ t ∈ range b, g t| ≤ ↑b := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_card_nsmul (range b) (fun t => |g t|) 1 (fun t _ => hg t)
  have h₁ := abs_le.mp (bd f hf)
  have h₂ := abs_le.mp (bd (fun t => f (N+t)) (fun t => hf _))
  exact abs_le.mpr (by constructor <;> linarith)

private lemma unit (t : ℕ) : |a t| = 1 := by
  unfold a bit
  split <;> decide

private lemma select (R : ℕ → ℕ → Prop)
    (h : ∀ᶠ u in atTop, ∀ᶠ v in atTop, R u v) (n : ℕ) :
    ∃ w : ℕ → ℕ, (∀ i ∈ range n, ∀ᶠ v in atTop, R (w i) v) ∧
      ∀ i j : ℕ, i < j → j < n → R (w i) (w j) := by
  induction n with
  | zero => exact ⟨id, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hp⟩ := ih
    obtain ⟨v, hv, hall⟩ := (h.and ((eventually_all_finset (range n)).mpr hw)).exists
    refine ⟨fun i => if i = n then v else w i, ?_, ?_⟩
    · intro i hi
      rw [mem_range] at hi
      by_cases e : i = n
      · simpa [e] using hv
      · simpa [e] using hw i (mem_range.mpr (by omega))
    · intro i j hij hj
      dsimp only
      rw [if_neg (show i ≠ n by omega)]
      by_cases e : j = n
      · rw [if_pos e]
        exact hall i (mem_range.mpr (by omega))
      · rw [if_neg e]
        exact hp i j hij (by omega)

private lemma shifted (hs : H1) (hr : H2) (q : ℕ) (hq : 0 < q) :
    ∃ d : ℕ → ℕ, ∀ i ∈ range q, ∀ j ∈ range q, i ≠ j → ∀ᶠ N : ℕ in atTop,
      (q : ℤ) * (∑ t ∈ range N, a (d i+t) * a (d j+t)) ≤ N := by
  let R := fun u v : ℕ => ∀ᶠ N : ℕ in atTop,
    (q : ℤ) * (∑ t ∈ range N, a (2^u+t) * a (2^v+t)) ≤ N
  have good : ∀ᶠ u in atTop, ∀ᶠ v in atTop, R u v := by
    filter_upwards [lag hs hr q hq] with u hu
    filter_upwards [hu, eventually_ge_atTop u] with v hv huv
    let h : ℕ := 2^v - 2^u
    let f := fun t => a t * a (t+h)
    have hf (t : ℕ) : |f t| ≤ 1 := by simp [f, abs_mul, unit]
    filter_upwards [hv, eventually_ge_atTop (4*q*2^u)] with N hN hbig
    have e := (abs_le.mp (endpoints f hf (2^u) N)).2
    have eq (t : ℕ) : 2^u+t+h = 2^v+t := by
      dsimp [h]
      rw [add_right_comm, Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) huv)]
    dsimp [f] at e
    simp_rw [eq] at e
    have b := Int.ofNat_le.mpr hbig
    push_cast at b e ⊢
    linarith only [b, hN, mul_le_mul_of_nonneg_left e (Int.natCast_nonneg q)]
  obtain ⟨w, _, hw⟩ := select R good q
  refine ⟨fun i => 2^(w i), fun i hi j hj hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h|h
  · exact hw i j h (mem_range.mp hj)
  · simpa only [R, mul_comm (a _) (a _)] using hw j i h (mem_range.mp hi)

private def block (q : ℕ) (d : ℕ → ℕ) (t : ℕ) : ℤ := ∑ i ∈ range q, a (d i+t)

/-- In each row of the correlation matrix the diagonal costs N and the
other entries together cost at most N. -/
private lemma energy (q : ℕ) (d : ℕ → ℕ) (N : ℕ) (hq : 0 < q)
    (hc : ∀ i ∈ range q, ∀ j ∈ range q, i ≠ j →
      (q : ℤ) * (∑ t ∈ range N, a (d i+t) * a (d j+t)) ≤ N) :
    (∑ t ∈ range N, block q d t) ^ 2 ≤ (N : ℤ) * (↑q * (2 * ↑N)) := by
  let C := fun i j : ℕ => ∑ t ∈ range N, a (d i+t) * a (d j+t)
  have row (i : ℕ) (hi : i ∈ range q) : ∑ j ∈ range q, C i j ≤ 2 * (N : ℤ) := by
    apply (mul_le_mul_iff_right₀ (Int.natCast_pos.mpr hq)).mp
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ range q, ((N : ℤ) + if i = j then (q : ℤ) * N else 0) := by
        apply sum_le_sum
        intro j hj
        by_cases h : i = j
        · subst j
          have diag (t : ℕ) : a t * a t = 1 := by
            rw [← sq, ← sq_abs, unit, one_pow]
          simp [C, diag]
        · simpa [h] using hc i hi j hj h
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq (range q) i (fun _ => (q : ℤ) * N)]
        simp [hi]
        ring
  have expand : (∑ t ∈ range N, (block q d t)^2) =
      ∑ i ∈ range q, ∑ j ∈ range q, C i j := by
    simp only [block, sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    unfold C
    apply sum_congr rfl
    intro t _
    exact mul_comm _ _
  have bd : (∑ t ∈ range N, (block q d t)^2) ≤ (q : ℤ) * (2 * ↑N) := by
    rw [expand]
    simpa using sum_le_card_nsmul (range q) (fun i => ∑ j ∈ range q, C i j) (2 * ↑N) row
  apply le_trans _ (mul_le_mul_of_nonneg_left bd (Int.natCast_nonneg N))
  simpa using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℤ)) (block q d)

private lemma transfer (q : ℕ) (d : ℕ → ℕ) (N : ℕ) :
    (q : ℤ) * |∑ t ∈ range N, a t| ≤
      |∑ t ∈ range N, block q d t| + ↑(∑ i ∈ range q, 2 * d i) := by
  have e : |(q : ℤ) * (∑ t ∈ range N, a t) - ∑ t ∈ range N, block q d t| ≤
      (↑(∑ i ∈ range q, 2 * d i) : ℤ) := by
    unfold block
    rw [sum_comm (s := range N), ← nsmul_eq_mul, ← card_range q, ← sum_const,
      card_range, ← sum_sub_distrib, Nat.cast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_sub_comm]
    simpa using endpoints a (fun t => (unit t).le) (d i) N
  have hh := (abs_sub_abs_le_abs_sub _ _).trans e
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)] at hh
  linarith

private lemma discrepancy (hs : H1) (hr : H2) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, (k : ℤ) * |∑ t ∈ range N, a t| ≤ ↑N := by
  let q := 8 * k^2
  have kp : 0 < k := hk
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨d, hd⟩ := shifted hs hr q hq
  have hc : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range q, ∀ j ∈ range q, i ≠ j →
      (q : ℤ) * (∑ t ∈ range N, a (d i+t) * a (d j+t)) ≤ N := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hij => (hij h).elim
    · exact (hd i hi j hj h).mono fun _ he _ => he
  filter_upwards [hc, eventually_ge_atTop (2*k*(∑ i ∈ range q, 2 * d i))] with N hN hb
  have e := energy q d N hq hN
  have qq : (q : ℤ) = 8 * (k : ℤ)^2 := by simp [q]
  have small : 2 * (k : ℤ) * |∑ t ∈ range N, block q d t| ≤ (q : ℤ) * N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_abs]
    apply (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans
    rw [qq]
    exact le_of_eq (by ring)
  have b : 2 * (k : ℤ) * ↑(∑ i ∈ range q, 2 * d i) ≤ (N : ℤ) := by exact_mod_cast hb
  apply (mul_le_mul_iff_right₀ (Int.natCast_pos.mpr hq)).mp
  have hNq : (N : ℤ) ≤ (q : ℤ) * N := by exact_mod_cast Nat.le_mul_of_pos_left N hq
  linarith only [small, b, hNq,
    mul_le_mul_of_nonneg_left (transfer q d N) (Int.natCast_nonneg k)]

private lemma count_eq (n : ℕ) :
    (∑ t ∈ range n, a t) =
      2 * (↑((range n).filter fun t => centerColumn t).card : ℤ) - n := by
  have e (t : ℕ) : a t = 2 * (if centerColumn t then (1 : ℤ) else 0) - 1 := by
    unfold a bit centerColumn
    cases state t 0 <;> decide
  simp_rw [e]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp

end

theorem main : H1 → H2 → type_of% @Rule30.centerColumn_frequency_half := by
  intro hs hr
  rw [Set.HasDensity, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have kp : (0 : ℝ) < k := (one_div_pos.mpr hε).trans hk
  have kn : 0 < k := by exact_mod_cast kp
  filter_upwards [discrepancy hs hr k kn, eventually_gt_atTop 0] with n hn hn0
  have np : (0 : ℝ) < n := by exact_mod_cast hn0
  let B := (range n).filter fun t => centerColumn t
  have he : {t : ℕ | centerColumn t} ∩ Set.Iio n = (B : Set ℕ) := by
    ext t
    simp [B, and_comm]
  rw [count_eq] at hn
  have bound : (k : ℝ) * |2 * (B.card : ℝ) - n| ≤ n := by exact_mod_cast hn
  have strict : (1 : ℝ) < k * ε := (div_lt_iff₀ hε).mp hk
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, he,
    Set.ncard_coe_finset, Set.ncard_Iio_nat, Real.dist_eq]
  rw [show (B.card : ℝ) / n - 1 / 2 = (2 * B.card - (n : ℝ)) / (2 * n) by field_simp,
    abs_div, abs_of_pos (show (0 : ℝ) < 2 * n by positivity)]
  apply (div_lt_iff₀ (by positivity)).mpr
  apply (mul_lt_mul_iff_right₀ kp).mp
  linarith only [bound, mul_lt_mul_of_pos_right strict np, np]

end OMA.R_Rule30_centerColumn_frequency_half_R2
