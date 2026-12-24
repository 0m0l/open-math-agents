import OMAReductions.R_OeisA115366_conjecture_R1_H2_R1

-- Reduction OeisA115366.conjecture.R1.H2.R1.H2.R1 of step OeisA115366.conjecture.R1.H2.R1.H2
-- Credit: @winsid96

/-
# A115366 via weighted counts and the quadratic character modulo five

For f(k) = k² + 3k + 1, the discriminant is 5. Its Bateman–Horn local
factor at p is C(p) = 1 − χ₅(p)/(p−1). Split this as D(p)K(p), with
D(p) = 1 − χ₅(p)/p. Only the D product requires conditional convergence.
For K, the kernel checks the first 800 integers by sieving with 28 factorial.
The tail is trapped between two telescoping products.

The prime distribution input below is conjectural. It compares the counts
weighted by the number of decimal thresholds strictly below the argument.
An elementary averaging argument then removes these weights.
-/

namespace OMA.R_OeisA115366_conjecture_R1_H2_R1_H2_R1
open Filter Finset OeisA115366

/-- If the sum of the current differences from earlier terms is eventually
nonnegative, the sequence is bounded below by a minimum of a finite prefix. -/
private theorem lower (x : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, 0 ≤ ∑ i ∈ range n, (x n - x i)) :
    ∃ b : ℝ, ∀ n, b ≤ x n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨b,hb⟩ := ((range (N+1)).finite_toSet.image x).bddBelow
  refine ⟨b,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ N
    · exact hb ⟨n,mem_range.mpr (by omega),rfl⟩
    have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs := hN n (by omega)
    have ht := sum_le_sum (s := range n) (f := fun _ => b) (g := x)
      (fun i hi => ih i (mem_range.mp hi))
    rw [sum_sub_distrib] at hs
    simp only [sum_const, card_range, nsmul_eq_mul] at hs ht
    exact le_of_mul_le_mul_left (ht.trans (sub_nonneg.mp hs)) pos

private theorem transfer (A P : ℕ → ℝ)
    (hP : Tendsto P atTop atTop)
    (bounds : ∀ᶠ n in atTop,
      3.541 * (∑ i ∈ range n, (P n - P i)) ≤
        2 * (∑ i ∈ range n, (A n - A i)) ∧
      2 * (∑ i ∈ range n, (A n - A i)) ≤
        3.552 * (∑ i ∈ range n, (P n - P i))) :
    ∀ᶠ n in atTop, 177 * P n ≤ 100 * A n ∧ 100 * A n ≤ 178 * P n := by
  have lo : ∀ᶠ n in atTop, 0 ≤ ∑ i ∈ range n,
      ((2 * A n - 3.541 * P n) - (2 * A i - 3.541 * P i)) := by
    filter_upwards [bounds] with n hn
    have h := sub_nonneg.mpr hn.1
    rw [mul_sum, mul_sum, ← sum_sub_distrib] at h
    refine h.trans (sum_le_sum fun i _ => ?_)
    exact le_of_eq (by ring)
  have hi : ∀ᶠ n in atTop, 0 ≤ ∑ i ∈ range n,
      ((3.552 * P n - 2 * A n) - (3.552 * P i - 2 * A i)) := by
    filter_upwards [bounds] with n hn
    have h := sub_nonneg.mpr hn.2
    rw [mul_sum, mul_sum, ← sum_sub_distrib] at h
    refine h.trans (sum_le_sum fun i _ => ?_)
    exact le_of_eq (by ring)
  obtain ⟨b,hb⟩ := lower (fun n => 2 * A n - 3.541 * P n) lo
  obtain ⟨d,hd⟩ := lower (fun n => 3.552 * P n - 2 * A n) hi
  filter_upwards [hP.eventually (eventually_ge_atTop (-1000*b)),
    hP.eventually (eventually_ge_atTop (-125*d))] with n h1 h2
  constructor
  · linarith only [hb n,h1]
  · linarith only [hd n,h2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem prefix_bounds :
    let u := fun p : ℕ => if (if p ≤ 28 then p.Prime else p.gcd (Nat.factorial 28) = 1) then
      if p % 5 = 1 ∨ p % 5 = 4 then p * (p-2)
      else if p % 5 = 2 ∨ p % 5 = 3 then p^2 else 1
      else 1
    let v := fun p : ℕ => if (if p ≤ 28 then p.Prime else p.gcd (Nat.factorial 28) = 1) then
      if p % 5 = 1 ∨ p % 5 = 4 then (p-1)^2
      else if p % 5 = 2 ∨ p % 5 = 3 then p^2-1 else 1
      else 1
    let A := Nat.rec 1 (fun i z => z * u i) 801
    let B := Nat.rec 1 (fun i z => z * v i) 801
    0 < B ∧ 152645 * B ≤ 100000 * A ∧ 100000 * A ≤ 152655 * B := by
  decide +kernel

/-- Turn a pair of kernel-computed integer products into a real product. -/
private theorem quotient (u v : ℕ → ℕ) (n : ℕ) :
    (∏ p ∈ range n, ((u p : ℝ) / (v p : ℝ))) =
      ((Nat.rec 1 (fun i z => z * u i) n : ℕ) : ℝ) / (Nat.rec 1 (fun i z => z * v i) n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]

private theorem telescope (C : ℕ → ℝ)
    (pre : 1.52645 ≤ ∏ i ∈ range 801, C i ∧ (∏ i ∈ range 801, C i) ≤ 1.52655)
    (step : ∀ p : ℕ, 801 ≤ p →
      (p : ℝ)*(p-2 : ℝ)/((p:ℝ)-1)^2 ≤ C p ∧ C p ≤ (p:ℝ)^2/((p:ℝ)^2-1))
    (n : ℕ) (hn : 801 ≤ n) :
    1.5245 ≤ ∏ i ∈ range n, C i ∧ (∏ i ∈ range n, C i) ≤ 1.5285 := by
  have strong :
      1.5245 * ((n:ℝ)-1) / ((n:ℝ)-2) ≤ ∏ i ∈ range n, C i ∧
      (∏ i ∈ range n, C i) ≤ 1.5285 * ((n:ℝ)-1) / n := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨le_trans (by norm_num) pre.1, le_trans pre.2 (by norm_num)⟩
    | succ n hn ih =>
      have h : (801:ℝ) ≤ n := by exact_mod_cast hn
      have a : 0 < (n:ℝ)-1 := by linarith
      have b : 0 < (n:ℝ)-2 := by linarith
      have c : 0 < (n:ℝ) := by linarith
      have d : 0 < (n:ℝ)+1 := by linarith
      have hnz : (n:ℝ)^2-1 ≠ 0 := by nlinarith
      obtain ⟨lo,hi⟩ := step n hn
      have pos : 0 ≤ C n := le_trans (by positivity) lo
      rw [prod_range_succ, Nat.cast_succ]
      constructor
      · refine le_trans (le_of_eq ?_) (mul_le_mul ih.1 lo (by positivity)
          (le_trans (by positivity) ih.1))
        rw [show (n:ℝ)+1-1 = n by ring,show (n:ℝ)+1-2 = (n:ℝ)-1 by ring]
        field_simp
      · refine le_trans (mul_le_mul ih.2 hi pos (by positivity)) (le_of_eq ?_)
        rw [show (n:ℝ)+1-1 = n by ring]
        field_simp
        ring
  have h : (801:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · exact le_trans ((le_div_iff₀ (by linarith : 0 < (n:ℝ)-2)).2 (by linarith)) strong.1
  · exact le_trans strong.2 ((div_le_iff₀ (by linarith : 0 < (n:ℝ))).2 (by linarith))

private theorem decimal_bounds (A B : ℕ)
    (cert : 0 < B ∧ 152645 * B ≤ 100000 * A ∧ 100000 * A ≤ 152655 * B) :
    1.52645 ≤ (A:ℝ) / B ∧ (A:ℝ) / B ≤ 1.52655 := by
  have pos : (0:ℝ) < B := by exact_mod_cast cert.1
  have l : 152645 * (B:ℝ) ≤ 100000 * (A:ℝ) := by exact_mod_cast cert.2.1
  have h : 100000 * (A:ℝ) ≤ 152655 * (B:ℝ) := by exact_mod_cast cert.2.2
  exact ⟨(le_div_iff₀ pos).mpr (by linarith only [l]), (div_le_iff₀ pos).mpr (by linarith only [h])⟩

private theorem trial (p : ℕ) (hp : p < 801) :
    (if p ≤ 28 then p.Prime else p.gcd (Nat.factorial 28) = 1) ↔ p.Prime := by
  by_cases h : p ≤ 28
  · simp [h]
  rw [if_neg h]
  constructor
  · intro e
    by_contra notprime
    have hmin := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp
      (show Nat.Coprime p (Nat.factorial 28) from e)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) notprime
    have hh : 29^2 ≤ p.minFac^2 := Nat.pow_le_pow_left hmin 2
    omega
  · exact fun prime => prime.coprime_factorial_of_lt (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem short_prod :
    let K := fun p : ℕ => if p.Prime then
    if p % 5 = 1 ∨ p % 5 = 4 then (p:ℝ)*(p-2)/(p-1)^2
    else if p % 5 = 2 ∨ p % 5 = 3 then (p:ℝ)^2/((p:ℝ)^2-1) else 1
    else 1
    1.52645 ≤ ∏ i ∈ range 801, K i ∧ (∏ i ∈ range 801, K i) ≤ 1.52655 := by
  let K := fun p : ℕ => if p.Prime then
    if p % 5 = 1 ∨ p % 5 = 4 then (p:ℝ)*(p-2)/(p-1)^2
    else if p % 5 = 2 ∨ p % 5 = 3 then (p:ℝ)^2/((p:ℝ)^2-1) else 1
    else 1
  let u := fun p : ℕ => if (if p ≤ 28 then p.Prime else p.gcd (Nat.factorial 28) = 1) then
    if p % 5 = 1 ∨ p % 5 = 4 then p * (p-2)
    else if p % 5 = 2 ∨ p % 5 = 3 then p^2 else 1
    else 1
  let v := fun p : ℕ => if (if p ≤ 28 then p.Prime else p.gcd (Nat.factorial 28) = 1) then
    if p % 5 = 1 ∨ p % 5 = 4 then (p-1)^2
    else if p % 5 = 2 ∨ p % 5 = 3 then p^2-1 else 1
    else 1
  have eq : (∏ i ∈ range 801, K i) = ∏ i ∈ range 801, ((u i : ℝ) / (v i : ℝ)) := by
    apply prod_congr rfl
    intro p hp
    have e := trial p (mem_range.mp hp)
    dsimp only [u,v,K]
    simp only [e]
    by_cases pr : p.Prime
    · have h2 := pr.two_le
      have hsq : 1 ≤ p^2 := by nlinarith
      simp only [if_pos pr]
      split_ifs <;> simp [Nat.cast_sub h2, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub hsq]
    · simp [pr]
  change 1.52645 ≤ ∏ i ∈ range 801, K i ∧ (∏ i ∈ range 801, K i) ≤ 1.52655
  rw [eq,quotient]
  exact decimal_bounds (Nat.rec 1 (fun i z => z * u i) 801)
    (Nat.rec 1 (fun i z => z * v i) 801) prefix_bounds

private theorem product_bounds :
    let C := fun p : ℕ => if p.Prime then
    if p % 5 = 1 ∨ p % 5 = 4 then ((p:ℝ)-2)/(p-1)
    else if p % 5 = 2 ∨ p % 5 = 3 then (p:ℝ)/(p-1) else 1
    else 1
    let D := fun p : ℕ => if p.Prime then
    if p % 5 = 1 ∨ p % 5 = 4 then ((p:ℝ)-1)/p
    else if p % 5 = 2 ∨ p % 5 = 3 then ((p:ℝ)+1)/p else 1
    else 1
    ∀ n : ℕ, 801 ≤ n →
      2.3232 ≤ ∏ i ∈ range n, D i → (∏ i ∈ range n, D i) ≤ 2.3236 →
      3.5411 ≤ ∏ i ∈ range n, C i ∧ (∏ i ∈ range n, C i) ≤ 3.5519 := by
  let K := fun p : ℕ => if p.Prime then
    if p % 5 = 1 ∨ p % 5 = 4 then (p:ℝ)*(p-2)/(p-1)^2
    else if p % 5 = 2 ∨ p % 5 = 3 then (p:ℝ)^2/((p:ℝ)^2-1) else 1
    else 1
  have step (p : ℕ) (hp : 801 ≤ p) :
      (p:ℝ)*(p-2)/(p-1)^2 ≤ K p ∧ K p ≤ (p:ℝ)^2/((p:ℝ)^2-1) := by
    have h : (801:ℝ) ≤ p := by exact_mod_cast hp
    have h1 : (0:ℝ) < p-1 := by linarith
    have l : (p:ℝ)*(p-2)/(p-1)^2 ≤ 1 :=
      (div_le_iff₀ (sq_pos_of_pos h1)).mpr (by nlinarith)
    have u : 1 ≤ (p:ℝ)^2/((p:ℝ)^2-1) :=
      (le_div_iff₀ (by nlinarith : (0:ℝ) < (p:ℝ)^2-1)).mpr (by linarith)
    unfold K
    split_ifs <;> first | exact ⟨l,u⟩ | exact ⟨le_rfl,l.trans u⟩ | exact ⟨l.trans u,le_rfl⟩
  intro C D n hn hd hu
  have eq : ∀ p : ℕ, C p = D p * K p := by
    intro p
    dsimp only [C,D,K]
    by_cases pr : p.Prime
    · have h : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
      have pp : (0:ℝ) < p := by linarith
      have h1 : (0:ℝ) < p-1 := by linarith
      have h2 : (0:ℝ) < (p:ℝ)^2-1 := by nlinarith
      simp only [if_pos pr]
      split_ifs <;> field_simp
      ring
    · simp [pr]
  obtain ⟨a,b⟩ := telescope K short_prod step n hn
  simp_rw [eq]
  rw [prod_mul_distrib]
  constructor
  · exact le_trans (by norm_num : (3.5411:ℝ) ≤ 2.3232 * 1.5245)
      (mul_le_mul hd a (by norm_num) (le_trans (by norm_num) hd))
  · exact le_trans (mul_le_mul hu b (le_trans (by norm_num) a) (by norm_num))
      (by norm_num : (2.3236:ℝ) * 1.5285 ≤ 3.5519)

/-- A fixed-precision, logarithmically weighted version of the prime-value
estimate. The factor two accounts for the degree of the polynomial. -/
def H1 : Prop :=
  let C := fun p : ℕ => if p.Prime then
    if p % 5 = 1 ∨ p % 5 = 4 then ((p:ℝ)-2)/(p-1)
    else if p % 5 = 2 ∨ p % 5 = 3 then (p:ℝ)/(p-1) else 1
    else 1
  let P := fun n : ℕ => (Nat.primeCounting' (10^n) : ℝ)
  ∀ᶠ n in atTop,
    |2 * (∑ i ∈ range n, ((a n : ℝ) - a i)) -
      (∏ p ∈ range n, C p) * (∑ i ∈ range n, (P n - P i))| ≤
      (∑ i ∈ range n, (P n - P i)) / 10000

/-- The inverse Euler product at one for the quadratic character modulo five.
Its expected value is √5 / (2 log ((1+√5)/2)). -/
def H2 : Prop :=
  let D := fun p : ℕ => if p.Prime then
    if p % 5 = 1 ∨ p % 5 = 4 then ((p:ℝ)-1)/p
    else if p % 5 = 2 ∨ p % 5 = 3 then ((p:ℝ)+1)/p else 1
    else 1
  ∀ᶠ n in atTop, 2.3232 ≤ ∏ p ∈ range n, D p ∧ (∏ p ∈ range n, D p) ≤ 2.3236

theorem main : H1 → H2 → OMA.R_OeisA115366_conjecture_R1_H2_R1.H2 := by
  intro h1 h2
  let A (n : ℕ) := (a n : ℝ)
  let P (n : ℕ) := (Nat.primeCounting' (10^n) : ℝ)
  have hp : Tendsto P atTop atTop := by
    have hn : Tendsto (fun n : ℕ => (10:ℕ)^n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact tendsto_natCast_atTop_atTop.comp (Nat.tendsto_primeCounting'.comp hn)
  suffices h : ∀ᶠ n in atTop, 177 * P n ≤ 100 * A n ∧ 100 * A n ≤ 178 * P n by
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    refine ⟨N,fun n hn => ?_⟩
    have hh := hN n hn
    dsimp only [P,A] at hh
    exact_mod_cast hh
  apply transfer A P hp
  unfold H1 at h1
  unfold H2 at h2
  filter_upwards [h1, h2, eventually_ge_atTop 801] with n he hd hn
  obtain ⟨lo,hi⟩ := product_bounds n hn hd.1 hd.2
  have nonneg : 0 ≤ ∑ i ∈ range n, (P n - P i) := by
    refine sum_nonneg fun i h => sub_nonneg.mpr ?_
    unfold P
    exact_mod_cast Nat.monotone_primeCounting' (Nat.pow_le_pow_right
      (by decide : 0 < 10) (mem_range.mp h).le)
  obtain ⟨e1,e2⟩ := abs_le.mp he
  constructor
  · linarith only [e1, mul_le_mul_of_nonneg_right lo nonneg]
  · linarith only [e2, mul_le_mul_of_nonneg_right hi nonneg]

end OMA.R_OeisA115366_conjecture_R1_H2_R1_H2_R1
