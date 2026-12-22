import OMAReductions.R_OeisA234642_conjecture_R2_H1_R1_H2_R1
import Mathlib

/-
# A234642. A one-class lower bound for the mod-six density term

The analytic inputs are the lower and upper bounds of Corollary 1.6 in
M. A. Bennett, G. Martin, K. O'Bryant and A. Rechnitzer, Explicit bounds
for primes in arithmetic progressions, https://arxiv.org/abs/1802.00085 .
Here q = 6, φ(q) = 2 and x ≥ 4000 > 50 q². We leave both inequalities
as explicit hypotheses. No estimate for Goldbach correlations is used.

Write P for the number of primes from 5 through x = 2t. Both reduced
classes have at least 3P/7 primes by the progression estimates. Choose
one class r whose reflection x-r is also reduced. Its contribution is
at least (3P/7)² divided by the class size C. Since 49 C ≤ 9 (x+1),
this term alone suffices. The proof also works for prime t.
-/

namespace OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1

open Finset

/-- Lower half of Bennett, Martin, O'Bryant and Rechnitzer, Corollary 1.6,
specialized to the two reduced classes modulo six. -/
def H1 : Prop :=
  ∀ x r : ℕ, 4000 ≤ x → (r = 1 ∨ r = 5) →
    (x : ℝ) / (2 * Real.log x) <
      (((range (x+1)).filter (fun n => n%6 = r ∧ n.Prime)).card : ℝ)

/-- Upper half of the same explicit progression estimate. -/
def H2 : Prop :=
  ∀ x r : ℕ, 4000 ≤ x → (r = 1 ∨ r = 5) →
    (((range (x+1)).filter (fun n => n%6 = r ∧ n.Prime)).card : ℝ) <
      (x : ℝ) / (2 * Real.log x) * (1 + 5 / (2 * Real.log x))

theorem prime_classes {n : ℕ} (hn : 5 ≤ n) (hp : n.Prime) : n%6 = 1 ∨ n%6 = 5 := by
  have h2 : ¬ 2 ∣ n := fun h => (Nat.dvd_prime hp).mp h |>.elim (by omega) (by omega)
  have h3 : ¬ 3 ∣ n := fun h => (Nat.dvd_prime hp).mp h |>.elim (by omega) (by omega)
  omega

theorem split_count (x : ℕ) (f : ℕ → ℚ)
    (hf : ∀ n, f n = if 5 ≤ n ∧ n.Prime then 1 else 0) :
    (∑ n ∈ range (x+1), f n) =
      (∑ n ∈ (range (x+1)).filter (fun n => n%6 = 1), f n) +
      (∑ n ∈ (range (x+1)).filter (fun n => n%6 = 5), f n) := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro n _
  rw [hf]
  by_cases h : 5 ≤ n ∧ n.Prime
  · rcases prime_classes h.1 h.2 with e | e <;> simp [e]
  · simp [h]

theorem class_count {x r : ℕ} (hr : r = 1 ∨ r = 5) (f : ℕ → ℚ)
    (hf : ∀ n, f n = if 5 ≤ n ∧ n.Prime then 1 else 0) :
    (∑ n ∈ (range (x+1)).filter (fun n => n%6 = r), f n) =
    (((range (x+1)).filter (fun n => n%6 = r ∧ n.Prime)).card : ℚ) := by
  simp only [hf, ← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
  apply congrArg (fun S : Finset ℕ => (S.card : ℚ))
  ext n
  simp only [mem_filter]
  constructor
  · rintro ⟨h, e, _, hp⟩
    exact ⟨h, e, hp⟩
  · rintro ⟨h, e, hp⟩
    have := hp.two_le
    exact ⟨h, e, by omega, hp⟩

theorem log_floor {x : ℕ} (hx : 4000 ≤ x) : (15 : ℝ) / 2 ≤ Real.log x := by
  have hw : (2:ℝ)^11 ≤ x := by exact_mod_cast (show 2^11 ≤ x by omega)
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2^11) hw
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith [Real.log_two_gt_d9]

theorem compare_counts (lo : H1) (hi : H2) {x r s : ℕ} (hx : 4000 ≤ x)
    (hr : r = 1 ∨ r = 5) (hs : s = 1 ∨ s = 5) :
    3 * ((range (x+1)).filter (fun n => n%6 = s ∧ n.Prime)).card ≤
      4 * ((range (x+1)).filter (fun n => n%6 = r ∧ n.Prime)).card := by
  have hlog := log_floor hx
  have hpos : 0 < 2 * Real.log x := by linarith
  have hc : 1 + 5 / (2 * Real.log x) ≤ (4:ℝ)/3 := by
    have : 5 / (2 * Real.log x) ≤ (1:ℝ)/3 := by
      rw [div_le_iff₀ hpos]
      linarith
    linarith
  have hw := mul_le_mul_of_nonneg_left hc
    (div_nonneg (Nat.cast_nonneg x) hpos.le)
  have ha := lo x r hx hr
  have hb := (hi x s hx hs).le.trans hw
  have hh : 3 * (((range (x+1)).filter (fun n => n%6 = s ∧ n.Prime)).card : ℝ) ≤
      4 * (((range (x+1)).filter (fun n => n%6 = r ∧ n.Prime)).card : ℝ) := by linarith
  exact_mod_cast hh

theorem balance (lo : H1) (hi : H2) {x : ℕ} (hx : 4000 ≤ x)
    (f : ℕ → ℚ) (hf : ∀ n, f n = if 5 ≤ n ∧ n.Prime then 1 else 0)
    (r : ℕ) (hr : r = 1 ∨ r = 5) :
    3 * (∑ n ∈ range (x+1), f n) ≤
      7 * ∑ n ∈ (range (x+1)).filter (fun n => n%6 = r), f n := by
  have h1 : 1 = (1:ℕ) ∨ 1 = 5 := .inl rfl
  have h5 : 5 = (1:ℕ) ∨ 5 = 5 := .inr rfl
  rw [split_count x f hf, class_count h1 f hf, class_count h5 f hf, class_count hr f hf]
  norm_cast
  have := compare_counts lo hi hx h1 h5
  have := compare_counts lo hi hx h5 h1
  rcases hr with rfl | rfl <;> omega

theorem compatible (t : ℕ) :
    ∃ r s : ℕ, (r = 1 ∨ r = 5) ∧ (s = 1 ∨ s = 5) ∧
      ∀ n ≤ 2*t, (n % 6 = r ↔ (2*t-n) % 6 = s) := by
  rcases (show t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2 by omega) with h | h | h
  · exact ⟨1, 5, .inl rfl, .inr rfl, by omega⟩
  · exact ⟨1, 1, .inl rfl, .inl rfl, by omega⟩
  · exact ⟨5, 5, .inr rfl, .inr rfl, by omega⟩

theorem reflect_sum {x r s : ℕ} (f : ℕ → ℚ)
    (h : ∀ n ≤ x, (n % 6 = r ↔ (x-n) % 6 = s)) :
    ∑ n ∈ (range (x+1)).filter (fun n => n%6 = r), f (x-n) =
      ∑ n ∈ (range (x+1)).filter (fun n => n%6 = s), f n := by
  apply sum_bij' (fun n _ => x-n) (fun n _ => x-n)
  · intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    exact ⟨by omega, (h n (by omega)).mp hn.2⟩
  · intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    refine ⟨by omega, (h (x-n) (by omega)).mpr ?_⟩
    rw [show x-(x-n) = n by omega]
    exact hn.2
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    omega
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    omega
  · intros; rfl

theorem class_size {x r : ℕ} (hx : 48 ≤ x) (hr : r = 1 ∨ r = 5) :
    let C := ((range (x+1)).filter (fun n => n%6 = r)).card
    0 < C ∧ 49*C ≤ 9*(x+1) := by
  let S := (range (x+1)).filter (fun n => n%6 = r)
  have hm (n) (hn : n ∈ S) : n < x+1 ∧ n%6 = r := by
    simpa only [S, mem_filter, mem_range] using hn
  have hc : S.card ≤ (range (x/6+1)).card := by
    apply card_le_card_of_injOn (fun n => n/6)
    · intro n hn
      have := hm n hn
      change n/6 ∈ range (x/6+1)
      rw [mem_range]
      omega
    · intro n hn m hm' he
      have := hm n hn
      have := hm m hm'
      change n/6 = m/6 at he
      omega
  rw [card_range] at hc
  exact ⟨card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩⟩,
    show 49*S.card ≤ 9*(x+1) by omega⟩

theorem compare_term {P A B C X : ℚ}
    (hP : 0 ≤ P) (hC : 0 < C) (hX : 0 < X)
    (hA : 3*P ≤ 7*A) (hB : 3*P ≤ 7*B) (hsize : 49*C ≤ 9*X) :
    P^2 / X ≤ C * (A/C) * (B/C) := by
  have hprod : 9*P^2 ≤ 49*(A*B) := by
    nlinarith [mul_le_mul hA hB (by linarith : 0 ≤ 3*P) (by linarith : 0 ≤ 7*A)]
  have hh : P^2 * C ≤ A*B*X := by
    nlinarith [mul_le_mul_of_nonneg_left hsize (sq_nonneg P),
      mul_le_mul_of_nonneg_right hprod hX.le]
  rw [show C * (A/C) * (B/C) = (A*B)/C by field_simp]
  exact (div_le_div_iff₀ hX hC).mpr hh

theorem density_of_balance (t : ℕ) (ht : 48 ≤ 2*t) (f : ℕ → ℚ)
    (hf : ∀ n, 0 ≤ f n)
    (bal : ∀ r : ℕ, r = 1 ∨ r = 5 →
      3 * (∑ n ∈ range (2*t+1), f n) ≤
        7 * ∑ n ∈ (range (2*t+1)).filter (fun n => n%6 = r), f n) :
    (∑ n ∈ range (2*t+1), f n)^2 / (2*(t:ℚ)+1) ≤
    ∑ r ∈ range 6,
      let S := (range (2*t+1)).filter (fun n => n%6 = r)
      (S.card : ℚ) * ((∑ n ∈ S, f n) / (S.card:ℚ)) *
        ((∑ n ∈ S, f (2*t-n)) / (S.card:ℚ)) := by
  obtain ⟨r, s, hr, hs, he⟩ := compatible t
  refine le_trans ?_ (single_le_sum (f := fun r =>
      let S := (range (2*t+1)).filter (fun n => n%6 = r)
      (S.card : ℚ) * ((∑ n ∈ S, f n) / (S.card:ℚ)) *
        ((∑ n ∈ S, f (2*t-n)) / (S.card:ℚ))) ?_ (mem_range.mpr (by omega : r < 6)))
  · dsimp only
    rw [reflect_sum f he]
    obtain ⟨hc, hsize⟩ := class_size ht hr
    apply compare_term (sum_nonneg fun n _ => hf n) _ (by positivity) (bal r hr) (bal s hs)
    · exact_mod_cast hsize
    · exact_mod_cast hc
  · intro i _
    dsimp only
    exact mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (sum_nonneg fun n _ => hf n) (by positivity)))
      (div_nonneg (sum_nonneg fun n _ => hf _) (by positivity))

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro lo hi t _ ht
  let f : ℕ → ℚ := fun n => if 5 ≤ n ∧ n.Prime then 1 else 0
  have hf (n : ℕ) : 0 ≤ f n := by unfold f; split <;> norm_num
  exact density_of_balance t (by omega) f hf
    (balance lo hi (by omega : 4000 ≤ 2*t) f (fun _ => rfl))

end OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1
