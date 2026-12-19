import OMAReductions.R_oeis_a257162_R1

/-!
# Counting pentagonal indices by square-root increments

For a positive residual t, J(t)=(isqrt(120t)+1)/6 is the last nonnegative
index whose pentagonal floor is strictly below t. In the box
0 ≤ b,c ≤ B = isqrt(n) all residuals are positive. The smooth part of the
count has size at least 5(B+1) before division by six. It suffices to bound
the signed variation of the six-periodic rounding error in that box.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a257162_R1_H1_R1
open OMA.S_oeis_a257162 Finset
open scoped Classical

/-- Signed rounding error in the pentagonal cutoff across the hexagonal
and heptagonal shifts. Its scale here is six times the fractional part. -/
def H1 : Prop := ∀ n : ℕ, 1024 ≤ n →
    let B := n.sqrt
    let J (t : ℕ) := ((120*t).sqrt+1)/6
    let e (t : ℕ) : ℝ := Real.sqrt (120*(t : ℝ))+1-6*(J t : ℝ)
    let f (p : ℕ × ℕ) := n-(polygonal 6 p.1/6+polygonal 7 p.2/7)
    (∑ p ∈ range (B+1) ×ˢ range (B+1), (e (f p+1)-e (f p))) < 5*((B : ℝ)+1)

/-- Uniform lower bound for the smooth part, even for arbitrary shifts
whose residuals are at most n. -/
def H2 : Prop := ∀ n : ℕ, ∀ f : ℕ × ℕ → ℕ,
    let B := n.sqrt
    let S := range (B+1) ×ˢ range (B+1)
    (∀ p ∈ S, f p ≤ n) →
    5*((B : ℝ)+1) ≤ ∑ p ∈ S,
      (Real.sqrt (120*((f p : ℝ)+1))-Real.sqrt (120*(f p : ℝ)))

/-- The completed square is a signed integer identity, valid also at a=0. -/
theorem pent_square (a : ℕ) :
    24*(polygonal 5 a : ℤ)+1=(6*(a : ℤ)-1)^2 := by
  cases a with
  | zero => decide
  | succ a =>
    have even : 2∣(a+1)*a := by
      rcases Nat.even_or_odd a with h|h
      · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) _
      · obtain ⟨j,hj⟩ := h
        exact dvd_mul_of_dvd_left (by omega : 2∣a+1) _
    have e := Nat.div_mul_cancel even
    simp only [polygonal,Nat.reduceSub,Nat.succ_sub_one]
    push_cast
    zify at e
    nlinarith

/-- Exact inversion on the nonnegative half-line, with no spurious
negative-index solution from the other sign of the square root. -/
theorem cutoff (a t : ℕ) (ht : 0 < t) :
    polygonal 5 a/5 < t ↔ a ≤ ((120*t).sqrt+1)/6 := by
  by_cases ha : a=0
  · subst a; simp [polygonal,ht]
  have sq : (6*a-1)^2=24*polygonal 5 a+1 := by
    have e := (pent_square a).symm
    zify [show 1≤6*a by omega]
    exact e
  have isq : (6*a-1)^2 ≤ 120*t ↔ 6*a-1 ≤ (120*t).sqrt := by
    rw [Nat.le_sqrt,pow_two]
  omega

/-- The shell t contains a nonnegative index exactly when the cutoff grows. -/
theorem increment (t : ℕ) (ht : 0 < t) :
    (∃ a : ℕ, polygonal 5 a/5=t) ↔
      ((120*t).sqrt+1)/6 < ((120*(t+1)).sqrt+1)/6 := by
  constructor
  · rintro ⟨a,ea⟩
    have lo := (cutoff a t ht).not
    have hi := (cutoff a (t+1) (by omega)).mp (by omega)
    omega
  · intro inc
    let a := ((120*(t+1)).sqrt+1)/6
    have hi : polygonal 5 a/5<t+1 := (cutoff a _ (by omega)).mpr le_rfl
    have lo := (cutoff a t ht).mp
    exact ⟨a,by dsimp [a] at *; omega⟩

/-- The complete set of nonnegative pentagonal indices at a positive
residual is an interval, so its multiplicity is an integer difference. -/
theorem exact_indices (t : ℕ) (ht : 0 < t) (a : ℕ) :
    polygonal 5 a/5=t ↔ a ∈ Ioc (((120*t).sqrt+1)/6) (((120*(t+1)).sqrt+1)/6) := by
  rw [mem_Ioc,← not_le,← cutoff a t ht,← cutoff a (t+1) (by omega)]
  omega

/-- The integer cutoff is the real floor. Its normalized error is
therefore a bounded fractional part, even at the endpoint t=0. -/
theorem rounding (t : ℕ) :
    let J := ((120*t).sqrt+1)/6
    let e := Real.sqrt (120*(t : ℝ))+1-6*(J : ℝ)
    0 ≤ e ∧ e < 6 ∧ ⌊(Real.sqrt (120*(t : ℝ))+1)/6⌋₊=J := by
  dsimp only
  let K := (120*t).sqrt
  have lo : (K : ℝ) ≤ Real.sqrt (120*(t : ℝ)) := by
    simpa [K] using (Real.nat_sqrt_le_real_sqrt (a := 120*t))
  have hi : Real.sqrt (120*(t : ℝ)) < (K : ℝ)+1 := by
    simpa [K] using (Real.real_sqrt_lt_nat_sqrt_succ (a := 120*t))
  have low : 6*((K+1)/6) ≤ K+1 := by omega
  have high : K+2 ≤ 6*((K+1)/6)+6 := by omega
  have l : (6 : ℝ)*(((K+1)/6 : ℕ) : ℝ) ≤ (K : ℝ)+1 := by exact_mod_cast low
  have h : (K : ℝ)+2 ≤ 6*(((K+1)/6 : ℕ) : ℝ)+6 := by exact_mod_cast high
  change 0 ≤ _-6*(((K+1)/6 : ℕ) : ℝ) ∧ _-6*(((K+1)/6 : ℕ) : ℝ) < 6 ∧ _ = (K+1)/6
  refine ⟨by linarith,by linarith,?_⟩
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith


/-- The square box of other indices leaves a strictly positive residual. -/
theorem box_positive {n b c : ℕ} (hn : 0 < n) (hb : b ≤ n.sqrt) (hc : c ≤ n.sqrt) :
    polygonal 6 b/6+polygonal 7 c/7 < n := by
  have upper (i u : ℕ) (hi : 4 ≤ i) : 2*polygonal i u ≤ (i-2)*u^2 := by
    cases u with
    | zero => simp [polygonal]
    | succ u =>
      have tri := Nat.div_mul_le_self ((u+1)*u) 2
      have mul := Nat.mul_le_mul_left (i-2) tri
      have extra := Nat.mul_le_mul_right (u+1) (show 2 ≤ i-2 by omega)
      simp only [polygonal,Nat.succ_sub_one]
      nlinarith only [mul,extra]
  have bs := upper 6 b (by decide)
  have cs := upper 7 c (by decide)
  have bq := Nat.le_sqrt.mp hb
  have cq := Nat.le_sqrt.mp hc
  have bd := Nat.div_mul_le_self (polygonal 6 b) 6
  have cd := Nat.div_mul_le_self (polygonal 7 c) 7
  norm_num at bs cs
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a257162_R1.H1 := by
  intro err bound n hn
  let B := n.sqrt
  let S := range (B+1) ×ˢ range (B+1)
  let f (p : ℕ × ℕ) := n-(polygonal 6 p.1/6+polygonal 7 p.2/7)
  let J (t : ℕ) := ((120*t).sqrt+1)/6
  let e (t : ℕ) : ℝ := Real.sqrt (120*(t : ℝ))+1-6*(J t : ℝ)
  have small : (∑ p ∈ S, (e (f p+1)-e (f p))) < 5*((B : ℝ)+1) := err n hn
  have big := bound n f fun p _ => Nat.sub_le _ _
  by_contra! none
  have eq (p : ℕ × ℕ) (hp : p∈S) : J (f p+1)=J (f p) := by
    obtain ⟨hb,hc⟩ := mem_product.mp hp
    have lt := box_positive (by omega : 0 < n) (show p.1≤n.sqrt from by simpa [B] using mem_range.mp hb)
      (show p.2≤n.sqrt from by simpa [B] using mem_range.mp hc)
    have positive : 0<f p := by dsimp [f]; omega
    have mono : J (f p) ≤ J (f p+1) :=
      Nat.div_le_div_right (Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1)
    apply le_antisymm _ mono
    by_contra! grow
    obtain ⟨a,ha⟩ := (increment (f p) positive).mpr grow
    exact none a p.1 p.2 (by dsimp [f] at ha; omega)
  have sums : (∑ p ∈ S, (e (f p+1)-e (f p))) =
      ∑ p ∈ S, (Real.sqrt (120*((f p : ℝ)+1))-Real.sqrt (120*(f p : ℝ))) := by
    apply sum_congr rfl
    intro p hp
    dsimp only [e]
    rw [eq p hp,Nat.cast_add,Nat.cast_one]
    ring
  rw [sums] at small
  exact (not_lt_of_ge big) small

end OMA.R_oeis_a257162_R1_H1_R1
