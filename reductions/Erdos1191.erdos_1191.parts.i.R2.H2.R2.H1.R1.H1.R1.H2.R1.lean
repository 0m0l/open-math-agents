import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1

-- Reduction Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1.R1.H2.R1 of step Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1.R1.H2
-- Credit: @Schnuffel356

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1_H2_R1

open Set

/- Partition the new shell at scale k into 2^(k/4) equal bins.
The collision statistic counts ordered pairs in a common bin, including
the diagonal. The first step is independent of Sidon. The second asks
for a cheap interval of shells, with no pointwise lower bound assumed.
The initial prefix costs at most one unit by the moderate density cap. -/
def H1 : Prop :=
  ∀ (A : Set ℕ) (k : ℕ),
    let b : ℕ := 2 ^ (k - k / 4)
    let x := fun i : ℕ => ((A ∩ Icc 1 (2^i)).ncard : ℝ)
    (x (k+1) - x k)^2 / 2^k ≤
      (∑ t ∈ Finset.range (2^(k/4)),
        ((A ∩ Ioc (2^k + t*b) (2^k + (t+1)*b)).ncard : ℝ)^2) / b

def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℕ, ∀ J : ℕ, 1 ≤ J → ∃ n : ℕ, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Icc 1 (2^(J+n)) → IsSidon (S : Set ℕ) →
    let a := ((S : Set ℕ) ∩ Icc 1 (2^J)).ncard
    2^J < 4*a^2 → 1000*d*a^2 < (1000*d-1)*2^J → C*2^J < a^2*J →
    let E := fun k : ℕ =>
      let b : ℕ := 2 ^ (k - k / 4)
      (∑ t ∈ Finset.range (2^(k/4)),
        (((S : Set ℕ) ∩ Ioc (2^k + t*b) (2^k + (t+1)*b)).ncard : ℝ)^2) / b
    6 * (d : ℝ) * (1 + ∑ i ∈ Finset.range n, E (J+i)) <
      ∑ i ∈ Finset.range n, (1 : ℝ) / ↑(J+i+1)

lemma transfer (x E : ℕ → ℝ)
    (h : ∀ k, (x (k+1) - x k)^2 / 2^k ≤ E k) (J n : ℕ) :
    let p := fun k : ℕ => x k ^ 2 / 2^k
    (∑ i ∈ Finset.range n, p (J+i+1)) + 3*p (J+n) ≤
      3*p J + 6*∑ i ∈ Finset.range n, E (J+i) := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Nat.add_assoc J n 1]
    have step : 4 * (x (J+n+1)^2 / 2^(J+n+1)) ≤
        3 * (x (J+n)^2 / 2^(J+n)) + 6 * E (J+n) := by
      have aux : 2 * x (J+n+1)^2 ≤ 3 * x (J+n)^2 +
          6 * (x (J+n+1) - x (J+n))^2 := by
        nlinarith [sq_nonneg (2*x (J+n+1) - 3*x (J+n))]
      have q := div_le_div_of_nonneg_right aux (show (0:ℝ) ≤ 2^(J+n) by positivity)
      rw [pow_succ (2:ℝ) (J+n)]
      calc
        _ = 2 * x (J+n+1)^2 / 2^(J+n) := by ring
        _ ≤ _ := q
        _ ≤ _ := by
          rw [add_div, mul_div_assoc, mul_div_assoc]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h (J+n)) (by norm_num))
    linarith only [step, ih]

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1.H2 := by
  intro bins budget d hd
  obtain ⟨C,hC⟩ := budget d hd
  refine ⟨C, fun J hJ => ?_⟩
  obtain ⟨n,hn⟩ := hC J hJ
  refine ⟨J+n, by omega, fun S hs sid lo hi spike => ?_⟩
  let x := fun i : ℕ => (((S : Set ℕ) ∩ Icc 1 (2^i)).ncard : ℝ)
  let E := fun k : ℕ =>
    let b : ℕ := 2 ^ (k - k / 4)
    (∑ t ∈ Finset.range (2^(k/4)),
      (((S : Set ℕ) ∩ Ioc (2^k + t*b) (2^k + (t+1)*b)).ncard : ℝ)^2) / b
  have cheap : 6 * (d : ℝ) * (1 + ∑ i ∈ Finset.range n, E (J+i)) <
      ∑ i ∈ Finset.range n, (1 : ℝ) / ↑(J+i+1) := hn S hs sid lo hi spike
  have cap : x J ^ 2 / 2^J ≤ 1 := by
    have hh := hi.trans_le (Nat.mul_le_mul_right (2^J) (Nat.sub_le (1000*d) 1))
    have hlt := Nat.lt_of_mul_lt_mul_left hh
    rw [div_le_iff₀ (by positivity), one_mul]
    dsimp [x]
    exact_mod_cast hlt.le
  have tr := transfer x E (bins S) J n
  have upper : (∑ i ∈ Finset.range n, x (J+i+1)^2 / 2^(J+i+1)) ≤
      6 * (1 + ∑ i ∈ Finset.range n, E (J+i)) := by
    have pos : 0 ≤ x (J+n)^2 / 2^(J+n) := by positivity
    linarith only [tr, cap, pos]
  by_contra! bad
  have lower : (∑ i ∈ Finset.range n, (1 : ℝ) / ↑(J+i+1)) ≤
      d * (∑ i ∈ Finset.range n, x (J+i+1)^2 / 2^(J+i+1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi' => ?_
    have hi'' := Finset.mem_range.mp hi'
    have hb := bad (J+i+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    dsimp [x]
    exact_mod_cast hb.le
  linarith only [cheap, lower, mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α := ℝ) d)]

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1_H2_R1
