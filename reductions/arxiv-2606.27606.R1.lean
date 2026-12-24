import OMAStatements.S_arxiv_2606_27606

/-!
A quantitative reduction of Peng's Problem 3.4. The diagonal weights in H2
are redistributed along shifts before taking geometric means. H1 controls
the cost of this redistribution. The only possible excess occurs for pairs
whose larger member exceeds eight times the smaller.
-/

namespace OMA.R_arxiv_2606_27606_R1

open OMA.S_arxiv_2606_27606
open Finset

def H1 : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    (a+b)*(a^2+a*b+b^2) ≤ (if b ≤ 8*a then (1:ℝ) else 1007/1000) *
      (Real.sqrt ((b^3 - 7/10*a^2*b)*((a+b)^3 + 7/10*a^2*(a+b))) +
       Real.sqrt (2*a^3*((a+b)^3 + 7/10*b^2*(a+b))))

def H2 : Prop :=
  ∀ (N : ℕ) (x : ℕ → ℝ) (F G : ℕ → ℕ → ℝ), (∀ n, N < n → x n = 0) →
    (∀ a b, 0 ≤ F a b) → (∀ a b, 0 ≤ G a b) →
    (∀ a b, F a b + (if a < b then G a (b-a) else 0) = 2*(b:ℝ)^3) →
    let s := Icc 1 N
    (∑ a ∈ s, ∑ b ∈ s, (Real.sqrt (F a b * G a b) + Real.sqrt (F b a * G b a)) *
        x a * x b * x (a+b)) +
    (∑ a ∈ s, ∑ b ∈ s, x a * (Real.sqrt (F a b) * x b - Real.sqrt (G a b) * x (a+b))^2) =
      2 * (∑ a ∈ s, x a) * (∑ b ∈ s, (b:ℝ)^3 * x b^2)

/-- Recovery of the remaining cost on widely separated pairs.
The test only applies when the explicit sum of squares is small. -/
def H3 : Prop :=
  ∀ (N : ℕ) (x : ℕ → ℝ), (∀ n, 0 ≤ x n) → (∀ n, N < n → x n = 0) →
    let s := Icc 1 N
    let F (a b : ℕ) : ℝ := if a < b then (b:ℝ)^3 - 7/10*(a:ℝ)^2*b else 2*(b:ℝ)^3
    let G (a b : ℕ) : ℝ := ((a:ℝ)+b)^3 + 7/10*(a:ℝ)^2*(a+b)
    let D (a b : ℕ) := Real.sqrt (F a b * G a b) + Real.sqrt (F b a * G b a)
    let K (a b : ℕ) := ((a:ℝ)+b)*((a:ℝ)^2 + (a:ℝ)*b + (b:ℝ)^2)
    let W (a b : ℕ) := if b ≤ 8*a ∧ a ≤ 8*b then (0:ℝ) else 7/1007 * K a b
    let T := ∑ a ∈ s, ∑ b ∈ s, W a b * x a * x b * x (a+b)
    let S := ∑ a ∈ s, ∑ b ∈ s, x a * (Real.sqrt (F a b) * x b - Real.sqrt (G a b) * x (a+b))^2
    S < T → T - S ≤ ∑ a ∈ s, ∑ b ∈ s, max 0 (D a b + W a b - K a b) * x a * x b * x (a+b)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2606_27606.main := by
  intro sharp account recover N x hx cut
  specialize recover N x hx cut
  extract_lets s F G D K W T S at recover
  have hf : ∀ a b, 0 ≤ F a b := by
    intro a b
    unfold F
    split
    · have h : (a:ℝ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg a) h 2
      nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg b), pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 3]
    · positivity
  have hg : ∀ a b, 0 ≤ G a b := by intros; unfold G; positivity
  have hi : ∀ a b, F a b + (if a < b then G a (b-a) else 0) = 2*(b:ℝ)^3 := by
    intro a b
    unfold F G
    split
    · rename_i h
      rw [Nat.cast_sub h.le]
      ring
    · ring
  have sumEq : (∑ a ∈ s, ∑ b ∈ s, D a b * x a * x b * x (a+b)) + S =
      2 * A N x * E3 N x := account N x F G cut hf hg hi
  have ordered (a b : ℕ) (h : a ≤ b) : K a b ≤ D a b + W a b := by
    have low : (b:ℝ)^3 - 7/10*(a:ℝ)^2*b ≤ F a b := by
      unfold F
      split
      · exact le_rfl
      · exact (sub_le_self _ (by positivity)).trans (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 3])
    have sec : F b a = 2*(a:ℝ)^3 := if_neg (not_lt.mpr h)
    have cmp := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right low (hg a b))
    have z := sharp a b (by positivity) (by exact_mod_cast h)
    unfold D K W
    rw [sec]
    unfold G at cmp ⊢
    rw [add_comm (b:ℝ) a]
    by_cases p : b ≤ 8*a
    · rw [if_pos (show (b:ℝ) ≤ 8*a by exact_mod_cast p)] at z
      rw [if_pos (And.intro p (by omega))]
      linarith only [z,cmp]
    · rw [if_neg (show ¬(b:ℝ) ≤ 8*a by exact_mod_cast p)] at z
      rw [if_neg (fun u => p u.1)]
      linarith only [z,cmp]
  have pay (a b : ℕ) : 0 ≤ D a b + W a b - K a b := by
    apply sub_nonneg.mpr
    rcases le_total a b with h|h
    · exact ordered a b h
    have k : K a b = K b a := by unfold K; ring
    have w : W a b = W b a := by unfold W; rw [k]; exact if_congr and_comm rfl rfl
    have d : D a b = D b a := add_comm _ _
    rw [d,w,k]
    exact ordered b a h
  let R := ∑ a ∈ s, ∑ b ∈ s, max 0 (D a b + W a b - K a b) * x a * x b * x (a+b)
  have nonneg : 0 ≤ R := by
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (le_max_left _ _) (hx a)) (hx b)) (hx _)
  have eq : R + C N x = (∑ a ∈ s, ∑ b ∈ s, D a b * x a * x b * x (a+b)) + T := by
    unfold R T C
    simp only [s,← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [max_eq_right (pay a b)]
    unfold K
    ring
  have tight : C N x + S ≤ 2 * A N x * E3 N x + T := by linarith only [nonneg,eq,sumEq]
  by_cases h : S < T
  · have need : T - S ≤ R := recover h
    linarith only [need,eq,sumEq]
  · linarith only [tight,h]

end OMA.R_arxiv_2606_27606_R1
