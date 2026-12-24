import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2

-- Credit: @HrBDev
/-! For a basin pair n,n+1, call a missing midpoint 2n+1 a loss.
The harmonic mass of new left pairs is at most twice the loss mass plus two.
An isolated successful midpoint forces a new left pair within two subdivisions
by odd_return. Hence total mixed mass is at most 12 + 13 times the loss mass. -/
namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2_H2_R1

open CollatzConjecture Classical Finset
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3

lemma pairs (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (2*N), f k = ∑ n ∈ range N, (f (2*n) + f (2*n+1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

lemma tail_bound (f : ℕ → ℝ) (hf : ∀ n, f n ≤ 1 / (n + 1 : ℝ)) (N : ℕ) :
    ∑ n ∈ range (2*N), f n ≤ (∑ n ∈ range N, f n) + 1 := by
  rw [two_mul, sum_range_add]
  apply add_le_add_right
  calc
    _ ≤ ∑ _i ∈ range N, 1 / (N + 1 : ℝ) := by
      apply sum_le_sum
      intro i _
      refine (hf _).trans (one_div_le_one_div_of_le (by positivity) ?_)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ ≤ 1 := by
      simp only [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)

-- A new adjacent pair at a child can only be paid for by the tail or by
-- destruction of an old pair. The second child has exactly half the weight.
lemma gains (a l g : ℕ → ℝ) (ha : ∀ n, a n ≤ 1 / (n + 1 : ℝ))
    (h : ∀ n, g n + 2*a n ≤ 2*(a (2*n) + a (2*n+1)) + 2*l n) (N : ℕ) :
    ∑ n ∈ range N, g n ≤ 2 + 2 * ∑ n ∈ range N, l n := by
  have s := sum_le_sum (s := range N) (fun n _ => h n)
  simp only [sum_add_distrib, ← mul_sum] at s
  have p := tail_bound a ha N
  rw [pairs, sum_add_distrib] at p
  linarith

lemma odd_return (n : ℕ) :
    (∃ t : ℕ, collatzStep^[t] (4 * (2*n+1) + 1) = 1) ↔
    (∃ t : ℕ, collatzStep^[t] (2*n+1) = 1) := by
  rw [show 4 * (2*n+1) + 1 = 2*(4*n+2)+1 by omega,
      basin_odd_iff, show 3*(4*n+2)+2 = 2*(2*(3*n+2)) by omega,
      basin_double_iff, basin_double_iff, basin_odd_iff]

def H1 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, (∑ n ∈ range N,
    if n % 2 = 0 ∧ (∃ t : ℕ, collatzStep^[t] n = 1) ∧
      (∃ t : ℕ, collatzStep^[t] (n+1) = 1) ∧
      ¬ (∃ t : ℕ, collatzStep^[t] (2*n+1) = 1)
    then 1 / (n + 1 : ℝ) else 0) ≤ C

def H2 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, (∑ n ∈ range N,
    if n % 2 = 1 ∧ (∃ t : ℕ, collatzStep^[t] n = 1) ∧
      (∃ t : ℕ, collatzStep^[t] (n+1) = 1) ∧
      ¬ (∃ t : ℕ, collatzStep^[t] (2*n+1) = 1)
    then 1 / (n + 1 : ℝ) else 0) ≤ C

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2.H2 := by
  rintro ⟨C,hC⟩ ⟨D,hD⟩
  let b := fun n : ℕ => ∃ t : ℕ, collatzStep^[t] n = 1
  let w := fun n : ℕ => 1 / (n + 1 : ℝ)
  let a := fun n => if b n ∧ b (n+1) then w n else 0
  let l := fun n => if b n ∧ b (n+1) ∧ ¬ b (2*n+1) then w n else 0
  let g := fun n => if b n ∧ ¬ b (n+1) ∧ b (2*n+1) then w n else 0
  have wp (n) : 0 ≤ w n := by unfold w; positivity
  have db (n) : b (2*n) ↔ b n := basin_double_iff n
  have lew (n) : w n ≤ 2*w (2*n) := by
    unfold w
    push_cast
    field_simp
    linarith
  have eqw (n) : w n = 2*w (2*n+1) := by
    unfold w
    push_cast
    field_simp
    ring
  have hl (N) : ∑ n ∈ range N, l n ≤ C+D := by
    refine le_trans ?_ (add_le_add (hC N) (hD N))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro n _
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with h|h <;> simp [l,b,w,h]
  have hg (N) : ∑ n ∈ range N, g n ≤ 2+2*(C+D) := by
    refine (gains a l g ?_ ?_ N).trans (by linarith [hl N])
    · intro n
      change a n ≤ w n
      unfold a
      split <;> simp [wp]
    · intro n
      have d : b (2*n+1+1) ↔ b (n+1) := by rw [show 2*n+1+1 = 2*(n+1) by omega, db]
      by_cases x : b n <;> by_cases y : b (n+1) <;> by_cases z : b (2*n+1) <;>
        simp [a,g,l,d,db,x,y,z] <;> linarith [lew n, eqw n, wp (2*n+1), wp (2*n)]
  have gp (n) : 0 ≤ g n := by unfold g; split <;> simp [wp]
  have hleft (N) : ∑ n ∈ range N, g (2*n) ≤ 2+2*(C+D) := by
    refine le_trans ?_ (hg (2*N))
    rw [pairs]
    exact sum_le_sum fun n _ => le_add_of_nonneg_right (gp _)
  refine ⟨C+D + 6*(2+2*(C+D)), fun N => ?_⟩
  have p : ∑ n ∈ range N, (g (2*n+1) + 2*g (2*(2*n+1))) ≤ 3*(2+2*(C+D)) := by
    have s := hg (2*N)
    have t := hleft (2*N)
    rw [pairs, sum_add_distrib] at s t
    rw [sum_add_distrib, ← mul_sum]
    have s₀ := sum_nonneg (s := range N) (fun n _ => gp (2*n))
    have t₀ := sum_nonneg (s := range N) (fun n _ => gp (2*(2*n)))
    linarith
  refine le_trans ?_ (add_le_add (hl N) (show 2 * (∑ n ∈ range N,
    (g (2*n+1) + 2*g (2*(2*n+1)))) ≤ 6*(2+2*(C+D)) by linarith))
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  have lp : 0 ≤ l n := by unfold l; split <;> simp [wp]
  have pos := add_nonneg lp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (add_nonneg (gp (2*n+1)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (gp (2*(2*n+1))))))
  split
  · rename_i h
    obtain ⟨_,_,xy,xz⟩ := h
    change b n ↔ b (n+1) at xy
    rw [← basin_odd_iff] at xz
    change ¬ (b n ↔ b (2*n+1)) at xz
    change w n ≤ _
    by_cases x : b n
    · have z : ¬ b (2*n+1) := fun hz => xz (iff_of_true x hz)
      have e : l n = w n := if_pos ⟨x,xy.mp x,z⟩
      linarith [gp (2*n+1), gp (2*(2*n+1))]
    · have z : b (2*n+1) := by by_contra hz; exact xz (iff_of_false x hz)
      have y : ¬ b (2*n+1+1) := by
        rw [show 2*n+1+1 = 2*(n+1) by omega, db, ← xy]
        exact x
      by_cases q : b (2*(2*n+1)+1)
      · have e : g (2*n+1) = w (2*n+1) := if_pos ⟨z,y,q⟩
        linarith [eqw n, gp (2*(2*n+1))]
      · have r : b (2*(2*(2*n+1))+1) := by
          rw [show 2*(2*(2*n+1))+1 = 4*(2*n+1)+1 by omega]
          exact (odd_return n).mpr z
        have e : g (2*(2*n+1)) = w (2*(2*n+1)) := if_pos ⟨(db _).mpr z,q,r⟩
        linarith [eqw n, lew (2*n+1), gp (2*n+1)]
  · exact pos

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2_H2_R1
