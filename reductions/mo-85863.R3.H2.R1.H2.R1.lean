import OMAReductions.R_mo_85863_R3_H2_R1

/-!
Reduction mo-85863.R3.H2.R1.H2.R1 by @treybeathard-jpg.
Original question by Wadim Zudilin, https://mathoverflow.net/questions/85863

Let N=n+k and group by s=j+m. The starting point is @mariebks's prefix
idea from root note 2393025 and @Valdemar1703's regroup lemma. Here we
use the other Pascal split. Its coefficient multipliers are nonnegative,
and it requires a shift h*s instead of 2*k*s on the diagonal h=k.

H1 omits the parameter k and asks about single layers only before
floor(2*N/3). H2 uses overlapping intervals beginning at this cutoff,
with the outer Gaussian removed. The cutoff is a sufficient criterion,
tested numerically through N=100 and at N=128. Neither hypothesis is
asserted here. Together they imply the stronger result for all positive
shifts h at most k. The zero diagonal is handled directly by the rank
identity, following @dogaozden's proof of mo-85863.R1.H1.
-/

namespace OMA.R_mo_85863_R3_H2_R1_H2_R1
open Polynomial Finset OMA.S_mo_85863 OMA.R_mo_85863_R3_H2_R1

/-- Individual grouped sums in the longer ambient intervals. -/
def H1 : Prop :=
  ∀ N s i : ℕ, s < 2*N/3 →
  0 ≤ (∑ m ∈ range (s/2+1), (X : ℤ[X])^((s-m)^2 + m^2) *
      qbinom (2*(N-s)+s) (s-2*m) * qbinom (N-s+m) m *
        (qbinom (N-s+m) m * qPoch m)).coeff i

/-- Only the final third needs overlapping sums. The tilt is h, with no
Gaussian factor in front of each layer. -/
def H2 : Prop :=
  ∀ N r h i : ℕ, 0 < h → 2*N/3 ≤ r → r+h ≤ N →
  0 ≤ (∑ s ∈ Ico (2*N/3) (r+1), X^(h*s) *
    ∑ m ∈ range (s/2+1), (X : ℤ[X])^((s-m)^2 + m^2) *
      qbinom (2*(N-s)+s) (s-2*m) * qbinom (N-s+m) m *
        (qbinom (N-s+m) m * qPoch m)).coeff i

-- The second Pascal rule follows from the adjacent Gaussian ratio,
-- as in @Valdemar1703's elementary_step (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-85863.R3.H2.R1.lean#L351-L360
private theorem v_right (M r : ℕ) :
    qbinom (M+1) (r+1) = qbinom M (r+1) + X^(M-r) * qbinom M r := by
  rw [qbinom]
  linear_combination -(lower_ratio M r)

theorem vand (N A u : ℕ) (hu : u ≤ N) :
    qbinom (N+A) u =
      ∑ b ∈ range (u+1), X^((N-u+b)*b) * qbinom A b * qbinom N (u-b) := by
  induction A generalizing u with
  | zero =>
    rw [sum_range_succ']
    simp [qbinom]
  | succ A ih =>
    cases u with
    | zero => simp [qbinom]
    | succ r =>
      let V (a u b : ℕ) : ℤ[X] :=
        X^((N-u+b)*b) * qbinom a b * qbinom N (u-b)
      have add (b : ℕ) : V (A+1) (r+1) (b+1) =
          V A (r+1) (b+1) + X^(N+A-r) * V A r b := by
        unfold V
        rw [v_right A b, mul_add, add_mul, Nat.succ_sub_succ_eq_sub]
        by_cases hb : b ≤ A
        · have eq : (N-(r+1)+(b+1))*(b+1)+(A-b) = N+A-r+(N-r+b)*b := by
            rw [show N-(r+1)+(b+1) = N-r+b by omega, Nat.mul_add, Nat.mul_one]
            omega
          rw [← mul_assoc (X^_) (X^_), ← pow_add, eq, pow_add]
          ring
        · rw [qzero (show A < b by omega)]
          ring
      change qbinom (N+(A+1)) (r+1) = ∑ b ∈ range (r+1+1), V (A+1) (r+1) b
      rw [← Nat.add_assoc N A 1, v_right (N+A) r, ih (r+1) hu, ih r (by omega)]
      change (∑ b ∈ range (r+1+1), V A (r+1) b) +
        X^(N+A-r) * (∑ b ∈ range (r+1), V A r b) = _
      rw [sum_range_succ' (V A (r+1)), sum_range_succ' (V (A+1) (r+1)),
        sum_congr rfl (fun b _ => add b), sum_add_distrib, ← mul_sum]
      have eq0 : V (A+1) (r+1) 0 = V A (r+1) 0 := by simp [V,qbinom]
      rw [eq0]
      abel



-- The same rank recurrence appears in the proof of mo-85863.R1.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-85863.R1.H1.lean (via LTS Wiki)
private theorem rank_peel (r m : ℕ) :
    qbinom (r+1) (m+1) * qPoch (m+1) =
      (1-X^(r+1)) * (qbinom r m * qPoch m) := by
  rw [q_cancel, q_cancel, prod_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  exact mul_comm _ _

private theorem rank_column (A r m : ℕ) (hm : m ≤ r) :
    X^((A+1-(m+1))*(r+1-(m+1))) * qbinom (r+1) (m+1) *
      (qbinom (A+1) (m+1) * qPoch (m+1)) =
    X^(r+1) * (X^((A-(m+1))*(r+1-(m+1))) * qbinom (r+1) (m+1) *
      (qbinom A (m+1) * qPoch (m+1))) +
    (1-X^(r+1)) * (X^((A-m)*(r-m)) * qbinom r m * (qbinom A m * qPoch m)) := by
  have step : qbinom (A+1) (m+1) = qbinom A m + X^(m+1) * qbinom A (m+1) := by
    rw [qbinom]
  simp only [Nat.succ_sub_succ_eq_sub, step]
  by_cases h : A ≤ m
  · rw [qzero (show A < m+1 by omega)]
    linear_combination X^((A-m)*(r-m)) * qbinom A m * rank_peel r m
  · have he : (A-m)*(r-m)+(m+1) = r+1+(A-(m+1))*(r-m) := by
      rw [show A-m = A-(m+1)+1 by omega, add_mul, one_mul]
      omega
    have hx := congrArg (fun i : ℕ => (X : ℤ[X])^i) he
    rw [pow_add, pow_add X (r+1)] at hx
    linear_combination X^((A-m)*(r-m)) * qbinom A m * rank_peel r m +
      qbinom (r+1) (m+1) * qbinom A (m+1) * qPoch (m+1) * hx

theorem rankMassAll (A r : ℕ) :
    (∑ m ∈ range (r+1), X^((A-m)*(r-m)) * qbinom r m * (qbinom A m * qPoch m)) = 1 := by
  induction A generalizing r with
  | zero =>
    rw [sum_range_succ']
    simp [qbinom, qPoch]
  | succ A ih =>
    cases r with
    | zero => simp [qbinom, qPoch]
    | succ r =>
      let w (D s m : ℕ) : ℤ[X] :=
        X^((D-m)*(s-m)) * qbinom s m * (qbinom D m * qPoch m)
      have step : ∀ m ∈ range (r+1), w (A+1) (r+1) (m+1) =
          X^(r+1) * w A (r+1) (m+1) + (1-X^(r+1)) * w A r m :=
        fun m hm => rank_column A r m (Nat.le_of_lt_succ (mem_range.mp hm))
      have base : w (A+1) (r+1) 0 = X^(r+1) * w A (r+1) 0 := by
        simp only [w, Nat.sub_zero, Nat.succ_mul, pow_add, qbinom]
        ring
      calc
        _ = X^(r+1) * (∑ m ∈ range (r+1+1), w A (r+1) m) +
              (1-X^(r+1)) * (∑ m ∈ range (r+1), w A r m) := by
          change (∑ m ∈ range (r+1+1), w (A+1) (r+1) m) = _
          rw [sum_range_succ', sum_range_succ' (w A (r+1)), sum_congr rfl step,
            base, sum_add_distrib, ← mul_sum, ← mul_sum]
          ring
        _ = 1 := by
          unfold w
          rw [ih, ih]
          ring



-- The zero-parameter identity is due to Zudilin, MO 85863. The rank
-- proof for the inner sum follows the argument of mo-85863.R1.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-85863.R1.H1.lean (via LTS Wiki)
private theorem zero_flag (A m b : ℕ) :
    qbinom A (m+b) * qbinom (m+b) m = qbinom (A-m) b * qbinom A m := by
  by_cases h : m+b ≤ A
  · have e := flag (A-m-b) b m
    rw [show b+m=m+b by omega, show A-m-b+(m+b)=A by omega,
      show A-m-b+b+m=A by omega, show A-m-b+b=A-m by omega] at e
    exact e
  · rw [qzero (show A < m+b by omega)]
    by_cases hm : m ≤ A
    · rw [qzero (show A-m < b by omega), zero_mul, zero_mul]
    · rw [qzero (show A < m by omega), zero_mul, mul_zero]

private theorem zero_row (n j : ℕ) (hj : j ≤ n) :
    (∑ m ∈ range (j+1), X^(m^2) * qbinom (2*n-j-m) (j-m) *
        qbinom (n-j) m * qbinom (n-j) m * qPoch m) =
      ∑ r ∈ range (j+1), X^(r^2) * qbinom (n-j) r * qbinom n (j-r) := by
  let f (r m : ℕ) : ℤ[X] :=
    X^(r^2) * qbinom (n-j) r * qbinom n (j-r) *
      (X^((n-j-m)*(r-m)) * qbinom r m * (qbinom (n-j) m * qPoch m))
  let g (m b : ℕ) : ℤ[X] :=
    (X^((n-(j-m)+b)*b) * qbinom (n-j-m) b * qbinom n (j-m-b)) *
      (X^(m^2) * qbinom (n-j) m * qbinom (n-j) m * qPoch m)
  have same (m b : ℕ) (hd : 2*(m+b) ≤ 2*j) : f (m+b) (m+b-b) = g m b := by
    unfold f g
    rw [Nat.add_sub_cancel, show m+b-m=b by omega, show j-(m+b)=j-m-b by omega]
    by_cases hm : m ≤ n-j
    · have he : (m+b)^2+(n-j-m)*b = m^2+(n-(j-m)+b)*b := by
        rw [show n-(j-m)=n-j-m+2*m by omega]
        ring
      have e := congrArg (fun z : ℕ => (X : ℤ[X])^z) he
      rw [pow_add, pow_add X (m^2)] at e
      calc
        _ = (X^(m+b)^2 * X^((n-j-m)*b)) * (qbinom (n-j) (m+b) * qbinom (m+b) m) *
              (qbinom n (j-m-b) * qbinom (n-j) m * qPoch m) := by ring
        _ = _ := by rw [e, zero_flag]; ring
    · rw [qzero (show n-j < m by omega)]
      ring
  have e := sum_mb (2*j) (fun r b => f r (r-b)) g same
  simp only [show 2*j/2=j by omega, show ∀ m : ℕ, (2*j-2*m)/2=j-m from fun m => by omega] at e
  refine Eq.trans ?_ (e.symm.trans ?_)
  · refine sum_congr rfl ?_
    intro m h
    have hm : m ≤ j := Nat.le_of_lt_succ (mem_range.mp h)
    unfold g
    rw [← sum_mul]
    by_cases h' : m ≤ n-j
    · rw [← vand n (n-j-m) (j-m) (by omega), show n+(n-j-m)=2*n-j-m by omega]
      ring
    · rw [qzero (show n-j < m by omega)]
      ring
  · refine sum_congr rfl ?_
    intro r _
    have reverseSum := sum_range_reflect (f r) (r+1)
    rw [show r+1-1=r by omega] at reverseSum
    rw [reverseSum]
    unfold f
    rw [← mul_sum, rankMassAll, mul_one]

theorem zero_case (n i : ℕ) : 0 ≤ (U n 0 0).coeff i := by
  unfold U
  simp only [Nat.add_zero, Nat.zero_mul, Nat.mul_zero, show ∀ n : ℕ, qbinom n 0 = 1 from
    fun n => by rw [qbinom], mul_one]
  refine pos_sum _ _ ?_ i
  intro j hj k
  rw [zero_row n j (Nat.le_of_lt_succ (mem_range.mp hj))]
  exact pos_mul (pos_x _) (pos_sum _ _ fun r _ =>
    pos_mul (pos_mul (pos_x _) (pos_q _ _)) (pos_q _ _)) k

-- Generalization of regroup by @Valdemar1703 to an independent shift h.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-85863.R3.H2.R1.lean#L255-L293 (via LTS Wiki)
theorem regroup_shift (n k h : ℕ) :
    U n k h = ∑ s ∈ range (n+1), X^((k+h)*s) * qbinom (n+k-s) k *
      ∑ m ∈ range (s/2+1), X^((s-m)^2 + m^2) *
        qbinom (2*(n+k-s)+s) (s-2*m) * qbinom (n+k-s+m) m *
          (qbinom (n+k-s+m) m * qPoch m) := by
  let f (j m : ℕ) := X^(j^2+(k+h)*j) * qbinom (n+k-j) k *
    (X^(m^2+(k+h)*m) * qbinom (2*n+2*k-j-m) (j-m) * qbinom (n+k-j) m *
      qbinom (n-j) m * qPoch m)
  have he : U n k h = ∑ j ∈ range (n+1), ∑ m ∈ range (min j (n-j)+1), f j m := by
    unfold U
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    symm
    apply sum_subset (range_mono (by omega))
    intro m hm hm'
    simp only [mem_range] at hm hm'
    simp [f, qzero (show n-j < m by omega)]
  rw [he]
  simp only [mul_sum]
  apply sum_jm
  intro j m h₁ h₂
  let a := n-(j+m)
  have hf : qbinom (n+k-j) k * qbinom (n-j) m =
      qbinom (n+k-(j+m)) k * qbinom (n+k-(j+m)+m) m := by
    rw [show n+k-j=a+m+k by unfold a;omega,show n-j=a+m by unfold a;omega,
      show n+k-(j+m)=a+k by unfold a;omega, swap_letters]
  dsimp only [f]
  rw [show j+m-2*m=j-m by omega, show j+m-m=j by omega,
    show 2*(n+k-(j+m))+(j+m) = 2*n+2*k-j-m by omega]
  have hw : (X : ℤ[X])^(j^2+(k+h)*j) * X^(m^2+(k+h)*m) =
      X^((k+h)*(j+m)) * X^(j^2+m^2) := by rw [← pow_add, ← pow_add]; congr 1; ring
  calc
    _ = (X^(j^2+(k+h)*j) * X^(m^2+(k+h)*m)) *
        (qbinom (n+k-j) k * qbinom (n-j) m) * qbinom (2*n+2*k-j-m) (j-m) *
        qbinom (n+k-j) m * qPoch m := by ring
    _ = _ := by
      rw [hw,hf,show n+k-j=n+k-(j+m)+m by omega]
      ring



/-- Repeated lower Pascal at a fixed lower index. -/
theorem staircase (k u : ℕ) :
    qbinom (k+1+u) (k+1) =
      ∑ v ∈ range (u+1), X^((k+1)*(u-v)) * qbinom (k+v) k := by
  induction u with
  | zero =>
    rw [Nat.add_zero, OMA.R_mo_85863_R3_H2_R1.diag]
    simp [OMA.R_mo_85863_R3_H2_R1.diag]
  | succ u ih =>
    rw [show k+1+(u+1)=k+1+u+1 by omega, qbinom, ih, sum_range_succ _ (u+1), mul_sum]
    rw [Nat.sub_self, mul_zero, pow_zero, one_mul, show k+(u+1)=k+1+u by omega, add_comm]
    congr 1
    apply sum_congr rfl
    intro v hv
    simp only [mem_range] at hv
    rw [show u+1-v=1+(u-v) by omega, Nat.mul_add, mul_one, pow_add X (k+1), mul_assoc]

theorem triangle (n : ℕ) (w : ℕ → ℕ → ℤ[X]) :
    (∑ s ∈ range (n+1), ∑ v ∈ range (n-s+1), w s v) =
    ∑ v ∈ range (n+1), ∑ s ∈ range (n-v+1), w s v := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2, a.1⟩) (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s,v⟩ h; simp only [mem_sigma, mem_range] at *; omega
  · rintro ⟨v,s⟩ h; simp only [mem_sigma, mem_range] at *; omega
  · intros; rfl
  · intros; rfl
  · intros; rfl

/-- Reweight any list of polynomials by nonnegative multiples of its initial sums.
For U we use the list X^(h*s) times the layer with j+m=s. -/
theorem transfer (n k h : ℕ) (B : ℕ → ℤ[X]) :
    (∑ s ∈ range (n+1), X^(((k+1)+h)*s) * qbinom (n+(k+1)-s) (k+1) * B s) =
    ∑ v ∈ range (n+1), X^((k+1)*(n-v)) * qbinom (k+v) k *
      ∑ s ∈ range (n-v+1), X^(h*s) * B s := by
  let w (s v : ℕ) := (X : ℤ[X])^((k+1)*(n-v)) * qbinom (k+v) k * (X^(h*s) * B s)
  have reweight : (∑ s ∈ range (n+1), X^(((k+1)+h)*s) * qbinom (n+(k+1)-s) (k+1) * B s) =
      ∑ s ∈ range (n+1), ∑ v ∈ range (n-s+1), w s v := by
    apply sum_congr rfl
    intro s hs
    simp only [mem_range] at hs
    rw [show n+(k+1)-s=k+1+(n-s) by omega, staircase, mul_sum, sum_mul]
    apply sum_congr rfl
    intro v hv
    simp only [mem_range] at hv
    have pow : (X : ℤ[X])^(((k+1)+h)*s) * X^((k+1)*(n-s-v)) =
        X^((k+1)*(n-v)) * X^(h*s) := by
      rw [← pow_add, ← pow_add, show n-v=s+(n-s-v) by omega]
      ring
    unfold w
    rw [← mul_assoc, pow]
    ring
  rw [reweight, triangle]
  simp only [w, mul_sum]


theorem tilted (n k h : ℕ) (B : ℕ → ℤ[X])
    (hshort : ∀ s i : ℕ, s < 2*(n+(k+1))/3 → 0 ≤ (B s).coeff i)
    (hlong : ∀ r i : ℕ, 2*(n+(k+1))/3 ≤ r → r ≤ n →
      0 ≤ (∑ s ∈ Ico (2*(n+(k+1))/3) (r+1), X^(h*s) * B s).coeff i) (i : ℕ) :
    0 ≤ (∑ s ∈ range (n+1), X^(((k+1)+h)*s) * qbinom (n+(k+1)-s) (k+1) * B s).coeff i := by
  rw [transfer]
  apply pos_sum
  intro v _ j
  apply pos_mul (pos_mul (pos_x _) (pos_q _ _))
  by_cases h : 2*(n+(k+1))/3 ≤ n-v
  · rw [← sum_range_add_sum_Ico _ (show 2*(n+(k+1))/3 ≤ n-v+1 by omega)]
    apply pos_add _ (fun a => hlong (n-v) a h (by omega))
    apply pos_sum
    intro s hs
    exact pos_mul (pos_x _) (fun a => hshort s a (mem_range.mp hs))
  · apply pos_sum
    intro s hs
    have := mem_range.mp hs
    exact pos_mul (pos_x _) (fun a => hshort s a (by omega))

/-- The same two hypotheses also cover all positive shifts up to k. -/
theorem shifts (early : H1) (late : H2) (n k h i : ℕ) (hh : 0 < h) (hle : h ≤ k) :
    0 ≤ (U n k h).coeff i := by
  cases k with
  | zero => omega
  | succ k =>
    rw [regroup_shift]
    apply tilted
    · intro s j hs
      exact early (n+(k+1)) s j hs
    · intro r j hr hn
      exact late (n+(k+1)) r h j hh hr (by omega)

theorem main : H1 → H2 → OMA.R_mo_85863_R3_H2_R1.H2 := by
  intro early late n k i _ _ _ _ _
  by_cases hk : k = 0
  · subst k
    exact zero_case n i
  exact shifts early late n k k i (by omega) le_rfl

end OMA.R_mo_85863_R3_H2_R1_H2_R1

